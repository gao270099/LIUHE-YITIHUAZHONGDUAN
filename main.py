# -*- coding: utf-8 -*-
"""
LottoQuant 一体化量化终端 —— Android 启动入口（v6 深度诊断版 + 安全模式）
=====================================================================
针对「打开即闪退、连日志都没有」的升级诊断：

  ★ 关键认知：native 层崩溃（Qt 平台插件 / numpy 等 C 扩展加载失败）
    会直接 SIGSEGV/SIGABRT，Python 的 try/except 根本来不及执行。
    唯一能抓到的是 faulthandler（把 native 崩溃信号 + Python 栈写进文件）
    和 logcat。所以本版：
      1) 模块最顶部就启用 faulthandler，崩溃信号直接落盘
      2) 所有日志同时 print（→ logcat，可用 adb 抓）
      3) 对齐官方 pyside6-android 示例入口设置
      4) 内置「安全模式」：只起一个空白 Qt 窗口，用 adb 建一个文件即可切换，
         一次构建就能二分定位是 Qt 层还是业务层(numpy/主程序)的问题

业务逻辑不在这里改动，全部在 main_unified.py 中。
"""
import os
import sys
import time
import shutil
import traceback

IS_ANDROID = ("android" in sys.platform.lower()) or bool(os.environ.get("ANDROID_ARGUMENT"))
PKG = "com.lottoquant.lottoquant"

# ================================================================ 可见诊断日志
def _init_diag_dirs():
    cands = []
    if IS_ANDROID:
        for base in ("/sdcard", "/storage/emulated/0"):
            cands.append(f"{base}/Android/data/{PKG}/files/lottoquant_diag")
            cands.append(f"{base}/Download/lottoquant_diag")
    cands.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lottoquant_diag"))
    seen, out = set(), []
    for d in cands:
        if not d or d in seen:
            continue
        seen.add(d)
        try:
            os.makedirs(d, exist_ok=True)
            probe = os.path.join(d, "._write_test")
            with open(probe, "w", encoding="utf-8") as f:
                f.write("1")
            os.remove(probe)
            out.append(d)
        except Exception:
            pass
    return out


DIAG_DIRS = _init_diag_dirs()
LOG_NAME = "lottoquant_startup.log"
LOG_PATH = os.path.join(DIAG_DIRS[0], LOG_NAME) if DIAG_DIRS else None

# ---------------------------------------------------------------- faulthandler
# ★ native 崩溃（SIGSEGV/SIGABRT/SIGBUS/SIGILL/SIGFPE）唯一的 Python 侧抓手
_FH = None
try:
    import faulthandler as _faulthandler
    _fh_target = open(LOG_PATH, "a", encoding="utf-8") if LOG_PATH else sys.stderr
    _faulthandler.enable(file=_fh_target, all_threads=True)
    _FH = _fh_target
    _fh_ok = True
except Exception as _e:
    _fh_ok = False


def diag(msg, level="INFO"):
    line = f"[{time.strftime('%H:%M:%S')}][{level}] {msg}"
    try:
        print("LQ_DIAG " + line, flush=True)
    except Exception:
        pass
    for d in DIAG_DIRS:
        try:
            with open(os.path.join(d, LOG_NAME), "a", encoding="utf-8") as f:
                f.write(line + "\n")
        except Exception:
            pass


def milestone(step_no, name):
    diag(f"STEP {step_no}: {name}")
    for d in DIAG_DIRS:
        try:
            with open(os.path.join(d, "startup_steps.txt"), "a", encoding="utf-8") as f:
                f.write(f"{step_no}. {name}\n")
        except Exception:
            pass


def write_crash(err):
    diag("CRASH ->\n" + err, "FATAL")
    report = (
        "LottoQuant 启动失败诊断报告\n"
        "========================================\n"
        f"发生时间: {time.strftime('%Y-%m-%d %H:%M:%S')}\n\n"
        "【错误内容】\n" + err + "\n\n"
        "【完整日志】见同目录 lottoquant_startup.log\n"
        "【请把本报告 + logcat 一起发给开发者】\n"
    )
    for d in DIAG_DIRS:
        try:
            with open(os.path.join(d, "CRASH_ERROR.txt"), "w", encoding="utf-8") as f:
                f.write(report)
        except Exception:
            pass
    return report


def show_crash_dialog(err):
    try:
        from PySide6.QtWidgets import QApplication, QMessageBox
        app = QApplication.instance()
        if app is None:
            diag("QApplication 尚未创建，无法弹窗；错误已写入日志/logcat", "WARN")
            return False
        dlg = QMessageBox()
        dlg.setWindowTitle("LottoQuant 启动错误")
        dlg.setIcon(QMessageBox.Icon.Critical)
        where = "；日志目录: " + (DIAG_DIRS[0] if DIAG_DIRS else "无")
        short = err.strip()
        if len(short) > 700:
            short = short[-700:]
        dlg.setText("启动时发生错误，请把下面内容截图发给开发者：" + where)
        dlg.setDetailedText(err)
        dlg.setInformativeText(short)
        dlg.setStandardButtons(QMessageBox.StandardButton.Ok)
        dlg.exec()
        return True
    except Exception as e:
        diag("弹窗失败: " + repr(e), "WARN")
        return False


# ================================================================ 安全模式开关
def safe_mode_requested():
    """adb 在可写目录放一个标记文件即可开启：
       adb shell 'echo 1 > /sdcard/Download/lotto_safe_mode'
    开启后只起一个空白 Qt 窗口，用于二分「Qt/native 层 vs 业务层」崩溃。"""
    markers = []
    if IS_ANDROID:
        for base in ("/sdcard", "/storage/emulated/0"):
            markers.append(f"{base}/Download/lotto_safe_mode")
            markers.append(f"{base}/Android/data/{PKG}/files/lotto_safe_mode")
    markers.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lotto_safe_mode"))
    hit = [m for m in markers if os.path.exists(m)]
    if hit:
        diag("*** 安全模式已开启 (标记: " + str(hit[0]) + ") ***", "WARN")
    return bool(hit)


# ================================================================ 路径解析
def _app_private_dir():
    if IS_ANDROID:
        try:
            from PySide6.QtCore import QStandardPaths
            d = QStandardPaths.writableLocation(QStandardPaths.StandardLocation.AppLocalDataLocation)
            if d:
                os.makedirs(d, exist_ok=True)
                return d
        except Exception as e:
            diag(f"QStandardPaths 取私有目录失败: {e!r}", "WARN")
        for cand in (os.environ.get("ANDROID_APP_PATH"), "/data/user/0/" + PKG + "/files"):
            if cand and os.path.isdir(cand):
                return cand
    return os.path.dirname(os.path.abspath(__file__))


def _assets_dir():
    candidates = []
    if IS_ANDROID:
        candidates.append("assets")
        candidates.append("assets:/")
    base = os.path.dirname(os.path.abspath(__file__))
    candidates.append(os.path.join(base, "assets"))
    return candidates


def _copy_asset(name, dst_dir, dst_name=None):
    dst_name = dst_name or name
    dst = os.path.join(dst_dir, dst_name)
    for origin in _assets_dir():
        src = os.path.join(origin, name) if not origin.endswith(":") else origin + "/" + name
        try:
            if origin.startswith("assets:/"):
                from PySide6.QtCore import QFile
                qf = QFile(src)
                if qf.exists() and qf.open(QFile.OpenModeFlag.ReadOnly):
                    data = qf.readAll().data()
                    qf.close()
                    with open(dst, "wb") as f:
                        f.write(data)
                    return True
            elif os.path.exists(src):
                shutil.copyfile(src, dst)
                return True
        except Exception as e:
            diag(f"复制 {name} 从 {origin} 失败: {e!r}", "WARN")
            continue
    return False


def prepare_data():
    import main_unified as core
    dst = _app_private_dir()
    diag(f"App 私有数据目录: {dst}")
    core.get_app_dir = lambda: dst
    core.LottoDatabase.DB_NAME = os.path.join(dst, "lotto_history.db")
    files = [
        ("lotto_history.db", "lotto_history.db"),
        ("optimize_cache.pkl", ".optimize_cache.pkl"),
    ]
    for src_name, dst_name in files:
        target = os.path.join(dst, dst_name)
        if not os.path.exists(target) or os.path.getsize(target) == 0:
            ok = _copy_asset(src_name, dst, dst_name)
            diag(f"assets 解压 {src_name} -> {dst_name}: {'OK' if ok else 'SKIP/FAIL'}")
    return dst


# ---------------------------------------------------------------- 竖屏高清适配
def apply_portrait_hidpi(app):
    from PySide6.QtCore import Qt
    from PySide6.QtWidgets import QApplication
    try:
        QApplication.setAttribute(Qt.ApplicationAttribute.AA_UseHighDpiPixmaps, True)
    except Exception:
        pass
    try:
        app.setHighDpiScaleFactorRoundingPolicy(
            Qt.HighDpiScaleFactorRoundingPolicy.PassThrough)
    except Exception:
        pass


def enable_touch_scroll(widget):
    try:
        from PySide6.QtWidgets import QScroller, QAbstractScrollArea, QAbstractItemView
        targets = list(widget.findChildren(QAbstractScrollArea))
        targets += list(widget.findChildren(QAbstractItemView))
        seen = set()
        for w in targets:
            if id(w) in seen:
                continue
            seen.add(id(w))
            try:
                QScroller.grabGesture(w, QScroller.ScrollerGestureType.TouchGesture)
            except Exception:
                pass
    except Exception:
        pass


def adapt_window(win):
    from PySide6.QtWidgets import QApplication
    screen = QApplication.primaryScreen()
    if screen:
        g = screen.availableGeometry()
        win.setMinimumSize(0, 0)
        win.resize(g.width(), g.height())
        win.move(g.x(), g.y())
    try:
        win.showMaximized()
    except Exception:
        win.show()
    enable_touch_scroll(win)


# ---------------------------------------------------------------- 弹窗自适应
def patch_dialog_sizing():
    import main_unified as core

    def _portrait_place(dlg, tier="medium"):
        try:
            from PySide6.QtWidgets import QApplication
            scr = QApplication.primaryScreen().availableGeometry()
            w, h = core.UI_DIALOG_TIERS.get(tier, core.UI_DIALOG_TIERS["medium"])
            w = min(w, max(320, int(scr.width() * 0.96)))
            h = min(h, max(480, int(scr.height() * 0.90)))
            dlg.setMaximumSize(scr.width(), scr.height())
            dlg.resize(w, h)
            dlg.move(scr.x() + (scr.width() - w) // 2,
                     scr.y() + (scr.height() - h) // 2)
        except Exception:
            dlg.resize(360, 640)

    core.place_dialog = _portrait_place


# ---------------------------------------------------------------- 安全模式窗口
def run_safe_mode(app):
    """只起一个空白 Qt 窗口：验证 Qt/native 层是否正常。"""
    from PySide6.QtWidgets import QMainWindow, QLabel
    from PySide6.QtCore import Qt
    milestone(90, "安全模式：准备创建空白 QMainWindow")
    win = QMainWindow()
    win.setWindowTitle("LottoQuant SAFE MODE")
    lbl = QLabel("SAFE MODE OK\nQt 窗口正常\n请在 Download 删除 lotto_safe_mode 后重启进入完整版")
    lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
    lbl.setStyleSheet("color:#38BDF8;font-size:22px;")
    win.setCentralWidget(lbl)
    win.resize(app.primaryScreen().availableGeometry().width(),
               app.primaryScreen().availableGeometry().height())
    win.showMaximized()
    milestone(91, "安全模式：空白窗口已显示，进入事件循环")
    sys.exit(app.exec())


# ---------------------------------------------------------------- 主流程
def main():
    milestone(0, "程序入口 main() 开始")
    diag("faulthandler = " + ("ON" if _fh_ok else "OFF"))
    diag("DIAG_DIRS = " + repr(DIAG_DIRS))
    diag("IS_ANDROID = " + str(IS_ANDROID) + "; sys.platform = " + sys.platform)

    # ★ 对齐官方 pyside6-android 示例：Android 上先设定 frozen/argv/menu 属性
    if IS_ANDROID:
        sys.frozen = True
        sys.argv = [__file__]
    try:
        from PySide6.QtCore import QCoreApplication, Qt
        QCoreApplication.setAttribute(Qt.ApplicationAttribute.AA_DontUseNativeMenuBar)
        diag("已设置 AA_DontUseNativeMenuBar")
    except Exception as e:
        diag("设置 AA_DontUseNativeMenuBar 失败: " + repr(e), "WARN")

    # QApplication 创建：native 崩溃高发点，前后打点
    milestone(1, "准备 import PySide6.QtWidgets")
    from PySide6.QtWidgets import QApplication
    from PySide6.QtGui import QFont
    milestone(2, "QtWidgets import 成功，准备创建 QApplication")
    app = QApplication.instance() or QApplication(sys.argv)
    milestone(3, "QApplication 创建成功")
    apply_portrait_hidpi(app)
    try:
        app.setFont(QFont("Microsoft YaHei", 13))
    except Exception:
        pass

    # 安全模式：只起空白窗口，用于二分定位
    if safe_mode_requested():
        run_safe_mode(app)

    # ---------------------------------------------------------------- 启动画面
    # 主窗口构造（含 13 个功能页 + 数据加载）在手机上要好几秒，
    # 这期间 Qt 还没画出第一帧 → 用户看到的是一片空白/浅色屏。
    # 先画一个深色启动画面，并在每个重活之间 processEvents 保持画面刷新。
    splash = None
    try:
        from PySide6.QtWidgets import QWidget, QVBoxLayout, QLabel
        from PySide6.QtCore import Qt
        splash = QWidget()
        splash.setWindowTitle("LottoQuant")
        splash.setStyleSheet("QWidget#LQSplash{background:#0B1018;}")
        splash.setObjectName("LQSplash")
        _v = QVBoxLayout(splash)
        _v.setAlignment(Qt.AlignmentFlag.AlignCenter)
        _v.setSpacing(14)
        _t = QLabel("LottoQuant")
        _t.setAlignment(Qt.AlignmentFlag.AlignCenter)
        _t.setStyleSheet("color:#38BDF8;font-size:28px;font-weight:900;background:transparent;")
        _s = QLabel("正在加载数据与模块…")
        _s.setAlignment(Qt.AlignmentFlag.AlignCenter)
        _s.setStyleSheet("color:#94A3B8;font-size:14px;background:transparent;")
        _v.addWidget(_t)
        _v.addWidget(_s)
        splash.showFullScreen()
        app.processEvents()
        diag("启动画面已显示")
    except Exception as e:
        diag("启动画面创建失败: " + repr(e), "WARN")
        splash = None

    def _pump():
        try:
            app.processEvents()
        except Exception:
            pass

    # 逐依赖打点：任何一个 native import 崩溃都能精确定位
    milestone(4, "准备 prepare_data()（其内部会 import main_unified → numpy/compat）")
    dst = prepare_data()
    milestone(5, f"数据准备完成 ({dst})")
    _pump()

    patch_dialog_sizing()
    milestone(6, "弹窗自适应已安装")

    import main_unified as core
    milestone(7, "业务模块 main_unified 导入成功")
    _pump()
    core.LottoDatabase.init_db()
    milestone(8, "数据库初始化成功")
    _pump()

    win = core.UnifiedLottoApp()
    milestone(9, "主窗口 UnifiedLottoApp 构造成功")
    _pump()
    adapt_window(win)
    milestone(10, "窗口适配完成并显示")

    try:
        if splash is not None:
            splash.close()
            splash = None
        _pump()
    except Exception:
        pass

    diag("进入事件循环 app.exec()")
    sys.exit(app.exec())


if __name__ == "__main__":
    try:
        main()
    except BaseException:
        err = traceback.format_exc()
        write_crash(err)
        show_crash_dialog(err)
        raise
