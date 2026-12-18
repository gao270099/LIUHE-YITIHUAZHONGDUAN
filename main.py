# -*- coding: utf-8 -*-
"""
LottoQuant 一体化量化终端 —— Android 启动入口（诊断增强版）
============================================================
职责：
  1. 全程可见日志：把启动每一步写到手机文件管理器可访问的目录
  2. 崩溃弹窗：任何异常都直接弹窗显示中文错误，不再静默闪退
  3. 首次启动把 APK assets 里的数据库/缓存解压到 App 私有可写目录
  4. 高 DPI 竖屏适配 + 全局触摸滚动 + 二级弹窗自适应
  5. 启动 Unity 主程序（业务逻辑 100% 复用 main_unified.py）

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
# 纯 Python 实现，不依赖 Qt，可在 QApplication 创建之前工作。
def _init_diag_dirs():
    cands = []
    if IS_ANDROID:
        # App 专属外部目录（无需权限，一定可写） + 下载目录（最直观）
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


def diag(msg, level="INFO"):
    line = f"[{time.strftime('%H:%M:%S')}][{level}] {msg}"
    try:
        print(line, flush=True)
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
    """把崩溃报告写到所有可见目录。"""
    diag("CRASH ->\n" + err, "FATAL")
    report = (
        "LottoQuant 启动失败诊断报告\n"
        "========================================\n"
        f"发生时间: {time.strftime('%Y-%m-%d %H:%M:%S')}\n\n"
        "【错误内容】\n" + err + "\n\n"
        "【完整日志】见同目录 lottoquant_startup.log\n"
        "【请把本报告截图发给开发者】\n"
    )
    for d in DIAG_DIRS:
        try:
            with open(os.path.join(d, "CRASH_ERROR.txt"), "w", encoding="utf-8") as f:
                f.write(report)
        except Exception:
            pass
    return report


def show_crash_dialog(err):
    """尝试弹窗显示崩溃错误（需 QApplication 已存在）。"""
    try:
        from PySide6.QtWidgets import QApplication, QMessageBox
        app = QApplication.instance()
        if app is None:
            diag("QApplication 尚未创建，无法弹窗；错误已写入日志文件", "WARN")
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


# ================================================================ 路径解析
def _app_private_dir():
    """App 私有可写目录。Android 用 app 内部存储；桌面回退到脚本目录。"""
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
    """APK 内 assets 目录（只读）。"""
    candidates = []
    if IS_ANDROID:
        candidates.append("assets")
        candidates.append("assets:/")
    base = os.path.dirname(os.path.abspath(__file__))
    candidates.append(os.path.join(base, "assets"))
    return candidates


def _copy_asset(name, dst_dir, dst_name=None):
    """把 assets 中的单个文件复制到可写目录（若目标不存在或需强制刷新）。"""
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
    """首次启动解压数据库与缓存；把 main_unified 的数据路径重定向到私有目录。"""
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


# ---------------------------------------------------------------- 主流程
def main():
    milestone(0, "程序入口 main() 开始")
    diag("DIAG_DIRS = " + repr(DIAG_DIRS))
    diag("IS_ANDROID = " + str(IS_ANDROID) + "; sys.platform = " + sys.platform)

    # 【关键修复】先创建 QApplication，再做任何 Qt 相关的数据准备，
    # 这样即使后面出错也能弹窗提示，且 QStandardPaths/QFile 可用。
    from PySide6.QtWidgets import QApplication
    from PySide6.QtGui import QFont
    app = QApplication.instance() or QApplication(sys.argv)
    milestone(1, "QApplication 创建成功")
    apply_portrait_hidpi(app)
    app.setFont(QFont("Microsoft YaHei", 13))

    dst = prepare_data()
    milestone(2, f"数据准备完成 ({dst})")

    patch_dialog_sizing()
    milestone(3, "弹窗自适应已安装")

    import main_unified as core
    milestone(4, "业务模块 main_unified 导入成功")
    core.LottoDatabase.init_db()
    milestone(5, "数据库初始化成功")

    win = core.UnifiedLottoApp()
    milestone(6, "主窗口 UnifiedLottoApp 构造成功")
    adapt_window(win)
    milestone(7, "窗口适配完成并显示")

    diag("进入事件循环 app.exec()")
    sys.exit(app.exec())


if __name__ == "__main__":
    try:
        main()
    except BaseException:
        err = traceback.format_exc()
        write_crash(err)
        show_crash_dialog(err)
        # 弹窗关闭后再抛出，避免完全无痕退出；日志已落盘供排查
        raise
