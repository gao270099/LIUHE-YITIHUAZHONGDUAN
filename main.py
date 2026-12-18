# -*- coding: utf-8 -*-
"""
LottoQuant 一体化量化终端 —— Android 启动入口
================================================
职责：
  1. 首次启动时把 APK assets 里的数据库/缓存解压到 App 私有可写目录
  2. 高 DPI 竖屏适配（解除桌面 1100x700 最小尺寸限制）
  3. 全局触摸滚动（表格/列表可用手指滑动）
  4. 二级弹窗自适应屏幕
  5. 启动 Unity 主程序（业务逻辑 100% 复用 main_unified.py）

业务逻辑不在这里改动，全部在 main_unified.py 中。
"""
import os
import sys
import shutil
import traceback

IS_ANDROID = ("android" in sys.platform.lower()) or bool(os.environ.get("ANDROID_ARGUMENT"))

# ---------------------------------------------------------------- 路径解析
def _app_private_dir():
    """App 私有可写目录。Android 用 app 内部存储；桌面回退到脚本目录。"""
    if IS_ANDROID:
        # p4a / PySide6 on Android：app 私有目录
        try:
            from PySide6.QtCore import QStandardPaths
            d = QStandardPaths.writableLocation(QStandardPaths.StandardLocation.AppLocalDataLocation)
            if d:
                os.makedirs(d, exist_ok=True)
                return d
        except Exception:
            pass
        for cand in (os.environ.get("ANDROID_APP_PATH"), "/data/user/0"):
            if cand and os.path.isdir(cand):
                return cand
        return os.path.dirname(os.path.abspath(__file__))
    return os.path.dirname(os.path.abspath(__file__))


def _assets_dir():
    """APK 内 assets 目录（只读）。"""
    candidates = []
    if IS_ANDROID:
        candidates.append("assets")  # p4a 会把 assets 映射到工作目录
        try:
            from PySide6.QtCore import QFile
            # android assets:/ 通过 QFile 访问
            candidates.append("assets:/")
        except Exception:
            pass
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
        except Exception:
            continue
    return False


def prepare_data():
    """首次启动解压数据库与缓存；同时把 main_unified 的数据路径重定向到私有目录。"""
    import main_unified as core
    dst = _app_private_dir()

    # 重定向 get_app_dir：让 DB 与缓存都落到可写私有目录
    core.get_app_dir = lambda: dst

    # DB_NAME 是在模块导入时按 get_app_dir() 计算好的，需要同步刷新
    core.LottoDatabase.DB_NAME = os.path.join(dst, "lotto_history.db")

    # 解压数据文件
    files = [
        ("lotto_history.db", "lotto_history.db"),
        ("optimize_cache.pkl", ".optimize_cache.pkl"),  # 兼容层内部用点开头名
    ]
    for src_name, dst_name in files:
        target = os.path.join(dst, dst_name)
        if not os.path.exists(target) or os.path.getsize(target) == 0:
            ok = _copy_asset(src_name, dst, dst_name)
            print(f"[assets] {src_name} -> {dst_name}: {'OK' if ok else 'SKIP/FAIL'}")
    return dst


# ---------------------------------------------------------------- 竖屏高清适配
def apply_portrait_hidpi(app):
    """高 DPI + 竖屏尺寸策略。"""
    from PySide6.QtCore import Qt
    from PySide6.QtWidgets import QApplication

    # 高 DPI：Qt6 默认开启，这里显式确保像素图高清（文字/图标不糊）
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
    """给可滚动部件启用惯性触摸滚动。"""
    try:
        from PySide6.QtWidgets import QScroller
        from PySide6.QtCore import Qt
        from PySide6.QtWidgets import QAbstractScrollArea, QAbstractItemView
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
    """解除桌面最小尺寸，按竖屏可用区域自适应，并加触摸滚动。"""
    from PySide6.QtWidgets import QApplication
    screen = QApplication.primaryScreen()
    if screen:
        g = screen.availableGeometry()
        # 竖屏：宽度占满、高度占满，取消 1100x700 的桌面下限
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
    """覆写 place_dialog：竖屏下按屏宽自适应弹窗，避免超出屏幕。"""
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
    # 数据准备必须先于任何 core 初始化
    prepare_data()

    from PySide6.QtWidgets import QApplication
    from PySide6.QtGui import QFont

    app = QApplication.instance() or QApplication(sys.argv)
    apply_portrait_hidpi(app)
    app.setFont(QFont("Microsoft YaHei", 13))

    patch_dialog_sizing()

    import main_unified as core
    core.LottoDatabase.init_db()
    win = core.UnifiedLottoApp()
    adapt_window(win)

    sys.exit(app.exec())


if __name__ == "__main__":
    try:
        main()
    except Exception:
        # Android 上异常写日志，便于排查
        err = traceback.format_exc()
        print(err)
        try:
            with open(os.path.join(_app_private_dir(), "startup_error.log"), "w",
                      encoding="utf-8") as f:
                f.write(err)
        except Exception:
            pass
        raise
