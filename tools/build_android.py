#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Android APK 构建编排脚本（供 GitHub Actions 调用）
====================================================
基于 Qt 官方 pyside6-android-deploy + buildozer 流程，针对本项目做了精简：

  1. 根据 host 端 PySide6 版本下载官方 PySide6/Shiboken6 的 Android abi3 wheel
  2. 把项目源码与 assets 暂存到 build/android/app
  3. 调用 pyside6-android-deploy --init 生成 python-for-android recipes 与 buildozer.spec
  4. 注入本项目依赖（numpy/requests/urllib3/bs4/certifi）+ 竖屏/权限等配置
  5. patch p4a 的 Qt bootstrap（禁用 accessibility 桥、放行返回键给 Qt）
  6. buildozer android debug 构建 APK 并复制到 dist/

注意：pyside6-android-deploy 是技术预览，仅在 Linux/macOS 主机运行。
      本脚本设计在 GitHub Actions 的 ubuntu-24.04 上执行。
"""
import argparse
import configparser
import os
import re
import shutil
import subprocess
import sys
import urllib.request
from pathlib import Path

def _detect_project_root():
    """自动定位源码根目录：main.py + main_unified.py 所在目录。

    兼容两种上传结构：
      A) 仓库根就是工程根（main.py 在仓库根）
      B) 工程放在仓库的子目录（如 android_app/main.py）
    """
    start = Path(__file__).resolve()
    candidates = []
    # 从 tools/ 向上逐级
    for p in [start.parent] + list(start.parents):
        candidates.append(p)
        # 也纳入其下一级子目录（覆盖 android_app/ 这种）
        try:
            candidates += [c for c in p.iterdir() if c.is_dir()]
        except Exception:
            pass
    seen = set()
    for c in candidates:
        key = str(c.resolve())
        if key in seen:
            continue
        seen.add(key)
        if (c / "main.py").is_file() and (c / "main_unified.py").is_file():
            return c
    # 找不到时回退到脚本上级，并给出清晰诊断
    fallback = start.parent.parent
    print("[build][ERROR] 未找到同时包含 main.py 与 main_unified.py 的目录。", flush=True)
    print("[build][ERROR] 当前仓库结构（前3层）：", flush=True)
    base = start.parent.parent
    for dp, dn, fn in os.walk(base):
        depth = os.path.relpath(dp, base).count(os.sep)
        if depth >= 3:
            dn[:] = []
            continue
        for d in list(dn):
            if d in (".git", "__pycache__", "build", "dist"):
                dn.remove(d)
        print("[build]   " + os.path.relpath(dp, base) + "/ -> " + ",".join(sorted(fn)[:8]), flush=True)
    return fallback


PROJECT_ROOT = _detect_project_root()
log_dir = "PROJECT_ROOT = " + str(PROJECT_ROOT)
print("[build] " + log_dir, flush=True)
BUILD_FOLDER = PROJECT_ROOT / "build" / "android"
STAGING_FOLDER = BUILD_FOLDER / "app"
WHEELS_FOLDER = BUILD_FOLDER / "wheels"
DIST_FOLDER = PROJECT_ROOT / "dist"
P4A_FOLDER = BUILD_FOLDER / "python-for-android"

PACKAGE_NAME = "lottoquant"
PACKAGE_DOMAIN = "com.lottoquant"
APP_TITLE = "LottoQuant"

# 本项目额外依赖（pandas 已被 pandas_compat 替代，不在此列）
REQUIREMENTS = [
    "numpy",
    "requests",
    "urllib3",
    "beautifulsoup4",
    "certifi",
    "charset-normalizer",
    "idna",
]

# ★ 必需的 Qt 插件（<category>_<name> 格式）。platforms_qtforandroid 是 Qt
#   Android 平台插件，缺失会导致 QtLoader 在 Java 层加载 .so 阶段就失败，
#   Python 解释器根本启动不了 —— 表现为「打开即闪退、无任何日志」。
#   注意：必须【追加】到 deploy 自动检测的 plugins 里，绝不能覆盖整个字段。
REQUIRED_QT_PLUGINS = [
    "platforms_qtforandroid",
    "imageformats_qsvg",
    "iconengines_qsvgicon",
]

# ★ 官方验证过的 slim recipe 代码：读取 deploy 生成的 modules/plugins/local_libs，
# 构造 native_libs（含 plugins_<name>）注入 PySide6 recipe 的 build_arch，
# 确保 Qt 库与平台插件 .so 被复制进 APK 的 lib/<abi>/ 目录。
SLIM_RECIPE_CODE = '''

class SlimPySideRecipe(PySideRecipe):
    def build_arch(self, arch):
        super().build_arch(arch)
        qt_modules = __QT_MODULES__
        native_libs = __NATIVE_LIBS__
        libs_dir = Path(self.ctx.get_libs_dir(arch.arch))
        package_dir = Path(self.ctx.get_python_install_dir(arch.arch)) / "PySide6"
        keep_libs = {f"lib{name}_{arch.arch}.so" for name in native_libs}
        for qt_lib in (package_dir / "Qt" / "lib").iterdir():
            if qt_lib.name not in keep_libs:
                (libs_dir / qt_lib.name).unlink(missing_ok=True)
        for folder in ("Qt", "include", "typesystems", "glue", "scripts"):
            shutil.rmtree(package_dir / folder, ignore_errors=True)
        for binding in package_dir.glob("Qt*.abi3.so"):
            if binding.name.removesuffix(".abi3.so").removeprefix("Qt") not in qt_modules:
                binding.unlink()
                binding.with_name(binding.name.replace(".abi3.so", ".pyi")).unlink(missing_ok=True)
'''

P4A_REPOSITORY = "https://github.com/kivy/python-for-android.git"
# p4a commit 留空则由 deploy 工具决定；如需固定可在这里写死 commit hash
P4A_COMMIT = os.environ.get("P4A_COMMIT", "")

P4A_ACTIVITY = Path(
    "pythonforandroid/bootstraps/qt/build/src/main/java/org/kivy/android/"
    "PythonActivity.java"
)
ACCESS_ANCHOR = ' Log.v(TAG, "About to do super onCreate");\n'
ACCESS_PATCH = (
    " // Disable Qt accessibility bridge to avoid deadlock on popups\n"
    ' setEnvironmentVariable("QT_ANDROID_DISABLE_ACCESSIBILITY", "1");\n'
)
KEY_HANDLER = re.compile(
    r"\n long lastBackClick.*?return super\.onKeyDown\(keyCode, event\);\n }\n",
    re.DOTALL,
)

WHEEL_URL = (
    "https://download.qt.io/official_releases/QtForPython/{package}/"
    "{package}-{version}-{version}-cp310-abi3-android_{arch}.whl"
)


def log(msg):
    print(f"[build] {msg}", flush=True)


def run(cmd, cwd=None, env=None, check=True):
    log("$ " + " ".join(str(x) for x in cmd))
    return subprocess.run([str(x) for x in cmd], cwd=cwd, env=env, check=check)


def get_build_env():
    env = os.environ.copy()
    env["VIRTUAL_ENV"] = sys.prefix
    env["PATH"] = os.pathsep.join([str(Path(sys.executable).parent), env.get("PATH", "")])
    return env


def download_wheel(package, version, arch):
    url = WHEEL_URL.format(package=package, version=version, arch=arch)
    WHEELS_FOLDER.mkdir(parents=True, exist_ok=True)
    dest = WHEELS_FOLDER / url.rsplit("/", 1)[-1]
    if not dest.is_file():
        log(f"downloading {url}")
        urllib.request.urlretrieve(url, dest)
    else:
        log(f"wheel cached: {dest.name}")
    return dest


def stage_sources(force_safe_mode=False):
    if STAGING_FOLDER.exists():
        shutil.rmtree(STAGING_FOLDER)
    STAGING_FOLDER.mkdir(parents=True)

    # 复制主程序、兼容层、assets
    shutil.copy2(PROJECT_ROOT / "main.py", STAGING_FOLDER / "main.py")
    shutil.copy2(PROJECT_ROOT / "main_unified.py", STAGING_FOLDER / "main_unified.py")
    compat = PROJECT_ROOT / "pandas_compat"
    shutil.copytree(compat, STAGING_FOLDER / "pandas_compat")
    assets_src = PROJECT_ROOT / "assets"
    shutil.copytree(assets_src, STAGING_FOLDER / "assets")

    # 安全模式：在源码目录放标记文件。main.py 的 safe_mode_requested()
    # 会检测 __file__ 同级的 lotto_safe_mode，从而只起空白 Qt 窗口。
    marker = STAGING_FOLDER / "lotto_safe_mode"
    if force_safe_mode:
        marker.write_text("1", encoding="utf-8")
        log("FORCE SAFE MODE: 已放入 lotto_safe_mode 标记，APK 将只起空白 Qt 窗口")
    else:
        if marker.exists():
            marker.unlink()

    # buildozer 会把 main.py 作为入口。放入最小 buildozer.spec 占位，
    # 稍后由 deploy --init 生成正式版本再 patch。
    log(f"staged sources -> {STAGING_FOLDER}")


def prepare_p4a(commit):
    """checkout 并 patch python-for-android 的 Qt bootstrap。"""
    if not commit:
        return None
    if not (P4A_FOLDER / ".git").is_dir():
        P4A_FOLDER.mkdir(parents=True, exist_ok=True)
        run(["git", "init", "-q"], cwd=P4A_FOLDER)
        run(["git", "remote", "add", "origin", P4A_REPOSITORY], cwd=P4A_FOLDER)
    run(["git", "fetch", "-q", "--depth", "1", "origin", commit], cwd=P4A_FOLDER)
    run(["git", "checkout", "-q", "--force", "FETCH_HEAD"], cwd=P4A_FOLDER)

    activity_file = P4A_FOLDER / P4A_ACTIVITY
    if activity_file.exists():
        activity = activity_file.read_text(encoding="utf8")
        if ACCESS_ANCHOR in activity and "QT_ANDROID_DISABLE_ACCESSIBILITY" not in activity:
            activity = activity.replace(ACCESS_ANCHOR, ACCESS_PATCH + ACCESS_ANCHOR)
        activity, n = KEY_HANDLER.subn("\n", activity)
        activity_file.write_text(activity, encoding="utf8")
        log(f"patched p4a Qt bootstrap (key handler replacements={n})")
    return P4A_FOLDER


def patch_specs(p4a_dir):
    """给 deploy 生成的 pysidedeploy.spec / buildozer.spec 注入本项目配置。"""
    # pysidedeploy.spec: 竖屏、依赖
    dspec = STAGING_FOLDER / "pysidedeploy.spec"
    if dspec.exists():
        cfg = configparser.ConfigParser(interpolation=None)
        cfg.optionxform = str
        cfg.read(dspec, encoding="utf8")
        if not cfg.has_section("android"):
            cfg.add_section("android")
        cfg["android"]["orientation"] = "portrait"
        # ★ 关键修复：保留 deploy 自动检测到的插件，再【追加】必需插件。
        # 之前 hardcode 覆盖整个字段，把 platforms_qtforandroid 抹掉了，
        # 导致 APK 缺 Qt 平台插件 → Java 层 QtLoader 加载失败 → 闪退。
        existing_plugins = [x.strip() for x in cfg["android"].get("plugins", "").split(",") if x.strip()]
        merged_plugins = list(dict.fromkeys(existing_plugins + REQUIRED_QT_PLUGINS))
        cfg["android"]["plugins"] = ",".join(merged_plugins)
        with dspec.open("w", encoding="utf8") as f:
            cfg.write(f)
        log(f"patched pysidedeploy.spec plugins={cfg['android']['plugins']}")
        if "platforms_qtforandroid" not in merged_plugins:
            log("[WARN] platforms_qtforandroid 未进入 plugins，APK 将闪退！")

    # buildozer.spec
    bspec = STAGING_FOLDER / "buildozer.spec"
    if bspec.exists():
        cfg = configparser.ConfigParser(interpolation=None)
        cfg.optionxform = str
        cfg.read(bspec, encoding="utf8")
        app = cfg["app"]
        app["title"] = APP_TITLE
        app["package.name"] = PACKAGE_NAME
        app["package.domain"] = PACKAGE_DOMAIN
        app["version"] = "1.0"
        app.pop("version.regex", None)
        app.pop("version.filename", None)
        app["orientation"] = "portrait"
        app["source.include_exts"] = "py,db,pkl,json,txt,qss"
        app["source.exclude_dirs"] = "deployment,bin,.buildozer,build,dist,wheels"
        app["android.permissions"] = ("INTERNET,ACCESS_NETWORK_STATE,WAKE_LOCK,"
                                      "WRITE_EXTERNAL_STORAGE,READ_EXTERNAL_STORAGE")
        app["android.api"] = "34"
        # minapi 必须与 PySide6 Android wheel 的 NDK target API 一致（r28c => 28）
        # 否则 buildozer 1.6+ 报 minapi/NDK API mismatch
        app["android.minapi"] = "28"
        app["android.ndk_api"] = "28"
        app["android.accept_sdk_license"] = "True"
        app["android.skip_update"] = "True"
        existing = [x.strip() for x in app.get("requirements", "").split(",") if x.strip()]
        # 去重合并，保留 pyside6/shiboken6/numpy 等由 deploy 注入的项
        merged = list(dict.fromkeys(existing + REQUIREMENTS))
        app["requirements"] = ",".join(merged)
        if p4a_dir:
            app["p4a.source_dir"] = str(p4a_dir)
        with bspec.open("w", encoding="utf8") as f:
            cfg.write(f)
        log(f"patched buildozer.spec requirements={app['requirements']}")
        log(f"patched buildozer.spec android.api={app.get('android.api')} "
            f"android.minapi={app.get('android.minapi')} (must be 28)")


def slim_pyside_recipe():
    """把 deploy 检测到的 Qt 模块/插件注入 PySide6 recipe，确保平台插件进 APK。"""
    dspec = STAGING_FOLDER / "pysidedeploy.spec"
    if not dspec.exists():
        log("[WARN] pysidedeploy.spec 不存在，跳过 slim recipe")
        return
    cfg = configparser.ConfigParser(interpolation=None)
    cfg.optionxform = str
    cfg.read(dspec, encoding="utf8")
    qt_modules = [x.strip() for x in cfg["qt"].get("modules", "").split(",") if x.strip()]
    # 官方 deploy 生成的是 Core/Gui/Widgets；若写成 QtCore/QtGui 则去掉冗余 Qt 前缀
    qt_modules = [m[2:] if m.startswith("Qt") and len(m) > 2 else m for m in qt_modules]
    plugins = [x.strip() for x in cfg["android"].get("plugins", "").split(",") if x.strip()]
    # 确保平台插件一定在（双保险）
    for req in REQUIRED_QT_PLUGINS:
        if req not in plugins:
            plugins.append(req)
    local_libs = [x.strip() for x in cfg["buildozer"].get("local_libs", "").split(",") if x.strip()]
    native_libs = [f"Qt6{m}" for m in qt_modules]
    native_libs += [f"plugins_{p}" for p in plugins]
    native_libs += [l for l in local_libs if l]
    native_libs = sorted(set(native_libs))
    # 强制把平台插件的 native lib 名加进列表
    if "plugins_platforms_qtforandroid" not in native_libs:
        native_libs.append("plugins_platforms_qtforandroid")

    recipe_file = STAGING_FOLDER / "deployment" / "recipes" / "PySide6" / "__init__.py"
    if not recipe_file.exists():
        log(f"[WARN] PySide6 recipe 不存在，跳过 slim: {recipe_file}")
        return
    code = (SLIM_RECIPE_CODE
            .replace("__QT_MODULES__", repr(qt_modules))
            .replace("__NATIVE_LIBS__", repr(native_libs)))
    with recipe_file.open("a", encoding="utf8") as f:
        f.write(code)
    log(f"slim PySide6 recipe: modules={qt_modules}")
    log(f"slim PySide6 recipe native_libs={native_libs}")
    if "plugins_platforms_qtforandroid" not in native_libs:
        log("[ERROR] 平台插件未进入 native_libs，APK 会闪退！")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sdk-path", required=True, help="Android SDK 根目录")
    ap.add_argument("--ndk-path", required=True, help="Android NDK 根目录")
    ap.add_argument("--arch", choices=["aarch64", "x86_64"], default="aarch64")
    ap.add_argument("--force-safe-mode", action="store_true",
                    help="打出只含空白 Qt 窗口的 APK，用于闪退二分定位")
    args = ap.parse_args()

    # 版本标记：日志首行即可确认跑的是不是最新脚本
    log("=== BUILD SCRIPT v7 (2026-12-18) FIX Qt platform plugin (platforms_qtforandroid) ===")

    import PySide6
    version = PySide6.__version__
    host_python_minor = f"{sys.version_info.major}.{sys.version_info.minor}"
    log(f"PySide6 host version: {version}; python: {host_python_minor}")

    pyside_wheel = download_wheel("pyside6", version, args.arch)
    shiboken_wheel = download_wheel("shiboken6", version, args.arch)

    stage_sources(force_safe_mode=args.force_safe_mode)

    deploy_tool = Path(sys.executable).parent / "pyside6-android-deploy"
    command = [
        str(deploy_tool),
        "--init", "--force", "--verbose", "--keep-deployment-files", "--no-install",
        f"--name={APP_TITLE}",
        f"--wheel-pyside={pyside_wheel}",
        f"--wheel-shiboken={shiboken_wheel}",
        f"--sdk-path={args.sdk_path}",
        f"--ndk-path={args.ndk_path}",
    ]

    # deploy 要求入口名为 main.py 且从 staging 目录运行
    run(command, cwd=STAGING_FOLDER, env=get_build_env())

    p4a_dir = prepare_p4a(P4A_COMMIT)
    patch_specs(p4a_dir)

    # deploy 会生成 buildozer.spec；再跑一次带 config 以确保配置生效
    dspec = STAGING_FOLDER / "pysidedeploy.spec"
    if dspec.exists():
        run(command + [f"--config-file={dspec}"], cwd=STAGING_FOLDER, env=get_build_env())
        patch_specs(p4a_dir)  # 二次 deploy 会覆盖 spec，重新 patch

    # ★ 关键：二次 deploy 重新生成了 recipe，必须在最后一次 deploy 之后注入 slim，
    # 把 platforms_qtforandroid 等平台插件纳入 native_libs，否则 APK 缺平台插件→闪退。
    slim_pyside_recipe()

    # 构建 APK（加 allow-minsdk-ndkapi-mismatch 兜底，兼容不同 buildozer/p4a 版本
    # 对 minapi 与 NDK API 一致性的严格校验）
    run([sys.executable, "-m", "buildozer", "android", "debug",
         "--allow-minsdk-ndkapi-mismatch"],
        cwd=STAGING_FOLDER, env=get_build_env())

    # 收集 APK：buildozer 会把 APK 复制到 staging 根目录，
    # 但不同版本也可能放在 bin/ 或 p4a 的 outputs/apk/debug/，全部搜索兜底。
    DIST_FOLDER.mkdir(parents=True, exist_ok=True)
    search_dirs = [
        STAGING_FOLDER,
        STAGING_FOLDER / "bin",
        BUILD_FOLDER / "android" / "platform" / "build-arm64-v8a" / "dists"
        / "lottoquant" / "build" / "outputs" / "apk" / "debug",
    ]
    seen_paths = set()
    apks = []
    for d in search_dirs:
        if not d.is_dir():
            continue
        for apk in sorted(d.glob("*.apk")):
            key = str(apk.resolve())
            if key not in seen_paths:
                seen_paths.add(key)
                apks.append(apk)
    log(f"APK search dirs: {[str(d) for d in search_dirs]}")
    if not apks:
        raise RuntimeError("buildozer 未产出 APK，请检查构建日志")
    for apk in apks:
        dest = DIST_FOLDER / apk.name
        shutil.copy2(apk, dest)
        log(f"APK -> {dest} ({dest.stat().st_size / 1024 / 1024:.1f} MB)")


if __name__ == "__main__":
    main()
