[app]
title = LottoQuant
package.name = lottoquant
package.domain = com.lottoquant
source.dir = .
source.include_exts = py,db,pkl,json,txt,qss
source.exclude_exts = spec,md,yml,yaml,log
source.exclude_dirs = dist,build,.git,.github,__pycache__,tests
version = 1.0
orientation = portrait
fullscreen = 0

# 纯 Python / 有 Android wheel 的依赖。pandas 已用本地 pandas_compat 替代，不在此列。
requirements = pyside6,shiboken6,numpy,requests,urllib3,beautifulsoup4,certifi

# 网络同步开奖数据所需权限
android.permissions = INTERNET,ACCESS_NETWORK_STATE,WAKE_LOCK

# Android 目标 API
android.api = 34
android.minapi = 24
android.ndk = 26.1.10909125
android.sdk = 34

# arm64-v8a 覆盖绝大多数现代真机
android.arch = arm64-v8a

[buildozer]
log_level = 2
warn_on_root = 0
