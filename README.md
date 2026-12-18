# LottoQuant 一体化量化终端 — Android (APK) 工程

本目录把桌面版 `main_unified.py`（15924 行）移植为可用 **GitHub Actions 自动生成 APK** 的工程。
业务逻辑、模块、功能 **100% 保留**，仅做了平台适配。

---

## 一、为什么不能直接把 PyQt6 打包成 APK？

**PyQt6 官方不支持 Android。** 能把 Qt/Python 应用打进 APK 的官方工具链
（`pyside6-android-deploy` → `buildozer` → `python-for-android`）**只支持 PySide6**。
因此本工程做了三层适配：

| 层面 | 桌面版 | Android 版 | 处理方式 |
|---|---|---|---|
| GUI 框架 | PyQt6 | PySide6 | import 路径整体替换；源码全用新式枚举 + `.exec()`，`Signal` 替代 `pyqtSignal`，API 兼容 |
| pandas | 真实 pandas | `pandas_compat/`（纯 Python） | pandas 在 Android 无稳定 recipe、C 扩展无法交叉编译。源码只用到 DataFrame 有限 API，用等价纯 Python 实现替代，**调用代码零改动** |
| numpy | 真实 numpy | 官方 Android wheel | 源码的 numpy 全是数学函数，p4a 有现成 recipe |
| 数据文件 | 脚本同目录 | App 私有目录 | 首次启动从 APK assets 解压 `lotto_history.db` 和缓存到可写目录 |

**竖屏高清**：主入口 `main.py` 在启动时解除桌面版 `setMinimumSize(1100,700)` 限制、全屏适配、
开启高 DPI 像素图、为所有表格/滚动区启用惯性触摸滚动、弹窗按屏宽自适应。
Flow 锁定 `orientation=portrait`。

---

## 二、目录结构

```
android_app/
├── main.py                    # Android 入口：数据解压 + 竖屏高清 + 触摸滚动 + 启动
├── main_unified.py            # 业务主程序（由桌面版转换 import 而来，逻辑未改）
├── pandas_compat/             # 纯 Python DataFrame 兼容层
│   ├── __init__.py
│   └── core.py
├── assets/
│   ├── lotto_history.db       # 开奖数据库（64KB）
│   └── optimize_cache.pkl     # 穷举缓存（54MB）
├── tools/
│   └── build_android.py       # APK 构建编排脚本
├── .github/workflows/
│   └── build-apk.yml          # GitHub Actions 自动构建配置
├── pysidedeploy.spec          # deploy 工具配置（参考）
├── buildozer.spec             # buildozer 配置（参考）
└── README.md
```

> 实际构建时，`tools/build_android.py` 会把 `main.py`、`main_unified.py`、
> `pandas_compat/`、`assets/` 暂存到 `build/android/app/`，再由 deploy 工具
> 生成正式的 `pysidedeploy.spec` / `buildozer.spec` 并注入本项目依赖后编译。

---

## 三、用 GitHub 自动生成 APK（推荐）

### 步骤 1：新建 GitHub 仓库并上传本目录

```bash
cd android_app
git init
git add .
git commit -m "LottoQuant Android build"
git remote add origin https://github.com/<你的用户名>/<仓库名>.git
git branch -M main
git push -u origin main
```

### 步骤 2：等待 Actions 自动构建

推送后打开仓库页面 → **Actions** 标签 → 点击正在运行的 `Build Android APK`。
首次构建需下载 NDK/SDK、交叉编译依赖，约 **20–40 分钟**。

### 步骤 3：下载 APK

构建成功后，在该次运行页面底部 **Artifacts** 区域下载
`LottoQuant-APK-arm64-v8a`，解压得到 `.apk` 文件。

### 步骤 4：安装到手机

- 把 APK 传到安卓手机（arm64-v8a，绝大多数现代机型），点击安装；
- 需在系统设置中允许「安装未知来源应用」；
- 首次启动会从 APK 解压 54MB 缓存到 App 私有目录，稍等几秒属正常。

触发方式：每次 `push` 到 main/master 自动构建，也可在 Actions 页面手动点 **Run workflow**。

---

## 四、本地构建（可选，仅 Linux / WSL / macOS）

`pyside6-android-deploy` 是技术预览，**仅支持 Linux/macOS 主机**，Windows 不能直接构建
（这也是放到 GitHub Actions 的原因）。若要在本地 Linux 构建：

1. 安装 JDK 17、Android SDK（API 35）、NDK r28c（`28.2.13676358`）、Rust、系统依赖；
2. 创建 venv 并安装：
   ```bash
   pip install PySide6==6.12.1 buildozer==1.6.0 cython==0.29.33
   REQ=$(python -c 'import PySide6,pathlib;print(pathlib.Path(PySide6.__file__).parent/"scripts"/"requirements-android.txt")')
   pip install -r "$REQ"
   ```
3. 运行：
   ```bash
   python tools/build_android.py --sdk-path $ANDROID_HOME --ndk-path $ANDROID_HOME/ndk/28.2.13676358 --arch aarch64
   ```
4. APK 输出到 `dist/`。

---

## 五、已知限制与排错

- **技术预览稳定性**：`pyside6-android-deploy` 仍在快速迭代，若构建失败，先看 Actions 日志的
  具体报错。最常见是 PySide6 / NDK / p4a 版本不匹配——本工程已按官方示例固定为
  PySide6 6.12.x + NDK r28c + API 35，除非官方变更否则无需改动。
- **首次构建很慢**：p4a 需交叉编译 numpy 等 C 库，后续因有 Actions 缓存会快很多。
- **pandas 兼容层**：已用差分测试验证与真实 pandas 在源码用到的 API 上行为一致
  （DataFrame 构造/列访问/iloc/iterrows/sort_values/to_dict/to_numeric/notna/isna/read_sql_query 等）。
  若将来新增 pandas 高级用法（groupby/merge 等），需同步扩展 `pandas_compat/core.py`。
- **网络同步**：同步开奖数据需联网，已声明 `INTERNET` 权限。爬虫用的 playwright 属于可选功能，
  未打进 APK（源码中为延迟导入，缺失时不影响主流程）。
- **返回键**：已 patch p4a 让返回键事件传给 Qt，二级弹窗可用系统返回键关闭。
- **横屏**：本工程锁定竖屏。若需横屏，把 `buildozer.spec` / workflow 注入处的
  `orientation` 改为 `landscape`。

---

## 六、验证清单（已在交付前完成）

- [x] 全部 Python 文件 `py_compile` 通过
- [x] pandas 兼容层与真实 pandas 差分测试通过（构造/iloc/iterrows/sort/to_numeric 等 14 项）
- [x] AST 全量扫描确认 `pd.*` 调用零遗漏
- [x] 确认 `.exec()` / `Qt.WindowType.*` 等 PySide6 兼容写法
- [x] 数据库/缓存已放入 assets
- [ ] APK 真机构建（需在 GitHub Actions 环境完成——Windows 本地无法构建）
