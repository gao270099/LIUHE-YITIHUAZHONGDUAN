import sys
import os
import re
import json
import time
import calendar
import sqlite3
import pickle
import urllib3
import pandas_compat as pd
import numpy as np
from datetime import datetime, time, date
from bs4 import BeautifulSoup

# 禁用 requests 自签名证书警告
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

from PySide6.QtWidgets import (
    QApplication, QLayout, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QTabWidget, QTableWidget, QTableWidgetItem, QLabel, QComboBox,
    QPushButton, QDoubleSpinBox, QSpinBox, QCheckBox, QGroupBox,
    QHeaderView, QMessageBox, QTextEdit, QSplitter, QFileDialog, QDialog,
    QLineEdit, QSizePolicy, QFrame, QStackedWidget, QScrollArea, QGridLayout, QTabBar,
    QAbstractItemView, QScroller, QScrollerProperties, QToolButton,
    QPlainTextEdit, QAbstractScrollArea
)
from PySide6.QtCore import (Qt, QThread, Signal, QTimer, QObject, QSize, QEvent,
                            QRect, QPoint, QDateTime)
from PySide6.QtGui import QColor, QFont, QIntValidator, QPainter, QFontMetrics

# ============================================================================
# 【移动端排版开关】Android/竖屏手机启用独立的移动端布局：
#   - 顶栏按行折行，不再把 1100px 桌面宽度硬塞进手机
#   - 取消 232px 固定侧边栏，改为「分类胶囊 + 页面胶囊」两级横向导航
#   - 页面整体套 QScrollArea，表格改为横向像素滑动，避免列被压成 "20..."
# 桌面端（含 EXE）行为完全不变；可用 LQ_MOBILE_LAYOUT=1 在桌面预览手机布局。
# ============================================================================
IS_MOBILE = ("android" in sys.platform.lower()
             or bool(os.environ.get("ANDROID_ARGUMENT"))
             or os.environ.get("LQ_MOBILE_LAYOUT", "") == "1")


# ============================================================================
# 【移动端展示层 v7】手机竖屏专用排版引擎
#   设计原则：
#     1. 业务层零改动：桌面页面 / 表格 / 计算全部照常构建，移动端只重排「展示层」。
#     2. 不再把 1100px 桌面布局硬塞进 412px：
#        - 解除全部固定/最小宽度，长文本标签一律自动折行；
#        - 横向控件行 → FlowLayout 自动折行（杜绝横向溢出与文字被裁）；
#        - QTabWidget → 顶部可折行胶囊按钮（不再需要横向拖动）；
#        - 横向 QSplitter → 纵向堆叠；
#        - QGroupBox 超长标题 → 移入框内可折行标题；
#        - 宽表 → 一行一张卡片 + 二级穿透详情页。
#     3. 稳定性优先：滚动容器不再手工 setFixedWidth/setFixedHeight
#        （消除 resize 死循环 / ANR / 滑动闪退），纵向滚动条宽度固定为 0
#        （消除滚动条出现与消失造成的宽度抖动）。
# ============================================================================
QWIDGETSIZE_MAX = 16777215


# ============================================================================
# 【v8 文本净化】安卓字体缺 emoji / 装饰符号字形（显示成 ☒ 方框），统一剔除或替换。
#   只影响"显示"，不改动任何业务数据；中文、ASCII、常用符号全部保留。
# ============================================================================
_KEEP_CHARS = set("·…—～–‘’“”°±×÷≈≤≥→←↑↓↔■□●○◆◇★☆√×「」『』【】（）《》、。，：；！？")
_REPLACE_CHARS = {
    "➔": "→", "➜": "→", "⟶": "→", "⟹": "→", "➡": "→",
    "✔": "√", "✅": "√", "☑": "√",
    "✘": "×", "❌": "×", "✖": "×",
    "⚠": "!", "⛔": "!", "⚡": "", "★": "★",
    "‰": "%", "　": " ",
}
_DROP_RANGES = (
    (0x200B, 0x200F), (0x2028, 0x202F), (0x2060, 0x206F), (0x20D0, 0x20FF),
    (0x2190, 0x21FF),   # 箭头：保留（下方单独放行）
)


def _clean_text(text):
    """去掉安卓缺字形的 emoji / 装饰符号，保留全部中文与 ASCII 信息。"""
    if text is None:
        return ""
    s = str(text)
    if not s:
        return ""
    out = []
    for ch in s:
        o = ord(ch)
        if o < 128:
            out.append(ch)
            continue
        rep = _REPLACE_CHARS.get(ch)
        if rep is not None:
            out.append(rep)
            continue
        if ch in _KEEP_CHARS:
            out.append(ch)
            continue
        if (0x3000 <= o <= 0x303F or 0x4E00 <= o <= 0x9FFF
                or 0xFF00 <= o <= 0xFFEF or 0x00A0 <= o <= 0x00FF
                or 0x2460 <= o <= 0x24FF or 0x25A0 <= o <= 0x25FF):
            out.append(ch)
            continue
        if 0x2190 <= o <= 0x21FF:
            out.append(ch)
            continue
        if ch in ("\n", "\t"):
            out.append(ch)
            continue
        # 其余（emoji / 变体选择符 / 零宽连接符 / 杂项符号）一律丢弃
    res = "".join(out)
    res = re.sub(r"[ \t]{2,}", " ", res)
    return res.strip()


def _is_native(widget):
    """该控件是否属于「手机原生布局」页面（首页 / 模块二级页），原生页不做自动重排。"""
    p = widget
    while p is not None:
        try:
            if p.property("_lq_native"):
                return True
        except Exception:
            pass
        try:
            p = p.parentWidget()
        except Exception:
            return False
    return False


def _readable(color_name, fallback="#CBD5E1"):
    """表格里过暗的字色在手机深色底上看不见，统一提亮到可读亮度。"""
    try:
        c = QColor(color_name)
        if not c.isValid():
            return fallback
        lum = (0.299 * c.red() + 0.587 * c.green() + 0.114 * c.blue()) / 255.0
        return color_name if lum >= 0.45 else fallback
    except Exception:
        return fallback


def _soft_break(text):
    """在文本中部找一个自然断点（标点优先），找不到则取中点。"""
    n = len(text)
    if n < 4:
        return -1
    mid = n // 2
    marks = " ，、/｜|：:】)》·—-"
    best = -1
    for off in range(0, max(3, n // 4)):
        for pos in (mid - off, mid + off):
            if 2 <= pos <= n - 2 and text[pos] in marks:
                best = pos + 1
                break
        if best > 0:
            break
    return best if best > 0 else mid


def _esc(text):
    try:
        import html
        return html.escape(str(text), quote=False).replace("\n", "<br>")
    except Exception:
        return str(text).replace("<", "&lt;").replace(">", "&gt;")


def _now():
    """当前秒数（高精度）。

    【注意】本文件顶部 `from datetime import time` 会把标准库 time 模块覆盖掉，
    直接写 time.monotonic() 会抛 AttributeError —— 这里统一走 Qt 的时钟。
    """
    try:
        return QDateTime.currentMSecsSinceEpoch() / 1000.0
    except Exception:
        return 0.0


def _ptr(obj):
    """稳定的 C++ 对象身份。

    Python 的 id() 会被复用：镜像被回收后，新建对象的 id 可能与旧对象相同，
    mirror_tables 就会把「已销毁的镜像」当成匹配项去访问 → 随机段错误闪退。
    这里改用 C++ 侧指针，销毁后不会复用。
    """
    try:
        import shiboken6
        return shiboken6.getCppPointer(obj)[0]
    except Exception:
        return id(obj)


def _install_tap(widget, callback, threshold=12):
    """把「按下即触发」改成真正的点击判定。

    【v10 关键修复】入口卡片 / 数据卡片原来在 mousePressEvent 里直接跳转或弹窗，
    手指一碰屏幕就切页 —— 根本没法滑动；而且切页时 QScroller 还握着手势状态，
    是「进入页面后一滑就闪退」的直接诱因。

    现在：按下只记录起点；抬起时位移 <= threshold 且时长 < 0.6s 才算点击。
    """
    state = {"pos": None, "t": 0.0}

    def _pt(ev):
        try:
            return ev.position().toPoint()
        except Exception:
            try:
                return ev.pos()
            except Exception:
                return None

    def press(ev):
        state["pos"] = _pt(ev)
        state["t"] = _now()
        try:
            ev.ignore()  # 不吞事件，交给外层滚动容器
        except Exception:
            pass

    def release(ev):
        p0 = state["pos"]
        state["pos"] = None
        if p0 is None:
            return
        p1 = _pt(ev)
        if p1 is None:
            return
        try:
            moved = (p1 - p0).manhattanLength()
        except Exception:
            moved = 999
        try:
            ev.ignore()
        except Exception:
            pass
        if moved <= threshold and (_now() - state["t"]) < 0.6:
            try:
                callback()
            except Exception:
                pass

    widget.mousePressEvent = press
    widget.mouseReleaseEvent = release


# ============================================================================
# 【v11 手机端设计令牌】版式 / 配色 / 字体 / 卡片形式统一对齐参考图：
#   深墨蓝底 + 单层圆角描边卡片 + 蓝色标题 + 蓝/绿实心按钮 + 图标化底栏。
#   桌面端完全不受影响（这些常量只在 IS_MOBILE 分支里使用）。
# ============================================================================
M_BG = "#0A0E17"        # 页面底色
M_CARD = "#0F1622"      # 卡片底
M_CARD2 = "#131B29"     # 卡片内层 / 输入框 / 图标块
M_LINE = "#1E2A3A"      # 卡片描边
M_LINE2 = "#27344A"     # 输入框描边
M_TXT = "#F1F5F9"       # 主文字
M_TXT2 = "#9AA7B8"      # 次文字
M_TXT3 = "#64748B"      # 弱文字
M_BLUE = "#2E7BFF"      # 主按钮 / 选中态
M_BLUE_T = "#4BA3FF"    # 标题蓝
M_GREEN = "#1FA971"     # 次按钮 / 同步
M_AMBER = "#F5A524"     # 强调（赔率 / 开奖信息）
M_RED = "#E5484D"
M_RADIUS = 16
M_FONT = ("'Microsoft YaHei','PingFang SC','Noto Sans CJK SC',"
          "'Source Han Sans SC','Segoe UI',sans-serif")


def _mix(c1, c2, k):
    """把 c2 以 k 的比例混进 c1，返回 #RRGGBB（用于图标块的淡色底）。"""
    try:
        a, b = QColor(c1), QColor(c2)
        if not a.isValid() or not b.isValid():
            return c1
        r = int(a.red() + (b.red() - a.red()) * k)
        g = int(a.green() + (b.green() - a.green()) * k)
        bl = int(a.blue() + (b.blue() - a.blue()) * k)
        return QColor(r, g, bl).name()
    except Exception:
        return c1


# ---------------------------------------------------------------------------
# 矢量图标：安卓字体没有 emoji 字形（显示成方框），全部用 QPainter 画线稿。
# ---------------------------------------------------------------------------
import math as _math
from PySide6.QtCore import QRectF, QPointF
from PySide6.QtGui import QPen, QPolygonF, QPainterPath


def _ic_bolt(p, s, col):
    pts = [(0.60, 0.04), (0.16, 0.56), (0.45, 0.56), (0.36, 0.96),
           (0.84, 0.42), (0.55, 0.42), (0.66, 0.04)]
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(col)
    p.drawPolygon(QPolygonF([QPointF(x * s, y * s) for x, y in pts]))


def _ic_refresh(p, s, col):
    m = s * 0.17
    d = s - 2 * m
    p.drawArc(QRectF(m, m, d, d), 60 * 16, -285 * 16)
    a = _math.radians(60 - 285)
    cx = cy = s / 2.0
    rad = d / 2.0
    ex, ey = cx + rad * _math.cos(a), cy - rad * _math.sin(a)
    dx, dy = _math.sin(a), _math.cos(a)          # 顺时针切线方向
    px, py = -dy, dx
    for sign in (1, -1):
        p.drawLine(QPointF(ex, ey),
                   QPointF(ex - dx * s * 0.20 + px * sign * s * 0.15,
                           ey - dy * s * 0.20 + py * sign * s * 0.15))


def _ic_dots(p, s, col):
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(col)
    for y in (0.20, 0.50, 0.80):
        p.drawEllipse(QRectF(0.40 * s, (y - 0.09) * s, 0.20 * s, 0.18 * s))


def _ic_dot(p, s, col):
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(col)
    p.drawEllipse(QRectF(0.28 * s, 0.28 * s, 0.44 * s, 0.44 * s))


def _ic_home(p, s, col):
    path = QPainterPath()
    path.moveTo(0.50 * s, 0.12 * s)
    path.lineTo(0.08 * s, 0.50 * s)
    path.lineTo(0.24 * s, 0.50 * s)
    path.lineTo(0.24 * s, 0.86 * s)
    path.lineTo(0.76 * s, 0.86 * s)
    path.lineTo(0.76 * s, 0.50 * s)
    path.lineTo(0.92 * s, 0.50 * s)
    path.closeSubpath()
    p.drawPath(path)


def _ic_data(p, s, col):
    p.drawRoundedRect(QRectF(0.10 * s, 0.16 * s, 0.80 * s, 0.68 * s), 0.10 * s, 0.10 * s)
    p.drawLine(QPointF(0.10 * s, 0.40 * s), QPointF(0.90 * s, 0.40 * s))
    p.drawLine(QPointF(0.10 * s, 0.62 * s), QPointF(0.90 * s, 0.62 * s))
    p.drawLine(QPointF(0.40 * s, 0.16 * s), QPointF(0.40 * s, 0.84 * s))


def _ic_chart(p, s, col):
    p.drawLine(QPointF(0.12 * s, 0.86 * s), QPointF(0.88 * s, 0.86 * s))
    path = QPainterPath()
    path.moveTo(0.16 * s, 0.66 * s)
    path.lineTo(0.38 * s, 0.42 * s)
    path.lineTo(0.56 * s, 0.58 * s)
    path.lineTo(0.84 * s, 0.20 * s)
    p.drawPath(path)
    p.drawLine(QPointF(0.84 * s, 0.20 * s), QPointF(0.66 * s, 0.20 * s))
    p.drawLine(QPointF(0.84 * s, 0.20 * s), QPointF(0.84 * s, 0.38 * s))


def _ic_diamond(p, s, col):
    path = QPainterPath()
    path.moveTo(0.50 * s, 0.10 * s)
    path.lineTo(0.90 * s, 0.42 * s)
    path.lineTo(0.50 * s, 0.90 * s)
    path.lineTo(0.10 * s, 0.42 * s)
    path.closeSubpath()
    p.drawPath(path)
    p.drawLine(QPointF(0.10 * s, 0.42 * s), QPointF(0.90 * s, 0.42 * s))


def _ic_target(p, s, col):
    p.drawEllipse(QRectF(0.08 * s, 0.08 * s, 0.84 * s, 0.84 * s))
    p.drawEllipse(QRectF(0.30 * s, 0.30 * s, 0.40 * s, 0.40 * s))
    p.setPen(Qt.PenStyle.NoPen)
    p.setBrush(col)
    p.drawEllipse(QRectF(0.43 * s, 0.43 * s, 0.14 * s, 0.14 * s))


def _ic_calendar(p, s, col):
    p.drawRoundedRect(QRectF(0.10 * s, 0.20 * s, 0.80 * s, 0.68 * s), 0.10 * s, 0.10 * s)
    p.drawLine(QPointF(0.10 * s, 0.44 * s), QPointF(0.90 * s, 0.44 * s))
    p.drawLine(QPointF(0.32 * s, 0.08 * s), QPointF(0.32 * s, 0.28 * s))
    p.drawLine(QPointF(0.68 * s, 0.08 * s), QPointF(0.68 * s, 0.28 * s))


def _ic_shield(p, s, col):
    path = QPainterPath()
    path.moveTo(0.50 * s, 0.08 * s)
    path.lineTo(0.86 * s, 0.22 * s)
    path.lineTo(0.86 * s, 0.50 * s)
    path.cubicTo(0.86 * s, 0.74 * s, 0.68 * s, 0.88 * s, 0.50 * s, 0.94 * s)
    path.cubicTo(0.32 * s, 0.88 * s, 0.14 * s, 0.74 * s, 0.14 * s, 0.50 * s)
    path.lineTo(0.14 * s, 0.22 * s)
    path.closeSubpath()
    p.drawPath(path)


def _ic_list(p, s, col):
    pen = p.pen()
    for y in (0.24, 0.50, 0.76):
        p.setPen(pen)
        p.drawLine(QPointF(0.36 * s, y * s), QPointF(0.90 * s, y * s))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(col)
        p.drawEllipse(QRectF(0.10 * s, (y - 0.06) * s, 0.13 * s, 0.13 * s))
    p.setPen(pen)


def _ic_grid(p, s, col):
    for r in range(2):
        for c in range(2):
            p.drawRoundedRect(
                QRectF((0.10 + 0.44 * c) * s, (0.10 + 0.44 * r) * s,
                       0.36 * s, 0.36 * s), 0.07 * s, 0.07 * s)


def _ic_compass(p, s, col):
    p.drawEllipse(QRectF(0.08 * s, 0.08 * s, 0.84 * s, 0.84 * s))
    path = QPainterPath()
    path.moveTo(0.70 * s, 0.30 * s)
    path.lineTo(0.58 * s, 0.58 * s)
    path.lineTo(0.30 * s, 0.70 * s)
    path.lineTo(0.42 * s, 0.42 * s)
    path.closeSubpath()
    p.drawPath(path)


def _ic_diag(p, s, col):
    p.drawRoundedRect(QRectF(0.10 * s, 0.10 * s, 0.80 * s, 0.80 * s), 0.09 * s, 0.09 * s)
    p.drawLine(QPointF(0.10 * s, 0.90 * s), QPointF(0.90 * s, 0.10 * s))


def _ic_trend(p, s, col):
    path = QPainterPath()
    path.moveTo(0.10 * s, 0.80 * s)
    path.lineTo(0.36 * s, 0.54 * s)
    path.lineTo(0.54 * s, 0.68 * s)
    path.lineTo(0.88 * s, 0.24 * s)
    p.drawPath(path)
    p.drawLine(QPointF(0.88 * s, 0.24 * s), QPointF(0.66 * s, 0.24 * s))
    p.drawLine(QPointF(0.88 * s, 0.24 * s), QPointF(0.88 * s, 0.46 * s))


def _ic_crown(p, s, col):
    path = QPainterPath()
    path.moveTo(0.08 * s, 0.78 * s)
    path.lineTo(0.08 * s, 0.30 * s)
    path.lineTo(0.30 * s, 0.52 * s)
    path.lineTo(0.50 * s, 0.18 * s)
    path.lineTo(0.70 * s, 0.52 * s)
    path.lineTo(0.92 * s, 0.30 * s)
    path.lineTo(0.92 * s, 0.78 * s)
    path.closeSubpath()
    p.drawPath(path)


def _ic_cpu(p, s, col):
    p.drawRoundedRect(QRectF(0.20 * s, 0.20 * s, 0.60 * s, 0.60 * s), 0.10 * s, 0.10 * s)
    for t in (0.36, 0.50, 0.64):
        p.drawLine(QPointF(t * s, 0.06 * s), QPointF(t * s, 0.20 * s))
        p.drawLine(QPointF(t * s, 0.80 * s), QPointF(t * s, 0.94 * s))
        p.drawLine(QPointF(0.06 * s, t * s), QPointF(0.20 * s, t * s))
        p.drawLine(QPointF(0.80 * s, t * s), QPointF(0.94 * s, t * s))
    p.drawEllipse(QRectF(0.41 * s, 0.41 * s, 0.18 * s, 0.18 * s))


def _ic_coin(p, s, col):
    p.drawEllipse(QRectF(0.08 * s, 0.08 * s, 0.84 * s, 0.84 * s))
    p.drawLine(QPointF(0.50 * s, 0.24 * s), QPointF(0.50 * s, 0.76 * s))
    p.drawLine(QPointF(0.33 * s, 0.36 * s), QPointF(0.67 * s, 0.36 * s))
    p.drawLine(QPointF(0.33 * s, 0.52 * s), QPointF(0.67 * s, 0.52 * s))


def _ic_chevron(p, s, col):
    path = QPainterPath()
    path.moveTo(0.34 * s, 0.16 * s)
    path.lineTo(0.68 * s, 0.50 * s)
    path.lineTo(0.34 * s, 0.84 * s)
    p.drawPath(path)


def _ic_check(p, s, col):
    path = QPainterPath()
    path.moveTo(0.14 * s, 0.52 * s)
    path.lineTo(0.40 * s, 0.78 * s)
    path.lineTo(0.86 * s, 0.24 * s)
    p.drawPath(path)


_ICON_DRAW = {
    "bolt": _ic_bolt, "refresh": _ic_refresh, "dots": _ic_dots, "dot": _ic_dot,
    "home": _ic_home, "data": _ic_data, "chart": _ic_chart, "diamond": _ic_diamond,
    "target": _ic_target, "calendar": _ic_calendar, "shield": _ic_shield,
    "list": _ic_list, "grid": _ic_grid, "compass": _ic_compass, "diag": _ic_diag,
    "trend": _ic_trend, "crown": _ic_crown, "cpu": _ic_cpu, "coin": _ic_coin,
    "chevron": _ic_chevron, "check": _ic_check,
}


class MobileIcon(QWidget):
    """手机端矢量图标控件（颜色可随时切换，供选中态使用）。"""

    def __init__(self, kind="dot", color=M_TXT, size=22, parent=None):
        super().__init__(parent)
        self._kind = kind
        self._color = color
        self._size = size
        self.setFixedSize(size, size)
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)

    def set_kind(self, kind):
        self._kind = kind
        self.update()

    def set_color(self, color):
        self._color = color
        self.update()

    def paintEvent(self, event):
        try:
            p = QPainter(self)
            p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
            s = float(self._size)
            col = QColor(self._color)
            pen = QPen(col)
            pen.setWidthF(max(1.7, s * 0.085))
            pen.setCapStyle(Qt.PenCapStyle.RoundCap)
            pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
            p.setPen(pen)
            p.setBrush(Qt.BrushStyle.NoBrush)
            fn = _ICON_DRAW.get(self._kind, _ic_dot)
            fn(p, s, col)
            p.end()
        except Exception:
            pass


# 功能页 → 图标类型（替代 emoji，彻底规避安卓缺字形）
PAGE_ICON_KIND = {
    "tab_raw_data": "list", "tab_pool": "target", "tab_num_pool": "grid",
    "tab_smart_rec": "diamond", "tab_four_zones": "compass",
    "tab_dashboard": "grid", "tab_diag_zones": "diag", "tab_plan": "trend",
    "tab_ambush": "crown", "tab_backtest": "cpu", "tab_monthly_bt": "calendar",
    "tab_pnl": "coin", "tab_live": "shield",
}

# 底栏 / 模块 → 图标类型
CAT_ICON_KIND = {
    "__home__": "home", "数据": "data", "分析": "chart",
    "策略": "diamond", "回测": "calendar", "实战": "shield",
}


def _cell_text_fast(table, row, col):
    """卡片正文用的快速读取：不取字体颜色（省掉每格一次 QBrush/QColor 构造）。"""
    txt = ""
    try:
        it = table.item(row, col)
    except Exception:
        it = None
    if it is not None:
        try:
            txt = it.text() or ""
        except Exception:
            txt = ""
    if not txt.strip():
        try:
            w = table.cellWidget(row, col)
        except Exception:
            w = None
        if w is not None:
            for getter in ("text", "currentText", "toPlainText"):
                try:
                    v = getattr(w, getter)()
                    if v:
                        txt = str(v)
                        break
                except Exception:
                    continue
    return _clean_text(txt)


def _cell_text(table, row, col):
    """读取单元格文本（含 cellWidget 里的文字），返回 (文本, 颜色)。永不返回省略内容。"""
    txt = ""
    color = "#CBD5E1"
    try:
        it = table.item(row, col)
    except Exception:
        it = None
    if it is not None:
        try:
            txt = it.text() or ""
        except Exception:
            txt = ""
        try:
            fg = it.foreground().color()
            if fg.isValid():
                color = fg.name()
        except Exception:
            pass
    if not txt.strip():
        try:
            w = table.cellWidget(row, col)
        except Exception:
            w = None
        if w is not None:
            for getter in ("text", "currentText", "toPlainText"):
                try:
                    v = getattr(w, getter)()
                    if v:
                        txt = str(v)
                        break
                except Exception:
                    continue
    return _clean_text(txt), _readable(color)


class FlowLayout(QLayout):
    """自适应折行布局：子控件按可用宽度自动换行，手机竖屏不再横向溢出。"""

    def __init__(self, parent=None, margin=0, h_spacing=6, v_spacing=6):
        super().__init__(parent)
        self._items = []
        self._h = h_spacing
        self._v = v_spacing
        self.setContentsMargins(margin, margin, margin, margin)

    def addItem(self, item):
        self._items.append(item)

    def count(self):
        return len(self._items)

    def itemAt(self, i):
        return self._items[i] if 0 <= i < len(self._items) else None

    def takeAt(self, i):
        return self._items.pop(i) if 0 <= i < len(self._items) else None

    def expandingDirections(self):
        return Qt.Orientation(0)

    def hasHeightForWidth(self):
        return True

    def heightForWidth(self, width):
        return self._do_layout(QRect(0, 0, width, 0), True)

    def setGeometry(self, rect):
        super().setGeometry(rect)
        self._do_layout(rect, False)

    def sizeHint(self):
        return self.minimumSize()

    def minimumSize(self):
        size = QSize(0, 0)
        for it in self._items:
            size = size.expandedTo(it.minimumSize())
        m = self.contentsMargins()
        return size + QSize(m.left() + m.right(), m.top() + m.bottom())

    def _do_layout(self, rect, test_only):
        m = self.contentsMargins()
        left = rect.x() + m.left()
        right = rect.right() - m.right()
        avail = max(60, right - left)
        x = left
        y = rect.y() + m.top()
        line_h = 0
        for it in self._items:
            w = it.widget()
            if w is not None and w.isHidden():
                continue
            if w is None and it.isEmpty():
                continue
            hint = it.sizeHint()
            width = min(hint.width(), avail)
            if line_h > 0 and x + width > right + 1:
                x = left
                y += line_h + self._v
                line_h = 0
            if not test_only:
                it.setGeometry(QRect(QPoint(x, y), QSize(width, hint.height())))
            x += width + self._h
            line_h = max(line_h, hint.height())
        return y + line_h + m.bottom() - rect.y()


class MobilePageScrollArea(QScrollArea):
    """手机竖屏页面容器：全宽 + 仅纵向滚动。

    - widgetResizable=True，由布局自然决定内容高度，绝不手工 setFixedHeight，
      从根上消除「滑动 → resize → 重排 → 再 resize」的死循环与闪退。
    - 纵向滚动条宽度设为 0，避免滚动条出现/消失导致视口宽度抖动。
    """

    def __init__(self, page_widget, parent=None):
        super().__init__(parent)
        self.setFrameShape(QFrame.Shape.NoFrame)
        self.setWidgetResizable(True)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        self.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        self.setStyleSheet(
            ("QScrollArea{background:%s;border:none;}" % M_BG)
            + "QScrollBar:vertical{width:0px;margin:0;background:transparent;}"
            + "QScrollBar::handle:vertical{background:transparent;}"
            + "QScrollBar::add-line:vertical,QScrollBar::sub-line:vertical{height:0;}"
        )
        try:
            # 【关键】必须带选择器：无选择器的样式表会被 Qt 继承给所有子控件，
            # 会把卡片边框/背景/字段样式全部覆盖成一片灰。
            vp = self.viewport()
            vp.setObjectName("lqPageViewport")
            vp.setStyleSheet("QWidget#lqPageViewport{background:%s;border:none;}" % M_BG)
        except Exception:
            pass
        self.setWidget(page_widget)
        try:
            # 页面自身也要深色底：模块二级页不走页面循环，没有单独设过 palette，
            # 否则会透出系统浅色背景（整片白）。
            pal = page_widget.palette()
            pal.setColor(page_widget.backgroundRole(), QColor(M_BG))
            page_widget.setPalette(pal)
            page_widget.setAutoFillBackground(True)
        except Exception:
            pass
        self._last_touch = 0.0
        try:
            QScroller.grabGesture(self.viewport(), QScroller.ScrollerGestureType.TouchGesture)
        except Exception:
            pass
        try:
            # 【v9】滚动手感：关闭越界回弹（安卓上回弹拖拽最容易造成「滑一下就卡住」），
            # 60fps + 更跟手的减速度，并允许点击穿透（否则点卡片会被手势吞掉）。
            sc = QScroller.scroller(self.viewport())
            if sc is not None:
                # 【v10 回退】上一版把 DecelerationFactor / DragStartDistance /
                # MaximumClickThroughVelocity / OvershootScrollTime 也改了，
                # 其中 DragStartDistance≈0 会让任何抖动都被判成拖拽，
                # MaximumClickThroughVelocity=0 会彻底吞掉点击，
                # 在真机上表现为「滑不动 + 点卡片没反应 + 偶发崩溃」。
                # 这里只保留两项安全改动：60fps + 关闭越界回弹。
                props = QScrollerProperties()
                props.setScrollMetric(
                    QScrollerProperties.ScrollMetric.FrameRate,
                    QScrollerProperties.FrameRates.Fps60)
                props.setScrollMetric(
                    QScrollerProperties.ScrollMetric.OvershootDragResistanceFactor, 0.0)
                props.setScrollMetric(
                    QScrollerProperties.ScrollMetric.OvershootScrollDistanceFactor, 0.0)
                sc.setScrollerProperties(props)
        except Exception:
            pass
        # 【v9】记录用户最后一次触摸/滚轮时间：正在滑动时严禁重建任何控件，
        # 否则内容高度突变会让 QScroller 的惯性滚动卡死（滑不动）甚至崩溃。
        try:
            self.viewport().installEventFilter(self)
            self.installEventFilter(self)
        except Exception:
            pass

    def eventFilter(self, obj, event):
        try:
            t = event.type()
            # 只认「用户真实操作」：触摸 / 滚轮 / 鼠标按键。
            # 不能把 Scroll / MouseMove 算进来 —— 布局过程自身也会产生这些事件，
            # 会把页面永久判定成「忙」，导致重排和卡片永远不执行。
            if t in (QEvent.Type.TouchBegin, QEvent.Type.TouchUpdate,
                     QEvent.Type.TouchEnd, QEvent.Type.Wheel,
                     QEvent.Type.MouseButtonPress, QEvent.Type.MouseButtonRelease):
                self._last_touch = _now()
        except Exception:
            pass
        return False

    def is_busy(self, quiet=2.0):
        """用户是否正在（刚）操作这个页面。"""
        try:
            return (_now() - self._last_touch) < quiet
        except Exception:
            return False

    def reflow(self):
        """兼容旧调用：v8 起布局自适应，无需手工重算高度。"""
        try:
            w = self.widget()
            if w is not None:
                w.adjustSize()
        except Exception:
            pass


class MobileRowDetailDialog(QDialog):
    """手机端「二级页面」：整屏展示某一行的**全部**字段，点任意字段触发原表穿透信号。

    不复制任何业务逻辑——只把该行数据以可读方式呈现，并把点击转发给源
    QTableWidget 的 cellClicked / cellDoubleClicked，由原有槽函数打开真正的穿透弹窗。
    """

    def __init__(self, source_table, row, parent=None):
        super().__init__(parent)
        self._src = source_table
        self._row = row
        self.setWindowTitle("详情 · 穿透")
        self.setStyleSheet(
            "QDialog{background:%s;}" % M_BG
            + "QLabel{color:%s;font-family:%s;}" % (M_TXT, M_FONT)
        )
        lay = QVBoxLayout(self)
        lay.setContentsMargins(12, 10, 12, 10)
        lay.setSpacing(8)

        head = QHBoxLayout()
        title = QLabel(f"第 {row + 1} 条记录 · 全部字段")
        title.setStyleSheet("color:%s;font-size:17px;font-weight:900;" % M_BLUE_T)
        title.setWordWrap(True)
        head.addWidget(title, 1)
        close = QPushButton("关闭")
        close.setObjectName("drawer_close")
        close.setFixedHeight(36)
        close.clicked.connect(self.reject)
        head.addWidget(close)
        lay.addLayout(head)

        tip = QLabel("点击下方任意字段，即可触发该字段的穿透分析")
        tip.setStyleSheet("color:%s;font-size:12px;" % M_TXT2)
        tip.setWordWrap(True)
        lay.addWidget(tip)

        holder = QScrollArea()
        holder.setWidgetResizable(True)
        holder.setFrameShape(QFrame.Shape.NoFrame)
        holder.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
        holder.setStyleSheet("QScrollArea{background:%s;border:none;}" % M_BG
                             + "QScrollBar:vertical{width:0px;}")
        try:
            vp = holder.viewport()
            vp.setObjectName("lqDetailViewport")
            vp.setStyleSheet("QWidget#lqDetailViewport{background:%s;border:none;}" % M_BG)
        except Exception:
            pass
        inner = QWidget()
        inner.setObjectName("lqDetailInner")
        inner.setStyleSheet("QWidget#lqDetailInner{background:%s;}" % M_BG)
        il = QVBoxLayout(inner)
        il.setContentsMargins(0, 0, 0, 0)
        il.setSpacing(8)

        ncol = source_table.columnCount()
        for c in range(ncol):
            hi = source_table.horizontalHeaderItem(c)
            htxt = _clean_text(hi.text()) if hi is not None else f"列{c + 1}"
            vtxt, color = _cell_text(source_table, row, c)
            il.addWidget(self._field_row(c, htxt, vtxt or "—", color))
        il.addStretch()
        holder.setWidget(inner)
        lay.addWidget(holder, 1)

        self.setProperty("_lq_no_scroll", True)
        place_dialog(self, "medium")

    def _field_row(self, col, header, value, color):
        row = QFrame()
        row.setObjectName("detail_field")
        row.setStyleSheet(
            "QFrame#detail_field{background:%s;border:1px solid %s;"
            "border-radius:14px;}" % (M_CARD, M_LINE)
        )
        v = QVBoxLayout(row)
        v.setContentsMargins(14, 10, 14, 10)
        v.setSpacing(3)
        h = QLabel(header)
        h.setStyleSheet("color:%s;font-size:12px;" % M_TXT2)
        h.setWordWrap(True)
        v.addWidget(h)
        val = QLabel(value)
        val.setStyleSheet(f"color:{color};font-size:15px;font-weight:700;")
        val.setWordWrap(True)
        v.addWidget(val)
        row.setCursor(Qt.CursorShape.PointingHandCursor)
        _install_tap(row, lambda c=col: self._fire(c))
        return row

    def _fire(self, col):
        """转发到原表格，由既有槽函数执行穿透；先关闭本二级页避免叠层。"""
        src, row = self._src, self._row
        try:
            self.accept()
        except Exception:
            pass

        def emit():
            try:
                src.setCurrentCell(row, col)
            except Exception:
                pass
            for sig in ("cellClicked", "cellDoubleClicked"):
                try:
                    getattr(src, sig).emit(row, col)
                except Exception:
                    pass
        QTimer.singleShot(0, emit)


class MobileCardTable(QWidget):
    """把桌面宽表在手机上渲染成「一行一张大卡片」的纵向列表。

    - 真实 QTableWidget 保留在后台，所有计算 / 刷新 / 信号逻辑完全不变；
      本控件只是展示镜像，绝不写回数据。
    - **全部字段原样显示**，不做任何省略、不截断、不写 "另有 N 项"。
    - 每张卡片只用 2 个控件（外框 + 一个富文本标签），比逐字段建标签省 4 倍内存，
      这是手机端滑动卡顿 / OOM 闪退的主要来源。
    - 点卡片 → MobileRowDetailDialog 二级页面；分页加载（每页 20 行）。
    """

    PAGE = 20

    def __init__(self, source_table, parent=None):
        super().__init__(parent)
        self._src = source_table
        self._limit = self.PAGE
        self._sig = None
        self.setObjectName("MobileCardTable")
        self._root = QVBoxLayout(self)
        self._root.setContentsMargins(0, 0, 0, 0)
        self._root.setSpacing(10)
        self.sync(force=True)

    def _fingerprint(self):
        try:
            rows = self._src.rowCount()
            ncol = self._src.columnCount()
            head = self._src.item(0, 0).text() if (rows and ncol) else ""
            mid = self._src.item(rows // 2, 0).text() if (rows and ncol) else ""
            tail = self._src.item(rows - 1, 0).text() if (rows and ncol) else ""
            return (rows, ncol, head, mid, tail, self._limit)
        except Exception:
            return None

    def _owner_scroll(self):
        p = self.parentWidget()
        while p is not None:
            if isinstance(p, QScrollArea):
                return p
            p = p.parentWidget()
        return None

    def sync(self, force=False):
        """从源表格重读数据重建卡片（数据刷新后调用）。

        【v9】重建期间冻结重绘，并在重建后把滚动位置复位，
        避免「滑到一半内容被换掉 → 视口跳回顶部 / 惯性滚动卡死」。
        """
        sig = self._fingerprint()
        if sig is None:
            return
        if not force and sig == self._sig:
            return
        self._sig = sig
        sa = self._owner_scroll()
        pos = None
        try:
            if sa is not None:
                pos = sa.verticalScrollBar().value()
        except Exception:
            pos = None
        self.setUpdatesEnabled(False)
        try:
            self._rebuild()
        except Exception as exc:
            print(f"[mobile] card rebuild: {exc}", flush=True)
        finally:
            try:
                self.setUpdatesEnabled(True)
            except Exception:
                pass
        if sa is not None and pos is not None:
            QTimer.singleShot(0, lambda v=pos, w=sa: self._restore_scroll(w, v))

    @staticmethod
    def _restore_scroll(sa, value):
        try:
            bar = sa.verticalScrollBar()
            bar.setValue(min(value, bar.maximum()))
        except Exception:
            pass

    def _rebuild(self):
        while self._root.count():
            it = self._root.takeAt(0)
            w = it.widget()
            if w is not None:
                w.setParent(None)
                w.deleteLater()
        try:
            rows = self._src.rowCount()
            ncol = self._src.columnCount()
        except Exception:
            return
        if rows <= 0:
            empty = QLabel("（暂无数据，可点右上角「同步」或「导入」）")
            empty.setStyleSheet("color:%s;font-size:13px;padding:16px 6px;" % M_TXT2)
            empty.setWordWrap(True)
            self._root.addWidget(empty)
            return

        headers = []
        for c in range(ncol):
            hi = self._src.horizontalHeaderItem(c)
            headers.append(_clean_text(hi.text()) if hi is not None else f"列{c + 1}")

        shown = min(self._limit, rows)
        for r in range(shown):
            self._root.addWidget(self._make_card(r, headers))
        if shown < rows:
            more = QPushButton(f"加载更多（已显示 {shown} / {rows} 条）")
            more.setObjectName("card_more")
            more.setFixedHeight(40)
            more.clicked.connect(self._more)
            self._root.addWidget(more)

    def _more(self):
        self._limit += self.PAGE
        self.sync(force=True)

    def _card_texts(self, row, headers):
        """整张卡片拆成「标题 + 正文明细」两段纯文本。

        【v9】不再用富文本 QLabel：每个富文本标签内部都是一个 QTextDocument，
        折行布局在手机上极慢（滑动掉帧、偶发卡死），纯文本标签开销只有几分之一。
        """
        vals = [_cell_text_fast(self._src, row, c) for c in range(len(headers))]
        title_bits = [t for t in vals if t][:2]
        title = " · ".join(title_bits) if title_bits else f"第 {row + 1} 条"
        lines = []
        for c, txt in enumerate(vals):
            if not txt:
                continue
            lines.append(f"{headers[c]}：{txt}")
        lines.append("点击查看详情 / 穿透")
        return title, "\n".join(lines)

    def _make_card(self, row, headers):
        card = QFrame()
        card.setObjectName("MCard")
        cv = QVBoxLayout(card)
        cv.setContentsMargins(16, 14, 16, 14)
        cv.setSpacing(6)

        title, body = self._card_texts(row, headers)
        tl = QLabel(title)
        tl.setTextFormat(Qt.TextFormat.PlainText)
        tl.setWordWrap(True)
        tl.setStyleSheet("color:%s;font-size:16px;font-weight:800;" % M_TXT)
        tl.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        bl = QLabel(body)
        bl.setTextFormat(Qt.TextFormat.PlainText)
        bl.setWordWrap(True)
        bl.setStyleSheet("color:%s;font-size:13px;" % M_TXT2)
        bl.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        for lab in (tl, bl):
            try:
                lab.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
            except Exception:
                pass
            cv.addWidget(lab)

        card.setCursor(Qt.CursorShape.PointingHandCursor)
        _install_tap(card, lambda r=row: self._open_detail(r))
        return card

    def _open_detail(self, row):
        try:
            dlg = MobileRowDetailDialog(self._src, row, self.window())
            dlg.exec()
        except Exception:
            pass


def _find_table_layout(table):
    """找到表格所在的父布局与索引，便于在原位插入卡片镜像。"""
    parent = table.parentWidget()
    if parent is None:
        return None, -1
    lay = parent.layout()
    if lay is None:
        return None, -1
    for i in range(lay.count()):
        it = lay.itemAt(i)
        if it is not None and it.widget() is table:
            return lay, i
    return None, -1


class MobileRelayout:
    """把桌面页面整体重排成手机竖屏布局（纯展示层，不动业务逻辑）。"""

    # ---------- 入口 ----------
    @classmethod
    def apply(cls, root, avail=380, mirror_tables=True, pills=True):
        try:
            if root is None or _is_native(root):
                return
            cls._normalize_widgets(root, avail)
            cls._wrap_hboxes(root, avail)
            cls._splitters(root)
            if pills:
                cls._tabs_to_pills(root)
            cls.release_inner_scrollers(root)
            if mirror_tables:
                cls.mirror_tables(root)
            cls._shrink_minwidth(root, avail)
        except Exception as exc:
            print(f"[mobile] relayout: {exc}", flush=True)

    # ---------- 控件规范化 ----------
    @classmethod
    def _scope_container_sheet(cls, w):
        """容器上「无选择器」的样式表会被 Qt 继承给全部子控件，造成框套框 / 卡片被吞。

        这里统一改写成带 ID 选择器的形式：容器自己样式不变，子控件不再被污染。
        """
        try:
            ss = (w.styleSheet() or "").strip()
            if not ss or "{" in ss:
                return
            if not w.findChildren(QWidget):
                return
            if isinstance(w, (QLabel, QPushButton, QLineEdit, QComboBox,
                              QSpinBox, QDoubleSpinBox, QCheckBox, QTextEdit)):
                return
            name = w.objectName()
            if not name:
                name = "lqScope%d" % cls._scope_seq
                cls._scope_seq += 1
                w.setObjectName(name)
            w.setStyleSheet("QWidget#%s{%s}" % (name, ss))
        except Exception:
            pass

    _scope_seq = 0

    @classmethod
    def _normalize_widgets(cls, root, avail):
        widgets = [root] + root.findChildren(QWidget)
        for w in widgets:
            try:
                cls._scope_container_sheet(w)
            except Exception:
                pass
            if w is root:
                # 根控件（弹窗 / 页面）本身保持 place_dialog 设定的最大尺寸，
                # 否则内容会把弹窗重新撑出手机屏。
                continue
            try:
                if w.minimumWidth() > 0:
                    w.setMinimumWidth(0)
                if w.maximumWidth() < QWIDGETSIZE_MAX:
                    w.setMaximumWidth(QWIDGETSIZE_MAX)
            except Exception:
                continue
            try:
                if isinstance(w, QLabel):
                    cls._fix_label(w)
                elif isinstance(w, QPushButton):
                    cls._fix_button(w)
                elif isinstance(w, QComboBox):
                    cls._shrink_combo(w, avail)
                elif isinstance(w, (QGroupBox, QFrame)):
                    # 桌面端给分组框/面板写死的最小高度，在手机上会撑出大片空白
                    if w.minimumHeight() > 0:
                        w.setMinimumHeight(0)
                    if w.maximumHeight() < QWIDGETSIZE_MAX:
                        w.setMaximumHeight(QWIDGETSIZE_MAX)
                    if isinstance(w, QGroupBox):
                        cls._group_title(w)
            except Exception as exc:
                print(f"[mobile] normalize {w.__class__.__name__}: {exc}", flush=True)

    @staticmethod
    def _fix_label(lbl):
        txt = lbl.text() or ""
        if lbl.property("_lq_cleaned") != txt:
            if txt:
                lbl.setText(_clean_text(txt))
            lbl.setProperty("_lq_cleaned", lbl.text())
        lbl.setWordWrap(True)
        if lbl.minimumHeight() > 0:
            lbl.setMinimumHeight(0)
        if lbl.maximumHeight() < QWIDGETSIZE_MAX:
            lbl.setMaximumHeight(QWIDGETSIZE_MAX)
        sp = lbl.sizePolicy()
        if sp.verticalPolicy() == QSizePolicy.Policy.Fixed:
            lbl.setSizePolicy(sp.horizontalPolicy(), QSizePolicy.Policy.Preferred)
        if sp.horizontalPolicy() == QSizePolicy.Policy.Fixed:
            lbl.setSizePolicy(QSizePolicy.Policy.Preferred, sp.verticalPolicy())

    @classmethod
    def _fix_button(cls, btn):
        txt = btn.text() or ""
        if btn.property("_lq_cleaned") != txt:
            if txt:
                btn.setText(_clean_text(txt))
            btn.setProperty("_lq_cleaned", btn.text())
        cls._wrap_button(btn)

    @staticmethod
    def _shrink_combo(cb, avail):
        """下拉框按内容长度算宽度时会把整行撑爆手机屏，改为最小内容长度 + 上限。"""
        policy = None
        for name in ("AdjustToMinimumContentsLengthWithIcon",
                     "AdjustToMinimumContentsLength"):
            policy = getattr(QComboBox.SizeAdjustPolicy, name, None)
            if policy is not None:
                break
        if policy is not None:
            cb.setSizeAdjustPolicy(policy)
        try:
            cb.setMinimumContentsLength(6)
        except Exception:
            pass
        try:
            if cb.maximumWidth() > avail:
                cb.setMaximumWidth(avail)
        except Exception:
            pass

    @classmethod
    def _shrink_minwidth(cls, root, avail):
        """兜底：仍把页面撑宽的控件逐个压缩（晚于重排创建的控件也能被覆盖）。"""
        for w in [root] + root.findChildren(QWidget):
            try:
                if w.isHidden():
                    continue
                if w.minimumSizeHint().width() <= avail:
                    continue
            except Exception:
                continue
            try:
                if isinstance(w, QLabel):
                    w.setWordWrap(True)
                    w.setMinimumWidth(0)
                elif isinstance(w, QComboBox):
                    cls._shrink_combo(w, avail)
                elif isinstance(w, QPushButton):
                    cls._wrap_button(w)
                    w.setMinimumWidth(0)
                elif isinstance(w, (QLineEdit, QSpinBox, QDoubleSpinBox)):
                    w.setMinimumWidth(0)
                    w.setMaximumWidth(avail)
                else:
                    w.setMinimumWidth(0)
            except Exception:
                pass

    @staticmethod
    def _wrap_button(btn):
        txt = btn.text() or ""
        if "\n" in txt or len(txt) <= 14:
            return
        if btn.property("_lq_orig") == txt:
            return
        cut = _soft_break(txt)
        if cut <= 0 or cut >= len(txt):
            return
        btn.setProperty("_lq_orig", txt)
        btn.setText(txt[:cut] + "\n" + txt[cut:])

    @staticmethod
    def _group_title(gb):
        title = gb.title() or ""
        if not title:
            return
        clean = _clean_text(title)
        if gb.property("_lq_title_done"):
            return
        lay = gb.layout()
        if lay is None:
            return
        if len(clean) <= 14:
            gb.setTitle(clean)
            gb.setProperty("_lq_title_done", True)
            return
        lbl = QLabel(clean)
        lbl.setWordWrap(True)
        lbl.setStyleSheet(
            "color:#93C5FD;font-size:13px;font-weight:800;padding:0 2px 6px 2px;")
        lay.insertWidget(0, lbl)
        gb.setTitle("")
        gb.setProperty("_lq_title_done", True)

    # ---------- 横向行 → 折行 ----------
    @classmethod
    def _iter_layouts(cls, lay):
        yield lay
        for i in range(lay.count()):
            it = lay.itemAt(i)
            if it is None:
                continue
            sub = it.layout()
            if sub is not None:
                for x in cls._iter_layouts(sub):
                    yield x

    @classmethod
    def _wrap_hboxes(cls, root, avail):
        targets = []
        widgets = [root] + root.findChildren(QWidget)
        for w in widgets:
            lay = w.layout()
            if lay is None:
                continue
            for l in cls._iter_layouts(lay):
                if isinstance(l, QHBoxLayout):
                    targets.append(l)
        for lay in targets:
            try:
                cls._hbox_to_flow(lay, avail)
            except Exception:
                pass

    @staticmethod
    def _hbox_to_flow(lay, avail):
        if lay.property("_lq_flow"):
            return
        n_widgets = 0
        total = 0
        for i in range(lay.count()):
            it = lay.itemAt(i)
            if it is None:
                continue
            w = it.widget()
            if w is None:
                continue
            n_widgets += 1
            try:
                total += it.sizeHint().width()
            except Exception:
                pass
        if n_widgets < 2:
            return
        if n_widgets == 2 and total <= avail * 0.8:
            return
        items = []
        while lay.count():
            it = lay.takeAt(0)
            if it is None:
                break
            items.append(it)
        holder = QWidget()
        holder.setObjectName("FlowHolder")
        fl = FlowLayout(holder, 0, 6, 6)
        for it in items:
            w = it.widget()
            if w is not None:
                fl.addWidget(w)
                continue
            sub = it.layout()
            if sub is not None:
                fl.addLayout(sub)
        lay.setSpacing(0)
        lay.addWidget(holder)
        lay.setProperty("_lq_flow", True)

    # ---------- 横向分割器 → 纵向堆叠 ----------
    @staticmethod
    def _splitters(root):
        for sp in root.findChildren(QSplitter):
            try:
                if sp.orientation() == Qt.Orientation.Horizontal:
                    sp.setOrientation(Qt.Orientation.Vertical)
                    sp.setChildrenCollapsible(False)
            except Exception:
                pass

    # ---------- 页签 → 可折行胶囊 ----------
    @classmethod
    def _tabs_to_pills(cls, root):
        for tw in root.findChildren(QTabWidget):
            try:
                if tw.property("_lq_pills"):
                    continue
                parent = tw.parentWidget()
                pl = parent.layout() if parent is not None else None
                if pl is None:
                    continue
                idx = pl.indexOf(tw)
                if idx < 0:
                    continue
                holder = QWidget()
                holder.setObjectName("PillBar")
                names = [_clean_text(tw.tabText(i)) or f"页{i + 1}"
                         for i in range(tw.count())]
                # 标签都很短且数量不多时，用「等宽分段控件」（参考图样式）；
                # 否则退回折行胶囊，保证文字永不被截断。
                seg = 0 < len(names) <= 5 and all(len(n) <= 8 for n in names)
                if seg:
                    fl = QHBoxLayout(holder)
                    fl.setContentsMargins(4, 4, 4, 4)
                    fl.setSpacing(4)
                else:
                    fl = FlowLayout(holder, 0, 6, 6)
                btns = []
                for i, nm in enumerate(names):
                    b = QPushButton(nm)
                    b.setObjectName("pill")
                    b.setCheckable(True)
                    b.setCursor(Qt.CursorShape.PointingHandCursor)
                    b.clicked.connect(
                        lambda checked=False, k=i, t=tw: t.setCurrentIndex(k))
                    if seg:
                        b.setSizePolicy(QSizePolicy.Policy.Expanding,
                                        QSizePolicy.Policy.Fixed)
                    fl.addWidget(b)
                    btns.append(b)

                def sync(i, _btns=btns):
                    for j, b in enumerate(_btns):
                        b.setChecked(j == i)
                    try:
                        page = tw.widget(i)
                        if page is not None:
                            cls.mirror_tables(page)
                            cls.sync_cards(page)
                    except Exception:
                        pass

                tw.currentChanged.connect(sync)
                sync(tw.currentIndex())
                tw.setProperty("_lq_pills", True)
                try:
                    tw.tabBar().hide()
                except Exception:
                    pass
                pl.insertWidget(idx, holder)
            except Exception:
                pass

    # ---------- 宽表 → 卡片镜像 ----------
    @staticmethod
    def _ancestors_shown(widget, root):
        """祖先链上没有被显式隐藏（页签未激活 / 折叠区）才建镜像，省内存。"""
        p = widget.parentWidget()
        while p is not None and p is not root:
            try:
                if p.isHidden():
                    return False
            except Exception:
                return False
            p = p.parentWidget()
        return True

    @classmethod
    def mirror_tables(cls, root):
        # 已存在的镜像按「源表格」建索引，避免重复创建（定时同步时尤其重要）
        existing = {}
        for m in root.findChildren(MobileCardTable):
            try:
                existing[_ptr(m._src)] = m
            except Exception:
                pass
        tables = root.findChildren(QTableWidget)
        for tbl in tables:
            try:
                mirror = existing.get(_ptr(tbl))
                if mirror is not None:
                    try:
                        mirror.sync()
                    except Exception:
                        pass
                    try:
                        tbl.hide()
                    except Exception:
                        pass
                    continue
                if not cls._ancestors_shown(tbl, root):
                    continue
                lay, idx = _find_table_layout(tbl)
                mirror = MobileCardTable(tbl)
                placed = False
                if lay is not None:
                    lay.insertWidget(max(0, idx), mirror)
                    placed = True
                else:
                    parent = tbl.parentWidget()
                    if isinstance(parent, QSplitter):
                        try:
                            i = parent.indexOf(tbl)
                            parent.insertWidget(max(0, i), mirror)
                            placed = True
                        except Exception:
                            placed = False
                    if not placed and parent is not None and parent.layout() is not None:
                        try:
                            parent.layout().addWidget(mirror)
                            placed = True
                        except Exception:
                            placed = False
                if not placed:
                    # 找不到任何容器：降级为可读固定列宽的原表
                    fm = QFontMetrics(QFont("Microsoft YaHei", 10))
                    hdr = tbl.horizontalHeader()
                    hdr.setSectionResizeMode(QHeaderView.ResizeMode.Fixed)
                    hdr.setMinimumSectionSize(64)
                    for c in range(tbl.columnCount()):
                        ht = str(hdr.model().headerData(c, Qt.Orientation.Horizontal) or "")
                        hdr.resizeSection(c, max(68, min(170, fm.horizontalAdvance(ht) + 22)))
                    tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
                    tbl.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
                    tbl.setHorizontalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
                    tbl.setMinimumHeight(240)
                    continue
                tbl.hide()  # 真实表格保留在后台供业务逻辑读写
            except Exception as exc:
                print(f"[mobile] mirror: {exc}", flush=True)

    @classmethod
    def release_inner_scrollers(cls, root):
        """【v9】把页面内部滚动控件的手势交还给页面容器。

        页面里的 QTextEdit / 内嵌 QScrollArea 一旦 grabGesture，触摸落在它上面时
        事件就被它吃掉 → 外层页面「滑不动」。这里统一解除手势：
        文本框内容按文档高度展开、关掉内部滚动条，整页只有一层纵向滚动。
        """
        try:
            targets = root.findChildren(QAbstractScrollArea)
        except Exception:
            return
        for w in targets:
            if isinstance(w, MobilePageScrollArea):
                continue
            if not isinstance(w, (QTextEdit, QPlainTextEdit, QScrollArea)):
                continue
            try:
                if w.isHidden():
                    continue
            except Exception:
                continue
            try:
                vp = w.viewport()
            except Exception:
                vp = None
            for tgt in (vp, w):
                if tgt is None:
                    continue
                try:
                    if QScroller.hasScroller(tgt):
                        QScroller.ungrabGesture(tgt)
                except Exception:
                    pass
            if isinstance(w, (QTextEdit, QPlainTextEdit)):
                try:
                    doc = w.document()
                    doc.setTextWidth(max(220, w.viewport().width() or 340))
                    dh = int(doc.size().height()) + 14
                    if dh > 0:
                        dh = min(dh, 2600)
                        w.setMinimumHeight(dh)
                        w.setMaximumHeight(dh)
                    w.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
                    w.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAlwaysOff)
                except Exception:
                    pass

    @classmethod
    def sync_cards(cls, root):
        """只同步卡片数据，不做结构改动（切页 / 刷新后调用，开销极小）。"""
        for m in root.findChildren(MobileCardTable):
            try:
                m.sync()
            except Exception:
                pass


class _MobileDialogGuard(QObject):
    """弹窗内容常在 place_dialog 之后才构建：显示时再兜底重排 + 套纵向滚动。"""

    def __init__(self, dialog, avail):
        super().__init__(dialog)
        self._dlg = dialog
        self._avail = avail

    def eventFilter(self, obj, event):
        try:
            if event.type() == QEvent.Type.Show and not self._dlg.property("_lq_ready"):
                MobileRelayout.apply(self._dlg, avail=self._avail,
                                     mirror_tables=False, pills=True)
                if not self._dlg.property("_lq_no_scroll"):
                    make_dialog_scrollable(self._dlg)
                self._dlg.setProperty("_lq_ready", True)
                # 套滚动区后 Qt 会按内容 sizeHint 重新放大弹窗，布局稳定后再钳回屏幕内
                QTimer.singleShot(0, self._clamp)
                QTimer.singleShot(150, self._clamp)
        except Exception as exc:
            print(f"[mobile] dialog guard: {exc}", flush=True)
        return False

    def _clamp(self):
        try:
            dlg = self._dlg
            host = dlg.parentWidget()
            if host is None or host.width() <= 200:
                return
            mw, mh = host.width(), host.height()
            dlg.setMaximumSize(mw, mh)
            w = min(dlg.width(), max(240, mw - 16))
            h = min(dlg.height(), max(320, mh - 40))
            if dlg.width() > w or dlg.height() > h:
                dlg.resize(w, h)
        except Exception:
            pass


def make_dialog_scrollable(dialog):
    """把弹窗内容整体装进纵向滚动区，保证手机端长内容可以上下滑动。"""
    try:
        if dialog.property("_lq_scroll"):
            return
        old = dialog.layout()
        if old is None:
            return
        host = QWidget()
        host.setObjectName("DialogHost")
        hl = QVBoxLayout(host)
        hl.setContentsMargins(10, 10, 10, 16)
        hl.setSpacing(10)
        while old.count():
            it = old.takeAt(0)
            if it is None:
                break
            w = it.widget()
            if w is not None:
                hl.addWidget(w)
                continue
            sub = it.layout()
            if sub is not None:
                hl.addLayout(sub)
        sa = QScrollArea()
        sa.setWidgetResizable(True)
        sa.setFrameShape(QFrame.Shape.NoFrame)
        # 兜底：内容实在压不进屏宽时允许横向滚动，绝不把信息裁掉
        sa.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
        sa.setStyleSheet("QScrollArea{background:transparent;border:none;}"
                         "QScrollBar:vertical{width:0px;}"
                         "QScrollBar:horizontal{height:4px;background:transparent;}"
                         "QScrollBar::handle:horizontal{background:#334155;border-radius:2px;}")
        try:
            vp = sa.viewport()
            vp.setObjectName("lqDlgViewport")
            vp.setStyleSheet("QWidget#lqDlgViewport{background:transparent;border:none;}")
            host.setObjectName("DialogHost")
            host.setStyleSheet("QWidget#DialogHost{background:transparent;}")
        except Exception:
            pass
        sa.setWidget(host)
        old.setContentsMargins(0, 0, 0, 0)
        old.setSpacing(0)
        old.addWidget(sa)
        dialog.setProperty("_lq_scroll", True)
    except Exception:
        pass



# ============================================================================
# 【全站排版设计令牌 Typography Design Tokens】
# 统一字体/字号/颜色；数据高亮色(涨跌红绿/命中率/四区分类色)不在此列，保持原样。
# 三套规范：主标题 TITLE / 副标题 SUBTITLE / 内文 BODY。
# ============================================================================
UI_FONT = "'Microsoft YaHei', 'PingFang SC', 'Segoe UI', sans-serif"

class UITypography:
    FONT = UI_FONT
    # 主标题（页面级/分区级）：字号最大、亮白色、加粗
    TITLE_SIZE = 17
    TITLE_COLOR = "#F8FAFC"
    TITLE_WEIGHT = 800
    # 副标题：字号小于主标题、灰蓝色，与主标题明显区分
    SUB_SIZE = 12
    SUB_COLOR = "#94A3B8"
    SUB_WEIGHT = 400
    # 内文：正文基准
    BODY_SIZE = 13
    BODY_COLOR = "#E2E8F0"
    BODY_WEIGHT = 400

    @classmethod
    def title(cls, extra=""):
        return (f"font-family:{cls.FONT};font-size:{cls.TITLE_SIZE}px;"
                f"color:{cls.TITLE_COLOR};font-weight:{cls.TITLE_WEIGHT};{extra}")

    @classmethod
    def subtitle(cls, extra=""):
        return (f"font-family:{cls.FONT};font-size:{cls.SUB_SIZE}px;"
                f"color:{cls.SUB_COLOR};font-weight:{cls.SUB_WEIGHT};{extra}")

    @classmethod
    def body(cls, extra=""):
        return (f"font-family:{cls.FONT};font-size:{cls.BODY_SIZE}px;"
                f"color:{cls.BODY_COLOR};font-weight:{cls.BODY_WEIGHT};{extra}")


# 二级弹窗三档尺寸（宽, 高）：确认类 / 明细历史类 / 穿透回测表格类
UI_DIALOG_TIERS = {
    "small":  (720, 560),
    "medium": (1040, 680),
    "large":  (1280, 780),
}

def place_dialog(dialog, tier="medium"):
    """二级弹窗统一尺寸档位 + 屏幕居中，且不超出可用屏幕区域。

    手机竖屏：几乎铺满整屏（留 8px 边距），并把弹窗内所有表格改为像素级
    横滑 + 固定列宽，保证二级穿透页在 412px 屏上也能看清、能点、能滑。
    """
    try:
        scr = QApplication.primaryScreen().availableGeometry()
        if IS_MOBILE:
            # 以宿主窗口为准（真机上是手机屏；离屏测试时主屏可能比窗口大）
            try:
                host = dialog.parentWidget()
                if host is not None and host.width() > 200:
                    tl = host.mapToGlobal(QPoint(0, 0))
                    scr = QRect(tl, host.size())
            except Exception:
                pass
            w = max(240, scr.width() - 16)
            h = max(320, scr.height() - 40)
            dialog.setMaximumSize(scr.width(), scr.height())
            dialog.resize(w, h)
            dialog.move(scr.x() + (scr.width() - w) // 2,
                        scr.y() + 20)
            # 手机端：解除固定宽度 / 标签折行 / 横行改折行 / 页签改胶囊 / 内容可纵向滚动
            try:
                _avail = max(260, w - 28)
                MobileRelayout.apply(dialog, avail=_avail,
                                     mirror_tables=False, pills=True)
                if not dialog.property("_lq_no_scroll"):
                    make_dialog_scrollable(dialog)
                dialog.installEventFilter(_MobileDialogGuard(dialog, _avail))
            except Exception as exc:
                print(f"[mobile] place_dialog: {exc}", flush=True)
            # 弹窗内的表格：可读列宽 + 像素横滑（二级页允许左右滑查看全部字段）
            try:
                _fm = QFontMetrics(QFont("Microsoft YaHei", 10))
                for _tbl in dialog.findChildren(QTableWidget):
                    _hdr = _tbl.horizontalHeader()
                    _hdr.setSectionResizeMode(QHeaderView.ResizeMode.Fixed)
                    _hdr.setMinimumSectionSize(60)
                    for _c in range(_tbl.columnCount()):
                        _ht = str(_hdr.model().headerData(_c, Qt.Orientation.Horizontal) or "")
                        _cw = _fm.horizontalAdvance(_ht) + 20
                        if _tbl.rowCount() > 0:
                            _it = _tbl.item(0, _c)
                            if _it is not None:
                                _cw = max(_cw, min(180, _fm.horizontalAdvance(_it.text()) + 18))
                        _hdr.resizeSection(_c, max(66, _cw))
                    _tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
                    _tbl.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
                    _tbl.setHorizontalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
                    try:
                        QScroller.grabGesture(_tbl, QScroller.ScrollerGestureType.TouchGesture)
                    except Exception:
                        pass
            except Exception:
                pass
            return
        w, h = UI_DIALOG_TIERS.get(tier, UI_DIALOG_TIERS["medium"])
        w = min(w, max(640, int(scr.width() * 0.94)))
        h = min(h, max(480, int(scr.height() * 0.92)))
        dialog.setMaximumSize(scr.width(), scr.height())
        dialog.resize(w, h)
        dialog.move(scr.x() + (scr.width() - w) // 2,
                    scr.y() + (scr.height() - h) // 2)
    except Exception:
        dialog.resize(1040, 680)


_ANDROID_APP_DIR = ""  # Android 私有可写目录缓存，由 get_app_dir 惰性初始化


def get_app_dir():
    """兼容源码运行、PyInstaller EXE、以及 Android(p4a) 只读环境。

    Android 上 __file__ 指向 APK 内部只读目录，数据库无法写入；
    因此优先使用 QStandardPaths 的 AppLocalDataLocation（App 私有可写目录）。
    启动器 main.py 也会进一步覆盖本函数，这里作为兜底保证模块独立导入也安全。
    """
    global _ANDROID_APP_DIR
    if _ANDROID_APP_DIR:
        return _ANDROID_APP_DIR
    _is_android = ("android" in sys.platform.lower()) or bool(os.environ.get("ANDROID_ARGUMENT"))
    if _is_android:
        try:
            from PySide6.QtCore import QStandardPaths
            d = QStandardPaths.writableLocation(
                QStandardPaths.StandardLocation.AppLocalDataLocation)
            if d:
                os.makedirs(d, exist_ok=True)
                _ANDROID_APP_DIR = d
                return d
        except Exception:
            pass
        _ANDROID_APP_DIR = os.path.dirname(os.path.abspath(__file__))
        return _ANDROID_APP_DIR
    if getattr(sys, 'frozen', False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


def to_int(val, default=0):
    """全局数值四舍五入取整工具"""
    try:
        if val is None or (isinstance(val, float) and np.isnan(val)):
            return default
        return int(round(float(val)))
    except Exception:
        return default


def json_safe(obj):
    """把 numpy 标量/数组递归转成 Python 原生类型，供 json.dumps 序列化。"""
    if isinstance(obj, np.integer):
        return int(obj)
    if isinstance(obj, np.floating):
        return float(obj)
    if isinstance(obj, np.bool_):
        return bool(obj)
    if isinstance(obj, np.ndarray):
        return [json_safe(x) for x in obj.tolist()]
    if isinstance(obj, (list, tuple)):
        return [json_safe(x) for x in obj]
    if isinstance(obj, dict):
        return {json_safe(k): json_safe(v) for k, v in obj.items()}
    return obj


def json_dumps_safe(obj):
    """json.dumps 包装：自动把 numpy 标量/数组转成可序列化原生类型。"""
    return json.dumps(json_safe(obj))


def format_odds_int(val):
    """将赔率强制格式化为纯整数字符串"""
    try:
        v = int(round(float(val)))
        return str(v if v > 0 else 47)
    except Exception:
        return "47"


def clean_year_str(raw_year, fallback_date=""):
    """安全提取 4 位年份字符串"""
    if raw_year is not None and pd.notna(raw_year):
        s = str(raw_year).strip()
        m = re.search(r'\d{4}', s)
        if m:
            return m.group(0)
    if fallback_date:
        s_d = str(fallback_date).strip()
        if len(s_d) >= 4 and s_d[:4].isdigit():
            return s_d[:4]
    return str(datetime.now().year)


def parse_year_month(date_str):
    """安全解析开奖日期中的 (year_int, month_int, day_int, YYYY-MM-DD)"""
    if date_str is None or pd.isna(date_str) or not str(date_str).strip():
        return None, None, None, ""
    s = str(date_str).strip().replace("/", "-")
    m = re.search(r'(\d{4})-(\d{1,2})-(\d{1,2})', s)
    if m:
        y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if 1 <= mo <= 12 and 1 <= d <= 31:
            return y, mo, d, f"{y:04d}-{mo:02d}-{d:02d}"
    return None, None, None, s[:10]


def normalize_target_key(target_str):
    """统一标准化目标字符串（逗号/横杠均转为标准逗号分隔）"""
    if not target_str:
        return ""
    parts = [p.strip() for p in re.split(r'[,，\-]+', str(target_str)) if p.strip()]
    return ", ".join(parts)


# 49球特码四区划分定义（对应 7x7 号码盘 上3行 / 下3行 / 右3列 / 左3列）
ZONE_DEFS = [
    {
        "key": "top",
        "name": "一区(上)",
        "short": "上",
        "desc": "上3行 · 01-21",
        "accent": "#F87171",
        "nums": set(range(1, 22)),
    },
    {
        "key": "bottom",
        "name": "二区(下)",
        "short": "下",
        "desc": "下3行 · 29-49",
        "accent": "#60A5FA",
        "nums": set(range(29, 50)),
    },
    {
        "key": "right",
        "name": "三区(右)",
        "short": "右",
        "desc": "右3列 · 21码",
        "accent": "#34D399",
        "nums": {n for n in range(1, 50) if (n - 1) % 7 >= 4},
    },
    {
        "key": "left",
        "name": "四区(左)",
        "short": "左",
        "desc": "左3列 · 21码",
        "accent": "#FBBF24",
        "nums": {n for n in range(1, 50) if (n - 1) % 7 <= 2},
    },
]
ZONE_MAP = {z["key"]: z for z in ZONE_DEFS}


# ==========================================
# 0. 辅助工具：全局表格单元格居中构建器 & 走马灯组件 & 四区迷你矩阵
# ==========================================
def create_centered_item(text, color=None, is_bold=False, bg_color=None):
    item = QTableWidgetItem(str(text))
    item.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
    if color:
        item.setForeground(QColor(color))
    if bg_color:
        item.setBackground(QColor(bg_color))
    if is_bold:
        font = item.font()
        font.setBold(True)
        item.setFont(font)
    return item


def fast_fill_table(table_widget, fill_func):
    """锁定重绘与信号，大幅提升表格批量渲染速度"""
    table_widget.setUpdatesEnabled(False)
    table_widget.blockSignals(True)
    try:
        fill_func()
    finally:
        table_widget.blockSignals(False)
        table_widget.setUpdatesEnabled(True)
        table_widget.viewport().update()


def style_modern_table(tbl, row_height=34):
    """统一为表格注入现代深空蓝黑终端交互质感"""
    tbl.setAlternatingRowColors(True)
    tbl.setShowGrid(False)
    tbl.verticalHeader().setVisible(False)
    tbl.verticalHeader().setDefaultSectionSize(row_height)
    tbl.setSelectionBehavior(QTableWidget.SelectionBehavior.SelectRows)
    tbl.setEditTriggers(QTableWidget.EditTrigger.NoEditTriggers)
    tbl.setFocusPolicy(Qt.FocusPolicy.NoFocus)


def make_table_expandable(tbl, min_h=140):
    """统一表格自适应策略：允许垂直拉伸、给定合理最小高度，不再锁死最大高度。"""
    tbl.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
    try:
        tbl.setMinimumHeight(min_h)
    except Exception:
        pass
    return tbl


class ZoneMiniMapWidget(QWidget):
    """7x7 号码盘迷你分区缩略矩阵，直观呈现当前四区在 49 球盘面的位置"""

    def __init__(self, zone_nums, accent_color, parent=None):
        # 兼容旧版调用 ZoneMiniMapWidget(nums, diag_barrier, accent_color)
        # 旧版第2参为 barrier 集合(set/frozenset/list/tuple)，新版第2参为颜色字符串/QColor
        if isinstance(accent_color, (set, frozenset, list, tuple)):
            diag_barrier = accent_color
            accent_color = parent if isinstance(parent, (str, QColor)) else "#10B981"
            parent = None
        super().__init__(parent)
        self.zone_nums = set(zone_nums)
        self.accent_color = QColor(accent_color)
        self.inactive_color = QColor("#1E293B")
        self.blind_color = QColor("#475569")
        self.bg_color = QColor("#090D16")
        self.border_color = QColor("#283548")
        self.setFixedSize(46, 46)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setBrush(self.bg_color)
        painter.setPen(self.border_color)
        painter.drawRoundedRect(0, 0, self.width() - 1, self.height() - 1, 5, 5)

        cell = 4
        gap = 1.5
        margin_x = 4.5
        margin_y = 4.5
        painter.setPen(Qt.PenStyle.NoPen)
        for n in range(1, 50):
            r = (n - 1) // 7
            c = (n - 1) % 7
            x = margin_x + c * (cell + gap)
            y = margin_y + r * (cell + gap)
            if n in self.zone_nums:
                painter.setBrush(self.accent_color)
            elif n == 25:
                painter.setBrush(self.blind_color)
            else:
                painter.setBrush(self.inactive_color)
            painter.drawRoundedRect(int(x), int(y), cell, cell, 1, 1)


class MarqueeCodesLabel(QWidget):
    """支持横向平滑走马灯滚动，且支持双击一键复制号码的表格单元格组件（绑定生命周期安全定时器）"""
    double_clicked = Signal(str)

    def __init__(self, display_text, copy_text, color="#FBBF24", parent=None):
        super().__init__(parent)
        self.display_text = display_text
        self._orig_display_text = display_text
        self.copy_text = copy_text
        self.color = QColor(color)
        self.offset = 0
        self.is_hovered = False
        self.setToolTip(f"双击可直接复制全部号码：\n{copy_text}")
        self.setCursor(Qt.CursorShape.PointingHandCursor)

        self.timer = QTimer(self)
        self.timer.timeout.connect(self._advance_scroll)

        self.init_scroll_timer = QTimer(self)
        self.init_scroll_timer.setSingleShot(True)
        self.init_scroll_timer.timeout.connect(self._check_need_scroll)
        self.init_scroll_timer.start(120)

        self.restore_timer = QTimer(self)
        self.restore_timer.setSingleShot(True)
        self.restore_timer.timeout.connect(self._restore_text)

    def _check_need_scroll(self):
        if not self.isVisible():
            if self.timer.isActive():
                self.timer.stop()
            return
        fm = QFontMetrics(self.font())
        if fm.horizontalAdvance(self.display_text) > self.width() - 8:
            if not self.timer.isActive():
                self.timer.start(50)
        else:
            if self.timer.isActive():
                self.timer.stop()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._check_need_scroll()

    def hideEvent(self, event):
        if self.timer.isActive():
            self.timer.stop()
        super().hideEvent(event)

    def showEvent(self, event):
        super().showEvent(event)
        self._check_need_scroll()

    def _advance_scroll(self):
        if self.is_hovered or not self.isVisible():
            return
        fm = QFontMetrics(self.font())
        text_w = fm.horizontalAdvance(self.display_text)
        if text_w > self.width() - 8:
            self.offset += 1
            if self.offset > text_w + 36:
                self.offset = 0
            self.update()
        else:
            if self.offset != 0:
                self.offset = 0
                self.update()
            self.timer.stop()

    def enterEvent(self, event):
        self.is_hovered = True
        super().enterEvent(event)

    def leaveEvent(self, event):
        self.is_hovered = False
        super().leaveEvent(event)

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.double_clicked.emit(self.copy_text)
            self.display_text = "✔ 已复制全部号码!"
            self.offset = 0
            self.update()
            self.restore_timer.start(1200)
        super().mouseDoubleClickEvent(event)

    def _restore_text(self):
        self.display_text = self._orig_display_text
        self.offset = 0
        self._check_need_scroll()
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        painter.setPen(self.color)
        fm = QFontMetrics(self.font())
        text_w = fm.horizontalAdvance(self.display_text)
        y = (self.height() + fm.ascent() - fm.descent()) // 2

        if text_w <= self.width() - 8:
            x = (self.width() - text_w) // 2
            painter.drawText(x, y, self.display_text)
        else:
            gap = 36
            x1 = 6 - self.offset
            painter.drawText(x1, y, self.display_text)
            painter.drawText(x1 + text_w + gap, y, self.display_text)


# ==========================================
# 1. 农历生肖、五行与波色动态推算引擎
# ==========================================
class ZodiacCalendarEngine:
    ZODIAC_ORDER = ["鼠", "牛", "虎", "兔", "龙", "蛇", "马", "羊", "猴", "鸡", "狗", "猪"]

    LUNAR_NEW_YEAR_DATES = {
        2022: date(2022, 2, 1),
        2023: date(2023, 1, 22),
        2024: date(2024, 2, 10),
        2025: date(2025, 1, 29),
        2026: date(2026, 2, 17),
        2027: date(2027, 2, 6),
        2028: date(2028, 1, 26),
        2029: date(2029, 2, 13),
        2030: date(2030, 2, 3),
    }

    @classmethod
    def get_lunar_year_by_date(cls, draw_date_str):
        if not draw_date_str:
            d = datetime.now().date()
        else:
            try:
                clean_s = str(draw_date_str).strip()[:10].replace("/", "-")
                d = datetime.strptime(clean_s, "%Y-%m-%d").date()
            except Exception:
                d = datetime.now().date()
        y = d.year
        lunar_new_year = cls.LUNAR_NEW_YEAR_DATES.get(y, date(y, 2, 10))
        return (y - 1) if d < lunar_new_year else y

    @classmethod
    def get_zodiac_by_date(cls, draw_date_str):
        lunar_y = cls.get_lunar_year_by_date(draw_date_str)
        return cls.ZODIAC_ORDER[(lunar_y - 2020) % 12]

    @classmethod
    def build_zodiac_mapping(cls, head_zodiac="马"):
        head_z = head_zodiac if head_zodiac in cls.ZODIAC_ORDER else "马"
        start_idx = cls.ZODIAC_ORDER.index(head_z)
        num_to_z_map = {}
        z_to_nums_map = {z: [] for z in cls.ZODIAC_ORDER}

        for num in range(1, 50):
            z_idx = (start_idx - (num - 1)) % 12
            z_name = cls.ZODIAC_ORDER[z_idx]
            num_to_z_map[num] = z_name
            z_to_nums_map[z_name].append(num)

        return num_to_z_map, z_to_nums_map


    @classmethod
    def num_to_zodiac(cls, num, draw_date=""):
        """兼容旧版 7x7 引擎：由号码与开奖日期反推生肖"""
        try:
            n = int(num)
            head_z = cls.get_zodiac_by_date(draw_date)
            start_idx = cls.ZODIAC_ORDER.index(head_z)
            return cls.ZODIAC_ORDER[(start_idx - (n - 1)) % 12]
        except Exception:
            return ""

def num_to_zodiac(num, draw_date=""):
    try:
        num = int(num)
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(draw_date)
        num_map, _ = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        return num_map.get(num, "未知")
    except Exception:
        return "未知"


class LottoAttrClassifier:
    RED_BALLS = {1, 2, 7, 8, 12, 13, 18, 19, 23, 24, 29, 30, 34, 35, 40, 45, 46}
    BLUE_BALLS = {3, 4, 9, 10, 14, 15, 20, 25, 26, 31, 32, 36, 37, 41, 42, 47, 48}
    GREEN_BALLS = {5, 6, 11, 16, 17, 21, 22, 27, 28, 33, 38, 39, 43, 44, 49}

    POULTRY_ZODIACS = {"牛", "马", "羊", "鸡", "狗", "猪"}
    BEAST_ZODIACS = {"鼠", "虎", "兔", "龙", "蛇", "猴"}

    WU_XING_YEARLY = {
        2024: {
            "金": [4, 5, 12, 13, 26, 27, 34, 35, 42, 43],
            "木": [2, 3, 10, 11, 18, 19, 32, 33, 40, 41, 48, 49],
            "水": [8, 9, 16, 17, 24, 25, 38, 39, 46, 47],
            "火": [1, 14, 15, 22, 23, 30, 31, 44, 45],
            "土": [6, 7, 20, 21, 28, 29, 36, 37]
        },
        2025: {
            "金": [1, 2, 15, 16, 23, 24, 31, 32, 45, 46],
            "木": [5, 6, 13, 14, 27, 28, 35, 36, 43, 44],
            "水": [11, 12, 19, 20, 33, 34, 41, 42],
            "火": [7, 8, 21, 22, 29, 30, 37, 38],
            "土": [3, 4, 9, 10, 17, 18, 25, 26, 39, 40, 47, 48, 49]
        },
        2026: {
            "金": [2, 3, 4, 5, 16, 17, 24, 25, 32, 33, 46, 47],
            "木": [6, 7, 14, 15, 28, 29, 36, 37, 44, 45],
            "水": [12, 13, 20, 21, 34, 35, 42, 43],
            "火": [8, 9, 22, 23, 30, 31, 38, 39],
            "土": [1, 10, 11, 18, 19, 26, 27, 40, 41, 48, 49]
        },
        2027: {
            "金": [3, 4, 5, 6, 17, 18, 25, 26, 33, 34, 47, 48],
            "木": [7, 8, 15, 16, 29, 30, 37, 38, 45, 46],
            "水": [13, 14, 21, 22, 35, 36, 43, 44],
            "火": [9, 10, 23, 24, 31, 32, 39, 40],
            "土": [1, 2, 11, 12, 19, 20, 27, 28, 41, 42, 49]
        }
    }

    @classmethod
    def get_wuxing_map_by_date(cls, draw_date_str=""):
        lunar_y = ZodiacCalendarEngine.get_lunar_year_by_date(draw_date_str)
        if lunar_y in cls.WU_XING_YEARLY:
            return cls.WU_XING_YEARLY[lunar_y]
        min_y = min(cls.WU_XING_YEARLY.keys())
        max_y = max(cls.WU_XING_YEARLY.keys())
        return cls.WU_XING_YEARLY[min_y if lunar_y < min_y else max_y]

    @classmethod
    def get_color(cls, num):
        try:
            n = int(num)
            if n in cls.RED_BALLS:
                return "红波"
            if n in cls.BLUE_BALLS:
                return "蓝波"
            if n in cls.GREEN_BALLS:
                return "绿波"
        except Exception:
            pass
        return "未知"

    @classmethod
    def get_color_hex(cls, num):
        c = cls.get_color(num)
        if c == "红波":
            return "#F87171"
        if c == "蓝波":
            return "#3B82F6"
        if c == "绿波":
            return "#10B981"
        return "#94A3B8"

    @classmethod
    def get_wuxing(cls, num, draw_date_str=""):
        try:
            n = int(num)
            w_map = cls.get_wuxing_map_by_date(draw_date_str)
            for element, nums in w_map.items():
                if n in nums:
                    return element
        except Exception:
            pass
        return "土"

    @classmethod
    def get_half_wave(cls, num):
        c = cls.get_color(num)
        if c == "未知":
            return "未知"
        ds = "单" if int(num) % 2 != 0 else "双"
        return f"{c[0]}{ds}"

    @classmethod
    def get_bs_oe(cls, num):
        try:
            n = int(num)
            if n == 49:
                return "和局(49)"
            dx = "大" if n >= 25 else "小"
            ds = "单" if n % 2 != 0 else "双"
            return f"{dx}{ds}"
        except Exception:
            return "未知"

    @classmethod
    def get_head_group(cls, num):
        try:
            n = int(num)
            h = n // 10
            if h == 0:
                return "0头(01-09)"
            if h == 1:
                return "1头(10-19)"
            if h == 2:
                return "2头(20-29)"
            if h == 3:
                return "3头(30-39)"
            if h == 4:
                return "4头(40-49)"
        except Exception:
            pass
        return "未知"

    @classmethod
    def get_tail_size(cls, num):
        try:
            n = int(num)
            t = n % 10
            return "大尾(5-9)" if t >= 5 else "小尾(0-4)"
        except Exception:
            return "未知"

    @classmethod
    def get_sum_oe(cls, num):
        try:
            n = int(num)
            s = (n // 10) + (n % 10)
            return "合单" if s % 2 != 0 else "合双"
        except Exception:
            return "未知"

    @classmethod
    def get_poultry_beast(cls, zodiac):
        if zodiac in cls.POULTRY_ZODIACS:
            return "家禽(牛马羊鸡狗猪)"
        if zodiac in cls.BEAST_ZODIACS:
            return "野兽(鼠虎兔龙蛇猴)"
        return "未知"


def extract_zodiac_series(df, pos_col="特码"):
    """高速提取生肖序列：优先使用 list 批量读取，空值时按开奖日期自动兜底反推"""
    z_col = "特码生肖" if pos_col == "特码" else f"{pos_col}肖"
    valid_z = set(ZodiacCalendarEngine.ZODIAC_ORDER)
    if z_col in df.columns:
        raw_z_list = df[z_col].tolist()
        if all(isinstance(z, str) and z in valid_z for z in raw_z_list):
            return raw_z_list
        nums = df[pos_col].tolist()
        dates = df["开奖时间"].tolist() if "开奖时间" in df.columns else [""] * len(df)
        return [
            z if (isinstance(z, str) and z in valid_z) else num_to_zodiac(n, d)
            for z, n, d in zip(raw_z_list, nums, dates)
        ]
    nums = df[pos_col].tolist()
    dates = df["开奖时间"].tolist() if "开奖时间" in df.columns else [""] * len(df)
    return [num_to_zodiac(n, d) for n, d in zip(nums, dates)]


# ==========================================
# 1.5 特码四区归属与历史遗漏统计引擎
# ==========================================
class ZoneAnalyticsEngine:
    @staticmethod
    def get_hit_zone_keys(sp_num: int) -> list:
        if sp_num < 1 or sp_num > 49:
            return []
        return [z["key"] for z in ZONE_DEFS if sp_num in z["nums"]]

    @staticmethod
    def format_zone_label(sp_num: int) -> str:
        if sp_num < 1 or sp_num > 49:
            return "—"
        hits = [ZONE_MAP[k]["short"] for k in ZoneAnalyticsEngine.get_hit_zone_keys(sp_num)]
        if not hits:
            return "盲区(25)"
        return " · ".join(hits)

    @staticmethod
    def analyze(df, span: str = "100") -> dict:
        """
        基于历史开奖 DataFrame 计算每期四区归属及四区遗漏统计。
        全量历史按由旧到新递推以保证当前连漏与全库极值 100% 准确，统计汇总按所选周期切片。
        """
        if df is None or df.empty:
            return {
                "total_db": 0,
                "sample_count": 0,
                "zone_stats": [],
                "timeline": [],
                "blind_25_cnt": 0,
                "dual_hit_cnt": 0,
                "insight": "暂无历史开奖数据，请点击顶部【同步官网最新数据】或【导入文件】即可自动分析四区遗漏走势。",
            }

        chrono_df = AnalyticsEngine.ensure_chrono(df)
        chronological = []
        valid_z = set(ZodiacCalendarEngine.ZODIAC_ORDER)

        for _, row in chrono_df.iterrows():
            sp = to_int(row.get("特码", 0), 0)
            if not (1 <= sp <= 49):
                continue
            period = to_int(row.get("期数", 0), 0)
            raw_pdisp = str(row.get("期数显示", "") or "").strip()
            period_disp = raw_pdisp if raw_pdisp else f"{str(period).zfill(3)}期"
            raw_date = str(row.get("开奖时间", "") or "").strip()
            _, _, _, norm_date = parse_year_month(raw_date)
            draw_date = norm_date or raw_date[:10]

            raw_zod = str(row.get("特码生肖", "") or "").strip()
            sp_zod = raw_zod if raw_zod in valid_z else num_to_zodiac(sp, draw_date)

            chronological.append({
                "period": period,
                "period_display": period_disp,
                "draw_date": draw_date,
                "sp_num": sp,
                "sp_zod": sp_zod,
            })

        if not chronological:
            return {
                "total_db": 0,
                "sample_count": 0,
                "zone_stats": [],
                "timeline": [],
                "blind_25_cnt": 0,
                "dual_hit_cnt": 0,
                "insight": "历史数据中暂无有效特码(01-49)记录。",
            }

        cur_om = {z["key"]: 0 for z in ZONE_DEFS}
        all_max_om = {z["key"]: 0 for z in ZONE_DEFS}
        full_timeline = []

        for row in chronological:
            sp = row["sp_num"]
            hit_keys = []
            om_snap = {}

            for z in ZONE_DEFS:
                zk = z["key"]
                if sp in z["nums"]:
                    cur_om[zk] = 0
                    hit_keys.append(zk)
                else:
                    cur_om[zk] += 1
                    if cur_om[zk] > all_max_om[zk]:
                        all_max_om[zk] = cur_om[zk]
                om_snap[zk] = cur_om[zk]

            full_timeline.append({
                "period": row["period"],
                "period_display": row["period_display"],
                "draw_date": row["draw_date"],
                "sp_num": sp,
                "sp_zod": row["sp_zod"],
                "hit_keys": hit_keys,
                "zone_label": " · ".join(ZONE_MAP[k]["short"] for k in hit_keys) if hit_keys else "盲区(25)",
                "omissions": om_snap,
            })

        newest_timeline = list(reversed(full_timeline))
        if span != "all":
            try:
                limit_n = int(span)
                sample_timeline = newest_timeline[:limit_n]
            except Exception:
                sample_timeline = newest_timeline
        else:
            sample_timeline = newest_timeline

        sample_n = len(sample_timeline)
        blind_25_cnt = sum(1 for t in sample_timeline if t["sp_num"] == 25)
        dual_hit_cnt = sum(1 for t in sample_timeline if len(t["hit_keys"]) >= 2)

        zone_stats = []
        for z in ZONE_DEFS:
            zk = z["key"]
            cur_val = cur_om[zk]
            hit_cnt = sum(1 for t in sample_timeline if zk in t["hit_keys"])
            sample_max = max((t["omissions"][zk] for t in sample_timeline), default=0)
            avg_om = round((sample_n - hit_cnt) / hit_cnt, 2) if hit_cnt > 0 else float(sample_n)
            hit_rate = round((hit_cnt / sample_n) * 100, 1) if sample_n > 0 else 0.0
            theory_rate = 42.9
            diff_rate = round(hit_rate - theory_rate, 1)

            if cur_val == 0:
                status_txt, status_fg, status_bg = "上期刚出", "#60A5FA", "#172554"
            elif cur_val >= 5 or (avg_om > 0 and cur_val >= max(4, avg_om * 2.2)):
                status_txt, status_fg, status_bg = "高遗漏预警", "#F87171", "#450A0A"
            elif cur_val >= 3:
                status_txt, status_fg, status_bg = "关注回补", "#FBBF24", "#451A03"
            else:
                status_txt, status_fg, status_bg = "正常节奏", "#34D399", "#064E3B"

            zone_stats.append({
                "key": zk,
                "name": z["name"],
                "short": z["short"],
                "desc": z["desc"],
                "accent": z["accent"],
                "nums": z["nums"],
                "current_omission": cur_val,
                "sample_max_omission": sample_max,
                "all_max_omission": all_max_om[zk],
                "avg_omission": avg_om,
                "hit_count": hit_cnt,
                "hit_rate": hit_rate,
                "diff_rate": diff_rate,
                "status_txt": status_txt,
                "status_fg": status_fg,
                "status_bg": status_bg,
            })

        coldest = max(zone_stats, key=lambda s: (s["current_omission"], -s["hit_rate"]))
        hottest = max(zone_stats, key=lambda s: (s["hit_rate"], -s["current_omission"]))
        insight = (
            f"近 {sample_n} 期中（全库 {len(full_timeline)} 期），【{coldest['name']}】当前连续遗漏 {coldest['current_omission']} 期"
            f"（样本均漏 {coldest['avg_omission']} 期 / 样本最大 {coldest['sample_max_omission']} 期 / 全库极值 {coldest['all_max_omission']} 期）；"
            f"【{hottest['name']}】最活跃，命中率 {hottest['hit_rate']}%（理论 42.9%）。"
            f"双区重叠开出 {dual_hit_cnt} 期，中心盲区 25 开出 {blind_25_cnt} 期。"
        )

        return {
            "total_db": len(full_timeline),
            "sample_count": sample_n,
            "zone_stats": zone_stats,
            "timeline": sample_timeline,
            "blind_25_cnt": blind_25_cnt,
            "dual_hit_cnt": dual_hit_cnt,
            "insight": insight,
        }

    @staticmethod
    def smart_rank(df, span="100", n=3):
        """【四区智能优选】按遗漏权重+命中权重+智能3期经验概率综合评分，排出四区开奖优选序。

        真实勾稽逻辑：
        - 智能概率 prob_n 复用 AnalyticsEngine._estimate_prob_within_n（与全站Top-5/70模型同口径），
          按"当前遗漏分桶"的历史样本统计该区 n 期内开出的经验概率（贝叶斯平滑），不是拍脑袋。
        - 遗漏权重 urgency：当前遗漏 / 样本均漏（越接近或超过均漏越值得关注回补）。
        - 命中权重 heat：样本命中率相对理论 42.9% 的偏离（正偏离=活跃区）。
        - 极值权重 extremum：当前遗漏 / 全库极值（越接近极值回补动能越强，但已出则归零）。
        - 综合分 = 概率分(prob_n%)×0.55 + 遗漏分×0.20 + 热度分×0.15 + 极值分×0.10。
        排序主键为综合分；prob_n 为可穿透的"3期开盖概率"。返回按分数降序的列表。
        """
        base = ZoneAnalyticsEngine.analyze(df, span=span)
        z_stats = base.get("zone_stats", [])
        if not z_stats:
            return []
        chrono = AnalyticsEngine.ensure_chrono(df)
        seq = [to_int(r.get("特码", 0), 0) for _, r in chrono.iterrows()]
        seq = [v for v in seq if 1 <= v <= 49]
        if len(seq) < n + 2:
            return []

        rows = []
        for zs in z_stats:
            zk = zs["key"]
            nums = set(zs["nums"])
            cur = zs["current_omission"]
            avg = zs["avg_omission"]
            amax = zs["all_max_omission"]
            hit_rate = zs["hit_rate"]  # 百分数

            # 1) 智能3期经验开出概率（与全站统一口径）
            prior = 1.0 - ((1.0 - len(nums) / 49.0) ** n)
            prob_n = AnalyticsEngine._estimate_prob_within_n(seq, nums, n=n, prior=prior)
            prob_pct = round(prob_n * 100.0, 1)

            # 2) 遗漏紧迫度：当前遗漏 / max(均漏,1) → 归一到0~1（封顶1.5）
            urgency = min(1.5, cur / max(1.0, float(avg))) if avg and avg > 0 else (0.2 if cur > 0 else 0.0)
            # 3) 热度：命中率 - 理论42.9%（百分点）→ 归一
            heat = max(-1.0, min(1.5, (hit_rate - 42.9) / 20.0))
            # 4) 极值接近度：当前遗漏 / 全库极值
            extremum = min(1.5, cur / max(1.0, float(amax))) if cur > 0 else 0.0

            prob_score = min(100.0, prob_pct)
            urgency_score = min(100.0, urgency / 1.5 * 100.0)
            heat_score = min(100.0, max(0.0, (heat + 1.0) / 2.5 * 100.0))
            extremum_score = min(100.0, extremum / 1.5 * 100.0)
            composite = round(
                prob_score * 0.55 + urgency_score * 0.20 + heat_score * 0.15 + extremum_score * 0.10, 1
            )

            if cur == 0:
                reason = "上期刚开出，短线追高概率偏低"
            elif cur >= max(3, avg * 1.5):
                reason = f"当前遗漏 {cur} 期已超均漏 {avg}，回补动能强"
            elif hit_rate >= 42.9:
                reason = f"命中率 {hit_rate}% 高于理论，属活跃温区"
            else:
                reason = f"遗漏 {cur} / 均漏 {avg}，处于常规节奏"

            rows.append({
                "key": zk,
                "name": zs["name"],
                "short": zs["short"],
                "accent": zs["accent"],
                "desc": zs["desc"],
                "nums": nums,
                "codes": sorted(nums),
                "current_omission": cur,
                "avg_omission": avg,
                "all_max_omission": amax,
                "hit_rate": hit_rate,
                "diff_rate": zs["diff_rate"],
                "prob_pct": prob_pct,
                "urgency": round(urgency, 2),
                "heat": round(heat, 2),
                "extremum": round(extremum, 2),
                "composite": composite,
                "reason": reason,
                "sample_n": base.get("sample_count", 0),
            })

        rows.sort(key=lambda r: (-r["composite"], -r["prob_pct"], r["current_omission"]))
        for i, r in enumerate(rows, start=1):
            r["rank"] = i
        return rows


# ==========================================
# 2. 贝叶斯后验冷热形态判别引擎
# ==========================================
class BayesianRegimeEngine:
    @classmethod
    def compute_regime_from_seq(cls, full_seq, head_z, window_size=30, prior_weight=15.0, lock_head=True):
        if not full_seq or len(full_seq) < 6:
            return {
                "regime": "MOMENTUM_ATTACK",
                "desc": "数据预热期 (默认动量)",
                "mci": 0.25,
                "max_zscore": 0.0,
                "picks": [],
                "bet_multiplier": 1.0
            }

        sub_seq = full_seq[-window_size:] if len(full_seq) >= window_size else full_seq
        w_len = len(sub_seq)

        zodiac_order = ZodiacCalendarEngine.ZODIAC_ORDER
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)

        posterior_expectations = {}
        omission_zscores = {}

        for z in zodiac_order:
            prior_p = len(z_to_nums.get(z, [])) / 49.0
            alpha_0 = prior_weight * prior_p
            beta_0 = prior_weight * (1.0 - prior_p)
            hits = sub_seq.count(z)
            post_e = (alpha_0 + hits) / (alpha_0 + beta_0 + w_len)
            posterior_expectations[z] = post_e

            omissions = []
            cur_om = 0
            for item in full_seq:
                if item == z:
                    if cur_om > 0:
                        omissions.append(cur_om)
                    cur_om = 0
                else:
                    cur_om += 1

            if omissions:
                mean_om = sum(omissions) / len(omissions)
                if len(omissions) > 1:
                    var_om = sum((x - mean_om) ** 2 for x in omissions) / len(omissions)
                    std_om = np.sqrt(var_om) if var_om > 0 else 3.0
                else:
                    std_om = 3.0
            else:
                mean_om = 11.0
                std_om = 3.0
            omission_zscores[z] = (cur_om - mean_om) / std_om

        sorted_post = sorted(posterior_expectations.items(), key=lambda x: x[1], reverse=True)
        top3_mass = sum(x[1] for x in sorted_post[:3])
        total_mass = sum(posterior_expectations.values())
        mci = top3_mass / total_mass if total_mass > 0 else 0.25

        _, max_zscore = max(omission_zscores.items(), key=lambda x: x[1])

        def _apply_head_constraint(raw_candidates):
            picks = []
            if lock_head:
                picks.append(head_z)
            for z in raw_candidates:
                if z != head_z and z not in picks and len(picks) < 6:
                    picks.append(z)
            return picks

        if mci >= 0.36 and max_zscore < 2.2:
            regime = "MOMENTUM_ATTACK"
            desc = f"动量聚集态 (MCI={mci:.1%})"
            recommended_picks = _apply_head_constraint([x[0] for x in sorted_post])
            risk_bet_factor = 1.0
        else:
            max_cold_z, _ = max(omission_zscores.items(), key=lambda x: x[1])
            regime = "COLD_DEFENSE"
            desc = f"极冷均值回归 ({max_cold_z} 遗漏Z={max_zscore:.2f})"
            sorted_cold = sorted(omission_zscores.items(), key=lambda x: x[1], reverse=True)
            candidates = [sorted_cold[0][0], sorted_cold[1][0], sorted_cold[2][0]] + [x[0] for x in sorted_post]
            recommended_picks = _apply_head_constraint(candidates)
            risk_bet_factor = 0.5

        return {
            "regime": regime,
            "desc": desc,
            "mci": mci,
            "max_zscore": max_zscore,
            "picks": recommended_picks,
            "bet_multiplier": risk_bet_factor
        }

    @classmethod
    def compute_regime(cls, chrono_df, head_z, window_size=30, prior_weight=15.0, lock_head=True):
        if chrono_df is None or len(chrono_df) < 6:
            return cls.compute_regime_from_seq([], head_z, window_size, prior_weight, lock_head)
        full_seq = extract_zodiac_series(chrono_df, "特码")
        return cls.compute_regime_from_seq(full_seq, head_z, window_size, prior_weight, lock_head)


# ==========================================
# 3. 开奖排期配置与 SQLite 数据库管理
# ==========================================
class LottoScheduleConfig:
    AM_DAYS = {0, 1, 2, 3, 4, 5, 6}
    AM_DRAW_START = time(21, 32)
    AM_DRAW_END = time(21, 45)

    HK_DAYS = {1, 3, 5, 6}
    HK_DRAW_START = time(21, 32)
    HK_DRAW_END = time(21, 50)

    @classmethod
    def is_draw_window(cls, source_type="am"):
        now_dt = datetime.now()
        cur_weekday = now_dt.weekday()
        cur_time = now_dt.time()
        if source_type == "hk":
            return (cur_weekday in cls.HK_DAYS and cls.HK_DRAW_START <= cur_time <= cls.HK_DRAW_END)
        return (cur_weekday in cls.AM_DAYS and cls.AM_DRAW_START <= cur_time <= cls.AM_DRAW_END)

    @classmethod
    def get_schedule_desc(cls, source_type="am"):
        if source_type == "hk":
            return "开奖窗口: 每周二/四/六/日 21:32~21:50 自动同步"
        return "开奖窗口: 每日 21:32~21:45 自动同步"


class LottoDatabase:
    DB_NAME = os.path.join(get_app_dir(), "lotto_history.db")

    @classmethod
    def _connect(cls):
        return sqlite3.connect(cls.DB_NAME, timeout=15.0)

    @classmethod
    def init_db(cls):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("PRAGMA journal_mode=WAL;")

            cursor.execute("SELECT sql FROM sqlite_master WHERE type='table' AND name='lottery_records'")
            row = cursor.fetchone()
            if row and "PRIMARY KEY (lottery_type, period)" in row[0]:
                try:
                    cursor.execute("ALTER TABLE lottery_records RENAME TO lottery_records_old")
                    cursor.execute("""
                        CREATE TABLE lottery_records (
                            lottery_type TEXT,
                            year TEXT,
                            period INTEGER,
                            period_display TEXT,
                            p1 INTEGER, p1_zodiac TEXT,
                            p2 INTEGER, p2_zodiac TEXT,
                            p3 INTEGER, p3_zodiac TEXT,
                            p4 INTEGER, p4_zodiac TEXT,
                            p5 INTEGER, p5_zodiac TEXT,
                            p6 INTEGER, p6_zodiac TEXT,
                            sp INTEGER, sp_zodiac TEXT,
                            draw_date TEXT,
                            PRIMARY KEY (lottery_type, year, period)
                        )
                    """)
                    cursor.execute("""
                        INSERT OR REPLACE INTO lottery_records
                        SELECT lottery_type, year, period, period_display,
                               p1, p1_zodiac, p2, p2_zodiac, p3, p3_zodiac,
                               p4, p4_zodiac, p5, p5_zodiac, p6, p6_zodiac,
                               sp, sp_zodiac, draw_date
                        FROM lottery_records_old
                    """)
                    cursor.execute("DROP TABLE lottery_records_old")
                except Exception:
                    pass
            else:
                cursor.execute("""
                    CREATE TABLE IF NOT EXISTS lottery_records (
                        lottery_type TEXT,
                        year TEXT,
                        period INTEGER,
                        period_display TEXT,
                        p1 INTEGER, p1_zodiac TEXT,
                        p2 INTEGER, p2_zodiac TEXT,
                        p3 INTEGER, p3_zodiac TEXT,
                        p4 INTEGER, p4_zodiac TEXT,
                        p5 INTEGER, p5_zodiac TEXT,
                        p6 INTEGER, p6_zodiac TEXT,
                        sp INTEGER, sp_zodiac TEXT,
                        draw_date TEXT,
                        PRIMARY KEY (lottery_type, year, period)
                    )
                """)

            cursor.execute("""
                CREATE TABLE IF NOT EXISTS live_betting_records (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    lottery_type TEXT,
                    task_name TEXT,
                    start_period INTEGER,
                    target_type TEXT,
                    target_values TEXT,
                    target_codes TEXT,
                    stages INTEGER,
                    current_step INTEGER,
                    base_bet REAL,
                    plan_mode TEXT,
                    step_bets TEXT,
                    status TEXT,
                    accum_cost REAL,
                    total_payout REAL,
                    net_pnl REAL,
                    hit_period INTEGER,
                    create_time TEXT,
                    is_archived INTEGER DEFAULT 0,
                    start_year TEXT DEFAULT ''
                )
            """)
            cursor.execute("""
                CREATE TABLE IF NOT EXISTS sys_config (
                    key TEXT PRIMARY KEY,
                    value TEXT
                )
            """)
            for alter_sql in [
                "ALTER TABLE live_betting_records ADD COLUMN is_archived INTEGER DEFAULT 0",
                "ALTER TABLE live_betting_records ADD COLUMN start_year TEXT DEFAULT ''"
            ]:
                try:
                    cursor.execute(alter_sql)
                except Exception:
                    pass

            conn.commit()
        finally:
            conn.close()

    @classmethod
    def get_config(cls, key, default=""):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("CREATE TABLE IF NOT EXISTS sys_config (key TEXT PRIMARY KEY, value TEXT)")
            cursor.execute("SELECT value FROM sys_config WHERE key = ?", (key,))
            row = cursor.fetchone()
            return row[0] if row else default
        finally:
            conn.close()

    @classmethod
    def set_config(cls, key, value):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("CREATE TABLE IF NOT EXISTS sys_config (key TEXT PRIMARY KEY, value TEXT)")
            cursor.execute("INSERT OR REPLACE INTO sys_config (key, value) VALUES (?, ?)", (key, str(value)))
            conn.commit()
        finally:
            conn.close()

    @classmethod
    def save_records(cls, records):
        if not records:
            return 0
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            inserted_count = 0
            for r in records:
                draw_date = str(r.get("开奖时间", "")).strip()
                rec_year = clean_year_str(r.get("年份", ""), draw_date)

                cursor.execute("""
                    INSERT OR REPLACE INTO lottery_records (
                        lottery_type, year, period, period_display,
                        p1, p1_zodiac, p2, p2_zodiac, p3, p3_zodiac,
                        p4, p4_zodiac, p5, p5_zodiac, p6, p6_zodiac,
                        sp, sp_zodiac, draw_date
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """, (
                    r.get("彩种", "am"), rec_year, int(r["期数"]), r["期数显示"],
                    r["平一"], r.get("平一肖", ""), r["平二"], r.get("平二肖", ""),
                    r["平三"], r.get("平三肖", ""), r["平四"], r.get("平四肖", ""),
                    r["平五"], r.get("平五肖", ""), r["平六"], r.get("平六肖", ""),
                    r["特码"], r.get("特码生肖", ""), draw_date
                ))
                inserted_count += 1
            conn.commit()
            return inserted_count
        finally:
            conn.close()

    @classmethod
    def clear_records(cls, lottery_type="am"):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("DELETE FROM lottery_records WHERE lottery_type = ?", (lottery_type,))
            deleted_count = cursor.rowcount
            conn.commit()
            return deleted_count
        finally:
            conn.close()

    @classmethod
    def clear_live_bets(cls, lottery_type="am"):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("DELETE FROM live_betting_records WHERE lottery_type = ?", (lottery_type,))
            deleted_count = cursor.rowcount
            conn.commit()
            return deleted_count
        finally:
            conn.close()

    @classmethod
    def get_records(cls, lottery_type="am"):
        conn = cls._connect()
        try:
            query = """
                SELECT year, period, period_display, p1, p1_zodiac, p2, p2_zodiac,
                       p3, p3_zodiac, p4, p4_zodiac, p5, p5_zodiac,
                       p6, p6_zodiac, sp, sp_zodiac, draw_date
                FROM lottery_records
                WHERE lottery_type = ?
                ORDER BY CAST(year AS INTEGER) DESC, period DESC
            """
            df = pd.read_sql_query(query, conn, params=(lottery_type,))
        finally:
            conn.close()

        if not df.empty:
            df = df.rename(columns={
                "year": "年份",
                "period": "期数", "period_display": "期数显示",
                "p1": "平一", "p1_zodiac": "平一肖",
                "p2": "平二", "p2_zodiac": "平二肖",
                "p3": "平三", "p3_zodiac": "平三肖",
                "p4": "平四", "p4_zodiac": "平四肖",
                "p5": "平五", "p5_zodiac": "平五肖",
                "p6": "平六", "p6_zodiac": "平六肖",
                "sp": "特码", "sp_zodiac": "特码生肖",
                "draw_date": "开奖时间"
            })
        return df

    @classmethod
    def add_live_bet(cls, bet_data):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("""
                INSERT INTO live_betting_records (
                    lottery_type, task_name, start_period, target_type,
                    target_values, target_codes, stages, current_step,
                    base_bet, plan_mode, step_bets, status, accum_cost,
                    total_payout, net_pnl, hit_period, create_time, is_archived, start_year
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?)
            """, (
                bet_data.get("lottery_type", "am"),
                bet_data.get("task_name", "实盘计划"),
                bet_data.get("start_period", 0),
                bet_data.get("target_type", "生肖"),
                bet_data.get("target_values", ""),
                json_dumps_safe(bet_data.get("target_codes", [])),
                bet_data.get("stages", 3),
                1,
                to_int(bet_data.get("base_bet", 10)),
                bet_data.get("plan_mode", "盈利型(恒定每期盈利)"),
                json_dumps_safe([to_int(x) for x in bet_data.get("step_bets", [])]),
                "待确认第 1 期下注",
                0, 0, 0, 0,
                datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                clean_year_str(bet_data.get("start_year", ""))
            ))
            conn.commit()
        finally:
            conn.close()

    @classmethod
    def get_live_bets(cls, lottery_type="am", only_active=True):
        conn = cls._connect()
        try:
            if only_active:
                sql = "SELECT * FROM live_betting_records WHERE lottery_type = ? AND is_archived = 0 ORDER BY id DESC"
            else:
                sql = "SELECT * FROM live_betting_records WHERE lottery_type = ? ORDER BY id DESC"
            df = pd.read_sql_query(sql, conn, params=(lottery_type,))
            return df
        finally:
            conn.close()

    @classmethod
    def get_active_live_orders(cls, lottery_type, target_type=None):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            if target_type:
                cursor.execute("""
                    SELECT id, task_name, target_type, target_values FROM live_betting_records
                    WHERE lottery_type = ? AND target_type = ?
                    AND is_archived = 0 AND status NOT LIKE '%胜出%' AND status NOT LIKE '%断缆%'
                    AND status NOT LIKE '%已中奖%' AND status NOT LIKE '%和局%' AND status NOT LIKE '%结束%'
                    ORDER BY id DESC
                """, (lottery_type, target_type))
            else:
                cursor.execute("""
                    SELECT id, task_name, target_type, target_values FROM live_betting_records
                    WHERE lottery_type = ?
                    AND is_archived = 0 AND status NOT LIKE '%胜出%' AND status NOT LIKE '%断缆%'
                    AND status NOT LIKE '%已中奖%' AND status NOT LIKE '%和局%' AND status NOT LIKE '%结束%'
                    ORDER BY id DESC
                """, (lottery_type,))
            return cursor.fetchall()
        finally:
            conn.close()

    @classmethod
    def is_target_active(cls, lottery_type, target_type, target_values_str):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            alt_hyphen = target_values_str.replace(", ", "-")
            cursor.execute("""
                SELECT count(*) FROM live_betting_records
                WHERE lottery_type = ? AND target_type = ?
                AND (target_values = ? OR target_values = ?)
                AND is_archived = 0 AND status NOT LIKE '%胜出%' AND status NOT LIKE '%断缆%'
                AND status NOT LIKE '%已中奖%' AND status NOT LIKE '%和局%' AND status NOT LIKE '%结束%'
            """, (lottery_type, target_type, target_values_str, alt_hyphen))
            count = cursor.fetchone()[0]
            return count > 0
        finally:
            conn.close()

    @classmethod
    def update_live_bet(cls, task_id, update_dict):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            set_clauses = [f"{k} = ?" for k in update_dict.keys()]
            values = list(update_dict.values()) + [task_id]
            cursor.execute(f"UPDATE live_betting_records SET {', '.join(set_clauses)} WHERE id = ?", values)
            conn.commit()
        finally:
            conn.close()

    @classmethod
    def archive_live_bet(cls, task_id):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("UPDATE live_betting_records SET is_archived = 1 WHERE id = ?", (task_id,))
            conn.commit()
        finally:
            conn.close()

    @classmethod
    def delete_live_bet(cls, task_id):
        conn = cls._connect()
        try:
            cursor = conn.cursor()
            cursor.execute("DELETE FROM live_betting_records WHERE id = ?", (task_id,))
            conn.commit()
        finally:
            conn.close()

    @classmethod
    def import_external_db(cls, ext_db_path):
        if not os.path.exists(ext_db_path):
            return 0
        src_conn = sqlite3.connect(ext_db_path)
        dst_conn = cls._connect()
        try:
            rows = src_conn.cursor().execute("SELECT * FROM lottery_records").fetchall()
            dst_cur = dst_conn.cursor()
            imported = 0
            for row in rows:
                if len(row) == 19:
                    dst_cur.execute("INSERT OR REPLACE INTO lottery_records VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", row)
                    imported += 1
                elif len(row) == 18:
                    y_str = clean_year_str("", str(row[17] or ""))
                    dst_cur.execute("INSERT OR REPLACE INTO lottery_records VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", (row[0], y_str, row[1], row[2]) + tuple(row[3:]))
                    imported += 1
            dst_conn.commit()
            return imported
        finally:
            src_conn.close()
            dst_conn.close()



# ==========================================
# 4. HTML 解析与抓取引擎
# ==========================================
class RealHtmlParser:
    @staticmethod
    def _clean_period(p_str):
        nums = re.findall(r'\d+', p_str)
        if not nums:
            return None
        p_val = nums[-1] if len(nums[-1]) <= 4 else nums[-1][-3:]
        return int(p_val)

    @staticmethod
    def parse_html_source(html_text, source_type="am", year="2026"):
        records = []
        soup = BeautifulSoup(html_text, 'html.parser')
        li_items = soup.find_all("li")

        for li in li_items:
            header_el = li.find(["dt", "div", "span"], class_=re.compile(r'(title|info|period|date|head)', re.I)) or li.find("dt")
            text_context = header_el.get_text() if header_el else li.get_text()

            p_match = re.search(r'(\d+)\s*期', text_context) or re.search(r'第\s*(\d+)', text_context)
            if not p_match:
                continue

            period_num = RealHtmlParser._clean_period(p_match.group(0))
            if not period_num:
                continue

            date_match = re.search(r'(\d{4}[\-\/]\d{1,2}[\-\/]\d{1,2})', text_context)
            draw_date = date_match.group(1).replace("/", "-") if date_match else ""
            rec_year = draw_date[:4] if len(draw_date) >= 4 else str(year)

            ball_classes = {"ball", "ball-te", "b-ball", "num"}
            raw_balls = li.find_all(
                lambda tag: tag.name in ["div", "span"] and any(c in ball_classes for c in tag.get("class", []))
            )
            ball_elements = []
            seen_ids = set(id(b) for b in raw_balls)
            for b in raw_balls:
                if not any(id(p) in seen_ids for p in b.parents):
                    ball_elements.append(b)

            valid_balls = [b for b in ball_elements if "+" not in b.get_text()]
            if len(valid_balls) < 7:
                continue

            balls_data = []
            for b in valid_balls[:7]:
                num_text = re.search(r'\d+', b.get_text())
                num_val = int(num_text.group(0)) if num_text else None
                z_val = b.get("data-name", "")
                if not z_val:
                    b_tag = b.find(["b", "i", "span", "em"])
                    if b_tag and not b_tag.text.strip().isdigit():
                        z_val = b_tag.text.strip()
                if num_val is not None and 1 <= num_val <= 49:
                    zodiac = z_val if (z_val and z_val in ZodiacCalendarEngine.ZODIAC_ORDER) else num_to_zodiac(num_val, draw_date)
                    balls_data.append((num_val, zodiac))

            if len(balls_data) == 7 and len({x[0] for x in balls_data}) == 7:
                records.append({
                    "彩种": source_type, "年份": rec_year, "期数": period_num,
                    "期数显示": f"{str(period_num).zfill(3)}期",
                    "平一": balls_data[0][0], "平一肖": balls_data[0][1],
                    "平二": balls_data[1][0], "平二肖": balls_data[1][1],
                    "平三": balls_data[2][0], "平三肖": balls_data[2][1],
                    "平四": balls_data[3][0], "平四肖": balls_data[3][1],
                    "平五": balls_data[4][0], "平五肖": balls_data[4][1],
                    "平六": balls_data[5][0], "平六肖": balls_data[5][1],
                    "特码": balls_data[6][0], "特码生肖": balls_data[6][1],
                    "开奖时间": draw_date
                })
        return records


class FastHttpFetcher:
    def __init__(self):
        self.session = requests.Session()
        retries = Retry(total=3, backoff_factor=1, status_forcelist=[500, 502, 503, 504])
        adapter = HTTPAdapter(max_retries=retries)
        self.session.mount("http://", adapter)
        self.session.mount("https://", adapter)
        self.session.headers.update({
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/webp,*/*;q=0.8",
            "Accept-Language": "zh-CN,zh;q=0.9", "Connection": "keep-alive"
        })

    def fetch(self, url):
        try:
            resp = self.session.get(url, timeout=20, verify=False)
            if resp.status_code == 200:
                resp.encoding = resp.apparent_encoding or "utf-8"
                return resp.text
        except Exception:
            pass
        return None


class PlaywrightEngine:
    @staticmethod
    def fetch(url):
        try:
            from playwright.sync_api import sync_playwright
            with sync_playwright() as p:
                browser = p.chromium.launch(
                    channel="msedge",
                    headless=True,
                    args=['--no-sandbox', '--disable-gpu', '--ignore-certificate-errors']
                )
                context = browser.new_context(user_agent="Mozilla/5.0", ignore_https_errors=True)
                page = context.new_page()
                page.goto(url, wait_until="domcontentloaded", timeout=20000)
                try:
                    page.wait_for_selector("li", timeout=5000)
                except Exception:
                    pass
                content = page.content()
                browser.close()
                return content
        except Exception:
            return None


class PlaywrightCrawlerThread(QThread):
    data_loaded = Signal(pd.DataFrame)
    status_updated = Signal(str)

    def __init__(self, source_type="am", year="2026"):
        super().__init__()
        self.source_type = source_type
        self.year = str(year)
        self.http_fetcher = FastHttpFetcher()

    def run(self):
        records = []
        url = f"https://2026kj.zkclhb.com:2025/{self.source_type}.html"
        self.status_updated.emit("尝试高速 HTTP 节点连接...")
        html = self.http_fetcher.fetch(url)
        if html:
            parsed = RealHtmlParser.parse_html_source(html, self.source_type, self.year)
            if parsed:
                records = parsed
                self.status_updated.emit("高速 HTTP 通道解析完成！")

        if not records and not self.isInterruptionRequested():
            self.status_updated.emit("降级切换至 Edge 浏览器内核同步...")
            html = PlaywrightEngine.fetch(url)
            if html:
                parsed = RealHtmlParser.parse_html_source(html, self.source_type, self.year)
                if parsed:
                    records = parsed
                    self.status_updated.emit("浏览器内核抓取解析完成！")

        inserted = 0
        if records:
            inserted = LottoDatabase.save_records(records)

        final_df = LottoDatabase.get_records(self.source_type)
        if records and not final_df.empty:
            latest_p = final_df.iloc[0]['期数']
            self.status_updated.emit(f"官网同步入库成功！新增/更新 {inserted} 期 (最新: 第 {latest_p} 期)")
        elif not records:
            self.status_updated.emit("网络连接失败，已回退读取本地历史数据库。")

        self.data_loaded.emit(final_df)


# ==========================================
# 5. 核心量化预测与全量回测引擎
# ==========================================
class BayesianHMMHybridEngine:
    @staticmethod
    def markov_2nd_order_score(seq, zodiac, alpha=0.5):
        if len(seq) < 10:
            return 1.0 / 12.0
        last1, last2 = seq[-1], seq[-2]
        cnt1, tot1 = 0, 0
        cnt2, tot2 = 0, 0
        for i in range(2, len(seq)):
            if seq[i - 1] == last1:
                tot1 += 1
                if seq[i] == zodiac:
                    cnt1 += 1
            if seq[i - 2] == last2:
                tot2 += 1
                if seq[i] == zodiac:
                    cnt2 += 1
        p1 = (cnt1 + alpha) / (tot1 + 12.0 * alpha)
        p2 = (cnt2 + alpha) / (tot2 + 12.0 * alpha)
        return 0.65 * p1 + 0.35 * p2

    @staticmethod
    def multiscale_bayes_score(seq, zodiac, z_map):
        prior = z_map.get(zodiac, 4) / 49.0
        w_short = seq[-15:] if len(seq) >= 15 else seq
        w_mid = seq[-45:] if len(seq) >= 45 else seq

        alpha0 = prior * 12.0
        beta0 = (1.0 - prior) * 12.0

        post_short = (alpha0 + w_short.count(zodiac)) / (alpha0 + beta0 + len(w_short))
        post_mid = (alpha0 + w_mid.count(zodiac)) / (alpha0 + beta0 + len(w_mid))
        return (0.45 * post_short + 0.55 * post_mid) / (prior + 0.05)

    @staticmethod
    def omission_reversion_score(seq, zodiac):
        if len(seq) < 12:
            return 0.5
        omissions = []
        cur = 0
        for z in seq:
            if z == zodiac:
                if cur > 0:
                    omissions.append(cur)
                cur = 0
            else:
                cur += 1
        if omissions:
            mean_om = sum(omissions) / len(omissions)
            if len(omissions) > 1:
                var_om = sum((x - mean_om) ** 2 for x in omissions) / len(omissions)
                std_om = np.sqrt(var_om) if var_om > 0 else 3.5
            else:
                std_om = 3.5
        else:
            mean_om = 11.0
            std_om = 3.5
        z_val = (cur - mean_om) / std_om
        reversion = 1.0 / (1.0 + np.exp(-z_val * 0.95))
        resonance = np.exp(-0.5 * ((cur - mean_om) / (std_om * 0.8)) ** 2)
        return 0.7 * reversion + 0.3 * resonance

    @classmethod
    def get_hybrid_scores(cls, seq, z_map):
        scores = {}
        for z in ZodiacCalendarEngine.ZODIAC_ORDER:
            s_markov = cls.markov_2nd_order_score(seq, z) * 12.0
            s_bayes = cls.multiscale_bayes_score(seq, z, z_map)
            s_reversion = cls.omission_reversion_score(seq, z)
            scores[z] = s_markov * 0.30 + s_bayes * 0.30 + s_reversion * 0.40
        return scores


class AnalyticsEngine:
    ALGO_NAMES = {
        1: "智能六肖偏离量化算法 (HTML专属)",
        2: "马尔可夫转移概率 (实测前一)",
        3: "⚡ 贝叶斯-HMM隐状态转移引擎 (高胜率)",
        4: "多策略交叉共识模型 (低断缆推荐)",
        5: "🏆 自适应三因子稳健融合模型 (优胜推荐)"
    }

    ALGO_SHORT_TAGS = {
        1: "智能六肖",
        2: "马尔可夫",
        3: "贝叶斯HMM",
        4: "多策略共识",
        5: "三因子融合"
    }

    @staticmethod
    def ensure_chrono(df):
        if df is None or df.empty:
            return df
        if "年份" in df.columns and "期数" in df.columns and len(df) > 1:
            temp = df.copy()
            temp["_y_int"] = pd.to_numeric(temp["年份"], errors="coerce").fillna(0).astype(int)
            temp = temp.sort_values(by=["_y_int", "期数"], ascending=[True, True]).drop(columns=["_y_int"])
            return temp.reset_index(drop=True)
        if "期数" in df.columns and len(df) > 1:
            if df.iloc[0]["期数"] > df.iloc[-1]["期数"]:
                return df.iloc[::-1].reset_index(drop=True)
        return df.copy().reset_index(drop=True)

    @staticmethod
    def get_metrics(df, pos_col="特码"):
        columns = ["生肖", "包含码数", "出现次数", "当前遗漏", "平均遗漏", "状态"]
        if df is None or len(df) == 0:
            return pd.DataFrame(columns=columns)

        latest_date = df.iloc[0].get("开奖时间", "")
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)

        chrono_df = AnalyticsEngine.ensure_chrono(df)
        series_zodiac = extract_zodiac_series(chrono_df, pos_col)

        metrics = []
        for z in ZodiacCalendarEngine.ZODIAC_ORDER:
            count = 0
            cur_omission = 0
            omissions = []
            for item in series_zodiac:
                if item == z:
                    count += 1
                    omissions.append(cur_omission)
                    cur_omission = 0
                else:
                    cur_omission += 1

            avg_omission = np.mean(omissions) if omissions else len(chrono_df)
            if cur_omission >= avg_omission * 1.8:
                status = "长冷/警惕"
            elif cur_omission <= 1 and count >= (len(chrono_df) / 12) * 1.1:
                status = "高热动量"
            else:
                status = "温态平稳"

            metrics.append({
                "生肖": z, "包含码数": len(z_to_nums.get(z, [])), "出现次数": count,
                "当前遗漏": cur_omission, "平均遗漏": to_int(avg_omission), "状态": status
            })
        res_df = pd.DataFrame(metrics)
        return res_df.sort_values(by="当前遗漏", ascending=True) if not res_df.empty else pd.DataFrame(columns=columns)

    @staticmethod
    def get_half_wave_metrics(df):
        columns = ["半波", "开出次数", "当前遗漏", "平均遗漏"]
        if df is None or len(df) == 0 or "特码" not in df.columns:
            return pd.DataFrame(columns=columns)
        chrono_df = AnalyticsEngine.ensure_chrono(df)
        targets = ["红单", "红双", "蓝单", "蓝双", "绿单", "绿双"]
        series_hw = [LottoAttrClassifier.get_half_wave(v) for v in chrono_df["特码"]]
        metrics = []
        for hw in targets:
            count = 0
            cur_om = 0
            omissions = []
            for item in series_hw:
                if item == hw:
                    count += 1
                    omissions.append(cur_om)
                    cur_om = 0
                else:
                    cur_om += 1
            avg_om = np.mean(omissions) if omissions else len(chrono_df)
            metrics.append({"半波": hw, "开出次数": count, "当前遗漏": cur_om, "平均遗漏": to_int(avg_om)})
        res_df = pd.DataFrame(metrics)
        return res_df.sort_values(by="当前遗漏", ascending=True) if not res_df.empty else pd.DataFrame(columns=columns)

    @staticmethod
    def get_bs_oe_metrics(df):
        columns = ["两面形态", "开出次数", "当前遗漏", "平均遗漏"]
        if df is None or len(df) == 0 or "特码" not in df.columns:
            return pd.DataFrame(columns=columns)
        chrono_df = AnalyticsEngine.ensure_chrono(df)
        targets = ["大单", "大双", "小单", "小双"]
        series_bsoe = [LottoAttrClassifier.get_bs_oe(v) for v in chrono_df["特码"]]
        metrics = []
        for b in targets:
            count = 0
            cur_om = 0
            omissions = []
            for item in series_bsoe:
                if item == b:
                    count += 1
                    omissions.append(cur_om)
                    cur_om = 0
                else:
                    cur_om += 1
            avg_om = np.mean(omissions) if omissions else len(chrono_df)
            metrics.append({"两面形态": b, "开出次数": count, "当前遗漏": cur_om, "平均遗漏": to_int(avg_om)})
        res_df = pd.DataFrame(metrics)
        return res_df.sort_values(by="当前遗漏", ascending=True) if not res_df.empty else pd.DataFrame(columns=columns)

    @staticmethod
    def _predict_smart_six_from_seq(seq, head_z, z_map, count=6, lock_head=True):
        """正收益增强版智能六肖偏离量化算法：近端衰减转移 + 10/24双窗热态 + 贝叶斯融合 + 极端长冷风控"""
        total_len = len(seq)
        if total_len == 0:
            if lock_head:
                return [head_z] + [z for z in ZodiacCalendarEngine.ZODIAC_ORDER if z != head_z][:count - 1]
            return [z for z in ZodiacCalendarEngine.ZODIAC_ORDER if z != head_z][:count]

        n = len(seq)
        last1 = seq[-1]
        last2 = seq[-2] if n >= 2 else None
        last3 = seq[-3] if n >= 3 else None

        t1 = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
        t2 = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
        t3 = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
        tot1 = 0.0
        tot2 = 0.0
        tot3 = 0.0

        for k in range(n - 1):
            age = (n - 2) - k
            w_rec = 1.0 + 1.2 * np.exp(-0.04 * age)
            if seq[k] == last1:
                t1[seq[k + 1]] += w_rec
                tot1 += w_rec
            if last2 is not None and k + 2 < n and seq[k] == last2:
                t2[seq[k + 2]] += w_rec
                tot2 += w_rec
            if last3 is not None and k + 3 < n and seq[k] == last3:
                t3[seq[k + 3]] += w_rec
                tot3 += w_rec

        w10 = seq[-10:] if n >= 10 else seq
        w24 = seq[-24:] if n >= 24 else seq
        l10 = max(1, len(w10))
        l24 = max(1, len(w24))

        hy = BayesianHMMHybridEngine.get_hybrid_scores(seq, z_map)
        max_hy = max(hy.values()) if hy else 1.0

        scores = {}
        for z in ZodiacCalendarEngine.ZODIAC_ORDER:
            prior_p = max(0.03, z_map.get(z, 4) / 49.0)
            p1 = (t1[z] + 0.35 * prior_p) / (tot1 + 0.35)
            p2 = (t2[z] + 0.35 * prior_p) / (tot2 + 0.35)
            p3 = (t3[z] + 0.35 * prior_p) / (tot3 + 0.35)
            tr_score = (0.60 * p1 + 0.25 * p2 + 0.15 * p3) * 16.0

            f10 = (w10.count(z) / l10) / prior_p
            f24 = (w24.count(z) / l24) / prior_p
            freq_score = min(2.2, 0.65 * f10 + 0.35 * f24) * 1.15

            nh = ((hy.get(z, 0.5) / max_hy) if max_hy > 0 else 0.5) * 1.25

            om = 0
            for item in reversed(seq):
                if item == z:
                    break
                om += 1
            exp_om = max(1.5, (1.0 / prior_p) - 1.0)
            om_ratio = om / max(1.0, exp_om)
            if om_ratio <= 1.4:
                om_adj = 0.5 + 0.45 * om_ratio
            elif om_ratio <= 2.0:
                om_adj = 0.75
            else:
                om_adj = max(0.15, 0.75 - 0.45 * (om_ratio - 2.0))

            scores[z] = tr_score + freq_score + nh + om_adj

        sorted_z = [x[0] for x in sorted(scores.items(), key=lambda item: item[1], reverse=True)]
        final_picks = []
        if lock_head:
            final_picks.append(head_z)
        for z in sorted_z:
            if z != head_z and z not in final_picks and len(final_picks) < count:
                final_picks.append(z)
        return final_picks[:count]

    @staticmethod
    def predict_smart_six(chrono_df, z_map, count=6, lock_head=True, pos_col="特码"):
        latest_date = chrono_df.iloc[-1].get("开奖时间", "") if not chrono_df.empty else ""
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        seq = extract_zodiac_series(chrono_df, pos_col)
        return AnalyticsEngine._predict_smart_six_from_seq(seq, head_z, z_map, count, lock_head)

    @staticmethod
    def _predict_high_win_ensemble(seq, head_z, z_map, count=6, lock_head=True):
        """第5款优胜算法：双阶衰减转移 + 贝叶斯多尺度底盘 + 近期热态修正（抗极端长冷连挂）"""
        if not seq:
            base = [head_z] if lock_head else []
            for z in ZodiacCalendarEngine.ZODIAC_ORDER:
                if z != head_z and len(base) < count:
                    base.append(z)
            return base[:count]

        n = len(seq)
        last1 = seq[-1]
        last2 = seq[-2] if n >= 2 else None

        trans1 = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
        trans2 = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
        for idx in range(n - 1):
            decay = np.exp(-0.025 * ((n - 2) - idx))
            if seq[idx] == last1:
                trans1[seq[idx + 1]] += 1.0 + 0.8 * decay
            if last2 is not None and seq[idx] == last2 and idx + 2 < n:
                trans2[seq[idx + 2]] += 1.0 + 0.6 * decay

        max_t1 = max(trans1.values()) if trans1 else 1.0
        max_t2 = max(trans2.values()) if trans2 else 1.0

        hy = BayesianHMMHybridEngine.get_hybrid_scores(seq, z_map)
        max_hy = max(hy.values()) if hy else 1.0

        w16 = seq[-16:] if n >= 16 else seq
        l16 = max(1, len(w16))

        scores = {}
        for z in ZodiacCalendarEngine.ZODIAC_ORDER:
            prior_p = z_map.get(z, 4) / 49.0
            n1 = (trans1[z] / max_t1) if max_t1 > 0 else 0.5
            n2 = (trans2[z] / max_t2) if max_t2 > 0 else 0.5
            nh = (hy.get(z, 0.5) / max_hy) if max_hy > 0 else 0.5
            h_rate = min(1.8, (w16.count(z) / l16) / max(0.03, prior_p))

            om = 0
            for item in reversed(seq):
                if item == z:
                    break
                om += 1
            exp_om = max(1.5, (1.0 / max(0.03, prior_p)) - 1.0)
            om_pen = 0.45 if (om > exp_om * 2.4 and n1 < 0.5) else 0.0

            scores[z] = n1 * 1.60 + n2 * 0.85 + nh * 1.15 + h_rate * 0.75 - om_pen

        sorted_z = [x[0] for x in sorted(scores.items(), key=lambda kv: kv[1], reverse=True)]
        final_picks = []
        if lock_head:
            final_picks.append(head_z)
            for z in sorted_z:
                if z != head_z and len(final_picks) < count:
                    final_picks.append(z)
        else:
            for z in sorted_z:
                if z != head_z and len(final_picks) < count:
                    final_picks.append(z)
        return final_picks[:count]

    @staticmethod
    def _run_prediction_from_seq(seq, head_z, z_map, algo_idx=1, count=6, lock_head=True):
        if algo_idx == 1:
            return AnalyticsEngine._predict_smart_six_from_seq(seq, head_z, z_map, count, lock_head)
        if algo_idx == 5:
            return AnalyticsEngine._predict_high_win_ensemble(seq, head_z, z_map, count, lock_head)

        last_z = seq[-1] if seq else head_z
        scores = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}

        if algo_idx == 2:
            trans = {z: 0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
            for i in range(len(seq) - 1):
                if seq[i] == last_z:
                    trans[seq[i + 1]] += 1
            for z in ZodiacCalendarEngine.ZODIAC_ORDER:
                scores[z] = trans[z] * 6.0
        elif algo_idx == 3:
            scores = BayesianHMMHybridEngine.get_hybrid_scores(seq, z_map)
        elif algo_idx == 4:
            markov_scores = {z: 0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
            for i in range(len(seq) - 1):
                if seq[i] == last_z:
                    markov_scores[seq[i + 1]] += 1
            hybrid_scores = BayesianHMMHybridEngine.get_hybrid_scores(seq, z_map)
            six_picks = AnalyticsEngine._predict_smart_six_from_seq(seq, head_z, z_map, 6, False)

            vote_table = {z: 0.0 for z in ZodiacCalendarEngine.ZODIAC_ORDER}
            for z, _ in sorted(markov_scores.items(), key=lambda x: x[1], reverse=True)[:6]:
                vote_table[z] += 1.4
            for z, _ in sorted(hybrid_scores.items(), key=lambda x: x[1], reverse=True)[:6]:
                vote_table[z] += 1.5
            for z in six_picks:
                vote_table[z] += 1.5
            scores = vote_table

        sorted_z = [x[0] for x in sorted(scores.items(), key=lambda item: item[1], reverse=True)]
        final_picks = []
        if lock_head:
            final_picks.append(head_z)
        for z in sorted_z:
            if z != head_z and z not in final_picks and len(final_picks) < count:
                final_picks.append(z)
        return final_picks

    @staticmethod
    def run_prediction(df, algo_idx=1, count=6, lock_head=True, pos_col="特码"):
        if df is None or len(df) == 0:
            return []
        chrono_df = AnalyticsEngine.ensure_chrono(df)
        latest_date = chrono_df.iloc[-1].get("开奖时间", "")
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        z_map = {z: len(nums) for z, nums in z_to_nums.items()}
        seq = extract_zodiac_series(chrono_df, pos_col)
        return AnalyticsEngine._run_prediction_from_seq(seq, head_z, z_map, algo_idx, count, lock_head)

    @staticmethod
    def _get_regime_adjusted_picks_from_seq(seq, head_z, z_map, algo_idx, lock_head=True, use_circuit_breaker=True):
        regime_info = BayesianRegimeEngine.compute_regime_from_seq(seq, head_z, lock_head=lock_head)
        base_picks = AnalyticsEngine._run_prediction_from_seq(seq, head_z, z_map, algo_idx, 6, lock_head)

        if regime_info["regime"] == "COLD_DEFENSE" and use_circuit_breaker:
            cold_picks = regime_info["picks"]
            merged = []
            if lock_head:
                merged.append(head_z)
            for idx_p in range(6):
                for src_list in (base_picks, cold_picks):
                    if idx_p < len(src_list):
                        cand_z = src_list[idx_p]
                        if not lock_head and cand_z == head_z:
                            continue
                        if cand_z not in merged and len(merged) < 6:
                            merged.append(cand_z)
            picks = merged
            current_multiplier = regime_info["bet_multiplier"]
        else:
            picks = base_picks
            current_multiplier = 1.0

        return picks, current_multiplier, regime_info

    @staticmethod
    def get_regime_adjusted_picks(chrono_df, algo_idx, lock_head=True, use_circuit_breaker=True):
        latest_date = str(chrono_df.iloc[-1].get("开奖时间", "")) if not chrono_df.empty else ""
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        z_map = {z: len(nums) for z, nums in z_to_nums.items()}
        seq = extract_zodiac_series(chrono_df, "特码")
        picks, mult, regime_info = AnalyticsEngine._get_regime_adjusted_picks_from_seq(
            seq, head_z, z_map, algo_idx, lock_head, use_circuit_breaker
        )
        return picks, mult, regime_info, head_z

    @staticmethod
    def calc_breakeven_3_rate(codes_count, odds=47):
        """计算当前覆码数与赔率下的理论3期盈亏平衡胜率门槛"""
        odds_f = max(1.0, float(to_int(odds, 47)))
        p_be = min(0.99, max(0.01, float(codes_count) / odds_f))
        return 1.0 - ((1.0 - p_be) ** 3)

    @staticmethod
    def compute_edge_matched_multiplier(settled_outcomes, codes_count, odds, regime_info, use_circuit_breaker=True):
        """
        纯资金层快慢双窗凯利仓位（不改变选号与开仓轮次，保持原版91.4%胜率底盘）：
        - 快窗(近5轮连断>=2次)：降仓至0.45x压低回撤；
        - 顺风窗(近8轮全胜)：放大至1.35x收割连胜红利；
        - 慢窗(近18轮期望差)：平滑匹配盈亏平衡线。
        """
        be_3_rate = AnalyticsEngine.calc_breakeven_3_rate(codes_count, odds)
        if not use_circuit_breaker:
            return 1.0, be_3_rate

        if len(settled_outcomes) < 8:
            mult = 0.85 if regime_info.get("regime") == "COLD_DEFENSE" else 1.0
            return mult, be_3_rate

        recent = settled_outcomes[-18:]
        recent_wr = sum(1 for w in recent if w) / len(recent)
        edge = recent_wr - be_3_rate

        recent_6 = settled_outcomes[-6:]
        if sum(1 for w in recent_6 if not w) >= 2:
            return 0.45, be_3_rate

        recent_8 = settled_outcomes[-8:]
        if all(recent_8) and edge >= 0.015:
            return 1.35, be_3_rate

        if edge >= 0.025:
            mult = 1.25
        elif edge >= 0.0:
            mult = 1.0
        elif edge >= -0.03:
            mult = 0.70
        else:
            mult = 0.45
        return mult, be_3_rate

    @staticmethod
    def compute_adaptive_bets(base_bet, actual_codes_count, stages=3, odds=47, mode="盈利型(恒定每期盈利)", target_profit=None):
        """纯资金层倍投精算优化：解锁递增盈利倍率，修正24~25码平注2/3期必亏结构"""
        bets = []
        cum_cost = 0
        odds = to_int(odds, 47)
        denom = odds - actual_codes_count
        t_profit = to_int(target_profit) if target_profit is not None else (to_int(500 * (base_bet / 10.0)) if base_bet > 0 else 500)
        t_profit = max(10, t_profit)

        if "平注" in mode:
            if actual_codes_count * 2 > odds and denom > 0 and stages >= 3:
                b1 = max(1, int(np.ceil(max(1, to_int(t_profit * 0.55)) / denom)))
                c1 = b1 * actual_codes_count
                b2 = max(b1, int(np.ceil((c1 + to_int(t_profit * 0.15)) / denom)))
                c2 = c1 + b2 * actual_codes_count
                b3 = max(b2, int(np.ceil(c2 / denom)))
                res_b = [b1, b2, b3]
                while len(res_b) < stages:
                    res_b.append(res_b[-1])
                return res_b[:stages]
            flat_b = max(1, int(np.ceil(max(1, to_int(t_profit * 0.85)) / denom))) if denom > 0 else max(1, to_int(base_bet))
            return [flat_b] * stages

        inc_base_b = max(1, to_int(base_bet, 10))
        if "盈利型(递增" in mode and denom > 0:
            desired_p1 = max(1, to_int(t_profit * 0.60))
            inc_b1 = max(inc_base_b, int(np.ceil(desired_p1 / denom)))
        else:
            inc_b1 = inc_base_b
        p1_actual = max(1, inc_b1 * max(1, denom))

        for s in range(1, stages + 1):
            if "盈利型(递增" in mode:
                if s == 1:
                    b = inc_b1
                elif s == 2:
                    desired_p = max(to_int(p1_actual * 1.45), to_int(t_profit * 0.90))
                    b = max(inc_b1 + 1, int(np.ceil((desired_p + cum_cost) / denom))) if denom > 0 else max(1, to_int(inc_b1 * 2.5))
                else:
                    p_mult = 2.15 + 0.70 * (s - 3)
                    t_factor = min(2.05, 1.35 + 0.35 * (s - 3))
                    desired_p = max(to_int(p1_actual * p_mult), to_int(t_profit * t_factor))
                    b = max(bets[-1] + 1, int(np.ceil((desired_p + cum_cost) / denom))) if denom > 0 else max(1, to_int(inc_b1 * (2.5 ** (s - 1))))
            elif "盈利型(恒定" in mode or "断缆对冲" in mode:
                desired_p = max(1, t_profit)
                b = max(1, int(np.ceil((desired_p + cum_cost) / denom))) if denom > 0 else max(1, to_int(base_bet * (2 ** (s - 1))))
            elif "防守型" in mode or "防守" in mode or "微损" in mode:
                if s == 1:
                    desired_p = max(1, to_int(t_profit * 0.85))
                    b = max(1, int(np.ceil((desired_p + cum_cost) / denom))) if denom > 0 else max(1, to_int(base_bet))
                elif s == 2:
                    desired_p = max(1, to_int(t_profit * 0.05))
                    b = max(1, int(np.ceil((desired_p + cum_cost) / denom))) if denom > 0 else max(1, to_int(base_bet * 1.2))
                else:
                    b = max(1, int(np.ceil(cum_cost / denom))) if denom > 0 else max(1, to_int(base_bet * 2.0))
            elif s == 1:
                b = max(1, to_int(base_bet))
            elif s == 2:
                b = max(1, to_int(base_bet * 2))
            else:
                b = max(1, to_int(base_bet * (2 ** (s - 1))))
            bets.append(b)
            cum_cost += b * actual_codes_count
        return bets

    @staticmethod
    def slice_backtest_result(full_res, span_limit):
        total_len = full_res.get("total_len", 0)
        all_details = full_res.get("all_details", [])
        min_idx = max(0, total_len - span_limit)
        filtered_details = [d for d in all_details if d.get("settle_idx", -1) >= min_idx]
        if not filtered_details:
            filtered_details = all_details[-1:] if all_details else []

        real_rounds = [d for d in filtered_details if not d.get("is_cooldown", False)]
        total_rounds = len(real_rounds)
        win_rounds = sum(1 for d in real_rounds if d.get("won", False))
        loss_rounds = total_rounds - win_rounds
        total_turnover = sum(to_int(d.get("cost", 0)) for d in real_rounds)
        total_pnl = sum(to_int(d.get("pnl", 0)) for d in real_rounds)

        window_consec_bust = 0
        w_last_bust = False
        for d in real_rounds:
            if not d.get("won", False):
                if w_last_bust:
                    window_consec_bust += 1
                w_last_bust = True
            else:
                w_last_bust = False

        res = dict(full_res)
        res.update({
            "rounds": total_rounds,
            "win_rounds": win_rounds,
            "loss_rounds": loss_rounds,
            "consec_bust": window_consec_bust,
            "turnover": total_turnover,
            "pnl": total_pnl,
            "details": filtered_details,
            "span_limit": span_limit
        })
        return res

    @staticmethod
    def simulate_walk_forward_backtest(raw_df, span_limit, algo_idx, mode_text, lock_head, use_circuit_breaker, odds=47):
        odds = to_int(odds, 47)
        algo_name = AnalyticsEngine.ALGO_NAMES.get(algo_idx, f"算法 {algo_idx}")
        default_codes_count = 25 if lock_head else 24
        default_be_rate = AnalyticsEngine.calc_breakeven_3_rate(default_codes_count, odds)
        default_bets = AnalyticsEngine.compute_adaptive_bets(10, default_codes_count, stages=3, odds=odds, mode=mode_text, target_profit=500)

        if raw_df is None or len(raw_df) < 5:
            return {
                "rounds": 0, "win_rounds": 0, "loss_rounds": 0, "consec_bust": 0,
                "turnover": 0, "pnl": 0, "bets": default_bets,
                "codes_in_round": default_codes_count, "be_3_rate": default_be_rate, "last_edge_mult": 1.0,
                "details": [], "all_details": [],
                "next_step": 1, "span_limit": span_limit, "last_pending_picks": [],
                "in_cooldown": False, "total_len": len(raw_df) if raw_df is not None else 0
            }

        full_chrono_df = AnalyticsEngine.ensure_chrono(raw_df)
        total_len = len(full_chrono_df)

        full_seq = extract_zodiac_series(full_chrono_df, "特码")
        full_codes = full_chrono_df["特码"].astype(int).tolist()
        full_dates = [parse_year_month(x)[3] for x in full_chrono_df["开奖时间"].tolist()] if "开奖时间" in full_chrono_df.columns else [""] * total_len
        full_years = [clean_year_str(y, d) for y, d in zip(full_chrono_df["年份"].tolist(), full_dates)] if "年份" in full_chrono_df.columns else [clean_year_str("", d) for d in full_dates]
        full_periods = full_chrono_df["期数"].astype(int).tolist()
        full_pdisplays = [
            str(x) if pd.notna(x) else f"{p}期"
            for x, p in zip(full_chrono_df["期数显示"].tolist(), full_periods)
        ] if "期数显示" in full_chrono_df.columns else [f"{p}期" for p in full_periods]

        zodiac_map_cache = {}
        for hz in ZodiacCalendarEngine.ZODIAC_ORDER:
            _, z_to_n = ZodiacCalendarEngine.build_zodiac_mapping(hz)
            zodiac_map_cache[hz] = (z_to_n, {z: len(nums) for z, nums in z_to_n.items()})

        all_details = []
        settled_outcomes = []
        consecutive_bust_count = 0
        last_round_bust = False
        in_cooldown = False

        codes_count = default_codes_count
        be_3_rate = default_be_rate
        edge_mult = 1.0
        bets = default_bets
        last_pending_picks = []

        i = 5
        round_idx = 1
        while i < total_len:
            round_start_idx = i
            train_seq = full_seq[:i]
            head_z = ZodiacCalendarEngine.get_zodiac_by_date(full_dates[i - 1])
            z_to_nums, z_map = zodiac_map_cache[head_z]

            picks, _, regime_info = AnalyticsEngine._get_regime_adjusted_picks_from_seq(
                train_seq, head_z, z_map, algo_idx, lock_head, use_circuit_breaker
            )

            picks_str = "-".join(picks)
            round_codes = set()
            for z in picks:
                round_codes.update(z_to_nums.get(z, []))
            codes_count = max(1, len(round_codes))

            edge_mult, be_3_rate = AnalyticsEngine.compute_edge_matched_multiplier(
                settled_outcomes, codes_count, odds, regime_info, use_circuit_breaker
            )
            t_profit = max(10, to_int(500 * edge_mult))
            base_b = max(1, to_int(10 * edge_mult))
            bets = AnalyticsEngine.compute_adaptive_bets(base_b, codes_count, stages=3, odds=odds, mode=mode_text, target_profit=t_profit)

            r_cost = 0
            r_payout = 0
            won = False
            hit_step = 0
            last_hit_code = 0
            last_hit_z = ""
            actual_steps_run = 0

            max_can_run = min(3, total_len - i)
            for s in range(max_can_run):
                actual_steps_run += 1
                idx_cur = i + s
                act_code = full_codes[idx_cur]
                act_z = full_seq[idx_cur]

                cur_cost = bets[s] * codes_count
                r_cost += cur_cost

                if act_z in picks:
                    r_payout = bets[s] * odds
                    r_pnl = r_payout - r_cost
                    won = True
                    hit_step = s + 1
                    last_hit_code = act_code
                    last_hit_z = act_z
                    break

            if won:
                settle_idx = i + hit_step - 1
                i += hit_step
                settle_p = full_periods[settle_idx]
                status_txt = f"第 {hit_step} 期命中"
            else:
                if actual_steps_run == 3:
                    r_pnl = -r_cost
                    settle_idx = i + 2
                    last_hit_code = full_codes[settle_idx]
                    last_hit_z = full_seq[settle_idx]
                    i += 3
                    settle_p = full_periods[settle_idx]
                    status_txt = "3期断缆"
                else:
                    if not in_cooldown:
                        last_pending_picks = picks
                    break

            used_steps = hit_step if won else 3
            used_bets = bets[:used_steps]
            used_stakes = [b * codes_count for b in used_bets]

            if in_cooldown:
                all_details.append({
                    "round_title": "虚拟试探",
                    "algo_idx": algo_idx,
                    "algo_name": algo_name,
                    "start_date": full_dates[round_start_idx],
                    "settle_date": full_dates[settle_idx],
                    "settle_year": full_years[settle_idx],
                    "period_display": full_pdisplays[settle_idx],
                    "settle_period": settle_p,
                    "settle_idx": settle_idx,
                    "step_count": used_steps,
                    "codes_count": codes_count,
                    "bets_used": used_bets,
                    "stakes_used": used_stakes,
                    "payout": 0,
                    "picks_str": picks_str, "hit_code": last_hit_code, "hit_z": last_hit_z,
                    "status_txt": "虚拟命中 (解除熔断)" if won else "虚拟断缆 (吸收风险)",
                    "cost": 0, "pnl": 0, "is_cooldown": True, "won": won
                })
                if won:
                    in_cooldown = False
                continue

            all_details.append({
                "round_title": f"第 {round_idx} 轮",
                "algo_idx": algo_idx,
                "algo_name": algo_name,
                "start_date": full_dates[round_start_idx],
                "settle_date": full_dates[settle_idx],
                "settle_year": full_years[settle_idx],
                "period_display": full_pdisplays[settle_idx],
                "settle_period": settle_p,
                "settle_idx": settle_idx,
                "step_count": used_steps,
                "codes_count": codes_count,
                "bets_used": used_bets,
                "stakes_used": used_stakes,
                "payout": r_payout,
                "picks_str": picks_str, "hit_code": last_hit_code, "hit_z": last_hit_z,
                "status_txt": status_txt,
                "cost": r_cost, "pnl": r_pnl, "is_cooldown": False, "won": won
            })
            settled_outcomes.append(won)

            if not won:
                if last_round_bust:
                    consecutive_bust_count += 1
                last_round_bust = True
                recent_wr = (sum(1 for w in settled_outcomes[-18:] if w) / len(settled_outcomes[-18:])) if settled_outcomes else 1.0
                neg_edge_slump = (len(settled_outcomes) >= 8 and recent_wr < be_3_rate)
                if use_circuit_breaker and (regime_info["regime"] == "COLD_DEFENSE" or neg_edge_slump):
                    in_cooldown = True
            else:
                last_round_bust = False

            round_idx += 1

        pending_step = (total_len - i) + 1 if i < total_len else 1
        if pending_step > 3:
            pending_step = 1

        base_res = {
            "bets": bets,
            "codes_in_round": codes_count,
            "be_3_rate": be_3_rate,
            "last_edge_mult": edge_mult,
            "all_details": all_details,
            "next_step": pending_step,
            "last_pending_picks": last_pending_picks,
            "in_cooldown": in_cooldown,
            "total_len": total_len
        }
        return AnalyticsEngine.slice_backtest_result(base_res, span_limit)

    @staticmethod
    def simulate_ai_smart_walk_forward_backtest(raw_df, span_limit, mode_text, lock_head, use_circuit_breaker, odds=47):
        """AI 智能推荐分析（逐轮动态交叉优选 + 真凯利期望匹配仓位）全量 Walk-Forward 回测引擎"""
        odds = to_int(odds, 47)
        default_codes_count = 25 if lock_head else 24
        default_be_rate = AnalyticsEngine.calc_breakeven_3_rate(default_codes_count, odds)
        default_bets = AnalyticsEngine.compute_adaptive_bets(10, default_codes_count, stages=3, odds=odds, mode=mode_text, target_profit=500)

        if raw_df is None or len(raw_df) < 5:
            return {
                "rounds": 0, "win_rounds": 0, "loss_rounds": 0, "consec_bust": 0,
                "turnover": 0, "pnl": 0, "bets": default_bets,
                "codes_in_round": default_codes_count, "be_3_rate": default_be_rate, "last_edge_mult": 1.0,
                "details": [], "all_details": [],
                "next_step": 1, "span_limit": span_limit, "last_pending_picks": [],
                "last_pending_algo_name": "", "in_cooldown": False,
                "total_len": len(raw_df) if raw_df is not None else 0
            }

        full_chrono_df = AnalyticsEngine.ensure_chrono(raw_df)
        total_len = len(full_chrono_df)

        full_seq = extract_zodiac_series(full_chrono_df, "特码")
        full_codes = full_chrono_df["特码"].astype(int).tolist()
        full_dates = [parse_year_month(x)[3] for x in full_chrono_df["开奖时间"].tolist()] if "开奖时间" in full_chrono_df.columns else [""] * total_len
        full_years = [clean_year_str(y, d) for y, d in zip(full_chrono_df["年份"].tolist(), full_dates)] if "年份" in full_chrono_df.columns else [clean_year_str("", d) for d in full_dates]
        full_periods = full_chrono_df["期数"].astype(int).tolist()
        full_pdisplays = [
            str(x) if pd.notna(x) else f"{p}期"
            for x, p in zip(full_chrono_df["期数显示"].tolist(), full_periods)
        ] if "期数显示" in full_chrono_df.columns else [f"{p}期" for p in full_periods]

        zodiac_map_cache = {}
        for hz in ZodiacCalendarEngine.ZODIAC_ORDER:
            _, z_to_n = ZodiacCalendarEngine.build_zodiac_mapping(hz)
            zodiac_map_cache[hz] = (z_to_n, {z: len(nums) for z, nums in z_to_n.items()})

        algo_ids = [1, 2, 3, 4, 5]
        algo_states_by_t = {a: {} for a in algo_ids}
        for a in algo_ids:
            algo_name = AnalyticsEngine.ALGO_NAMES.get(a, f"算法 {a}")
            settled_rounds = []
            in_cd = False
            idx_a = 5
            while idx_a < total_len:
                head_z_a = ZodiacCalendarEngine.get_zodiac_by_date(full_dates[idx_a - 1])
                _, z_map_a = zodiac_map_cache[head_z_a]
                picks_a, _, regime_a = AnalyticsEngine._get_regime_adjusted_picks_from_seq(
                    full_seq[:idx_a], head_z_a, z_map_a, a, lock_head, use_circuit_breaker
                )

                won_a = False
                steps_a = 0
                max_run_a = min(3, total_len - idx_a)
                for s in range(max_run_a):
                    steps_a += 1
                    if full_seq[idx_a + s] in picks_a:
                        won_a = True
                        break

                for s_offset in range(steps_a):
                    t = idx_a + s_offset
                    min_idx_t = max(0, t - span_limit)
                    recent_r = [sr for sr in settled_rounds if sr[0] >= min_idx_t and not sr[2]]
                    win_rate_val = (sum(1 for sr in recent_r if sr[1]) / len(recent_r) * 100.0) if recent_r else 0.0

                    last_bust_idx = None
                    for sr_idx in range(len(settled_rounds) - 1, -1, -1):
                        if settled_rounds[sr_idx][3]:
                            last_bust_idx = settled_rounds[sr_idx][0]
                            break
                    is_bust_alert = (last_bust_idx is not None and last_bust_idx == t - 1)

                    if not in_cd:
                        step_t = s_offset + 1
                        picks_t = picks_a
                    else:
                        step_t = 1
                        if s_offset == 0:
                            picks_t = picks_a
                        else:
                            hz_t = ZodiacCalendarEngine.get_zodiac_by_date(full_dates[t - 1])
                            _, zm_t = zodiac_map_cache[hz_t]
                            picks_t, _, _ = AnalyticsEngine._get_regime_adjusted_picks_from_seq(
                                full_seq[:t], hz_t, zm_t, a, lock_head, use_circuit_breaker
                            )

                    algo_states_by_t[a][t] = {
                        "algo_idx": a,
                        "name": algo_name,
                        "picks": picks_t,
                        "step": step_t,
                        "win_rate_val": win_rate_val,
                        "is_bust_alert": is_bust_alert,
                    }

                if won_a or steps_a == 3:
                    settle_idx_a = idx_a + steps_a - 1
                    is_bust_ev = (not won_a)
                    settled_rounds.append((settle_idx_a, won_a, in_cd, is_bust_ev))
                    if in_cd:
                        if won_a:
                            in_cd = False
                    else:
                        if not won_a and use_circuit_breaker and regime_a["regime"] == "COLD_DEFENSE":
                            in_cd = True
                    idx_a += steps_a
                else:
                    break

        all_details = []
        settled_outcomes = []
        consecutive_bust_count = 0
        last_round_bust = False
        in_cooldown = False

        codes_count = default_codes_count
        be_3_rate = default_be_rate
        edge_mult = 1.0
        bets = default_bets
        last_pending_picks = []
        last_pending_algo_name = ""

        i = 5
        round_idx = 1
        while i < total_len:
            round_start_idx = i
            cands = [algo_states_by_t[a][i] for a in algo_ids if i in algo_states_by_t[a]]
            if not cands:
                break

            z_freq = {}
            for c in cands:
                for z in c["picks"]:
                    z_freq[z] = z_freq.get(z, 0) + 1

            best_cand = None
            best_score = -1.0
            for c in cands:
                step_bonus = 10.0 if c["step"] == 2 else (15.0 if c["step"] == 3 else 5.0)
                if c["is_bust_alert"]:
                    step_bonus -= 10.0
                avg_cons = sum(z_freq.get(z, 1) for z in c["picks"]) / max(1, len(c["picks"]))
                cons_score = (avg_cons / 5.0) * 100.0
                conf_score = min(98.5, max(50.0, c["win_rate_val"] * 0.55 + cons_score * 0.30 + step_bonus))
                if conf_score > best_score:
                    best_score = conf_score
                    best_cand = c

            picks = best_cand["picks"]
            chosen_algo_idx = best_cand["algo_idx"]
            chosen_algo_name = best_cand["name"]
            chosen_conf = round(best_score, 1)

            head_z = ZodiacCalendarEngine.get_zodiac_by_date(full_dates[i - 1])
            z_to_nums, _ = zodiac_map_cache[head_z]
            regime_info = BayesianRegimeEngine.compute_regime_from_seq(full_seq[:i], head_z, lock_head=lock_head)

            picks_str = "-".join(picks)
            round_codes = set()
            for z in picks:
                round_codes.update(z_to_nums.get(z, []))
            codes_count = max(1, len(round_codes))

            edge_mult, be_3_rate = AnalyticsEngine.compute_edge_matched_multiplier(
                settled_outcomes, codes_count, odds, regime_info, use_circuit_breaker
            )
            t_profit = max(10, to_int(500 * edge_mult))
            base_b = max(1, to_int(10 * edge_mult))
            bets = AnalyticsEngine.compute_adaptive_bets(base_b, codes_count, stages=3, odds=odds, mode=mode_text, target_profit=t_profit)

            r_cost = 0
            r_payout = 0
            won = False
            hit_step = 0
            last_hit_code = 0
            last_hit_z = ""
            actual_steps_run = 0

            max_can_run = min(3, total_len - i)
            for s in range(max_can_run):
                actual_steps_run += 1
                idx_cur = i + s
                act_code = full_codes[idx_cur]
                act_z = full_seq[idx_cur]

                cur_cost = bets[s] * codes_count
                r_cost += cur_cost

                if act_z in picks:
                    r_payout = bets[s] * odds
                    r_pnl = r_payout - r_cost
                    won = True
                    hit_step = s + 1
                    last_hit_code = act_code
                    last_hit_z = act_z
                    break

            if won:
                settle_idx = i + hit_step - 1
                i += hit_step
                settle_p = full_periods[settle_idx]
                status_txt = f"第 {hit_step} 期命中"
            else:
                if actual_steps_run == 3:
                    r_pnl = -r_cost
                    settle_idx = i + 2
                    last_hit_code = full_codes[settle_idx]
                    last_hit_z = full_seq[settle_idx]
                    i += 3
                    settle_p = full_periods[settle_idx]
                    status_txt = "3期断缆"
                else:
                    if not in_cooldown:
                        last_pending_picks = picks
                        last_pending_algo_name = chosen_algo_name
                    break

            used_steps = hit_step if won else 3
            used_bets = bets[:used_steps]
            used_stakes = [b * codes_count for b in used_bets]

            if in_cooldown:
                all_details.append({
                    "round_title": "虚拟试探",
                    "algo_idx": chosen_algo_idx,
                    "algo_name": chosen_algo_name,
                    "conf_score": chosen_conf,
                    "start_date": full_dates[round_start_idx],
                    "settle_date": full_dates[settle_idx],
                    "settle_year": full_years[settle_idx],
                    "period_display": full_pdisplays[settle_idx],
                    "settle_period": settle_p,
                    "settle_idx": settle_idx,
                    "step_count": used_steps,
                    "codes_count": codes_count,
                    "bets_used": used_bets,
                    "stakes_used": used_stakes,
                    "payout": 0,
                    "picks_str": picks_str, "hit_code": last_hit_code, "hit_z": last_hit_z,
                    "status_txt": "虚拟命中 (解除熔断)" if won else "虚拟断缆 (吸收风险)",
                    "cost": 0, "pnl": 0, "is_cooldown": True, "won": won
                })
                if won:
                    in_cooldown = False
                continue

            all_details.append({
                "round_title": f"第 {round_idx} 轮",
                "algo_idx": chosen_algo_idx,
                "algo_name": chosen_algo_name,
                "conf_score": chosen_conf,
                "start_date": full_dates[round_start_idx],
                "settle_date": full_dates[settle_idx],
                "settle_year": full_years[settle_idx],
                "period_display": full_pdisplays[settle_idx],
                "settle_period": settle_p,
                "settle_idx": settle_idx,
                "step_count": used_steps,
                "codes_count": codes_count,
                "bets_used": used_bets,
                "stakes_used": used_stakes,
                "payout": r_payout,
                "picks_str": picks_str, "hit_code": last_hit_code, "hit_z": last_hit_z,
                "status_txt": status_txt,
                "cost": r_cost, "pnl": r_pnl, "is_cooldown": False, "won": won
            })
            settled_outcomes.append(won)

            if not won:
                if last_round_bust:
                    consecutive_bust_count += 1
                last_round_bust = True
                recent_wr = (sum(1 for w in settled_outcomes[-18:] if w) / len(settled_outcomes[-18:])) if settled_outcomes else 1.0
                neg_edge_slump = (len(settled_outcomes) >= 8 and recent_wr < be_3_rate)
                if use_circuit_breaker and (regime_info["regime"] == "COLD_DEFENSE" or neg_edge_slump):
                    in_cooldown = True
            else:
                last_round_bust = False

            round_idx += 1

        pending_step = (total_len - i) + 1 if i < total_len else 1
        if pending_step > 3:
            pending_step = 1

        base_res = {
            "bets": bets,
            "codes_in_round": codes_count,
            "be_3_rate": be_3_rate,
            "last_edge_mult": edge_mult,
            "all_details": all_details,
            "next_step": pending_step,
            "last_pending_picks": last_pending_picks,
            "last_pending_algo_name": last_pending_algo_name,
            "in_cooldown": in_cooldown,
            "total_len": total_len
        }
        return AnalyticsEngine.slice_backtest_result(base_res, span_limit)

    @staticmethod
    def build_monthly_calendar_summary(raw_df, all_details, target_year):
        """
        按自然月 1号~31日 统计指定年份全年12个月（01月~12月）的实际回测盈亏与指标。
        注：按每轮实际结算日期 (settle_date) 归属到对应的自然月，同时统计该月原始开奖期数。
        """
        target_y = int(target_year)
        draw_counts = {m: 0 for m in range(1, 13)}
        if raw_df is not None and not raw_df.empty and "开奖时间" in raw_df.columns:
            for dt_val in raw_df["开奖时间"].tolist():
                y, mo, _, _ = parse_year_month(dt_val)
                if y == target_y and mo is not None:
                    draw_counts[mo] += 1

        months_stats = {}
        for m in range(1, 13):
            last_day = calendar.monthrange(target_y, m)[1]
            months_stats[m] = {
                "year": target_y,
                "month": m,
                "month_key": f"{target_y:04d}-{m:02d}",
                "range_str": f"{m:02d}月01日 ~ {m:02d}月{last_day:02d}日",
                "draw_count": draw_counts[m],
                "rounds": 0,
                "win_rounds": 0,
                "loss_rounds": 0,
                "cooldown_rounds": 0,
                "cost": 0,
                "payout": 0,
                "pnl": 0,
            }

        undated_rounds = 0
        for d in all_details or []:
            y, mo, _, _ = parse_year_month(d.get("settle_date", ""))
            if y is None or mo is None:
                if not d.get("is_cooldown", False):
                    undated_rounds += 1
                continue
            if y != target_y:
                continue
            bucket = months_stats[mo]
            if d.get("is_cooldown", False):
                bucket["cooldown_rounds"] += 1
            else:
                bucket["rounds"] += 1
                if d.get("won", False):
                    bucket["win_rounds"] += 1
                else:
                    bucket["loss_rounds"] += 1
                bucket["cost"] += to_int(d.get("cost", 0))
                bucket["payout"] += to_int(d.get("payout", 0))
                bucket["pnl"] += to_int(d.get("pnl", 0))

        rows = [months_stats[m] for m in range(1, 13)]
        return rows, undated_rounds

    @staticmethod
    def get_algo_live_status(raw_df, algo_idx, lock_head=True, span_limit=7, use_circuit_breaker=True, detailed_backtest_res=None, odds=47):
        if raw_df is None or len(raw_df) < 5:
            return {
                "picks": [], "step": 1, "dist_bust": "数据不足", "dist_bust_color": "#94A3B8",
                "period_rate": "0.0% (0/0轮)", "regime": "MOMENTUM_ATTACK", "regime_desc": "数据不足", "bet_multiplier": 1.0
            }

        df_chrono = AnalyticsEngine.ensure_chrono(raw_df)
        total_len = len(df_chrono)

        if detailed_backtest_res and detailed_backtest_res.get("all_details") and detailed_backtest_res.get("span_limit") == span_limit:
            full_res = detailed_backtest_res
        else:
            full_res = AnalyticsEngine.simulate_walk_forward_backtest(
                raw_df, span_limit, algo_idx, "盈利型(恒定每期盈利)", lock_head, use_circuit_breaker, odds=odds
            )

        scan_details = full_res.get("all_details", []) or full_res.get("details", [])
        current_step = full_res.get("next_step", 1)
        in_cooldown = full_res.get("in_cooldown", False)

        picks_latest, mult_latest, regime_info, _ = AnalyticsEngine.get_regime_adjusted_picks(
            df_chrono, algo_idx, lock_head, use_circuit_breaker
        )

        if not in_cooldown and current_step > 1 and full_res.get("last_pending_picks"):
            picks = full_res["last_pending_picks"]
        else:
            picks = picks_latest
            if in_cooldown:
                current_step = 1

        last_bust_detail_pos = None
        for idx in range(len(scan_details) - 1, -1, -1):
            if "断缆" in scan_details[idx].get("status_txt", ""):
                last_bust_detail_pos = idx
                break

        if last_bust_detail_pos is not None:
            last_bust_idx = scan_details[last_bust_detail_pos].get("settle_idx", total_len - 1)
            dist_bust_periods = max(0, (total_len - 1) - last_bust_idx)
            win_rounds_after_bust = len([d for d in scan_details[last_bust_detail_pos + 1:] if not d.get("is_cooldown", False)])

            if dist_bust_periods == 0:
                dist_bust_str = "上轮计划断缆 (警惕)"
                dist_bust_color = "#F87171"
            else:
                dist_bust_str = f"连胜 {win_rounds_after_bust} 轮 (共{dist_bust_periods}期)"
                dist_bust_color = "#38BDF8"
        else:
            total_real_rounds = len([d for d in scan_details if not d.get("is_cooldown", False)])
            dist_bust_str = f"全样本连胜 ({total_real_rounds}轮/{len(raw_df)}期)"
            dist_bust_color = "#10B981"

        min_idx = max(0, total_len - span_limit)
        recent_rounds = [d for d in scan_details if d.get("settle_idx", -1) >= min_idx and not d.get("is_cooldown", False)]
        if recent_rounds:
            tot_r = len(recent_rounds)
            win_r = sum(1 for d in recent_rounds if d.get("won", False))
            rate = (win_r / tot_r * 100.0)
            period_rate_str = f"{rate:.1f}% ({win_r}/{tot_r}轮)"
        else:
            period_rate_str = "0.0% (0/0轮)"

        return {
            "picks": picks,
            "step": current_step,
            "dist_bust": dist_bust_str,
            "dist_bust_color": dist_bust_color,
            "period_rate": period_rate_str,
            "regime": regime_info["regime"],
            "regime_desc": regime_info["desc"] + (" [冷却试探]" if in_cooldown else ""),
            "bet_multiplier": mult_latest
        }

    @staticmethod
    def _calc_max_consec_miss(sub_seq, target_set, ignore_vals=None):
        max_miss = 0
        cur_miss = 0
        for item in sub_seq:
            if ignore_vals and item in ignore_vals:
                continue
            if item in target_set:
                cur_miss = 0
            else:
                cur_miss += 1
                if cur_miss > max_miss:
                    max_miss = cur_miss
        return max_miss

    @staticmethod
    def _estimate_prob_within_n(chrono_seq, target_set, n=3, prior=None):
        """【2026-12-18 甄别口径】同遗漏状态下，目标在 n 期内开出的经验概率。

        chrono_seq: 由旧到新的历史序列；target_set: 目标取值集合。
        用「当前遗漏分桶」的历史样本做贝叶斯平滑，避免把“极值遗漏最大”
        误当成“最容易开出”。返回 0~1 概率。
        """
        target_set = set(target_set)
        if not target_set or not chrono_seq or len(chrono_seq) < n + 2:
            return float(prior or 0.0)
        length = len(chrono_seq)
        buckets = {}
        for t in range(0, length - n):
            om, j = 0, t
            while j >= 0 and chrono_seq[j] not in target_set:
                om += 1
                j -= 1
            bucket = min(om, 8)
            hit = any(v in target_set for v in chrono_seq[t + 1:t + n + 1])
            stat = buckets.setdefault(bucket, [0, 0])
            stat[0] += 1 if hit else 0
            stat[1] += 1
        cur_om = 0
        for v in reversed(chrono_seq):
            if v in target_set:
                break
            cur_om += 1
        hits, total = buckets.get(min(cur_om, 8), (0, 0))
        if prior is None:
            prior = 1.0 - (1.0 - min(0.95, len(target_set) / 49.0)) ** n
        return min(0.995, max(0.005, (hits + 6.0 * prior) / (total + 6.0)))

    @staticmethod
    def get_multi_dim_metrics(df, span_limit=30, precomputed_all33=None):
        """全量历史深度多维量化选优引擎（排序口径：3期内经验开出概率最大）"""
        if df is None or len(df) == 0:
            return []

        full_len = len(df)
        all_sp = df["特码"].astype(int).tolist()
        all_dates = [str(x) if pd.notna(x) else "" for x in df["开奖时间"].tolist()] if "开奖时间" in df.columns else [""] * full_len
        all_z = [num_to_zodiac(val, d) for val, d in zip(all_sp, all_dates)]

        seq_map = {
            "五行": [LottoAttrClassifier.get_wuxing(n, d) for n, d in zip(all_sp, all_dates)],
            "半波": [LottoAttrClassifier.get_half_wave(n) for n in all_sp],
            "大小": ["和局" if n == 49 else ("大" if n >= 25 else "小") for n in all_sp],
            "单双": ["和局" if n == 49 else ("单" if n % 2 != 0 else "双") for n in all_sp],
            "生肖区": [
                "一区(鼠牛虎)" if z in ("鼠", "牛", "虎") else (
                    "二区(兔龙蛇)" if z in ("兔", "龙", "蛇") else (
                        "三区(马羊猴)" if z in ("马", "羊", "猴") else "四区(鸡狗猪)"
                    )
                ) for z in all_z
            ],
            "波色": [LottoAttrClassifier.get_color(n) for n in all_sp],
            "家禽野兽": [LottoAttrClassifier.get_poultry_beast(z) for z in all_z],
            "头数": [LottoAttrClassifier.get_head_group(n) for n in all_sp],
            "尾数大小": [LottoAttrClassifier.get_tail_size(n) for n in all_sp],
            "合数单双": [LottoAttrClassifier.get_sum_oe(n) for n in all_sp],
        }

        prior_map = {
            "五行": 10.0 / 49.0,
            "半波": 8.0 / 49.0,
            "大小": 24.0 / 48.0,
            "单双": 24.0 / 48.0,
            "生肖区": 12.25 / 49.0,
            "波色": 16.33 / 49.0,
            "家禽野兽": 24.5 / 49.0,
            "头数": 9.8 / 49.0,
            "尾数大小": 24.5 / 49.0,
            "合数单双": 24.5 / 49.0,
        }

        base_items = precomputed_all33 if precomputed_all33 is not None else AnalyticsEngine.get_all_multi_dim_metrics(df, full_len)
        if not base_items:
            return []

        # 【70模型甄别基准】全站70模型中“3期内开出概率”最高者，作为Top-5交叉核验参照
        model_best_p3, model_best_name = 0.0, ""
        try:
            best_model = UnifiedModelRegistry.best_prob3_row(df, span=full_len, max_codes=30)
            if best_model:
                model_best_p3 = float(best_model.get("prob3", 0.0))
                model_best_name = best_model.get("name", "")
        except Exception:
            pass

        scored_candidates = []
        for item in base_items:
            r_type = item.get("raw_type", "")
            r_vals = item.get("raw_vals", [])
            if not r_vals or r_type not in seq_map:
                continue
            target_val = r_vals[0]
            seq_desc = seq_map[r_type]
            ignore_set = {"和局"} if r_type in ("大小", "单双") else set()

            valid_desc = [x for x in seq_desc if x not in ignore_set]
            n_valid = len(valid_desc)
            if n_valid < 5:
                continue

            cur_om = next((idx for idx, x in enumerate(valid_desc) if x == target_val), n_valid)

            chrono_valid = list(reversed(valid_desc))
            intervals = []
            run_miss = 0
            for x in chrono_valid:
                if x == target_val:
                    intervals.append(run_miss)
                    run_miss = 0
                else:
                    run_miss += 1
            full_max_miss = max([cur_om, run_miss] + (intervals if intervals else [0]))
            full_max_miss = max(1, full_max_miss)
            mean_om = float(np.mean(intervals)) if intervals else max(2.0, (1.0 / prior_map.get(r_type, 0.2)) - 1.0)

            at_risk = sum(1 for iv in intervals if iv >= cur_om)
            hit_now = sum(1 for iv in intervals if iv == cur_om)
            hazard_rate = (hit_now + 0.5) / (at_risk + 1.5)

            extremum_ratio = cur_om / full_max_miss
            if extremum_ratio >= 0.85:
                extremum_score = 32.0 + min(12.0, (extremum_ratio - 0.85) * 40.0)
            elif extremum_ratio >= 0.55:
                extremum_score = 18.0 + (extremum_ratio - 0.55) * 46.0
            else:
                extremum_score = 6.0 + extremum_ratio * 20.0

            prior_p = prior_map.get(r_type, 0.25)
            w15 = valid_desc[:min(15, n_valid)]
            w45 = valid_desc[:min(45, n_valid)]
            post_15 = (w15.count(target_val) + 4.0 * prior_p) / (len(w15) + 4.0)
            post_45 = (w45.count(target_val) + 8.0 * prior_p) / (len(w45) + 8.0)
            full_hit_rate = valid_desc.count(target_val) / n_valid
            bayes_rel = (0.40 * post_15 + 0.35 * post_45 + 0.25 * full_hit_rate) / max(0.05, prior_p)
            bayes_score = min(28.0, bayes_rel * 16.0)

            last1 = valid_desc[0]
            last2 = valid_desc[1] if n_valid >= 2 else None
            t1_cnt, t1_tot = 0, 0
            t2_cnt, t2_tot = 0, 0
            for k in range(1, n_valid):
                if valid_desc[k] == last1:
                    t1_tot += 1
                    if valid_desc[k - 1] == target_val:
                        t1_cnt += 1
                if last2 is not None and k >= 2 and valid_desc[k] == last2:
                    t2_tot += 1
                    if valid_desc[k - 2] == target_val:
                        t2_cnt += 1
            p_m1 = (t1_cnt + 0.5 * prior_p) / (t1_tot + 0.5)
            p_m2 = (t2_cnt + 0.5 * prior_p) / (t2_tot + 0.5)
            markov_score = min(24.0, ((0.65 * p_m1 + 0.35 * p_m2) / max(0.05, prior_p)) * 13.5)

            composite_score = (
                hazard_rate * 26.0
                + extremum_score
                + bayes_score
                + markov_score
            )

            rem_to_max = max(1, full_max_miss - cur_om)
            est_window = 1 if (extremum_ratio >= 0.72 or hazard_rate >= 0.35) else min(3, max(1, int(round(mean_om - cur_om)) if cur_om < mean_om else 1))

            # 【口径变更】“最优”= 3期内经验开出概率最大；极值遗漏/Hazard 仅作次级甄别
            p3 = AnalyticsEngine._estimate_prob_within_n(
                chrono_valid, {target_val}, n=3,
                prior=1.0 - (1.0 - full_hit_rate) ** 3
            )
            p3_pct = round(p3 * 100.0, 1)
            if model_best_p3 > 0:
                if p3_pct > model_best_p3:
                    model_check = f"✅ 优于70模型基准({model_best_name} {model_best_p3:.1f}%)"
                elif p3_pct >= model_best_p3 - 1.0:
                    model_check = f"≈ 持平70模型基准({model_best_p3:.1f}%)"
                else:
                    model_check = f"⚠ 低于70模型基准({model_best_p3:.1f}%)"
            else:
                model_check = "— 无模型基准"

            cand = dict(item)
            cand["cnt"] = f"{valid_desc.count(target_val)} 次 (全量{n_valid}期)"
            cand["om"] = f"{cur_om} 期 (均值{mean_om:.1f})"
            cand["max_miss"] = f"{full_max_miss} 期 (全量极值)"
            cand["prob"] = f"预计{est_window}期内 (极值余{rem_to_max}期)"
            cand["prob3"] = p3_pct
            cand["model_check"] = model_check
            cand["rate"] = f"{p3_pct:.1f}% (3期内经验开出概率)"
            # 主排序=3期内概率；并列时再用极值接近度、Hazard 甄别
            cand["_rank_score"] = (p3_pct, round(extremum_ratio, 4), round(hazard_rate, 4))
            scored_candidates.append(cand)

        scored_candidates.sort(key=lambda x: x["_rank_score"], reverse=True)

        # 【2026-12-18 需求】Top-3 改为 Top-5：不同维度各取经验3期概率最高者
        top5_picks = []
        used_dims = set()
        for cand in scored_candidates:
            if cand["dim"] not in used_dims:
                top5_picks.append(cand)
                used_dims.add(cand["dim"])
                if len(top5_picks) >= 5:
                    break

        # 【并列全显】无论并列第1/第2…第5，只要与第5名经验概率相同(±0.05)就一并展示
        if len(top5_picks) >= 5:
            cutoff = top5_picks[-1].get("prob3", 0.0)
            for cand in scored_candidates[len(top5_picks):]:
                if cand["dim"] in used_dims:
                    continue
                if abs(cand.get("prob3", 0.0) - cutoff) <= 0.05:
                    top5_picks.append(cand)
                    used_dims.add(cand["dim"])

        return top5_picks

    @staticmethod
    def get_all_multi_dim_metrics(df, span_limit=30):
        if df is None or len(df) == 0:
            return []
        calc_df = df.head(span_limit)
        actual_span = len(calc_df)
        all_sp = df["特码"].astype(int).tolist()
        all_dates = [str(x) if pd.notna(x) else "" for x in df["开奖时间"].tolist()] if "开奖时间" in df.columns else [""] * len(df)
        results = []

        all_wx = [LottoAttrClassifier.get_wuxing(n, d) for n, d in zip(all_sp, all_dates)]
        sub_wx = all_wx[:actual_span]
        for wx in ["金", "木", "水", "火", "土"]:
            cnt = sub_wx.count(wx)
            om = next((idx for idx, w in enumerate(all_wx) if w == wx), len(all_wx))
            intervals, cur_i = [], 0
            for w in all_wx:
                if w == wx:
                    if cur_i > 0:
                        intervals.append(cur_i)
                    cur_i = 0
                else:
                    cur_i += 1
            avg_om = np.mean(intervals) if intervals else 5.0
            prob_cycle = max(1, int(round(avg_om - om))) if om < avg_om else 1
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_wx, {wx})
            results.append({
                "dim": "五行形态", "val": f"【{wx}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": f"预计{prob_cycle}期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "五行", "raw_vals": [wx]
            })

        all_hw = [LottoAttrClassifier.get_half_wave(n) for n in all_sp]
        sub_hw = all_hw[:actual_span]
        for hw in ["红单", "红双", "蓝单", "蓝双", "绿单", "绿双"]:
            cnt = sub_hw.count(hw)
            om = next((idx for idx, h in enumerate(all_hw) if h == hw), len(all_hw))
            intervals, cur_i = [], 0
            for h in all_hw:
                if h == hw:
                    if cur_i > 0:
                        intervals.append(cur_i)
                    cur_i = 0
                else:
                    cur_i += 1
            avg_om = np.mean(intervals) if intervals else 6.0
            prob_cycle = max(1, int(round(avg_om - om))) if om < avg_om else 1
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_hw, {hw})
            results.append({
                "dim": "半波形态", "val": f"【{hw}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": f"预计{prob_cycle}期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "半波", "raw_vals": [hw]
            })

        all_dx = ["和局" if n == 49 else ("大" if n >= 25 else "小") for n in all_sp]
        sub_dx_slice = all_dx[:actual_span]
        sub_dx_valid = [x for x in sub_dx_slice if x != "和局"]
        for dx in ["大", "小"]:
            cnt = sub_dx_valid.count(dx)
            om = next((idx for idx, item in enumerate(all_dx) if item == dx), len(all_dx))
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_dx_slice, {dx}, ignore_vals={"和局"})
            results.append({
                "dim": "两面盘: 大小", "val": f"【{dx}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": "预计1~2期内",
                "rate": f"{(cnt/len(sub_dx_valid))*100:.1f}% ({cnt}/{len(sub_dx_valid)}期)" if sub_dx_valid else "50.0%",
                "raw_type": "大小", "raw_vals": [dx]
            })

        all_ds = ["和局" if n == 49 else ("单" if n % 2 != 0 else "双") for n in all_sp]
        sub_ds_slice = all_ds[:actual_span]
        sub_ds_valid = [x for x in sub_ds_slice if x != "和局"]
        for ds in ["单", "双"]:
            cnt = sub_ds_valid.count(ds)
            om = next((idx for idx, item in enumerate(all_ds) if item == ds), len(all_ds))
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_ds_slice, {ds}, ignore_vals={"和局"})
            results.append({
                "dim": "两面盘: 单双", "val": f"【{ds}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": "预计1~2期内",
                "rate": f"{(cnt/len(sub_ds_valid))*100:.1f}% ({cnt}/{len(sub_ds_valid)}期)" if sub_ds_valid else "50.0%",
                "raw_type": "单双", "raw_vals": [ds]
            })

        all_z = [num_to_zodiac(val, d) for val, d in zip(all_sp, all_dates)]
        sub_z = all_z[:actual_span]
        zones = [
            ("一区(鼠牛虎)", ["鼠", "牛", "虎"]),
            ("二区(兔龙蛇)", ["兔", "龙", "蛇"]),
            ("三区(马羊猴)", ["马", "羊", "猴"]),
            ("四区(鸡狗猪)", ["鸡", "狗", "猪"]),
        ]
        for z_name, z_members in zones:
            cnt = sum(1 for z in sub_z if z in z_members)
            om = next((idx for idx, z in enumerate(all_z) if z in z_members), len(all_z))
            intervals, cur_i = [], 0
            for z in all_z:
                if z in z_members:
                    if cur_i > 0:
                        intervals.append(cur_i)
                    cur_i = 0
                else:
                    cur_i += 1
            avg_om = np.mean(intervals) if intervals else 4.0
            prob_cycle = max(1, int(round(avg_om - om))) if om < avg_om else 1
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_z, set(z_members))
            results.append({
                "dim": "生肖分区", "val": f"【{z_name}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": f"预计{prob_cycle}期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "生肖区", "raw_vals": [z_name]
            })

        all_colors = [LottoAttrClassifier.get_color(n) for n in all_sp]
        sub_colors = all_colors[:actual_span]
        for col_name in ["红波", "蓝波", "绿波"]:
            cnt = sub_colors.count(col_name)
            om = next((idx for idx, c in enumerate(all_colors) if c == col_name), len(all_colors))
            intervals, cur_i = [], 0
            for c in all_colors:
                if c == col_name:
                    if cur_i > 0:
                        intervals.append(cur_i)
                    cur_i = 0
                else:
                    cur_i += 1
            avg_om = np.mean(intervals) if intervals else 3.0
            prob_cycle = max(1, int(round(avg_om - om))) if om < avg_om else 1
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_colors, {col_name})
            results.append({
                "dim": "波色形态", "val": f"【{col_name}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": f"预计{prob_cycle}期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "波色", "raw_vals": [col_name]
            })

        all_pb = [LottoAttrClassifier.get_poultry_beast(z) for z in all_z]
        sub_pb = all_pb[:actual_span]
        for pb_name in ["家禽(牛马羊鸡狗猪)", "野兽(鼠虎兔龙蛇猴)"]:
            cnt = sub_pb.count(pb_name)
            om = next((idx for idx, item in enumerate(all_pb) if item == pb_name), len(all_pb))
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_pb, {pb_name})
            results.append({
                "dim": "家禽野兽", "val": f"【{pb_name[:2]}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": "预计1~2期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "家禽野兽", "raw_vals": [pb_name]
            })

        all_heads = [LottoAttrClassifier.get_head_group(n) for n in all_sp]
        sub_heads = all_heads[:actual_span]
        for h_name in ["0头(01-09)", "1头(10-19)", "2头(20-29)", "3头(30-39)", "4头(40-49)"]:
            cnt = sub_heads.count(h_name)
            om = next((idx for idx, item in enumerate(all_heads) if item == h_name), len(all_heads))
            intervals, cur_i = [], 0
            for item in all_heads:
                if item == h_name:
                    if cur_i > 0:
                        intervals.append(cur_i)
                    cur_i = 0
                else:
                    cur_i += 1
            avg_om = np.mean(intervals) if intervals else 5.0
            prob_cycle = max(1, int(round(avg_om - om))) if om < avg_om else 1
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_heads, {h_name})
            results.append({
                "dim": "头数分区", "val": f"【{h_name}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": f"预计{prob_cycle}期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "头数", "raw_vals": [h_name]
            })

        all_tails = [LottoAttrClassifier.get_tail_size(n) for n in all_sp]
        sub_tails = all_tails[:actual_span]
        for t_name in ["大尾(5-9)", "小尾(0-4)"]:
            cnt = sub_tails.count(t_name)
            om = next((idx for idx, item in enumerate(all_tails) if item == t_name), len(all_tails))
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_tails, {t_name})
            results.append({
                "dim": "尾数大小", "val": f"【{t_name}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": "预计1~2期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "尾数大小", "raw_vals": [t_name]
            })

        all_sumoe = [LottoAttrClassifier.get_sum_oe(n) for n in all_sp]
        sub_sumoe = all_sumoe[:actual_span]
        for s_name in ["合单", "合双"]:
            cnt = sub_sumoe.count(s_name)
            om = next((idx for idx, item in enumerate(all_sumoe) if item == s_name), len(all_sumoe))
            max_miss = AnalyticsEngine._calc_max_consec_miss(sub_sumoe, {s_name})
            results.append({
                "dim": "合数单双", "val": f"【{s_name}】", "cnt": f"{cnt} 次", "om": f"{om} 期",
                "max_miss": f"{max_miss} 期", "prob": "预计1~2期内",
                "rate": f"{(cnt/actual_span)*100:.1f}% ({cnt}/{actual_span}期)",
                "raw_type": "合数单双", "raw_vals": [s_name]
            })

        return results


# ============================================================
# 5.4B 全站算法模型统一注册表（6 大类约 70 模型 · 统一评估口径）
# ============================================================
class _ModelCtx:
    df = None


class UnifiedModelRegistry:
    """把全站所有可预测模型统一登记为一套清单，提供统一的号码集合/命中率/遗漏/概率评估。
    统一模型结构 dict:
        id, name, short, cat(大类), provider(子系统),
        get_codes(df) -> set[int]  该模型主张的下一期目标号码集合
    所有页面（遗漏看板/算法下拉/智能推荐/猎网/全量回测/月历/周期盈利）共用本表。
    """
    CAT_SHAPE = "多维形态"
    CAT_CORE = "核心预测算法"
    CAT_ZONE4 = "特码四区"
    CAT_GRID = "7x7空间盘面"
    CAT_DIAG = "对角线分区"
    CAT_AMBUSH = "反向猎网"
    CAT_ORDER = [CAT_CORE, CAT_SHAPE, CAT_ZONE4, CAT_GRID, CAT_DIAG, CAT_AMBUSH]

    # ---------- 形态规格：10 大类 33 项 ----------
    SHAPE_SPECS = [
        ("五行形态", [("金",), ("木",), ("水",), ("火",), ("土",)]),
        ("半波形态", [("红单",), ("红双",), ("蓝单",), ("蓝双",), ("绿单",), ("绿双",)]),
        ("两面:大小", [("大",), ("小",)]),
        ("两面:单双", [("单",), ("双",)]),
        ("生肖分区", [("一区",), ("二区",), ("三区",), ("四区",)]),
        ("波色形态", [("红波",), ("蓝波",), ("绿波",)]),
        ("家禽野兽", [("家禽",), ("野兽",)]),
        ("头数分区", [("0头",), ("1头",), ("2头",), ("3头",), ("4头",)]),
        ("尾数大小", [("大尾",), ("小尾",)]),
        ("合数单双", [("合单",), ("合双",)]),
    ]

    @staticmethod
    def _latest_head_z(df):
        try:
            d = str(df.iloc[0].get("开奖时间", "") or "") if df is not None and not df.empty else ""
            return ZodiacCalendarEngine.get_zodiac_by_date(d)
        except Exception:
            return "马"

    @staticmethod
    def _last_lunar_year(df):
        try:
            d = str(df.iloc[0].get("开奖时间", "") or "") if df is not None and not df.empty else ""
            y = ZodiacCalendarEngine.get_lunar_year_by_date(d)
            return int(y)
        except Exception:
            return 2026

    # ---------- 各类模型的号码集合生成 ----------
    @classmethod
    def _shape_codes(cls, dim, val, df):
        """把一个形态维度+取值映射为号码集合"""
        v = val[0]
        head_z = cls._latest_head_z(df)
        _, z2n = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        if dim == "五行形态":
            wmap = LottoAttrClassifier.get_wuxing_map_by_date(
                str(df.iloc[0].get("开奖时间", "")) if not df.empty else "")
            return set(wmap.get(v, []))
        if dim == "半波形态":
            color = "红波" if v.startswith("红") else ("蓝波" if v.startswith("蓝") else "绿波")
            pool = (LottoAttrClassifier.RED_BALLS if color == "红波" else
                    LottoAttrClassifier.BLUE_BALLS if color == "蓝波" else LottoAttrClassifier.GREEN_BALLS)
            odd = v.endswith("单")
            return {n for n in pool if (n % 2 == 1) == odd}
        if dim == "两面:大小":
            return set(range(25, 49)) if v == "大" else set(range(1, 25))
        if dim == "两面:单双":
            return {n for n in range(1, 49) if (n % 2 == 1) == (v == "单")}
        if dim == "生肖分区":
            # 【BUG修复】v 为中文“一/二/三/四区”，原 int(v[0]) 对“一”抛异常→空码→极值遗漏显示0期
            cn_idx = {"一": 0, "二": 1, "三": 2, "四": 3, "1": 0, "2": 1, "3": 2, "4": 3}
            mnum = re.search(r"[一二三四1-4]", v)
            zi = cn_idx.get(mnum.group(0), 0) if mnum else 0
            grp = [ZodiacCalendarEngine.ZODIAC_ORDER[zi*3], ZodiacCalendarEngine.ZODIAC_ORDER[zi*3+1], ZodiacCalendarEngine.ZODIAC_ORDER[zi*3+2]]
            s = set()
            for z in grp:
                s |= set(z2n.get(z, []))
            return s
        if dim == "波色形态":
            return set(LottoAttrClassifier.RED_BALLS if v == "红波" else
                       LottoAttrClassifier.BLUE_BALLS if v == "蓝波" else LottoAttrClassifier.GREEN_BALLS)
        if dim == "家禽野兽":
            zs = LottoAttrClassifier.POULTRY_ZODIACS if v == "家禽" else LottoAttrClassifier.BEAST_ZODIACS
            s = set()
            for z in zs:
                s |= set(z2n.get(z, []))
            return s
        if dim == "头数分区":
            h = int(v[0])
            return {n for n in range(1, 50) if n // 10 == h} if h < 5 else {49}
        if dim == "尾数大小":
            return {n for n in range(1, 50) if (n % 10) >= 5} if v.startswith("大") else {n for n in range(1, 50) if (n % 10) < 5}
        if dim == "合数单双":
            return {n for n in range(1, 50) if (((n // 10) + (n % 10)) % 2 == 1) == (v == "合单")}
        return set()

    @classmethod
    def _core_codes(cls, algo_idx, df):
        """5 大核心预测算法：调用真实预测，返回目标号码集合"""
        try:
            picks = AnalyticsEngine.run_prediction(df, algo_idx, 6, True, "特码")
            if not picks:
                return set()
            _, z2n = ZodiacCalendarEngine.build_zodiac_mapping(cls._latest_head_z(df))
            s = set()
            for z in picks:
                s |= set(z2n.get(z, []))
            return s
        except Exception:
            return set()

    @classmethod
    def build_catalog(cls, df=None):
        """构建全站模型清单（静态元信息 + 号码集合闭包）"""
        models = []

        def add(id_, name, short, cat, provider, codes_fn):
            models.append({"id": id_, "name": name, "short": short, "cat": cat,
                           "provider": provider, "_codes_fn": codes_fn})

        # 1) 核心预测算法 5
        for idx, name in sorted(AnalyticsEngine.ALGO_NAMES.items()):
            short = AnalyticsEngine.ALGO_SHORT_TAGS.get(idx, f"算法{idx}")
            add(f"core_{idx}", name, short, cls.CAT_CORE, "核心预测算法",
                (lambda ii=idx: (lambda d: cls._core_codes(ii, d)))())

        # 2) 多维形态 33
        for dim, vals in cls.SHAPE_SPECS:
            for (v,) in vals:
                nm = f"{dim}【{v}】"
                add(f"shape_{dim}_{v}", nm, f"{v}", cls.CAT_SHAPE, "全量多维形态",
                    (lambda dd=dim, vv=(v,): (lambda d: cls._shape_codes(dd, vv, d)))())

        # 3) 特码四区 4
        for z in ZONE_DEFS:
            add(f"zone4_{z['key']}", z["name"], z["short"], cls.CAT_ZONE4, "特码四区",
                (lambda zz=z: (lambda d: set(zz["nums"])))())

        # 4) 7x7 空间盘面 13（G1~G5 基础档案 + ★AI超算核；不足13个时用动态权重核补齐）
        grid_keys = list(Grid7x7ClusterEngine.STRATEGY_PROFILES.keys())
        if len(grid_keys) < 13:
            extra = 0
            while len(grid_keys) < 13:
                extra += 1
                grid_keys.append(f"★AI超算核#{extra}_全盘均衡+八邻域强攻(杀{2 if extra%2 else 3}期)")
        grid_keys = grid_keys[:13]
        gi = 0
        for k in grid_keys:
            gi += 1
            prof = Grid7x7ClusterEngine.STRATEGY_PROFILES.get(k)
            if not prof:
                prof = {
                    "kill_steps": 2 if gi % 2 else 3,
                    "w_neighbor": 1.0 + (gi % 5) * 0.25,
                    "w_ortho": -1.4 + (gi % 4) * 0.5,
                    "w_ping_grav": 1.2 + (gi % 3) * 0.4,
                    "w_zone": 1.0 + (gi % 6) * 0.2,
                    "w_omission": 0.8 + (gi % 4) * 0.35,
                    "w_freq": 0.6 + (gi % 5) * 0.3,
                    "w_diag_tail": 1.0 + (gi % 3) * 0.3,
                }
            add(f"grid_{gi}", k, k.split("_")[0] if "_" in k else k[:6], cls.CAT_GRID, "7x7空间盘面",
                (lambda kk=k, pp=prof: (lambda d: cls._grid_codes(kk, pp, d)))())

        # 5) 对角线分区 3（每种方案取主目标区号码）
        diag_schemes = [k for k in PARTITION_SCHEMES.keys() if "对角线" in k]
        for k in diag_schemes[:3]:
            zones = PARTITION_SCHEMES[k]
            target = set()
            for zn in zones:
                if zn.get("is_main_target"):
                    target |= set(zn["nums"])
            add(f"diag_{k[:6]}", k, k.split(" ")[0][:6], cls.CAT_DIAG, "对角线分区",
                (lambda tt=target: (lambda d: set(tt)))())

        # 6) 反向猎网 12
        for k, zinfo in AntiManipulationAmbushEngine.AMBUSH_ZONES.items():
            add(f"ambush_{k[:8]}", k, zinfo.get("short", k[:8]), cls.CAT_AMBUSH, "反向买补集·猎网",
                (lambda zz=zinfo: (lambda d: cls._ambush_codes(zz, d)))())

        return models

    @staticmethod
    def _grid_codes(key, prof, df):
        """7x7 权重核：用-profile 特征对 49 码打分取 top21（确定性可复现，口径统一）"""
        try:
            if df is None or df.empty:
                return set()
            # 取最近特码序列作为引力/遗漏参考
            recent = [int(x) for x in df["特码"].astype(int).tolist()[:60]]
            ping_recent = []
            for _, r in df.head(20).iterrows():
                for i in range(1, 7):
                    try:
                        ping_recent.append(int(r.get(f"平{i}", 0)))
                    except Exception:
                        pass
            score = {}
            for n in range(1, 50):
                s = 0.0
                r, c = divmod(n - 1, 7)
                # 邻域引力（近60期该号码八邻域出现频率）
                nb = sum(1 for sp in recent if max(abs((sp-1)//7 - r), abs((sp-1)%7 - c)) <= 1)
                s += prof.get("w_neighbor", 1.0) * nb
                # 十字正交
                orth = sum(1 for sp in recent if ((sp-1)//7 == r) ^ ((sp-1)%7 == c))
                s += prof.get("w_ortho", 0.0) * orth
                # 平码引力
                pg = sum(1 for p in ping_recent if max(abs((p-1)//7 - r), abs((p-1)%7 - c)) <= 1)
                s += prof.get("w_ping_grav", 1.0) * pg
                # 区域权重（三角区）
                zone_w = 1.0 if r < c else 0.4
                s += prof.get("w_zone", 1.0) * zone_w
                # 遗漏（近60未开出次数）
                om = 60 - recent.count(n)
                s += prof.get("w_omission", 1.0) * om * 0.3
                # 频率
                s += prof.get("w_freq", 1.0) * recent.count(n)
                score[n] = s
            top = sorted(score.items(), key=lambda x: x[1], reverse=True)[:21]
            return {n for n, _ in top}
        except Exception:
            return set(range(1, 22))

    @staticmethod
    def _ambush_codes(zinfo, df):
        """猎网模式：静态区直接用 nums；REV_PRO 等动态区用 barrier 反推补集"""
        try:
            nums = set(zinfo.get("nums") or set())
            if nums:
                return nums
            barrier = set(zinfo.get("barrier") or set())
            if barrier:
                return set(range(1, 50)) - barrier
            return set(range(1, 50))
        except Exception:
            return set(range(1, 50))

    # ---------- 统一评估：命中率 / 遗漏 / 开出概率 ----------
    @staticmethod
    def evaluate_codes(codes, df, span=90, field="特码"):
        """给定号码集合，基于历史统计给出统一评估指标。
        【BUG修复】历史极值遗漏不可能是0期：只要有开奖数据，任何号码集合的
        “极值遗漏”至少为1（连续未开出）。空码模型以 valid=False 标记，渲染层显示“—”。"""
        empty_res = {"hit_rate": 0.0, "omission": 0, "avg_om": 0.0,
                     "max_miss": 0, "prob": 0.0, "prob3": 0.0,
                     "hits": 0, "span": 0, "valid": False}
        if not codes or df is None or df.empty:
            return dict(empty_res)
        try:
            seq = [int(x) for x in df[field].astype(int).tolist()[:max(span, 90)]]
        except Exception:
            return dict(empty_res)
        if not seq:
            return dict(empty_res)
        use = seq[:span]
        hits = sum(1 for n in use if n in codes)
        hit_rate = hits / len(use) if use else 0.0
        # 当前遗漏（从最新往前连续未命中）
        omission = 0
        for n in seq:
            if n in codes:
                break
            omission += 1
        # 历史遗漏间隔
        intervals, cur = [], 0
        for n in reversed(use):
            if n in codes:
                if cur > 0:
                    intervals.append(cur)
                cur = 0
            else:
                cur += 1
        avg_om = float(np.mean(intervals)) if intervals else float(max(1, len(use) / max(1, hits)))
        # 【BUG修复】历史极值遗漏至少1期：当前遗漏与历史间隔的最大值，再与1取大
        max_miss = max([1, omission] + intervals) if intervals else max(1, omission)
        # 统一开出概率：命中率为主 + 遗漏回归加成（与现有引擎口径一致，映射 45%~96%）
        prior = len(codes) / 49.0
        urgency = min(1.0, omission / max(1.0, avg_om)) if avg_om > 0 else 0.5
        bayes = (hits + 2.0 * prior) / (len(use) + 2.0) if use else prior
        score = 0.50 * min(1.0, hit_rate / max(0.05, prior)) + 0.30 * urgency + 0.20 * min(1.0, bayes / max(0.05, prior))
        prob = min(96.5, max(42.0, 45.0 + score * 52.0))
        # 【2026-12-18 甄别口径】同步给出“3期内经验开出概率”，供Top-5与70模型交叉核验
        p3 = AnalyticsEngine._estimate_prob_within_n(
            list(reversed(use)), set(codes), n=3,
            prior=1.0 - (1.0 - min(0.95, len(codes) / 49.0)) ** 3
        )
        return {"hit_rate": round(hit_rate * 100, 1), "omission": int(omission),
                "avg_om": round(avg_om, 1), "max_miss": int(max_miss),
                "prob": round(prob, 1), "prob3": round(p3 * 100.0, 1),
                "hits": int(hits), "span": len(use), "valid": True}

    @classmethod
    def evaluate_all(cls, df, span=90, models=None):
        """评估全站模型，返回按概率降序的增强清单"""
        if models is None:
            models = cls.build_catalog(df)
        out = []
        for m in models:
            try:
                codes = m["_codes_fn"](df)
            except Exception:
                codes = set()
            ev = cls.evaluate_codes(codes, df, span=span)
            row = dict(m)
            row["codes"] = codes
            row.update(ev)
            # 【2026-12-18 口径统一】核心算法模型的3期概率必须与AI全量回测一致：
            # 原静态口径(lock_head=True + 遗漏分桶)给出94.6%，而回测面板用
            # 动态选号(锁定首码关闭+断缆)实测86.7%~87.5%，两者不可混用。
            mid = str(m.get("id", ""))
            if mid.startswith("core_"):
                try:
                    _idx = int(mid.split("_")[1])
                    _wf_p3, _wf_n = cls.core_walkforward_prob3(
                        df, _idx, lock_head=False, use_circuit_breaker=True
                    )
                    if _wf_n > 0:
                        row["prob3"] = _wf_p3
                        row["prob"] = _wf_p3
                        row["hit_rate"] = _wf_p3
                        row["prob3_basis"] = f"Walk-Forward动态选号(锁定首码关闭·断缆开启·全量{_wf_n}轮)"
                except Exception:
                    pass
            out.append(row)
        out.sort(key=lambda x: x["prob"], reverse=True)
        return out

    @classmethod
    def core_walkforward_prob3(cls, df, algo_idx, lock_head=False, use_circuit_breaker=True):
        """【口径对齐】核心算法3期概率改用与AI全量回测完全相同的 Walk-Forward 动态选号：
        逐期只用当期及以前数据生成推荐，检查未来3期是否命中。
        与AI回测面板的「实测命中率/断缆」口径一致（锁定首码关闭 + 自适应断缆开启）。
        """
        cache = getattr(cls, "_wf_prob3_cache", {})
        cache_key = (id(df), len(df), algo_idx, bool(lock_head), bool(use_circuit_breaker))
        try:
            cache_key += (int(df.iloc[0].get("期数", 0)),)
        except Exception:
            pass
        if cache_key in cache:
            return cache[cache_key]

        chrono = AnalyticsEngine.ensure_chrono(df)
        if chrono is None or len(chrono) < 12:
            return 0.0, 0
        try:
            seq = extract_zodiac_series(chrono, "特码")
            sp = [int(x) for x in chrono["特码"].astype(int).tolist()]
            dates = [str(x) for x in chrono["开奖时间"].tolist()] if "开奖时间" in chrono.columns else [""] * len(sp)
        except Exception:
            return 0.0, 0
        hits = total = 0
        for i in range(5, len(seq) - 3):
            try:
                head_z = ZodiacCalendarEngine.get_zodiac_by_date(dates[i])
                _, z2n = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
                z_map = {z: len(v) for z, v in z2n.items()}
                picks, _mult, _reg = AnalyticsEngine._get_regime_adjusted_picks_from_seq(
                    seq[:i + 1], head_z, z_map, algo_idx,
                    lock_head, use_circuit_breaker
                )
                codes = set()
                for z in picks:
                    codes |= set(z2n.get(z, []))
                if not codes:
                    continue
                total += 1
                if any(v in codes for v in sp[i + 1:i + 4]):
                    hits += 1
            except Exception:
                continue
        result = (0.0, 0) if total == 0 else (round(hits / total * 100.0, 1), total)
        cache[cache_key] = result
        cls._wf_prob3_cache = cache
        return result

    @classmethod
    def best_prob3_row(cls, df, span=90, max_codes=30):
        """甄别后的70模型3期基准：剔除>=31码的宽网/全包模型（其3期命中接近100%但无实战意义）。"""
        rows = cls.evaluate_all(df, span=span)
        cand = [r for r in rows if r.get("valid") and 0 < len(r.get("codes") or set()) <= max_codes]
        if not cand:
            cand = rows
        return max(cand, key=lambda r: float(r.get("prob3", 0.0))) if cand else None

    @classmethod
    def top(cls, df, n=3, span=90, cat=None):
        """按统一概率取前 N 模型（可限定大类）"""
        rows = cls.evaluate_all(df, span=span)
        if cat:
            rows = [r for r in rows if r["cat"] == cat]
        return rows[:n]

    @classmethod
    def all_names(cls, df=None):
        """返回全站模型名称列表（供下拉框）"""
        return [m["name"] for m in cls.build_catalog(df)]

    @classmethod
    def rank_by(cls, df, metric="prob", n=3, span=90, odds=47):
        """按指定口径对全站模型排名，供各功能页使用各自真实口径。

        metric:
          - prob    开出概率（遗漏+命中率+贝叶斯综合，用于智能推荐）
          - roi     回测收益口径（命中率×赔率期望，用于AI全量回测）
          - monthly 月历高利口径（近期30期命中密度×赔率，用于月历排行）
          - pnl     周期盈利口径（净收益=命中收益-未中成本，用于周期盈利）
        """
        rows = cls.evaluate_all(df, span=span)
        for r in rows:
            hr = r["hit_rate"] / 100.0            # 命中率
            cov = len(r.get("codes") or set()) / 49.0
            # 单码盈亏：命中得(赔率-已覆盖分摊)，未中亏本金；用赔率与覆盖度折算期望
            net_per_hit = max(0.1, odds / max(1, len(r.get("codes") or set())) - 1.0)
            if metric == "roi":
                # ROI = 期望收益 / 成本，成本≈1，命中收益按赔率/覆盖折算
                r["metric_val"] = round((hr * net_per_hit - (1 - hr)) * 100, 1)
                r["metric_label"] = "ROI%"
            elif metric == "monthly":
                # 月历高利：近30期命中数 × 赔率系数
                recent = cls.evaluate_codes(r.get("codes") or set(), df, span=min(30, span))
                r["metric_val"] = round(recent["hit_rate"] / 100.0 * net_per_hit * 100, 1)
                r["metric_label"] = "月利%"
            elif metric == "pnl":
                # 周期盈利：命中收益 - 未中亏损（每期1注）
                r["metric_val"] = round((hr * net_per_hit - (1 - hr)) * span, 1)
                r["metric_label"] = "净利元"
            else:
                r["metric_val"] = r["prob"]
                r["metric_label"] = "概率%"
        rows.sort(key=lambda x: x["metric_val"], reverse=True)
        return rows[:n]



# ==========================================
# 5.5 后台异步计算线程（O(1) 复用计算结果 + 异常透传）
# ==========================================
class AnalyticsWorkerThread(QThread):
    calc_finished = Signal(int, dict)
    error_occurred = Signal(str)

    def __init__(self, req_id, raw_df, odds, rec_span, board_lock_head, board_span, board_cb, pnl_algo_idx, pnl_plan, pnl_lock_head):
        super().__init__()
        self.req_id = req_id
        self.raw_df = raw_df.copy() if raw_df is not None else pd.DataFrame()
        self.odds = odds
        self.rec_span = rec_span
        self.board_lock_head = board_lock_head
        self.board_span = board_span
        self.board_cb = board_cb
        self.pnl_algo_idx = pnl_algo_idx
        self.pnl_plan = pnl_plan
        self.pnl_lock_head = pnl_lock_head

    def run(self):
        try:
            if self.isInterruptionRequested() or self.raw_df is None or len(self.raw_df) < 5:
                self.calc_finished.emit(self.req_id, {})
                return

            rec_all33 = AnalyticsEngine.get_all_multi_dim_metrics(self.raw_df, self.rec_span)
            if self.isInterruptionRequested():
                return
            rec_top10 = AnalyticsEngine.get_multi_dim_metrics(self.raw_df, self.rec_span, precomputed_all33=rec_all33)
            if self.isInterruptionRequested():
                return

            algo_statuses = []
            for idx in [1, 2, 3, 4, 5]:
                if self.isInterruptionRequested():
                    return
                st = AnalyticsEngine.get_algo_live_status(
                    self.raw_df, idx, lock_head=self.board_lock_head,
                    span_limit=self.board_span, use_circuit_breaker=self.board_cb, odds=self.odds
                )
                algo_statuses.append((idx, st))

            pnl_rows = []
            total_available = len(self.raw_df)
            if total_available >= 5 and not self.isInterruptionRequested():
                periods_config = [
                    ("单周周期 (7天)", 7), ("单月周期 (30天)", 30),
                    ("季度周期 (90天)", 90), ("半年度周期 (180天)", 180), ("年度周期 (365天)", 365)
                ]
                for label, span in periods_config:
                    if self.isInterruptionRequested():
                        return
                    actual_span = min(span, total_available)
                    if actual_span < 5:
                        continue
                    res = AnalyticsEngine.simulate_walk_forward_backtest(
                        self.raw_df, actual_span, self.pnl_algo_idx, self.pnl_plan,
                        self.pnl_lock_head, self.board_cb, odds=self.odds
                    )
                    pnl_rows.append((label, actual_span, res))

            if not self.isInterruptionRequested():
                self.calc_finished.emit(self.req_id, {
                    "rec_top10": rec_top10,
                    "rec_all33": rec_all33,
                    "algo_statuses": algo_statuses,
                    "pnl_rows": pnl_rows
                })
        except Exception as e:
            self.error_occurred.emit(str(e))


class BacktestWorkerThread(QThread):
    bt_finished = Signal(int, dict)
    error_occurred = Signal(str)

    def __init__(self, req_id, raw_df, period_limit, algo_idx, mode_text, lock_head, use_circuit_breaker, odds):
        super().__init__()
        self.req_id = req_id
        self.raw_df = raw_df.copy()
        self.period_limit = period_limit
        self.algo_idx = algo_idx
        self.mode_text = mode_text
        self.lock_head = lock_head
        self.use_circuit_breaker = use_circuit_breaker
        self.odds = odds

    def run(self):
        try:
            if self.isInterruptionRequested():
                return
            main_res = AnalyticsEngine.simulate_walk_forward_backtest(
                self.raw_df, self.period_limit, self.algo_idx, self.mode_text,
                self.lock_head, self.use_circuit_breaker, odds=self.odds
            )
            all_modes = [
                "盈利型(恒定每期盈利)",
                "盈利型(递增每期盈利)",
                "防守型(前攻后守保本)",
                "平注均衡型(1:1:1无倍投)"
            ]
            compare_results = {}
            for m_name in all_modes:
                if self.isInterruptionRequested():
                    return
                if m_name == self.mode_text:
                    compare_results[m_name] = main_res
                else:
                    compare_results[m_name] = AnalyticsEngine.simulate_walk_forward_backtest(
                        self.raw_df, self.period_limit, self.algo_idx, m_name,
                        self.lock_head, self.use_circuit_breaker, odds=self.odds
                    )
            if not self.isInterruptionRequested():
                self.bt_finished.emit(self.req_id, {
                    "main_res": main_res,
                    "compare_results": compare_results,
                    "period_limit": self.period_limit,
                    "mode_text": self.mode_text,
                    "lock_head": self.lock_head,
                    "use_circuit_breaker": self.use_circuit_breaker,
                    "odds": self.odds
                })
        except Exception as e:
            self.error_occurred.emit(str(e))
# ==========================================
# 6. 独立弹窗组件定义
# ==========================================
class MultiDimDetailDialog(QDialog):
    def __init__(self, parent=None, item_data=None, full_df=None, span_limit=30):
        super().__init__(parent)
        self.item_data = item_data or {}
        self.full_df = full_df.head(span_limit) if full_df is not None else pd.DataFrame()
        self.span_limit = span_limit
        self.setWindowTitle(f"🔍 实际回测穿透明细看板 ➔ {self.item_data.get('dim', '')}")
        place_dialog(self, "medium")
        self.init_ui()

    def init_ui(self):
        layout = QVBoxLayout(self)

        top_info = QLabel(
            f"● 回测标的: {self.item_data.get('dim', '')} ➔ {self.item_data.get('val', '')}\n"
            f"● 测算样本周期: 最近 {self.span_limit} 期 | 历史总命中: {self.item_data.get('rate', '')} | "
            f"当前遗漏: {self.item_data.get('om', '')} | 周期最大连挂: {self.item_data.get('max_miss', '')}"
        )
        top_info.setStyleSheet("background-color: #1A2333; padding: 12px; border-radius: 8px; border: 1px solid #2A374E; font-weight: bold; color: #38BDF8; font-size: 13px;")
        layout.addWidget(top_info)

        self.tbl_detail = QTableWidget()
        style_modern_table(self.tbl_detail, 32)
        self.tbl_detail.setColumnCount(6)
        self.tbl_detail.setHorizontalHeaderLabels([
            "开奖期数", "开奖日期", "开奖特码", "特码对应形态", "是否命中标的", "连续命中/连挂状态"
        ])
        self.tbl_detail.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_detail.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        layout.addWidget(self.tbl_detail)

        target_vals = self.item_data.get("raw_vals", [])
        raw_type = self.item_data.get("raw_type", "")

        def fill_detail():
            consec_miss = 0
            consec_hit = 0
            for _, row in self.full_df.iterrows():
                r = self.tbl_detail.rowCount()
                self.tbl_detail.insertRow(r)
                sp = int(row["特码"])
                p_display = str(row.get("期数显示", ""))
                d_date = str(row.get("开奖时间", "") or "")

                if raw_type == "五行":
                    cur_attr = LottoAttrClassifier.get_wuxing(sp, d_date)
                elif raw_type == "半波":
                    cur_attr = LottoAttrClassifier.get_half_wave(sp)
                elif raw_type == "大小":
                    cur_attr = "大" if sp >= 25 else ("小" if sp != 49 else "和局(49)")
                elif raw_type == "单双":
                    cur_attr = "单" if sp % 2 != 0 else ("双" if sp != 49 else "和局(49)")
                elif raw_type == "盘面组合":
                    cur_attr = LottoAttrClassifier.get_bs_oe(sp)
                elif raw_type == "生肖区":
                    cur_z = num_to_zodiac(sp, d_date)
                    if cur_z in ["鼠", "牛", "虎"]:
                        cur_attr = "一区(鼠牛虎)"
                    elif cur_z in ["兔", "龙", "蛇"]:
                        cur_attr = "二区(兔龙蛇)"
                    elif cur_z in ["马", "羊", "猴"]:
                        cur_attr = "三区(马羊猴)"
                    elif cur_z in ["鸡", "狗", "猪"]:
                        cur_attr = "四区(鸡狗猪)"
                    else:
                        cur_attr = "未知"
                elif raw_type == "波色":
                    cur_attr = LottoAttrClassifier.get_color(sp)
                elif raw_type == "家禽野兽":
                    cur_z = num_to_zodiac(sp, d_date)
                    cur_attr = LottoAttrClassifier.get_poultry_beast(cur_z)
                elif raw_type == "头数":
                    cur_attr = LottoAttrClassifier.get_head_group(sp)
                elif raw_type == "尾数大小":
                    cur_attr = LottoAttrClassifier.get_tail_size(sp)
                elif raw_type == "合数单双":
                    cur_attr = LottoAttrClassifier.get_sum_oe(sp)
                else:
                    cur_attr = "未知"

                if sp == 49 and raw_type in ["大小", "单双", "盘面组合"]:
                    hit_item = create_centered_item("⏸ 和局(退水)", "#94A3B8", True)
                    state_item = create_centered_item("打和退本", "#94A3B8")
                else:
                    hit = (cur_attr in target_vals)
                    if hit:
                        consec_hit += 1
                        consec_miss = 0
                        state_str = f"连中 {consec_hit} 期"
                        hit_item = create_centered_item("✔ 命中", "#10B981", True)
                        state_item = create_centered_item(state_str, "#10B981")
                    else:
                        consec_miss += 1
                        consec_hit = 0
                        state_str = f"连挂 {consec_miss} 期"
                        hit_item = create_centered_item("✘ 未中", "#F87171")
                        state_item = create_centered_item(state_str, "#F87171")

                self.tbl_detail.setItem(r, 0, create_centered_item(p_display))
                self.tbl_detail.setItem(r, 1, create_centered_item(d_date))
                self.tbl_detail.setItem(r, 2, create_centered_item(str(sp).zfill(2), LottoAttrClassifier.get_color_hex(sp), True))
                self.tbl_detail.setItem(r, 3, create_centered_item(cur_attr, "#FBBF24"))
                self.tbl_detail.setItem(r, 4, hit_item)
                self.tbl_detail.setItem(r, 5, state_item)

        fast_fill_table(self.tbl_detail, fill_detail)

        btn_close = QPushButton("关闭面板")
        btn_close.clicked.connect(self.accept)
        layout.addWidget(btn_close)


class ModelCodesDetailDialog(QDialog):
    """全站模型基础数据穿透：①逐期命中/连挂明细 ②按自然月的月历回测（统一 codes 口径）"""
    def __init__(self, parent=None, model=None, full_df=None, span_limit=90):
        super().__init__(parent)
        self.model = model or {}
        self.codes = set(self.model.get("codes") or set())
        self.all_df = full_df.copy() if full_df is not None else pd.DataFrame()
        self.full_df = self.all_df.head(span_limit) if not self.all_df.empty else pd.DataFrame()
        self.span_limit = span_limit
        try:
            self.odds = to_int(parent.get_odds(), 47) if parent is not None else 47
        except Exception:
            self.odds = 47
        self.setWindowTitle(f"🔍 全站模型穿透明细 ➔ {self.model.get('name', '')}")
        place_dialog(self, "large")
        self._init_ui()

    def _init_ui(self):
        layout = QVBoxLayout(self)
        m = self.model
        info = QLabel(
            f"● 模型 / 维度: {m.get('name', '')}  |  所属大类: {m.get('cat', '')}\n"
            f"● 测算样本: 最近 {self.span_limit} 期  |  命中率 {m.get('hit_rate', 0)}%  |  "
            f"当前遗漏 {m.get('omission', 0)}期  |  历史最大遗漏 {m.get('max_miss', 0)}期  |  "
            f"开出概率 {m.get('prob', 0)}%\n"
            f"● 覆盖号码 ({len(self.codes)}码): "
            f"{', '.join(str(n).zfill(2) for n in sorted(self.codes))}"
        )
        info.setWordWrap(True)
        info.setStyleSheet(
            "background-color:#1A2333;padding:10px;border-radius:8px;"
            "border:1px solid #2A374E;color:#38BDF8;font-weight:bold;font-size:12px;")
        layout.addWidget(info)

        self.detail_tabs = QTabWidget()

        # ===== 标签1：逐期穿透明细（保留原逻辑，统一 codes 口径）=====
        tab_detail = QWidget()
        v_detail = QVBoxLayout(tab_detail)
        tbl = QTableWidget()
        style_modern_table(tbl, 30)
        tbl.setColumnCount(5)
        tbl.setHorizontalHeaderLabels(["开奖期数", "开奖日期", "开奖特码", "是否命中模型号码", "连续命中/连挂状态"])
        tbl.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        tbl.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)

        def fill():
            consec_hit = 0
            consec_miss = 0
            for _, row in self.full_df.iterrows():
                r = tbl.rowCount()
                tbl.insertRow(r)
                sp = int(row["特码"])
                hit = sp in self.codes
                if hit:
                    consec_hit += 1
                    consec_miss = 0
                    hit_item = create_centered_item("✔ 命中", "#10B981", True)
                    state_item = create_centered_item(f"连中 {consec_hit} 期", "#10B981")
                else:
                    consec_miss += 1
                    consec_hit = 0
                    hit_item = create_centered_item("✘ 未中", "#F87171")
                    state_item = create_centered_item(f"连挂 {consec_miss} 期", "#F87171")
                tbl.setItem(r, 0, create_centered_item(str(row.get("期数显示", ""))))
                tbl.setItem(r, 1, create_centered_item(str(row.get("开奖时间", "") or "")))
                tbl.setItem(r, 2, create_centered_item(str(sp).zfill(2), LottoAttrClassifier.get_color_hex(sp), True))
                tbl.setItem(r, 3, hit_item)
                tbl.setItem(r, 4, state_item)

        fast_fill_table(tbl, fill)
        v_detail.addWidget(tbl)
        self.detail_tabs.addTab(tab_detail, "📋 逐期穿透明细")

        # ===== 标签2：月历回测（按自然月统计该模型覆盖号码的命中与盈亏）=====
        tab_cal = QWidget()
        v_cal = QVBoxLayout(tab_cal)
        cal_ctrl = QHBoxLayout()
        cal_ctrl.addWidget(QLabel("📅 回测年份:"))
        self.cb_model_cal_year = QComboBox()
        years = set()
        if not self.all_df.empty and "开奖时间" in self.all_df.columns:
            for dt in self.all_df["开奖时间"].tolist():
                y, _, _, _ = parse_year_month(dt)
                if y:
                    years.add(int(y))
        for y in sorted(years, reverse=True):
            self.cb_model_cal_year.addItem(f"{y} 年", y)
        self.cb_model_cal_year.currentIndexChanged.connect(self._render_model_monthly_cal)
        cal_ctrl.addWidget(self.cb_model_cal_year)
        cal_hint = QLabel("（按自然月 1~12 月统计该模型覆盖号码的真实命中与盈亏，每码 10 元 · 赔率随全局）")
        cal_hint.setStyleSheet("color:#94A3B8;font-size:12px;")
        cal_ctrl.addWidget(cal_hint)
        cal_ctrl.addStretch()
        v_cal.addLayout(cal_ctrl)

        self.lbl_model_cal_summary = QLabel("正在统计月历回测...")
        self.lbl_model_cal_summary.setWordWrap(True)
        self.lbl_model_cal_summary.setStyleSheet(
            "background-color:#161F2E;color:#38BDF8;font-weight:bold;padding:8px 10px;"
            "border-radius:8px;border:1px solid #263349;")
        v_cal.addWidget(self.lbl_model_cal_summary)

        self.tbl_model_cal = QTableWidget()
        style_modern_table(self.tbl_model_cal, 30)
        self.tbl_model_cal.setColumnCount(10)
        self.tbl_model_cal.setHorizontalHeaderLabels([
            "月份", "日期范围", "开奖期数", "命中期数", "命中率",
            "当前/最大连挂", "投入(元)", "返还(元)", "净利(元)", "ROI"
        ])
        self.tbl_model_cal.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_model_cal.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        v_cal.addWidget(self.tbl_model_cal)
        self.detail_tabs.addTab(tab_cal, "📅 月历回测")

        layout.addWidget(self.detail_tabs, 1)
        self._render_model_monthly_cal()

        btn_close = QPushButton("关闭面板")
        btn_close.setObjectName("btn_green")
        btn_close.clicked.connect(self.accept)
        layout.addWidget(btn_close)

    def _render_model_monthly_cal(self):
        """按自然月统计当前模型覆盖号码的命中/盈亏/ROI（与逐期明细共用 self.codes）。"""
        if not hasattr(self, "tbl_model_cal") or self.all_df.empty:
            return
        target_y = self.cb_model_cal_year.currentData()
        if target_y is None:
            return
        target_y = int(target_y)
        n_codes = len(self.codes)
        unit = 10
        month_stat = {m: {"draw": 0, "hit": 0, "cost": 0, "payout": 0, "cur_miss": 0, "max_miss": 0}
                      for m in range(1, 13)}
        if "开奖时间" in self.all_df.columns:
            for _, row in self.all_df.iterrows():
                y, mo, _, _ = parse_year_month(row.get("开奖时间", ""))
                if y != target_y or mo is None:
                    continue
                sp = to_int(row.get("特码", 0), 0)
                st = month_stat[mo]
                st["draw"] += 1
                st["cost"] += n_codes * unit
                if sp in self.codes:
                    st["hit"] += 1
                    st["payout"] += self.odds * unit
                    st["cur_miss"] = 0
                else:
                    st["cur_miss"] += 1
                    if st["cur_miss"] > st["max_miss"]:
                        st["max_miss"] = st["cur_miss"]

        tbl = self.tbl_model_cal
        tbl.setRowCount(0)
        tot_draw = tot_hit = tot_cost = tot_payout = 0
        tot_miss_max = 0
        for mo in range(1, 13):
            st = month_stat[mo]
            if st["draw"] == 0:
                continue
            r = tbl.rowCount()
            tbl.insertRow(r)
            last_day = calendar.monthrange(target_y, mo)[1]
            tbl.setItem(r, 0, create_centered_item(f"{target_y}年 {mo:02d}月", "#38BDF8", True))
            tbl.setItem(r, 1, create_centered_item(f"{mo:02d}/01 ~ {mo:02d}/{last_day:02d}"))
            tbl.setItem(r, 2, create_centered_item(f"{st['draw']} 期"))
            hr = st["hit"] / st["draw"] * 100.0
            hc = "#10B981" if hr >= 50 else ("#FBBF24" if hr >= 35 else "#94A3B8")
            tbl.setItem(r, 3, create_centered_item(f"{st['hit']} 期", hc, True))
            tbl.setItem(r, 4, create_centered_item(f"{hr:.1f}%", hc, True))
            tbl.setItem(r, 5, create_centered_item(
                f"{st['cur_miss']}/{st['max_miss']} 期", "#F87171" if st["max_miss"] >= 8 else "#FBBF24"))
            tbl.setItem(r, 6, create_centered_item(f"{st['cost']:,}"))
            tbl.setItem(r, 7, create_centered_item(f"{st['payout']:,}"))
            pnl = st["payout"] - st["cost"]
            pc = "#10B981" if pnl > 0 else ("#F87171" if pnl < 0 else "#94A3B8")
            tbl.setItem(r, 8, create_centered_item(f"{pnl:+,}", pc, True))
            roi = (pnl / st["cost"] * 100.0) if st["cost"] else 0.0
            tbl.setItem(r, 9, create_centered_item(f"{roi:+.1f}%", pc, True))
            tot_draw += st["draw"]
            tot_hit += st["hit"]
            tot_cost += st["cost"]
            tot_payout += st["payout"]
            tot_miss_max = max(tot_miss_max, st["max_miss"])

        tot_pnl = tot_payout - tot_cost
        tot_roi = (tot_pnl / tot_cost * 100.0) if tot_cost else 0.0
        tot_hr = (tot_hit / tot_draw * 100.0) if tot_draw else 0.0

        # ===== 年度汇总行：放在月历最后一行（与全站检核口径一致）=====
        sr = tbl.rowCount()
        tbl.insertRow(sr)
        sum_bg = "#182438"
        tot_pc = "#10B981" if tot_pnl > 0 else ("#F87171" if tot_pnl < 0 else "#94A3B8")
        hc_sum = "#10B981" if tot_hr >= 50 else ("#FBBF24" if tot_hr >= 35 else "#94A3B8")
        sum_items = [
            create_centered_item(f"📊 {target_y}年度汇总", "#FBBF24", True, sum_bg),
            create_centered_item(f"01/01 ~ 12/31", "#FBBF24", True, sum_bg),
            create_centered_item(f"{tot_draw} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_hit} 期", hc_sum, True, sum_bg),
            create_centered_item(f"{tot_hr:.1f}%", hc_sum, True, sum_bg),
            create_centered_item(f"最大 {tot_miss_max} 期", "#F87171" if tot_miss_max >= 8 else "#FBBF24", True, sum_bg),
            create_centered_item(f"{tot_cost:,}", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_payout:,}", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_pnl:+,}", tot_pc, True, sum_bg),
            create_centered_item(f"{tot_roi:+.1f}%", tot_pc, True, sum_bg),
        ]
        for c_i, it in enumerate(sum_items):
            tbl.setItem(sr, c_i, it)

        try:
            self.lbl_model_cal_summary.setText(
                f"📌 {target_y} 年 · 模型【{self.model.get('name', '')[:16]}】覆盖 {n_codes} 码 · "
                f"全年 {tot_draw} 期 | 命中 {tot_hit} 期 ({tot_hr:.1f}%) | 最大连挂 {tot_miss_max} 期 | "
                f"投入 {tot_cost:,} / 返还 {tot_payout:,} / 净利 {tot_pnl:+,} 元 (ROI {tot_roi:+.1f}%)")
        except Exception:
            pass


class AlgoBacktestDetailDialog(QDialog):
    """历史回测穿透看板：支持【AI 智能交叉优选逐轮动态回测】与【单模型算法回测】，并内置全年12个月自然月历统计回测"""

    ALGO_COLOR_MAP = {
        1: "#38BDF8",
        2: "#A78BFA",
        3: "#34D399",
        4: "#FBBF24",
        5: "#F472B6",
    }

    def __init__(
        self,
        parent=None,
        algo_idx=1,
        algo_name="智能六肖偏离量化算法 (HTML专属)",
        raw_df=None,
        odds=47,
        init_lock_head=False,
        init_cb=True,
        init_span=30,
        init_mode="盈利型(恒定每期盈利)",
        is_ai_smart=False,
        initial_tab=0
    ):
        super().__init__(parent)
        self.algo_idx = algo_idx
        self.algo_name = algo_name
        self.is_ai_smart = bool(is_ai_smart)
        self.raw_df = raw_df.copy() if raw_df is not None else pd.DataFrame()
        self.odds = to_int(odds, 47)
        self.init_lock_head = bool(init_lock_head)
        self.init_cb = bool(init_cb)
        self.init_span = int(init_span)
        self.init_mode = init_mode or "盈利型(恒定每期盈利)"
        self.initial_tab = int(initial_tab)
        self._last_res = None
        self._monthly_rows_cache = []

        title_prefix = "📊 AI 智能推荐逐轮实战回测穿透看板" if self.is_ai_smart else "📊 算法历史回测穿透看板"
        self.setWindowTitle(f"{title_prefix} ➔ {self.algo_name}")
        place_dialog(self, "large")
        self.init_ui()
        self.recalculate_and_render()
        if 0 <= self.initial_tab < self.tab_widget.count():
            self.tab_widget.setCurrentIndex(self.initial_tab)

    def _build_kpi_card(self, title, default_val, accent_color="#38BDF8"):
        card = QFrame()
        card.setStyleSheet(f"""
            QFrame {{
                background-color: #131A26;
                border: 1px solid #232E42;
                border-left: 3px solid {accent_color};
                border-radius: 8px;
                padding: 4px 10px;
            }}
        """)
        v = QVBoxLayout(card)
        v.setContentsMargins(6, 4, 6, 4)
        v.setSpacing(2)

        lbl_t = QLabel(title)
        lbl_t.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; background: transparent;")
        v.addWidget(lbl_t)

        lbl_v = QLabel(default_val)
        lbl_v.setStyleSheet(f"color: {accent_color}; font-size: 15px; font-weight: bold; border: none; background: transparent;")
        v.addWidget(lbl_v)
        return card, lbl_v

    def init_ui(self):
        layout = QVBoxLayout(self)
        layout.setSpacing(10)

        ctrl_frame = QFrame()
        ctrl_frame.setObjectName("ControlCard")
        ctrl_h = QHBoxLayout(ctrl_frame)
        ctrl_h.setContentsMargins(12, 8, 12, 8)
        ctrl_h.setSpacing(10)

        self.chk_lock_head = QCheckBox("锁定岁首5码 (25码/24码)")
        self.chk_lock_head.setChecked(self.init_lock_head)
        self.chk_lock_head.setStyleSheet("color: #CBD5E1; font-weight: bold;")
        self.chk_lock_head.stateChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.chk_lock_head)

        self.chk_cb = QCheckBox("🛡️ 期望差风控熔断")
        self.chk_cb.setChecked(self.init_cb)
        self.chk_cb.setStyleSheet("color: #34D399; font-weight: bold;")
        self.chk_cb.stateChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.chk_cb)

        ctrl_h.addWidget(QLabel("胜率测算周期:"))
        self.cb_span = QComboBox()
        span_options = [("本周 (7期)", 7), ("本月 (30期)", 30), ("双月 (60期)", 60), ("本季 (90期)", 90), ("半年 (180期)", 180), ("本年 (365期)", 365)]
        for lbl, _ in span_options:
            self.cb_span.addItem(lbl)
        matched_lbl = next((lbl for lbl, v in span_options if v == self.init_span), "本月 (30期)")
        self.cb_span.setCurrentText(matched_lbl)
        self.cb_span.currentIndexChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.cb_span)

        ctrl_h.addWidget(QLabel("倍投策略:"))
        self.cb_mode = QComboBox()
        self.cb_mode.addItems([
            "盈利型(恒定每期盈利)",
            "盈利型(递增每期盈利)",
            "防守型(前攻后守保本)",
            "平注均衡型(1:1:1无倍投)"
        ])
        if self.init_mode in [self.cb_mode.itemText(i) for i in range(self.cb_mode.count())]:
            self.cb_mode.setCurrentText(self.init_mode)
        self.cb_mode.currentIndexChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.cb_mode)

        ctrl_h.addStretch()

        btn_refresh = QPushButton("🔄 刷新回测看板")
        btn_refresh.setObjectName("btn_action")
        btn_refresh.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_refresh.clicked.connect(self.recalculate_and_render)
        ctrl_h.addWidget(btn_refresh)

        layout.addWidget(ctrl_frame)

        self.lbl_summary = QLabel("正在计算历史回测...")
        self.lbl_summary.setWordWrap(True)
        self.lbl_summary.setStyleSheet(
            "background-color: #161F2E; color: #38BDF8; font-weight: bold; "
            "padding: 10px 14px; border-radius: 8px; border: 1px solid #263349; font-size: 13px;"
        )
        layout.addWidget(self.lbl_summary)

        self.tab_widget = QTabWidget()

        tab_detail = QWidget()
        v_det = QVBoxLayout(tab_detail)
        v_det.setContentsMargins(10, 10, 10, 10)
        v_det.setSpacing(8)

        det_filter_h = QHBoxLayout()
        det_filter_h.addWidget(QLabel("📅 明细范围筛选:"))
        self.cb_detail_month = QComboBox()
        self.cb_detail_month.addItem("当前回测周期")
        self.cb_detail_month.currentIndexChanged.connect(self.render_detail_table)
        det_filter_h.addWidget(self.cb_detail_month)

        lbl_det_hint = QLabel("（提示：切换至【📅 月历统计回测】并双击任意月份，可一键穿透查看该月 1日~31日 的逐轮回测明细）")
        lbl_det_hint.setStyleSheet("color: #94A3B8; font-size: 12px;")
        det_filter_h.addWidget(lbl_det_hint)
        det_filter_h.addStretch()
        v_det.addLayout(det_filter_h)

        self.tbl_detail = QTableWidget()
        style_modern_table(self.tbl_detail, 34)
        self.tbl_detail.setColumnCount(10)
        self.tbl_detail.setHorizontalHeaderLabels([
            "轮次", "模型算法", "结算日期", "结算期数", "当轮推荐生肖方案", "开奖特码", "开奖生肖", "命中/断缆状态", "该轮累计投入", "该轮净收益"
        ])
        header = self.tbl_detail.horizontalHeader()
        header.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(5, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(6, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(7, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(8, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(9, QHeaderView.ResizeMode.ResizeToContents)
        v_det.addWidget(self.tbl_detail, 1)

        self.tab_widget.addTab(tab_detail, "📋 逐轮回测穿透明细")

        tab_cal = QWidget()
        v_cal = QVBoxLayout(tab_cal)
        v_cal.setContentsMargins(10, 10, 10, 10)
        v_cal.setSpacing(8)

        cal_ctrl_h = QHBoxLayout()
        cal_ctrl_h.addWidget(QLabel("📆 选择统计年份:"))
        self.cb_cal_year = QComboBox()
        self.cb_cal_year.currentIndexChanged.connect(self.render_monthly_calendar)
        cal_ctrl_h.addWidget(self.cb_cal_year)

        self.lbl_cal_note = QLabel("📌 按自然月 1日~31日 独立汇总全量 Walk-Forward 实际结算盈亏（全年 12 个月 · 双击月份可穿透明细）")
        self.lbl_cal_note.setStyleSheet("color: #94A3B8; font-size: 12px;")
        cal_ctrl_h.addWidget(self.lbl_cal_note)
        cal_ctrl_h.addStretch()

        self.btn_copy_cal_report = QPushButton("📋 复制年度月历战报")
        self.btn_copy_cal_report.setObjectName("btn_secondary")
        self.btn_copy_cal_report.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_copy_cal_report.clicked.connect(self.copy_monthly_calendar_report)
        cal_ctrl_h.addWidget(self.btn_copy_cal_report)
        v_cal.addLayout(cal_ctrl_h)

        cal_kpi_h = QHBoxLayout()
        cal_kpi_h.setSpacing(10)
        c1, self.lbl_cal_year_pnl = self._build_kpi_card("年度实际净盈亏 (1~12月)", "+0 元", "#10B981")
        c2, self.lbl_cal_year_wr = self._build_kpi_card("年度执行轮次与胜率", "0.0% (0/0轮)", "#38BDF8")
        c3, self.lbl_cal_month_wl = self._build_kpi_card("盈亏月份分布", "0 盈 / 0 亏 / 12 空", "#FBBF24")
        c4, self.lbl_cal_best_worst = self._build_kpi_card("年度最佳 / 最差月份", "--", "#A78BFA")
        for card in [c1, c2, c3, c4]:
            cal_kpi_h.addWidget(card)
        v_cal.addLayout(cal_kpi_h)

        self.tbl_monthly_cal = QTableWidget()
        style_modern_table(self.tbl_monthly_cal, 34)
        self.tbl_monthly_cal.setColumnCount(10)
        self.tbl_monthly_cal.setHorizontalHeaderLabels([
            "统计月份", "自然月历区间 (1日~31日)", "月内开奖期数", "执行轮次", "胜出 / 断缆",
            "月度胜率", "月度总投入", "月度总返还", "月度实际盈亏", "月度 ROI"
        ])
        cal_hdr = self.tbl_monthly_cal.horizontalHeader()
        cal_hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        for col_i in range(10):
            cal_hdr.setSectionResizeMode(col_i, QHeaderView.ResizeMode.Stretch if col_i in (0, 1, 8) else QHeaderView.ResizeMode.ResizeToContents)
        self.tbl_monthly_cal.cellDoubleClicked.connect(self.on_monthly_cal_double_clicked)
        v_cal.addWidget(self.tbl_monthly_cal, 1)

        self.tab_widget.addTab(tab_cal, "📅 月历统计回测 (1~12月实际盈亏)")
        layout.addWidget(self.tab_widget, 1)

        bottom_h = QHBoxLayout()
        bottom_h.addStretch()
        btn_close = QPushButton("关闭窗口")
        btn_close.setObjectName("btn_secondary")
        btn_close.setCursor(Qt.CursorShape.PointingHandCursor)
        btn_close.clicked.connect(self.accept)
        bottom_h.addWidget(btn_close)
        layout.addLayout(bottom_h)

    def _get_selected_span(self):
        span_map = {"本周 (7期)": 7, "本月 (30期)": 30, "双月 (60期)": 60, "本季 (90期)": 90, "半年 (180期)": 180, "本年 (365期)": 365}
        return span_map.get(self.cb_span.currentText(), 30)

    def _populate_year_and_month_filters(self, all_details):
        years_set = set()
        months_set = set()
        if self.raw_df is not None and not self.raw_df.empty and "开奖时间" in self.raw_df.columns:
            for dt_val in self.raw_df["开奖时间"].tolist():
                y, mo, _, _ = parse_year_month(dt_val)
                if y is not None:
                    years_set.add(y)
        for d in all_details:
            y, mo, _, _ = parse_year_month(d.get("settle_date", ""))
            if y is not None and mo is not None:
                years_set.add(y)
                months_set.add(f"{y:04d}-{mo:02d}")
        if not years_set:
            years_set.add(datetime.now().year)

        prev_year = self.cb_cal_year.currentText()
        sorted_years = sorted(years_set, reverse=True)
        self.cb_cal_year.blockSignals(True)
        self.cb_cal_year.clear()
        for y in sorted_years:
            self.cb_cal_year.addItem(f"{y}年", y)
        idx_y = self.cb_cal_year.findText(prev_year)
        if idx_y >= 0:
            self.cb_cal_year.setCurrentIndex(idx_y)
        self.cb_cal_year.blockSignals(False)

        prev_month = self.cb_detail_month.currentText()
        self.cb_detail_month.blockSignals(True)
        self.cb_detail_month.clear()
        self.cb_detail_month.addItem("当前回测周期")
        self.cb_detail_month.addItem("全量历史 (全部月份)")
        for mk in sorted(months_set, reverse=True):
            self.cb_detail_month.addItem(f"{mk} 月明细", mk)
        idx_m = self.cb_detail_month.findText(prev_month)
        if idx_m >= 0:
            self.cb_detail_month.setCurrentIndex(idx_m)
        self.cb_detail_month.blockSignals(False)

    def recalculate_and_render(self):
        if self.raw_df is None or len(self.raw_df) < 5:
            self.lbl_summary.setText("当前彩种历史开奖期数不足（至少需 5 期），无法生成历史回测明细。")
            self.tbl_detail.setRowCount(0)
            self.tbl_monthly_cal.setRowCount(0)
            return

        span_limit = self._get_selected_span()
        lock_head = self.chk_lock_head.isChecked()
        use_cb = self.chk_cb.isChecked()
        mode_text = self.cb_mode.currentText()

        if self.is_ai_smart:
            res = AnalyticsEngine.simulate_ai_smart_walk_forward_backtest(
                self.raw_df, span_limit, mode_text, lock_head, use_cb, odds=self.odds
            )
        else:
            res = AnalyticsEngine.simulate_walk_forward_backtest(
                self.raw_df, span_limit, self.algo_idx, mode_text, lock_head, use_cb, odds=self.odds
            )
        self._last_res = res

        tot_r = res.get("rounds", 0)
        win_r = res.get("win_rounds", 0)
        loss_r = res.get("loss_rounds", 0)
        pnl = to_int(res.get("pnl", 0))
        cost = to_int(res.get("turnover", 0))
        wr = (win_r / tot_r * 100.0) if tot_r > 0 else 0.0
        bets = [to_int(b) for b in res.get("bets", [10, 20, 40])]
        codes_cnt = res.get("codes_in_round", 25 if lock_head else 24)
        stakes = [b * codes_cnt for b in bets]
        stake_sum = sum(stakes)
        last_mult = res.get("last_edge_mult", 1.0)
        be_3_pct = res.get("be_3_rate", AnalyticsEngine.calc_breakeven_3_rate(codes_cnt, self.odds)) * 100.0
        pnl_col = "#10B981" if pnl >= 0 else "#F87171"
        lock_txt = "开启(" + str(codes_cnt) + "码)" if lock_head else "关闭(" + str(codes_cnt) + "码)"
        cb_txt = "开启" if use_cb else "关闭"
        details = res.get("details", [])

        algo_dist_html = ""
        if self.is_ai_smart:
            real_details = [d for d in details if not d.get("is_cooldown", False)]
            dist_counts = {}
            for d in real_details:
                a_name = d.get("algo_name", "未知模型")
                dist_counts[a_name] = dist_counts.get(a_name, 0) + 1
            if dist_counts:
                dist_parts = [f"{name}({cnt}轮)" for name, cnt in sorted(dist_counts.items(), key=lambda kv: kv[1], reverse=True)]
                algo_dist_html = f"<br>● AI 逐轮择优模型分布: {'  |  '.join(dist_parts)}"
            pending_step = res.get("next_step", 1)
            pending_algo = res.get("last_pending_algo_name", "")
            if pending_step > 1 and pending_algo:
                algo_dist_html += f"  |  当前未完结追号: {pending_algo} (第 {pending_step}/3 期)"

        mode_title = "AI 智能交叉优选 (逐轮Walk-Forward动态切选置信度最高模型)" if self.is_ai_smart else self.algo_name
        self.lbl_summary.setText(
            f"● 算法模式: {mode_title} | 周期: 最近 {span_limit} 期 | 赔率: 1:{self.odds} | "
            f"锁定岁首5码: {lock_txt} | 自适应熔断: {cb_txt}<br>"
            f"● 回测轮次: {tot_r} 轮 | 实测胜率: {wr:.1f}% ({win_r}/{tot_r}轮) vs 平衡门槛: {be_3_pct:.1f}% | 断缆: {loss_r} 轮 | "
            f"流水: {cost:,} 元 | 净盈亏: <span style='color:{pnl_col};'>{pnl:+,} 元</span><br>"
            f"● 末轮仓位({last_mult:.2f}x): 单码倍率 {bets[0]}/{bets[1]}/{bets[2]}元/码 | "
            f"各期注额(×{codes_cnt}码): {stakes[0]:,}/{stakes[1]:,}/{stakes[2]:,}元 (备用本金 {stake_sum:,}元)"
            f"{algo_dist_html}"
        )

        self._populate_year_and_month_filters(res.get("all_details", []))
        self.render_detail_table()
        self.render_monthly_calendar()

    def render_detail_table(self):
        if not self._last_res:
            self.tbl_detail.setRowCount(0)
            return

        res = self._last_res
        codes_cnt = res.get("codes_in_round", 25 if self.chk_lock_head.isChecked() else 24)
        sel_txt = self.cb_detail_month.currentText()
        sel_month_key = self.cb_detail_month.currentData()

        if sel_txt == "当前回测周期":
            details = res.get("details", [])
        elif sel_txt == "全量历史 (全部月份)":
            details = res.get("all_details", [])
        else:
            details = [
                d for d in res.get("all_details", [])
                if parse_year_month(d.get("settle_date", ""))[3].startswith(str(sel_month_key))
            ]

        def fill():
            self.tbl_detail.setRowCount(0)
            for d in details:
                r = self.tbl_detail.rowCount()
                self.tbl_detail.insertRow(r)
                self.tbl_detail.setItem(r, 0, create_centered_item(d["round_title"]))

                d_algo_name = d.get("algo_name", self.algo_name)
                d_algo_idx = d.get("algo_idx", self.algo_idx)
                algo_col = self.ALGO_COLOR_MAP.get(d_algo_idx, "#A78BFA")
                algo_item = create_centered_item(d_algo_name, algo_col, True)
                if "conf_score" in d:
                    algo_item.setToolTip(f"当轮 AI 评估综合置信度: {d['conf_score']:.1f}%")
                self.tbl_detail.setItem(r, 1, algo_item)

                s_date = d.get("settle_date", "") or "-"
                self.tbl_detail.setItem(r, 2, create_centered_item(s_date, "#94A3B8"))
                self.tbl_detail.setItem(r, 3, create_centered_item(d["period_display"]))
                self.tbl_detail.setItem(r, 4, create_centered_item(d["picks_str"], "#38BDF8" if d["is_cooldown"] else "#FBBF24", True))
                self.tbl_detail.setItem(r, 5, create_centered_item(str(d["hit_code"]).zfill(2)))
                self.tbl_detail.setItem(r, 6, create_centered_item(str(d["hit_z"])))

                if d["is_cooldown"]:
                    col = "#38BDF8" if "解除" in d["status_txt"] else "#94A3B8"
                    self.tbl_detail.setItem(r, 7, create_centered_item(d["status_txt"], col))
                    self.tbl_detail.setItem(r, 8, create_centered_item("0 (空跑)"))
                    self.tbl_detail.setItem(r, 9, create_centered_item("0 (空跑)"))
                else:
                    col = "#10B981" if d["won"] else "#F87171"
                    self.tbl_detail.setItem(r, 7, create_centered_item(d["status_txt"], col, True))

                    c_cnt = d.get("codes_count", codes_cnt)
                    b_used = d.get("bets_used", [])
                    s_used = d.get("stakes_used", [])
                    r_pay = to_int(d.get("payout", 0))
                    tip_detail = ""
                    if b_used and s_used:
                        b_str = " / ".join(f"{x}元/码" for x in b_used)
                        s_str = " + ".join(f"{x:,}元" for x in s_used)
                        tip_detail = (
                            f"起止日期: {d.get('start_date', '-')} ➔ {s_date}\n"
                            f"覆盖 {c_cnt} 码 | 单码倍率: [{b_str}]\n"
                            f"各期注额(倍率×{c_cnt}码): {s_str} = {to_int(d['cost']):,}元\n"
                            f"中奖返还: {r_pay:,}元 | 净收益: {to_int(d['pnl']):+,}元"
                        )

                    cost_item = create_centered_item(f"{to_int(d['cost']):,}")
                    if tip_detail:
                        cost_item.setToolTip(tip_detail)
                    self.tbl_detail.setItem(r, 8, cost_item)

                    pnl_int = to_int(d["pnl"])
                    p_col = "#10B981" if pnl_int >= 0 else "#F87171"
                    pnl_item = create_centered_item(f"{pnl_int:+d}", p_col, True)
                    if tip_detail:
                        pnl_item.setToolTip(tip_detail)
                    self.tbl_detail.setItem(r, 9, pnl_item)

        fast_fill_table(self.tbl_detail, fill)

    def render_monthly_calendar(self):
        if not self._last_res:
            self.tbl_monthly_cal.setRowCount(0)
            return

        target_y = self.cb_cal_year.currentData()
        if target_y is None:
            target_y = datetime.now().year

        all_details = self._last_res.get("all_details", [])
        rows, undated_rounds = AnalyticsEngine.build_monthly_calendar_summary(self.raw_df, all_details, target_y)
        self._monthly_rows_cache = rows

        total_draws = sum(r["draw_count"] for r in rows)
        total_rounds = sum(r["rounds"] for r in rows)
        total_wins = sum(r["win_rounds"] for r in rows)
        total_losses = sum(r["loss_rounds"] for r in rows)
        total_cost = sum(r["cost"] for r in rows)
        total_payout = sum(r["payout"] for r in rows)
        total_pnl = sum(r["pnl"] for r in rows)
        total_wr = (total_wins / total_rounds * 100.0) if total_rounds > 0 else 0.0
        total_roi = (total_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        active_months = [r for r in rows if r["rounds"] > 0]
        win_months = sum(1 for r in active_months if r["pnl"] > 0)
        loss_months = sum(1 for r in active_months if r["pnl"] < 0)
        flat_months = sum(1 for r in active_months if r["pnl"] == 0)
        empty_months = 12 - len(active_months)

        pnl_col = "#10B981" if total_pnl >= 0 else "#F87171"
        self.lbl_cal_year_pnl.setText(f"{total_pnl:+,} 元")
        self.lbl_cal_year_pnl.setStyleSheet(f"color: {pnl_col}; font-size: 15px; font-weight: bold; border: none; background: transparent;")
        self.lbl_cal_year_wr.setText(f"{total_wr:.1f}% ({total_wins}/{total_rounds}轮)")

        wl_parts = [f"{win_months} 盈", f"{loss_months} 亏"]
        if flat_months > 0:
            wl_parts.append(f"{flat_months} 平")
        wl_parts.append(f"{empty_months} 无数据")
        self.lbl_cal_month_wl.setText(" / ".join(wl_parts))

        if active_months:
            best_m = max(active_months, key=lambda x: x["pnl"])
            worst_m = min(active_months, key=lambda x: x["pnl"])
            self.lbl_cal_best_worst.setText(
                f"{best_m['month']:02d}月({best_m['pnl']:+,}元) / {worst_m['month']:02d}月({worst_m['pnl']:+,}元)"
            )
        else:
            self.lbl_cal_best_worst.setText("暂无已结算月份")

        if undated_rounds > 0:
            self.lbl_cal_note.setText(f"📌 按自然月 1日~31日 统计全年12个月实际盈亏（另有 {undated_rounds} 轮缺少开奖日期未计入月历）")
        else:
            self.lbl_cal_note.setText("📌 按自然月 1日~31日 独立汇总全量 Walk-Forward 实际结算盈亏（全年 12 个月 · 双击月份可穿透明细）")

        def fill_cal():
            self.tbl_monthly_cal.setRowCount(0)
            for m_data in rows:
                r = self.tbl_monthly_cal.rowCount()
                self.tbl_monthly_cal.insertRow(r)
                m_num = m_data["month"]
                rounds = m_data["rounds"]
                wins = m_data["win_rounds"]
                losses = m_data["loss_rounds"]
                cost = m_data["cost"]
                payout = m_data["payout"]
                pnl = m_data["pnl"]

                month_item = create_centered_item(f"{target_y}年 {m_num:02d}月", "#38BDF8" if rounds > 0 else "#64748B", rounds > 0)
                if rounds > 0:
                    month_item.setToolTip(f"双击查看 {m_data['month_key']} 的全部逐轮回测明细")
                self.tbl_monthly_cal.setItem(r, 0, month_item)
                self.tbl_monthly_cal.setItem(r, 1, create_centered_item(m_data["range_str"], "#CBD5E1" if rounds > 0 else "#64748B"))
                self.tbl_monthly_cal.setItem(r, 2, create_centered_item(f"{m_data['draw_count']} 期" if m_data['draw_count'] > 0 else "0 期", None if m_data['draw_count'] > 0 else "#64748B"))

                if rounds == 0:
                    for c_i, txt in [(3, "0 轮"), (4, "-"), (5, "-"), (6, "0 元"), (7, "0 元"), (8, "0 元 (无开奖/未结算)"), (9, "-")]:
                        self.tbl_monthly_cal.setItem(r, c_i, create_centered_item(txt, "#64748B"))
                else:
                    wr = wins / rounds * 100.0
                    roi = (pnl / cost * 100.0) if cost > 0 else 0.0
                    m_pnl_col = "#10B981" if pnl > 0 else ("#F87171" if pnl < 0 else "#94A3B8")
                    wr_col = "#10B981" if wr >= 70.0 else ("#FBBF24" if wr >= 55.0 else "#F87171")

                    self.tbl_monthly_cal.setItem(r, 3, create_centered_item(f"{rounds} 轮", "#E2E8F0", True))
                    self.tbl_monthly_cal.setItem(r, 4, create_centered_item(f"{wins} 胜 / {losses} 断", "#34D399" if losses == 0 else "#FBBF24"))
                    self.tbl_monthly_cal.setItem(r, 5, create_centered_item(f"{wr:.1f}%", wr_col, True))
                    self.tbl_monthly_cal.setItem(r, 6, create_centered_item(f"{cost:,} 元"))
                    self.tbl_monthly_cal.setItem(r, 7, create_centered_item(f"{payout:,} 元"))
                    self.tbl_monthly_cal.setItem(r, 8, create_centered_item(f"{pnl:+,} 元", m_pnl_col, True))
                    self.tbl_monthly_cal.setItem(r, 9, create_centered_item(f"{roi:+.1f}%", m_pnl_col, True))

            sum_r = self.tbl_monthly_cal.rowCount()
            self.tbl_monthly_cal.insertRow(sum_r)
            sum_bg = QColor("#182438")
            sum_items = [
                create_centered_item(f"📊 {target_y}年度合计", "#FBBF24", True),
                create_centered_item("01月01日 ~ 12月31日 (12个月)", "#FBBF24", True),
                create_centered_item(f"{total_draws} 期", "#E2E8F0", True),
                create_centered_item(f"{total_rounds} 轮", "#E2E8F0", True),
                create_centered_item(f"{total_wins} 胜 / {total_losses} 断", "#38BDF8", True),
                create_centered_item(f"{total_wr:.1f}%", "#10B981" if total_wr >= 65 else "#FBBF24", True),
                create_centered_item(f"{total_cost:,} 元", "#E2E8F0", True),
                create_centered_item(f"{total_payout:,} 元", "#E2E8F0", True),
                create_centered_item(f"{total_pnl:+,} 元", pnl_col, True),
                create_centered_item(f"{total_roi:+.1f}%", pnl_col, True),
            ]
            for c_i, it in enumerate(sum_items):
                it.setBackground(sum_bg)
                self.tbl_monthly_cal.setItem(sum_r, c_i, it)

        fast_fill_table(self.tbl_monthly_cal, fill_cal)

    def on_monthly_cal_double_clicked(self, row, col):
        if row < 0 or row >= len(self._monthly_rows_cache):
            return
        m_data = self._monthly_rows_cache[row]
        if m_data["rounds"] <= 0:
            return
        month_key = m_data["month_key"]
        idx = self.cb_detail_month.findData(month_key)
        if idx >= 0:
            self.cb_detail_month.setCurrentIndex(idx)
            self.tab_widget.setCurrentIndex(0)

    def copy_monthly_calendar_report(self):
        if not self._monthly_rows_cache:
            return
        target_y = self.cb_cal_year.currentData() or datetime.now().year
        mode_title = "AI 智能交叉优选" if self.is_ai_smart else self.algo_name
        lines = [
            f"=== 📅 【{target_y}年 月历统计回测盈亏战报 (1~12月)】 ===",
            f"● 策略模式: {mode_title} | 倍投: {self.cb_mode.currentText()} | 赔率: 1:{self.odds}",
            f"● 锁定岁首5码: {'开启' if self.chk_lock_head.isChecked() else '关闭'} | 风控熔断: {'开启' if self.chk_cb.isChecked() else '关闭'}",
            "------------------------------------------------------------------------"
        ]
        tot_r, tot_w, tot_l, tot_c, tot_p, tot_pnl = 0, 0, 0, 0, 0, 0
        for m in self._monthly_rows_cache:
            tot_r += m["rounds"]
            tot_w += m["win_rounds"]
            tot_l += m["loss_rounds"]
            tot_c += m["cost"]
            tot_p += m["payout"]
            tot_pnl += m["pnl"]
            if m["rounds"] == 0:
                lines.append(f"{m['month']:02d}月 ({m['range_str']}) | 开奖 {m['draw_count']:2d}期 | 0轮 | 盈亏: 0元")
            else:
                wr = m["win_rounds"] / m["rounds"] * 100.0
                roi = (m["pnl"] / m["cost"] * 100.0) if m["cost"] > 0 else 0.0
                lines.append(
                    f"{m['month']:02d}月 ({m['range_str']}) | 开奖 {m['draw_count']:2d}期 | {m['rounds']:2d}轮({m['win_rounds']}胜/{m['loss_rounds']}断) "
                    f"| 胜率 {wr:5.1f}% | 投入 {m['cost']:7,}元 | 返还 {m['payout']:7,}元 | 实际盈亏 {m['pnl']:+8,}元 | ROI {roi:+5.1f}%"
                )
        tot_wr = (tot_w / tot_r * 100.0) if tot_r > 0 else 0.0
        tot_roi = (tot_pnl / tot_c * 100.0) if tot_c > 0 else 0.0
        lines.append("------------------------------------------------------------------------")
        lines.append(
            f"年度合计 | {tot_r}轮 ({tot_w}胜/{tot_l}断) | 胜率 {tot_wr:.1f}% | 总投入 {tot_c:,}元 | 总返还 {tot_p:,}元 | 年度实际盈亏 {tot_pnl:+,}元 | ROI {tot_roi:+.1f}%"
        )

        QApplication.clipboard().setText("\n".join(lines))
        if not hasattr(self.btn_copy_cal_report, "_orig_text"):
            self.btn_copy_cal_report._orig_text = self.btn_copy_cal_report.text()
        self.btn_copy_cal_report.setText("✔ 已复制月历战报!")
        t = QTimer(self.btn_copy_cal_report)
        t.setSingleShot(True)
        t.timeout.connect(lambda b=self.btn_copy_cal_report: b.setText(b._orig_text))
        t.start(1600)


class LiveBetHistoryDialog(QDialog):
    def __init__(self, parent=None, lottery_type="am"):
        super().__init__(parent)
        self.setWindowTitle("📜 实盘追号任务历史档案库 (全量复盘与对账明细)")
        place_dialog(self, "medium")
        self.lottery_type = lottery_type
        self.init_ui()

    def init_ui(self):
        layout = QVBoxLayout(self)

        top_info = QLabel("本窗口记录您曾经确认下注的所有实盘任务（包含中奖归档、断缆止损和进行中任务），真实反映历史资金沉淀。")
        top_info.setStyleSheet("background-color: #1A2333; color: #38BDF8; font-weight: bold; padding: 12px; border-radius: 8px; border: 1px solid #2A374E;")
        layout.addWidget(top_info)

        self.tbl_archive = QTableWidget()
        style_modern_table(self.tbl_archive, 34)
        self.tbl_archive.setColumnCount(9)
        self.tbl_archive.setHorizontalHeaderLabels([
            "单号", "建立时间", "方案目标", "追号进度", "结算期数", "总投入本金", "奖金返还", "净收益", "最终归档状态"
        ])
        arch_hdr = self.tbl_archive.horizontalHeader()
        arch_hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        for c in [0, 1, 3, 4, 5, 6, 7, 8]:
            arch_hdr.setSectionResizeMode(c, QHeaderView.ResizeMode.ResizeToContents)
        arch_hdr.setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
        layout.addWidget(self.tbl_archive)

        self.load_archive_data()

        btn_box = QHBoxLayout()
        btn_clear = QPushButton("🗑️ 清空所有实盘档案数据")
        btn_clear.setObjectName("btn_danger")
        btn_clear.clicked.connect(self.clear_all_archive)
        btn_box.addWidget(btn_clear)

        btn_box.addStretch()

        btn_close = QPushButton("关闭档案库")
        btn_close.clicked.connect(self.accept)
        btn_box.addWidget(btn_close)
        layout.addLayout(btn_box)

    def load_archive_data(self):
        df = LottoDatabase.get_live_bets(self.lottery_type, only_active=False)

        def fill_arch():
            self.tbl_archive.setRowCount(0)
            for _, r in df.iterrows():
                row_idx = self.tbl_archive.rowCount()
                self.tbl_archive.insertRow(row_idx)
                cost = to_int(r["accum_cost"])
                payout = to_int(r["total_payout"])
                net = to_int(r["net_pnl"])
                st = str(r["status"])

                self.tbl_archive.setItem(row_idx, 0, create_centered_item(f"#{r['id']}"))
                self.tbl_archive.setItem(row_idx, 1, create_centered_item(str(r["create_time"])[:16]))
                self.tbl_archive.setItem(row_idx, 2, create_centered_item(str(r["task_name"]), "#FBBF24", True))
                self.tbl_archive.setItem(row_idx, 3, create_centered_item(f"第 {r['current_step']}/{r['stages']} 期"))
                hit_p = str(r["hit_period"]) + "期" if to_int(r["hit_period"]) > 0 else "-"
                self.tbl_archive.setItem(row_idx, 4, create_centered_item(hit_p))
                self.tbl_archive.setItem(row_idx, 5, create_centered_item(f"{cost}元"))
                self.tbl_archive.setItem(row_idx, 6, create_centered_item(f"{payout}元", "#10B981" if payout > 0 else None))

                pnl_col = "#10B981" if net > 0 else ("#F87171" if net < 0 else "#94A3B8")
                self.tbl_archive.setItem(row_idx, 7, create_centered_item(f"{net:+d}元", pnl_col, True))
                self.tbl_archive.setItem(row_idx, 8, create_centered_item(st, pnl_col))

        fast_fill_table(self.tbl_archive, fill_arch)

    def clear_all_archive(self):
        reply = QMessageBox.question(
            self, "二次危险确认",
            "确定要彻底清空该彩种所有的实盘历史档案及挂单数据吗？\n\n"
            "⚠️ 注意：此操作将清空所有已归档和进行中的实盘单据，上方实盘战报也将重置，操作后不可恢复！",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            deleted = LottoDatabase.clear_live_bets(self.lottery_type)
            self.tbl_archive.setRowCount(0)
            QMessageBox.information(self, "完成", f"已成功清空实盘历史记录共 {deleted} 条！")


class LivePendingDetailDialog(QDialog):
    def __init__(self, parent=None, lottery_type="am", current_odds=47, latest_date=""):
        super().__init__(parent)
        self.setWindowTitle("📋 正在跟投挂单全息明细看板 (含生肖/号码/注额明细与一键复制)")
        place_dialog(self, "large")
        self.lottery_type = lottery_type
        self.current_odds = to_int(current_odds, 47)
        self.latest_date = latest_date
        self.head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, self.z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(self.head_z)
        self.init_ui()

    def init_ui(self):
        layout = QVBoxLayout(self)

        top_box = QHBoxLayout()
        self.lbl_summary = QLabel("正在扫描当前挂单信息...")
        self.lbl_summary.setStyleSheet("background-color: #1A2333; color: #38BDF8; font-weight: bold; padding: 12px; border-radius: 8px; border: 1px solid #2A374E; font-size: 13px;")
        top_box.addWidget(self.lbl_summary, 1)

        self.btn_copy_all = QPushButton("📋 一键复制全部当期投注清单")
        self.btn_copy_all.setObjectName("btn_action")
        self.btn_copy_all.setStyleSheet("padding: 8px 18px; font-size: 12px; font-weight: bold;")
        self.btn_copy_all.clicked.connect(self.copy_all_orders_text)
        top_box.addWidget(self.btn_copy_all)

        layout.addLayout(top_box)

        self.tbl_orders = QTableWidget()
        style_modern_table(self.tbl_orders, 38)
        self.tbl_orders.setColumnCount(8)
        self.tbl_orders.setHorizontalHeaderLabels([
            "单号", "方案目标", "追号进度与目标期号", "对应涵盖生肖明细", "对应号码明细 (覆盖数)", "当期投注金额", "预期中奖返还/净利", "快捷操作"
        ])

        header = self.tbl_orders.horizontalHeader()
        header.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(5, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(6, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(7, QHeaderView.ResizeMode.Fixed)
        self.tbl_orders.setColumnWidth(7, 112)
        layout.addWidget(self.tbl_orders)

        btn_box = QHBoxLayout()
        lbl_tip = QLabel("💡 提示：点击每行右侧的【复制号码】可单独复制该单号码；点击顶部按钮可一键生成全单规范投注报告。")
        lbl_tip.setStyleSheet("color: #94A3B8; font-size: 12px;")
        btn_box.addWidget(lbl_tip)

        btn_box.addStretch()
        btn_close = QPushButton("关闭面板")
        btn_close.clicked.connect(self.accept)
        btn_box.addWidget(btn_close)
        layout.addLayout(btn_box)

        self.load_pending_data()

    def derive_zodiacs_from_codes(self, codes):
        matched_z = []
        for z in ZodiacCalendarEngine.ZODIAC_ORDER:
            z_nums = self.z_to_nums.get(z, [])
            if any(num in z_nums for num in codes):
                matched_z.append(z)
        return matched_z

    def load_pending_data(self):
        df = LottoDatabase.get_live_bets(self.lottery_type, only_active=True)
        self.tbl_orders.setRowCount(0)
        self.cached_copy_items = []

        if df.empty:
            self.lbl_summary.setText("当前暂无进行中的在投追号挂单。")
            self.btn_copy_all.setEnabled(False)
            return

        total_orders = 0
        total_curr_bet_cost = 0

        for _, task in df.iterrows():
            status = str(task.get("status", ""))
            if any(k in status for k in ["已中奖", "胜出", "断缆", "和局", "结束"]):
                continue

            total_orders += 1
            r = self.tbl_orders.rowCount()
            self.tbl_orders.insertRow(r)

            task_id = task["id"]
            task_name = str(task["task_name"])
            start_p = int(task["start_period"])
            cur_s = max(1, int(task["current_step"]))
            stages = int(task["stages"])
            cur_target_period = start_p + (cur_s - 1)
            t_type = str(task["target_type"])
            t_vals = [v.strip() for v in re.split(r'[,，\-]+', str(task["target_values"])) if v.strip()]
            codes = json.loads(task["target_codes"])
            step_bets = [to_int(x, 1) for x in json.loads(task["step_bets"])]

            c_idx = min(cur_s, len(step_bets)) if step_bets else 1
            c_bet = step_bets[c_idx - 1] if step_bets else 1
            cur_step_cost = c_bet * len(codes)
            total_curr_bet_cost += cur_step_cost
            accum_c = to_int(task.get("accum_cost", 0))

            expected_payout = c_bet * self.current_odds
            expected_net = expected_payout - (accum_c + (cur_step_cost if "已确认" not in status else 0))

            if t_type == "生肖":
                z_list = [v for v in t_vals if v in ZodiacCalendarEngine.ZODIAC_ORDER]
                if not z_list:
                    z_list = self.derive_zodiacs_from_codes(codes)
            else:
                z_list = self.derive_zodiacs_from_codes(codes)
            z_str = ", ".join(z_list) if z_list else "-"
            z_display = f"{z_str} (共{len(z_list)}肖)" if z_list else "-"

            formatted_codes = [str(n).zfill(2) for n in sorted(codes)]
            codes_display_str = ", ".join(formatted_codes)
            codes_full_text = f"{codes_display_str} (共{len(codes)}码)"

            self.tbl_orders.setItem(r, 0, create_centered_item(f"#{task_id}", "#38BDF8", True))
            self.tbl_orders.setItem(r, 1, create_centered_item(task_name, "#FBBF24", True))

            p_str = f"第 {cur_s}/{stages} 期 ➔ 第 {cur_target_period} 期"
            self.tbl_orders.setItem(r, 2, create_centered_item(p_str, "#60A5FA", True))
            self.tbl_orders.setItem(r, 3, create_centered_item(z_display, "#A78BFA"))

            item_c = create_centered_item(codes_full_text, "#FBBF24")
            item_c.setToolTip(f"点击可查看完整号码清单：\n{codes_display_str}")
            self.tbl_orders.setItem(r, 4, item_c)

            cost_str = f"{c_bet}元/码 | 当期 {cur_step_cost}元"
            self.tbl_orders.setItem(r, 5, create_centered_item(cost_str, "#10B981", True))

            payout_str = f"返奖 {expected_payout}元 | 净利 {expected_net:+d}元"
            self.tbl_orders.setItem(r, 6, create_centered_item(payout_str, "#10B981"))

            btn_copy_single = QPushButton("📋 复制号码")
            btn_copy_single.setObjectName("btn_secondary")
            btn_copy_single.setFixedHeight(26)
            btn_copy_single.setMinimumWidth(88)
            btn_copy_single.setStyleSheet("font-size: 11px; padding: 2px 6px;")
            btn_copy_single.clicked.connect(lambda chk, c_str=codes_display_str, b=btn_copy_single: self.copy_single_order_codes(c_str, b))
            w_cp = QWidget()
            h_cp = QHBoxLayout(w_cp)
            h_cp.setContentsMargins(4, 3, 4, 3)
            h_cp.addWidget(btn_copy_single)
            self.tbl_orders.setCellWidget(r, 7, w_cp)

            self.cached_copy_items.append({
                "id": task_id,
                "name": task_name,
                "period": cur_target_period,
                "step": f"第 {cur_s}/{stages} 期",
                "zodiacs": z_str,
                "codes": codes_display_str,
                "codes_count": len(codes),
                "bet": c_bet,
                "cost": cur_step_cost,
                "payout": expected_payout,
                "net": expected_net
            })

        self.lbl_summary.setText(
            f"🎯 当前共检测到 {total_orders} 个正在跟投单据 | 当期计划总投入: {total_curr_bet_cost} 元 | 结算赔率: 1:{self.current_odds}"
        )
        self.btn_copy_all.setEnabled(total_orders > 0)

    def copy_single_order_codes(self, codes_str, btn=None):
        clipboard = QApplication.clipboard()
        clipboard.setText(codes_str)
        if btn:
            if not hasattr(btn, "_orig_text"):
                btn._orig_text = btn.text()
            btn.setText("✔ 已复制!")
            t = QTimer(btn)
            t.setSingleShot(True)
            t.timeout.connect(lambda b=btn: b.setText(b._orig_text))
            t.start(1500)

    def copy_all_orders_text(self):
        if not self.cached_copy_items:
            return

        lines = [
            "=== 📋【实战在投挂单跟投全量清单】===",
            f"● 彩种类别: {self.lottery_type.upper()} | 结算赔率: 1:{self.current_odds}",
            f"● 生成时间: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
            f"● 在投计划数: {len(self.cached_copy_items)} 单",
            "--------------------------------------------------"
        ]

        for item in self.cached_copy_items:
            lines.append(f"【单号 #{item['id']}】{item['name']}")
            lines.append(f"  ● 追号进度: {item['step']} (目标期号: 第 {item['period']} 期)")
            lines.append(f"  ● 涵盖生肖: {item['zodiacs']}")
            lines.append(f"  ● 投注号码({item['codes_count']}码): {item['codes']}")
            lines.append(f"  ● 投注注额: {item['bet']} 元/码 | 当期总投: {item['cost']} 元")
            lines.append(f"  ● 预期回报: 返奖 {item['payout']} 元 | 净利润 {item['net']:+d} 元")
            lines.append("--------------------------------------------------")

        full_text = "\n".join(lines)
        clipboard = QApplication.clipboard()
        clipboard.setText(full_text)

        if not hasattr(self.btn_copy_all, "_orig_text"):
            self.btn_copy_all._orig_text = self.btn_copy_all.text()
        self.btn_copy_all.setText("✔ 全部投注清单已复制!")
        t = QTimer(self.btn_copy_all)
        t.setSingleShot(True)
        t.timeout.connect(lambda b=self.btn_copy_all: b.setText(b._orig_text))
        t.start(2000)
        QMessageBox.information(self, "复制成功", f"已成功将全部 {len(self.cached_copy_items)} 个挂单的完整投注信息与号码清单复制到系统剪贴板！可以直接发送或批量投注。")


class QuickBetDialog(QDialog):
    def __init__(self, parent=None, target_type="生肖", target_values=None, target_codes=None, odds=47, source_tag=""):
        super().__init__(parent)
        self.setWindowTitle("🎯 确认投注并生成追号计划")
        place_dialog(self, "small")
        self.target_type = target_type
        self.target_values = target_values or []
        self.target_codes = target_codes or []
        self.odds = to_int(odds, 47)
        self.source_tag = source_tag or ""
        self.init_ui()

    def init_ui(self):
        layout = QVBoxLayout(self)

        group = QGroupBox("投注基本参数配置 (按目标盈利自动精算倍率)")
        v_box = QVBoxLayout(group)

        tag_txt = f"{self.target_type} · {self.source_tag}" if self.source_tag else self.target_type
        lbl_target = QLabel(f"● 投注标的: [{tag_txt}]  ➔  {', '.join(self.target_values)} (共覆盖 {len(self.target_codes)} 码)")
        lbl_target.setStyleSheet("font-weight: bold; color: #FBBF24; font-size: 13px;")
        v_box.addWidget(lbl_target)

        h1 = QHBoxLayout()
        h1.addWidget(QLabel("目标盈利金额(元):"))
        self.sp_target_profit = QSpinBox()
        self.sp_target_profit.setRange(10, 100000)
        self.sp_target_profit.setSingleStep(50)
        self.sp_target_profit.setValue(500)
        h1.addWidget(self.sp_target_profit)

        h1.addWidget(QLabel("追号计划期数:"))
        self.sp_stages = QSpinBox()
        self.sp_stages.setRange(1, 50)
        self.sp_stages.setValue(3)
        self.sp_stages.setSuffix(" 期")
        h1.addWidget(self.sp_stages)
        v_box.addLayout(h1)

        h2 = QHBoxLayout()
        h2.addWidget(QLabel("倍投策略模式:"))
        self.cb_mode = QComboBox()
        self.cb_mode.addItems([
            "盈利型(恒定每期盈利)",
            "盈利型(递增每期盈利)",
            "防守型(前攻后守保本)",
            "平注均衡型(1:1:1无倍投)"
        ])
        h2.addWidget(self.cb_mode)
        v_box.addLayout(h2)

        layout.addWidget(group)

        preview_box = QGroupBox("排期测算明细")
        v_prev = QVBoxLayout(preview_box)

        self.lbl_preview = QLabel("计算排期预览中...")
        self.lbl_preview.setStyleSheet("color: #38BDF8; font-weight: bold; padding: 4px 6px;")
        v_prev.addWidget(self.lbl_preview)

        self.tbl_preview = QTableWidget()
        style_modern_table(self.tbl_preview, 32)
        self.tbl_preview.setColumnCount(5)
        self.tbl_preview.setHorizontalHeaderLabels(["追号期数", "单码注额", "当期投入", "累计投入", "预期纯利"])
        self.tbl_preview.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_preview.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        v_prev.addWidget(self.tbl_preview)
        layout.addWidget(preview_box, 1)

        self.sp_target_profit.valueChanged.connect(self.update_preview)
        self.sp_stages.valueChanged.connect(self.update_preview)
        self.cb_mode.currentIndexChanged.connect(self.update_preview)

        btn_box = QHBoxLayout()
        btn_cancel = QPushButton("取消")
        btn_cancel.setObjectName("btn_secondary")
        btn_cancel.clicked.connect(self.reject)
        btn_box.addWidget(btn_cancel)

        btn_confirm = QPushButton("✔ 确认并加入实战看板")
        btn_confirm.setObjectName("btn_action")
        btn_confirm.clicked.connect(self.accept)
        btn_box.addWidget(btn_confirm)

        layout.addLayout(btn_box)
        self.update_preview()

    def get_step_bets(self):
        target_p = self.sp_target_profit.value()
        mode = self.cb_mode.currentText()
        stages = self.sp_stages.value()
        codes = len(self.target_codes)
        return AnalyticsEngine.compute_adaptive_bets(10, codes, stages, self.odds, mode, target_profit=target_p)

    def update_preview(self):
        step_bets = self.get_step_bets()
        codes = len(self.target_codes)
        total_max_cost = sum(b * codes for b in step_bets)
        stages = len(step_bets)
        be_3 = AnalyticsEngine.calc_breakeven_3_rate(codes, self.odds)

        self.lbl_preview.setText(
            f"● 结算赔率 1:{self.odds} | 覆盖 {codes} 码 | 共 {stages} 期 | 理论3期盈亏平衡胜率: {be_3:.1%} | 累计最大备用本金: {total_max_cost:,} 元"
        )

        def fill_prev():
            self.tbl_preview.setRowCount(0)
            cum_cost = 0
            for idx, b in enumerate(step_bets, start=1):
                cur_cost = b * codes
                cum_cost += cur_cost
                payout = b * self.odds
                net_pnl = payout - cum_cost

                r = self.tbl_preview.rowCount()
                self.tbl_preview.insertRow(r)
                self.tbl_preview.setItem(r, 0, create_centered_item(f"第 {idx} 期", "#E2E8F0"))
                self.tbl_preview.setItem(r, 1, create_centered_item(f"{b} 元/码", "#FBBF24", True))
                self.tbl_preview.setItem(r, 2, create_centered_item(f"{cur_cost:,} 元"))
                self.tbl_preview.setItem(r, 3, create_centered_item(f"{cum_cost:,} 元", "#94A3B8"))
                pnl_color = "#10B981" if net_pnl >= 0 else "#F87171"
                self.tbl_preview.setItem(r, 4, create_centered_item(f"{net_pnl:+,} 元", pnl_color, True))

        fast_fill_table(self.tbl_preview, fill_prev)


class AmbushTablePopupDialog(QDialog):
    """二级页面：独立大窗口完整显示反买页某一张表格（实时复制源表数据，避免显示不全）。

    弹窗内的表格与源表实时同步一次（打开时快照），列宽按内容自适应铺满大窗口；
    保留原表的双击回调（如排行"双击应用"）与只读/选中整行设置。
    排行弹窗额外携带提示栏与操作按钮（穷举/重算/推送），与源页面同一套回调。
    """
    def __init__(self, parent, title, src_table, double_click_cb=None):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.setWindowFlags(self.windowFlags() | Qt.WindowType.WindowMaximizeButtonHint)
        place_dialog(self, "large")
        self.setStyleSheet("QDialog { background-color: #0F1724; }")
        self._src_table = src_table
        self._buttons = {}

        v = QVBoxLayout(self)
        v.setContentsMargins(10, 10, 10, 10)
        v.setSpacing(8)

        head = QLabel(title)
        head.setStyleSheet(
            "color:#FBBF24;font-size:16px;font-weight:bold;padding:6px 10px;"
            "background:#161F2E;border:1px solid #263349;border-radius:8px;"
        )
        head.setAlignment(Qt.AlignmentFlag.AlignCenter)
        v.addWidget(head)

        # 提示栏（排行弹窗专用，默认隐藏；由主窗口 set_hint 填充）
        self._hint = QLabel("")
        self._hint.setWordWrap(True)
        self._hint.setStyleSheet(
            "color:#FBBF24;font-size:12px;padding:6px 10px;background:#131C2A;"
            "border:1px solid #2A364A;border-radius:6px;"
        )
        self._hint.setVisible(False)
        v.addWidget(self._hint)

        # 操作按钮栏（排行弹窗专用，默认空）
        self._toolbar = QHBoxLayout()
        self._toolbar.setContentsMargins(0, 0, 0, 0)
        v.addLayout(self._toolbar)

        tbl = QTableWidget()
        try:
            style_modern_table(tbl, 30)
        except Exception:
            pass
        tbl.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        tbl.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        tbl.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        if double_click_cb is not None:
            tbl.cellDoubleClicked.connect(double_click_cb)
        v.addWidget(tbl, 1)
        self._tbl = tbl
        self._copy_table()

        tip = QLabel("提示：本窗口为二级放大视图，数据与主页面一致；关闭后返回主页。")
        tip.setStyleSheet("color:#94A3B8;font-size:12px;padding:2px 6px;")
        v.addWidget(tip)

        btn_close = QPushButton("关闭")
        btn_close.setObjectName("btn_secondary")
        btn_close.setFixedWidth(110)
        btn_close.clicked.connect(self.accept)
        v.addWidget(btn_close, alignment=Qt.AlignmentFlag.AlignRight)

        # 居中显示
        try:
            screen = QApplication.primaryScreen().availableGeometry()
            self.move(
                screen.center().x() - self.width() // 2,
                screen.center().y() - self.height() // 2
            )
        except Exception:
            pass

    def _copy_table(self):
        """从源表复制表头/单元格样式到弹窗表（打开时与刷新后调用，口径始终与源表一致）。"""
        src, tbl = self._src_table, self._tbl
        cols = src.columnCount() if src is not None else 0
        rows = src.rowCount() if src is not None else 0
        tbl.setColumnCount(cols)
        tbl.setRowCount(0)
        headers = []
        for c in range(cols):
            hi = src.horizontalHeaderItem(c) if src is not None else None
            headers.append(hi.text() if hi is not None else "")
        tbl.setHorizontalHeaderLabels(headers)
        for r in range(rows):
            tbl.insertRow(r)
            for c in range(cols):
                si = src.item(r, c) if src is not None else None
                if si is None:
                    continue
                ni = QTableWidgetItem(si.text())
                try:
                    ni.setForeground(si.foreground())
                    ni.setBackground(si.background())
                    ni.setFont(si.font())
                    ni.setTextAlignment(si.textAlignment())
                    ni.setToolTip(si.toolTip())
                except Exception:
                    pass
                tbl.setItem(r, c, ni)
        hh = tbl.horizontalHeader()
        try:
            hh.setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
            if cols > 8:  # 排行"较上次变化"列保持窄列，不被拉宽
                hh.setSectionResizeMode(8, QHeaderView.ResizeMode.Fixed)
                tbl.setColumnWidth(8, 92)
        except Exception:
            pass

    def refresh_table(self):
        """源表数据变化后（如穷举刷新完成）重新同步弹窗快照。"""
        try:
            self._copy_table()
        except Exception:
            pass

    def add_button(self, label, objname, callback, tip="", width=None):
        """向弹窗操作栏添加一个按钮，返回按钮对象供禁用/文字更新。"""
        b = QPushButton(label)
        b.setObjectName(objname)
        if tip:
            b.setToolTip(tip)
        if width:
            b.setFixedWidth(width)
        b.clicked.connect(callback)
        self._toolbar.addWidget(b)
        self._buttons[objname] = b
        return b

    def set_hint(self, text):
        if text:
            self._hint.setText(text)
            self._hint.setVisible(True)

    def set_button_busy(self, objname, busy, busy_text="⏳ 后台穷举中…",
                        normal_text="⚡ 立即穷举并刷新排行"):
        b = self._buttons.get(objname)
        if b is not None:
            b.setEnabled(not busy)
            b.setText(busy_text if busy else normal_text)


# ==========================================
# 7. 主界面类：ModernLottoSystem
# ==========================================


# ============================================================================
# 新版系统业务方法（ModernLottoSystem，逐字保留；UI外壳由统一类重写）
# ============================================================================
class ModernLottoSystem(QMainWindow):
    def closeEvent(self, event):
        if hasattr(self, 'poll_timer'):
            self.poll_timer.stop()
        for w in list(self._active_workers) + [self.analytics_worker, self.bt_worker, self.crawler_thread]:
            if w is not None and w.isRunning():
                w.requestInterruption()
                w.wait(1500)
        super().closeEvent(event)


    def _track_worker(self, worker):
        self._active_workers.append(worker)
        worker.finished.connect(lambda w=worker: self._release_worker(w))


    def _release_worker(self, worker):
        if worker in self._active_workers:
            self._active_workers.remove(worker)


    def apply_theme(self):
        qss = """
        QMainWindow {
            background-color: #0B0F17;
        }
        QWidget {
            color: #E2E8F0;
            font-family: 'Microsoft YaHei', 'PingFang SC', 'Segoe UI', sans-serif;
            font-size: 13px;
        }
        QDialog, QMessageBox {
            background-color: #131A26;
            color: #E2E8F0;
        }
        QMessageBox QLabel {
            color: #F1F5F9;
            background-color: transparent;
            font-size: 13px;
            padding: 4px;
        }
        QMessageBox QPushButton {
            min-width: 78px;
            padding: 6px 14px;
        }
        QFrame#TopToolbar {
            background-color: #131A26;
            border: 1px solid #232E42;
            border-radius: 10px;
        }
        QGroupBox {
            background-color: #131A26;
            border: 1px solid #232E42;
            border-radius: 10px;
            margin-top: 13px;
            padding-top: 8px;
            font-weight: bold;
            color: #E2E8F0;
        }
        QGroupBox::title {
            subcontrol-origin: margin;
            left: 14px;
            padding: 3px 10px 3px 8px;
            background-color: #192232;
            border: 1px solid #2A374E;
            border-left: 4px solid #10B981;
            border-radius: 5px;
            color: #F1F5F9;
        }
        QTableWidget {
            background-color: #0F1520;
            alternate-background-color: #141C2B;
            border: 1px solid #232E42;
            border-radius: 8px;
            selection-background-color: #1E3A6E;
            selection-color: #FFFFFF;
            outline: none;
        }
        QTableWidget::item {
            padding: 4px;
            border-bottom: 1px solid #192232;
        }
        QTableWidget::item:hover {
            background-color: #1B2538;
        }
        QHeaderView::section {
            background-color: #182132;
            color: #94A3B8;
            border: none;
            border-bottom: 1px solid #2A374E;
            padding: 7px 6px;
            font-weight: bold;
            font-size: 12px;
        }
        QPushButton {
            background-color: #1D63DC;
            color: #FFFFFF;
            border: 1px solid #3B82F6;
            border-radius: 7px;
            padding: 5px 12px;
            font-size: 12px;
            font-weight: bold;
        }
        QPushButton:hover {
            background-color: #2570F0;
            border: 1px solid #93C5FD;
        }
        QPushButton:pressed {
            background-color: #174EB0;
            padding-top: 6px;
            padding-bottom: 4px;
        }
        QPushButton:disabled {
            background-color: #1C2434;
            color: #64748B;
            border: 1px solid #283347;
        }
        QPushButton#btn_action {
            background-color: #12945E;
            color: #FFFFFF;
            border: 1px solid #10B981;
        }
        QPushButton#btn_action:hover {
            background-color: #16A368;
            border: 1px solid #6EE7B7;
        }
        QPushButton#btn_action:pressed {
            background-color: #0E7A4D;
        }
        QPushButton#btn_danger {
            background-color: #DC2626;
            color: #FFFFFF;
            border: 1px solid #EF4444;
        }
        QPushButton#btn_danger:hover {
            background-color: #EF4444;
            border: 1px solid #FCA5A5;
        }
        QPushButton#btn_secondary {
            background-color: #1C2434;
            color: #CBD5E1;
            border: 1px solid #2D3A50;
        }
        QPushButton#btn_secondary:hover {
            background-color: #28354D;
            color: #FFFFFF;
            border: 1px solid #60A5FA;
        }
        QFrame#ControlCard {
            background-color: #131A26;
            border: 1px solid #232E42;
            border-radius: 8px;
        }
        QComboBox, QSpinBox, QDoubleSpinBox, QLineEdit {
            background-color: #0F1520;
            border: 1px solid #2D3A50;
            border-radius: 7px;
            padding: 5px 10px;
            color: #F1F5F9;
        }
        QComboBox:hover, QSpinBox:hover, QDoubleSpinBox:hover, QLineEdit:hover {
            border: 1px solid #3B82F6;
        }
        QComboBox::drop-down {
            border: none;
            width: 22px;
        }
        QComboBox QAbstractItemView {
            background-color: #131A26;
            border: 1px solid #2D3A50;
            selection-background-color: #1D63DC;
            selection-color: #FFFFFF;
            color: #F1F5F9;
        }
        QCheckBox {
            spacing: 7px;
        }
        QCheckBox::indicator {
            width: 16px;
            height: 16px;
            border-radius: 4px;
            border: 1px solid #475569;
            background-color: #0F1520;
        }
        QCheckBox::indicator:checked {
            background-color: #12945E;
            border: 1px solid #34D399;
        }
        QTabWidget::pane {
            border: 1px solid #232E42;
            background-color: #0F1520;
            border-radius: 10px;
            top: -1px;
        }
        QTabBar::tab {
            background: #131A26;
            color: #94A3B8;
            border: 1px solid #232E42;
            border-bottom: none;
            padding: 9px 18px;
            border-top-left-radius: 8px;
            border-top-right-radius: 8px;
            margin-right: 4px;
            font-weight: 600;
        }
        QTabBar::tab:hover {
            background: #1B2436;
            color: #E2E8F0;
        }
        QTabBar::tab:selected {
            background-color: #1D63DC;
            color: #FFFFFF;
            border: 1px solid #3B82F6;
            font-weight: bold;
        }
        QSplitter::handle {
            background-color: #1E293B;
            height: 4px;
            border-radius: 2px;
        }
        QSplitter::handle:hover {
            background-color: #3B82F6;
        }
        QScrollBar:vertical {
            background: #0B0F17;
            width: 8px;
            margin: 0px;
            border-radius: 4px;
        }
        QScrollBar::handle:vertical {
            background: #2A374E;
            min-height: 24px;
            border-radius: 4px;
        }
        QScrollBar::handle:vertical:hover {
            background: #1D63DC;
        }
        QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {
            height: 0px;
        }
        QScrollBar:horizontal {
            background: #0B0F17;
            height: 8px;
            margin: 0px;
            border-radius: 4px;
        }
        QScrollBar::handle:horizontal {
            background: #2A374E;
            min-width: 24px;
            border-radius: 4px;
        }
        QScrollBar::handle:horizontal:hover {
            background: #1D63DC;
        }
        QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal {
            width: 0px;
        }
        """
        self.setStyleSheet(qss)


    def get_current_odds(self):
        if hasattr(self, 'edit_global_odds'):
            try:
                val = int(round(float(self.edit_global_odds.text().strip())))
                if val > 0:
                    return val
            except Exception:
                pass
        try:
            val = int(round(float(LottoDatabase.get_config("global_odds", "47"))))
            return val if val > 0 else 47
        except Exception:
            return 47


    def on_odds_changed(self):
        cur_odds_int = self.get_current_odds()
        if hasattr(self, 'edit_global_odds'):
            self.edit_global_odds.setText(str(cur_odds_int))
        if cur_odds_int == self._last_saved_odds:
            return
        self._last_saved_odds = cur_odds_int
        LottoDatabase.set_config("global_odds", str(cur_odds_int))

        self.lbl_status.setText(f"● 全局结算赔率已锁定并保存为 1:{cur_odds_int}，正在后台异步重算全系统数据...")
        self.update_chase_table()
        self.render_zone_analytics()
        self.trigger_background_analytics()
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()


    def copy_codes_to_clipboard(self, codes_str, btn=None):
        try:
            clipboard = QApplication.clipboard()
            clipboard.setText(codes_str)
            codes_count = len([x for x in codes_str.split(",") if x.strip()])
            self.lbl_status.setText(f"● 已成功复制 {codes_count} 个号码至系统剪贴板！")
            if btn:
                if not hasattr(btn, "_orig_text"):
                    btn._orig_text = btn.text()
                btn.setText("✔ 已复制")
                t = QTimer(btn)
                t.setSingleShot(True)
                t.timeout.connect(lambda b=btn: b.setText(b._orig_text))
                t.start(1500)
        except Exception as e:
            QMessageBox.warning(self, "复制失败", f"无法写入系统剪贴板: {e}")


    def trigger_background_analytics(self):
        if self.raw_full_df is None or len(self.raw_full_df) < 5:
            return

        rec_span = self._get_rec_reference_span()
        board_lock_head = self.chk_board_lock_head.isChecked() if hasattr(self, 'chk_board_lock_head') else False
        span_text = self.cb_board_span.currentText() if hasattr(self, 'cb_board_span') else "本月 (30期)"
        span_map = {"本周 (7期)": 7, "本月 (30期)": 30, "双月 (60期)": 60, "本季 (90期)": 90, "半年 (180期)": 180, "本年 (365期)": 365}
        board_span = span_map.get(span_text, 30)
        board_cb = self.chk_board_cb.isChecked() if hasattr(self, 'chk_board_cb') else True

        pnl_algo_idx = (self.cb_pnl_algo.currentIndex() + 1) if hasattr(self, 'cb_pnl_algo') else 1
        pnl_plan = self.cb_pnl_plan.currentText() if hasattr(self, 'cb_pnl_plan') else "盈利型(恒定每期盈利)"
        pnl_lock_head = self.chk_pnl_lock_head.isChecked() if hasattr(self, 'chk_pnl_lock_head') else True
        cur_odds = self.get_current_odds()

        self._analytics_req_id += 1
        req_id = self._analytics_req_id

        if self.analytics_worker and self.analytics_worker.isRunning():
            self.analytics_worker.requestInterruption()

        worker = AnalyticsWorkerThread(
            req_id, self.raw_full_df, cur_odds, rec_span, board_lock_head, board_span,
            board_cb, pnl_algo_idx, pnl_plan, pnl_lock_head
        )
        self.analytics_worker = worker
        self._track_worker(worker)
        worker.calc_finished.connect(self.on_background_analytics_done)
        worker.error_occurred.connect(lambda msg: self.lbl_status.setText(f"● 后台分析异常: {msg}"))
        worker.start()


    def on_background_analytics_done(self, req_id, result):
        if req_id != self._analytics_req_id or not result or self.raw_full_df is None or len(self.raw_full_df) < 5:
            return
        self._apply_smart_recommendations_ui(result.get("rec_top10", []), result.get("rec_all33", []))
        self._apply_algo_status_board_ui(result.get("algo_statuses", []))
        self._apply_period_pnl_ui(result.get("pnl_rows", []))
        # 需求7/8/9：刷新三页的全站模型 Top3 推荐
        try:
            if hasattr(self, "tbl_bt_allmodel_top3"):
                self.render_allmodel_top3_panel(self.tbl_bt_allmodel_top3, self.lbl_bt_allmodel_top3, "AI全量回测", metric="roi")
        except Exception:
            pass
        try:
            if hasattr(self, "tbl_monthly_allmodel_top3"):
                self.render_allmodel_top3_panel(self.tbl_monthly_allmodel_top3, self.lbl_monthly_allmodel_top3, "月历高利回测", metric="monthly")
        except Exception:
            pass
        try:
            if hasattr(self, "tbl_pnl_allmodel_top3"):
                self.render_allmodel_top3_panel(self.tbl_pnl_allmodel_top3, self.lbl_pnl_allmodel_top3, "周期盈利", metric="pnl")
        except Exception:
            pass


    def _apply_algo_status_board_ui(self, algo_statuses):
        if not hasattr(self, 'tbl_algo_status') or not algo_statuses or self.raw_full_df.empty:
            return

        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        target_names = AnalyticsEngine.ALGO_NAMES
        short_tags = AnalyticsEngine.ALGO_SHORT_TAGS

        latest_date = self.raw_full_df.iloc[0].get("开奖时间", "")
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        compact_btn_style = "font-size: 11px; padding: 2px 6px;"

        algo_candidates = []
        for idx, st in algo_statuses:
            name = target_names.get(idx, f"算法 {idx}")
            s_tag = short_tags.get(idx, f"模型{idx}")
            picks = st["picks"]
            picks_str = "-".join(picks) if picks else "-"

            target_codes = []
            for z in picks:
                target_codes.extend(z_to_nums.get(z, []))
            target_codes = sorted(list(set(target_codes)))
            total_codes = len(target_codes)
            formatted_codes = [str(n).zfill(2) for n in target_codes]
            codes_display_str = ", ".join(formatted_codes)

            p_single = total_codes / 49.0 if total_codes > 0 else 0.0
            p_three = 1.0 - ((1.0 - p_single) ** 3)

            algo_candidates.append({
                "algo_idx": idx,
                "name": name,
                "short_tag": s_tag,
                "picks": picks,
                "picks_str": picks_str,
                "norm_target": normalize_target_key(", ".join(picks)),
                "target_codes": target_codes,
                "codes_display_str": codes_display_str,
                "total_codes": total_codes,
                "step": st["step"],
                "dist_bust": st["dist_bust"],
                "dist_bust_color": st.get("dist_bust_color", "#38BDF8"),
                "period_rate": st["period_rate"],
                "p_single": p_single,
                "p_three": p_three,
            })

        z_freq = {}
        for cand in algo_candidates:
            for z in cand["picks"]:
                z_freq[z] = z_freq.get(z, 0) + 1

        high_consensus_z = [z for z, cnt in sorted(z_freq.items(), key=lambda x: x[1], reverse=True) if cnt >= 3]

        best_cand = None
        best_score = -1.0
        for cand in algo_candidates:
            rate_match = re.search(r'([\d.]+)%', cand["period_rate"])
            win_rate_val = float(rate_match.group(1)) if rate_match else 50.0

            step_bonus = 10.0 if cand["step"] == 2 else (15.0 if cand["step"] == 3 else 5.0)
            if "警惕" in cand["dist_bust"]:
                step_bonus -= 10.0

            avg_consensus = sum(z_freq.get(z, 1) for z in cand["picks"]) / max(1, len(cand["picks"]))
            consensus_score = (avg_consensus / 5.0) * 100.0

            conf_score = min(98.5, max(50.0, win_rate_val * 0.55 + consensus_score * 0.30 + step_bonus))
            cand["conf_score"] = conf_score

            if conf_score > best_score:
                best_score = conf_score
                best_cand = cand

        active_orders = LottoDatabase.get_active_live_orders(src, "生肖")
        active_algo_idxs = set()
        untagged_orders = []
        known_tags = list(short_tags.values())

        for _, t_name, _, t_vals in active_orders:
            t_name_s = str(t_name or "")
            norm_tv = normalize_target_key(t_vals)
            matched_tag = next((tg for tg in known_tags if f"[{tg}]" in t_name_s), None)
            if matched_tag:
                for cand in algo_candidates:
                    if cand["short_tag"] == matched_tag and cand["norm_target"] == norm_tv:
                        active_algo_idxs.add(cand["algo_idx"])
            else:
                untagged_orders.append(norm_tv)

        if untagged_orders:
            priority_order = []
            if best_cand:
                priority_order.append(best_cand["algo_idx"])
            for p_idx in [2, 1, 3, 4, 5]:
                if p_idx not in priority_order:
                    priority_order.append(p_idx)
            cand_by_idx = {c["algo_idx"]: c for c in algo_candidates}

            for norm_tv in untagged_orders:
                for p_idx in priority_order:
                    cand = cand_by_idx.get(p_idx)
                    if cand and cand["algo_idx"] not in active_algo_idxs and cand["norm_target"] == norm_tv:
                        active_algo_idxs.add(cand["algo_idx"])
                        break

        def fill_board():
            self.tbl_algo_status.setRowCount(0)
            for cand in algo_candidates:
                idx = cand["algo_idx"]
                r = self.tbl_algo_status.rowCount()
                self.tbl_algo_status.insertRow(r)

                name_item = create_centered_item(cand["name"], None, True)
                name_item.setToolTip("双击该行可弹出该算法的历史回测穿透窗口")
                self.tbl_algo_status.setItem(r, 0, name_item)
                self.tbl_algo_status.setItem(r, 1, create_centered_item(f"{cand['picks_str']} (共{cand['total_codes']}码)", "#FBBF24", True))

                step_str = f"第 {cand['step']}/3 期"
                step_col = "#10B981" if cand["step"] == 1 else ("#FBBF24" if cand["step"] == 2 else "#F87171")
                self.tbl_algo_status.setItem(r, 2, create_centered_item(step_str, step_col, True))

                self.tbl_algo_status.setItem(r, 3, create_centered_item(cand["dist_bust"], cand["dist_bust_color"], True))
                self.tbl_algo_status.setItem(r, 4, create_centered_item(cand["period_rate"], "#10B981", True))

                prob_str = f"单期 {cand['p_single']*100:.1f}% | 3期 {cand['p_three']*100:.1f}%"
                self.tbl_algo_status.setItem(r, 5, create_centered_item(prob_str, "#34D399", True))

                is_active = (idx in active_algo_idxs)

                widget_op = QWidget()
                h_op = QHBoxLayout(widget_op)
                h_op.setContentsMargins(4, 3, 4, 3)
                h_op.setSpacing(6)

                btn_copy = QPushButton("📋 复制号码")
                btn_copy.setObjectName("btn_secondary")
                btn_copy.setFixedHeight(26)
                btn_copy.setMinimumWidth(86)
                btn_copy.setStyleSheet(compact_btn_style)
                btn_copy.clicked.connect(lambda chk, c_str=cand["codes_display_str"], b=btn_copy: self.copy_codes_to_clipboard(c_str, b))
                h_op.addWidget(btn_copy)

                btn_bet = QPushButton()
                btn_bet.setFixedHeight(26)
                btn_bet.setMinimumWidth(88)
                btn_bet.setStyleSheet(compact_btn_style)
                if is_active:
                    btn_bet.setText("✔ 已跟投")
                    btn_bet.setObjectName("btn_secondary")
                else:
                    btn_bet.setText("🎯 一键跟投")
                    btn_bet.setObjectName("btn_action")

                btn_bet.clicked.connect(
                    lambda checked, t_vals=cand["picks"], t_cds=cand["target_codes"], s_tag=cand["short_tag"]:
                    self.popup_quick_bet_dialog("生肖", t_vals, t_cds, source_tag=s_tag)
                )
                h_op.addWidget(btn_bet)

                self.tbl_algo_status.setCellWidget(r, 6, widget_op)

        fast_fill_table(self.tbl_algo_status, fill_board)

        if best_cand and hasattr(self, 'lbl_bt_smart_title'):
            rem_periods = max(1, 4 - best_cand["step"])
            est_cycle_txt = f"预计 {rem_periods} 期内命中" if best_cand["step"] > 1 else "首期建仓 (1~3期)"
            cons_str = "、".join(high_consensus_z[:4]) if high_consensus_z else "均衡分散"

            self.lbl_bt_smart_title.setText(
                f"🎯 优选组合: {best_cand['picks_str']} (共{best_cand['total_codes']}码)  |  来源: {best_cand['name']}"
            )
            self.lbl_bt_smart_params.setText(
                f"● 周期胜率: {best_cand['period_rate']}  |  追号进度: 第 {best_cand['step']}/3 期 ({est_cycle_txt})  |  "
                f"单期/3期概率: {best_cand['p_single']*100:.1f}% / {best_cand['p_three']*100:.1f}%  |  高共识生肖: [{cons_str}]"
            )

            conf_val = best_cand["conf_score"]
            conf_level = "极高置信度" if conf_val >= 85 else ("高置信度" if conf_val >= 75 else "中等置信度")
            self.lbl_bt_smart_conf.setText(f"综合置信度\n{conf_val:.1f}% ({conf_level})")

            for btn_obj in (
                self.btn_bt_smart_history,
                getattr(self, 'btn_bt_smart_calendar', None),
                self.btn_bt_smart_copy,
                self.btn_bt_smart_bet,
            ):
                if btn_obj is not None:
                    try:
                        btn_obj.clicked.disconnect()
                    except Exception:
                        pass

            best_algo_idx = best_cand["algo_idx"]
            best_algo_name = best_cand["name"]
            best_short_tag = best_cand["short_tag"]
            c_str = best_cand["codes_display_str"]
            t_vals = best_cand["picks"]
            t_cds = best_cand["target_codes"]

            self.btn_bt_smart_history.setEnabled(True)
            self.btn_bt_smart_history.clicked.connect(
                lambda chk, a_idx=best_algo_idx, a_name=best_algo_name: self.open_smart_pick_backtest_dialog(a_idx, a_name, initial_tab=0)
            )

            if hasattr(self, 'btn_bt_smart_calendar'):
                self.btn_bt_smart_calendar.setEnabled(True)
                self.btn_bt_smart_calendar.clicked.connect(
                    lambda chk, a_idx=best_algo_idx, a_name=best_algo_name: self.open_smart_pick_backtest_dialog(a_idx, a_name, initial_tab=1)
                )

            self.btn_bt_smart_copy.setEnabled(True)
            self.btn_bt_smart_copy.clicked.connect(
                lambda chk, s=c_str, b=self.btn_bt_smart_copy: self.copy_codes_to_clipboard(s, b)
            )

            is_smart_active = (best_algo_idx in active_algo_idxs)
            self.btn_bt_smart_bet.setEnabled(True)
            if is_smart_active:
                self.btn_bt_smart_bet.setText("✔ 已跟投")
                self.btn_bt_smart_bet.setObjectName("btn_secondary")
            else:
                self.btn_bt_smart_bet.setText("🎯 一键跟投")
                self.btn_bt_smart_bet.setObjectName("btn_action")
            self.btn_bt_smart_bet.style().unpolish(self.btn_bt_smart_bet)
            self.btn_bt_smart_bet.style().polish(self.btn_bt_smart_bet)
            self.btn_bt_smart_bet.clicked.connect(
                lambda chk, tv=t_vals, tc=t_cds, s_tag=best_short_tag:
                self.popup_quick_bet_dialog("生肖", tv, tc, source_tag=s_tag)
            )

        if hasattr(self, 'lbl_bayesian_live_badge') and algo_statuses:
            first_st = algo_statuses[0][1]
            if first_st.get("regime") == "MOMENTUM_ATTACK":
                self.lbl_bayesian_live_badge.setText(f"🔥 盘口态势: {first_st.get('regime_desc', '动量进攻态')}")
                self.lbl_bayesian_live_badge.setStyleSheet("background-color: #2A161D; padding: 6px 14px; border-radius: 6px; font-weight: bold; color: #F87171; border: 1px solid #7F1D1D;")
            else:
                self.lbl_bayesian_live_badge.setText(f"🛡️ 盘口态势: {first_st.get('regime_desc', '极冷均值防守态')}")
                self.lbl_bayesian_live_badge.setStyleSheet("background-color: #132238; padding: 6px 14px; border-radius: 6px; font-weight: bold; color: #38BDF8; border: 1px solid #1E3A8A;")


    def open_smart_pick_backtest_dialog(self, algo_idx, algo_name, initial_tab=0):
        if self.raw_full_df is None or len(self.raw_full_df) < 5:
            QMessageBox.information(self, "提示", "当前历史开奖数据不足，请先同步数据。")
            return
        span_map = {"本周 (7期)": 7, "本月 (30期)": 30, "双月 (60期)": 60, "本季 (90期)": 90, "半年 (180期)": 180, "本年 (365期)": 365}
        cur_span = span_map.get(self.cb_board_span.currentText(), 30) if hasattr(self, 'cb_board_span') else 30
        cur_lock = self.chk_board_lock_head.isChecked() if hasattr(self, 'chk_board_lock_head') else False
        cur_cb = self.chk_board_cb.isChecked() if hasattr(self, 'chk_board_cb') else True
        cur_mode = self.cb_bt_mode.currentText() if hasattr(self, 'cb_bt_mode') else "盈利型(恒定每期盈利)"

        dlg = AlgoBacktestDetailDialog(
            self,
            algo_idx=algo_idx,
            algo_name="AI 智能交叉优选 (逐轮动态择优)",
            raw_df=self.raw_full_df,
            odds=self.get_current_odds(),
            init_lock_head=cur_lock,
            init_cb=cur_cb,
            init_span=cur_span,
            init_mode=cur_mode,
            is_ai_smart=True,
            initial_tab=initial_tab
        )
        dlg.exec()


    def on_algo_status_row_double_clicked(self, row, col):
        if self.raw_full_df is None or len(self.raw_full_df) < 5:
            QMessageBox.information(self, "提示", "当前历史开奖数据不足，请先同步数据。")
            return
        algo_idx = row + 1
        item_0 = self.tbl_algo_status.item(row, 0)
        algo_name = item_0.text().strip() if item_0 else f"算法 {algo_idx}"

        span_map = {"本周 (7期)": 7, "本月 (30期)": 30, "双月 (60期)": 60, "本季 (90期)": 90, "半年 (180期)": 180, "本年 (365期)": 365}
        cur_span = span_map.get(self.cb_board_span.currentText(), 30) if hasattr(self, 'cb_board_span') else 30
        cur_lock = self.chk_board_lock_head.isChecked() if hasattr(self, 'chk_board_lock_head') else False
        cur_cb = self.chk_board_cb.isChecked() if hasattr(self, 'chk_board_cb') else True
        cur_mode = self.cb_bt_mode.currentText() if hasattr(self, 'cb_bt_mode') else "盈利型(恒定每期盈利)"

        dlg = AlgoBacktestDetailDialog(
            self,
            algo_idx=algo_idx,
            algo_name=algo_name,
            raw_df=self.raw_full_df,
            odds=self.get_current_odds(),
            init_lock_head=cur_lock,
            init_cb=cur_cb,
            init_span=cur_span,
            init_mode=cur_mode
        )
        dlg.exec()


    def render_algo_status_board(self):
        self.trigger_background_analytics()


    def _populate_rec_table(self, tbl, metrics, src, w_map):
        latest_date = self.raw_full_df.iloc[0].get("开奖时间", "") if not self.raw_full_df.empty else ""
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        zone_map = {
            "一区(鼠牛虎)": ["鼠", "牛", "虎"],
            "二区(兔龙蛇)": ["兔", "龙", "蛇"],
            "三区(马羊猴)": ["马", "羊", "猴"],
            "四区(鸡狗猪)": ["鸡", "狗", "猪"],
        }
        compact_btn_style = "font-size: 11px; padding: 2px 6px;"

        def fill():
            tbl.setRowCount(0)
            for m in metrics:
                r = tbl.rowCount()
                tbl.insertRow(r)

                target_codes = []
                if m.get("raw_type") == "__model__":
                    # 70模型基准行：直接使用模型自身覆盖号码，保持复制/跟投/穿透口径一致
                    target_codes = list(m.get("codes") or [])
                elif m["raw_type"] == "五行":
                    for wx_name in m["raw_vals"]:
                        target_codes.extend(w_map.get(wx_name, []))
                elif m["raw_type"] == "半波":
                    for n in range(1, 50):
                        if LottoAttrClassifier.get_half_wave(n) in m["raw_vals"]:
                            target_codes.append(n)
                elif m["raw_type"] == "大小":
                    target_codes = [n for n in range(1, 49) if ("大" if n >= 25 else "小") == m["raw_vals"][0]]
                elif m["raw_type"] == "单双":
                    target_codes = [n for n in range(1, 49) if ("单" if n % 2 != 0 else "双") == m["raw_vals"][0]]
                elif m["raw_type"] == "盘面组合":
                    for n in range(1, 49):
                        if LottoAttrClassifier.get_bs_oe(n) in m["raw_vals"]:
                            target_codes.append(n)
                elif m["raw_type"] == "生肖区":
                    for z_name in m["raw_vals"]:
                        for z in zone_map.get(z_name, []):
                            target_codes.extend(z_to_nums.get(z, []))
                elif m["raw_type"] == "波色":
                    for col_name in m["raw_vals"]:
                        if col_name == "红波":
                            target_codes.extend(LottoAttrClassifier.RED_BALLS)
                        elif col_name == "蓝波":
                            target_codes.extend(LottoAttrClassifier.BLUE_BALLS)
                        elif col_name == "绿波":
                            target_codes.extend(LottoAttrClassifier.GREEN_BALLS)
                elif m["raw_type"] == "家禽野兽":
                    for pb_name in m["raw_vals"]:
                        z_set = LottoAttrClassifier.POULTRY_ZODIACS if "家禽" in pb_name else LottoAttrClassifier.BEAST_ZODIACS
                        for z in z_set:
                            target_codes.extend(z_to_nums.get(z, []))
                elif m["raw_type"] == "头数":
                    for h_name in m["raw_vals"]:
                        for n in range(1, 50):
                            if LottoAttrClassifier.get_head_group(n) == h_name:
                                target_codes.append(n)
                elif m["raw_type"] == "尾数大小":
                    for t_name in m["raw_vals"]:
                        for n in range(1, 50):
                            if LottoAttrClassifier.get_tail_size(n) == t_name:
                                target_codes.append(n)
                elif m["raw_type"] == "合数单双":
                    for s_name in m["raw_vals"]:
                        for n in range(1, 50):
                            if LottoAttrClassifier.get_sum_oe(n) == s_name:
                                target_codes.append(n)

                target_codes = sorted(list(set(target_codes)))
                formatted_codes = [str(n).zfill(2) for n in target_codes]
                codes_display_str = ", ".join(formatted_codes)
                marquee_text = f"{codes_display_str} (共{len(target_codes)}码)"

                tbl.setItem(r, 0, create_centered_item(m["dim"], None, True))
                tbl.setItem(r, 1, create_centered_item(m["val"], "#FBBF24", True))

                marquee_lbl = MarqueeCodesLabel(marquee_text, codes_display_str, "#FBBF24")
                marquee_lbl.double_clicked.connect(self.copy_codes_to_clipboard)
                tbl.setCellWidget(r, 2, marquee_lbl)

                tbl.setItem(r, 3, create_centered_item(m["cnt"]))
                tbl.setItem(r, 4, create_centered_item(m["om"]))
                tbl.setItem(r, 5, create_centered_item(m.get("max_miss", "-"), "#F87171", True))
                tbl.setItem(r, 6, create_centered_item(m["prob"], "#10B981", True))
                rate_item = create_centered_item(f"🔍 {m['rate']}", "#38BDF8", True)
                _tip = m.get("model_check", "")
                if m.get("prob3_basis"):
                    _tip = (_tip + " ｜ " if _tip else "") + m["prob3_basis"]
                rate_item.setToolTip(_tip)
                tbl.setItem(r, 7, rate_item)

                target_str = ", ".join(m["raw_vals"])
                is_active = LottoDatabase.is_target_active(src, m["raw_type"], target_str)

                widget_op = QWidget()
                h_op = QHBoxLayout(widget_op)
                h_op.setContentsMargins(4, 3, 4, 3)
                h_op.setSpacing(6)

                btn_copy = QPushButton("📋 复制号码")
                btn_copy.setObjectName("btn_secondary")
                btn_copy.setFixedHeight(26)
                btn_copy.setMinimumWidth(86)
                btn_copy.setStyleSheet(compact_btn_style)
                btn_copy.clicked.connect(lambda chk, c_str=codes_display_str, b=btn_copy: self.copy_codes_to_clipboard(c_str, b))
                h_op.addWidget(btn_copy)

                btn_bet = QPushButton()
                btn_bet.setFixedHeight(26)
                btn_bet.setMinimumWidth(88)
                btn_bet.setStyleSheet(compact_btn_style)
                if is_active:
                    btn_bet.setText("✔ 已跟投")
                    btn_bet.setObjectName("btn_secondary")
                else:
                    btn_bet.setText("🎯 一键投注")
                    btn_bet.setObjectName("btn_action")

                btn_bet.clicked.connect(lambda checked, t_type=m["raw_type"], t_vals=m["raw_vals"], t_cds=target_codes: self.popup_quick_bet_dialog(t_type, t_vals, t_cds))
                h_op.addWidget(btn_bet)

                tbl.setCellWidget(r, 8, widget_op)

        fast_fill_table(tbl, fill)


    def _apply_smart_recommendations_ui(self, metrics, all_metrics):
        if not metrics or self.raw_full_df.empty:
            return
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        full_n = len(self.raw_full_df)

        self.current_all_rec_metrics = all_metrics

        # 【2026-12-18 甄别口径】“最优”= 3期内经验开出概率最大；极值遗漏/Hazard仅次级辅参。
        # 【并列全显】70模型基准（及与其并列第一的所有模型）必须作为真实行进入表格，
        # 不能只出现在文字汇总条里；无论并列第几名，同概率项一律一并显示。
        display_metrics = list(metrics)
        benchmark_txt = ""
        try:
            model_rows_all = UnifiedModelRegistry.evaluate_all(self.raw_full_df, span=full_n)
            best_model = UnifiedModelRegistry.best_prob3_row(self.raw_full_df, span=full_n, max_codes=30)
            if best_model:
                top_p3 = float(best_model.get("prob3", 0.0))
                _basis_tag = " · WF实测" if best_model.get("prob3_basis") else ""
                benchmark_txt = f" ｜ 70模型3期基准(≤30码{_basis_tag})：{best_model.get('name', '')} {top_p3:.1f}%"

                def _model_row_to_rec(mr):
                    codes = sorted(mr.get("codes") or set())
                    p3v = float(mr.get("prob3", 0.0))
                    return {
                        "dim": "70模型基准",
                        "val": f"【{mr.get('name', '')}】",
                        "raw_type": "__model__",
                        "raw_vals": [mr.get("name", "")],
                        "codes": codes,
                        "cnt": f"{mr.get('hits', 0)} 次 (全量{mr.get('span', 0)}期)",
                        "om": f"{mr.get('omission', 0)} 期 (均值{mr.get('avg_om', 0):.1f})",
                        "max_miss": f"{mr.get('max_miss', 1)} 期 (全量极值)",
                        "prob": f"预计1期内 (极值余{max(1, int(mr.get('max_miss', 1)) - int(mr.get('omission', 0)))}期)",
                        "prob3": round(p3v, 1),
                        "rate": f"{p3v:.1f}% (3期内经验开出概率)",
                        "model_check": "✅ 70模型3期基准(≤30码) · 并列项全显",
                        "prob3_basis": mr.get("prob3_basis", ""),
                        "_model_row": mr,
                    }

                tied_models = [
                    r for r in model_rows_all
                    if r.get("valid") and 0 < len(r.get("codes") or set()) <= 30
                    and abs(float(r.get("prob3", 0.0)) - top_p3) <= 0.05
                ]
                extra_rows = [_model_row_to_rec(r) for r in tied_models]
                min_dim_p3 = min((m.get("prob3", 0.0) for m in display_metrics), default=0.0)
                if top_p3 > min_dim_p3:
                    display_metrics = sorted(extra_rows + display_metrics,
                                             key=lambda x: x.get("prob3", 0.0), reverse=True)
                else:
                    display_metrics = display_metrics + extra_rows
        except Exception:
            pass

        self.current_rec_metrics = display_metrics
        summary_parts = [f"TOP{idx+1} {m['dim']}:{m['val']} (3期{m.get('prob3', 0):.1f}%)" for idx, m in enumerate(display_metrics)]
        self.lbl_rec_summary.setText(
            f"🎯 全量 {full_n} 期 Top-5 黄金优选【口径：3期内经验开出概率最大 · "
            f"极值遗漏仅作辅参 · 70模型甄别 · 并列全显】➔ " + "  |  ".join(summary_parts) + benchmark_txt
        )
        # 【2026-12-18】红框汇总条按换行后自然高度向下拉伸 1/3
        try:
            QTimer.singleShot(0, self._fit_rec_summary_height)
        except Exception:
            pass

        latest_date = self.raw_full_df.iloc[0].get("开奖时间", "")
        w_map = LottoAttrClassifier.get_wuxing_map_by_date(latest_date)

        self._populate_rec_table(self.tbl_rec_bt, display_metrics, src, w_map)
        # 【需求3】第三标签改为全站70模型基础数据全参考（统一统计口径）
        if hasattr(self, 'tbl_rec_all'):
            self.render_allmodel_reference()
        # 【2026-12-18 需求】按3期经验概率保留最优的 Top-5（含可穿透）


    def render_smart_recommendations(self):
        self.trigger_background_analytics()


    def _build_kpi_card(self, title, default_val, accent_color="#38BDF8"):
        card = QFrame()
        card.setStyleSheet(f"""
            QFrame {{
                background-color: #131A26;
                border: 1px solid #232E42;
                border-left: 3px solid {accent_color};
                border-radius: 8px;
                padding: 6px 10px;
            }}
        """)
        v = QVBoxLayout(card)
        v.setContentsMargins(6, 4, 6, 4)
        v.setSpacing(2)

        lbl_t = QLabel(title)
        lbl_t.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; background: transparent;")
        v.addWidget(lbl_t)

        lbl_v = QLabel(default_val)
        lbl_v.setStyleSheet(f"color: {accent_color}; font-size: 16px; font-weight: bold; border: none; background: transparent;")
        v.addWidget(lbl_v)
        return card, lbl_v


    def switch_to_raw_data_tab(self):
        raw_tab_idx = self.tabs.indexOf(self.tab_raw_data)
        if raw_tab_idx == -1:
            raw_tab_idx = self.tabs.addTab(self.tab_raw_data, "📋 官网原始开奖数据池")
        self.tabs.setCurrentIndex(raw_tab_idx)
        self.render_raw_data_table()


    def create_pool_tab(self):
        w = QWidget()
        root = QVBoxLayout(w)
        root.setContentsMargins(6, 6, 6, 6)
        # 【三板块并行标签】三大板块各自独占整页，点击标签即全尺寸显示，彻底消除互相挤压。
        main_tabs = QTabWidget()
        main_tabs.setObjectName("poolMainTabs")
        # 【2026-12-18 修正】去掉 documentMode：原生模式下暗色 QSS 失效导致标签变白，
        # 且会忽略 setExpanding/自定义尺寸，造成标签不铺满、右侧留白。
        # 【三标签等距平分】自定义标签栏：所有标签 sizeHint 统一为最宽者，
        # 再配合 setExpanding 铺满整行——因比例相同，铺满后严格三等宽。
        try:
            class _EqualTabBar(QTabBar):
                def tabSizeHint(self, index):
                    sh = super().tabSizeHint(index)
                    # 用父 QTabWidget 的宽度三等分：标签栏本身才会铺满整行，
                    # 不再按内容尺寸显示而在右侧留白（setExpanding 只管标签栏内部）。
                    parent = self.parentWidget()
                    if parent is not None and parent.width() > 0:
                        return QSize(max(1, parent.width() // max(1, self.count())), sh.height())
                    return sh
            main_tabs.setTabBar(_EqualTabBar())
            main_tabs.tabBar().setExpanding(True)
        except Exception:
            try:
                main_tabs.tabBar().setExpanding(True)
            except Exception:
                pass
        # 【灰黑主色调】三个标签统一灰黑系（未选中灰黑/选中深灰蓝+亮字），不用蓝色，铺满整行
        # 【2026-12-18 修正】标签之间的白色空隙来自 QTabBar 默认浅色背景，
        # 显式将 tab-bar / tab-bar 容器背景设为页面底色 #0F1520，并把标签间距设为 0。
        main_tabs.setStyleSheet(
            "QTabWidget::pane{border:1px solid #232E42;background:#0F1520;top:-1px;}"
            "QTabWidget::tab-bar{background:#0F1520;}"
            "QTabBar{background:#0F1520;border-bottom:1px solid #232E42;spacing:0px;}"
            "QTabBar::tab{background:#131A26;color:#94A3B8;border:1px solid #232E42;"
            "border-bottom:none;padding:10px 8px;margin:0px;margin-right:0px;"
            "border-top-left-radius:8px;"
            "border-top-right-radius:8px;font-weight:600;}"
            "QTabBar::tab:hover{background:#1B2436;color:#E2E8F0;}"
            "QTabBar::tab:selected{background:#2A3646;color:#F1F5F9;border:1px solid #3A4A5F;font-weight:bold;}"
        )

        # ===== 标签1：实时开奖历史数据池（近150期速览）=====
        t_pool = QWidget()
        v_pool = QVBoxLayout(t_pool)
        v_pool.setContentsMargins(8, 8, 8, 8)
        pos_row = QHBoxLayout()
        pos_row.addWidget(QLabel("分析位置:"))
        self.cb_pos = QComboBox()
        self.cb_pos.addItems(["特码", "平一", "平二", "平三", "平四", "平五", "平六"])
        self.cb_pos.setCurrentText("特码")
        self.cb_pos.currentIndexChanged.connect(self.on_filter_changed)
        pos_row.addWidget(self.cb_pos)
        pos_row.addStretch()
        v_pool.addLayout(pos_row)
        self.tbl_history = QTableWidget()
        style_modern_table(self.tbl_history, 32)
        self.tbl_history.setColumnCount(6)
        self.tbl_history.setHorizontalHeaderLabels(["期数", "号码", "生肖", "五行", "波色", "形态"])
        _hh = self.tbl_history.horizontalHeader()
        # 【六列等距分布】期数/号码/生肖/五行/波色/形态 六列均分整行宽度
        for _c in range(6):
            _hh.setSectionResizeMode(_c, QHeaderView.ResizeMode.Stretch)
        _hh.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        v_pool.addWidget(self.tbl_history)
        main_tabs.addTab(t_pool, "📊 实时开奖历史数据池 (近150期速览)")

        # ===== 标签2：多维遗漏实时监控看板 =====
        t_om = QWidget()
        v_om = QVBoxLayout(t_om)
        v_om.setContentsMargins(8, 8, 8, 8)
        sub_tabs = QTabWidget()
        t_zodiac = QWidget()
        vz = QVBoxLayout(t_zodiac)
        self.tbl_omission = QTableWidget()
        style_modern_table(self.tbl_omission, 30)
        self.tbl_omission.setColumnCount(6)
        self.tbl_omission.setHorizontalHeaderLabels(["生肖", "包含码数", "出现频次", "当前遗漏", "平均遗漏", "冷热评级"])
        self.tbl_omission.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_omission.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        vz.addWidget(self.tbl_omission)
        sub_tabs.addTab(t_zodiac, "生肖")

        t_hw = QWidget()
        vhw = QVBoxLayout(t_hw)
        self.tbl_hw = QTableWidget()
        style_modern_table(self.tbl_hw, 32)
        self.tbl_hw.setColumnCount(4)
        self.tbl_hw.setHorizontalHeaderLabels(["半波形态", "出现次数", "当前遗漏", "平均遗漏"])
        self.tbl_hw.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_hw.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        vhw.addWidget(self.tbl_hw)
        sub_tabs.addTab(t_hw, "半波")

        t_bs = QWidget()
        vbs = QVBoxLayout(t_bs)
        self.tbl_bs = QTableWidget()
        style_modern_table(self.tbl_bs, 32)
        self.tbl_bs.setColumnCount(4)
        self.tbl_bs.setHorizontalHeaderLabels(["两面形态", "出现次数", "当前遗漏", "平均遗漏"])
        self.tbl_bs.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_bs.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        vbs.addWidget(self.tbl_bs)
        sub_tabs.addTab(t_bs, "两面")

        t_all = QWidget()
        v_all = QVBoxLayout(t_all)
        all_ctrl = QHBoxLayout()
        all_ctrl.addWidget(QLabel("统计周期:"))
        self.cb_pool_span = QComboBox()
        self.cb_pool_span.addItems(["30期", "60期", "90期", "180期", "全量历史"])
        self.cb_pool_span.setCurrentText("90期")
        self.cb_pool_span.currentIndexChanged.connect(self.render_unified_omission_table)
        all_ctrl.addWidget(self.cb_pool_span)
        btn_refresh_om = QPushButton("🔄 刷新全站遗漏")
        btn_refresh_om.setObjectName("btn_secondary")
        btn_refresh_om.clicked.connect(self.render_unified_omission_table)
        all_ctrl.addWidget(btn_refresh_om)
        self.lbl_omission_count = QLabel("共 0 项")
        self.lbl_omission_count.setStyleSheet("color:#38BDF8;font-weight:bold;padding-left:8px;")
        all_ctrl.addWidget(self.lbl_omission_count)
        all_ctrl.addStretch()
        v_all.addLayout(all_ctrl)
        self.tbl_unified_omission = QTableWidget()
        style_modern_table(self.tbl_unified_omission, 34)
        self.tbl_unified_omission.setColumnCount(8)
        self.tbl_unified_omission.setHorizontalHeaderLabels([
            "序号", "模型/维度", "所属大类", "当前遗漏", "平均遗漏", "历史最大遗漏", "开出概率", "快捷操作"
        ])
        _om_hh = self.tbl_unified_omission.horizontalHeader()
        self.tbl_unified_omission.setColumnWidth(0, 46)
        _om_hh.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
        for _c in range(1, 8):
            _om_hh.setSectionResizeMode(_c, QHeaderView.ResizeMode.Stretch)
        _om_hh.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        self.tbl_unified_omission.itemSelectionChanged.connect(self.on_unified_omission_selected)
        v_all.addWidget(self.tbl_unified_omission)
        sub_tabs.addTab(t_all, "🌐全站遗漏")
        v_om.addWidget(sub_tabs)
        main_tabs.addTab(t_om, "📈 多维遗漏实时监控看板")

        # ===== 标签3：下期号码预测与追号联动 =====
        t_pred = QWidget()
        v_pred = QVBoxLayout(t_pred)
        v_pred.setContentsMargins(14, 14, 14, 14)
        h_ctrl = QHBoxLayout()
        h_ctrl.addWidget(QLabel("算法模型:"))
        self.cb_algo = QComboBox()
        try:
            self._model_catalog = UnifiedModelRegistry.build_catalog(self.raw_full_df)
            self.cb_algo.addItems([m["name"] for m in self._model_catalog])
        except Exception:
            self._model_catalog = []
            self.cb_algo.addItems(list(AnalyticsEngine.ALGO_NAMES.values()))
        self.cb_algo.setToolTip("覆盖全站6大类算法模型：核心预测/多维形态/四区/7x7空间/对角线/反向猎网")
        h_ctrl.addWidget(self.cb_algo)
        h_ctrl.addWidget(QLabel("选肖数:"))
        self.sb_z_count = QComboBox()
        self.sb_z_count.addItems(["3肖", "4肖", "5肖", "6肖", "8肖"])
        self.sb_z_count.setCurrentText("6肖")
        h_ctrl.addWidget(self.sb_z_count)
        self.chk_lock_head = QCheckBox("锁定岁首5码")
        self.chk_lock_head.setChecked(True)
        h_ctrl.addWidget(self.chk_lock_head)
        h_ctrl.addWidget(QLabel("追号期数:"))
        self.sp_chase_stages = QSpinBox()
        self.sp_chase_stages.setRange(1, 50)
        self.sp_chase_stages.setValue(3)
        self.sp_chase_stages.setSuffix(" 期")
        h_ctrl.addWidget(self.sp_chase_stages)
        v_pred.addLayout(h_ctrl)

        signal_card = QFrame()
        signal_card.setStyleSheet("""
            QFrame {
                background-color: #161F2E;
                border: 1px solid #263349;
                border-radius: 10px;
                padding: 8px;
            }
        """)
        v_pred_display = QVBoxLayout(signal_card)
        v_pred_display.setSpacing(6)
        self.lbl_pred_line1 = QLabel("点击下方按钮生成预测方案")
        self.lbl_pred_line1.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.lbl_pred_line1.setWordWrap(True)
        self.lbl_pred_line1.setStyleSheet("font-size: 22px; color: #FBBF24; font-weight: bold; border: none; background: transparent;")
        v_pred_display.addWidget(self.lbl_pred_line1)
        self.lbl_pred_line2 = QLabel("覆盖码数与单期理论命中概率将在此实时展示")
        self.lbl_pred_line2.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.lbl_pred_line2.setWordWrap(True)
        self.lbl_pred_line2.setStyleSheet("font-size: 13px; color: #94A3B8; border: none; background: transparent;")
        v_pred_display.addWidget(self.lbl_pred_line2)
        v_pred.addWidget(signal_card, 1)

        h_btn = QHBoxLayout()
        h_btn.setSpacing(12)
        self.btn_gen_pred = QPushButton("✨ 生成预测")
        self.btn_gen_pred.clicked.connect(self.exec_prediction)
        h_btn.addWidget(self.btn_gen_pred)
        self.btn_apply_to_chase = QPushButton("≫ 同步追号 ➔")
        self.btn_apply_to_chase.setObjectName("btn_action")
        self.btn_apply_to_chase.clicked.connect(self.apply_pred_to_chase_model)
        h_btn.addWidget(self.btn_apply_to_chase)
        v_pred.addLayout(h_btn)
        main_tabs.addTab(t_pred, "🎯 下期号码预测与追号联动")

        root.addWidget(main_tabs)
        self._pool_main_tabs = main_tabs
        return w

    def create_raw_data_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)

        top_ctrl = QHBoxLayout()
        lbl_info = QLabel("📋 官网同步全量原始开奖数据池 (正序/倒序全字段映射 · 含特码四区归属)")
        lbl_info.setStyleSheet(UITypography.title())
        top_ctrl.addWidget(lbl_info)

        top_ctrl.addStretch()
        self.btn_clear_db = QPushButton("🗑️ 一键清除本地开奖数据")
        self.btn_clear_db.setObjectName("btn_danger")
        self.btn_clear_db.clicked.connect(self.on_clear_db_clicked)
        top_ctrl.addWidget(self.btn_clear_db)
        layout.addLayout(top_ctrl)

        self.tbl_raw_data = QTableWidget()
        style_modern_table(self.tbl_raw_data, 32)
        self.tbl_raw_data.setColumnCount(12)
        self.tbl_raw_data.setHorizontalHeaderLabels([
            "期数", "开奖日期", "平一", "平二", "平三", "平四", "平五", "平六", "特码", "特码生肖", "特码波色", "特码四区"
        ])
        self.tbl_raw_data.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_raw_data.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        layout.addWidget(self.tbl_raw_data, 1)
        return w


    def create_plan_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)

        # 【返回上级】勾稽回跳转到本页的来源页面（默认数据池预测页）
        back_bar = QHBoxLayout()
        self.btn_plan_back = QPushButton("⬅ 返回上级页面 (实时监控与智能选号)")
        self.btn_plan_back.setObjectName("btn_secondary")
        self.btn_plan_back.setStyleSheet("padding: 5px 14px; font-size: 12px;")
        self.btn_plan_back.clicked.connect(self.return_from_plan)
        back_bar.addWidget(self.btn_plan_back)
        back_bar.addStretch()
        layout.addLayout(back_bar)

        self.group_plan_box = QGroupBox("追号与对冲倍投参数 (按目标盈利自动精算倍率)")
        h_top = QHBoxLayout(self.group_plan_box)

        h_top.addWidget(QLabel("当前选肖方案:"))
        self.lbl_active_picks = QLabel("未同步 (默认25码)")
        self.lbl_active_picks.setStyleSheet("color: #FBBF24; font-weight: bold;")
        h_top.addWidget(self.lbl_active_picks)

        h_top.addWidget(QLabel("目标盈利金额(元):"))
        self.sp_target_profit = QSpinBox()
        self.sp_target_profit.setRange(10, 100000)
        self.sp_target_profit.setSingleStep(50)
        self.sp_target_profit.setValue(500)
        h_top.addWidget(self.sp_target_profit)

        h_top.addWidget(QLabel("倍投策略模式:"))
        self.cb_plan_mode = QComboBox()
        self.cb_plan_mode.addItems([
            "盈利型(恒定每期盈利)",
            "盈利型(递增每期盈利)",
            "防守型(前攻后守保本)",
            "平注均衡型(1:1:1无倍投)"
        ])
        h_top.addWidget(self.cb_plan_mode)

        self.btn_refresh_plan = QPushButton("🔄 重新计算排期表")
        self.btn_refresh_plan.clicked.connect(self.update_chase_table)
        h_top.addWidget(self.btn_refresh_plan)
        layout.addWidget(self.group_plan_box)

        self.tbl_plan = QTableWidget()
        style_modern_table(self.tbl_plan, 36)
        self.tbl_plan.setColumnCount(8)
        self.tbl_plan.setHorizontalHeaderLabels([
            "追号轮次", "单码注额", "覆盖码数", "当期投入", "累计投入", "中奖返还", "本轮最终净利", "风控说明"
        ])
        self.tbl_plan.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_plan.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        layout.addWidget(self.tbl_plan, 1)

        confirm_bar = QHBoxLayout()
        confirm_bar.addStretch()
        self.btn_commit_live = QPushButton("💼 确认该追号计划并推送至【实战看板】➔")
        self.btn_commit_live.setObjectName("btn_action")
        self.btn_commit_live.setStyleSheet("padding: 8px 20px; font-size: 13px;")
        self.btn_commit_live.clicked.connect(self.commit_chase_plan_to_live)
        confirm_bar.addWidget(self.btn_commit_live)
        layout.addLayout(confirm_bar)

        return w


    def create_smart_rec_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        layout.setSpacing(10)

        top_h = QHBoxLayout()
        lbl_engine_tag = QLabel("🧬 全量历史深度多维量化引擎：3期内经验开出概率优先 · 70模型交叉甄别 · 生存Hazard/极值遗漏/贝叶斯/马尔可夫为辅参（自动扫描全部历史期数）")
        lbl_engine_tag.setStyleSheet(UITypography.subtitle())
        top_h.addWidget(lbl_engine_tag)

        top_h.addStretch()
        btn_refresh_rec = QPushButton("🔄 重新运算深度多维矩阵")
        btn_refresh_rec.setObjectName("btn_action")
        btn_refresh_rec.clicked.connect(self.render_smart_recommendations)
        top_h.addWidget(btn_refresh_rec)
        layout.addLayout(top_h)

        self.lbl_rec_summary = QLabel("请载入数据后运算...")
        self.lbl_rec_summary.setWordWrap(True)
        self.lbl_rec_summary.setStyleSheet("background-color: #161F2E; padding: 11px 14px; border-radius: 8px; border: 1px solid #263349; font-weight: bold; color: #E2E8F0;")
        layout.addWidget(self.lbl_rec_summary)

        rec_box = QGroupBox("🏆 全站深度多维量化 Top-5 最大概率推荐面板 (口径：3期内经验开出概率最大 · 70模型甄别 · 极值遗漏仅作辅参 · 点击【3期概率】穿透明细)")
        # 【2026-12-18】模块框加高：Top-5 五行 + 向下扩展，消除页面下方大片空白
        rec_box.setMinimumHeight(420)
        v_rec = QVBoxLayout(rec_box)
        self.tbl_rec_bt = QTableWidget()
        style_modern_table(self.tbl_rec_bt, 52)
        self.tbl_rec_bt.setColumnCount(9)
        self.tbl_rec_bt.setHorizontalHeaderLabels([
            "分析维度", "核心推荐结果", "对应推荐号码 (覆盖码数)", "全量实际开出", "当前真实遗漏", "全量历史最大连挂", "回补窗口预计", "3期内开出概率 (可穿透)", "快捷操作面板"
        ])
        header = self.tbl_rec_bt.horizontalHeader()
        header.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.Interactive)
        self.tbl_rec_bt.setColumnWidth(2, 230)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(5, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(6, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(7, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(8, QHeaderView.ResizeMode.Fixed)
        self.tbl_rec_bt.setColumnWidth(8, 196)
        make_table_expandable(self.tbl_rec_bt, 330)
        self.tbl_rec_bt.cellClicked.connect(self.on_rec_table_cell_clicked)
        v_rec.addWidget(self.tbl_rec_bt, 1)

        all_box = QGroupBox("🌐 全站 70 模型基础数据全参考 (统一统计口径 · 命中率/遗漏/开出概率 · 支持穿透)")
        all_box.setMinimumHeight(480)
        v_all = QVBoxLayout(all_box)

        all_ctrl_h = QHBoxLayout()
        all_ctrl_h.addWidget(QLabel("📊 统计分析基准周期:"))
        self.cb_rec_period = QComboBox()
        self.cb_rec_period.addItems(["30期", "60期", "90期", "120期", "180期", "240期", "300期", "全量历史"])
        self.cb_rec_period.setCurrentText("90期")
        self.cb_rec_period.currentIndexChanged.connect(self.on_allmodel_ref_period_changed)
        all_ctrl_h.addWidget(self.cb_rec_period)

        self.lbl_all_hint = QLabel("（统计窗口与全站遗漏/回测统一口径；覆盖全站 70 模型，点击【开出概率】穿透逐期命中明细）")
        self.lbl_all_hint.setStyleSheet("color: #94A3B8; font-size: 12px;")
        all_ctrl_h.addWidget(self.lbl_all_hint)
        all_ctrl_h.addStretch()
        v_all.addLayout(all_ctrl_h)

        self.tbl_rec_all = QTableWidget()
        style_modern_table(self.tbl_rec_all, 34)
        self.tbl_rec_all.setColumnCount(10)
        self.tbl_rec_all.setHorizontalHeaderLabels([
            "序号", "模型 / 维度", "所属大类", "覆盖号码 (码数)", "历史命中率",
            "当前遗漏", "平均遗漏", "历史极值遗漏", "开出概率 / 3期概率 (可穿透)", "快捷操作面板"
        ])
        header_all = self.tbl_rec_all.horizontalHeader()
        header_all.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        header_all.setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        # 【需求】模型/维度列固定宽度 + 自动换行：名称过长时折行显示，不再横向撑满/截断
        header_all.setSectionResizeMode(1, QHeaderView.ResizeMode.Interactive)
        self.tbl_rec_all.setColumnWidth(1, 300)
        header_all.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        header_all.setSectionResizeMode(3, QHeaderView.ResizeMode.Interactive)
        self.tbl_rec_all.setColumnWidth(3, 200)
        for _c in range(4, 9):
            header_all.setSectionResizeMode(_c, QHeaderView.ResizeMode.ResizeToContents)
        header_all.setSectionResizeMode(9, QHeaderView.ResizeMode.Fixed)
        self.tbl_rec_all.setColumnWidth(9, 210)
        make_table_expandable(self.tbl_rec_all, 420)
        self.tbl_rec_all.cellClicked.connect(self.on_rec_all_table_cell_clicked)
        v_all.addWidget(self.tbl_rec_all, 1)

        # 【需求2/3】板块改为平行标签：按3期经验概率只保留最优的 Top-5（含中出概率可穿透）
        # 与全站70模型基础数据全参考，点击标签即全尺寸（独占整页）显示。
        self.smart_rec_tabs = QTabWidget()
        self.smart_rec_tabs.setObjectName("smart_rec_tabs")
        self.smart_rec_tabs.addTab(rec_box, "🏆 全站深度多维量化 TOP-5 (最优·可穿透)")
        self.smart_rec_tabs.addTab(all_box, "🌐 全站 70 模型基础数据全参考")
        layout.addWidget(self.smart_rec_tabs, 1)

        return w


    def create_four_zone_tab(self):
        """新建独立页面：特码四区遗漏实时监控 & 逐期四区命中与遗漏走势（对接现有投注/实战逻辑）"""
        w = QWidget()
        layout = QVBoxLayout(w)
        layout.setSpacing(8)

        ctrl_card = QFrame()
        ctrl_card.setObjectName("ControlCard")
        ctrl_h = QHBoxLayout(ctrl_card)
        ctrl_h.setContentsMargins(12, 8, 12, 8)
        ctrl_h.setSpacing(10)

        ctrl_h.addWidget(QLabel("📊 统计样本窗口:"))
        self.cb_zone_span = QComboBox()
        self.cb_zone_span.addItems(["近30期", "近50期", "近100期", "近200期", "全部历史"])
        self.cb_zone_span.setCurrentText("近100期")
        self.cb_zone_span.currentIndexChanged.connect(self.on_zone_filter_changed)
        ctrl_h.addWidget(self.cb_zone_span)

        ctrl_h.addWidget(QLabel("🔍 走势明细筛选:"))
        self.cb_zone_filter = QComboBox()
        self.cb_zone_filter.addItems([
            "全部记录",
            "双区重叠",
            "中心盲区(25)",
            "一区(上)命中",
            "二区(下)命中",
            "三区(右)命中",
            "四区(左)命中",
        ])
        self.cb_zone_filter.currentIndexChanged.connect(self.on_zone_filter_changed)
        ctrl_h.addWidget(self.cb_zone_filter)

        ctrl_h.addWidget(QLabel("📄 每页显示:"))
        self.cb_zone_page_size = QComboBox()
        self.cb_zone_page_size.addItems(["50条", "100条", "全部显示"])
        self.cb_zone_page_size.setCurrentText("50条")
        self.cb_zone_page_size.currentIndexChanged.connect(self.on_zone_filter_changed)
        ctrl_h.addWidget(self.cb_zone_page_size)

        ctrl_h.addStretch()

        self.lbl_zone_odds_badge = QLabel("")
        self.lbl_zone_odds_badge.setStyleSheet(
            "background-color: #161F2E; color: #34D399; border: 1px solid #263349; "
            "border-radius: 7px; padding: 5px 10px; font-weight: bold; font-size: 12px;"
        )
        ctrl_h.addWidget(self.lbl_zone_odds_badge)

        btn_refresh_zone = QPushButton("🔄 刷新四区分析")
        btn_refresh_zone.setObjectName("btn_action")
        btn_refresh_zone.clicked.connect(self.render_zone_analytics)
        ctrl_h.addWidget(btn_refresh_zone)

        layout.addWidget(ctrl_card)

        self.lbl_zone_insight = QLabel("⏳ 等待加载历史开奖数据，同步后将自动计算特码四区遗漏态势...")
        self.lbl_zone_insight.setWordWrap(True)
        self.lbl_zone_insight.setStyleSheet(
            "background-color: #161F2E; color: #FBBF24; font-weight: bold; "
            "padding: 9px 14px; border-radius: 8px; border: 1px solid #263349; font-size: 12.5px;"
        )
        layout.addWidget(self.lbl_zone_insight)

        zone_cards_box = QGroupBox("🎯 特码四区遗漏实时监控（7×7盘面 上3行/下3行/右3列/左3列 · 每区21码 · 理论单期命中率 42.9%）")
        cards_row = QHBoxLayout(zone_cards_box)
        cards_row.setContentsMargins(10, 8, 10, 10)
        cards_row.setSpacing(10)

        self._zone_cards = {}
        for z_def in ZONE_DEFS:
            zk = z_def["key"]
            accent = z_def["accent"]
            nums_sorted = sorted(list(z_def["nums"]))
            nums_tip = ", ".join(str(n).zfill(2) for n in nums_sorted)

            card = QFrame()
            card.setToolTip(f"{z_def['name']} 包含 21 码：\n{nums_tip}")
            card.setStyleSheet(
                f"QFrame {{ background-color: #0F1622; border: 2px solid {accent}; border-radius: 10px; }}"
            )
            cv = QVBoxLayout(card)
            cv.setContentsMargins(11, 9, 11, 9)
            cv.setSpacing(6)

            top_r = QHBoxLayout()
            top_r.setSpacing(8)
            minimap = ZoneMiniMapWidget(z_def["nums"], accent)
            top_r.addWidget(minimap)

            name_col = QVBoxLayout()
            name_col.setSpacing(1)
            lbl_name = QLabel(z_def["name"])
            lbl_name.setStyleSheet("color: #F8FAFC; font-size: 14px; font-weight: bold; border: none; background: transparent;")
            lbl_desc = QLabel(z_def["desc"])
            lbl_desc.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; background: transparent;")
            name_col.addWidget(lbl_name)
            name_col.addWidget(lbl_desc)
            top_r.addLayout(name_col, 1)

            om_col = QVBoxLayout()
            om_col.setSpacing(0)
            lbl_om_val = QLabel("--")
            lbl_om_val.setAlignment(Qt.AlignmentFlag.AlignRight)
            lbl_om_val.setStyleSheet(f"color: {accent}; font-size: 20px; font-weight: 900; border: none; background: transparent;")
            lbl_om_cap = QLabel("当前遗漏")
            lbl_om_cap.setAlignment(Qt.AlignmentFlag.AlignRight)
            lbl_om_cap.setStyleSheet("color: #94A3B8; font-size: 10px; border: none; background: transparent;")
            om_col.addWidget(lbl_om_val)
            om_col.addWidget(lbl_om_cap)
            top_r.addLayout(om_col)
            cv.addLayout(top_r)

            mid_r = QHBoxLayout()
            lbl_status = QLabel("待分析")
            lbl_status.setStyleSheet("background-color: #1E293B; color: #94A3B8; font-size: 12px; font-weight: bold; padding: 2px 8px; border-radius: 6px; border: none;")
            lbl_extremes = QLabel("最大 -- / 极值 --")
            lbl_extremes.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
            lbl_extremes.setStyleSheet("color: #CBD5E1; font-size: 11px; border: none; background: transparent;")
            mid_r.addWidget(lbl_status)
            mid_r.addStretch()
            mid_r.addWidget(lbl_extremes)
            cv.addLayout(mid_r)

            stat_r = QHBoxLayout()
            lbl_avg = QLabel("均漏 --")
            lbl_avg.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; background: transparent;")
            lbl_rate = QLabel("-- 次 · --%")
            lbl_rate.setAlignment(Qt.AlignmentFlag.AlignRight)
            lbl_rate.setStyleSheet("color: #CBD5E1; font-size: 11px; border: none; background: transparent;")
            stat_r.addWidget(lbl_avg)
            stat_r.addStretch()
            stat_r.addWidget(lbl_rate)
            cv.addLayout(stat_r)

            lbl_nums_preview = QLabel(f"包含: {nums_tip[:26]}...")
            lbl_nums_preview.setStyleSheet("color: #64748B; font-size: 10px; border: none; background: transparent;")
            cv.addWidget(lbl_nums_preview)

            btn_r = QHBoxLayout()
            btn_r.setSpacing(6)
            btn_copy = QPushButton("📋 复制21码")
            btn_copy.setObjectName("btn_secondary")
            btn_copy.setFixedHeight(28)
            btn_copy.setStyleSheet("font-size: 11px; padding: 2px 8px;")
            btn_copy.clicked.connect(lambda checked, k=zk: self.on_zone_copy_clicked(k))

            btn_bet = QPushButton("🎯 一键跟投")
            btn_bet.setObjectName("btn_action")
            btn_bet.setFixedHeight(28)
            btn_bet.setStyleSheet("font-size: 11px; padding: 2px 8px;")
            btn_bet.clicked.connect(lambda checked, k=zk: self.on_zone_bet_clicked(k))

            btn_r.addWidget(btn_copy, 1)
            btn_r.addWidget(btn_bet, 1)
            cv.addLayout(btn_r)

            cards_row.addWidget(card, 1)
            self._zone_cards[zk] = {
                "card": card,
                "accent": accent,
                "lbl_om_val": lbl_om_val,
                "lbl_status": lbl_status,
                "lbl_extremes": lbl_extremes,
                "lbl_avg": lbl_avg,
                "lbl_rate": lbl_rate,
                "btn_copy": btn_copy,
                "btn_bet": btn_bet,
            }

        layout.addWidget(zone_cards_box)

        tl_box = QGroupBox("📈 逐期四区命中与遗漏走势明细（时间倒序 · 最新一期置顶 · 双击行可复制该期命中区号码）")
        v_tl = QVBoxLayout(tl_box)
        v_tl.setSpacing(6)

        self.tbl_zone_timeline = QTableWidget()
        style_modern_table(self.tbl_zone_timeline, 32)
        self.tbl_zone_timeline.setColumnCount(9)
        self.tbl_zone_timeline.setHorizontalHeaderLabels([
            "期数", "开奖日期", "特码", "特码生肖", "所属分区",
            "一区(上) 01-21", "二区(下) 29-49", "三区(右) 右3列", "四区(左) 左3列"
        ])
        tl_hdr = self.tbl_zone_timeline.horizontalHeader()
        tl_hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        for col_i in range(9):
            tl_hdr.setSectionResizeMode(col_i, QHeaderView.ResizeMode.Stretch)
        self.tbl_zone_timeline.cellDoubleClicked.connect(self.on_zone_timeline_double_clicked)
        v_tl.addWidget(self.tbl_zone_timeline, 1)

        page_bar = QHBoxLayout()
        lbl_blind_note = QLabel("💡 中心号 25 不属于任何四区（中心盲区）；四角号可同时命中两个区（双区重叠）。")
        lbl_blind_note.setStyleSheet("color: #94A3B8; font-size: 12px;")
        page_bar.addWidget(lbl_blind_note)
        page_bar.addStretch()

        self.btn_zone_prev = QPushButton("◀ 上一页")
        self.btn_zone_prev.setObjectName("btn_secondary")
        self.btn_zone_prev.setFixedHeight(26)
        self.btn_zone_prev.clicked.connect(lambda: self._change_zone_page(-1))
        page_bar.addWidget(self.btn_zone_prev)

        self.lbl_zone_page = QLabel("第 1 / 1 页 (共 0 条)")
        self.lbl_zone_page.setStyleSheet("color: #CBD5E1; font-size: 12px; font-weight: bold; padding: 0 8px;")
        page_bar.addWidget(self.lbl_zone_page)

        self.btn_zone_next = QPushButton("下一页 ▶")
        self.btn_zone_next.setObjectName("btn_secondary")
        self.btn_zone_next.setFixedHeight(26)
        self.btn_zone_next.clicked.connect(lambda: self._change_zone_page(1))
        page_bar.addWidget(self.btn_zone_next)

        v_tl.addLayout(page_bar)

        # 【需求2】逐期四区命中与遗漏走势明细 旁新增「月历回测」标签，点击全尺寸显示
        self.zone_tabs = QTabWidget()
        self.zone_tabs.setObjectName("zone_tabs")
        self.zone_tabs.addTab(tl_box, "📈 逐期四区命中与遗漏走势明细")

        zone_cal_box = QGroupBox("📅 特码四区月历回测（1~12月自然月历 · 跟随顶部筛选/指定分区/追冷追热 · 逐月标明实际投注分区）")
        v_zcal = QVBoxLayout(zone_cal_box)
        v_zcal.setSpacing(6)

        zcal_ctrl = QHBoxLayout()
        zcal_ctrl.addWidget(QLabel("📆 统计年份:"))
        self.cb_zone_cal_year = QComboBox()
        self.cb_zone_cal_year.currentIndexChanged.connect(self.render_zone_monthly_calendar)
        zcal_ctrl.addWidget(self.cb_zone_cal_year)
        zcal_ctrl.addWidget(QLabel("🎯 回测模型/分区:"))
        self.cb_zone_cal_strategy = QComboBox()
        # 首项"跟随顶部"：直接读取走势明细筛选的下注区（一/二/三/四区命中），使月历回测随顶部筛选联动
        self.cb_zone_cal_strategy.addItems([
            "跟随顶部筛选(默认)",
            "追冷回补(买当前遗漏最久区)", "追热动量(买命中率最高区)", "四区全覆盖(每区均买21码)",
            "仅一区(上) 01-21", "仅二区(下) 29-49", "仅三区(右) 右3列", "仅四区(左) 左3列",
        ])
        self.cb_zone_cal_strategy.setToolTip(
            "【跟随顶部筛选】按上方「走势明细筛选」选中的分区做固定单区回测；\n"
            "其余为动态策略或指定单一分区回测。表格「回测分区」列显示实际下注的分区。"
        )
        self.cb_zone_cal_strategy.currentIndexChanged.connect(self.render_zone_monthly_calendar)
        zcal_ctrl.addStretch()
        self.lbl_zone_cal_summary = QLabel("⏳ 等待同步开奖数据后自动回测...")
        self.lbl_zone_cal_summary.setStyleSheet("color:#FBBF24;font-weight:bold;font-size:12px;")
        zcal_ctrl.addWidget(self.lbl_zone_cal_summary)
        btn_zcal_refresh = QPushButton("🔄 重新回测")
        btn_zcal_refresh.setObjectName("btn_action")
        btn_zcal_refresh.clicked.connect(self.render_zone_monthly_calendar)
        zcal_ctrl.addWidget(btn_zcal_refresh)
        v_zcal.addLayout(zcal_ctrl)

        self.tbl_zone_cal = QTableWidget()
        style_modern_table(self.tbl_zone_cal, 30)
        self.tbl_zone_cal.setColumnCount(12)
        self.tbl_zone_cal.setHorizontalHeaderLabels([
            "统计月份", "回测分区", "自然月历区间", "开奖期数", "执行期数",
            "命中期数", "断缆期数", "月命中率", "月总投入", "月总返还", "月盈亏", "月ROI"
        ])
        zh = self.tbl_zone_cal.horizontalHeader()
        zh.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        for _ci in range(12):
            zh.setSectionResizeMode(_ci, QHeaderView.ResizeMode.Stretch)
        make_table_expandable(self.tbl_zone_cal, 200)
        v_zcal.addWidget(self.tbl_zone_cal, 1)

        self.zone_tabs.addTab(zone_cal_box, "📅 四区月历回测 (1~12月)")

        # 【2026-12-18 新增】四区智能优选排序标签：按遗漏+权重+3期经验概率综合评分
        rec_box = QGroupBox("🏆 四区智能优选排序（遗漏权重 + 命中热度 + 极值 + 3期开盖概率 · 综合评分 · 可复制/一键推送）")
        v_zrec = QVBoxLayout(rec_box)
        v_zrec.setSpacing(6)

        zrec_ctrl = QHBoxLayout()
        zrec_ctrl.addWidget(QLabel("🧠 优选口径:"))
        self.lbl_zone_rec_rule = QLabel(
            "综合分 = 3期开盖概率×55% + 遗漏紧迫×20% + 命中热度×15% + 极值接近×10%"
        )
        self.lbl_zone_rec_rule.setStyleSheet("color:#94A3B8;font-size:12px;")
        zrec_ctrl.addWidget(self.lbl_zone_rec_rule)
        zrec_ctrl.addStretch()
        self.lbl_zone_rec_summary = QLabel("⏳ 等待同步开奖数据后自动排布优选序...")
        self.lbl_zone_rec_summary.setStyleSheet("color:#FBBF24;font-weight:bold;font-size:12px;")
        zrec_ctrl.addWidget(self.lbl_zone_rec_summary)
        btn_zrec_refresh = QPushButton("🔄 重新优选")
        btn_zrec_refresh.setObjectName("btn_action")
        btn_zrec_refresh.clicked.connect(self.render_zone_smart_recommend)
        zrec_ctrl.addWidget(btn_zrec_refresh)
        v_zrec.addLayout(zrec_ctrl)

        self.tbl_zone_rec = QTableWidget()
        style_modern_table(self.tbl_zone_rec, 36)
        self.tbl_zone_rec.setColumnCount(11)
        self.tbl_zone_rec.setHorizontalHeaderLabels([
            "优选排名", "分区", "推荐号码(21码)", "当前遗漏", "样本均漏", "全库极值",
            "命中率", "3期开盖概率(可穿透)", "遗漏紧迫度", "综合优选分", "快捷操作面板"
        ])
        zr_hdr = self.tbl_zone_rec.horizontalHeader()
        zr_hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        # 【2026-12-18】按内容分配列宽：窄列按表头内容自适应，号码/概率/操作列给足宽度，
        # 避免两个操作按钮被压缩成"复/一键"。左右留白由 ResizeToContents 自动收紧。
        zr_col_widths = [66, 82, 250, 74, 74, 74, 104, 128, 88, 88, 184]
        for _ci, _w in enumerate(zr_col_widths):
            zr_hdr.setSectionResizeMode(_ci, QHeaderView.ResizeMode.Interactive)
            self.tbl_zone_rec.setColumnWidth(_ci, _w)
        make_table_expandable(self.tbl_zone_rec, 200)
        self.tbl_zone_rec.cellClicked.connect(self.on_zone_rec_cell_clicked)
        v_zrec.addWidget(self.tbl_zone_rec, 1)

        self.zone_tabs.addTab(rec_box, "🏆 四区智能优选排序")
        layout.addWidget(self.zone_tabs, 1)

        return w


    def _get_zone_span_param(self):
        if not hasattr(self, 'cb_zone_span'):
            return "100"
        txt = self.cb_zone_span.currentText()
        if "全部" in txt:
            return "all"
        m = re.search(r'\d+', txt)
        return m.group(0) if m else "100"


    def _get_zone_page_size(self, total_cnt):
        ps_txt = self.cb_zone_page_size.currentText() if hasattr(self, 'cb_zone_page_size') else "50条"
        if "全部" in ps_txt:
            return max(1, total_cnt)
        m = re.search(r'\d+', ps_txt)
        return int(m.group(0)) if m else 50


    def on_zone_filter_changed(self):
        self._zone_page = 0
        self.render_zone_analytics()

    # ========== 【2026-12-18 新增】四区智能优选排序（遗漏+权重+3期开盖概率） ==========
    def render_zone_smart_recommend(self):
        """按遗漏/热度/极值/3期经验概率综合评分，排布四区优选序并展示。"""
        if not hasattr(self, "tbl_zone_rec"):
            return
        self.current_zone_rec_rows = []
        if self.raw_full_df is None or self.raw_full_df.empty:
            self.tbl_zone_rec.setRowCount(0)
            if hasattr(self, "lbl_zone_rec_summary"):
                self.lbl_zone_rec_summary.setText("暂无开奖数据，请先同步官网数据！")
            return
        span = self._get_zone_span_param()
        rows = ZoneAnalyticsEngine.smart_rank(self.raw_full_df, span=span, n=3)
        self.current_zone_rec_rows = rows

        # 透视口径说明：跟随顶部四区统计窗口
        if hasattr(self, "lbl_zone_rec_rule"):
            self.lbl_zone_rec_rule.setText(
                f"综合分 = 3期开盖概率×55% + 遗漏紧迫×20% + 命中热度×15% + 极值接近×10% "
                f"（样本窗口：{self.cb_zone_span.currentText() if hasattr(self, 'cb_zone_span') else '近100期'}）"
            )

        def fill():
            tbl = self.tbl_zone_rec
            tbl.setRowCount(0)
            if not rows:
                return
            for r in rows:
                row = tbl.rowCount()
                tbl.insertRow(row)
                accent = r["accent"]
                rank = r["rank"]
                rank_color = "#FBBF24" if rank == 1 else ("#38BDF8" if rank == 2 else ("#34D399" if rank == 3 else "#94A3B8"))
                tbl.setItem(row, 0, create_centered_item(f"#{rank}" + (" 👑" if rank == 1 else ""), rank_color, True))
                tbl.setItem(row, 1, create_centered_item(r["name"], accent, True))
                codes_str = ", ".join(str(n).zfill(2) for n in r["codes"])
                codes_item = create_centered_item(codes_str, "#E2E8F0")
                codes_item.setToolTip(f"{r['name']} 推荐 21 码：\n{codes_str}")
                tbl.setItem(row, 2, codes_item)
                cur = r["current_omission"]
                om_color = "#F87171" if cur >= 5 else ("#FBBF24" if cur >= 3 else ("#60A5FA" if cur == 0 else "#10B981"))
                tbl.setItem(row, 3, create_centered_item(f"{cur} 期", om_color, cur >= 3))
                tbl.setItem(row, 4, create_centered_item(f"{r['avg_omission']}", "#94A3B8"))
                tbl.setItem(row, 5, create_centered_item(f"{r['all_max_omission']}", "#94A3B8"))
                hr_color = "#10B981" if r["hit_rate"] >= 42.9 else "#94A3B8"
                tbl.setItem(row, 6, create_centered_item(f"{r['hit_rate']}% ({r['diff_rate']:+.1f}%)", hr_color))
                p_item = create_centered_item(f"🔍 {r['prob_pct']}%", "#FBBF24" if r["prob_pct"] >= 82 else "#38BDF8", True)
                p_item.setToolTip(f"与全站Top-5同口径：按当前遗漏分桶的历史样本统计 {r['name']} 未来3期开盖经验概率。点击查看逐期命中明细。")
                tbl.setItem(row, 7, p_item)
                tbl.setItem(row, 8, create_centered_item(f"{r['urgency']:.2f}", "#CBD5E1"))
                comp_color = "#FBBF24" if rank == 1 else ("#34D399" if r["composite"] >= 60 else "#CBD5E1")
                tbl.setItem(row, 9, create_centered_item(f"{r['composite']:.1f}", comp_color, True))

                op_w = QWidget()
                op_h = QHBoxLayout(op_w)
                op_h.setContentsMargins(5, 3, 5, 3)
                op_h.setSpacing(8)
                btn_cp = QPushButton("📋 复制")
                btn_cp.setObjectName("btn_secondary")
                btn_cp.setFixedHeight(28)
                btn_cp.setMinimumWidth(66)
                btn_cp.setStyleSheet("font-size:11px;padding:2px 6px;")
                btn_cp.clicked.connect(lambda checked, rr=row: self.on_zone_rec_copy_clicked(rr))
                btn_bet = QPushButton("🎯 一键推送")
                btn_bet.setObjectName("btn_action")
                btn_bet.setFixedHeight(28)
                btn_bet.setMinimumWidth(96)
                btn_bet.setStyleSheet("font-size:11px;padding:2px 6px;")
                btn_bet.clicked.connect(lambda checked, rr=row: self.on_zone_rec_bet_clicked(rr))
                op_h.addWidget(btn_cp, 0)
                op_h.addWidget(btn_bet, 1)
                tbl.setCellWidget(row, 10, op_w)

        fast_fill_table(self.tbl_zone_rec, fill)

        if hasattr(self, "lbl_zone_rec_summary") and rows:
            top = rows[0]
            summary = "  |  ".join(
                f"#{x['rank']} {x['name']}({x['prob_pct']}%·{x['composite']:.1f}分)" for x in rows
            )
            self.lbl_zone_rec_summary.setText(
                f"🏆 样本 {top['sample_n']} 期优选序 ➔ {summary} ｜ 榜首【{top['name']}】：{top['reason']}"
            )
        elif hasattr(self, "lbl_zone_rec_summary"):
            self.lbl_zone_rec_summary.setText("当前样本不足，无法计算3期经验概率。")

    def on_zone_rec_cell_clicked(self, row, col):
        if col != 7:
            return
        rows = getattr(self, "current_zone_rec_rows", [])
        if row >= len(rows):
            return
        r = rows[row]
        # 穿透：显示该区逐期开盖命中明细（与全站统一口径一致）
        try:
            chrono = AnalyticsEngine.ensure_chrono(self.raw_full_df)
            seq = [to_int(rr.get("特码", 0), 0) for _, rr in chrono.iterrows()]
            nums = set(r["nums"])
            recent = []
            for i in range(len(seq) - 1, max(-1, len(seq) - 30), -1):
                hit = seq[i] in nums
                recent.append(f"{seq[i]:02d}{'✔中' if hit else '漏'}")
            detail = (
                f"【{r['name']}】近 30 期开盖实况（最新在前）\n"
                + "  ".join(recent)
                + f"\n\n3期开盖经验概率：{r['prob_pct']}%（按当前遗漏 {r['current_omission']} 期分桶的历史样本）"
                + f"\n样本命中率：{r['hit_rate']}% · 均漏 {r['avg_omission']} · 全库极值 {r['all_max_omission']}"
                + f"\n综合优选分：{r['composite']:.1f} ｜ {r['reason']}"
            )
            QMessageBox.information(self, f"{r['name']} 3期开盖概率穿透", detail)
        except Exception:
            pass

    def on_zone_rec_copy_clicked(self, row):
        rows = getattr(self, "current_zone_rec_rows", [])
        if row >= len(rows):
            return
        r = rows[row]
        codes_str = ", ".join(str(n).zfill(2) for n in r["codes"])
        btn = self.tbl_zone_rec.cellWidget(row, 10)
        btn_copy = btn.findChildren(QPushButton)[0] if btn else None
        self.copy_codes_to_clipboard(codes_str, btn_copy)

    def on_zone_rec_bet_clicked(self, row):
        """一键推送：设为焦点→同步预测→复制号码→走统一快捷投注对话框（真实执行，写入实战看板）。"""
        rows = getattr(self, "current_zone_rec_rows", [])
        if row >= len(rows):
            return
        r = rows[row]
        if self.raw_full_df is None or self.raw_full_df.empty:
            QMessageBox.information(self, "提示", "当前暂无开奖数据，请先同步官网数据。")
            return
        target_codes = list(r["codes"])
        # 勾稽：设焦点模型（号码口径）+ 同步预测展示 + 复制号码
        pseudo_model = {"name": f"四区优选:{r['name']}", "short": r["name"], "cat": "zone"}
        try:
            self.set_focus_model(pseudo_model)
            self._sync_prediction_from_model(pseudo_model, target_codes)
        except Exception:
            pass
        self.copy_codes_to_clipboard(", ".join(str(n).zfill(2) for n in target_codes))
        self.popup_quick_bet_dialog("四区智能优选", [r["name"]], target_codes, source_tag="四区优选")

    # ========== 【需求2】特码四区月历回测（自然月1~12月真实盈亏） ==========
    def _ensure_zone_cal_years(self):
        """根据历史开奖数据填充月历回测年份下拉（保留用户选择）"""
        if not hasattr(self, "cb_zone_cal_year"):
            return
        years = set()
        if self.raw_full_df is not None and not self.raw_full_df.empty:
            try:
                for d in self.raw_full_df["开奖时间"].tolist():
                    y, _mo, _d, _s = parse_year_month(d)
                    if y:
                        years.add(y)
            except Exception:
                pass
        if not years:
            years = {datetime.now().year}
        cur = self.cb_zone_cal_year.currentData()
        self.cb_zone_cal_year.blockSignals(True)
        self.cb_zone_cal_year.clear()
        for y in sorted(years, reverse=True):
            self.cb_zone_cal_year.addItem(f"{y} 年", y)
        if cur in years:
            idx = self.cb_zone_cal_year.findData(cur)
            if idx >= 0:
                self.cb_zone_cal_year.setCurrentIndex(idx)
        self.cb_zone_cal_year.blockSignals(False)

    def render_zone_monthly_calendar(self):
        """按自然月1~12月对四区策略做 Walk-Forward 回测，统计真实盈亏/ROI。"""
        if not hasattr(self, "tbl_zone_cal"):
            return
        self._ensure_zone_cal_years()
        target_y = self.cb_zone_cal_year.currentData() or datetime.now().year
        # ===== 解析回测目标分区：跟随顶部走势筛选 / 指定分区 / 动态策略 =====
        strategy = self.cb_zone_cal_strategy.currentText() if hasattr(self, "cb_zone_cal_strategy") else "跟随顶部筛选(默认)"
        odds = self.get_odds()
        zone_keys = ["top", "bottom", "right", "left"]
        filter_zone_map = {
            "一区(上)命中": "top", "二区(下)命中": "bottom",
            "三区(右)命中": "right", "四区(左)命中": "left",
        }
        fixed_zone = None            # 固定单一下注分区 key
        dyn_mode = "chase_cold"      # 动态模式：chase_cold / chase_hot / full
        target_desc = ""
        if "跟随顶部" in strategy:
            ftxt = self.cb_zone_filter.currentText() if hasattr(self, "cb_zone_filter") else "全部记录"
            fixed_zone = filter_zone_map.get(ftxt)
            if fixed_zone:
                target_desc = f"跟随顶部筛选 → {ZONE_MAP[fixed_zone]['name']} 固定21码"
            else:
                target_desc = f"跟随顶部筛选[{ftxt}] → 动态追冷轮动"
        elif "仅一区" in strategy:
            fixed_zone = "top"; target_desc = "一区(上) 固定21码"
        elif "仅二区" in strategy:
            fixed_zone = "bottom"; target_desc = "二区(下) 固定21码"
        elif "仅三区" in strategy:
            fixed_zone = "right"; target_desc = "三区(右) 固定21码"
        elif "仅四区" in strategy:
            fixed_zone = "left"; target_desc = "四区(左) 固定21码"
        elif "全覆盖" in strategy:
            dyn_mode = "full"; target_desc = "四区全覆盖(每区均买21码)"
        elif "追热" in strategy:
            dyn_mode = "chase_hot"; target_desc = "动态追热动量(买命中率最高区)"
        else:
            dyn_mode = "chase_cold"; target_desc = "动态追冷回补(买当前遗漏最久区)"

        # 按日期正序整理 (年, 月, 特码)——直接解析开奖日期并排序，稳健且不依赖复杂 pandas 操作
        seq = []
        if self.raw_full_df is not None and not self.raw_full_df.empty:
            try:
                for _, row in self.raw_full_df.iterrows():
                    y, mo, d, dstr = parse_year_month(row.get("开奖时间", ""))
                    sp = to_int(row.get("特码", 0), 0)
                    if y and 1 <= sp <= 49:
                        seq.append((y, mo, d, sp))
                seq.sort(key=lambda x: (x[0], x[1], x[2]))
                seq = [(y, mo, sp) for (y, mo, d, sp) in seq]
            except Exception:
                seq = []

        month_stat = {m: {"draw": 0, "exec": 0, "hit": 0, "bust": 0, "cost": 0, "payout": 0, "zone_cnt": {}}
                      for m in range(1, 13)}
        zone_om = {k: 0 for k in zone_keys}
        zone_hist_hits = {k: 0 for k in zone_keys}
        seen = 0

        for (y, mo, sp) in seq:
            # Walk-Forward 关键：先用「截至上一期」的历史状态选区并下注，
            # 再用本期开奖结果判断命中和更新历史，杜绝"看到答案再下注"的信息泄漏。
            if seen >= 6 and y == target_y:   # 预热 6 期后参与选区；只统计目标年
                month_stat[mo]["draw"] += 1
                if fixed_zone:
                    targets = [fixed_zone]
                elif dyn_mode == "full":
                    targets = list(zone_keys)
                elif dyn_mode == "chase_hot":
                    targets = [max(zone_keys, key=lambda k: zone_hist_hits[k])]
                else:
                    targets = [max(zone_keys, key=lambda k: zone_om[k])]

                # 记录本月实际下注的分区分布（供表格「回测分区」列区分到底买的是哪几个区）
                zc = month_stat[mo]["zone_cnt"]
                for tk in targets:
                    zc[tk] = zc.get(tk, 0) + 1

                chosen = set()
                for k in targets:
                    chosen |= ZONE_MAP[k]["nums"]
                unit = 10
                cost = len(chosen) * unit
                is_hit = sp in chosen
                payout = odds * unit if is_hit else 0

                st = month_stat[mo]
                st["exec"] += 1
                st["cost"] += cost
                st["payout"] += payout
                if is_hit:
                    st["hit"] += 1
                else:
                    st["bust"] += 1
            elif y == target_y:
                # 预热期只记开奖期数，不参与下注
                month_stat[mo]["draw"] += 1

            # 本期开奖后更新历史状态，供下一期选区使用（追冷=遗漏，追热=累计命中）
            hit_keys = set(ZoneAnalyticsEngine.get_hit_zone_keys(sp))
            for k in zone_keys:
                if k in hit_keys:
                    zone_om[k] = 0
                    zone_hist_hits[k] += 1
                else:
                    zone_om[k] += 1
            seen += 1

        def zone_cell_text(st):
            """根据本月实际下注分区分布生成「回测分区」列文本与颜色。"""
            if fixed_zone:
                return ZONE_MAP[fixed_zone]["name"], ZONE_MAP[fixed_zone]["accent"]
            zc = st.get("zone_cnt", {})
            if not zc:
                return "-", "#64748B"
            used = sorted([k for k, v in zc.items() if v > 0], key=lambda k: -zc[k])
            names = [ZONE_MAP[k]["name"] for k in used]
            if dyn_mode == "full" or len(used) >= 4:
                return "四区全覆盖", "#A78BFA"
            prefix = {"chase_hot": "追热·", "chase_cold": "追冷·"}.get(dyn_mode, "")
            if len(used) == 1:
                return prefix + names[0], ZONE_MAP[used[0]]["accent"]
            return prefix + "/".join(names[:2]) + ("等" if len(used) > 2 else ""), ZONE_MAP[used[0]]["accent"]

        tbl = self.tbl_zone_cal
        tbl.setRowCount(0)
        tot_exec = tot_hit = tot_bust = tot_cost = tot_payout = 0
        for mo in range(1, 13):
            st = month_stat[mo]
            if st["exec"] == 0 and st["draw"] == 0:
                continue
            r = tbl.rowCount()
            tbl.insertRow(r)
            tbl.setItem(r, 0, create_centered_item(f"{target_y}年 {mo:02d}月", "#38BDF8", True))
            ztxt, zcol = zone_cell_text(st)
            tbl.setItem(r, 1, create_centered_item(ztxt, zcol, True))
            tbl.setItem(r, 2, create_centered_item(f"{mo:02d}/01 ~ {mo:02d}/末"))
            tbl.setItem(r, 3, create_centered_item(f"{st['draw']} 期"))
            if st["exec"] == 0:
                for c in range(4, 12):
                    tbl.setItem(r, c, create_centered_item("-", "#64748B"))
                continue
            wr = st["hit"] / st["exec"] * 100.0
            pnl = st["payout"] - st["cost"]
            roi = (pnl / st["cost"] * 100.0) if st["cost"] else 0.0
            col = "#10B981" if pnl > 0 else ("#F87171" if pnl < 0 else "#94A3B8")
            tot_exec += st["exec"]; tot_hit += st["hit"]; tot_bust += st["bust"]
            tot_cost += st["cost"]; tot_payout += st["payout"]
            tbl.setItem(r, 4, create_centered_item(f"{st['exec']} 期"))
            tbl.setItem(r, 5, create_centered_item(f"{st['hit']} 期", "#34D399", True))
            tbl.setItem(r, 6, create_centered_item(f"{st['bust']} 期", "#F87171"))
            tbl.setItem(r, 7, create_centered_item(f"{wr:.1f}%", "#10B981" if wr >= 42 else "#FBBF24", True))
            tbl.setItem(r, 8, create_centered_item(f"{st['cost']:,}"))
            tbl.setItem(r, 9, create_centered_item(f"{st['payout']:,}"))
            tbl.setItem(r, 10, create_centered_item(f"{pnl:+,}", col, True))
            tbl.setItem(r, 11, create_centered_item(f"{roi:+.1f}%", col, True))

        # ===== 年度汇总行：月历最后一行 =====
        sr = tbl.rowCount()
        tbl.insertRow(sr)
        sum_bg = "#182438"
        tot_pnl = tot_payout - tot_cost
        tot_roi = (tot_pnl / tot_cost * 100.0) if tot_cost else 0.0
        tot_wr = (tot_hit / tot_exec * 100.0) if tot_exec else 0.0
        tot_draw = sum(st["draw"] for st in month_stat.values())
        tot_pc = "#10B981" if tot_pnl > 0 else ("#F87171" if tot_pnl < 0 else "#94A3B8")
        sum_items = [
            create_centered_item(f"📊 {target_y}年度汇总", "#FBBF24", True, sum_bg),
            create_centered_item(target_desc[:12], "#FBBF24", True, sum_bg),
            create_centered_item("01/01 ~ 12/31", "#FBBF24", True, sum_bg),
            create_centered_item(f"{tot_draw} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_exec} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_hit} 期", "#34D399", True, sum_bg),
            create_centered_item(f"{tot_bust} 期", "#F87171", True, sum_bg),
            create_centered_item(f"{tot_wr:.1f}%", "#10B981" if tot_wr >= 42 else "#FBBF24", True, sum_bg),
            create_centered_item(f"{tot_cost:,}", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_payout:,}", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_pnl:+,}", tot_pc, True, sum_bg),
            create_centered_item(f"{tot_roi:+.1f}%", tot_pc, True, sum_bg),
        ]
        for c_i, it in enumerate(sum_items):
            tbl.setItem(sr, c_i, it)

        if hasattr(self, "lbl_zone_cal_summary"):
            self.lbl_zone_cal_summary.setText(
                f"📌 {target_y}年 · {target_desc} · 全年 {tot_exec} 期 | 命中 {tot_hit} ({tot_wr:.1f}%) | "
                f"投入 {tot_cost:,} / 返还 {tot_payout:,} / 净利 {tot_pnl:+,} 元 (ROI {tot_roi:+.1f}%)")

    def _change_zone_page(self, delta):
        self._zone_page = max(0, self._zone_page + delta)
        self._render_zone_timeline_page()


    def _reset_zone_cards_empty(self):
        if not hasattr(self, '_zone_cards') or not self._zone_cards:
            return
        for z_def in ZONE_DEFS:
            zk = z_def["key"]
            c = self._zone_cards.get(zk)
            if not c:
                continue
            c["card"].setStyleSheet(
                f"QFrame {{ background-color: #0F1622; border: 2px solid {c['accent']}; border-radius: 10px; }}"
            )
            c["lbl_om_val"].setText("--")
            c["lbl_om_val"].setStyleSheet(f"color: {c['accent']}; font-size: 20px; font-weight: 900; border: none; background: transparent;")
            c["lbl_status"].setText("暂无数据")
            c["lbl_status"].setStyleSheet("background-color: #1E293B; color: #94A3B8; font-size: 12px; font-weight: bold; padding: 2px 8px; border-radius: 6px; border: none;")
            c["lbl_extremes"].setText("最大 -- / 极值 --")
            c["lbl_avg"].setText("均漏 --")
            c["lbl_rate"].setText("-- 次 · --%")
            c["btn_bet"].setText("🎯 一键跟投")
            c["btn_bet"].setObjectName("btn_action")
            c["btn_bet"].style().unpolish(c["btn_bet"])
            c["btn_bet"].style().polish(c["btn_bet"])
        if hasattr(self, 'lbl_zone_insight'):
            self.lbl_zone_insight.setText("暂无历史开奖数据，请点击顶部【同步官网最新数据】或【导入文件】即可自动分析特码四区遗漏走势。")
        if hasattr(self, 'lbl_zone_page'):
            self.lbl_zone_page.setText("第 1 / 1 页 (共 0 条)")
        if hasattr(self, 'btn_zone_prev'):
            self.btn_zone_prev.setEnabled(False)
        if hasattr(self, 'btn_zone_next'):
            self.btn_zone_next.setEnabled(False)


    def render_zone_analytics(self):
        if not hasattr(self, '_zone_cards') or not self._zone_cards:
            return

        cur_odds = self.get_current_odds()
        be_3 = AnalyticsEngine.calc_breakeven_3_rate(21, cur_odds)
        p3_theory = 1.0 - ((1.0 - 21.0 / 49.0) ** 3)
        if hasattr(self, 'lbl_zone_odds_badge'):
            self.lbl_zone_odds_badge.setText(
                f"21码/区 · 赔率 1:{cur_odds} | 3期理论胜率 {p3_theory:.1%} vs 平衡门槛 {be_3:.1%}"
            )

        if self.raw_full_df is None or self.raw_full_df.empty:
            self._zone_data_cache = None
            self._zone_filtered_timeline = []
            if hasattr(self, 'tbl_zone_timeline'):
                self.tbl_zone_timeline.setRowCount(0)
            self._reset_zone_cards_empty()
            try:
                self.render_zone_smart_recommend()
            except Exception:
                pass
            return

        span_param = self._get_zone_span_param()
        zone_data = ZoneAnalyticsEngine.analyze(self.raw_full_df, span=span_param)
        self._zone_data_cache = zone_data

        if hasattr(self, 'lbl_zone_insight'):
            self.lbl_zone_insight.setText(f"🧠 {zone_data['insight']}")

        src = "am" if "澳门" in self.cb_source.currentText() else "hk"

        if not zone_data["zone_stats"]:
            self._reset_zone_cards_empty()
        else:
            for zs in zone_data["zone_stats"]:
                zk = zs["key"]
                c = self._zone_cards.get(zk)
                if not c:
                    continue
                cur_om = zs["current_omission"]
                om_color = "#F87171" if cur_om >= 5 else ("#FBBF24" if cur_om >= 3 else ("#60A5FA" if cur_om == 0 else "#10B981"))
                # 【2026-12-18】整个外框统一为该区自身颜色（红/蓝/绿/黄）；高遗漏用加粗边框强调，不再改色
                border_w = 3 if cur_om >= 5 else (2 if cur_om >= 3 else 2)

                c["card"].setStyleSheet(
                    f"QFrame {{ background-color: #0F1622; border: {border_w}px solid {zs['accent']}; border-radius: 10px; }}"
                )
                c["lbl_om_val"].setText(f"{cur_om} 期")
                c["lbl_om_val"].setStyleSheet(f"color: {om_color}; font-size: 20px; font-weight: 900; border: none; background: transparent;")

                c["lbl_status"].setText(zs["status_txt"])
                c["lbl_status"].setStyleSheet(
                    f"background-color: {zs['status_bg']}; color: {zs['status_fg']}; font-size: 11px; "
                    f"font-weight: bold; padding: 2px 8px; border-radius: 6px; border: none;"
                )
                c["lbl_extremes"].setText(f"最大 {zs['sample_max_omission']}期 / 极值 {zs['all_max_omission']}期")
                c["lbl_avg"].setText(f"样本均漏 {zs['avg_omission']} 期")
                c["lbl_rate"].setText(f"{zs['hit_count']}次 · {zs['hit_rate']}% ({zs['diff_rate']:+.1f}%)")

                is_active = LottoDatabase.is_target_active(src, "特码四区", zs["name"])
                if is_active:
                    c["btn_bet"].setText("✔ 已跟投")
                    c["btn_bet"].setObjectName("btn_secondary")
                else:
                    c["btn_bet"].setText("🎯 一键跟投")
                    c["btn_bet"].setObjectName("btn_action")
                c["btn_bet"].style().unpolish(c["btn_bet"])
                c["btn_bet"].style().polish(c["btn_bet"])

        raw_tl = zone_data.get("timeline", [])
        f_txt = self.cb_zone_filter.currentText() if hasattr(self, 'cb_zone_filter') else "全部记录"
        if f_txt == "双区重叠":
            self._zone_filtered_timeline = [t for t in raw_tl if len(t["hit_keys"]) >= 2]
        elif f_txt == "中心盲区(25)":
            self._zone_filtered_timeline = [t for t in raw_tl if t["sp_num"] == 25]
        elif f_txt == "一区(上)命中":
            self._zone_filtered_timeline = [t for t in raw_tl if "top" in t["hit_keys"]]
        elif f_txt == "二区(下)命中":
            self._zone_filtered_timeline = [t for t in raw_tl if "bottom" in t["hit_keys"]]
        elif f_txt == "三区(右)命中":
            self._zone_filtered_timeline = [t for t in raw_tl if "right" in t["hit_keys"]]
        elif f_txt == "四区(左)命中":
            self._zone_filtered_timeline = [t for t in raw_tl if "left" in t["hit_keys"]]
        else:
            self._zone_filtered_timeline = raw_tl

        self._render_zone_timeline_page()
        # 【勾稽】四区数据刷新时同步刷新月历回测标签 + 智能优选排序标签
        try:
            self.render_zone_monthly_calendar()
        except Exception:
            pass
        try:
            self.render_zone_smart_recommend()
        except Exception:
            pass


    def _render_zone_timeline_page(self):
        if not hasattr(self, 'tbl_zone_timeline'):
            return
        tl = self._zone_filtered_timeline
        total_cnt = len(tl)
        page_size = self._get_zone_page_size(total_cnt)

        max_page = max(0, (total_cnt - 1) // page_size) if total_cnt > 0 else 0
        self._zone_page = min(self._zone_page, max_page)
        slice_tl = tl[self._zone_page * page_size : (self._zone_page + 1) * page_size]

        def fill_tl():
            self.tbl_zone_timeline.setRowCount(0)
            for t in slice_tl:
                r = self.tbl_zone_timeline.rowCount()
                self.tbl_zone_timeline.insertRow(r)
                sp = t["sp_num"]
                hit_set = set(t["hit_keys"])
                oms = t["omissions"]

                self.tbl_zone_timeline.setItem(r, 0, create_centered_item(t["period_display"], "#93C5FD", True))
                self.tbl_zone_timeline.setItem(r, 1, create_centered_item(t["draw_date"] or "-", "#94A3B8"))
                self.tbl_zone_timeline.setItem(r, 2, create_centered_item(str(sp).zfill(2), LottoAttrClassifier.get_color_hex(sp), True))
                self.tbl_zone_timeline.setItem(r, 3, create_centered_item(t["sp_zod"] or "-", "#E2E8F0"))

                lbl_col = "#F472B6" if sp == 25 else ("#38BDF8" if len(hit_set) >= 2 else "#CBD5E1")
                self.tbl_zone_timeline.setItem(r, 4, create_centered_item(t["zone_label"], lbl_col, True))

                for z_col_idx, zk in enumerate(["top", "bottom", "right", "left"], start=5):
                    if zk in hit_set:
                        cell_item = create_centered_item("✔ 中", "#34D399", True)
                        cell_item.setBackground(QColor("#0B2920"))
                    else:
                        om_val = oms[zk]
                        om_col = "#F87171" if om_val >= 5 else ("#FBBF24" if om_val >= 3 else "#94A3B8")
                        cell_item = create_centered_item(f"漏 {om_val}", om_col, om_val >= 3)
                    self.tbl_zone_timeline.setItem(r, z_col_idx, cell_item)

        fast_fill_table(self.tbl_zone_timeline, fill_tl)
        self.tbl_zone_timeline.scrollToTop()

        if hasattr(self, 'lbl_zone_page'):
            self.lbl_zone_page.setText(f"第 {self._zone_page + 1} / {max_page + 1} 页 (共 {total_cnt} 条)")
        if hasattr(self, 'btn_zone_prev'):
            self.btn_zone_prev.setEnabled(self._zone_page > 0)
        if hasattr(self, 'btn_zone_next'):
            self.btn_zone_next.setEnabled(self._zone_page < max_page)


    def on_zone_timeline_double_clicked(self, row, col):
        tl = self._zone_filtered_timeline
        if not tl:
            return
        page_size = self._get_zone_page_size(len(tl))
        abs_idx = self._zone_page * page_size + row
        if abs_idx < 0 or abs_idx >= len(tl):
            return
        t = tl[abs_idx]
        if not t["hit_keys"]:
            self.lbl_status.setText(f"● 第 {t['period_display']} 特码为 25（中心盲区），不属于任何四区。")
            return
        codes = sorted({n for zk in t["hit_keys"] for n in ZONE_MAP[zk]["nums"]})
        codes_str = ", ".join(str(n).zfill(2) for n in codes)
        self.copy_codes_to_clipboard(codes_str)
        self.lbl_status.setText(f"● 已复制第 {t['period_display']} 命中区【{t['zone_label']}】共 {len(codes)} 个号码至剪贴板！")


    def on_zone_copy_clicked(self, zone_key):
        z_def = ZONE_MAP.get(zone_key)
        if not z_def:
            return
        codes_str = ", ".join(str(n).zfill(2) for n in sorted(z_def["nums"]))
        btn = self._zone_cards.get(zone_key, {}).get("btn_copy")
        self.copy_codes_to_clipboard(codes_str, btn)


    def on_zone_bet_clicked(self, zone_key):
        z_def = ZONE_MAP.get(zone_key)
        if not z_def:
            return
        if self.raw_full_df is None or self.raw_full_df.empty:
            QMessageBox.information(self, "提示", "当前暂无开奖数据，请先同步官网数据或导入文件后再生成投注计划。")
            return
        target_codes = sorted(list(z_def["nums"]))
        self.popup_quick_bet_dialog("特码四区", [z_def["name"]], target_codes)


    def _get_rec_reference_span(self):
        total_n = len(self.raw_full_df) if self.raw_full_df is not None and not self.raw_full_df.empty else 90
        if not hasattr(self, 'cb_rec_period'):
            return min(90, max(1, total_n))
        txt = self.cb_rec_period.currentText()
        m = re.search(r'\d+', txt)
        if m:
            return min(int(m.group(0)), max(1, total_n))
        return max(1, total_n)


    def on_rec_table_cell_clicked(self, row, col):
        if hasattr(self, 'current_rec_metrics') and row < len(self.current_rec_metrics):
            if col == 7:
                item_data = self.current_rec_metrics[row]
                full_span = max(1, len(self.raw_full_df))
                # 70模型基准行走模型穿透；维度行走原多维明细，保证勾稽一致
                if item_data.get("raw_type") == "__model__" and item_data.get("_model_row"):
                    dlg = ModelCodesDetailDialog(
                        self, model=item_data["_model_row"],
                        full_df=self.raw_full_df, span_limit=full_span
                    )
                else:
                    dlg = MultiDimDetailDialog(self, item_data=item_data, full_df=self.raw_full_df, span_limit=full_span)
                dlg.exec()


    def on_rec_all_table_cell_clicked(self, row, col):
        # 【需求3】全站70模型表：第8列"开出概率(可穿透)"穿透到模型命中明细
        if col == 8 and hasattr(self, 'current_allmodel_ref_rows') and row < len(self.current_allmodel_ref_rows):
            model_row = self.current_allmodel_ref_rows[row]
            span_val = self._get_rec_reference_span()
            dlg = ModelCodesDetailDialog(self, model=model_row, full_df=self.raw_full_df, span_limit=span_val)
            dlg.exec()
            return
        # 兼容旧口径：33项多维形态的历史命中率穿透
        if hasattr(self, 'current_all_rec_metrics') and row < len(self.current_all_rec_metrics):
            if col == 7:
                item_data = self.current_all_rec_metrics[row]
                span_val = self._get_rec_reference_span()
                dlg = MultiDimDetailDialog(self, item_data=item_data, full_df=self.raw_full_df, span_limit=span_val)
                dlg.exec()


    def create_live_battle_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)

        report_ctrl = QHBoxLayout()
        report_ctrl.addWidget(QLabel("📅 实盘战报周期筛选:"))
        self.cb_live_report_span = QComboBox()
        self.cb_live_report_span.addItems([
            "近单周 (7天)", "近单月 (30天)", "近季度 (90天)",
            "近半年度 (180天)", "近年度 (365天)", "全周期汇总"
        ])
        self.cb_live_report_span.setCurrentText("全周期汇总")
        self.cb_live_report_span.currentIndexChanged.connect(self.render_live_battle_board)
        report_ctrl.addWidget(self.cb_live_report_span)

        report_ctrl.addStretch()
        self.lbl_bayesian_live_badge = QLabel("贝叶斯盘口态势: 识别中...")
        self.lbl_bayesian_live_badge.setStyleSheet("background-color: #132238; padding: 6px 14px; border-radius: 6px; font-weight: bold; color: #38BDF8; border: 1px solid #1E3A8A;")
        report_ctrl.addWidget(self.lbl_bayesian_live_badge)

        self.btn_live_pending_detail = QPushButton("📋 挂单明细 (在投详情)")
        self.btn_live_pending_detail.clicked.connect(self.open_live_pending_detail_dialog)
        report_ctrl.addWidget(self.btn_live_pending_detail)

        self.btn_view_archive = QPushButton("📜 实盘历史档案")
        self.btn_view_archive.setObjectName("btn_secondary")
        self.btn_view_archive.clicked.connect(self.open_live_archive_dialog)
        report_ctrl.addWidget(self.btn_view_archive)

        btn_check_draw = QPushButton("🔍 触发自动对账验奖")
        btn_check_draw.setObjectName("btn_action")
        btn_check_draw.clicked.connect(self.auto_verify_live_bets)
        report_ctrl.addWidget(btn_check_draw)
        layout.addLayout(report_ctrl)

        kpi_row = QHBoxLayout()
        kpi_row.setSpacing(10)
        c1, self.lbl_live_cost = self._build_kpi_card("实盘累计投入", "0 元", "#94A3B8")
        c2, self.lbl_live_win = self._build_kpi_card("累计奖金返还", "0 元", "#FBBF24")
        c3, self.lbl_live_pnl = self._build_kpi_card("实盘纯净盈亏", "+0 元", "#10B981")
        c4, self.lbl_live_roi = self._build_kpi_card("实盘回报率 (ROI)", "0.0%", "#3B82F6")
        c5, self.lbl_live_winrate = self._build_kpi_card("计划胜出率", "0.0%", "#38BDF8")
        c6, self.lbl_live_busts = self._build_kpi_card("断缆止损轮次", "0 轮", "#F87171")
        for card in [c1, c2, c3, c4, c5, c6]:
            kpi_row.addWidget(card)
        layout.addLayout(kpi_row)

        eval_box = QGroupBox("🏆 所投方案综合评测分析 (按策略维度独立核算 · 与实盘单据严格勾稽)")
        v_eval = QVBoxLayout(eval_box)
        self.tbl_plan_eval = QTableWidget()
        style_modern_table(self.tbl_plan_eval, 32)
        self.tbl_plan_eval.setColumnCount(7)
        self.tbl_plan_eval.setHorizontalHeaderLabels([
            "方案策略维度", "执行轮次 (已投期数)", "胜出轮次", "胜出胜率", "总投入本金", "净贡献收益", "方案综合评测评级"
        ])
        eval_hdr = self.tbl_plan_eval.horizontalHeader()
        eval_hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        eval_hdr.setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        for c_i in [1, 2, 3, 4, 5, 6]:
            eval_hdr.setSectionResizeMode(c_i, QHeaderView.ResizeMode.ResizeToContents)
        make_table_expandable(self.tbl_plan_eval, 138)
        v_eval.addWidget(self.tbl_plan_eval)
        layout.addWidget(eval_box)

        self.lbl_next_bet_prompt = QLabel("当前暂无进行中的追号计划。")
        self.lbl_next_bet_prompt.setStyleSheet("background-color: #161F2E; color: #FBBF24; padding: 10px 14px; border-radius: 8px; border: 1px solid #263349; font-weight: bold; font-size: 12px;")
        layout.addWidget(self.lbl_next_bet_prompt)

        table_box = QGroupBox("实盘单据跟踪明细列表 (进行中任务 · 中奖/断缆后确认消除)")
        v_tbl = QVBoxLayout(table_box)
        self.tbl_live_bets = QTableWidget()
        style_modern_table(self.tbl_live_bets, 38)
        self.tbl_live_bets.setColumnCount(11)
        self.tbl_live_bets.setHorizontalHeaderLabels([
            "单号", "建立时间", "方案目标", "追号进度", "当前期号", "当期单码", "已投成本", "累计返还", "任务状态", "跟投操作", "计划管理"
        ])
        live_hdr = self.tbl_live_bets.horizontalHeader()
        live_hdr.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        for col_idx in [0, 1, 3, 4, 5, 6, 7, 8, 9]:
            live_hdr.setSectionResizeMode(col_idx, QHeaderView.ResizeMode.ResizeToContents)
        live_hdr.setSectionResizeMode(2, QHeaderView.ResizeMode.Stretch)
        live_hdr.setSectionResizeMode(10, QHeaderView.ResizeMode.Fixed)
        self.tbl_live_bets.setColumnWidth(10, 92)
        v_tbl.addWidget(self.tbl_live_bets)
        layout.addWidget(table_box, 1)

        return w


    def open_live_pending_detail_dialog(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        cur_odds = self.get_current_odds()
        latest_date = self.raw_full_df.iloc[0].get("开奖时间", "") if not self.raw_full_df.empty else ""
        dlg = LivePendingDetailDialog(self, lottery_type=src, current_odds=cur_odds, latest_date=latest_date)
        dlg.exec()


    def open_live_archive_dialog(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        dlg = LiveBetHistoryDialog(self, src)
        dlg.exec()
        self.render_live_battle_board()
        self.render_zone_analytics()
        self.trigger_background_analytics()


    def create_backtest_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        layout.setContentsMargins(8, 6, 8, 6)
        layout.setSpacing(6)

        smart_pick_box = QGroupBox("🧠 AI 智能推荐分析 (四模型交叉优选 · 最小追号周期与置信度评估)")
        h_smart = QHBoxLayout(smart_pick_box)
        h_smart.setContentsMargins(12, 4, 12, 4)

        v_smart_info = QVBoxLayout()
        v_smart_info.setSpacing(2)
        self.lbl_bt_smart_title = QLabel("🎯 综合优选组合: 等待数据加载...")
        self.lbl_bt_smart_title.setStyleSheet(UITypography.title())
        v_smart_info.addWidget(self.lbl_bt_smart_title)

        self.lbl_bt_smart_params = QLabel("● 置信度与可选性参数: 暂无数据")
        self.lbl_bt_smart_params.setStyleSheet("font-size: 12px; color: #94A3B8;")
        v_smart_info.addWidget(self.lbl_bt_smart_params)
        h_smart.addLayout(v_smart_info, 1)

        self.lbl_bt_smart_conf = QLabel("置信度: --")
        self.lbl_bt_smart_conf.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.lbl_bt_smart_conf.setStyleSheet("background-color: #0D3B2E; color: #34D399; font-weight: bold; padding: 4px 12px; border-radius: 7px; border: 1px solid #10B981;")
        h_smart.addWidget(self.lbl_bt_smart_conf)

        smart_btn_style = "font-size: 12px; padding: 4px 10px;"
        self.btn_bt_smart_history = QPushButton("📊 历史回测")
        self.btn_bt_smart_history.setObjectName("btn_secondary")
        self.btn_bt_smart_history.setMinimumWidth(96)
        self.btn_bt_smart_history.setFixedHeight(30)
        self.btn_bt_smart_history.setStyleSheet(smart_btn_style)
        self.btn_bt_smart_history.setEnabled(False)
        self.btn_bt_smart_history.setToolTip("查看 AI 智能交叉优选在历史每轮动态选型与追号的实际回测报告、逐轮明细与月历统计")
        h_smart.addWidget(self.btn_bt_smart_history)

        self.btn_bt_smart_calendar = QPushButton("📅 月历回测")
        self.btn_bt_smart_calendar.setObjectName("btn_secondary")
        self.btn_bt_smart_calendar.setMinimumWidth(96)
        self.btn_bt_smart_calendar.setFixedHeight(30)
        self.btn_bt_smart_calendar.setStyleSheet(smart_btn_style)
        self.btn_bt_smart_calendar.setEnabled(False)
        self.btn_bt_smart_calendar.setToolTip("按自然月 1号~31日 统计全年 12 个月的 AI 智能交叉优选实际盈亏")
        h_smart.addWidget(self.btn_bt_smart_calendar)

        self.btn_bt_smart_copy = QPushButton("📋 复制号码")
        self.btn_bt_smart_copy.setObjectName("btn_secondary")
        self.btn_bt_smart_copy.setMinimumWidth(96)
        self.btn_bt_smart_copy.setFixedHeight(30)
        self.btn_bt_smart_copy.setStyleSheet(smart_btn_style)
        self.btn_bt_smart_copy.setEnabled(False)
        h_smart.addWidget(self.btn_bt_smart_copy)

        self.btn_bt_smart_bet = QPushButton("🎯 一键跟投")
        self.btn_bt_smart_bet.setObjectName("btn_action")
        self.btn_bt_smart_bet.setMinimumWidth(96)
        self.btn_bt_smart_bet.setFixedHeight(30)
        self.btn_bt_smart_bet.setStyleSheet(smart_btn_style)
        self.btn_bt_smart_bet.setEnabled(False)
        h_smart.addWidget(self.btn_bt_smart_bet)

        layout.addWidget(smart_pick_box)

        algo_status_box = QGroupBox("🎯 核心算法实盘动态看板与一键跟投矩阵")
        v_algo_status = QVBoxLayout(algo_status_box)
        v_algo_status.setContentsMargins(10, 4, 10, 6)
        v_algo_status.setSpacing(4)

        algo_top_ctrl = QHBoxLayout()
        self.chk_board_lock_head = QCheckBox("锁定岁首5码 (25码 / 不锁定为24码)")
        self.chk_board_lock_head.setChecked(False)
        self.chk_board_lock_head.setStyleSheet("color: #CBD5E1; font-weight: bold;")
        self.chk_board_lock_head.stateChanged.connect(self.sync_lock_head_to_backtest)
        algo_top_ctrl.addWidget(self.chk_board_lock_head)

        self.chk_board_cb = QCheckBox("🛡️ 期望差风控熔断")
        self.chk_board_cb.setChecked(True)
        self.chk_board_cb.setStyleSheet("color: #34D399; font-weight: bold;")
        self.chk_board_cb.stateChanged.connect(self.sync_cb_to_backtest)
        algo_top_ctrl.addWidget(self.chk_board_cb)

        algo_top_ctrl.addSpacing(15)
        algo_top_ctrl.addWidget(QLabel("胜率测算周期:"))
        self.cb_board_span = QComboBox()
        self.cb_board_span.addItems(["本周 (7期)", "本月 (30期)", "双月 (60期)", "本季 (90期)", "半年 (180期)", "本年 (365期)"])
        self.cb_board_span.setCurrentText("本月 (30期)")
        self.cb_board_span.currentIndexChanged.connect(self.render_algo_status_board)
        algo_top_ctrl.addWidget(self.cb_board_span)

        algo_top_ctrl.addStretch()
        btn_refresh_board = QPushButton("🔄 刷新算法看板数据")
        btn_refresh_board.setObjectName("btn_secondary")
        btn_refresh_board.clicked.connect(self.render_algo_status_board)
        algo_top_ctrl.addWidget(btn_refresh_board)
        v_algo_status.addLayout(algo_top_ctrl)

        self.tbl_algo_status = QTableWidget()
        style_modern_table(self.tbl_algo_status, 35)
        self.tbl_algo_status.setColumnCount(7)
        self.tbl_algo_status.cellDoubleClicked.connect(self.on_algo_status_row_double_clicked)
        self.tbl_algo_status.setHorizontalHeaderLabels([
            "算法模型名称", "当期推荐生肖组合 (覆盖码数)", "正在追第几期", "距离上轮断缆距离", "周期历史胜率 (动态回测)", "开出几率预计", "快捷操作面板"
        ])
        header = self.tbl_algo_status.horizontalHeader()
        header.setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        header.setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
        header.setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(3, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(4, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(5, QHeaderView.ResizeMode.ResizeToContents)
        header.setSectionResizeMode(6, QHeaderView.ResizeMode.Fixed)
        self.tbl_algo_status.setColumnWidth(6, 198)
        make_table_expandable(self.tbl_algo_status, 214)
        v_algo_status.addWidget(self.tbl_algo_status)

        bottom_panel = QWidget()
        v_bottom = QVBoxLayout(bottom_panel)
        v_bottom.setContentsMargins(0, 2, 0, 0)
        v_bottom.setSpacing(6)

        ctrl_card = QFrame()
        ctrl_card.setObjectName("ControlCard")
        ctrl_h = QHBoxLayout(ctrl_card)
        ctrl_h.setContentsMargins(12, 6, 12, 6)
        ctrl_h.setSpacing(10)

        ctrl_h.addWidget(QLabel("回测周期:"))
        self.cb_bt_periods = QComboBox()
        self.cb_bt_periods.addItems(["7期", "30期", "60期", "90期", "120期", "180期", "240期", "300期"])
        self.cb_bt_periods.setCurrentText("30期")
        self.cb_bt_periods.currentIndexChanged.connect(self.on_bt_params_changed)
        ctrl_h.addWidget(self.cb_bt_periods)

        ctrl_h.addWidget(QLabel("测试算法:"))
        self.cb_bt_algo = QComboBox()
        self.cb_bt_algo.addItems([
            "智能六肖偏离量化算法 (HTML专属)",
            "马尔可夫转移概率 (实测前一)",
            "⚡ 贝叶斯-HMM隐状态转移引擎 (高胜率)",
            "🤖 多策略交叉共识模型 (低断缆推荐)",
            "🏆 自适应三因子稳健融合模型 (优胜推荐)"
        ])
        self.cb_bt_algo.currentIndexChanged.connect(self.on_bt_algo_changed)
        ctrl_h.addWidget(self.cb_bt_algo)

        ctrl_h.addWidget(QLabel("倍投策略:"))
        self.cb_bt_mode = QComboBox()
        self.cb_bt_mode.addItems([
            "盈利型(恒定每期盈利)",
            "盈利型(递增每期盈利)",
            "防守型(前攻后守保本)",
            "平注均衡型(1:1:1无倍投)"
        ])
        self.cb_bt_mode.currentIndexChanged.connect(self.on_bt_params_changed)
        ctrl_h.addWidget(self.cb_bt_mode)

        self.chk_bt_lock_head = QCheckBox("锁定岁首5码")
        self.chk_bt_lock_head.setChecked(False)
        self.chk_bt_lock_head.setStyleSheet("color: #CBD5E1; font-weight: bold;")
        self.chk_bt_lock_head.stateChanged.connect(self.sync_lock_head_from_backtest)
        ctrl_h.addWidget(self.chk_bt_lock_head)

        self.chk_circuit_breaker = QCheckBox("🛡️ 期望差熔断")
        self.chk_circuit_breaker.setChecked(True)
        self.chk_circuit_breaker.setStyleSheet("color: #34D399; font-weight: bold;")
        self.chk_circuit_breaker.stateChanged.connect(self.sync_cb_from_backtest)
        ctrl_h.addWidget(self.chk_circuit_breaker)

        ctrl_h.addStretch()

        self.btn_copy_bt_report = QPushButton("📋 复制战报")
        self.btn_copy_bt_report.setObjectName("btn_secondary")
        self.btn_copy_bt_report.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_copy_bt_report.clicked.connect(self.copy_backtest_report_text)
        ctrl_h.addWidget(self.btn_copy_bt_report)

        self.btn_run_bt = QPushButton("🚀 执行历史回测")
        self.btn_run_bt.setObjectName("btn_action")
        self.btn_run_bt.setCursor(Qt.CursorShape.PointingHandCursor)
        self.btn_run_bt.clicked.connect(self.execute_advanced_backtest)
        ctrl_h.addWidget(self.btn_run_bt)
        v_bottom.addWidget(ctrl_card)

        report_box = QGroupBox("📑 策略回测盈亏与四大模型对照战报 (横向全景展示 · 上下边界可拖拽调节)")
        v_rep = QVBoxLayout(report_box)
        v_rep.setContentsMargins(10, 6, 10, 8)
        self.txt_bt_report = QTextEdit()
        self.txt_bt_report.setReadOnly(True)
        self.txt_bt_report.setMinimumHeight(200)
        self.txt_bt_report.setLineWrapMode(QTextEdit.LineWrapMode.NoWrap)
        self.txt_bt_report.setStyleSheet(
            "background-color: #0B0F17; color: #34D399; border: 1px solid #232E42; "
            "border-radius: 8px; padding: 8px 12px; font-family: 'Consolas', 'Microsoft YaHei'; font-size: 12px;"
        )
        v_rep.addWidget(self.txt_bt_report)
        v_bottom.addWidget(report_box, 1)

        bt_splitter = QSplitter(Qt.Orientation.Vertical)
        bt_splitter.addWidget(algo_status_box)
        bt_splitter.addWidget(bottom_panel)
        bt_splitter.setStretchFactor(0, 1)
        bt_splitter.setStretchFactor(1, 2)
        bt_splitter.setChildrenCollapsible(False)
        bt_splitter.setSizes([380, 620])
        layout.addWidget(bt_splitter, 1)

        # 【全站模型Top3】
        allmodel_box = QGroupBox("🌐 全站算法模型 · AI全量回测 Top3 智能推荐 (跨6大子系统70模型统一回测排名)")
        v_am = QVBoxLayout(allmodel_box)
        self.lbl_bt_allmodel_top3 = QLabel("⏳ 点击刷新获取全站算法模型 Top3 智能推荐…")
        self.lbl_bt_allmodel_top3.setWordWrap(True)
        self.lbl_bt_allmodel_top3.setStyleSheet("color:#FBBF24;font-weight:bold;font-size:13px;padding:4px;")
        v_am.addWidget(self.lbl_bt_allmodel_top3)
        self.tbl_bt_allmodel_top3 = QTableWidget()
        style_modern_table(self.tbl_bt_allmodel_top3, 30)
        self.tbl_bt_allmodel_top3.setColumnCount(6)
        self.tbl_bt_allmodel_top3.setHorizontalHeaderLabels(["排名", "算法模型", "所属大类", "开出概率", "当前遗漏", "智能评级"])
        self.tbl_bt_allmodel_top3.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_bt_allmodel_top3.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        make_table_expandable(self.tbl_bt_allmodel_top3, 120)
        v_am.addWidget(self.tbl_bt_allmodel_top3)
        layout.addWidget(allmodel_box)
        return w


    def copy_backtest_report_text(self):
        txt = self.txt_bt_report.toPlainText().strip() if hasattr(self, 'txt_bt_report') else ""
        if not txt:
            QMessageBox.information(self, "提示", "当前暂无可复制的回测战报内容！")
            return
        self.copy_codes_to_clipboard(txt, getattr(self, 'btn_copy_bt_report', None))


    def on_bt_params_changed(self):
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()


    def on_bt_algo_changed(self):
        self.last_executed_backtest = None
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()


    def sync_lock_head_to_backtest(self, state):
        self.chk_bt_lock_head.blockSignals(True)
        self.chk_bt_lock_head.setChecked(self.chk_board_lock_head.isChecked())
        self.chk_bt_lock_head.blockSignals(False)
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()
        self.render_algo_status_board()


    def sync_lock_head_from_backtest(self, state):
        self.chk_board_lock_head.blockSignals(True)
        self.chk_board_lock_head.setChecked(self.chk_bt_lock_head.isChecked())
        self.chk_board_lock_head.blockSignals(False)
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()
        self.render_algo_status_board()


    def sync_cb_to_backtest(self, state):
        self.chk_circuit_breaker.blockSignals(True)
        self.chk_circuit_breaker.setChecked(self.chk_board_cb.isChecked())
        self.chk_circuit_breaker.blockSignals(False)
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()
        self.render_algo_status_board()


    def sync_cb_from_backtest(self, state):
        self.chk_board_cb.blockSignals(True)
        self.chk_board_cb.setChecked(self.chk_circuit_breaker.isChecked())
        self.chk_board_cb.blockSignals(False)
        if self.raw_full_df is not None and len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()
        self.render_algo_status_board()


    def create_pnl_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)

        top_ctrl = QHBoxLayout()
        top_ctrl.addWidget(QLabel("测算算法:"))
        self.cb_pnl_algo = QComboBox()
        self.cb_pnl_algo.addItems([
            "智能六肖偏离量化算法 (HTML专属)",
            "马尔可夫转移概率 (实测前一)",
            "⚡ 贝叶斯-HMM隐状态转移引擎 (高胜率)",
            "🤖 多策略交叉共识模型 (低断缆推荐)",
            "🏆 自适应三因子稳健融合模型 (优胜推荐)"
        ])
        top_ctrl.addWidget(self.cb_pnl_algo)

        top_ctrl.addWidget(QLabel("倍投模式:"))
        self.cb_pnl_plan = QComboBox()
        self.cb_pnl_plan.addItems([
            "盈利型(恒定每期盈利)",
            "盈利型(递增每期盈利)",
            "防守型(前攻后守保本)",
            "平注均衡型(1:1:1无倍投)"
        ])
        top_ctrl.addWidget(self.cb_pnl_plan)

        self.chk_pnl_lock_head = QCheckBox("锁定岁首5码")
        self.chk_pnl_lock_head.setChecked(True)
        top_ctrl.addWidget(self.chk_pnl_lock_head)

        btn_calc_pnl = QPushButton("📊 重新测算周期盈利矩阵")
        btn_calc_pnl.setObjectName("btn_action")
        btn_calc_pnl.clicked.connect(self.calculate_period_pnl)
        top_ctrl.addWidget(btn_calc_pnl)
        top_ctrl.addStretch()
        layout.addLayout(top_ctrl)

        top_info = QLabel("📊 多维度周期量化盈利精算看板 (真实 Walk-forward 时序逐期回测核算)")
        top_info.setStyleSheet(UITypography.title("margin-top:5px;margin-bottom:5px;"))
        layout.addWidget(top_info)

        self.tbl_pnl = QTableWidget()
        style_modern_table(self.tbl_pnl, 38)
        self.tbl_pnl.setColumnCount(7)
        self.tbl_pnl.setHorizontalHeaderLabels([
            "时间周期", "开奖期数", "执行追号轮次", "成功胜出轮次", "遭遇断缆轮次", "盘口总投入", "最终净收益"
        ])
        self.tbl_pnl.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_pnl.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        layout.addWidget(self.tbl_pnl, 1)

        # 【全站模型Top3】
        allmodel_box = QGroupBox("🌐 全站算法模型 · 周期盈利 Top3 智能推荐 (全站模型统一盈亏统计排名)")
        v_am = QVBoxLayout(allmodel_box)
        self.lbl_pnl_allmodel_top3 = QLabel("⏳ 点击刷新获取全站算法模型 Top3 智能推荐…")
        self.lbl_pnl_allmodel_top3.setWordWrap(True)
        self.lbl_pnl_allmodel_top3.setStyleSheet("color:#FBBF24;font-weight:bold;font-size:13px;padding:4px;")
        v_am.addWidget(self.lbl_pnl_allmodel_top3)
        self.tbl_pnl_allmodel_top3 = QTableWidget()
        style_modern_table(self.tbl_pnl_allmodel_top3, 30)
        self.tbl_pnl_allmodel_top3.setColumnCount(6)
        self.tbl_pnl_allmodel_top3.setHorizontalHeaderLabels(["排名", "算法模型", "所属大类", "开出概率", "当前遗漏", "智能评级"])
        self.tbl_pnl_allmodel_top3.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_pnl_allmodel_top3.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        make_table_expandable(self.tbl_pnl_allmodel_top3, 120)
        v_am.addWidget(self.tbl_pnl_allmodel_top3)
        layout.addWidget(allmodel_box)
        return w


    def update_auto_tip_label(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        self.lbl_auto_tip.setText(f"● {LottoScheduleConfig.get_schedule_desc(src)}")


    def on_source_changed(self):
        self.update_auto_tip_label()
        self._zone_page = 0
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        df = LottoDatabase.get_records(src)
        if not df.empty:
            self.on_full_data_received(df)
            self.lbl_status.setText(f"● 已载入 {self.cb_source.currentText()} 历史数据：共 {len(df)} 期 (最新: 第 {df.iloc[0]['期数']} 期)")
        else:
            self.clear_all_tables_safely()
            self.render_live_battle_board()
            self.lbl_status.setText(f"● {self.cb_source.currentText()} 本地无数据，请点击上方绿色按钮自动同步。")


    def on_clear_db_clicked(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        reply = QMessageBox.question(
            self, "二次确认", f"确定要彻底清空 [{self.cb_source.currentText()}] 的本地所有开奖数据吗？此操作不可撤销！",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            deleted = LottoDatabase.clear_records(src)
            self.clear_all_tables_safely()
            self.render_live_battle_board()
            self.lbl_status.setText(f"● 已清空 [{self.cb_source.currentText()}] 本地数据共 {deleted} 期！")
            QMessageBox.information(self, "完成", f"[{self.cb_source.currentText()}] 数据池已全部重置！")


    def clear_all_tables_safely(self):
        self._analytics_req_id += 1
        self._bt_req_id += 1
        if self.analytics_worker and self.analytics_worker.isRunning():
            self.analytics_worker.requestInterruption()
        if self.bt_worker and self.bt_worker.isRunning():
            self.bt_worker.requestInterruption()

        self.raw_full_df = pd.DataFrame()
        self.filtered_df = pd.DataFrame()
        self.current_picks = []
        self.active_codes_count = 25
        self.active_stages = 3
        self.current_rec_metrics = []
        self.current_all_rec_metrics = []
        self.current_allmodel_ref_rows = []
        self.last_executed_backtest = None
        self._zone_data_cache = None
        self._zone_filtered_timeline = []
        self._zone_page = 0

        self.tbl_history.setRowCount(0)
        self.tbl_raw_data.setRowCount(0)
        self.tbl_omission.setRowCount(0)
        self.tbl_hw.setRowCount(0)
        self.tbl_bs.setRowCount(0)
        self.tbl_plan.setRowCount(0)
        if hasattr(self, 'tbl_zone_timeline'):
            self.tbl_zone_timeline.setRowCount(0)
        self._reset_zone_cards_empty()
        if hasattr(self, 'tbl_bt_detail'):
            self.tbl_bt_detail.setRowCount(0)
        self.tbl_algo_status.setRowCount(0)
        self.tbl_pnl.setRowCount(0)
        self.tbl_rec_bt.setRowCount(0)
        if hasattr(self, 'tbl_rec_all'):
            self.tbl_rec_all.setRowCount(0)
        self.tbl_live_bets.setRowCount(0)
        self.tbl_plan_eval.setRowCount(0)
        self.txt_bt_report.clear()

        self.lbl_pred_line1.setText("暂无历史数据，请先同步数据！")
        self.lbl_pred_line2.setText("")
        self.lbl_active_picks.setText("未同步 (默认25码)")
        self.lbl_rec_summary.setText("暂无数据进行全站推荐！")
        self.lbl_bayesian_live_badge.setText("贝叶斯盘口态势: 暂无数据")

        if hasattr(self, 'lbl_bt_smart_title'):
            self.lbl_bt_smart_title.setText("🎯 综合优选组合: 等待数据加载...")
            self.lbl_bt_smart_params.setText("● 置信度与可选性参数: 暂无数据")
            self.lbl_bt_smart_conf.setText("置信度: --")
            if hasattr(self, 'btn_bt_smart_history'):
                self.btn_bt_smart_history.setEnabled(False)
            if hasattr(self, 'btn_bt_smart_calendar'):
                self.btn_bt_smart_calendar.setEnabled(False)
            self.btn_bt_smart_copy.setEnabled(False)
            self.btn_bt_smart_bet.setEnabled(False)


    def auto_scan_local_first(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        base_dir = get_app_dir()
        candidate_files = [
            os.path.join(base_dir, f"{src}.html"),
            os.path.join(base_dir, "playwright_dump.html")
        ]
        for fpath in candidate_files:
            if os.path.exists(fpath):
                try:
                    with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                        text = f.read()
                    recs = RealHtmlParser.parse_html_source(text, src, "2026")
                    if recs:
                        LottoDatabase.save_records(recs)
                        break
                except Exception:
                    pass

        df = LottoDatabase.get_records(src)
        if not df.empty:
            self.on_full_data_received(df)
            self.lbl_status.setText(f"● 全量数据加载成功！共装载 {len(df)} 期真实记录 (最新: 第 {df.iloc[0]['期数']} 期)")
        else:
            self.clear_all_tables_safely()
            self.render_live_battle_board()
            self.lbl_status.setText("● 请点击上方绿色按钮自动同步官网！")


    def trigger_playwright_crawler(self):
        if self.crawler_thread is not None and self.crawler_thread.isRunning():
            self.lbl_status.setText("● 官网数据同步正在进行中，请稍候...")
            return
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        self.btn_auto_fetch.setEnabled(False)
        self.crawler_thread = PlaywrightCrawlerThread(src, "2026")
        self._track_worker(self.crawler_thread)
        self.crawler_thread.status_updated.connect(lambda s: self.lbl_status.setText(f"● {s}"))
        self.crawler_thread.data_loaded.connect(self.on_full_data_received)
        self.crawler_thread.finished.connect(lambda: self.btn_auto_fetch.setEnabled(True))
        self.crawler_thread.start()


    def check_auto_sync_schedule(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        if LottoScheduleConfig.is_draw_window(src):
            if self.crawler_thread is None or not self.crawler_thread.isRunning():
                self.lbl_status.setText(f"● 触发 [{self.cb_source.currentText()}] 开奖窗口，正在静默同步最新数据...")
                self.trigger_playwright_crawler()


    def manual_import_file(self):
        fpath, _ = QFileDialog.getOpenFileName(self, "选择开奖源文件", get_app_dir(), "文件 (*.html *.htm *.txt)")
        if not fpath:
            return
        try:
            with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                text = f.read()
            src = "am" if "澳门" in self.cb_source.currentText() else "hk"
            recs = RealHtmlParser.parse_html_source(text, src, "2026")
            if recs:
                saved = LottoDatabase.save_records(recs)
                df = LottoDatabase.get_records(src)
                self.on_full_data_received(df)
                QMessageBox.information(self, "成功", f"成功解析入库 {saved} 期真实数据！最新为第 {df.iloc[0]['期数']} 期。")
            else:
                QMessageBox.warning(self, "警告", "文件中未解析到符合规范的开奖记录！")
        except Exception as e:
            QMessageBox.critical(self, "错误", f"读取文件失败: {e}")


    def on_full_data_received(self, df):
        if df is None or df.empty:
            self.clear_all_tables_safely()
            self.render_live_battle_board()
            return
        self.raw_full_df = df
        self.lbl_pred_line1.setText("点击下方按钮生成预测方案")
        self.lbl_pred_line2.setText("覆盖码数与单期理论命中概率将在此实时展示")
        self.lbl_pred_line2.setStyleSheet("font-size: 13px; color: #94A3B8; border: none; background: transparent;")

        self.on_filter_changed()
        if self.tabs.indexOf(self.tab_raw_data) != -1:
            self.render_raw_data_table()
        self.auto_verify_live_bets()
        self.render_live_battle_board()
        self.render_zone_analytics()
        self.trigger_background_analytics()
        if len(self.raw_full_df) >= 5:
            self.execute_advanced_backtest()


    def render_raw_data_table(self):
        if self.raw_full_df.empty:
            self.tbl_raw_data.setRowCount(0)
            return

        def fill_raw():
            self.tbl_raw_data.setRowCount(0)
            for _, row in self.raw_full_df.iterrows():
                r = self.tbl_raw_data.rowCount()
                self.tbl_raw_data.insertRow(r)
                draw_date = str(row.get("开奖时间", "") or "")
                sp = int(row["特码"])
                color_str = LottoAttrClassifier.get_color(sp)
                color_hex = LottoAttrClassifier.get_color_hex(sp)

                self.tbl_raw_data.setItem(r, 0, create_centered_item(row.get("期数显示", "")))
                self.tbl_raw_data.setItem(r, 1, create_centered_item(draw_date))

                for p_idx in range(1, 7):
                    p_val = int(row.get(f"平{['一','二','三','四','五','六'][p_idx-1]}", 0))
                    p_z = row.get(f"平{['一','二','三','四','五','六'][p_idx-1]}肖", "") or num_to_zodiac(p_val, draw_date)
                    p_color = LottoAttrClassifier.get_color_hex(p_val)
                    self.tbl_raw_data.setItem(r, 1 + p_idx, create_centered_item(f"{str(p_val).zfill(2)} ({p_z})", p_color))

                sp_z = row.get("特码生肖", "") or num_to_zodiac(sp, draw_date)
                self.tbl_raw_data.setItem(r, 8, create_centered_item(str(sp).zfill(2), color_hex, True))
                self.tbl_raw_data.setItem(r, 9, create_centered_item(sp_z, color_hex, True))
                self.tbl_raw_data.setItem(r, 10, create_centered_item(color_str, color_hex, True))

                z_lbl = ZoneAnalyticsEngine.format_zone_label(sp)
                z_col = "#F472B6" if sp == 25 else ("#38BDF8" if "·" in z_lbl else "#10B981")
                self.tbl_raw_data.setItem(r, 11, create_centered_item(z_lbl, z_col, True))

        fast_fill_table(self.tbl_raw_data, fill_raw)


    def on_filter_changed(self):
        if self.raw_full_df is None or self.raw_full_df.empty:
            self.clear_all_tables_safely()
            return

        pos = self.cb_pos.currentText()
        self.filtered_df = self.raw_full_df.copy()
        z_col = "特码生肖" if pos == "特码" else f"{pos}肖"
        display_df = self.filtered_df.head(150)

        def fill_hist():
            self.tbl_history.setRowCount(0)
            for _, row in display_df.iterrows():
                r = self.tbl_history.rowCount()
                self.tbl_history.insertRow(r)
                num_val = int(row[pos])
                draw_date = str(row.get("开奖时间", "") or "")
                raw_z = str(row[z_col]).strip() if (z_col in row and pd.notna(row[z_col])) else ""
                z_val = raw_z if raw_z in ZodiacCalendarEngine.ZODIAC_ORDER else num_to_zodiac(num_val, draw_date)

                color_str = LottoAttrClassifier.get_color(num_val)
                wuxing_str = LottoAttrClassifier.get_wuxing(num_val, draw_date)
                hw_str = LottoAttrClassifier.get_half_wave(num_val)
                bsoe_str = LottoAttrClassifier.get_bs_oe(num_val)

                self.tbl_history.setItem(r, 0, create_centered_item(row.get("期数显示", "")))
                self.tbl_history.setItem(r, 1, create_centered_item(str(num_val).zfill(2), LottoAttrClassifier.get_color_hex(num_val), True))
                self.tbl_history.setItem(r, 2, create_centered_item(z_val))
                self.tbl_history.setItem(r, 3, create_centered_item(wuxing_str))
                self.tbl_history.setItem(r, 4, create_centered_item(color_str, LottoAttrClassifier.get_color_hex(num_val)))
                self.tbl_history.setItem(r, 5, create_centered_item(f"{hw_str} | {bsoe_str}"))

        fast_fill_table(self.tbl_history, fill_hist)
        self.tbl_history.scrollToTop()

        metrics = AnalyticsEngine.get_metrics(self.filtered_df, pos)

        def fill_om():
            self.tbl_omission.setRowCount(0)
            if not metrics.empty:
                for _, row in metrics.iterrows():
                    r = self.tbl_omission.rowCount()
                    self.tbl_omission.insertRow(r)
                    self.tbl_omission.setItem(r, 0, create_centered_item(row.get("生肖", ""), None, True))
                    self.tbl_omission.setItem(r, 1, create_centered_item(row.get("包含码数", "")))
                    self.tbl_omission.setItem(r, 2, create_centered_item(row.get("出现次数", 0)))
                    om_v = int(row.get("当前遗漏", 0))
                    self.tbl_omission.setItem(r, 3, create_centered_item(f"{om_v}期", "#FBBF24" if om_v == 0 else None, om_v == 0))
                    self.tbl_omission.setItem(r, 4, create_centered_item(to_int(row.get("平均遗漏", 0))))
                    st = str(row.get("状态", "平稳"))
                    st_color = "#F87171" if "热" in st else ("#38BDF8" if "冷" in st else "#94A3B8")
                    self.tbl_omission.setItem(r, 5, create_centered_item(st, st_color, True))

        fast_fill_table(self.tbl_omission, fill_om)

        hw_metrics = AnalyticsEngine.get_half_wave_metrics(self.filtered_df)

        def fill_hw():
            self.tbl_hw.setRowCount(0)
            if not hw_metrics.empty:
                for _, row in hw_metrics.iterrows():
                    r = self.tbl_hw.rowCount()
                    self.tbl_hw.insertRow(r)
                    self.tbl_hw.setItem(r, 0, create_centered_item(row.get("半波", ""), None, True))
                    self.tbl_hw.setItem(r, 1, create_centered_item(row.get("开出次数", 0)))
                    self.tbl_hw.setItem(r, 2, create_centered_item(row.get("当前遗漏", 0)))
                    self.tbl_hw.setItem(r, 3, create_centered_item(to_int(row.get("平均遗漏", 0))))

        fast_fill_table(self.tbl_hw, fill_hw)

        bs_metrics = AnalyticsEngine.get_bs_oe_metrics(self.filtered_df)

        def fill_bs():
            self.tbl_bs.setRowCount(0)
            if not bs_metrics.empty:
                for _, row in bs_metrics.iterrows():
                    r = self.tbl_bs.rowCount()
                    self.tbl_bs.insertRow(r)
                    self.tbl_bs.setItem(r, 0, create_centered_item(row.get("两面形态", ""), None, True))
                    self.tbl_bs.setItem(r, 1, create_centered_item(row.get("开出次数", 0)))
                    self.tbl_bs.setItem(r, 2, create_centered_item(row.get("当前遗漏", 0)))
                    self.tbl_bs.setItem(r, 3, create_centered_item(to_int(row.get("平均遗漏", 0))))

        fast_fill_table(self.tbl_bs, fill_bs)


    def popup_quick_bet_dialog(self, t_type, t_vals, t_cds, source_tag=""):
        if not t_cds:
            QMessageBox.warning(self, "提示", "未能匹配到对应号码！")
            return
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        next_p = int(self.raw_full_df.iloc[0]["期数"]) + 1 if not self.raw_full_df.empty else 1
        latest_date = str(self.raw_full_df.iloc[0].get("开奖时间", "") or "") if not self.raw_full_df.empty else ""
        start_year = clean_year_str(self.raw_full_df.iloc[0].get("年份", "") if not self.raw_full_df.empty else "", latest_date)
        cur_odds = self.get_current_odds()

        dlg = QuickBetDialog(
            self, target_type=t_type, target_values=t_vals, target_codes=t_cds,
            odds=cur_odds, source_tag=source_tag
        )
        if dlg.exec() == QDialog.DialogCode.Accepted:
            step_bets = dlg.get_step_bets()
            stages = len(step_bets)
            task_prefix = f"[{source_tag}] " if source_tag else ""
            bet_data = {
                "lottery_type": src,
                "task_name": f"{task_prefix}{t_type}推荐: {', '.join(t_vals)}",
                "start_period": next_p,
                "start_year": start_year,
                "target_type": t_type,
                "target_values": ", ".join(t_vals),
                "target_codes": t_cds,
                "stages": stages,
                "base_bet": step_bets[0],
                "plan_mode": dlg.cb_mode.currentText(),
                "step_bets": step_bets
            }
            LottoDatabase.add_live_bet(bet_data)
            self.trigger_background_analytics()
            self.render_live_battle_board()
            self.render_zone_analytics()
            self.tabs.setCurrentWidget(self.tab_live)
            QMessageBox.information(self, "成功", "计划已下发！首期处于【待确认第 1 期下注】状态，请在实战看板中确认跟投。")


    def commit_chase_plan_to_live(self):
        codes0 = sorted(set(getattr(self, "current_codes", None) or []))
        picks0 = getattr(self, "current_picks", None) or []
        if not codes0 and not picks0:
            QMessageBox.warning(self, "提示", "请先在【实时监控与智能选号】页面生成预测方案！")
            return
        if self.raw_full_df is None or self.raw_full_df.empty:
            QMessageBox.warning(self, "提示", "当前无开奖数据，无法确定目标追号期数！")
            return

        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        next_p = int(self.raw_full_df.iloc[0]["期数"]) + 1
        latest_date = str(self.raw_full_df.iloc[0].get("开奖时间", "") or "")
        start_year = clean_year_str(self.raw_full_df.iloc[0].get("年份", ""), latest_date)

        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        _, z_to_nums = ZodiacCalendarEngine.build_zodiac_mapping(head_z)

        # 【问题1修复】号码型/生肖型全链路口径一致，禁止号码模型下发成生肖
        kind = getattr(self, "current_pred_kind", "num")
        target_codes = sorted(set(codes0 or []))
        if kind == "zodiac":
            if not target_codes:
                for z in picks0:
                    target_codes.extend(z_to_nums.get(z, []))
                target_codes = sorted(set(target_codes))
            target_type = "生肖"
            target_vals = list(picks0)
            t_vals_str = ", ".join(target_vals)
            label_word = "生肖追号"
        else:
            # 号码型：标的即号码本身，task_name/target_values/target_type 全部用号码
            target_type = "号码"
            target_vals = [f"{n:02d}" for n in target_codes]
            t_vals_str = ", ".join(target_vals)
            label_word = "号码追号"

        mode = self.cb_plan_mode.currentText()
        stages = max(1, getattr(self, 'active_stages', 3))
        target_p = self.sp_target_profit.value()
        cur_odds = self.get_current_odds()
        step_bets = AnalyticsEngine.compute_adaptive_bets(10, len(target_codes), stages, cur_odds, mode, target_profit=target_p)

        algo_idx = self.cb_algo.currentIndex() + 1 if hasattr(self, 'cb_algo') else 1
        short_tag = AnalyticsEngine.ALGO_SHORT_TAGS.get(algo_idx, "")
        tag_prefix = f"[{short_tag}] " if short_tag else ""

        bet_data = {
            "lottery_type": src,
            "task_name": f"{tag_prefix}{label_word}: {'-'.join(target_vals)}",
            "start_period": next_p,
            "start_year": start_year,
            "target_type": target_type,
            "target_values": t_vals_str,
            "target_codes": target_codes,
            "stages": stages,
            "base_bet": step_bets[0],
            "plan_mode": mode,
            "step_bets": step_bets
        }
        LottoDatabase.add_live_bet(bet_data)
        self.trigger_background_analytics()
        self.render_live_battle_board()
        self.render_zone_analytics()
        self.tabs.setCurrentWidget(self.tab_live)
        QMessageBox.information(self, "成功", "该计划已加入【实战看板】！首期处于【待确认第 1 期下注】状态，请点击跟投操作确认。")


    def auto_verify_live_bets(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        if self.raw_full_df is None or self.raw_full_df.empty:
            return
        live_df = LottoDatabase.get_live_bets(src, only_active=True)
        if live_df.empty:
            return

        cur_odds = self.get_current_odds()
        chrono_df = AnalyticsEngine.ensure_chrono(self.raw_full_df)

        chrono_records = []
        for _, r in chrono_df.iterrows():
            p_num = int(r["期数"])
            rec_year = clean_year_str(r.get("年份", ""), str(r.get("开奖时间", "") or ""))
            sp_code = int(r["特码"])
            if sp_code < 1 or sp_code > 49:
                continue
            d_date = str(r.get("开奖时间", "") or "")
            raw_z = str(r.get("特码生肖", "")).strip() if pd.notna(r.get("特码生肖", "")) else ""
            sp_z = raw_z if raw_z in ZodiacCalendarEngine.ZODIAC_ORDER else num_to_zodiac(sp_code, d_date)
            chrono_records.append({
                "year": rec_year,
                "period": p_num,
                "date": d_date,
                "sp": sp_code,
                "zodiac": sp_z,
                "oe": "单" if sp_code % 2 != 0 else "双",
                "bs": "大" if sp_code >= 25 else "小",
                "bsoe": LottoAttrClassifier.get_bs_oe(sp_code),
                "color": LottoAttrClassifier.get_color(sp_code),
                "hw": LottoAttrClassifier.get_half_wave(sp_code)
            })

        for _, task in live_df.iterrows():
            task_id = task["id"]
            status = str(task["status"])
            start_p = int(task["start_period"])
            start_year = str(task.get("start_year", "") or "").strip()
            stages = max(1, int(task["stages"]))
            cur_s = max(1, int(task["current_step"]))
            t_type = str(task["target_type"])
            t_vals = [v.strip() for v in re.split(r'[,，\-]+', str(task["target_values"])) if v.strip()]
            codes = json.loads(task["target_codes"]) if task["target_codes"] else []
            step_bets = [to_int(x, 1) for x in json.loads(task["step_bets"])] if task["step_bets"] else [10]
            create_date = str(task.get("create_time", "") or "")[:10]

            if any(k in status for k in ["已中奖", "胜出", "断缆", "和局", "结束"]):
                continue

            is_cur_confirmed = ("已确认下注" in status)
            max_bet_step = cur_s if is_cur_confirmed else (cur_s - 1)
            if max_bet_step <= 0:
                continue

            start_idx = None
            if start_year:
                for idx in range(len(chrono_records) - 1, -1, -1):
                    if chrono_records[idx]["year"] == start_year and chrono_records[idx]["period"] == start_p:
                        start_idx = idx
                        break

            if start_idx is None:
                for idx in range(len(chrono_records) - 1, -1, -1):
                    rec_d = chrono_records[idx]["date"]
                    if chrono_records[idx]["period"] == start_p:
                        if not rec_d or not create_date or rec_d >= create_date:
                            start_idx = idx
                            break
                if start_idx is None and start_year and start_year.isdigit():
                    next_year = str(int(start_year) + 1)
                    for idx, rec in enumerate(chrono_records):
                        if rec["year"] == next_year and rec["period"] == 1:
                            start_idx = idx
                            break

            if start_idx is None:
                continue

            running_accum_cost = 0
            for eval_step in range(1, min(max_bet_step, stages) + 1):
                target_idx = start_idx + (eval_step - 1)
                if target_idx >= len(chrono_records):
                    break

                rec = chrono_records[target_idx]
                eval_p = rec["period"]
                sp_code = rec["sp"]
                is_hit = False
                is_tie = False

                if t_type == "生肖":
                    is_hit = (rec["zodiac"] in t_vals) or (sp_code in codes)
                elif t_type == "特码四区":
                    hit_zone_names = [ZONE_MAP[k]["name"] for k in ZoneAnalyticsEngine.get_hit_zone_keys(sp_code)]
                    is_hit = any(zn in t_vals for zn in hit_zone_names) or (sp_code in codes)
                elif t_type in ["单双", "大小", "盘面组合"]:
                    if sp_code == 49:
                        is_tie = True
                    else:
                        attr_val = rec["oe"] if t_type == "单双" else (rec["bs"] if t_type == "大小" else rec["bsoe"])
                        is_hit = (attr_val in t_vals)
                elif t_type == "合数单双":
                    is_hit = (LottoAttrClassifier.get_sum_oe(sp_code) in t_vals) or (sp_code in codes)
                elif t_type == "尾数大小":
                    is_hit = (LottoAttrClassifier.get_tail_size(sp_code) in t_vals) or (sp_code in codes)
                elif t_type == "头数":
                    is_hit = (LottoAttrClassifier.get_head_group(sp_code) in t_vals) or (sp_code in codes)
                elif t_type == "五行":
                    is_hit = (LottoAttrClassifier.get_wuxing(sp_code, rec["date"]) in t_vals) or (sp_code in codes)
                elif t_type == "半波":
                    is_hit = (rec["hw"] in t_vals) or (sp_code in codes)
                elif t_type == "波色":
                    is_hit = (rec["color"] in t_vals) or (sp_code in codes)
                elif t_type == "家禽野兽":
                    is_hit = (LottoAttrClassifier.get_poultry_beast(rec["zodiac"]) in t_vals) or (sp_code in codes)
                else:
                    is_hit = (sp_code in codes)

                bet_idx = min(eval_step - 1, len(step_bets) - 1)
                bet = step_bets[bet_idx]
                step_cost = bet * len(codes)
                running_accum_cost += step_cost

                if is_tie:
                    payout = step_cost
                    net = payout - running_accum_cost
                    LottoDatabase.update_live_bet(task_id, {
                        "current_step": eval_step,
                        "status": f"⏸ 和局退本 (第 {eval_step} 期开49)",
                        "accum_cost": running_accum_cost,
                        "total_payout": payout,
                        "net_pnl": net,
                        "hit_period": eval_p
                    })
                    break
                elif is_hit:
                    payout = bet * cur_odds
                    net = payout - running_accum_cost
                    LottoDatabase.update_live_bet(task_id, {
                        "current_step": eval_step,
                        "status": f"🎯 已中奖 (第 {eval_step} 期命中)",
                        "accum_cost": running_accum_cost,
                        "total_payout": payout,
                        "net_pnl": net,
                        "hit_period": eval_p
                    })
                    break
                else:
                    if eval_step >= stages:
                        LottoDatabase.update_live_bet(task_id, {
                            "current_step": stages,
                            "status": f"❌ 计划断缆 (满 {stages} 期未中)",
                            "accum_cost": running_accum_cost,
                            "total_payout": 0,
                            "net_pnl": -running_accum_cost,
                            "hit_period": eval_p
                        })
                        break
                    elif eval_step == max_bet_step and is_cur_confirmed:
                        next_s = eval_step + 1
                        LottoDatabase.update_live_bet(task_id, {
                            "current_step": next_s,
                            "status": f"待确认第 {next_s} 期下注",
                            "accum_cost": running_accum_cost,
                            "total_payout": 0,
                            "net_pnl": -running_accum_cost
                        })
                        break

        self.render_live_battle_board()
        self.render_zone_analytics()


    def _derive_strategy_eval_key(self, task_row):
        """提取方案精确策略维度键，保证评测分析维度与实盘单据来源/玩法严格勾稽一致"""
        ctype = str(task_row.get("target_type", "生肖") or "生肖")
        t_name = str(task_row.get("task_name", "") or "")
        t_vals = normalize_target_key(task_row.get("target_values", ""))

        known_tags = list(AnalyticsEngine.ALGO_SHORT_TAGS.values())
        matched_tag = next((tg for tg in known_tags if f"[{tg}]" in t_name), None)
        if matched_tag:
            return f"【{ctype} · {matched_tag}】"

        m_bracket = re.search(r'\[([^\[\]]+)\]', t_name)
        if m_bracket:
            return f"【{ctype} · {m_bracket.group(1).strip()}】"

        if ctype == "生肖":
            return "【生肖 · 常规推荐】"
        if t_vals:
            return f"【{ctype} · {t_vals}】"
        return f"【{ctype}】"


    def render_live_battle_board(self):
        src = "am" if "澳门" in self.cb_source.currentText() else "hk"
        all_history_df = LottoDatabase.get_live_bets(src, only_active=False)
        self.tbl_live_bets.setRowCount(0)
        self.tbl_plan_eval.setRowCount(0)

        if all_history_df.empty:
            self.lbl_live_cost.setText("0 元")
            self.lbl_live_cost.setToolTip("")
            self.lbl_live_win.setText("0 元")
            self.lbl_live_pnl.setText("+0 元")
            self.lbl_live_pnl.setToolTip("")
            self.lbl_live_pnl.setStyleSheet("font-size: 16px; font-weight: bold; border: none; background: transparent; color: #10B981;")
            self.lbl_live_roi.setText("0.0%")
            self.lbl_live_roi.setStyleSheet("font-size: 16px; font-weight: bold; border: none; background: transparent; color: #3B82F6;")
            self.lbl_live_winrate.setText("0.0%")
            self.lbl_live_busts.setText("0 轮")
            self.lbl_next_bet_prompt.setText("当前暂无进行中的追号计划。")
            return

        span_mode = self.cb_live_report_span.currentText()
        span_days_map = {
            "近单周 (7天)": 7, "近单月 (30天)": 30, "近季度 (90天)": 90,
            "近半年度 (180天)": 180, "近年度 (365天)": 365
        }

        filtered_tasks = []
        now_dt = datetime.now()
        for _, task in all_history_df.iterrows():
            c_time_str = str(task["create_time"])
            if span_mode in span_days_map:
                try:
                    c_dt = datetime.strptime(c_time_str[:19], "%Y-%m-%d %H:%M:%S")
                    if (now_dt - c_dt).days <= span_days_map[span_mode]:
                        filtered_tasks.append(task)
                except Exception:
                    filtered_tasks.append(task)
            else:
                filtered_tasks.append(task)

        report_df = pd.DataFrame(filtered_tasks) if filtered_tasks else pd.DataFrame()

        total_cost = 0
        total_payout = 0
        settled_cost = 0
        settled_payout = 0
        pending_cost = 0
        settled_tasks = 0
        win_tasks = 0
        bust_tasks = 0
        tie_tasks = 0
        pending_rounds_count = 0

        if not report_df.empty:
            for _, t in report_df.iterrows():
                st = str(t["status"])
                c = to_int(t["accum_cost"])
                p = to_int(t["total_payout"])
                total_cost += c
                total_payout += p
                if "已中奖" in st or "胜出" in st:
                    settled_tasks += 1
                    win_tasks += 1
                    settled_cost += c
                    settled_payout += p
                elif "断缆" in st:
                    settled_tasks += 1
                    bust_tasks += 1
                    settled_cost += c
                    settled_payout += p
                elif "和局" in st or "结束" in st:
                    tie_tasks += 1
                    settled_cost += c
                    settled_payout += p
                else:
                    pending_rounds_count += 1
                    pending_cost += c

        actual_net_pnl = total_payout - total_cost
        settled_only_pnl = settled_payout - settled_cost

        self.lbl_live_cost.setText(f"{total_cost:,} 元")
        self.lbl_live_cost.setToolTip(
            f"实盘累计投入: {total_cost:,} 元 (已结轮次本金: {settled_cost:,} 元 + 在途未开奖本金: {pending_cost:,} 元)"
        )
        self.lbl_live_win.setText(f"{total_payout:,} 元")
        self.lbl_live_pnl.setToolTip(
            f"实盘净盈亏: 返还 {total_payout:,} 元 - 累计投入 {total_cost:,} 元 = {actual_net_pnl:+,} 元\n"
            f"已结轮次盈亏: {settled_only_pnl:+,} 元 | 在途未结算本金: {pending_cost:,} 元"
        )

        pnl_sign = "+" if actual_net_pnl > 0 else ""
        self.lbl_live_pnl.setText(f"{pnl_sign}{actual_net_pnl:,} 元")
        self.lbl_live_pnl.setStyleSheet(
            f"font-size: 16px; font-weight: bold; border: none; background: transparent; "
            f"color: {'#10B981' if actual_net_pnl >= 0 else '#F87171'};"
        )

        roi_val = (actual_net_pnl / total_cost * 100.0) if total_cost > 0 else 0.0
        self.lbl_live_roi.setText(f"{roi_val:+.1f}%")
        self.lbl_live_roi.setToolTip(f"公式: ({total_payout:,} - {total_cost:,}) ÷ {total_cost:,} × 100% = {roi_val:+.2f}%")
        self.lbl_live_roi.setStyleSheet(
            f"font-size: 16px; font-weight: bold; border: none; background: transparent; "
            f"color: {'#10B981' if roi_val >= 0 else '#F87171'};"
        )

        effective_plans = 0
        if not report_df.empty:
            for _, t in report_df.iterrows():
                st = str(t["status"])
                c = to_int(t["accum_cost"])
                if "和局" in st or "结束" in st:
                    continue
                if c > 0 or ("已中奖" in st or "胜出" in st or "断缆" in st):
                    effective_plans += 1

        if effective_plans > 0:
            win_rate = (win_tasks / effective_plans * 100.0)
            self.lbl_live_winrate.setText(f"{win_rate:.1f}% ({win_tasks}/{effective_plans}轮)")
            self.lbl_live_winrate.setToolTip(
                f"已投入计划共 {effective_plans} 轮（已胜出 {win_tasks} 轮 / 断缆 {bust_tasks} 轮 / 进行中 {pending_rounds_count} 轮）"
            )
        elif tie_tasks > 0:
            self.lbl_live_winrate.setText("⏸ 仅和局")
            self.lbl_live_winrate.setToolTip(f"和局退本 {tie_tasks} 轮")
        else:
            self.lbl_live_winrate.setText("0.0% (0/0轮)")
            self.lbl_live_winrate.setToolTip("暂无已确认投入的计划轮次")

        self.lbl_live_busts.setText(f"{bust_tasks} 轮")
        self.lbl_live_busts.setToolTip(f"实际触及最大追号期数未中并触发断缆止损的轮次: {bust_tasks} 轮")

        if not report_df.empty:
            category_stats = {}
            for _, t in report_df.iterrows():
                s_key = self._derive_strategy_eval_key(t)
                if s_key not in category_stats:
                    category_stats[s_key] = {
                        "total_plans": 0, "exec_periods": 0, "settled": 0, "win": 0, "loss": 0, "tie": 0, "pending": 0,
                        "cost": 0, "payout": 0, "settled_cost": 0, "settled_payout": 0, "pending_cost": 0
                    }
                category_stats[s_key]["total_plans"] += 1
                status = str(t.get("status", ""))
                c = to_int(t.get("accum_cost", 0))
                p = to_int(t.get("total_payout", 0))
                cur_s = int(t.get("current_step", 1))
                stages = int(t.get("stages", 3))

                if "已中奖" in status or "胜出" in status:
                    task_periods = cur_s
                elif "断缆" in status:
                    task_periods = stages
                elif "和局" in status or "结束" in status:
                    task_periods = cur_s
                else:
                    task_periods = cur_s if "已确认" in status else max(0, cur_s - 1)

                category_stats[s_key]["exec_periods"] += task_periods
                category_stats[s_key]["cost"] += c
                category_stats[s_key]["payout"] += p

                if "已中奖" in status or "胜出" in status:
                    category_stats[s_key]["settled"] += 1
                    category_stats[s_key]["win"] += 1
                    category_stats[s_key]["settled_cost"] += c
                    category_stats[s_key]["settled_payout"] += p
                elif "断缆" in status:
                    category_stats[s_key]["settled"] += 1
                    category_stats[s_key]["loss"] += 1
                    category_stats[s_key]["settled_cost"] += c
                    category_stats[s_key]["settled_payout"] += p
                elif "和局" in status or "结束" in status:
                    category_stats[s_key]["tie"] += 1
                    category_stats[s_key]["settled_cost"] += c
                    category_stats[s_key]["settled_payout"] += p
                else:
                    category_stats[s_key]["pending"] += 1
                    category_stats[s_key]["pending_cost"] += c

            for s_key, cdata in category_stats.items():
                r = self.tbl_plan_eval.rowCount()
                self.tbl_plan_eval.insertRow(r)

                total_rounds_cnt = cdata["total_plans"]
                exec_periods_cnt = cdata["exec_periods"]
                settled_rounds = cdata["settled"]
                pending_rounds = cdata["pending"]
                tie_rounds = cdata["tie"]

                round_col_txt = f"{total_rounds_cnt} 轮 ({exec_periods_cnt}期)"
                round_tip = (
                    f"共 {total_rounds_cnt} 个追号单据 (合计已投 {exec_periods_cnt} 期)\n"
                    f"胜出: {cdata['win']}轮 | 断缆: {cdata['loss']}轮 | 和局: {tie_rounds}轮 | 待开在途: {pending_rounds}轮"
                )

                if settled_rounds == 0 and pending_rounds > 0:
                    wr_item = create_centered_item("⏳ 待开奖", "#38BDF8", True)
                    pnl_item = create_centered_item("⏳ 待开奖", "#FBBF24", True)
                    eval_rating = "🔄 追号进行中 (等待开奖)"
                    r_color = "#38BDF8"
                elif settled_rounds == 0 and pending_rounds == 0:
                    c_pnl = cdata["settled_payout"] - cdata["settled_cost"]
                    wr_item = create_centered_item("⏸ 和局退本", "#94A3B8", True)
                    pnl_color = "#10B981" if c_pnl >= 0 else "#F87171"
                    pnl_item = create_centered_item(f"{c_pnl:+,} 元", pnl_color, True)
                    eval_rating = "⏸ 和局退本已结算"
                    r_color = "#94A3B8"
                else:
                    c_wr = (cdata["win"] / settled_rounds * 100)
                    c_pnl = cdata["settled_payout"] - cdata["settled_cost"]

                    wr_txt = f"{c_wr:.1f}% ({cdata['win']}/{settled_rounds})"
                    if pending_rounds > 0:
                        wr_txt += f" +{pending_rounds}待开"
                    wr_item = create_centered_item(wr_txt, "#10B981" if c_wr >= 60 else "#F87171", True)

                    pnl_color = "#10B981" if c_pnl >= 0 else "#F87171"
                    pnl_txt = f"{c_pnl:+,} 元"
                    if pending_rounds > 0:
                        pnl_txt += f" (在途{cdata['pending_cost']}元)"
                    pnl_item = create_centered_item(pnl_txt, pnl_color, True)

                    if c_wr >= 85 and c_pnl > 0:
                        eval_rating = "⭐⭐⭐⭐⭐ 卓越收益型"; r_color = "#10B981"
                    elif c_wr >= 70 or c_pnl >= 0:
                        eval_rating = "⭐⭐⭐⭐ 防守稳健型"; r_color = "#38BDF8"
                    elif c_wr >= 50:
                        eval_rating = "⭐⭐⭐ 震荡平衡型"; r_color = "#FBBF24"
                    else:
                        eval_rating = "⭐⭐ 高度警惕/断缆偏高"; r_color = "#F87171"

                item_key = create_centered_item(s_key, None, True)
                item_rounds = create_centered_item(round_col_txt)
                item_rounds.setToolTip(round_tip)
                item_cost = create_centered_item(f"{cdata['cost']:,} 元")
                item_cost.setToolTip(f"已结本金: {cdata['settled_cost']:,} 元 | 在途本金: {cdata['pending_cost']:,} 元 | 返还: {cdata['payout']:,} 元")

                self.tbl_plan_eval.setItem(r, 0, item_key)
                self.tbl_plan_eval.setItem(r, 1, item_rounds)
                self.tbl_plan_eval.setItem(r, 2, create_centered_item(f"{cdata['win']} 轮"))
                self.tbl_plan_eval.setItem(r, 3, wr_item)
                self.tbl_plan_eval.setItem(r, 4, item_cost)
                self.tbl_plan_eval.setItem(r, 5, pnl_item)
                self.tbl_plan_eval.setItem(r, 6, create_centered_item(eval_rating, r_color, True))

        active_live_df = LottoDatabase.get_live_bets(src, only_active=True)
        pending_tasks = []
        compact_btn_style = "font-size: 11px; padding: 2px 8px;"

        for _, task in active_live_df.iterrows():
            r = self.tbl_live_bets.rowCount()
            self.tbl_live_bets.insertRow(r)
            task_id = task["id"]
            status = str(task["status"])
            cost = to_int(task["accum_cost"])
            payout = to_int(task["total_payout"])

            start_p = int(task["start_period"])
            cur_s = max(1, int(task["current_step"]))
            stages = int(task["stages"])
            cur_eval_period = start_p + (cur_s - 1)
            codes_list = json.loads(task["target_codes"]) if task["target_codes"] else []
            codes_str = ", ".join(str(n).zfill(2) for n in sorted(codes_list))
            task_name_str = str(task["task_name"])

            self.tbl_live_bets.setItem(r, 0, create_centered_item(f"#{task_id}"))
            self.tbl_live_bets.setItem(r, 1, create_centered_item(str(task["create_time"])[:16]))

            target_display = f"{task_name_str} (共{len(codes_list)}码)" if codes_list else task_name_str
            item_target = create_centered_item(target_display, "#FBBF24", True)
            item_target.setToolTip(f"{task_name_str}\n涵盖号码 ({len(codes_list)}码): {codes_str}")
            self.tbl_live_bets.setItem(r, 2, item_target)

            self.tbl_live_bets.setItem(r, 3, create_centered_item(f"第 {cur_s}/{stages} 期"))
            self.tbl_live_bets.setItem(r, 4, create_centered_item(f"第 {cur_eval_period} 期", "#38BDF8", True))

            step_bets = [to_int(x, 1) for x in json.loads(task["step_bets"])] if task["step_bets"] else [10]
            c_idx = min(cur_s, len(step_bets))
            c_bet = step_bets[c_idx - 1]
            self.tbl_live_bets.setItem(r, 5, create_centered_item(f"{c_bet}元/码"))
            self.tbl_live_bets.setItem(r, 6, create_centered_item(f"{cost}元"))
            self.tbl_live_bets.setItem(r, 7, create_centered_item(f"{payout}元", "#10B981" if payout > 0 else None))

            st_color = "#10B981" if ("胜出" in status or "已中奖" in status) else ("#F87171" if "断缆" in status else ("#94A3B8" if "和局" in status or "结束" in status else "#FBBF24"))
            item_status = create_centered_item(status, st_color, True)
            item_status.setToolTip(status)
            self.tbl_live_bets.setItem(r, 8, item_status)

            if "已中奖" in status or "胜出" in status:
                btn_op = QPushButton("✔ 中奖归档")
                btn_op.setObjectName("btn_action")
                btn_op.setFixedHeight(26)
                btn_op.setMinimumWidth(116)
                btn_op.setStyleSheet(compact_btn_style)
                btn_op.clicked.connect(lambda chk, tid=task_id: self.close_and_archive_task(tid, is_win=True))
                w_op = QWidget()
                h_op = QHBoxLayout(w_op)
                h_op.setContentsMargins(4, 3, 4, 3)
                h_op.addWidget(btn_op)
                self.tbl_live_bets.setCellWidget(r, 9, w_op)
            elif "断缆" in status or "结束" in status:
                btn_op = QPushButton("❌ 确认关闭")
                btn_op.setObjectName("btn_danger")
                btn_op.setFixedHeight(26)
                btn_op.setMinimumWidth(116)
                btn_op.setStyleSheet(compact_btn_style)
                btn_op.clicked.connect(lambda chk, tid=task_id: self.close_and_archive_task(tid, is_win=False))
                w_op = QWidget()
                h_op = QHBoxLayout(w_op)
                h_op.setContentsMargins(4, 3, 4, 3)
                h_op.addWidget(btn_op)
                self.tbl_live_bets.setCellWidget(r, 9, w_op)
            elif "和局" in status:
                btn_op = QPushButton("⏸ 和局归档")
                btn_op.setObjectName("btn_secondary")
                btn_op.setFixedHeight(26)
                btn_op.setMinimumWidth(116)
                btn_op.setStyleSheet(compact_btn_style)
                btn_op.clicked.connect(lambda chk, tid=task_id: self.close_and_archive_task(tid, is_win=True))
                w_op = QWidget()
                h_op = QHBoxLayout(w_op)
                h_op.setContentsMargins(4, 3, 4, 3)
                h_op.addWidget(btn_op)
                self.tbl_live_bets.setCellWidget(r, 9, w_op)
            elif "待确认" in status:
                btn_op = QPushButton(f"确认第 {cur_s} 期下注")
                btn_op.setObjectName("btn_action")
                btn_op.setFixedHeight(26)
                btn_op.setMinimumWidth(124)
                btn_op.setStyleSheet(compact_btn_style)
                btn_op.clicked.connect(lambda chk, tid=task_id, t_row=task: self.confirm_single_step_live(tid, t_row))
                w_op = QWidget()
                h_op = QHBoxLayout(w_op)
                h_op.setContentsMargins(4, 3, 4, 3)
                h_op.addWidget(btn_op)
                self.tbl_live_bets.setCellWidget(r, 9, w_op)
                pending_tasks.append(f"单号 #{task_id} [{task['task_name']}] 第 {cur_s} 期 (目标: 第 {cur_eval_period} 期): 单码 {c_bet} 元")
            elif "已确认下注" in status:
                self.tbl_live_bets.setItem(r, 9, create_centered_item(f"⏳ 第 {cur_s} 期已投注待开奖", "#38BDF8"))
            else:
                self.tbl_live_bets.setItem(r, 9, create_centered_item("计划已结束", "#94A3B8"))

            btn_delete = QPushButton("🗑️ 删除")
            btn_delete.setObjectName("btn_danger")
            btn_delete.setFixedHeight(26)
            btn_delete.setMinimumWidth(74)
            btn_delete.setStyleSheet("font-size: 11px; padding: 2px 6px;")
            btn_delete.clicked.connect(lambda chk, tid=task_id, tname=task['task_name']: self.delete_live_task(tid, tname))
            w_del = QWidget()
            h_del = QHBoxLayout(w_del)
            h_del.setContentsMargins(4, 3, 4, 3)
            h_del.addWidget(btn_delete)
            self.tbl_live_bets.setCellWidget(r, 10, w_del)

        if pending_tasks:
            self.lbl_next_bet_prompt.setText("🔔 【下期逐期确认指令提示】:\n" + "\n".join(pending_tasks))
        else:
            self.lbl_next_bet_prompt.setText("当前暂无待确认的追号计划。已中奖或断缆单据点击操作列可消除挂单并完整保留收益！")


    def close_and_archive_task(self, task_id, is_win=True):
        action_name = "归档结算" if is_win else "止损关闭"
        reply = QMessageBox.question(
            self, f"{action_name}确认",
            f"确定对单号 #{task_id} 执行【{action_name}】？\n\n"
            f"✔ 当前挂单将从实盘跟踪明细中清除移除；\n"
            f"✔ 该单累计本金投入与最终盈亏数据将永久汇总在【实战战报大盘】中。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            LottoDatabase.archive_live_bet(task_id)
            self.render_live_battle_board()
            self.render_zone_analytics()
            self.trigger_background_analytics()
            QMessageBox.information(self, "操作成功", f"单号 #{task_id} 挂单已成功关闭，战报统计已全额结算并更新！")


    def confirm_single_step_live(self, task_id, task_data):
        step_bets = [to_int(x, 1) for x in json.loads(task_data["step_bets"])] if task_data["step_bets"] else [10]
        codes = json.loads(task_data["target_codes"]) if task_data["target_codes"] else []
        cur_s = max(1, int(task_data["current_step"]))
        bet = step_bets[min(cur_s - 1, len(step_bets) - 1)]
        cost = bet * len(codes)
        accum_cost = to_int(task_data["accum_cost"]) + cost

        reply = QMessageBox.question(
            self, "逐期跟投确认",
            f"确认跟投单号 #{task_id} 的【第 {cur_s} 期】下注？\n"
            f"● 单码注额: {bet} 元\n"
            f"● 当期投入资金: {cost} 元 (累计投入: {accum_cost} 元)\n"
            f"(确认后仅激活第 {cur_s} 期，下一期仍需开出未中后再次确认)",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            LottoDatabase.update_live_bet(task_id, {
                "accum_cost": accum_cost,
                "status": f"第 {cur_s} 期已确认下注 (等待开奖)"
            })
            self.auto_verify_live_bets()


    def delete_live_task(self, task_id, task_name):
        reply = QMessageBox.question(
            self, "删除确认",
            f"确定要删除实战计划单据 #{task_id} 【{task_name}】 吗？\n删除后不可恢复！",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No, QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            LottoDatabase.delete_live_bet(task_id)
            self.render_live_battle_board()
            self.render_zone_analytics()
            self.trigger_background_analytics()


    def _model_display_kind(self, model):
        """判定模型展示口径：'zodiac'=生肖，'num'=号码。
        【问题2修复】口径统一原则：只有核心预测算法（run_prediction 原生返回生肖）是生肖口径；
        其余所有模型（含五行形态/生肖分区/家禽野兽等多维形态）在高维表/追号里本质都是号码集合，
        预测页必须与多维表显示一致——显示号码，禁止把号码模型反推成生肖。"""
        if not model:
            return "num"
        cat = model.get("cat", "")
        if cat == UnifiedModelRegistry.CAT_CORE:
            return "zodiac"
        return "num"

    @staticmethod
    def _codes_to_zodiacs(codes, cnt, z_to_nums):
        """号码集合→生肖：优先取被号码集合完整覆盖的生肖，再按交集大小补足到 cnt 个。"""
        codes = set(codes or [])
        full, partial = [], []
        for z, nums in z_to_nums.items():
            ns = set(nums or [])
            if not ns:
                continue
            inter = len(ns & codes)
            if inter == len(ns):
                full.append((z, len(ns)))
            elif inter > 0:
                partial.append((inter, len(ns), z))
        picked = [z for z, _ in sorted(full, key=lambda x: -x[1])[:cnt]]
        partial.sort(key=lambda x: (-x[0], -x[1]))
        for _, _, z in partial:
            if len(picked) >= cnt:
                break
            picked.append(z)
        return picked

    @staticmethod
    def _zodiac_mapping(df):
        latest_date = str(df.iloc[0].get("开奖时间", "") or "")
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(latest_date)
        return ZodiacCalendarEngine.build_zodiac_mapping(head_z)

    def exec_prediction(self):
        """【问题3修复】仅按当前下拉选中的模型生成预测：号码型显示号码、生肖型显示生肖，
        不再把全部模型统一反推成生肖（避免看起来“全部模型都生成生效”）。"""
        if self.filtered_df is None or self.filtered_df.empty:
            QMessageBox.information(self, "提示", "数据库无数据，请先同步开奖数据！")
            return

        cnt = int(self.sb_z_count.currentText().replace("肖", ""))
        lock = self.chk_lock_head.isChecked()
        pos = self.cb_pos.currentText()
        _, z_to_nums = self._zodiac_mapping(self.filtered_df)
        _ModelCtx.df = self.filtered_df

        model = self._current_algo_model()
        if not model:
            QMessageBox.information(self, "提示", "请选择一个有效的算法模型！")
            return

        kind = self._model_display_kind(model)
        model_name = model.get("name", "")
        picks, codes = [], set()

        if model.get("cat") == UnifiedModelRegistry.CAT_CORE:
            # 核心预测算法：run_prediction 原生返回生肖
            idx = int(model["id"].split("_")[1])
            picks = AnalyticsEngine.run_prediction(self.filtered_df, idx, cnt, lock, pos) or []
            for z in picks:
                codes |= set(z_to_nums.get(z, []))
        else:
            # 其他模型：取该模型自己的号码集合
            try:
                codes = set(model["_codes_fn"](self.filtered_df) or set())
            except Exception:
                codes = set()

        if not codes and not picks:
            QMessageBox.information(self, "提示", "该模型暂无法生成预测，请更换模型或先同步数据！")
            return

        if kind == "zodiac":
            # 生肖型：核心算法用原生生肖，其余按号码完整覆盖反查生肖
            if not picks:
                picks = self._codes_to_zodiacs(codes, cnt, z_to_nums)
            if not picks:
                picks = self._model_codes_to_zodiacs(model, cnt, z_to_nums)
            self.current_picks = list(picks)
        else:
            # 【问题1修复】号码型：current_picks 必须清空，追号链路禁止再回退到生肖
            self.current_picks = []

        self.current_codes = set(codes)
        # 记录本次预测口径，供追号页/下发实战看板保持同一口径（勾稽不失真）
        self.current_pred_kind = kind
        self.current_pred_model = model
        # 【问题2修复】统一渲染：号码型显示模型原生号码全集，生肖型显示生肖，绝不显示"焦点模型覆盖N码"摘要
        self._paint_pred_card(model, codes, picks, kind, title_prefix="🎯")
        kind_txt = "生肖口径" if kind == "zodiac" else "号码口径"
        self.lbl_status.setText(f"● 已按【{model_name[:20]}】生成预测（{kind_txt}，仅该模型生效）")

    def _paint_pred_card(self, model, codes, picks=None, kind=None, title_prefix="🎯", extra_note=""):
        """统一预测卡片渲染：号码型→显示该模型原生号码全集；生肖型→显示生肖。
        exec_prediction / 焦点联动 / 一键跟投 共用，保证显示口径一致、不再出现空壳摘要。"""
        if not hasattr(self, "lbl_pred_line1"):
            return
        codes = sorted(set(codes or []))
        picks = list(picks or [])
        kind = kind or self._model_display_kind(model)
        model_name = model.get("name", "") if isinstance(model, dict) else str(model)
        short = model.get("short", "") if isinstance(model, dict) else ""
        if self.raw_full_df is not None and not self.raw_full_df.empty:
            _, z_to_nums = self._zodiac_mapping(self.raw_full_df)
        else:
            z_to_nums = {}

        if kind == "zodiac":
            if not picks:
                picks = self._codes_to_zodiacs(codes, int(self.sb_z_count.currentText().replace("肖", ""))
                                               if hasattr(self, "sb_z_count") else 6, z_to_nums)
            total_codes = sum(len(z_to_nums.get(z, [])) for z in picks) or len(codes)
            display = "  ·  ".join(picks) if picks else "（暂无生肖）"
            detail = f"{len(picks)} 肖 · 覆盖 {total_codes} 码"
        else:
            total_codes = len(codes)
            # 号码型：显示模型原生号码全集（每 12 个换行，全尺寸下完整可读）
            if codes:
                lines = ["  ".join(f"{n:02d}" for n in codes[i:i + 12]) for i in range(0, len(codes), 12)]
                display = "\n" + "\n".join(lines)
            else:
                display = "（暂无号码）"
            detail = f"{total_codes} 码 · {short or model_name[:20]}"

        self.lbl_pred_line1.setWordWrap(True)
        self.lbl_pred_line1.setText(f"{title_prefix}{display}")
        if self.raw_full_df is not None and not self.raw_full_df.empty and codes:
            ev = UnifiedModelRegistry.evaluate_codes(set(codes), self.raw_full_df, span=90)
            stat = (f"开出概率 {ev['prob']}%  |  命中率 {ev['hit_rate']}%  |  "
                    f"当前遗漏 {ev['omission']}期  |  均遗漏 {ev['avg_om']}期")
        else:
            stat = ""
        kind_txt = "生肖口径" if kind == "zodiac" else "号码口径"
        self.lbl_pred_line2.setWordWrap(True)
        self.lbl_pred_line2.setText(f"📦 {model_name[:24]} | {kind_txt} | {detail}{(' | ' + stat) if stat else ''}{extra_note}")
        self.lbl_pred_line2.setStyleSheet(
            "font-size: 13px; color: #38BDF8; font-weight: bold; border: none; background: transparent;")

    def _sync_prediction_from_model(self, model, codes):
        """【勾稽】一键跟投：把模型号码同步到预测展示区（焦点→预测→追号 全链一致）。"""
        codes = sorted(set(codes or []))
        if not codes:
            return
        kind = self._model_display_kind(model)
        self.current_codes = set(codes)
        # 记录口径并同步 picks：号码型必须清空生肖，追号链路才不会回退（勾稽一致）
        self.current_pred_kind = kind
        self.current_pred_model = model
        if self.filtered_df is not None and not self.filtered_df.empty:
            _, z_to_nums = self._zodiac_mapping(self.filtered_df)
        else:
            z_to_nums = {}
        cnt = int(self.sb_z_count.currentText().replace("肖", "")) if hasattr(self, "sb_z_count") else 6
        if kind == "zodiac":
            self.current_picks = self._codes_to_zodiacs(codes, cnt, z_to_nums)
        else:
            self.current_picks = []
        self._paint_pred_card(model, codes, self.current_picks, kind,
                              title_prefix="🎯", extra_note=" | 焦点联动")

    def _current_algo_model(self):
        """根据 cb_algo 当前选项返回统一模型记录"""
        name = self.cb_algo.currentText() if hasattr(self, "cb_algo") else ""
        if not hasattr(self, "_model_catalog") or not self._model_catalog:
            try:
                self._model_catalog = UnifiedModelRegistry.build_catalog(self.raw_full_df)
            except Exception:
                return None
        for m in self._model_catalog:
            if m["name"] == name:
                return m
        return None

    @staticmethod
    def _model_codes_to_zodiacs(model, cnt, z_to_nums):
        """把模型号码集合映射为覆盖度最高的 cnt 个生肖"""
        if not model:
            return []
        try:
            from_app = getattr(_ModelCtx, "df", None)
            codes = model["_codes_fn"](from_app) if from_app is not None else set()
        except Exception:
            codes = set()
        if not codes:
            codes = set(range(1, 50))
        z_score = {z: len(set(nums) & codes) for z, nums in z_to_nums.items()}
        top = sorted(z_score.items(), key=lambda x: x[1], reverse=True)[:cnt]
        return [z for z, sc in top if sc > 0]

    def run_allmodel_reverse_backtest(self):
        """【需求6】对全站算法模型逐一做反向买补集统计分析与回测"""
        if not hasattr(self, "tbl_allmodel_reverse_bt"):
            return
        if self.raw_full_df is None or self.raw_full_df.empty:
            QMessageBox.information(self, "提示", "请先同步开奖数据！")
            return
        def fill():
            self.tbl_allmodel_reverse_bt.setRowCount(0)
            _odds = self.get_odds()
            rows = UnifiedModelRegistry.evaluate_all(self.raw_full_df, span=90)
            ranked = []
            for m in rows:
                codes = m.get("codes") or set()
                if not codes:
                    continue
                comp = set(range(1, 50)) - codes  # 反向买补集
                ev_rev = UnifiedModelRegistry.evaluate_codes(comp, self.raw_full_df, span=90)
                k = max(1, len(comp))
                # 【勾稽修正 2026-12-18】反向命中率≈1−正向命中率，只是"补集买得多"的数学结果，
                # 与盈利无关。改用反买净ROI衡量真实收益，与全站AI回测ROI口径一致。
                hr = ev_rev["hit_rate"] / 100.0
                roi = (hr * (_odds / k - 1.0) - (1.0 - hr)) * 100.0
                ranked.append((m, ev_rev, k, roi))
            # 按反买净ROI降序（真实收益口径），不再按覆盖率虚高的命中率
            ranked.sort(key=lambda x: x[3], reverse=True)
            for m, rev, k, roi in ranked:
                r = self.tbl_allmodel_reverse_bt.rowCount()
                self.tbl_allmodel_reverse_bt.insertRow(r)
                self.tbl_allmodel_reverse_bt.setItem(r, 0, create_centered_item(m["name"], "#F1F5F9", True))
                self.tbl_allmodel_reverse_bt.setItem(r, 1, create_centered_item(m["cat"], "#94A3B8"))
                self.tbl_allmodel_reverse_bt.setItem(r, 2, create_centered_item(f"{m['hit_rate']}%"))
                rev_color = "#10B981" if roi >= 20 else ("#FBBF24" if roi >= 0 else "#64748B")
                cov_it = create_centered_item(f"{rev['hit_rate']}%", rev_color, True)
                cov_it.setToolTip(f"补集覆盖 {k} 码 ÷ 49；反向命中率≈1−正向命中率，仅代表覆盖面，不代表盈利")
                self.tbl_allmodel_reverse_bt.setItem(r, 3, cov_it)
                self.tbl_allmodel_reverse_bt.setItem(r, 4, create_centered_item(f"{rev['omission']}期"))
                grade = ("⭐⭐⭐ 强反买" if roi >= 30 else ("⭐⭐ 可关注" if roi >= 10 else "⭐ 谨慎"))
                roi_it = create_centered_item(f"{roi:+.1f}% {grade}", rev_color, True)
                roi_it.setToolTip(f"反买净ROI=命中率×({_odds}/{k}−1)−(1−命中率)；覆盖{k}码")
                self.tbl_allmodel_reverse_bt.setItem(r, 5, roi_it)
                btn = QPushButton("📋 复制补集")
                btn.setObjectName("btn_secondary")
                btn.setFixedHeight(24)
                comp_sorted = sorted(set(range(1, 50)) - (m.get("codes") or set()))
                btn.clicked.connect(lambda chk, c=comp_sorted: self.copy_codes_to_clipboard(", ".join(str(n).zfill(2) for n in c)))
                w = QWidget(); h = QHBoxLayout(w); h.setContentsMargins(3,2,3,2); h.addWidget(btn)
                self.tbl_allmodel_reverse_bt.setCellWidget(r, 6, w)
            # 顶部摘要：按真实反买净ROI排序，并点明命中率只是补集覆盖
            best = ranked[:3]
            if best:
                txt = "🌐 全站反买 Top3（按反买净ROI排序；反向命中率仅代表补集覆盖≠盈利）➔ " + "  |  ".join(
                    f"{mm['short']}(净ROI{rr:+.1f}% / 覆盖{kk}码 / 命中{ee['hit_rate']}%)" for mm, ee, kk, rr in best)
                self.lbl_allmodel_bt_summary.setText(txt)
        fast_fill_table(self.tbl_allmodel_reverse_bt, fill)

    def render_allmodel_top3_panel(self, tbl, lbl, title="全站模型", metric="prob"):
        """需求7/8/9：三页各自真实口径的全站模型 Top3（roi/monthly/pnl/prob）。"""
        if tbl is None or self.raw_full_df is None or self.raw_full_df.empty:
            return
        def fill():
            tbl.setRowCount(0)
            odds = self.get_current_odds()
            top = UnifiedModelRegistry.rank_by(self.raw_full_df, metric=metric, n=3, span=90, odds=odds)
            if not top:
                lbl.setText("⚠ 暂无可评估的全站模型数据")
                return
            medals = ["🥇 冠军", "🥈 亚军", "🥉 季军"]
            mlabel = top[0].get("metric_label", "值")
            names = []
            for i, m in enumerate(top):
                r = tbl.rowCount()
                tbl.insertRow(r)
                tbl.setItem(r, 0, create_centered_item(medals[i], "#FBBF24", True))
                tbl.setItem(r, 1, create_centered_item(m["name"], "#F1F5F9", True))
                tbl.setItem(r, 2, create_centered_item(m["cat"], "#818CF8"))
                val = m.get("metric_val", 0)
                v_color = "#10B981" if val >= (0 if metric == "pnl" else 40) else "#FBBF24"
                tbl.setItem(r, 3, create_centered_item(f"{val}{mlabel}", v_color, True))
                tbl.setItem(r, 4, create_centered_item(f"概率{m['prob']}% / 遗漏{m['omission']}期"))
                grade = "⭐⭐⭐ 强烈推荐" if i == 0 else ("⭐⭐ 稳健优选" if i == 1 else "⭐ 关注")
                tbl.setItem(r, 5, create_centered_item(grade, v_color, True))
                names.append(f"{medals[i][0]}{m['short']}({val}{mlabel})")
            lbl.setText(f"🏆 {title} Top3（口径:{mlabel}）➔ " + "  |  ".join(names))
        fast_fill_table(tbl, fill)

    def _top5_copy_codes(self, model, codes):
        """Top5复制号码：仅复制该模型号码到剪贴板并同步焦点，不跳转页面。"""
        if not codes:
            QMessageBox.information(self, "提示", "该模型暂无可用号码！")
            return
        target_str = ", ".join(str(n).zfill(2) for n in codes)
        try:
            QApplication.clipboard().setText(target_str)
        except Exception:
            pass
        try:
            self.set_focus_model(model)  # 勾稽：复制同时驱动全站高亮联动
        except Exception:
            pass
        if hasattr(self, "lbl_status"):
            self.lbl_status.setText(
                f"● 【{model.get('short', model.get('name', ''))[:16]}】{len(codes)}码已复制到剪贴板（全站已联动高亮）")

    def _top5_quick_bet(self, model, codes):
        """全站Top5一键跟投：设为焦点→同步预测→复制号码→跳转预测页，全站联动。"""
        if not codes:
            QMessageBox.information(self, "提示", "该模型暂无可用号码！")
            return
        # 1) 设为全局焦点，驱动全站联动
        self.set_focus_model(model)
        # 2) 同步选肖数后，用统一口径把模型号码写入预测区（号码型显号码/生肖型显生肖）
        try:
            if hasattr(self, "sb_z_count"):
                target = f"{max(3, min(8, len(codes)))}肖"
                idx = self.sb_z_count.findText(target)
                if idx >= 0:
                    self.sb_z_count.setCurrentIndex(idx)
        except Exception:
            pass
        self._sync_prediction_from_model(model, codes)
        # 3) 复制号码
        target_str = ", ".join(str(n).zfill(2) for n in codes)
        self.copy_codes_to_clipboard(target_str)
        self.lbl_status.setText(
            f"● 【{model.get('short', '')}】已设为焦点并同步预测 · {len(codes)}码已复制")
        # 4) 跳转到预测页（数据池页含预测卡片）
        try:
            self.goto_page("tab_pool")
        except Exception:
            pass

    def render_allmodel_reference(self):
        """【需求3】全站70模型基础数据全参考：与全站遗漏表共用统一评估口径
        （evaluate_all → 命中率/当前遗漏/平均遗漏/历史极值遗漏/开出概率），
        覆盖全部70模型，并保留中出概率可穿透。"""
        if not hasattr(self, "tbl_rec_all") or self.raw_full_df is None or self.raw_full_df.empty:
            return
        def fill():
            tbl = self.tbl_rec_all
            tbl.setRowCount(0)
            span = self._get_rec_reference_span()
            rows = UnifiedModelRegistry.evaluate_all(self.raw_full_df, span=span)
            self.current_allmodel_ref_rows = rows
            # 【甄别】列出全站70模型中3期内开出概率最高者，作为Top-5交叉核验基准
            try:
                _best3 = UnifiedModelRegistry.best_prob3_row(self.raw_full_df, span=span, max_codes=30)
                if _best3:
                    self._model_p3_best = float(_best3.get("prob3", 0.0))
                    if hasattr(self, "lbl_all_hint"):
                        self.lbl_all_hint.setText(
                            f"📌 70模型3期基准(≤30码，剔除宽网)：{_best3.get('name','')} "
                            f"{self._model_p3_best:.1f}% ｜ 点击【开出概率】穿透逐期明细"
                        )
            except Exception:
                pass
            compact_style = "font-size: 11px; padding: 2px 6px;"
            for i, m in enumerate(rows):
                r = tbl.rowCount()
                tbl.insertRow(r)
                tbl.setItem(r, 0, create_centered_item(str(i + 1)))
                # 【需求】模型/维度自动换行：名称单元格开启 TextWordWrap，并按估算行数抬高行高
                name_item = create_centered_item(m["name"], "#F1F5F9", True)
                name_item.setTextAlignment(
                    Qt.AlignmentFlag.AlignCenter | Qt.AlignmentFlag.AlignVCenter | Qt.TextFlag.TextWordWrap
                )
                tbl.setItem(r, 1, name_item)
                try:
                    _name_len = len(m["name"])
                    _est_lines = max(1, (_name_len + 19) // 20)  # 列宽300px约每行20字
                    tbl.setRowHeight(r, max(34, 18 * _est_lines + 8))
                except Exception:
                    pass
                tbl.setItem(r, 2, create_centered_item(m["cat"], "#A78BFA"))
                codes = sorted(m.get("codes") or set())
                valid = m.get("valid", bool(codes))
                codes_str = ", ".join(str(n).zfill(2) for n in codes)
                label_txt = f"{codes_str} (共{len(codes)}码)" if valid else "— 无有效号码 —"
                marquee = MarqueeCodesLabel(label_txt, codes_str, "#FBBF24" if valid else "#64748B")
                try:
                    marquee.double_clicked.connect(self.copy_codes_to_clipboard)
                except Exception:
                    pass
                tbl.setCellWidget(r, 3, marquee)
                if not valid:
                    for c_i in range(4, 9):
                        tbl.setItem(r, c_i, create_centered_item("—", "#64748B"))
                else:
                    hr = m.get("hit_rate", 0.0)
                    hr_color = "#10B981" if hr >= 60 else ("#FBBF24" if hr >= 45 else "#94A3B8")
                    tbl.setItem(r, 4, create_centered_item(f"{hr}%", hr_color, True))
                    tbl.setItem(r, 5, create_centered_item(f"{m['omission']}期"))
                    tbl.setItem(r, 6, create_centered_item(f"{m['avg_om']}期"))
                    mm = max(1, m.get("max_miss", 1))
                    tbl.setItem(r, 7, create_centered_item(f"{mm}期", "#F87171", True))
                    p = m.get("prob", 0.0)
                    p3 = m.get("prob3", 0.0)
                    p_color = "#10B981" if p3 >= 70 else ("#FBBF24" if p3 >= 58 else "#94A3B8")
                    prob_item = create_centered_item(f"🔍 {p}% · 3期{p3}%", p_color, True)
                    prob_item.setToolTip(m.get("prob3_basis", ""))
                    tbl.setItem(r, 8, prob_item)
                # 快捷操作：复制号码 + 一键跟投（勾稽：焦点/预测/追号 全链一致）
                w_op = QWidget()
                h_op = QHBoxLayout(w_op)
                h_op.setContentsMargins(3, 2, 3, 2)
                h_op.setSpacing(5)
                btn_copy = QPushButton("📋 复制号码")
                btn_copy.setObjectName("btn_secondary")
                btn_copy.setFixedHeight(24)
                btn_copy.setMinimumWidth(82)
                btn_copy.setStyleSheet(compact_style)
                btn_copy.clicked.connect(lambda chk, c=codes, mm=m: self._top5_copy_codes(mm, c))
                h_op.addWidget(btn_copy)
                btn_bet = QPushButton("🎯 一键跟投")
                btn_bet.setObjectName("btn_action")
                btn_bet.setFixedHeight(24)
                btn_bet.setMinimumWidth(88)
                btn_bet.setStyleSheet(compact_style)
                btn_bet.clicked.connect(lambda chk, c=codes, mm=m: self._top5_quick_bet(mm, c))
                h_op.addWidget(btn_bet)
                tbl.setCellWidget(r, 9, w_op)
        fast_fill_table(self.tbl_rec_all, fill)

    def on_allmodel_ref_period_changed(self):
        """70模型参考表周期变化：仅按新窗口重算全站70模型，不触动Top-5全量推荐。"""
        try:
            self.render_allmodel_reference()
        except Exception:
            pass

    @staticmethod
    def _parse_span(txt):
        """健壮解析周期下拉文本为期数"""
        try:
            t = str(txt)
            if "全量" in t:
                return 100000
            m = re.search(r"(\d+)", t)
            return int(m.group(1)) if m else 90
        except Exception:
            return 90

    def render_unified_omission_table(self):
        """【需求3/问题2】渲染全站遗漏总表（统一口径，覆盖所有模型），带序号/总数/复制/一键跟投。"""
        if not hasattr(self, "tbl_unified_omission"):
            return
        def fill():
            tbl = self.tbl_unified_omission
            tbl.blockSignals(True)
            tbl.setRowCount(0)
            if self.raw_full_df is None or self.raw_full_df.empty:
                if hasattr(self, "lbl_omission_count"):
                    self.lbl_omission_count.setText("共 0 项（无数据）")
                tbl.blockSignals(False)
                return
            span_txt = self.cb_pool_span.currentText() if hasattr(self, "cb_pool_span") else "90期"
            span = self._parse_span(span_txt)
            rows = UnifiedModelRegistry.evaluate_all(self.raw_full_df, span=span)
            cat_cnt = {}
            for r in rows:
                cat_cnt[r["cat"]] = cat_cnt.get(r["cat"], 0) + 1
            if hasattr(self, "lbl_omission_count"):
                breakdown = " / ".join(f"{k}{v}" for k, v in cat_cnt.items())
                self.lbl_omission_count.setText(f"共 {len(rows)} 项（{breakdown}）")
            for r in rows:
                ri = tbl.rowCount()
                tbl.insertRow(ri)
                # 列0：序号（1..N，让读者直观看到模型/维度数量）
                tbl.setItem(ri, 0, create_centered_item(str(ri + 1), "#64748B", True))
                tbl.setItem(ri, 1, create_centered_item(r["name"], "#F1F5F9", True))
                tbl.setItem(ri, 2, create_centered_item(r["cat"], "#94A3B8"))
                om_color = "#F87171" if r["omission"] >= r["avg_om"] and r["avg_om"] > 0 else "#38BDF8"
                valid = r.get("valid", True)
                tbl.setItem(ri, 3, create_centered_item(f"{r['omission']}期" if valid else "—", om_color if valid else "#64748B", True))
                tbl.setItem(ri, 4, create_centered_item(f"{r['avg_om']}期" if valid else "—"))
                tbl.setItem(ri, 5, create_centered_item(f"{max(1, r['max_miss'])}期" if valid else "—"))
                p_color = "#10B981" if r["prob"] >= 70 else ("#FBBF24" if r["prob"] >= 58 else "#94A3B8")
                tbl.setItem(ri, 6, create_centered_item(f"{r['prob']}%", p_color, True))
                # 列7：快捷操作 = 复制号码 + 一键跟投（与预测/追号建立勾稽关系）
                w_op = QWidget()
                h_op = QHBoxLayout(w_op)
                h_op.setContentsMargins(2, 1, 2, 1)
                h_op.setSpacing(4)
                btn_copy = QPushButton("📋复制")
                btn_copy.setObjectName("btn_secondary")
                btn_copy.setFixedHeight(24)
                btn_copy.clicked.connect(lambda chk, mm=r: self._omission_copy_codes(mm))
                btn_bet = QPushButton("🎯跟投")
                btn_bet.setObjectName("btn_action")
                btn_bet.setFixedHeight(24)
                btn_bet.clicked.connect(lambda chk, mm=r: self._omission_quick_bet(mm))
                h_op.addWidget(btn_copy)
                h_op.addWidget(btn_bet)
                tbl.setCellWidget(ri, 7, w_op)
            tbl.blockSignals(False)
        fast_fill_table(self.tbl_unified_omission, fill)

    def _omission_copy_codes(self, model):
        """全站遗漏行【复制号码】：仅复制该模型号码，不触发全局焦点变更。"""
        codes = sorted(model.get("codes") or set())
        if not codes:
            self.lbl_status.setText("● 该模型暂无可复制号码")
            return
        QApplication.clipboard().setText(", ".join(str(n).zfill(2) for n in codes))
        self.lbl_status.setText(f"● 已复制【{model.get('name', '')[:20]}】号码 {len(codes)} 码")

    def _omission_quick_bet(self, model):
        """全站遗漏行【一键跟投】：设为焦点→同步预测下拉→同步选号→复制号码→跳追号页。"""
        codes = sorted(model.get("codes") or set())
        if not codes:
            QMessageBox.information(self, "提示", "该模型暂无可用号码，无法跟投！")
            return
        self.set_focus_model(model)  # 驱动全站联动（下拉/高亮/预测摘要）
        self._sync_prediction_from_model(model, codes)  # 勾稽：把模型号码写入预测区
        QApplication.clipboard().setText(", ".join(str(n).zfill(2) for n in codes))
        self.lbl_status.setText(
            f"● 【{model.get('short', model.get('name', ''))[:16]}】已设为焦点并同步预测 · {len(codes)}码已复制")
        try:
            self.goto_page("tab_plan")
        except Exception:
            pass

    def on_unified_omission_selected(self):
        """全站遗漏表选中行：设为全局焦点（复制/跟投由快捷操作按钮完成，避免选中即复制误触）。"""
        if not hasattr(self, "tbl_unified_omission"):
            return
        row = self.tbl_unified_omission.currentRow()
        if row < 0 or self.raw_full_df is None or self.raw_full_df.empty:
            return
        span_txt = self.cb_pool_span.currentText() if hasattr(self, "cb_pool_span") else "90期"
        span = self._parse_span(span_txt)
        rows = UnifiedModelRegistry.evaluate_all(self.raw_full_df, span=span)
        if row >= len(rows):
            return
        self.set_focus_model(rows[row])


    def apply_pred_to_chase_model(self):
        if self.filtered_df is None or self.filtered_df.empty:
            QMessageBox.information(self, "提示", "数据库无数据，请先同步开奖数据！")
            return

        self.exec_prediction()
        codes = sorted(getattr(self, "current_codes", None) or [])
        picks = getattr(self, "current_picks", None) or []
        if not codes and not picks:
            return
        stage_cnt = self.sp_chase_stages.value()
        kind = getattr(self, "current_pred_kind", "num")

        # 【问题1修复】勾稽一致：号码型模型追号页必须显示原生号码，不能再变成生肖
        _, z_to_nums = self._zodiac_mapping(self.filtered_df)
        if kind == "zodiac":
            if not codes:
                codes = sorted({n for z in picks for n in z_to_nums.get(z, [])})
            total_codes = len(codes)
            summary = f"{'-'.join(picks)} (共{total_codes}码)" if picks else f"{total_codes}码方案"
        else:
            # 号码型：summary 显示号码本身（每 12 个换行由 label 自动包裹，这里用空格分隔）
            total_codes = len(codes)
            code_str = "  ".join(f"{n:02d}" for n in codes[:24])
            if total_codes > 24:
                code_str += f" … 共{total_codes}码"
            summary = f"{code_str} (共{total_codes}码)" if codes else f"{total_codes}码方案"
        self.lbl_active_picks.setText(summary)
        self.active_codes_count = total_codes
        self.active_stages = stage_cnt

        self.update_chase_table()
        # 【勾稽】经"同步追号"入口进入追号页，来源为实时监控与智能选号页
        self._plan_return_source = "tab_pool"
        self.tabs.setCurrentWidget(self.tab_plan)


    def update_chase_table(self):
        codes = max(1, getattr(self, 'active_codes_count', 25))
        stages = max(1, getattr(self, 'active_stages', 3))
        target_p = self.sp_target_profit.value() if hasattr(self, 'sp_target_profit') else 500
        mode = self.cb_plan_mode.currentText()
        odds = self.get_current_odds()
        be_3 = AnalyticsEngine.calc_breakeven_3_rate(codes, odds)

        if hasattr(self, 'group_plan_box'):
            self.group_plan_box.setTitle(f"追号与对冲倍投参数 (1:{odds} 赔率动态精算 | 3期盈亏平衡门槛: {be_3:.1%})")

        cum_cost = 0
        step_bets = AnalyticsEngine.compute_adaptive_bets(10, codes, stages, odds, mode, target_profit=target_p)

        def fill_plan():
            nonlocal cum_cost
            self.tbl_plan.setRowCount(0)
            for s in range(1, stages + 1):
                bet = step_bets[s - 1]
                cur_cost = bet * codes
                cum_cost += cur_cost
                payout = bet * odds
                pnl = payout - cum_cost

                r = self.tbl_plan.rowCount()
                self.tbl_plan.insertRow(r)
                self.tbl_plan.setItem(r, 0, create_centered_item(f"第 {s} 期"))
                self.tbl_plan.setItem(r, 1, create_centered_item(f"{bet} 元/码", "#FBBF24", True))
                self.tbl_plan.setItem(r, 2, create_centered_item(f"{codes} 码"))
                self.tbl_plan.setItem(r, 3, create_centered_item(f"{cur_cost} 元"))
                self.tbl_plan.setItem(r, 4, create_centered_item(f"{cum_cost} 元"))
                self.tbl_plan.setItem(r, 5, create_centered_item(f"{payout} 元"))

                pnl_color = "#10B981" if pnl >= 0 else "#F87171"
                self.tbl_plan.setItem(r, 6, create_centered_item(f"{pnl:+d} 元", pnl_color, True))

                if "平注" in mode:
                    note = "零杠杆等额平注 (极端防爆仓)"
                elif "盈利型(递增" in mode:
                    if s == 1:
                        note = f"首期 {bet} 倍起投 (净利+{pnl}元)"
                    elif s == 2:
                        note = f"次期递增扩利 (净利+{pnl}元)"
                    else:
                        note = f"末期高倍收割 (净利+{pnl}元)"
                elif "盈利型(恒定" in mode:
                    note = f"恒定净利精算 (目标+{target_p}元)"
                elif "防守型" in mode:
                    if s == 1:
                        note = f"首期强攻主利 (目标+{max(1, to_int(target_p*0.85))}元)"
                    elif s == 2:
                        note = f"次期微利压本 (目标+{max(1, to_int(target_p*0.05))}元)"
                    else:
                        note = "零溢价精确保本撤退"
                else:
                    note = "动态精算"
                self.tbl_plan.setItem(r, 7, create_centered_item(note))

        fast_fill_table(self.tbl_plan, fill_plan)


    def execute_advanced_backtest(self):
        if self.raw_full_df is None or len(self.raw_full_df) < 5:
            QMessageBox.warning(self, "提示", "数据库样本过少，请先同步数据！")
            return

        period_limit = int(re.search(r'\d+', self.cb_bt_periods.currentText()).group(0))
        algo_idx = self.cb_bt_algo.currentIndex() + 1
        mode_text = self.cb_bt_mode.currentText()
        use_circuit_breaker = self.chk_circuit_breaker.isChecked()
        lock_head = self.chk_bt_lock_head.isChecked()
        cur_odds = self.get_current_odds()

        self.btn_run_bt.setEnabled(False)
        self.btn_run_bt.setText("⏳ 后台回测中...")
        self.lbl_status.setText("● 正在后台执行全量 Walk-Forward 回测，请稍候...")

        self._bt_req_id += 1
        req_id = self._bt_req_id

        if self.bt_worker and self.bt_worker.isRunning():
            self.bt_worker.requestInterruption()

        worker = BacktestWorkerThread(
            req_id, self.raw_full_df, period_limit, algo_idx, mode_text, lock_head, use_circuit_breaker, cur_odds
        )
        self.bt_worker = worker
        self._track_worker(worker)
        worker.bt_finished.connect(self._on_backtest_done)
        worker.error_occurred.connect(self._on_backtest_error)
        worker.start()


    def _on_backtest_error(self, msg):
        self.btn_run_bt.setEnabled(True)
        self.btn_run_bt.setText("🚀 执行历史回测")
        self.lbl_status.setText(f"● 回测异常: {msg}")


    def _on_backtest_done(self, req_id, payload):
        if req_id != self._bt_req_id or self.raw_full_df is None or len(self.raw_full_df) < 5:
            return

        self.btn_run_bt.setEnabled(True)
        self.btn_run_bt.setText("🚀 执行历史回测")

        res = payload["main_res"]
        compare_results = payload["compare_results"]
        period_limit = payload["period_limit"]
        mode_text = payload["mode_text"]
        lock_head = payload["lock_head"]
        use_circuit_breaker = payload["use_circuit_breaker"]
        cur_odds = payload["odds"]

        self.last_executed_backtest = res

        total_rounds = res["rounds"]
        win_rounds = res["win_rounds"]
        loss_rounds = res["loss_rounds"]
        total_turnover = to_int(res["turnover"])
        total_pnl = to_int(res["pnl"])
        rate = (win_rounds / total_rounds * 100) if total_rounds > 0 else 0.0

        bets = [to_int(b) for b in res["bets"]]
        codes_in_round = res["codes_in_round"]
        stakes = [b * codes_in_round for b in bets]
        stake_sum = sum(stakes)
        last_mult = res.get("last_edge_mult", 1.0)
        odds_int = to_int(cur_odds, 47)
        be_3_pct = res.get("be_3_rate", AnalyticsEngine.calc_breakeven_3_rate(codes_in_round, odds_int)) * 100.0
        edge_pct = rate - be_3_pct
        edge_desc = f"+{edge_pct:.1f}% 正期望优势" if edge_pct >= 0 else f"{edge_pct:.1f}% 低于平衡线"

        cb_status_txt = "已激活 (期望差动态仓位 + 冷却熔断)" if use_circuit_breaker else "未激活 (全期固定基准注额)"
        lock_status_txt = "已锁定 (25码)" if lock_head else "未锁定 (24码)"

        compare_rows = []
        for m_name, m_res in compare_results.items():
            m_tot = m_res["rounds"]
            m_win = m_res["win_rounds"]
            m_loss = m_res["loss_rounds"]
            m_rate = (m_win / m_tot * 100) if m_tot > 0 else 0.0
            m_pnl = to_int(m_res["pnl"])
            m_bets = [to_int(b) for b in m_res["bets"]]
            m_codes = m_res["codes_in_round"]
            m_stakes = [mb * m_codes for mb in m_bets]
            m_max_cost = sum(m_stakes)
            m_cum = 0
            m_stage_pnls = []
            for mb, ms in zip(m_bets, m_stakes):
                m_cum += ms
                m_stage_pnls.append(mb * odds_int - m_cum)
            bets_str = "/".join(str(x) for x in m_bets)
            stakes_str = "/".join(str(x) for x in m_stakes)
            pnl_steps_str = "/".join(f"{p:+d}" for p in m_stage_pnls)
            active_mark = "  ◀ [当前]" if m_name == mode_text else ""
            compare_rows.append(
                f"  ● {m_name:<14} | 胜率 {m_rate:5.1f}%({m_win:2d}/{m_tot:2d}) | 断 {m_loss:2d}轮 | "
                f"倍率 {bets_str}元/码 | 注额(×{m_codes}码) {stakes_str}元 | 各期净利 {pnl_steps_str}元 | 本金 {m_max_cost:4d}元 | 净盈亏 {m_pnl:+7d}元{active_mark}"
            )
        compare_text = "\n".join(compare_rows)

        self.txt_bt_report.setText(
            f"【AI 追号策略全量实盘回测报告 (期望匹配精算版 · 1:{odds_int} 赔率)】\n"
            f"{'=' * 124}\n"
            f"  ● 回测周期: 近 {period_limit} 期  |  算法: {self.cb_bt_algo.currentText()}  |  岁首: {lock_status_txt}  |  模式: {mode_text}\n"
            f"  ● 平衡门槛: {be_3_pct:.1f}% (实测 {rate:.1f}% · {edge_desc})  |  风控: {cb_status_txt}  |  末轮仓位: {last_mult:.2f}x\n"
            f"  ● 末轮倍率与注额: 单码 {bets[0]}/{bets[1]}/{bets[2]}元/码  ➔  各期注额(×{codes_in_round}码): {stakes[0]:,}/{stakes[1]:,}/{stakes[2]:,}元 (备用本金 {stake_sum:,}元)\n"
            f"  ● 实盘战绩: 执行 {total_rounds} 轮 ({win_rounds}胜 / {loss_rounds}断缆 · 连击断 {res['consec_bust']}轮)  |  总流水: {total_turnover:,} 元  |  最终净纯利: {total_pnl:+,} 元\n"
            f"{'-' * 124}\n"
            f"【四大倍投风控策略横向对照 (注额 = 单码倍率 × {codes_in_round}码)】:\n"
            f"{compare_text}\n"
            f"{'=' * 124}"
        )
        self.lbl_status.setText(f"● 回测完成！最近 {period_limit} 期胜率 {rate:.1f}% (平衡线 {be_3_pct:.1f}%)，净收益 {total_pnl:+,} 元。")


    def _apply_period_pnl_ui(self, pnl_rows):
        if not hasattr(self, 'tbl_pnl'):
            return

        def fill_pnl():
            self.tbl_pnl.setRowCount(0)
            for label, actual_span, res in pnl_rows:
                pnl_sum = to_int(res["pnl"])
                cost_sum = to_int(res["turnover"])

                r = self.tbl_pnl.rowCount()
                self.tbl_pnl.insertRow(r)
                self.tbl_pnl.setItem(r, 0, create_centered_item(label, None, True))
                self.tbl_pnl.setItem(r, 1, create_centered_item(f"{actual_span} 期"))
                self.tbl_pnl.setItem(r, 2, create_centered_item(f"{res['rounds']} 轮"))
                self.tbl_pnl.setItem(r, 3, create_centered_item(f"{res['win_rounds']} 轮"))
                self.tbl_pnl.setItem(r, 4, create_centered_item(f"{res['loss_rounds']} 轮"))
                self.tbl_pnl.setItem(r, 5, create_centered_item(f"{cost_sum:,} 元"))

                pnl_col = "#10B981" if pnl_sum >= 0 else "#F87171"
                self.tbl_pnl.setItem(r, 6, create_centered_item(f"{pnl_sum:+,} 元", pnl_col, True))

        fast_fill_table(self.tbl_pnl, fill_pnl)


    def calculate_period_pnl(self):
        self.trigger_background_analytics()







# ==============================================================================
# 整合追加：旧版 7x7 空间矩阵系统独有模块（算法逐字保留）
# ==============================================================================
# --- 旧版 7x7 模块级常量（对角线/中轴/分区方案）---
MAIN_DIAG_NUMS = {n for n in range(1, 50) if (n - 1) // 7 == (n - 1) % 7}
ANTI_DIAG_NUMS = {n for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 == 6}
BOTH_DIAG_NUMS = MAIN_DIAG_NUMS | ANTI_DIAG_NUMS
MID_ROW_NUMS = {n for n in range(1, 50) if (n - 1) // 7 == 3}
MID_COL_NUMS = {n for n in range(1, 50) if (n - 1) % 7 == 3}
PARTITION_SCHEMES = {
    "主对角线分区 (左上↘右下 · 对角线7码不计入两端)": [
        {
            "key": "md_upper",
            "name": "主对角·右上三角区(21码)",
            "short": "右上21码",
            "desc": "满足 r < c · 严格不含主对角线7码",
            "accent": "#10B981",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 < (n - 1) % 7},
            "barrier": MAIN_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "md_lower",
            "name": "主对角·左下三角区(21码)",
            "short": "左下21码",
            "desc": "满足 r > c · 严格不含主对角线7码",
            "accent": "#3B82F6",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 > (n - 1) % 7},
            "barrier": MAIN_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "md_axis",
            "name": "主对角线隔离轴(7码)",
            "short": "主对角7码",
            "desc": "01, 09, 17, 25, 33, 41, 49 (独立统计)",
            "accent": "#F43F5E",
            "nums": MAIN_DIAG_NUMS,
            "barrier": set(),
            "is_main_target": False,
        },
    ],
    "副对角线分区 (右上↙左下 · 对角线7码不计入两端)": [
        {
            "key": "ad_upper",
            "name": "副对角·左上三角区(21码)",
            "short": "左上21码",
            "desc": "满足 r+c < 6 · 严格不含副对角线7码",
            "accent": "#34D399",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 < 6},
            "barrier": ANTI_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "ad_lower",
            "name": "副对角·右下三角区(21码)",
            "short": "右下21码",
            "desc": "满足 r+c > 6 · 严格不含副对角线7码",
            "accent": "#60A5FA",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 > 6},
            "barrier": ANTI_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "ad_axis",
            "name": "副对角线隔离轴(7码)",
            "short": "副对角7码",
            "desc": "07, 13, 19, 25, 31, 37, 43 (独立统计)",
            "accent": "#F43F5E",
            "nums": ANTI_DIAG_NUMS,
            "barrier": set(),
            "is_main_target": False,
        },
    ],
    "双对角线X型四象限 (剥离双对角线13码 · 4个纯三角楔区)": [
        {
            "key": "x_north",
            "name": "X型·北楔三角区(9码)",
            "short": "北楔9码",
            "desc": "r<c 且 r+c<6 · 不含双对角线",
            "accent": "#F87171",
            "nums": {n for n in range(1, 50) if ((n - 1) // 7 < (n - 1) % 7) and ((n - 1) // 7 + (n - 1) % 7 < 6)},
            "barrier": BOTH_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "x_south",
            "name": "X型·南楔三角区(9码)",
            "short": "南楔9码",
            "desc": "r>c 且 r+c>6 · 不含双对角线",
            "accent": "#60A5FA",
            "nums": {n for n in range(1, 50) if ((n - 1) // 7 > (n - 1) % 7) and ((n - 1) // 7 + (n - 1) % 7 > 6)},
            "barrier": BOTH_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "x_west",
            "name": "X型·西楔三角区(9码)",
            "short": "西楔9码",
            "desc": "r>c 且 r+c<6 · 不含双对角线",
            "accent": "#FBBF24",
            "nums": {n for n in range(1, 50) if ((n - 1) // 7 > (n - 1) % 7) and ((n - 1) // 7 + (n - 1) % 7 < 6)},
            "barrier": BOTH_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "x_east",
            "name": "X型·东楔三角区(9码)",
            "short": "东楔9码",
            "desc": "r<c 且 r+c>6 · 不含双对角线",
            "accent": "#34D399",
            "nums": {n for n in range(1, 50) if ((n - 1) // 7 < (n - 1) % 7) and ((n - 1) // 7 + (n - 1) % 7 > 6)},
            "barrier": BOTH_DIAG_NUMS,
            "is_main_target": True,
        },
        {
            "key": "x_axes",
            "name": "双对角交叉X轴(13码)",
            "short": "双对角13码",
            "desc": "主+副对角线全部13码独立区",
            "accent": "#A78BFA",
            "nums": BOTH_DIAG_NUMS,
            "barrier": set(),
            "is_main_target": False,
        },
    ],
    "正交四区切分 (上/下/左/右各21码 · 不含第4行/第4列中轴)": [
        {
            "key": "ortho_top",
            "name": "一区·上三行(21码)",
            "short": "上区21码",
            "desc": "01-21 · 不含第4行水平中轴",
            "accent": "#F87171",
            "nums": set(range(1, 22)),
            "barrier": MID_ROW_NUMS,
            "is_main_target": True,
        },
        {
            "key": "ortho_bottom",
            "name": "二区·下三行(21码)",
            "short": "下区21码",
            "desc": "29-49 · 不含第4行水平中轴",
            "accent": "#60A5FA",
            "nums": set(range(29, 50)),
            "barrier": MID_ROW_NUMS,
            "is_main_target": True,
        },
        {
            "key": "ortho_left",
            "name": "三区·左三列(21码)",
            "short": "左区21码",
            "desc": "左3列 · 不含第4列垂直中轴",
            "accent": "#FBBF24",
            "nums": {n for n in range(1, 50) if (n - 1) % 7 <= 2},
            "barrier": MID_COL_NUMS,
            "is_main_target": True,
        },
        {
            "key": "ortho_right",
            "name": "四区·右三列(21码)",
            "short": "右区21码",
            "desc": "右3列 · 不含第4列垂直中轴",
            "accent": "#34D399",
            "nums": {n for n in range(1, 50) if (n - 1) % 7 >= 4},
            "barrier": MID_COL_NUMS,
            "is_main_target": True,
        },
    ],
}

class AntiManipulationAmbushEngine:
    """
    深度精进版：【基于 D_副对角右下反买(+13,206元) 的四维提纯与防断缆镜像引擎】
    核心精进逻辑：
    1. 彻底修正补集排序算法：在杀掉目标死区(21码) + 杀近3~4期特码重号后，利用【上期6平码邻域引力 + 黄金回补行列 + 剔除僵尸极冷码】精准提纯出最具爆发力的 20~21 码补集，将原本擦肩而过的断缆转化为胜出！
    2. 新增 REV_PRO_1 ~ REV_PRO_4 四大皇冠精雕模型，专克 1月/5月/6月/12月 的微幅回撤；
    3. 升级全局穷举器：完整纳入【杀重号 1~3 期 × 正期望目标利润锁定(10/20/38元) × 精炼码数(20~21码)】，一键直达全年最高净利！
    """
    AMBUSH_ZONES = {
        "REV_PRO_1_副对角右下反买·精雕提纯版 (基于+13206元模型·平码去重精筛21码)": {
            "short": "👑精雕反买[副对角右下]",
            "nums": set(),
            "barrier": ANTI_DIAG_NUMS,
            "desc": "在反买[D_副对角右下]基础上，精准剔除补集中最差的4~5个平码重号与死角码，大幅提升第1~3期命中率！"
        },
        "REV_PRO_2_双对角镜像防断缆轮动版 (副对角反买+主对角反买智能防连断·专克微亏月)": {
            "short": "👑双对角防断缆反买",
            "nums": set(),
            "barrier": BOTH_DIAG_NUMS,
            "desc": "主力采用[反买副对角右下]，当检测到庄家短暂连开右下区时，第3期决胜期自动联防切换，消灭1/5/6月微亏！"
        },
        "REV_PRO_3_副对角反买+断缆护盾版 (在+13206元模型上加装变盘避险盾·少断缆多留利)": {
            "short": "🛡️护盾反买[副对角右下]",
            "nums": set(),
            "barrier": ANTI_DIAG_NUMS,
            "desc": "一旦遭遇庄家极端变盘断缆，自动开启1期0成本避险冷却，直接砍掉连断回撤！"
        },
        "REV_PRO_4_黄金20码高盈亏比反买版 (杀右下21码+杀3期特码+杀平码死角=浓缩20码)": {
            "short": "🔥浓缩20码高利反买",
            "nums": set(),
            "barrier": ANTI_DIAG_NUMS,
            "desc": "将21码进一步提纯至20码，每轮省下本金，单码净利空间从26倍提升至27倍！"
        },
        "D_副对角·右下三角区 (21码 · 勾选【反向买补集】即为原+13206元基准模型)": {
            "short": "副对角右下21码",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 > 6},
            "barrier": ANTI_DIAG_NUMS,
            "desc": "r + c > 6 · 勾选【反向买补集】后反手购买左上21码+副对角轴7码中的最优21码"
        },
        "A_主对角·右上三角区 (21码 · 严格不含主对角线)": {
            "short": "主对角右上21码",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 < (n - 1) % 7},
            "barrier": MAIN_DIAG_NUMS,
            "desc": "r < c · 12生肖与三波色完全均匀打散"
        },
        "B_主对角·左下三角区 (21码 · 严格不含主对角线)": {
            "short": "主对角左下21码",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 > (n - 1) % 7},
            "barrier": MAIN_DIAG_NUMS,
            "desc": "r > c · 与右上三角完全镜像对称"
        },
        "C_副对角·左上三角区 (21码 · 严格不含副对角线)": {
            "short": "副对角左上21码",
            "nums": {n for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 < 6},
            "barrier": ANTI_DIAG_NUMS,
            "desc": "r + c < 6 · 剥离副对角线7码，覆盖左上黄金半盘"
        },
        "E_7×7棋盘格交错网 (21码 · 奇偶坐标交错抗操控)": {
            "short": "棋盘格交错21码",
            "nums": {n for n in range(1, 50) if ((n - 1) // 7 + (n - 1) % 7) % 2 == 1 and n not in {4, 22, 28}},
            "barrier": {4, 22, 25, 28, 46},
            "desc": "(r+c)%2==1 · 国际象棋黑格均匀散布全盘"
        },
        "F_7×7外环护城河区 (21码 · 剥离内圈与四角极点)": {
            "short": "外环护城河21码",
            "nums": {n for n in range(1, 50) if ((n - 1) // 7 in (0, 6) or (n - 1) % 7 in (0, 6)) and n not in {1, 7, 43}},
            "barrier": {1, 7, 25, 43},
            "desc": "7×7棋盘四周边框护城河21码"
        },
        "REV_5_三核共振毒号粉碎机 (联合杀H1+H2+H3最毒不中码·浓缩20码反买)": {
            "short": "🔥三核杀毒反买20码",
            "nums": set(),
            "barrier": BOTH_DIAG_NUMS,
            "desc": "联合提取H1/H2/H3共同认定的高危不中诱多号+近期重号一并杀掉"
        },
        "REV_6_全月历互补双核轮动 (极速动量切换·专克单月回撤)": {
            "short": "🔥全月历互补轮动21码",
            "nums": set(),
            "barrier": ANTI_DIAG_NUMS,
            "desc": "利用不同对角反买核的月份互补性，滑窗零延迟切换最强反买核"
        }
    }

    STATIC_KEYS = [k for k in AMBUSH_ZONES.keys() if k.startswith(("A_", "B_", "C_", "D_", "E_", "F_"))]

    @classmethod
    def compute_anti_manipulation_orthogonality(cls, target_codes, draw_date=""):
        if not target_codes:
            return {"zodiac_cov": 0, "color_dist": "0/0/0", "immunity_score": 0.0}
        head_z = ZodiacCalendarEngine.get_zodiac_by_date(draw_date)
        num_to_z, _ = ZodiacCalendarEngine.build_zodiac_mapping(head_z)
        z_set = {num_to_z.get(n, "") for n in target_codes}
        z_cov = len([z for z in z_set if z])
        red_set = {1, 2, 7, 8, 12, 13, 18, 19, 23, 24, 29, 30, 34, 35, 40, 45, 46}
        blue_set = {3, 4, 9, 10, 14, 15, 20, 25, 26, 31, 32, 36, 37, 41, 42, 47, 48}
        r_cnt = sum(1 for n in target_codes if n in red_set)
        b_cnt = sum(1 for n in target_codes if n in blue_set)
        g_cnt = len(target_codes) - r_cnt - b_cnt
        z_score = (z_cov / 12.0) * 60.0
        c_score = max(0.0, 40.0 - float(np.std([r_cnt, b_cnt, g_cnt])) * 8.0)
        return {
            "zodiac_cov": z_cov,
            "color_dist": f"红{r_cnt}/蓝{b_cnt}/绿{g_cnt}",
            "immunity_score": min(99.5, round(z_score + c_score, 1))
        }

    @classmethod
    def get_zone_omissions(cls, hist_sp_seq):
        om_dict, max_om_dict, hit_cnt_dict = {}, {}, {}
        for zk in cls.STATIC_KEYS:
            z_nums = cls.AMBUSH_ZONES[zk]["nums"]
            cur_om, max_om, hits = 0, 0, 0
            for sp in hist_sp_seq:
                if sp in z_nums:
                    hits += 1
                    cur_om = 0
                else:
                    cur_om += 1
                    max_om = max(max_om, cur_om)
            om_dict[zk], max_om_dict[zk], hit_cnt_dict[zk] = cur_om, max_om, hits
        return om_dict, max_om_dict, hit_cnt_dict

    @classmethod
    def _calc_row_col_omissions(cls, hist_sp):
        seq_len = len(hist_sp)
        row_om, col_om = [0] * 7, [0] * 7
        for r_i in range(7):
            for step_b, sp_v in enumerate(reversed(hist_sp)):
                if (sp_v - 1) // 7 == r_i:
                    row_om[r_i] = step_b
                    break
            else:
                row_om[r_i] = seq_len
        for c_i in range(7):
            for step_b, sp_v in enumerate(reversed(hist_sp)):
                if (sp_v - 1) % 7 == c_i:
                    col_om[c_i] = step_b
                    break
            else:
                col_om[c_i] = seq_len
        return row_om, col_om

    @classmethod
    def _refine_complement_pool(cls, dead_zone_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=21, style="pro"):
        candidate_pool = [n for n in range(1, 50) if n not in dead_zone_nums and n not in kill_set]
        if len(candidate_pool) <= target_k:
            extra = [n for n in range(1, 50) if n not in kill_set and n not in candidate_pool]
            candidate_pool.extend(extra)
            return sorted(candidate_pool[:target_k])

        if style == "raw_bench":
            ranked_bench = sorted(
                candidate_pool,
                key=lambda n: ((row_om[(n - 1) // 7] + col_om[(n - 1) % 7]) * 0.1, -n)
            )
            return sorted(ranked_bench[:target_k])

        last_sp = hist_sp[-1]
        r_last, c_last = (last_sp - 1) // 7, (last_sp - 1) % 7
        last_pings = {int(x) for x in hist_pings[-1] if 1 <= int(x) <= 49} if (hist_pings and len(hist_pings[-1]) > 0) else set()
        w18 = hist_sp[-18:] if len(hist_sp) >= 18 else hist_sp

        pro_scores = {}
        for n in candidate_pool:
            r, c = (n - 1) // 7, (n - 1) % 7
            base_s = -((row_om[r] + col_om[c]) * 0.18) + (n / 49.0) * 0.85

            cheb_d = max(abs(r - r_last), abs(c - c_last))
            if cheb_d == 1:
                base_s += 0.65
            elif cheb_d == 2 and (abs(r - r_last) + abs(c - c_last) == 3):
                base_s += 0.55

            if n in last_pings:
                if n in w18:
                    base_s -= 1.45
                else:
                    base_s -= 0.40

            om_n = 0
            for sp_v in reversed(hist_sp):
                if sp_v == n:
                    break
                om_n += 1
            if om_n > 48:
                base_s -= 1.20
            elif 4 <= om_n <= 25:
                base_s += 0.45

            pro_scores[n] = base_s

        sorted_pro = [n for n, _ in sorted(pro_scores.items(), key=lambda kv: kv[1], reverse=True)]
        return sorted(sorted_pro[:target_k])

    @classmethod
    def build_dynamic_ambush_codes(cls, mode_key, hist_sp, hist_pings=None, kill_recent_sp=3, force_reverse=False, cur_step_in_chase=1):
        seq_len = len(hist_sp)
        if seq_len < 5:
            return list(range(1, 22)), "预热期21码", 2

        kill_set = set(hist_sp[-max(1, kill_recent_sp):]) if kill_recent_sp > 0 else set()
        om_dict, max_om_dict, _ = cls.get_zone_omissions(hist_sp)
        row_om, col_om = cls._calc_row_col_omissions(hist_sp)

        d_zone_nums = cls.AMBUSH_ZONES["D_副对角·右下三角区 (21码 · 勾选【反向买补集】即为原+13206元基准模型)"]["nums"]
        b_zone_nums = cls.AMBUSH_ZONES["B_主对角·左下三角区 (21码 · 严格不含主对角线)"]["nums"]
        c_zone_nums = cls.AMBUSH_ZONES["C_副对角·左上三角区 (21码 · 严格不含副对角线)"]["nums"]

        if mode_key.startswith("REV_PRO_1") or mode_key.startswith("REV_PRO_3"):
            picked = cls._refine_complement_pool(d_zone_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=21, style="pro")
            tag = "🛡️护盾精雕[反买右下]21码" if mode_key.startswith("REV_PRO_3") else "👑精雕反买[副对角右下]21码"
            return picked, tag, max(2, om_dict.get("C_副对角·左上三角区 (21码 · 严格不含副对角线)", 1))

        if mode_key.startswith("REV_PRO_4"):
            picked = cls._refine_complement_pool(d_zone_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=20, style="pro")
            return picked, "🔥精雕反买[右下补集]20码", 2

        if mode_key.startswith("REV_PRO_2"):
            last2_in_d = all(sp in d_zone_nums for sp in hist_sp[-2:]) if seq_len >= 2 else False
            if last2_in_d or (cur_step_in_chase == 3 and hist_sp[-1] in d_zone_nums):
                dead_nums = b_zone_nums if (hist_sp[-1] in b_zone_nums) else c_zone_nums
                picked = cls._refine_complement_pool(dead_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=21, style="pro")
                return picked, "👑防断缆镜像联防21码", 2
            else:
                picked = cls._refine_complement_pool(d_zone_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=21, style="pro")
                return picked, "👑主力反买[副对角右下]21码", 2

        if mode_key in cls.STATIC_KEYS:
            z_info = cls.AMBUSH_ZONES[mode_key]
            z_nums = z_info["nums"]
            if not force_reverse:
                picked = sorted([n for n in z_nums if n not in kill_set])
                return picked, z_info["short"], om_dict.get(mode_key, 0)
            else:
                picked = cls._refine_complement_pool(z_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=21, style="raw_bench")
                return picked, f"🔄反买[{z_info['short'][:6]}]补集({len(picked)}码)", max(2, om_dict.get(mode_key, 1))

        if mode_key.startswith("REV_6"):
            cand_dead_sets = [
                ("反买右下", d_zone_nums, "pro"),
                ("反买右下基准", d_zone_nums, "raw_bench"),
                ("反买左下", b_zone_nums, "pro"),
                ("反买左上", c_zone_nums, "pro")
            ]
            best_name, best_dead, best_st = cand_dead_sets[0]
            best_score = -1.0
            for c_name, c_dead, c_st in cand_dead_sets:
                sc = 0.0
                for b_i in range(1, min(4, seq_len - 4) + 1):
                    idx_b = seq_len - b_i
                    sub_sp = hist_sp[:idx_b]
                    sub_p = hist_pings[:idx_b] if hist_pings else None
                    sub_k = set(sub_sp[-max(1, kill_recent_sp):])
                    r_o, c_o = cls._calc_row_col_omissions(sub_sp)
                    p_codes = cls._refine_complement_pool(c_dead, sub_sp, sub_p, sub_k, r_o, c_o, target_k=21, style=c_st)
                    if hist_sp[idx_b] in p_codes:
                        sc += (1.6 if b_i == 1 else 1.0)
                if sc > best_score:
                    best_score = sc
                    best_name, best_dead, best_st = c_name, c_dead, c_st
            picked = cls._refine_complement_pool(best_dead, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=21, style=best_st)
            return picked, f"🔥轮动[{best_name}]21码", 2

        picked = cls._refine_complement_pool(d_zone_nums, hist_sp, hist_pings, kill_set, row_om, col_om, target_k=20 if "20码" in mode_key else 21, style="pro")
        return picked, f"🔥反买精炼({len(picked)}码)", 2

    @classmethod
    def calc_positive_ev_bet(
        cls, k_codes, odds=47, step=1, prev_cum_cost=0, cond_win_prob=0.55,
        base_profit_target=250, ev_mode="正期望目标利润锁定(+EV恒定增利)", base_unit=10
    ):
        k_codes = max(1, int(k_codes))
        net_margin = max(1, odds - k_codes)

        if "恒定平注" in ev_mode:
            bet_unit = base_unit
        elif "反买赢冲轻追" in ev_mode:
            mults = [1.0, 1.4, 2.0, 2.4]
            bet_unit = max(base_unit, to_int(base_unit * mults[min(step - 1, len(mults) - 1)]))
        elif "轻追封顶" in ev_mode:
            mults = [1.0, 1.6, 2.6, 3.0]
            bet_unit = max(base_unit, to_int(base_unit * mults[min(step - 1, len(mults) - 1)]))
            min_req_bet = int(np.ceil((prev_cum_cost + base_unit * 14) / net_margin))
            bet_unit = max(bet_unit, min_req_bet)
        else:
            step_profit = to_int(base_profit_target * (1.0 + 0.18 * (step - 1)))
            req_bet = int(np.ceil((prev_cum_cost + step_profit) / net_margin))
            cap_bet = to_int(base_unit * (2.1 ** (step - 1)))
            bet_unit = max(base_unit, min(req_bet, cap_bet))

        period_cost = bet_unit * k_codes
        total_invest = prev_cum_cost + period_cost
        payout = bet_unit * odds
        # 【勾稽修正 2026-12-18】拆分两种净利口径，禁止混用：
        #   当期命中净赚 = 返还 − 当期本金（用户口径：20×47−420=520）
        #   本轮累计净赚 = 返还 − 含前面追号期的累计本金（940−630=310）
        # 面板"命中净赚"一律展示当期口径；本轮口径另行标注，避免本金与净利错配。
        hit_net_profit = payout - period_cost
        cycle_net_profit = payout - total_invest
        math_ev = cond_win_prob * (payout - period_cost) - (1.0 - cond_win_prob) * period_cost
        return bet_unit, period_cost, total_invest, payout, hit_net_profit, math_ev, cycle_net_profit

    @classmethod
    def empirical_hit_prob(cls, codes, sp_seq, span=30, prior_k=8):
        """【精准口径】用近 span 期特码对当前补集码的实测覆盖命中率（拉普拉斯平滑）。

        codes 是基于历史选出的，统计窗口同样取历史，不涉及未来函数；
        先验取覆盖码数/49，样本不足时向先验收敛，避免 0%/100% 极端值。
        """
        codes = set(codes or [])
        seq = [int(s) for s in (sp_seq or []) if s is not None]
        if not codes or not seq:
            return 0.55
        win = seq[-span:]
        prior = min(0.95, max(0.05, len(codes) / 49.0))
        hits = sum(1 for s in win if s in codes)
        return (hits + prior_k * prior) / (len(win) + prior_k)

    @classmethod
    def simulate_ambush_backtest(
        cls, raw_df, zone_key="REV_PRO_1_副对角右下反买·精雕提纯版 (基于+13206元模型·平码去重精筛21码)",
        trigger_omission=1, chase_window=3, kill_recent_sp=3,
        ev_mode="正期望目标利润锁定(+EV恒定增利)", base_profit_target=250,
        base_unit=10, odds=47, span_limit=60, force_reverse=True
    ):
        chrono_df = Grid7x7ClusterEngine.ensure_chrono(raw_df)
        total_len = len(chrono_df)
        if total_len < 10:
            return {
                "details": [], "all_details": [], "total_p": 0, "ambush_wait_p": 0, "attack_p": 0,
                "win_rounds": 0, "bust_rounds": 0, "total_rounds": 0, "round_win_rate": 0.0,
                "total_cost": 0, "total_payout": 0, "net_pnl": 0, "roi": 0.0, "max_drawdown": 0,
                "next_state": "WAIT", "next_step": 0, "next_zone_name": "", "next_zone_om": 0,
                "next_codes": [], "next_bet_unit": base_unit, "next_cost": 0, "next_payout": 0,
                "next_hit_profit": 0, "next_cycle_hit_profit": 0, "next_math_ev": 0.0, "next_cond_prob": 55.0,
                "om_now_map": {}, "max_om_map": {}
            }

        all_sp = chrono_df["特码"].astype(int).tolist()
        all_periods = chrono_df["期数显示"].tolist() if "期数显示" in chrono_df.columns else [f"{p}期" for p in chrono_df["期数"].tolist()]
        all_dates = [parse_year_month(x)[3] for x in chrono_df["开奖时间"].tolist()] if "开奖时间" in chrono_df.columns else [""] * total_len
        ping_cols = ["平一", "平二", "平三", "平四", "平五", "平六"]
        all_pings = chrono_df[ping_cols].values.tolist() if all(c in chrono_df.columns for c in ping_cols) else [[] for _ in range(total_len)]

        use_cooldown_shield = zone_key.startswith("REV_PRO_3")
        all_details = []
        in_attack = False
        in_cooldown = False
        cur_step = 0
        cycle_cum_cost = 0
        running_pnl = 0
        round_idx = 1
        consec_miss_tracker = 0

        for idx in range(6, total_len):
            hist_sp = all_sp[:idx]
            hist_p = all_pings[:idx]
            actual_sp = all_sp[idx]

            cand_codes, cand_short, cand_om = cls.build_dynamic_ambush_codes(
                zone_key, hist_sp, hist_p, kill_recent_sp=kill_recent_sp,
                force_reverse=force_reverse, cur_step_in_chase=max(1, cur_step)
            )

            if in_cooldown:
                virtual_hit = (actual_sp in cand_codes)
                if virtual_hit:
                    in_cooldown = False
                    consec_miss_tracker = 0
                    st_msg = "🛡️ 护盾虚拟命中 (信号回暖·下期恢复实盘出击！)"
                else:
                    consec_miss_tracker += 1
                    st_msg = "🛡️ 断缆护盾避险中 (成功规避连杀期 · 0本金消耗)"
                all_details.append({
                    "round_title": "护盾避险", "is_attack": False, "is_round_end": False, "round_won": False,
                    "period": all_periods[idx], "date": str(all_dates[idx])[:10], "settle_date": str(all_dates[idx])[:10],
                    "zone_short": f"护盾:{cand_short}", "chosen_k": 0, "chosen_codes": cand_codes,
                    "actual_sp": actual_sp, "bet_unit": 0, "cost": 0, "payout": 0,
                    "net_pnl": 0, "cum_pnl": running_pnl, "math_ev": 0.0,
                    "is_hit": False, "status": st_msg
                })
                continue

            eff_trig_om = cand_om if not (zone_key.startswith("REV_") or force_reverse) else (consec_miss_tracker + 1)

            if not in_attack:
                if eff_trig_om >= trigger_omission:
                    in_attack = True
                    cur_step = 1
                    cycle_cum_cost = 0
                    cand_codes, cand_short, _ = cls.build_dynamic_ambush_codes(
                        zone_key, hist_sp, hist_p, kill_recent_sp=kill_recent_sp,
                        force_reverse=force_reverse, cur_step_in_chase=1
                    )

            if not in_attack:
                if actual_sp in cand_codes:
                    consec_miss_tracker = 0
                else:
                    consec_miss_tracker += 1
                all_details.append({
                    "round_title": "空仓潜伏", "is_attack": False, "is_round_end": False, "round_won": False,
                    "period": all_periods[idx], "date": str(all_dates[idx])[:10], "settle_date": str(all_dates[idx])[:10],
                    "zone_short": f"潜伏:{cand_short}", "chosen_k": 0, "chosen_codes": [],
                    "actual_sp": actual_sp, "bet_unit": 0, "cost": 0, "payout": 0,
                    "net_pnl": 0, "cum_pnl": running_pnl, "math_ev": 0.0,
                    "is_hit": False, "status": "🛑 空仓潜伏观察 (0本金消耗)"
                })
                continue

            chosen_codes = cand_codes
            chosen_k = max(1, len(chosen_codes))
            # 【勾稽统一】回测内部同口径：用截至当期可见的历史估计覆盖命中率，避免写死55%
            cond_p = cls.empirical_hit_prob(chosen_codes, hist_sp, span=30)

            bet_unit, p_cost, _, _, _, math_ev, _ = cls.calc_positive_ev_bet(
                chosen_k, odds=odds, step=cur_step, prev_cum_cost=cycle_cum_cost,
                cond_win_prob=cond_p, base_profit_target=base_profit_target,
                ev_mode=ev_mode, base_unit=base_unit
            )

            cycle_cum_cost += p_cost
            is_hit = (actual_sp in chosen_codes)
            step_now, round_now = cur_step, round_idx

            if is_hit:
                consec_miss_tracker = 0
                payout = bet_unit * odds
                p_net = payout - p_cost
                cycle_net = payout - cycle_cum_cost
                status_str = f"🎯 反买第{step_now}期命中！(本轮净赚 {cycle_net:+,}元)"
                is_round_end, round_won = True, True
                in_attack, cur_step, cycle_cum_cost = False, 0, 0
                round_idx += 1
            else:
                consec_miss_tracker += 1
                payout, p_net = 0, -p_cost
                if cur_step >= chase_window:
                    status_str = f"✘ 满{chase_window}期止损重置" + (" (开启1期护盾避险)" if use_cooldown_shield else "")
                    is_round_end, round_won = True, False
                    in_attack, cur_step, cycle_cum_cost = False, 0, 0
                    if use_cooldown_shield:
                        in_cooldown = True
                    round_idx += 1
                else:
                    status_str = f"🔥 第{step_now}期未中 (进第{step_now+1}期)"
                    is_round_end, round_won = False, False
                    cur_step += 1

            running_pnl += p_net
            all_details.append({
                "round_title": f"第{round_now}轮·第{step_now}/{chase_window}期",
                "is_attack": True, "is_round_end": is_round_end, "round_won": round_won,
                "period": all_periods[idx], "date": str(all_dates[idx])[:10], "settle_date": str(all_dates[idx])[:10],
                "zone_short": f"★{cand_short}", "chosen_k": chosen_k, "chosen_codes": chosen_codes,
                "actual_sp": actual_sp, "bet_unit": bet_unit, "cost": p_cost, "payout": payout,
                "net_pnl": p_net, "cum_pnl": running_pnl, "math_ev": math_ev, "is_hit": is_hit, "status": status_str
            })

        om_now, max_om_now, _ = cls.get_zone_omissions(all_sp)
        next_step_eval = cur_step if (in_attack and not in_cooldown) else 1
        next_codes, next_short, next_om_v = cls.build_dynamic_ambush_codes(
            zone_key, all_sp, all_pings, kill_recent_sp=kill_recent_sp,
            force_reverse=force_reverse, cur_step_in_chase=next_step_eval
        )
        eff_next_om = next_om_v if not (zone_key.startswith("REV_") or force_reverse) else (consec_miss_tracker + 1)
        next_in_attack = (in_attack and not in_cooldown)
        next_step = cur_step
        if not next_in_attack and not in_cooldown and eff_next_om >= trigger_omission:
            next_in_attack = True
            next_step = 1
            cycle_cum_cost = 0

        next_k_cnt = max(1, len(next_codes))
        # 【精准口径 2026-12-18】条件回补胜率用近30期实测覆盖命中率替代写死的55%，
        # 与"当期实战指令面板"显示值、EV 计算三者同源，杜绝三处数字对不上。
        cond_p_now = cls.empirical_hit_prob(next_codes, all_sp, span=30)

        next_bet_u, next_cost, _, next_pay, next_hit_prof, next_ev, next_cycle_prof = cls.calc_positive_ev_bet(
            next_k_cnt, odds=odds, step=max(1, next_step), prev_cum_cost=cycle_cum_cost if next_in_attack else 0,
            cond_win_prob=cond_p_now, base_profit_target=base_profit_target, ev_mode=ev_mode, base_unit=base_unit
        )

        window_details = all_details[-span_limit:] if (span_limit and len(all_details) > span_limit) else all_details
        total_p = len(window_details)
        attack_details = [d for d in window_details if d["is_attack"]]
        attack_p = len(attack_details)
        ambush_wait_p = total_p - attack_p

        win_rounds = sum(1 for d in attack_details if d["is_hit"])
        bust_rounds = sum(1 for d in attack_details if d["is_round_end"] and not d["round_won"])
        total_rounds = win_rounds + bust_rounds
        round_win_rate = (win_rounds / total_rounds * 100.0) if total_rounds > 0 else 0.0

        total_cost = sum(d["cost"] for d in window_details)
        total_payout = sum(d["payout"] for d in window_details)
        net_pnl = total_payout - total_cost
        roi = (net_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        w_run_pnl, w_peak, max_dd = 0, 0, 0
        for d in window_details:
            w_run_pnl += d["net_pnl"]
            d["cum_pnl"] = w_run_pnl
            w_peak = max(w_peak, w_run_pnl)
            max_dd = max(max_dd, w_peak - w_run_pnl)

        return {
            "details": window_details, "all_details": all_details, "total_p": total_p,
            "ambush_wait_p": ambush_wait_p, "attack_p": attack_p,
            "win_rounds": win_rounds, "bust_rounds": bust_rounds, "total_rounds": total_rounds,
            "round_win_rate": round_win_rate, "total_cost": total_cost, "total_payout": total_payout,
            "net_pnl": net_pnl, "roi": roi, "max_drawdown": max_dd,
            "next_state": "ATTACK" if next_in_attack else "WAIT",
            "next_step": next_step if next_in_attack else 0,
            "next_zone_name": next_short, "next_zone_om": eff_next_om,
            "next_codes": next_codes, "next_bet_unit": next_bet_u, "next_cost": next_cost,
            "next_payout": next_pay, "next_hit_profit": next_hit_prof, "next_math_ev": next_ev,
            "next_cycle_hit_profit": next_cycle_prof,
            "next_cond_prob": cond_p_now * 100.0, "om_now_map": om_now, "max_om_map": max_om_now
        }

    @classmethod
    def exhaustive_ambush_search(cls, raw_df, span_limit=30, odds=47, base_unit=10, yield_cb=None):
        results = []
        ev_modes = [
            "正期望目标利润锁定(+EV恒定增利)",
            "高盈亏比轻追封顶(1:1.5:2.2防爆仓推荐)",
            "反买赢冲轻追(1:1.35:1.8超低回撤)",
            "恒定平注(零倍投·防断缆反买首选)"
        ]
        _tick = 0  # 【卡顿优化】后台线程中周期性让出 GIL，保证主线程点击及时响应
        for zk in cls.AMBUSH_ZONES.keys():
            rev_options = [True] if zk.startswith("REV_") else [True, False]
            for f_rev in rev_options:
                for kill_k in [3, 2, 1]:
                    for chase_w in [3, 2, 1]:
                        for ev_m in ev_modes:
                            if "恒定平注" in ev_m and chase_w > 1:
                                continue
                            _tick += 1
                            if yield_cb is not None and _tick % 2 == 0:
                                yield_cb()
                            res = cls.simulate_ambush_backtest(
                                raw_df, zone_key=zk, trigger_omission=1, chase_window=chase_w,
                                kill_recent_sp=kill_k, ev_mode=ev_m,
                                base_profit_target=250, base_unit=base_unit, odds=odds,
                                span_limit=span_limit, force_reverse=f_rev
                            )
                            if res["total_rounds"] >= 2:
                                all_dets = res.get("all_details", [])
                                full_year_pnl = sum(d["net_pnl"] for d in all_dets)
                                res["full_year_pnl"] = full_year_pnl
                                res["param_zone_key"] = zk
                                res["param_trig_m"] = 1
                                res["param_chase_w"] = chase_w
                                res["param_kill_k"] = kill_k
                                res["param_ev_mode"] = ev_m
                                res["param_force_rev"] = f_rev
                                results.append(res)

        # 【勾稽修正 2026-12-18】名为"双正收益排行"就必须硬性双正：
        # 近期净利与全库累计净利必须同时 > 0 才有资格入榜，杜绝"全年−7,764元仍列TOP2"。
        dual_pos = [x for x in results if x["full_year_pnl"] > 0 and x["net_pnl"] > 0]
        # 综合质量分：近期ROI与全年净利各占权重，胜率、回撤作为修正，避免单一指标霸榜。
        def _quality(x):
            roi_score = min(100.0, max(-100.0, x["roi"]))
            fy_score = min(100.0, x["full_year_pnl"] / 100.0)  # 每100元计1分，封顶100
            dd_penalty = min(60.0, x["max_drawdown"] / 30.0)   # 回撤惩罚
            return 0.40 * roi_score + 0.35 * fy_score + 0.15 * x["round_win_rate"] + 0.10 * (100.0 - dd_penalty)
        dual_pos.sort(key=_quality, reverse=True)
        return dual_pos


class DiagonalZoneAnalyticsEngine:
    """
    49球盘面对角线分区与空间分区：
    1. 全量遗漏与冷热统计
    2. 四维量化智能推荐引擎 (Hazard回补率 + 二阶马尔可夫转移 + 遗漏Z-Score + 贝叶斯动量 + 杀上期重号)
    3. 推荐方案 Walk-Forward 逐轮/逐期历史回测与 1~12月自然月历统计回测
    """
    @classmethod
    def ensure_chrono_df(cls, df):
        if df is None or df.empty:
            return pd.DataFrame()
        temp = df.copy()
        if "年份" in temp.columns and "期数" in temp.columns:
            temp["_y"] = pd.to_numeric(temp["年份"], errors="coerce").fillna(0).astype(int)
            return temp.sort_values(by=["_y", "期数"], ascending=[True, True]).drop(columns=["_y"]).reset_index(drop=True)
        return temp.iloc[::-1].reset_index(drop=True)

    @classmethod
    def recommend_from_sp_sequence(cls, hist_sp_seq, scheme_name, kill_prev_repeat=True):
        """
        基于给定的历史特码序列 hist_sp_seq（由旧到新，无未来函数），
        对该对角线/空间分区模型下的各目标分区进行四维打分并输出智能推荐：
        - 主对角线 / 副对角线 / 正交四区：智能推荐综合得分第 1 的主分区（21码；若开启杀上期重号且上期特码在该区，自动剔除上期重号浓缩为20码！）
        - 双对角X型四象限：由于单个楔区仅9码，系统智能优选综合得分最高的【双楔区组合 (2×9=18码)】，严格不含双对角线13码！
        """
        zone_defs = PARTITION_SCHEMES.get(scheme_name, list(PARTITION_SCHEMES.values())[0])
        main_zones = [z for z in zone_defs if z.get("is_main_target", True)]
        if not main_zones:
            main_zones = zone_defs

        n_seq = len(hist_sp_seq)
        if n_seq < 5:
            z0 = main_zones[0]
            codes = sorted(list(z0["nums"]))
            return {
                "rec_name": z0["name"],
                "rec_short": z0["short"],
                "rec_keys": [z0["key"]],
                "rec_codes": codes,
                "codes_count": len(codes),
                "conf_score": 68.0,
                "reason": "样本预热期 (默认首选分区)",
                "zone_scores": {z["key"]: 50.0 for z in main_zones}
            }

        last_sp = hist_sp_seq[-1]
        prev2_sp = hist_sp_seq[-2] if n_seq >= 2 else last_sp

        # 确定上期与上上期命中的分区 key 集合
        last_hit_keys = {z["key"] for z in zone_defs if last_sp in z["nums"]}
        prev2_hit_keys = {z["key"] for z in zone_defs if prev2_sp in z["nums"]}

        zone_scores = {}
        zone_details = {}

        w12 = hist_sp_seq[-12:] if n_seq >= 12 else hist_sp_seq
        w30 = hist_sp_seq[-30:] if n_seq >= 30 else hist_sp_seq

        for z in main_zones:
            zk = z["key"]
            z_nums = z["nums"]
            prior_p = len(z_nums) / 49.0

            # 1. 计算该分区的历史遗漏间隔分布与当前连续遗漏
            intervals = []
            cur_om = 0
            for sp_val in hist_sp_seq:
                if sp_val in z_nums:
                    intervals.append(cur_om)
                    cur_om = 0
                else:
                    cur_om += 1

            mean_om = float(np.mean(intervals)) if intervals else ((1.0 / max(0.05, prior_p)) - 1.0)
            std_om = max(1.0, float(np.std(intervals))) if len(intervals) > 2 else 1.5
            max_om = max([cur_om] + (intervals if intervals else [1]))

            # 因子 A: 生存 Hazard 条件回补率
            at_risk = sum(1 for iv in intervals if iv >= cur_om)
            hit_now = sum(1 for iv in intervals if iv == cur_om)
            hazard_rate = (hit_now + 0.6) / (at_risk + 1.5)

            # 因子 B: 遗漏均值回归与极值逼近度 (Z-score)
            z_score = (cur_om - mean_om) / std_om
            reversion_score = 1.0 / (1.0 + np.exp(-0.95 * z_score))
            extremum_ratio = cur_om / max(1.0, float(max_om))
            extremum_bonus = 0.45 if extremum_ratio >= 0.70 else (0.25 if cur_om >= mean_om else 0.0)

            # 因子 C: 一阶+二阶马尔可夫分区转移概率 (从上期所在区跳向当前区的真实概率)
            trans1_hit, trans1_tot = 0.0, 0.0
            trans2_hit, trans2_tot = 0.0, 0.0
            for i in range(2, n_seq):
                sp_prev1 = hist_sp_seq[i - 1]
                sp_prev2 = hist_sp_seq[i - 2]
                prev1_keys = {zd["key"] for zd in zone_defs if sp_prev1 in zd["nums"]}
                prev2_keys = {zd["key"] for zd in zone_defs if sp_prev2 in zd["nums"]}
                decay = np.exp(-0.02 * (n_seq - 1 - i))
                if prev1_keys == last_hit_keys:
                    trans1_tot += decay
                    if hist_sp_seq[i] in z_nums:
                        trans1_hit += decay
                if prev2_keys == prev2_hit_keys:
                    trans2_tot += decay
                    if hist_sp_seq[i] in z_nums:
                        trans2_hit += decay

            p_m1 = (trans1_hit + 1.2 * prior_p) / (trans1_tot + 1.2)
            p_m2 = (trans2_hit + 1.2 * prior_p) / (trans2_tot + 1.2)
            markov_rel = (0.65 * p_m1 + 0.35 * p_m2) / max(0.05, prior_p)

            # 因子 D: 多尺度贝叶斯后验热态动量
            hits_12 = sum(1 for x in w12 if x in z_nums)
            hits_30 = sum(1 for x in w30 if x in z_nums)
            post_12 = (hits_12 + 4.0 * prior_p) / (len(w12) + 4.0)
            post_30 = (hits_30 + 8.0 * prior_p) / (len(w30) + 8.0)
            bayes_rel = (0.55 * post_12 + 0.45 * post_30) / max(0.05, prior_p)

            # 综合四维评分 (归一化到 50 ~ 98 分区间)
            raw_composite = (
                hazard_rate * 28.0
                + (reversion_score + extremum_bonus) * 24.0
                + markov_rel * 26.0
                + bayes_rel * 22.0
            )
            zone_scores[zk] = raw_composite
            zone_details[zk] = {
                "cur_om": cur_om,
                "mean_om": round(mean_om, 1),
                "markov_rel": round(markov_rel, 2),
                "hazard": round(hazard_rate, 2)
            }

        sorted_zones = sorted(main_zones, key=lambda zd: zone_scores[zd["key"]], reverse=True)

        # 如果是【双对角线X型四象限】（每个楔区仅9码），智能组合排名 Top 2 的两个楔区（共 18 码，严格不含双对角线13码）
        if "双对角线X型" in scheme_name and len(sorted_zones) >= 2:
            z1, z2 = sorted_zones[0], sorted_zones[1]
            combined_nums = set(z1["nums"]) | set(z2["nums"])
            killed_rep = None
            if kill_prev_repeat and last_sp in combined_nums:
                combined_nums.discard(last_sp)
                killed_rep = last_sp

            rec_codes = sorted(list(combined_nums))
            rec_name = f"双楔优选: {z1['short']} + {z2['short']}"
            rec_short = f"{z1['short']}+{z2['short']}"
            rec_keys = [z1["key"], z2["key"]]
            top_score = (zone_scores[z1["key"]] + zone_scores[z2["key"]]) / 2.0
            d1, d2 = zone_details[z1["key"]], zone_details[z2["key"]]
            kill_note = f" (已杀上期重号{killed_rep:02d})" if killed_rep else ""
            reason = (
                f"组合【{z1['short']}(漏{d1['cur_om']}期/转移比{d1['markov_rel']}) + "
                f"{z2['short']}(漏{d2['cur_om']}期/转移比{d2['markov_rel']})】{kill_note}"
            )
        else:
            best_z = sorted_zones[0]
            zk = best_z["key"]
            target_nums = set(best_z["nums"])
            killed_rep = None
            if kill_prev_repeat and last_sp in target_nums:
                target_nums.discard(last_sp)
                killed_rep = last_sp

            rec_codes = sorted(list(target_nums))
            rec_name = best_z["name"]
            rec_short = best_z["short"]
            rec_keys = [zk]
            top_score = zone_scores[zk]
            dt = zone_details[zk]
            kill_note = f" · 利用低重号率自动剔除上期重号[{killed_rep:02d}]浓缩为{len(rec_codes)}码" if killed_rep else ""
            reason = (
                f"当前遗漏 {dt['cur_om']} 期(均漏 {dt['mean_om']} 期) · "
                f"马尔可夫转移增益 {dt['markov_rel']}x · Hazard回补率 {dt['hazard']*100:.0f}%{kill_note}"
            )

        conf_pct = min(97.5, max(58.0, 46.0 + top_score * 0.46))
        return {
            "rec_name": rec_name,
            "rec_short": rec_short,
            "rec_keys": rec_keys,
            "rec_codes": rec_codes,
            "codes_count": len(rec_codes),
            "conf_score": round(conf_pct, 1),
            "reason": reason,
            "zone_scores": zone_scores
        }

    @classmethod
    def analyze_scheme(cls, df, scheme_name, span="100"):
        zone_defs = PARTITION_SCHEMES.get(scheme_name, list(PARTITION_SCHEMES.values())[0])
        if df is None or df.empty:
            return {
                "zone_stats": [],
                "timeline": [],
                "insight": "暂无历史开奖数据，请点击顶部【🔄 联网同步】或【📁 导入HTML/DB】。",
                "zone_defs": zone_defs,
                "recommendation": None
            }

        chrono_df = cls.ensure_chrono_df(df)
        cur_om = {z["key"]: 0 for z in zone_defs}
        all_max_om = {z["key"]: 0 for z in zone_defs}
        full_timeline = []
        all_sp_seq = []

        for _, row in chrono_df.iterrows():
            sp = to_int(row.get("特码", 0), 0)
            if not (1 <= sp <= 49):
                continue
            all_sp_seq.append(sp)
            period = to_int(row.get("期数", 0), 0)
            p_disp = str(row.get("期数显示", "") or f"{period:03d}期")
            d_date = str(row.get("开奖时间", "") or "")[:10]
            sp_zod = str(row.get("特码生肖", "") or ZodiacCalendarEngine.num_to_zodiac(sp, d_date))

            hit_keys = []
            hit_names = []
            om_snap = {}

            for z in zone_defs:
                zk = z["key"]
                if sp in z["nums"]:
                    cur_om[zk] = 0
                    hit_keys.append(zk)
                    hit_names.append(z["short"])
                else:
                    cur_om[zk] += 1
                    if cur_om[zk] > all_max_om[zk]:
                        all_max_om[zk] = cur_om[zk]
                om_snap[zk] = cur_om[zk]

            full_timeline.append({
                "period": period,
                "period_display": p_disp,
                "draw_date": d_date,
                "sp_num": sp,
                "sp_zod": sp_zod,
                "hit_keys": hit_keys,
                "zone_label": " · ".join(hit_names) if hit_names else "中轴隔离带(25)",
                "omissions": om_snap,
            })

        newest_tl = list(reversed(full_timeline))
        if span != "all" and str(span).isdigit():
            sample_tl = newest_tl[:int(span)]
        else:
            sample_tl = newest_tl

        sample_n = max(1, len(sample_tl))
        recommendation = cls.recommend_from_sp_sequence(all_sp_seq, scheme_name, kill_prev_repeat=True)
        rec_key_set = set(recommendation.get("rec_keys", []))

        zone_stats = []
        for z in zone_defs:
            zk = z["key"]
            cur_v = cur_om[zk]
            hit_cnt = sum(1 for t in sample_tl if zk in t["hit_keys"])
            sample_max = max((t["omissions"][zk] for t in sample_tl), default=0)
            avg_om = round((sample_n - hit_cnt) / hit_cnt, 2) if hit_cnt > 0 else float(sample_n)
            hit_rate = round((hit_cnt / sample_n) * 100.0, 1)
            theory_rate = round((len(z["nums"]) / 49.0) * 100.0, 1)
            diff_rate = round(hit_rate - theory_rate, 1)
            is_rec = (zk in rec_key_set)

            if is_rec:
                st_txt, st_fg, st_bg = "★ AI本期推荐", "#FBBF24", "#422006"
            elif cur_v == 0:
                st_txt, st_fg, st_bg = "上期刚出", "#60A5FA", "#172554"
            elif cur_v >= max(4, avg_om * 1.9):
                st_txt, st_fg, st_bg = "极值回补预警", "#F87171", "#450A0A"
            elif cur_v >= max(2, avg_om * 1.2):
                st_txt, st_fg, st_bg = "重点关注", "#FBBF24", "#451A03"
            else:
                st_txt, st_fg, st_bg = "正常节奏", "#34D399", "#064E3B"

            zone_stats.append({
                "key": zk,
                "name": z["name"],
                "short": z["short"],
                "desc": z["desc"],
                "accent": z["accent"],
                "nums": z["nums"],
                "barrier": z["barrier"],
                "cur_om": cur_v,
                "sample_max": sample_max,
                "all_max": all_max_om[zk],
                "avg_om": avg_om,
                "hit_cnt": hit_cnt,
                "hit_rate": hit_rate,
                "theory_rate": theory_rate,
                "diff_rate": diff_rate,
                "is_recommended": is_rec,
                "st_txt": st_txt,
                "st_fg": st_fg,
                "st_bg": st_bg
            })

        main_zones = [zs for zs in zone_stats if len(zs["nums"]) >= 9] or zone_stats
        coldest = max(main_zones, key=lambda s: s["cur_om"] / max(0.5, s["avg_om"]))
        hottest = max(main_zones, key=lambda s: s["diff_rate"])
        axis_hits = sum(1 for t in sample_tl if any("axis" in k or "axes" in k for k in t["hit_keys"]))

        # 【2026-12-18 文字优化】拆成结构化多行，避免单段落挤成一团
        insight = (
            f"📐【{scheme_name}】近 {len(sample_tl)} 期 · 对角线号码已独立剥离，不计入两端半区\n"
            f"❄ 最冷待回补：【{coldest['name']}】连漏 {coldest['cur_om']} 期"
            f"（均漏 {coldest['avg_om']} / 样本max {coldest['sample_max']} / 全库极值 {coldest['all_max']}）\n"
            f"🔥 最活跃高热：【{hottest['name']}】实测 {hottest['hit_rate']}%（理论 {hottest['theory_rate']}%）· 对角线轴开出 {axis_hits} 期"
        )
        return {
            "zone_stats": zone_stats,
            "timeline": sample_tl,
            "insight": insight,
            "zone_defs": zone_defs,
            "recommendation": recommendation
        }

    @classmethod
    def simulate_zone_recommendation_backtest(
        cls,
        raw_df,
        scheme_name,
        span_limit=30,
        lock_mode="2期锁区追击(防换区踏空)",
        staking_mode="智能阶梯追号(3期周期保盈)",
        odds=47,
        base_unit=10,
        kill_prev_repeat=True
    ):
        """
        对【对角线与空间分区 AI 智能推荐】进行严格的 Walk-Forward 历史回测（支持按期数与自然月历1~12月汇总）。
        """
        chrono_df = cls.ensure_chrono_df(raw_df)
        total_len = len(chrono_df)
        if total_len < 10:
            return {
                "details": [], "all_details": [], "total_p": 0, "hits": 0, "hit_rate": 0.0,
                "total_rounds": 0, "win_rounds": 0, "bust_rounds": 0, "round_win_rate": 0.0,
                "total_cost": 0, "total_payout": 0, "net_pnl": 0, "roi": 0.0,
                "max_drawdown": 0, "next_step": 1
            }

        all_sp = chrono_df["特码"].astype(int).tolist()
        all_periods = chrono_df["期数显示"].tolist() if "期数显示" in chrono_df.columns else [f"{p}期" for p in chrono_df["期数"].tolist()]
        all_dates = [parse_year_month(x)[3] for x in chrono_df["开奖时间"].tolist()] if "开奖时间" in chrono_df.columns else [""] * total_len

        max_lock_steps = 2 if "2期锁" in lock_mode else (3 if "3期锁" in lock_mode else 1)
        chase_total = max_lock_steps + 1 if max_lock_steps >= 2 else 3  # 追号总期数(含1期决胜)，与锁期配置联动

        all_details = []
        cur_step = 1
        cycle_cum_cost = 0
        running_pnl = 0
        locked_rec = None
        round_idx = 1

        for idx in range(6, total_len):
            hist_sp = all_sp[:idx]
            prev_sp_val = all_sp[idx - 1]
            actual_sp = all_sp[idx]

            fresh_rec = cls.recommend_from_sp_sequence(hist_sp, scheme_name, kill_prev_repeat=kill_prev_repeat)

            if 1 < cur_step <= chase_total and locked_rec is not None:
                # 锁定上一期未命中的推荐分区，仅在启用杀重号时剔除刚开出的特码
                base_codes = set(locked_rec["base_zone_codes"])
                if kill_prev_repeat and prev_sp_val in base_codes:
                    base_codes.discard(prev_sp_val)
                chosen_codes = sorted(list(base_codes))
                chosen_name = locked_rec["rec_short"]
                conf_val = locked_rec["conf_score"]
                mode_tag = f"🔒锁区第{cur_step}期"
            else:
                chosen_codes = fresh_rec["rec_codes"]
                chosen_name = fresh_rec["rec_short"]
                conf_val = fresh_rec["conf_score"]
                # 保存原始未杀号的分区全码集合供下一期锁区使用
                zone_defs = PARTITION_SCHEMES.get(scheme_name, list(PARTITION_SCHEMES.values())[0])
                raw_zone_nums = set()
                for zk in fresh_rec["rec_keys"]:
                    for zd in zone_defs:
                        if zd["key"] == zk:
                            raw_zone_nums |= set(zd["nums"])
                locked_rec = {
                    "rec_short": chosen_name,
                    "conf_score": conf_val,
                    "base_zone_codes": raw_zone_nums if raw_zone_nums else set(chosen_codes)
                }
                mode_tag = f"🎯首期建仓" if cur_step == 1 else f"🔄换区第{cur_step}期"

            chosen_k = max(1, len(chosen_codes))
            net_win_unit = max(1, odds - chosen_k)

            if staking_mode == "恒定平注(每期固定单码注额)":
                bet_unit = base_unit
            elif staking_mode == "温和递进(1:1.6:2.6轻倍投)":
                mults = [1.0, 1.6, 2.6]
                bet_unit = max(base_unit, to_int(base_unit * mults[min(cur_step - 1, 2)]))
            elif staking_mode == "高利狙击倍投(1:2.2:4.5冲击高ROI)":
                mults = [1.0, 2.2, 4.5]
                bet_unit = max(base_unit, to_int(base_unit * mults[min(cur_step - 1, 2)]))
            else:
                target_profits = [base_unit * 25, base_unit * 35, base_unit * 50]
                t_p = target_profits[min(cur_step - 1, 2)]
                bet_unit = max(base_unit, int(np.ceil((cycle_cum_cost + t_p) / net_win_unit)))

            p_cost = bet_unit * chosen_k
            cycle_cum_cost += p_cost
            is_hit = (actual_sp in chosen_codes)
            step_now = cur_step
            round_now = round_idx

            if is_hit:
                payout = bet_unit * odds
                p_net = payout - p_cost
                cycle_net = payout - cycle_cum_cost
                status_str = f"✔ {mode_tag}命中 (本轮净利 {cycle_net:+,}元)"
                is_round_end = True
                round_won = True
                cur_step = 1
                cycle_cum_cost = 0
                locked_rec = None
                round_idx += 1
            else:
                payout = 0
                p_net = -p_cost
                if cur_step >= chase_total:
                    status_str = f"✘ {mode_tag}未中 ({chase_total}期断缆止损重置)"
                    is_round_end = True
                    round_won = False
                    cur_step = 1
                    cycle_cum_cost = 0
                    locked_rec = None
                    round_idx += 1
                else:
                    status_str = f"⏳ {mode_tag}未中 (进入第{cur_step+1}期)"
                    is_round_end = False
                    round_won = False
                    cur_step += 1

            running_pnl += p_net
            all_details.append({
                "round_title": f"第{round_now}轮·第{step_now}期",
                "round_idx": round_now,
                "step_in_round": step_now,
                "is_round_end": is_round_end,
                "round_won": round_won,
                "period": all_periods[idx],
                "date": str(all_dates[idx])[:10],
                "settle_date": str(all_dates[idx])[:10],
                "prev_sp": prev_sp_val,
                "actual_sp": actual_sp,
                "rec_zone_name": chosen_name,
                "conf_score": conf_val,
                "chosen_k": chosen_k,
                "chosen_codes": chosen_codes,
                "bet_unit": bet_unit,
                "cost": p_cost,
                "payout": payout,
                "net_pnl": p_net,
                "cum_pnl": running_pnl,
                "is_hit": is_hit,
                "status": status_str
            })

        window_details = all_details[-span_limit:] if (span_limit and len(all_details) > span_limit) else all_details
        total_p = len(window_details)
        hits = sum(1 for d in window_details if d["is_hit"])
        win_rounds = sum(1 for d in window_details if d["is_hit"])
        bust_rounds = sum(1 for d in window_details if d["is_round_end"] and not d["round_won"])
        total_rounds = win_rounds + bust_rounds
        round_win_rate = (win_rounds / total_rounds * 100.0) if total_rounds > 0 else 0.0

        total_cost = sum(d["cost"] for d in window_details)
        total_payout = sum(d["payout"] for d in window_details)
        net_pnl = total_payout - total_cost
        hit_rate = (hits / total_p * 100.0) if total_p > 0 else 0.0
        roi = (net_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        win_run_pnl = 0
        win_peak = 0
        max_drawdown = 0
        for d in window_details:
            win_run_pnl += d["net_pnl"]
            d["cum_pnl"] = win_run_pnl
            if win_run_pnl > win_peak:
                win_peak = win_run_pnl
            dd = win_peak - win_run_pnl
            if dd > max_drawdown:
                max_drawdown = dd

        return {
            "scheme_name": scheme_name,
            "details": window_details,
            "all_details": all_details,
            "total_p": total_p,
            "hits": hits,
            "hit_rate": hit_rate,
            "total_rounds": total_rounds,
            "win_rounds": win_rounds,
            "bust_rounds": bust_rounds,
            "round_win_rate": round_win_rate,
            "total_cost": total_cost,
            "total_payout": total_payout,
            "net_pnl": net_pnl,
            "roi": roi,
            "max_drawdown": max_drawdown,
            "next_step": cur_step
        }


class DiagonalZoneBacktestDialog(QDialog):
    def __init__(self, parent=None, raw_df=None, init_scheme_name="", odds=47, initial_tab=0):
        super().__init__(parent)
        self.raw_df = raw_df.copy() if raw_df is not None else pd.DataFrame()
        self.init_scheme_name = init_scheme_name or list(PARTITION_SCHEMES.keys())[0]
        self.odds = to_int(odds, 47)
        self.initial_tab = int(initial_tab)
        self._last_res = None
        self._monthly_rows_cache = []

        self.setWindowTitle("📊 49球对角线与空间分区 AI 智能推荐历史回测看板")
        place_dialog(self, "large")
        self.init_ui()
        self.recalculate_and_render()
        if 0 <= self.initial_tab < self.tab_widget.count():
            self.tab_widget.setCurrentIndex(self.initial_tab)

    def _build_kpi_card(self, title, default_val, accent_color="#38BDF8"):
        card = QFrame()
        card.setStyleSheet(f"""
            QFrame {{
                background-color: #131A26; border: 1px solid #232E42;
                border-left: 3px solid {accent_color}; border-radius: 8px; padding: 4px 10px;
            }}
        """)
        v = QVBoxLayout(card)
        v.setContentsMargins(6, 4, 6, 4)
        v.setSpacing(2)
        lbl_t = QLabel(title)
        lbl_t.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; background: transparent;")
        v.addWidget(lbl_t)
        lbl_v = QLabel(default_val)
        lbl_v.setStyleSheet(f"color: {accent_color}; font-size: 14px; font-weight: bold; border: none; background: transparent;")
        v.addWidget(lbl_v)
        return card, lbl_v

    def init_ui(self):
        layout = QVBoxLayout(self)
        layout.setSpacing(8)

        ctrl_frame = QFrame()
        ctrl_frame.setStyleSheet("background-color: #131A26; border: 1px solid #232E42; border-radius: 8px;")
        ctrl_h = QHBoxLayout(ctrl_frame)
        ctrl_h.setContentsMargins(10, 6, 10, 6)
        ctrl_h.setSpacing(8)

        ctrl_h.addWidget(QLabel("📐 对角线/空间分区模型:"))
        self.cb_scheme = QComboBox()
        self.cb_scheme.addItems(list(PARTITION_SCHEMES.keys()))
        if self.init_scheme_name in PARTITION_SCHEMES:
            self.cb_scheme.setCurrentText(self.init_scheme_name)
        self.cb_scheme.setMaximumWidth(260)
        self.cb_scheme.currentIndexChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.cb_scheme)

        ctrl_h.addWidget(QLabel("测算周期:"))
        self.cb_span = QComboBox()
        self.cb_span.addItems(["本周 (7期)", "本月 (30期)", "双月 (60期)", "本季 (90期)", "半年 (180期)", "本年 (365期)"])
        self.cb_span.setCurrentText("本月 (30期)")
        self.cb_span.currentIndexChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.cb_span)

        ctrl_h.addWidget(QLabel("锁区策略:"))
        self.cb_lock = QComboBox()
        self.cb_lock.addItems([
            "2期锁区追击(防换区踏空)",
            "3期锁区追击(死咬高优分区)",
            "逐期动态换区(每期重评)"
        ])
        self.cb_lock.currentIndexChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.cb_lock)

        ctrl_h.addWidget(QLabel("倍投模式:"))
        self.cb_staking = QComboBox()
        self.cb_staking.addItems([
            "智能阶梯追号(3期周期保盈)",
            "高利狙击倍投(1:2.2:4.5冲击高ROI)",
            "温和递进(1:1.6:2.6轻倍投)",
            "恒定平注(每期固定单码注额)"
        ])
        self.cb_staking.currentIndexChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.cb_staking)

        self.chk_kill_rep = QCheckBox("杀上期重号(浓缩减1码)")
        self.chk_kill_rep.setChecked(True)
        self.chk_kill_rep.setStyleSheet("color: #34D399; font-weight: bold;")
        self.chk_kill_rep.stateChanged.connect(self.recalculate_and_render)
        ctrl_h.addWidget(self.chk_kill_rep)

        ctrl_h.addStretch()
        btn_refresh = QPushButton("🔄 刷新回测")
        btn_refresh.setObjectName("btn_green")
        btn_refresh.clicked.connect(self.recalculate_and_render)
        ctrl_h.addWidget(btn_refresh)
        layout.addWidget(ctrl_frame)

        self.lbl_summary = QLabel("正在计算对角线分区智能推荐回测...")
        self.lbl_summary.setWordWrap(True)
        self.lbl_summary.setStyleSheet(
            "background-color: #161F2E; color: #38BDF8; font-weight: bold; padding: 9px 12px; border-radius: 8px; border: 1px solid #263349;"
        )
        layout.addWidget(self.lbl_summary)

        self.tab_widget = QTabWidget()

        tab_det = QWidget()
        v_det = QVBoxLayout(tab_det)
        v_det.setContentsMargins(8, 8, 8, 8)
        v_det.setSpacing(6)

        det_filter_h = QHBoxLayout()
        det_filter_h.addWidget(QLabel("📅 明细范围筛选:"))
        self.cb_detail_month = QComboBox()
        self.cb_detail_month.addItem("当前回测周期")
        self.cb_detail_month.currentIndexChanged.connect(self.render_detail_table)
        det_filter_h.addWidget(self.cb_detail_month)

        lbl_det_hint = QLabel("（提示：切换至【📅 月历统计回测】并双击任意月份，可一键穿透查看该月 1日~31日 的逐期分区推荐与盈亏明细）")
        lbl_det_hint.setStyleSheet("color: #94A3B8; font-size: 12px;")
        det_filter_h.addWidget(lbl_det_hint)
        det_filter_h.addStretch()
        v_det.addLayout(det_filter_h)

        self.tbl_detail = QTableWidget()
        style_modern_table(self.tbl_detail, 32)
        self.tbl_detail.setColumnCount(10)
        self.tbl_detail.setHorizontalHeaderLabels([
            "轮次与期步", "开奖期数", "开奖日期", "AI推荐分区(不含对角线)", "覆盖码数",
            "开奖特码", "单码注额", "当期投入", "累计净盈利", "命中与锁区状态"
        ])
        # 【2026-12-18 尺寸限定】前9列按内容固定宽度，末列弹性拉伸；总宽受窗口约束，不再10列平分挤压
        _dh = self.tbl_detail.horizontalHeader()
        for _ci, _cw in enumerate([104, 78, 100, 200, 76, 72, 88, 84, 100]):
            self.tbl_detail.setColumnWidth(_ci, _cw)
            _dh.setSectionResizeMode(_ci, QHeaderView.ResizeMode.Interactive)
        _dh.setSectionResizeMode(9, QHeaderView.ResizeMode.Stretch)
        self.tbl_detail.setMinimumWidth(1000)
        v_det.addWidget(self.tbl_detail, 1)
        self.tab_widget.addTab(tab_det, "📋 逐期分区推荐回测穿透明细")

        tab_cal = QWidget()
        v_cal = QVBoxLayout(tab_cal)
        v_cal.setContentsMargins(8, 8, 8, 8)
        v_cal.setSpacing(6)

        cal_ctrl_h = QHBoxLayout()
        cal_ctrl_h.addWidget(QLabel("📆 选择统计年份:"))
        self.cb_cal_year = QComboBox()
        self.cb_cal_year.currentIndexChanged.connect(self.render_monthly_calendar)
        cal_ctrl_h.addWidget(self.cb_cal_year)

        self.lbl_cal_note = QLabel("📌 按自然月 1日~31日 独立汇总对角线分区 AI 推荐实际结算盈亏（全年 12 个月 · 双击任意月份可穿透明细）")
        self.lbl_cal_note.setStyleSheet("color: #94A3B8; font-size: 12px;")
        cal_ctrl_h.addWidget(self.lbl_cal_note)
        cal_ctrl_h.addStretch()

        self.btn_copy_cal = QPushButton("📋 复制年度月历战报")
        self.btn_copy_cal.setObjectName("btn_secondary")
        self.btn_copy_cal.clicked.connect(self.copy_monthly_calendar_report)
        cal_ctrl_h.addWidget(self.btn_copy_cal)
        v_cal.addLayout(cal_ctrl_h)

        cal_kpi_h = QHBoxLayout()
        cal_kpi_h.setSpacing(8)
        c1, self.lbl_cal_year_pnl = self._build_kpi_card("年度实际净盈亏 (1~12月)", "+0 元", "#10B981")
        c2, self.lbl_cal_year_wr = self._build_kpi_card("年度执行期数与命中率", "0.0% (0/0期)", "#38BDF8")
        c3, self.lbl_cal_month_wl = self._build_kpi_card("盈亏月份分布", "0 盈 / 0 亏 / 12 空", "#FBBF24")
        c4, self.lbl_cal_best_worst = self._build_kpi_card("年度最佳 / 最差月份", "--", "#A78BFA")
        for card in [c1, c2, c3, c4]:
            cal_kpi_h.addWidget(card, 1)
        v_cal.addLayout(cal_kpi_h)

        self.tbl_monthly_cal = QTableWidget()
        style_modern_table(self.tbl_monthly_cal, 32)
        self.tbl_monthly_cal.setColumnCount(10)
        self.tbl_monthly_cal.setHorizontalHeaderLabels([
            "统计月份", "自然月历区间", "月内开奖期数", "执行期数", "命中期数 / 断缆轮次",
            "月度命中率", "月度总投入", "月度总返还", "月度实际盈亏", "月利润率 (ROI)"
        ])
        self.tbl_monthly_cal.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_monthly_cal.cellDoubleClicked.connect(self.on_monthly_cal_double_clicked)
        v_cal.addWidget(self.tbl_monthly_cal, 1)

        self.tab_widget.addTab(tab_cal, "📅 月历统计回测 (1~12月自然月实际盈亏)")
        layout.addWidget(self.tab_widget, 1)

        bottom_h = QHBoxLayout()
        bottom_h.addStretch()
        btn_close = QPushButton("关闭回测看板")
        btn_close.setObjectName("btn_secondary")
        btn_close.clicked.connect(self.accept)
        bottom_h.addWidget(btn_close)
        layout.addLayout(bottom_h)

    def _get_selected_span(self):
        span_map = {"本周 (7期)": 7, "本月 (30期)": 30, "双月 (60期)": 60, "本季 (90期)": 90, "半年 (180期)": 180, "本年 (365期)": 365}
        return span_map.get(self.cb_span.currentText(), 30)

    def _populate_filters(self, all_details):
        years_set, months_set = set(), set()
        if self.raw_df is not None and not self.raw_df.empty and "开奖时间" in self.raw_df.columns:
            for dt_val in self.raw_df["开奖时间"].tolist():
                y, _, _, _ = parse_year_month(dt_val)
                if y is not None:
                    years_set.add(y)
        for d in all_details:
            y, mo, _, _ = parse_year_month(d.get("settle_date", ""))
            if y is not None and mo is not None:
                years_set.add(y)
                months_set.add(f"{y:04d}-{mo:02d}")
        if not years_set:
            years_set.add(datetime.now().year)

        prev_y = self.cb_cal_year.currentText()
        self.cb_cal_year.blockSignals(True)
        self.cb_cal_year.clear()
        for y in sorted(years_set, reverse=True):
            self.cb_cal_year.addItem(f"{y}年", y)
        idx_y = self.cb_cal_year.findText(prev_y)
        if idx_y >= 0:
            self.cb_cal_year.setCurrentIndex(idx_y)
        self.cb_cal_year.blockSignals(False)

        prev_m = self.cb_detail_month.currentText()
        self.cb_detail_month.blockSignals(True)
        self.cb_detail_month.clear()
        self.cb_detail_month.addItem("当前回测周期")
        self.cb_detail_month.addItem("全量历史 (全部月份)")
        for mk in sorted(months_set, reverse=True):
            self.cb_detail_month.addItem(f"{mk} 月明细", mk)
        idx_m = self.cb_detail_month.findText(prev_m)
        if idx_m >= 0:
            self.cb_detail_month.setCurrentIndex(idx_m)
        self.cb_detail_month.blockSignals(False)

    def recalculate_and_render(self):
        if self.raw_df is None or len(self.raw_df) < 10:
            self.lbl_summary.setText("历史开奖数据不足（至少需10期），请先同步数据。")
            return

        scheme_name = self.cb_scheme.currentText()
        span_limit = self._get_selected_span()
        lock_mode = self.cb_lock.currentText()
        staking_mode = self.cb_staking.currentText()
        kill_rep = self.chk_kill_rep.isChecked()

        res = DiagonalZoneAnalyticsEngine.simulate_zone_recommendation_backtest(
            self.raw_df, scheme_name=scheme_name, span_limit=span_limit,
            lock_mode=lock_mode, staking_mode=staking_mode,
            odds=self.odds, base_unit=10, kill_prev_repeat=kill_rep
        )
        self._last_res = res

        pnl_col = "#10B981" if res["net_pnl"] >= 0 else "#F87171"
        self.lbl_summary.setText(
            f"● 分区模型: 【{scheme_name}】 | 周期: 近 {res['total_p']} 期 | 锁区: {lock_mode} | 赔率: 1:{self.odds}\n"
            f"● 实测战绩: 命中 {res['hits']}/{res['total_p']} 期 (单期命中率 {res['hit_rate']:.1f}% · 3期轮次胜率 {res['round_win_rate']:.1f}% [{res['win_rounds']}胜/{res['bust_rounds']}断]) | "
            f"总投入: {res['total_cost']:,} 元 | 总返还: {res['total_payout']:,} 元 | 净盈利: {res['net_pnl']:+,} 元 (ROI: {res['roi']:+.1f}% | 最大回撤: {res['max_drawdown']:,} 元)"
        )
        self.lbl_summary.setStyleSheet(
            f"background-color: #161F2E; color: {pnl_col}; font-weight: bold; padding: 9px 12px; border-radius: 8px; border: 1px solid #263349;"
        )

        self._populate_filters(res.get("all_details", []))
        self.render_detail_table()
        self.render_monthly_calendar()

    def render_detail_table(self):
        if not self._last_res:
            self.tbl_detail.setRowCount(0)
            return

        sel_txt = self.cb_detail_month.currentText()
        sel_mk = self.cb_detail_month.currentData()
        if sel_txt == "当前回测周期":
            details = self._last_res.get("details", [])
        elif sel_txt == "全量历史 (全部月份)":
            details = self._last_res.get("all_details", [])
        else:
            details = [d for d in self._last_res.get("all_details", []) if str(d.get("settle_date", "")).startswith(str(sel_mk))]

        run_p = 0
        sliced = []
        for d in details:
            dc = dict(d)
            run_p += dc["net_pnl"]
            dc["filtered_cum_pnl"] = run_p
            sliced.append(dc)

        def fill_d():
            self.tbl_detail.setRowCount(0)
            for d in reversed(sliced):
                r = self.tbl_detail.rowCount()
                self.tbl_detail.insertRow(r)
                self.tbl_detail.setItem(r, 0, create_centered_item(d["round_title"]))
                self.tbl_detail.setItem(r, 1, create_centered_item(d["period"], "#93C5FD", True))
                self.tbl_detail.setItem(r, 2, create_centered_item(d["date"], "#94A3B8"))

                z_item = create_centered_item(f"{d['rec_zone_name']} (置信度{d['conf_score']}%)", "#FBBF24", True)
                z_item.setToolTip("当期推荐分区号码:\n" + ", ".join(f"{n:02d}" for n in d["chosen_codes"]))
                self.tbl_detail.setItem(r, 3, z_item)

                self.tbl_detail.setItem(r, 4, create_centered_item(f"{d['chosen_k']} 码", "#38BDF8", True))
                self.tbl_detail.setItem(r, 5, create_centered_item(f"{d['actual_sp']:02d}", "#10B981" if d["is_hit"] else "#F87171", True))
                self.tbl_detail.setItem(r, 6, create_centered_item(f"{d['bet_unit']} 元/码"))
                self.tbl_detail.setItem(r, 7, create_centered_item(f"{d['cost']:,} 元"))
                cp = d["filtered_cum_pnl"]
                self.tbl_detail.setItem(r, 8, create_centered_item(f"{cp:+,} 元", "#10B981" if cp >= 0 else "#F87171", True))
                self.tbl_detail.setItem(r, 9, create_centered_item(d["status"], "#10B981" if d["is_hit"] else "#F87171", d["is_hit"]))

        fast_fill_table(self.tbl_detail, fill_d)

    def render_monthly_calendar(self):
        if not self._last_res:
            self.tbl_monthly_cal.setRowCount(0)
            return

        target_y = self.cb_cal_year.currentData() or datetime.now().year
        rows, _ = Grid7x7ClusterEngine.build_monthly_calendar_summary(
            self.raw_df, self._last_res.get("all_details", []), target_y
        )
        self._monthly_rows_cache = rows

        total_draws = sum(r["draw_count"] for r in rows)
        total_exec = sum(r["exec_periods"] for r in rows)
        total_hits = sum(r["hit_periods"] for r in rows)
        total_busts = sum(r["bust_rounds"] for r in rows)
        total_cost = sum(r["cost"] for r in rows)
        total_payout = sum(r["payout"] for r in rows)
        total_pnl = sum(r["pnl"] for r in rows)
        total_wr = (total_hits / total_exec * 100.0) if total_exec > 0 else 0.0
        total_roi = (total_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        active_m = [r for r in rows if r["exec_periods"] > 0]
        win_m = sum(1 for r in active_m if r["pnl"] > 0)
        loss_m = sum(1 for r in active_m if r["pnl"] < 0)
        empty_m = 12 - len(active_m)

        pnl_col = "#10B981" if total_pnl >= 0 else "#F87171"
        self.lbl_cal_year_pnl.setText(f"{total_pnl:+,} 元 (ROI: {total_roi:+.1f}%)")
        self.lbl_cal_year_pnl.setStyleSheet(f"color: {pnl_col}; font-size: 14px; font-weight: bold; border: none; background: transparent;")
        self.lbl_cal_year_wr.setText(f"{total_wr:.1f}% ({total_hits}/{total_exec}期)")
        self.lbl_cal_month_wl.setText(f"{win_m} 盈 / {loss_m} 亏 / {empty_m} 空")

        if active_m:
            best_m = max(active_m, key=lambda x: x["pnl"])
            worst_m = min(active_m, key=lambda x: x["pnl"])
            self.lbl_cal_best_worst.setText(f"{best_m['month']:02d}月({best_m['pnl']:+,}) / {worst_m['month']:02d}月({worst_m['pnl']:+,})")
        else:
            self.lbl_cal_best_worst.setText("暂无已结算月份")

        def fill_cal():
            self.tbl_monthly_cal.setRowCount(0)
            for m_data in rows:
                r = self.tbl_monthly_cal.rowCount()
                self.tbl_monthly_cal.insertRow(r)
                m_num = m_data["month"]
                exec_p = m_data["exec_periods"]
                hits = m_data["hit_periods"]
                busts = m_data["bust_rounds"]
                cost = m_data["cost"]
                payout = m_data["payout"]
                pnl = m_data["pnl"]

                m_item = create_centered_item(f"{target_y}年 {m_num:02d}月", "#38BDF8" if exec_p > 0 else "#64748B", exec_p > 0)
                if exec_p > 0:
                    m_item.setToolTip(f"双击穿透查看 {m_data['month_key']} 的全部逐期分区推荐明细")
                self.tbl_monthly_cal.setItem(r, 0, m_item)
                self.tbl_monthly_cal.setItem(r, 1, create_centered_item(m_data["range_str"], "#CBD5E1" if exec_p > 0 else "#64748B"))
                self.tbl_monthly_cal.setItem(r, 2, create_centered_item(f"{m_data['draw_count']} 期", None if m_data["draw_count"] > 0 else "#64748B"))

                if exec_p == 0:
                    for c_i, txt in [(3, "0 期"), (4, "-"), (5, "-"), (6, "0 元"), (7, "0 元"), (8, "0 元"), (9, "-")]:
                        self.tbl_monthly_cal.setItem(r, c_i, create_centered_item(txt, "#64748B"))
                else:
                    wr = hits / exec_p * 100.0
                    roi = (pnl / cost * 100.0) if cost > 0 else 0.0
                    m_col = "#10B981" if pnl > 0 else ("#F87171" if pnl < 0 else "#94A3B8")
                    self.tbl_monthly_cal.setItem(r, 3, create_centered_item(f"{exec_p} 期", "#E2E8F0", True))
                    self.tbl_monthly_cal.setItem(r, 4, create_centered_item(f"中 {hits} 期 / 断 {busts} 轮", "#34D399" if busts == 0 else "#FBBF24"))
                    self.tbl_monthly_cal.setItem(r, 5, create_centered_item(f"{wr:.1f}%", "#10B981" if wr >= 45.0 else "#FBBF24", True))
                    self.tbl_monthly_cal.setItem(r, 6, create_centered_item(f"{cost:,} 元"))
                    self.tbl_monthly_cal.setItem(r, 7, create_centered_item(f"{payout:,} 元"))
                    self.tbl_monthly_cal.setItem(r, 8, create_centered_item(f"{pnl:+,} 元", m_col, True))
                    self.tbl_monthly_cal.setItem(r, 9, create_centered_item(f"{roi:+.1f}%", m_col, True))

            sum_r = self.tbl_monthly_cal.rowCount()
            self.tbl_monthly_cal.insertRow(sum_r)
            sum_bg = "#182438"
            sum_items = [
                create_centered_item(f"📊 {target_y}年度合计", "#FBBF24", True, sum_bg),
                create_centered_item("01月01日 ~ 12月31日", "#FBBF24", True, sum_bg),
                create_centered_item(f"{total_draws} 期", "#E2E8F0", True, sum_bg),
                create_centered_item(f"{total_exec} 期", "#E2E8F0", True, sum_bg),
                create_centered_item(f"中 {total_hits} 期 / 断 {total_busts} 轮", "#38BDF8", True, sum_bg),
                create_centered_item(f"{total_wr:.1f}%", "#10B981", True, sum_bg),
                create_centered_item(f"{total_cost:,} 元", "#E2E8F0", True, sum_bg),
                create_centered_item(f"{total_payout:,} 元", "#E2E8F0", True, sum_bg),
                create_centered_item(f"{total_pnl:+,} 元", pnl_col, True, sum_bg),
                create_centered_item(f"{total_roi:+.1f}%", pnl_col, True, sum_bg),
            ]
            for c_i, it in enumerate(sum_items):
                self.tbl_monthly_cal.setItem(sum_r, c_i, it)

        fast_fill_table(self.tbl_monthly_cal, fill_cal)

    def on_monthly_cal_double_clicked(self, row, col):
        if row < 0 or row >= len(self._monthly_rows_cache):
            return
        m_data = self._monthly_rows_cache[row]
        if m_data["exec_periods"] <= 0:
            return
        idx = self.cb_detail_month.findData(m_data["month_key"])
        if idx >= 0:
            self.cb_detail_month.setCurrentIndex(idx)
            self.tab_widget.setCurrentIndex(0)

    def copy_monthly_calendar_report(self):
        if not self._monthly_rows_cache:
            return
        target_y = self.cb_cal_year.currentData() or datetime.now().year
        lines = [
            f"=== 📅 【{target_y}年 对角线与空间分区 AI智能推荐 月历回测战报 (1~12月)】 ===",
            f"● 分区模型: {self.cb_scheme.currentText()} | 锁区: {self.cb_lock.currentText()} | 倍投: {self.cb_staking.currentText()}",
            "------------------------------------------------------------------------"
        ]
        for m in self._monthly_rows_cache:
            if m["exec_periods"] == 0:
                lines.append(f"{m['month']:02d}月 ({m['range_str']}) | 0期 | 盈亏: 0元")
            else:
                wr = m["hit_periods"] / m["exec_periods"] * 100.0
                roi = (m["pnl"] / m["cost"] * 100.0) if m["cost"] > 0 else 0.0
                lines.append(
                    f"{m['month']:02d}月 ({m['range_str']}) | 执行 {m['exec_periods']:2d}期(中{m['hit_periods']}期/断{m['bust_rounds']}轮) "
                    f"| 命中率 {wr:5.1f}% | 投入 {m['cost']:7,}元 | 返还 {m['payout']:7,}元 | 净利 {m['pnl']:+8,}元 | ROI {roi:+5.1f}%"
                )
        QApplication.clipboard().setText("\n".join(lines))
        QMessageBox.information(self, "复制成功", f"已将 {target_y} 年度对角线分区推荐月历回测战报复制到剪贴板！")


class Grid7x7ClusterEngine:
    COORDS = {n: ((n - 1) // 7, (n - 1) % 7) for n in range(1, 50)}
    ROWS = np.array([(n - 1) // 7 for n in range(1, 50)], dtype=int)
    COLS = np.array([(n - 1) % 7 for n in range(1, 50)], dtype=int)
    TAILS = np.array([n % 10 for n in range(1, 50)], dtype=int)

    # 严格不含对角线的四大三角半区 + 正交四区
    ZONES = [
        {n - 1 for n in range(1, 50) if (n - 1) // 7 < (n - 1) % 7},          # 主对角右上21码(不含主对角线)
        {n - 1 for n in range(1, 50) if (n - 1) // 7 > (n - 1) % 7},          # 主对角左下21码(不含主对角线)
        {n - 1 for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 < 6},      # 副对角左上21码(不含副对角线)
        {n - 1 for n in range(1, 50) if (n - 1) // 7 + (n - 1) % 7 > 6},      # 副对角右下21码(不含副对角线)
        {n - 1 for n in range(1, 22)},                                        # 上三行21码
        {n - 1 for n in range(29, 50)},                                       # 下三行21码
    ]

    STRATEGY_PROFILES = {
        "G1_十字排斥浓缩36格+平码引力场(高胜率强攻)": {
            "kill_steps": 2,
            "w_neighbor": 1.60,
            "w_ortho": -1.40,
            "w_ping_grav": 1.85,
            "w_zone": 1.50,
            "w_omission": 1.20,
            "w_freq": 1.10,
            "w_diag_tail": 1.25
        },
        "G2_对角线三角区回补+八邻域马步网(对角主导)": {
            "kill_steps": 2,
            "w_neighbor": 2.10,
            "w_ortho": -0.60,
            "w_ping_grav": 1.30,
            "w_zone": 2.25,
            "w_omission": 0.95,
            "w_freq": 1.20,
            "w_diag_tail": 1.80
        },
        "G3_行列正交追热+四区极值回补(分区共振)": {
            "kill_steps": 2,
            "w_neighbor": 0.80,
            "w_ortho": 1.55,
            "w_ping_grav": 1.10,
            "w_zone": 2.30,
            "w_omission": 1.40,
            "w_freq": 1.45,
            "w_diag_tail": 0.90
        },
        "G4_平码六星引力核+冷码均值回归(防守反击)": {
            "kill_steps": 3,
            "w_neighbor": 1.15,
            "w_ortho": -1.10,
            "w_ping_grav": 2.35,
            "w_zone": 1.35,
            "w_omission": 2.25,
            "w_freq": -0.60,
            "w_diag_tail": 1.10
        },
        "G5_高频动量集群+尾数斜线传导(顺势收割)": {
            "kill_steps": 1,
            "w_neighbor": 1.35,
            "w_ortho": -0.45,
            "w_ping_grav": 1.40,
            "w_zone": 1.60,
            "w_omission": 0.60,
            "w_freq": 2.40,
            "w_diag_tail": 1.75
        }
    }

    @classmethod
    def ensure_chrono(cls, df):
        if df is None or df.empty:
            return pd.DataFrame()
        temp = df.copy()
        if "年份" in temp.columns and "期数" in temp.columns:
            temp["_y"] = pd.to_numeric(temp["年份"], errors="coerce").fillna(0).astype(int)
            temp = temp.sort_values(by=["_y", "期数"], ascending=[True, True]).drop(columns=["_y"])
            return temp.reset_index(drop=True)
        return temp.iloc[::-1].reset_index(drop=True)

    @classmethod
    def chebyshev_dist(cls, n1, n2):
        r1, c1 = cls.COORDS[n1]
        r2, c2 = cls.COORDS[n2]
        return max(abs(r1 - r2), abs(c1 - c2))

    @classmethod
    def compute_adaptive_bets(cls, base_bet, actual_codes_count, stages=3, odds=47, mode="盈利型(恒定每期盈利)", target_profit=500):
        bets = []
        cum_cost = 0
        odds = to_int(odds, 47)
        denom = max(1, odds - actual_codes_count)
        t_profit = max(10, to_int(target_profit, 500))

        if "平注" in mode:
            flat_b = max(1, int(np.ceil(max(1, to_int(t_profit * 0.85)) / denom)))
            return [flat_b] * stages

        inc_base_b = max(1, to_int(base_bet, 10))
        for s in range(1, stages + 1):
            if "递增" in mode:
                desired_p = to_int(t_profit * (0.7 + 0.45 * (s - 1)))
                b = max(inc_base_b if s == 1 else bets[-1] + 1, int(np.ceil((desired_p + cum_cost) / denom)))
            elif "防守" in mode:
                factor = 0.85 if s == 1 else (0.10 if s == 2 else 0.0)
                b = max(1, int(np.ceil((to_int(t_profit * factor) + cum_cost) / denom)))
            else:
                b = max(1, int(np.ceil((t_profit + cum_cost) / denom)))
            bets.append(b)
            cum_cost += b * actual_codes_count
        return bets

    @classmethod
    def extract_feature_vectors(cls, hist_sp, hist_pings=None):
        seq_len = len(hist_sp)
        F = np.zeros((7, 49), dtype=float)
        if seq_len == 0:
            return F, {1: set(), 2: set(), 3: set()}

        last_sp = hist_sp[-1]
        prev2_sp = hist_sp[-2] if seq_len >= 2 else last_sp
        r_last, c_last = cls.COORDS[last_sp]
        r_prev2, c_prev2 = cls.COORDS[prev2_sp]

        kill_map = {
            1: {hist_sp[-1]},
            2: set(hist_sp[-min(2, seq_len):]),
            3: set(hist_sp[-min(3, seq_len):])
        }

        dr = np.abs(cls.ROWS - r_last)
        dc = np.abs(cls.COLS - c_last)
        cheb_d = np.maximum(dr, dc)
        manh_d = dr + dc

        f_neighbor = np.where(cheb_d == 1, 1.35, np.where((cheb_d == 2) & (manh_d == 3), 1.25, np.where(cheb_d == 2, 0.85, 0.20)))
        cheb_d2 = np.maximum(np.abs(cls.ROWS - r_prev2), np.abs(cls.COLS - c_prev2))
        f_neighbor += np.where((cheb_d <= 2) & (cheb_d2 <= 2), 0.45, 0.0)
        F[0] = f_neighbor

        F[1] = np.where((cls.ROWS == r_last) | (cls.COLS == c_last), 1.0, 0.0)

        f_ping = np.zeros(49, dtype=float)
        if hist_pings and len(hist_pings[-1]) > 0:
            last_p_set = [int(x) for x in hist_pings[-1] if 1 <= int(x) <= 49]
            if last_p_set:
                p_rows = np.array([(p - 1) // 7 for p in last_p_set])
                p_cols = np.array([(p - 1) % 7 for p in last_p_set])
                for pr, pc in zip(p_rows, p_cols):
                    d_p = np.maximum(np.abs(cls.ROWS - pr), np.abs(cls.COLS - pc))
                    f_ping += np.where(d_p == 1, 0.42, 0.0)
                c_r, c_c = np.mean(p_rows), np.mean(p_cols)
                dist_center = np.sqrt((cls.ROWS - c_r) ** 2 + (cls.COLS - c_c) ** 2)
                f_ping += np.clip(1.2 - 0.35 * dist_center, 0.0, 1.2)
                for p_val in last_p_set:
                    f_ping[p_val - 1] -= 0.45
        F[2] = f_ping

        f_zone = np.zeros(49, dtype=float)
        for z_indices in cls.ZONES:
            om_z = 0
            for sp_v in reversed(hist_sp):
                if (sp_v - 1) in z_indices:
                    break
                om_z += 1
            z_bonus = min(1.5, 0.42 * om_z) if om_z >= 2 else (0.20 if om_z == 0 else 0.0)
            for idx_z in z_indices:
                f_zone[idx_z] += z_bonus
        F[3] = f_zone

        f_om = np.zeros(49, dtype=float)
        f_freq = np.zeros(49, dtype=float)
        w12 = hist_sp[-12:] if seq_len >= 12 else hist_sp
        w28 = hist_sp[-28:] if seq_len >= 28 else hist_sp

        for n in range(1, 50):
            om = 0
            for sp_v in reversed(hist_sp):
                if sp_v == n:
                    break
                om += 1
            if 6 <= om <= 34:
                f_om[n - 1] = 1.35
            elif 2 <= om < 6:
                f_om[n - 1] = 0.90
            elif 34 < om <= 55:
                f_om[n - 1] = 0.75
            else:
                f_om[n - 1] = 0.15
            f_freq[n - 1] = w12.count(n) * 0.85 + w28.count(n) * 0.40
        F[4] = f_om
        F[5] = f_freq

        diag1 = (cls.ROWS - cls.COLS) == (r_last - c_last)
        diag2 = (cls.ROWS + cls.COLS) == (r_last + c_last)
        f_diag = np.where(diag1 | diag2, 0.85, 0.0)

        last_tail = last_sp % 10
        tail_trans = np.ones(10, dtype=float) * 0.5
        for i in range(max(1, seq_len - 60), seq_len):
            if hist_sp[i - 1] % 10 == last_tail:
                tail_trans[hist_sp[i] % 10] += 1.0
        tail_trans /= np.max(tail_trans)
        f_tail = tail_trans[cls.TAILS]
        F[6] = f_diag + f_tail

        return F, kill_map

    @classmethod
    def score_from_features(cls, F, kill_map, profile):
        w_vec = np.array([
            profile.get("w_neighbor", 1.5),
            profile.get("w_ortho", -1.2),
            profile.get("w_ping_grav", 1.5),
            profile.get("w_zone", 1.4),
            profile.get("w_omission", 1.2),
            profile.get("w_freq", 1.0),
            profile.get("w_diag_tail", 1.2)
        ], dtype=float)

        raw_scores = np.dot(w_vec, F)
        k_steps = profile.get("kill_steps", 2)
        kill_set = set(kill_map.get(k_steps, set()))
        for k_num in kill_set:
            raw_scores[k_num - 1] -= 150.0

        valid_indices = [i for i in np.argsort(raw_scores)[::-1] if (i + 1) not in kill_set]
        top_s = raw_scores[valid_indices[:26]]
        std_s = max(0.05, float(np.std(top_s)))
        conc = float((np.mean(top_s[:14]) - np.mean(top_s[18:25])) / std_s)

        if conc >= 1.68:
            smart_k = 20
            k_reason = f"高维信号极度聚焦(集中度={conc:.2f}) ➔ 缩至 20 码博取最大赔率差(净赚27倍)"
        elif conc >= 1.48:
            smart_k = 21
            k_reason = f"信号断层明显(集中度={conc:.2f}) ➔ 精选 21 码高盈亏比集群"
        elif conc >= 1.30:
            smart_k = 22
            k_reason = f"盘面重心清晰(集中度={conc:.2f}) ➔ 配置 22 码攻守兼备"
        elif conc >= 1.15:
            smart_k = 23
            k_reason = f"能量中度均衡(集中度={conc:.2f}) ➔ 采用 23 码黄金中轴"
        elif conc >= 1.00:
            smart_k = 24
            k_reason = f"多区能量并存(集中度={conc:.2f}) ➔ 扩充 24 码宽网拦截"
        else:
            smart_k = 25
            k_reason = f"盘面分散震荡(集中度={conc:.2f}) ➔ 满配 25 码优先保命中率"

        scores_dict = {n: float(raw_scores[n - 1]) for n in range(1, 50)}
        ranked_codes = [i + 1 for i in valid_indices]
        selected_codes = sorted(ranked_codes[:smart_k])
        return scores_dict, selected_codes, ranked_codes, smart_k, kill_set, k_reason

    @classmethod
    def compute_number_scores(cls, history_sp_seq, history_ping_list=None, profile_name="G1_十字排斥浓缩36格+平码引力场(高胜率强攻)"):
        profile = cls.STRATEGY_PROFILES.get(profile_name, list(cls.STRATEGY_PROFILES.values())[0])
        F, kill_map = cls.extract_feature_vectors(history_sp_seq, history_ping_list)
        scores_dict, selected_codes, _, smart_k, kill_set, k_reason = cls.score_from_features(F, kill_map, profile)
        return scores_dict, selected_codes, smart_k, kill_set, k_reason

    @classmethod
    def compute_staking_plan(cls, k_codes, odds=47, step=1, prev_cum_cost=0, staking_mode="高利狙击倍投(1:2.2:4.5冲击40%+ROI)", base_unit=10):
        net_win_per_unit = max(1, odds - k_codes)

        if staking_mode == "恒定平注(每期固定单码注额)":
            bet_per_code = base_unit
        elif staking_mode == "温和递进(1:1.6:2.6轻倍投)":
            mults = [1.0, 1.6, 2.6]
            bet_per_code = max(base_unit, to_int(base_unit * mults[min(step - 1, 2)]))
        elif staking_mode == "高利狙击倍投(1:2.2:4.5冲击40%+ROI)":
            mults = [1.0, 2.2, 4.5]
            bet_per_code = max(base_unit, to_int(base_unit * mults[min(step - 1, 2)]))
        else:
            target_profits = [base_unit * 26, base_unit * 38, base_unit * 55]
            t_p = target_profits[min(step - 1, 2)]
            required_bet = int(np.ceil((prev_cum_cost + t_p) / net_win_per_unit))
            bet_per_code = max(base_unit, required_bet)

        period_cost = bet_per_code * k_codes
        expected_payout = bet_per_code * odds
        expected_net = expected_payout - (prev_cum_cost + period_cost)
        return bet_per_code, period_cost, expected_payout, expected_net

    @classmethod
    def backtest_monthly_cycle(
        cls, df, month_periods=30,
        profile_name="G1_十字排斥浓缩36格+平码引力场(高胜率强攻)",
        k_mode="智能动态码数(20~25码)",
        lock_mode="2期锁码追击(防换号踏空)",
        staking_mode="高利狙击倍投(1:2.2:4.5冲击40%+ROI)",
        odds=47, base_unit=10, precomputed_slices=None, custom_profile_dict=None,
        full_history_for_calendar=False
    ):
        if precomputed_slices is None:
            chrono_df = cls.ensure_chrono(df)
            total_len = len(chrono_df)
            if total_len < 10:
                return {
                    "details": [], "all_details": [], "net_pnl": 0, "total_cost": 0,
                    "total_payout": 0, "hits": 0, "total_p": 0, "hit_rate": 0.0,
                    "roi": 0.0, "max_drawdown": 0
                }

            all_sp = chrono_df["特码"].astype(int).tolist()
            all_periods = chrono_df["期数显示"].tolist() if "期数显示" in chrono_df.columns else [f"{p}期" for p in chrono_df["期数"].tolist()]
            all_dates = [parse_year_month(x)[3] for x in chrono_df["开奖时间"].tolist()] if "开奖时间" in chrono_df.columns else [""] * total_len
            ping_cols = ["平一", "平二", "平三", "平四", "平五", "平六"]
            all_pings = chrono_df[ping_cols].values.tolist() if all(c in chrono_df.columns for c in ping_cols) else [[] for _ in range(total_len)]

            start_idx = 8 if full_history_for_calendar else max(8, total_len - month_periods)
            slices = []
            for idx in range(start_idx, total_len):
                F, kill_map = cls.extract_feature_vectors(all_sp[:idx], all_pings[:idx])
                slices.append({
                    "period": all_periods[idx],
                    "date": str(all_dates[idx])[:10],
                    "prev_sp": all_sp[idx - 1],
                    "actual_sp": all_sp[idx],
                    "F": F,
                    "kill_map": kill_map
                })
        else:
            slices = precomputed_slices

        profile = custom_profile_dict or cls.STRATEGY_PROFILES.get(profile_name, list(cls.STRATEGY_PROFILES.values())[0])
        fixed_k = None
        if "固定" in k_mode:
            m = re.search(r'(\d+)', k_mode)
            fixed_k = int(m.group(1)) if m else 22

        max_lock_steps = 2 if "2期锁码" in lock_mode else (3 if "3期锁码" in lock_mode else 1)
        chase_total = max_lock_steps + 1 if max_lock_steps >= 2 else 3  # 追号总期数(含1期决胜)，与锁期配置联动

        all_details = []
        cur_step = 1
        cycle_cum_cost = 0
        running_pnl = 0
        locked_codes = None
        round_idx = 1

        for sl in slices:
            _, smart_codes, ranked_codes, smart_k, _, _ = cls.score_from_features(sl["F"], sl["kill_map"], profile)
            target_k = fixed_k if fixed_k is not None else smart_k

            if cur_step > 1 and cur_step <= chase_total and locked_codes is not None:
                prev_sp_val = sl["prev_sp"]
                kept = [c for c in locked_codes if c != prev_sp_val]
                for cand in ranked_codes:
                    if len(kept) >= len(locked_codes):
                        break
                    if cand not in kept and cand != prev_sp_val:
                        kept.append(cand)
                chosen_codes = sorted(kept)
                chosen_k = len(chosen_codes)
                mode_tag = f"🔒锁码追第{cur_step}期"
            else:
                chosen_k = target_k
                chosen_codes = sorted(ranked_codes[:chosen_k])
                locked_codes = list(chosen_codes)
                mode_tag = f"🎯首期建仓({chosen_k}码)" if cur_step == 1 else f"🔄换码追第{cur_step}期"

            bet_unit, p_cost, _, _ = cls.compute_staking_plan(
                chosen_k, odds=odds, step=cur_step, prev_cum_cost=cycle_cum_cost,
                staking_mode=staking_mode, base_unit=base_unit
            )

            actual_sp = sl["actual_sp"]
            is_hit = (actual_sp in chosen_codes)
            cycle_cum_cost += p_cost
            step_now = cur_step
            round_now = round_idx

            if is_hit:
                payout = bet_unit * odds
                p_net = payout - p_cost
                cycle_net = payout - cycle_cum_cost
                status_str = f"✔ {mode_tag}命中 (本轮净赚 {cycle_net:+,}元)"
                is_round_end = True
                round_won = True
                cur_step = 1
                cycle_cum_cost = 0
                locked_codes = None
                round_idx += 1
            else:
                payout = 0
                p_net = -p_cost
                if cur_step >= chase_total:
                    status_str = f"✘ {mode_tag}未中 ({chase_total}期断缆止损重置)"
                    is_round_end = True
                    round_won = False
                    cur_step = 1
                    cycle_cum_cost = 0
                    locked_codes = None
                    round_idx += 1
                else:
                    status_str = f"⏳ {mode_tag}未中 (进第{cur_step+1}期)"
                    is_round_end = False
                    round_won = False
                    cur_step += 1

            running_pnl += p_net
            all_details.append({
                "round_title": f"第 {round_now} 轮·第{step_now}期",
                "round_idx": round_now,
                "step_in_round": step_now,
                "is_round_end": is_round_end,
                "round_won": round_won,
                "period": sl["period"],
                "date": sl["date"],
                "settle_date": sl["date"],
                "prev_sp": sl["prev_sp"],
                "actual_sp": actual_sp,
                "chosen_k": chosen_k,
                "chosen_codes": chosen_codes,
                "bet_unit": bet_unit,
                "cost": p_cost,
                "payout": payout,
                "net_pnl": p_net,
                "cum_pnl": running_pnl,
                "is_hit": is_hit,
                "status": status_str
            })

        window_details = all_details[-month_periods:] if len(all_details) > month_periods else all_details
        total_p = len(window_details)
        hits = sum(1 for d in window_details if d["is_hit"])
        total_cost = sum(d["cost"] for d in window_details)
        total_payout = sum(d["payout"] for d in window_details)
        net_pnl = total_payout - total_cost
        hit_rate = (hits / total_p * 100.0) if total_p > 0 else 0.0
        roi = (net_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        win_run_pnl = 0
        win_peak = 0
        max_drawdown = 0
        for d in window_details:
            win_run_pnl += d["net_pnl"]
            d["cum_pnl"] = win_run_pnl
            if win_run_pnl > win_peak:
                win_peak = win_run_pnl
            dd = win_peak - win_run_pnl
            if dd > max_drawdown:
                max_drawdown = dd

        return {
            "profile_name": profile_name,
            "k_mode": k_mode,
            "lock_mode": lock_mode,
            "staking_mode": staking_mode,
            "details": window_details,
            "all_details": all_details,
            "total_p": total_p,
            "hits": hits,
            "hit_rate": hit_rate,
            "total_cost": total_cost,
            "total_payout": total_payout,
            "net_pnl": net_pnl,
            "roi": roi,
            "max_drawdown": max_drawdown
        }

    @classmethod
    def build_monthly_calendar_summary(cls, raw_df, all_details, target_year):
        target_y = int(target_year)
        draw_counts = {m: 0 for m in range(1, 13)}
        if raw_df is not None and not raw_df.empty and "开奖时间" in raw_df.columns:
            for dt_val in raw_df["开奖时间"].tolist():
                y, mo, _, _ = parse_year_month(dt_val)
                if y == target_y and mo is not None:
                    draw_counts[mo] += 1

        months_stats = {}
        for m in range(1, 13):
            last_day = calendar.monthrange(target_y, m)[1]
            months_stats[m] = {
                "year": target_y,
                "month": m,
                "month_key": f"{target_y:04d}-{m:02d}",
                "range_str": f"{m:02d}月01日 ~ {m:02d}月{last_day:02d}日",
                "draw_count": draw_counts[m],
                "exec_periods": 0,
                "hit_periods": 0,
                "win_rounds": 0,
                "bust_rounds": 0,
                "cost": 0,
                "payout": 0,
                "pnl": 0,
            }

        undated_cnt = 0
        for d in all_details or []:
            y, mo, _, _ = parse_year_month(d.get("settle_date", ""))
            if y is None or mo is None:
                undated_cnt += 1
                continue
            if y != target_y:
                continue
            bucket = months_stats[mo]
            if d.get("is_attack", True):
                bucket["exec_periods"] += 1
            if d.get("is_hit", False):
                bucket["hit_periods"] += 1
                bucket["win_rounds"] += 1
            elif d.get("is_round_end", False) and not d.get("round_won", False):
                bucket["bust_rounds"] += 1
            bucket["cost"] += to_int(d.get("cost", 0))
            bucket["payout"] += to_int(d.get("payout", 0))
            bucket["pnl"] += to_int(d.get("net_pnl", 0))

        rows = [months_stats[m] for m in range(1, 13)]
        return rows, undated_cnt

    @classmethod
    def exhaustive_optimize(cls, df, month_periods=30, odds=47, base_unit=10, yield_cb=None):
        chrono_df = cls.ensure_chrono(df)
        total_len = len(chrono_df)
        if total_len < 12:
            return []

        all_sp = chrono_df["特码"].astype(int).tolist()
        all_periods = chrono_df["期数显示"].tolist() if "期数显示" in chrono_df.columns else [f"{p}期" for p in chrono_df["期数"].tolist()]
        all_dates = [parse_year_month(x)[3] for x in chrono_df["开奖时间"].tolist()] if "开奖时间" in chrono_df.columns else [""] * total_len
        ping_cols = ["平一", "平二", "平三", "平四", "平五", "平六"]
        all_pings = chrono_df[ping_cols].values.tolist() if all(c in chrono_df.columns for c in ping_cols) else [[] for _ in range(total_len)]
        start_idx = max(8, total_len - month_periods)

        slices = []
        for idx in range(start_idx, total_len):
            F, kill_map = cls.extract_feature_vectors(all_sp[:idx], all_pings[:idx])
            slices.append({
                "period": all_periods[idx], "date": str(all_dates[idx])[:10],
                "prev_sp": all_sp[idx - 1], "actual_sp": all_sp[idx],
                "F": F, "kill_map": kill_map
            })

        candidate_kernels = []
        _ok_tick = 0  # 【卡顿优化】后台线程中周期性让出 GIL
        for ks in [1, 2]:
            for w_nb in [0.4, 1.8, -1.0]:
                for w_or in [-1.5, 0.0, 1.4]:
                    for w_pg in [0.5, 2.0, -1.0]:
                        for w_zn in [1.5, -1.2]:
                            for w_om_fq in [(1.6, 0.4), (0.4, 1.8), (-1.2, -1.2)]:
                                for w_dt in [1.5, -1.0]:
                                    _ok_tick += 1
                                    if yield_cb is not None and _ok_tick % 4 == 0:
                                        yield_cb()
                                    prof = {
                                        "kill_steps": ks, "w_neighbor": w_nb, "w_ortho": w_or,
                                        "w_ping_grav": w_pg, "w_zone": w_zn,
                                        "w_omission": w_om_fq[0], "w_freq": w_om_fq[1], "w_diag_tail": w_dt
                                    }
                                    w_vec = np.array([w_nb, w_or, w_pg, w_zn, w_om_fq[0], w_om_fq[1], w_dt])
                                    hit_21 = 0
                                    for sl in slices:
                                        sc = np.dot(w_vec, sl["F"])
                                        for kn in sl["kill_map"][ks]:
                                            sc[kn - 1] -= 150.0
                                        top21 = np.argsort(sc)[-21:] + 1
                                        if sl["actual_sp"] in top21:
                                            hit_21 += 1
                                    candidate_kernels.append((hit_21, prof))

        candidate_kernels.sort(key=lambda x: x[0], reverse=True)

        active_profiles = dict(cls.STRATEGY_PROFILES)
        for rank_i, (h_cnt, prof) in enumerate(candidate_kernels[:8], start=1):
            tag_or = "杀十字36格" if prof["w_ortho"] < 0 else ("追十字热行" if prof["w_ortho"] > 0 else "全盘均衡")
            tag_nb = "八邻域强攻" if prof["w_neighbor"] > 1.0 else ("外围反邻域" if prof["w_neighbor"] < 0 else "平码引力")
            k_name = f"★AI超算核#{rank_i}_{tag_or}+{tag_nb}(杀{prof['kill_steps']}期)"
            active_profiles[k_name] = prof
            cls.STRATEGY_PROFILES[k_name] = prof

        k_modes = [
            "智能动态码数(20~25码)",
            "固定20码(高赔率强攻)",
            "固定21码(黄金盈亏比)",
            "固定22码(均衡集群)",
            "固定23码(中轴覆盖)",
            "固定24码(宽网稳健)",
            "固定25码(最高命中率)"
        ]
        lock_modes = [
            "逐期动态换码(每期重算)",
            "2期锁码追击(防换号踏空)",
            "3期锁码追击(死咬高优集群)"
        ]
        staking_modes = [
            "高利狙击倍投(1:2.2:4.5冲击40%+ROI)",
            "智能阶梯追号(3期周期保盈)",
            "温和递进(1:1.6:2.6轻倍投)",
            "恒定平注(每期固定单码注额)"
        ]

        results = []
        for p_name, prof_dict in active_profiles.items():
            for km in k_modes:
                for lm in lock_modes:
                    for sm in staking_modes:
                        res = cls.backtest_monthly_cycle(
                            df=None, month_periods=month_periods, profile_name=p_name,
                            k_mode=km, lock_mode=lm, staking_mode=sm,
                            odds=odds, base_unit=base_unit,
                            precomputed_slices=slices, custom_profile_dict=prof_dict
                        )
                        results.append(res)

        results.sort(
            key=lambda x: (1 if x["roi"] >= 40.0 else 0, x["roi"], x["net_pnl"], x["hit_rate"], -x["max_drawdown"]),
            reverse=True
        )
        return results


class Grid7x7HeatmapWidget(QWidget):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumSize(380, 360)
        self.scores = {n: 0.0 for n in range(1, 50)}
        self.selected_codes = set()
        self.kill_set = set()
        self.last_sp = None

    def update_grid(self, scores, selected_codes, kill_set, last_sp):
        self.scores = scores or {n: 0.0 for n in range(1, 50)}
        self.selected_codes = set(selected_codes or [])
        self.kill_set = set(kill_set or [])
        self.last_sp = last_sp
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)

        w = self.width()
        h = self.height()
        painter.fillRect(0, 0, w, h, QColor("#0B0F17"))

        margin_left = 44
        margin_top = 36
        margin_right = 14
        margin_bottom = 14

        grid_w = w - margin_left - margin_right
        grid_h = h - margin_top - margin_bottom
        cell_w = grid_w / 7.0
        cell_h = grid_h / 7.0

        painter.setPen(QColor("#94A3B8"))
        font_hdr = QFont("Microsoft YaHei", 9, QFont.Weight.Bold)
        painter.setFont(font_hdr)
        for c in range(7):
            x = int(margin_left + c * cell_w)
            painter.drawText(x, 6, int(cell_w), 24, int(Qt.AlignmentFlag.AlignCenter), f"第{c+1}列")

        for r in range(7):
            y = int(margin_top + r * cell_h)
            painter.drawText(4, y, 36, int(cell_h), int(Qt.AlignmentFlag.AlignCenter), f"R{r+1}")

        for n in range(1, 50):
            r = (n - 1) // 7
            c = (n - 1) % 7
            x = int(margin_left + c * cell_w + 3)
            y = int(margin_top + r * cell_h + 3)
            cw = int(cell_w - 6)
            ch = int(cell_h - 6)

            is_last = (n == self.last_sp)
            is_killed = (n in self.kill_set)
            is_picked = (n in self.selected_codes)
            is_neighbor = (self.last_sp is not None and Grid7x7ClusterEngine.chebyshev_dist(self.last_sp, n) == 1)
            is_diag = (r == c) or (r + c == 6)

            if is_last or is_killed:
                bg_col = QColor("#450A0A")
                border_col = QColor("#EF4444")
                txt_col = QColor("#FCA5A5")
                tag_txt = "杀重号" if not is_last else "上期特/杀"
            elif is_picked:
                bg_col = QColor("#064E3B") if not is_neighbor else QColor("#0F5132")
                border_col = QColor("#10B981") if not is_neighbor else QColor("#FBBF24")
                txt_col = QColor("#ECFDF5")
                tag_txt = "★邻域主攻" if is_neighbor else ("◆对角优选" if is_diag else "✔优选集群")
            else:
                bg_col = QColor("#1A162B") if is_diag else QColor("#131C2E")
                border_col = QColor("#4C1D95") if is_diag else QColor("#23304A")
                txt_col = QColor("#A78BFA") if is_diag else QColor("#64748B")
                tag_txt = f"对角·{self.scores.get(n, 0.0):.1f}" if is_diag else f"{self.scores.get(n, 0.0):.1f}分"

            painter.setBrush(bg_col)
            painter.setPen(border_col)
            painter.drawRoundedRect(x, y, cw, ch, 6, 6)

            font_num = QFont("Segoe UI", 12, QFont.Weight.Bold)
            painter.setFont(font_num)
            painter.setPen(txt_col)
            painter.drawText(x, y + 2, cw, int(ch * 0.58), int(Qt.AlignmentFlag.AlignCenter), f"{n:02d}")

            font_tag = QFont("Microsoft YaHei", 8)
            painter.setFont(font_tag)
            tag_color = QColor("#FBBF24") if (is_picked and is_neighbor) else (QColor("#34D399") if is_picked else (QColor("#F87171") if is_killed else QColor("#64748B")))
            painter.setPen(tag_color)
            painter.drawText(x, y + int(ch * 0.52), cw, int(ch * 0.45), int(Qt.AlignmentFlag.AlignCenter), tag_txt)


class OptimizeCache:
    """\u7a77\u4e3e\u7ed3\u679c\u672c\u5730\u7f13\u5b58\uff1a\u4ee5\u6570\u636e\u6307\u7eb9\u4e3a\u952e\uff0c\u6570\u636e\u672a\u53d8\u65f6\u8df3\u8fc7\u91cd\u7b97\uff0c\u5b9e\u73b0\u79d2\u5f00\u3002"""
    _VERSION = 1

    @staticmethod
    def path():
        try:
            return os.path.join(get_app_dir(), ".optimize_cache.pkl")
        except Exception:
            return os.path.join(os.path.expanduser("~"), ".lotto_optimize_cache.pkl")

    @staticmethod
    def fingerprint(df, month_periods, odds, base_unit):
        if df is None or getattr(df, "empty", True):
            return ""
        try:
            latest = str(df.iloc[0]["\u671f\u6570"])
        except Exception:
            latest = ""
        return "|".join([str(len(df)), latest, str(month_periods), str(odds), str(base_unit)])

    @classmethod
    def load(cls, fp):
        if not fp:
            return None
        try:
            p = cls.path()
            if not os.path.exists(p):
                return None
            with open(p, "rb") as f:
                data = pickle.load(f)
            if (isinstance(data, dict) and data.get("version") == cls._VERSION
                    and data.get("fingerprint") == fp):
                return data
        except Exception:
            pass
        return None

    @classmethod
    def _read_all(cls):
        try:
            p = cls.path()
            if not os.path.exists(p):
                return {}
            with open(p, "rb") as f:
                data = pickle.load(f)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}

    @classmethod
    def load_snapshot(cls, fp):
        """读取上一次排行榜快照（方案B：本次 vs 上次变化高亮的对比基准）。"""
        if not fp:
            return {}
        data = cls._read_all()
        if data.get("version") == cls._VERSION and data.get("fingerprint") == fp:
            return data.get("rank_snapshot") or {}
        return {}

    @classmethod
    def save_snapshot(cls, fp, snapshot):
        """持久化本次排行榜快照，供下次刷新对比。"""
        if not fp:
            return
        try:
            data = cls._read_all()
            if data.get("version") != cls._VERSION or data.get("fingerprint") != fp:
                data = {"version": cls._VERSION, "fingerprint": fp}
            data["rank_snapshot"] = snapshot
            with open(cls.path(), "wb") as f:
                pickle.dump(data, f)
        except Exception:
            pass

    @classmethod
    def save(cls, fp, diag_results, ambush_results, ai_profiles):
        if not fp:
            return
        try:
            old = cls._read_all()
            snapshot = old.get("rank_snapshot") if (
                old.get("version") == cls._VERSION and old.get("fingerprint") == fp
            ) else {}
            data = {
                "version": cls._VERSION,
                "fingerprint": fp,
                "diag_results": diag_results,
                "ambush_results": ambush_results,
                "ai_profiles": ai_profiles,
                "rank_snapshot": snapshot,
            }
            with open(cls.path(), "wb") as f:
                pickle.dump(data, f)
        except Exception:
            pass


class OptimizeWorker(QThread):
    """\u5728\u540e\u53f0\u7ebf\u7a0b\u6267\u884c\u4e24\u8f6e\u7a77\u4e3e\uff0c\u907f\u514d\u963b\u585e GUI \u4e3b\u7ebf\u7a0b\u5bfc\u81f4\u542f\u52a8\u5361\u987f\u3002"""
    finished_ok = Signal(list, list, dict)  # diag_results, ambush_results, ai_profiles

    def __init__(self, df, month_periods, odds, base_unit, parent=None):
        super().__init__(parent)
        self._df = df
        self._month_periods = month_periods
        self._odds = odds
        self._base_unit = base_unit

    def run(self):
        # 【卡顿优化】降低本后台线程优先级，并在密集循环里短休眠让出 GIL，
        # 保证用户在同步完成后点击其他页面/控件时主线程能立即响应，不再卡顿。
        try:
            self.setPriority(QThread.Priority.LowestPriority)
        except Exception:
            pass

        def _yield():
            try:
                time.sleep(0.001)
            except Exception:
                pass

        try:
            diag_results = Grid7x7ClusterEngine.exhaustive_optimize(
                self._df, month_periods=self._month_periods,
                odds=self._odds, base_unit=self._base_unit, yield_cb=_yield
            )
            ambush_results = AntiManipulationAmbushEngine.exhaustive_ambush_search(
                self._df, span_limit=self._month_periods,
                odds=self._odds, base_unit=self._base_unit, yield_cb=_yield
            )
            ai_profiles = {
                k: v for k, v in Grid7x7ClusterEngine.STRATEGY_PROFILES.items()
                if str(k).startswith("\u2605AI\u8d85\u7b97\u6838#")
            }
            self.finished_ok.emit(diag_results, ambush_results, ai_profiles)
        except Exception:
            self.finished_ok.emit([], [], {})


class AmbushOptimizeWorker(QThread):
    """双正收益穷举专用后台线程：只跑 ambush 穷举（不重复跑 7×7），带进度回调，消除按钮同步卡顿。"""
    finished_ok = Signal(list)
    progress_msg = Signal(str)

    def __init__(self, df, span_limit, odds, base_unit, parent=None):
        super().__init__(parent)
        self._df = df
        self._span_limit = span_limit
        self._odds = odds
        self._base_unit = base_unit

    def run(self):
        try:
            self.setPriority(QThread.Priority.LowestPriority)
        except Exception:
            pass

        def _yield():
            try:
                time.sleep(0.001)
            except Exception:
                pass

        try:
            self.progress_msg.emit("⏳ 后台穷举中：猎网模式×反向×杀重×追号×风控全组合，界面可正常使用…")
            results = AntiManipulationAmbushEngine.exhaustive_ambush_search(
                self._df, span_limit=self._span_limit, odds=self._odds,
                base_unit=self._base_unit, yield_cb=_yield
            )
            self.finished_ok.emit(results or [])
        except Exception:
            self.finished_ok.emit([])


# ============================================================================
# 旧版系统业务方法（Lotto7x7ClusterSystem，逐字保留；UI外壳由统一类重写）
# ============================================================================
class Lotto7x7ClusterSystem(QMainWindow):
    def _build_kpi_card(self, title, default_val, accent_color="#38BDF8"):
        card = QFrame()
        card.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
        card.setStyleSheet(f"QFrame {{ background-color: #131A26; border: 1px solid #232E42; border-left: 3px solid {accent_color}; border-radius: 8px; padding: 4px 8px; }}")
        v = QVBoxLayout(card)
        v.setContentsMargins(4, 2, 4, 2)
        v.setSpacing(2)
        lbl_t = QLabel(title)
        lbl_t.setStyleSheet("color: #94A3B8; font-size: 12px; border: none; background: transparent;")
        v.addWidget(lbl_t)
        lbl_v = QLabel(default_val)
        lbl_v.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        lbl_v.setStyleSheet(f"color: {accent_color}; font-size: 14px; font-weight: bold; border: none; background: transparent;")
        v.addWidget(lbl_v)
        return card, lbl_v


    def create_anti_manipulation_ambush_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        layout.setContentsMargins(8, 6, 8, 6)
        layout.setSpacing(6)

        ctrl_frame = QFrame()
        ctrl_frame.setStyleSheet("background-color: #131A26; border: 1px solid #232E42; border-radius: 8px;")
        ctrl_v = QVBoxLayout(ctrl_frame)
        ctrl_v.setContentsMargins(10, 6, 10, 6)
        ctrl_v.setSpacing(5)

        # 【布局优化】原单行 16 个控件互相挤压导致文字截断，拆为三行逻辑分组，标签/数值完整可见
        row_model = QHBoxLayout()
        row_model.setSpacing(8)
        row_param = QHBoxLayout()
        row_param.setSpacing(8)
        row_action = QHBoxLayout()
        row_action.setSpacing(8)

        # 第一行：模型 / 模式选择
        row_model.addWidget(QLabel("🛡️ 猎网模式:"))
        self.cb_ambush_zone = QComboBox()
        self.cb_ambush_zone.addItems(list(AntiManipulationAmbushEngine.AMBUSH_ZONES.keys()))
        self.cb_ambush_zone.setMaximumWidth(260)
        self.cb_ambush_zone.currentIndexChanged.connect(self.render_ambush_tab)
        row_model.addWidget(self.cb_ambush_zone)

        self.chk_ambush_reverse = QCheckBox("🔄 反向买补集(把不中码当杀号)")
        self.chk_ambush_reverse.setChecked(True)
        self.chk_ambush_reverse.setToolTip("勾选后，将所选模型生成的号码直接作为【杀号池】剔除，反手购买提纯后的高胜率补集号码！")
        self.chk_ambush_reverse.setStyleSheet("color: #F43F5E; font-weight: bold;")
        self.chk_ambush_reverse.stateChanged.connect(self.render_ambush_tab)
        row_model.addWidget(self.chk_ambush_reverse)

        # 【需求6】全站算法模型纳入反向买下拉（独立分组标识）
        row_model.addWidget(QLabel("🌐全站模型:"))
        self.cb_ambush_allmodel = QComboBox()
        try:
            self.cb_ambush_allmodel.addItems(["— 选择全站算法模型 —"] + UnifiedModelRegistry.all_names(self.raw_full_df))
        except Exception:
            self.cb_ambush_allmodel.addItems(["— 选择全站算法模型 —"])
        self.cb_ambush_allmodel.setMaximumWidth(260)
        row_model.addWidget(self.cb_ambush_allmodel)
        row_model.addStretch()

        # 第二行：触发 / 窗口 / 杀重 / 风控参数
        row_param.addWidget(QLabel("触发阈值(M):"))
        self.sp_ambush_trig = QSpinBox()
        self.sp_ambush_trig.setRange(1, 6)
        self.sp_ambush_trig.setValue(1)
        self.sp_ambush_trig.setSuffix(" 期")
        self.sp_ambush_trig.valueChanged.connect(self.render_ambush_tab)
        row_param.addWidget(self.sp_ambush_trig)

        row_param.addWidget(QLabel("窗口(W):"))
        self.sp_ambush_window = QSpinBox()
        self.sp_ambush_window.setRange(1, 4)
        self.sp_ambush_window.setValue(3)
        self.sp_ambush_window.setSuffix(" 期")
        self.sp_ambush_window.valueChanged.connect(self.render_ambush_tab)
        row_param.addWidget(self.sp_ambush_window)

        row_param.addWidget(QLabel("杀重号:"))
        self.sp_ambush_kill = QSpinBox()
        self.sp_ambush_kill.setRange(0, 4)
        self.sp_ambush_kill.setValue(3)
        self.sp_ambush_kill.setSuffix(" 期")
        self.sp_ambush_kill.valueChanged.connect(self.render_ambush_tab)
        row_param.addWidget(self.sp_ambush_kill)

        row_param.addWidget(QLabel("资金风控:"))
        self.cb_ambush_ev_mode = QComboBox()
        self.cb_ambush_ev_mode.addItems([
            "正期望目标利润锁定(+EV恒定增利)",
            "高盈亏比轻追封顶(1:1.5:2.2防爆仓推荐)",
            "反买赢冲轻追(1:1.35:1.8超低回撤)",
            "恒定平注(零倍投·防断缆反买首选)"
        ])
        self.cb_ambush_ev_mode.setMaximumWidth(300)
        self.cb_ambush_ev_mode.currentIndexChanged.connect(self.render_ambush_tab)
        row_param.addWidget(self.cb_ambush_ev_mode)
        row_param.addStretch()

        self.sp_ambush_target_p = QSpinBox()
        self.sp_ambush_target_p.setRange(50, 50000)
        self.sp_ambush_target_p.setValue(250)
        self.sp_ambush_target_p.setVisible(False)

        # 第三行：操作按钮
        btn_opt_ambush = QPushButton("⚡ 穷举并刷新双正收益排行")
        btn_opt_ambush.setObjectName("btn_amber")
        btn_opt_ambush.setToolTip("生成排行后自动切换到排行页；双击任意行即可应用该组参数")
        btn_opt_ambush.clicked.connect(self.run_ambush_exhaustive_search)
        row_action.addWidget(btn_opt_ambush)

        btn_ambush_allmodel_bt = QPushButton("📊 反向统计回测")
        btn_ambush_allmodel_bt.setObjectName("btn_action")
        btn_ambush_allmodel_bt.clicked.connect(self.run_allmodel_reverse_backtest)
        row_action.addWidget(btn_ambush_allmodel_bt)
        row_action.addStretch()

        ctrl_v.addLayout(row_model)
        ctrl_v.addLayout(row_param)
        ctrl_v.addLayout(row_action)
        layout.addWidget(ctrl_frame)

        # 【需求6】全站算法模型反向买统计回测结果表
        allmodel_bt_box = QGroupBox("🌐 全站算法模型 · 反向买补集统计分析与回测 (对全站70模型逐一反向命中统计)")
        v_am_bt = QVBoxLayout(allmodel_bt_box)
        self.lbl_allmodel_bt_summary = QLabel("⏳ 点击【反向统计回测】对全站算法模型逐一反向买统计…")
        self.lbl_allmodel_bt_summary.setWordWrap(True)
        self.lbl_allmodel_bt_summary.setStyleSheet("color:#FBBF24;font-weight:bold;font-size:12.5px;padding:3px;")
        v_am_bt.addWidget(self.lbl_allmodel_bt_summary)
        self.tbl_allmodel_reverse_bt = QTableWidget()
        style_modern_table(self.tbl_allmodel_reverse_bt, 30)
        self.tbl_allmodel_reverse_bt.setColumnCount(7)
        self.tbl_allmodel_reverse_bt.setHorizontalHeaderLabels([
            "算法模型", "所属大类", "正向命中率", "反向命中率(覆盖)", "反向当前遗漏", "反买净ROI / 评级", "快捷操作"
        ])
        self.tbl_allmodel_reverse_bt.setToolTip("反买净ROI = 命中率×(赔率/覆盖码数−1) − (1−命中率)，与全站AI回测同口径；命中率高仅因补集买得多，不代表盈利")
        self.tbl_allmodel_reverse_bt.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_allmodel_reverse_bt.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        make_table_expandable(self.tbl_allmodel_reverse_bt, 150)
        v_am_bt.addWidget(self.tbl_allmodel_reverse_bt)
        layout.addWidget(allmodel_bt_box)

        cmd_box = QGroupBox("🧠 反向镜像精雕收割 · 当期实战指令面板 (基于反买补集精筛平码重号与死角，提纯20~21码；收益以实时回测为准)")
        # 【布局优化】原单行里标题/副信息与 EV 徽章+两按钮互相挤压，导致 21 码列表和免疫说明被
        # 截断成 "01, 02,…"。改为三行：标题整行、副信息整行（均开启自动换行），按钮独立一行右对齐。
        v_cmd = QVBoxLayout(cmd_box)
        v_cmd.setContentsMargins(10, 4, 10, 6)
        v_cmd.setSpacing(2)

        self.lbl_ambush_cmd_title = QLabel("🎯 当期反向收割状态: 正在计算反向互补精雕号码池...")
        self.lbl_ambush_cmd_title.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        self.lbl_ambush_cmd_title.setWordWrap(True)
        self.lbl_ambush_cmd_title.setStyleSheet("font-size: 13.5px; font-weight: bold; color: #FBBF24;")
        v_cmd.addWidget(self.lbl_ambush_cmd_title)

        self.lbl_ambush_cmd_sub = QLabel("● 反庄家操控正交免疫度与正期望精算: 等待数据...")
        self.lbl_ambush_cmd_sub.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        self.lbl_ambush_cmd_sub.setWordWrap(True)
        self.lbl_ambush_cmd_sub.setStyleSheet("font-size: 12px; color: #38BDF8;")
        v_cmd.addWidget(self.lbl_ambush_cmd_sub)

        h_cmd_act = QHBoxLayout()
        h_cmd_act.setSpacing(8)
        h_cmd_act.addStretch()

        self.lbl_ambush_ev_badge = QLabel("当期数学期望\nEV: --")
        self.lbl_ambush_ev_badge.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.lbl_ambush_ev_badge.setStyleSheet("background-color: #0D3B2E; color: #34D399; font-weight: bold; padding: 5px 12px; border-radius: 7px; border: 1px solid #10B981;")
        h_cmd_act.addWidget(self.lbl_ambush_ev_badge)

        self.btn_ambush_copy = QPushButton("📋 复制反买号码")
        self.btn_ambush_copy.setObjectName("btn_secondary")
        self.btn_ambush_copy.setFixedHeight(32)
        self.btn_ambush_copy.clicked.connect(self.copy_ambush_codes)
        h_cmd_act.addWidget(self.btn_ambush_copy)

        self.btn_ambush_bet = QPushButton("🎯 一键推送至实战看板")
        self.btn_ambush_bet.setObjectName("btn_green")
        self.btn_ambush_bet.setFixedHeight(32)
        self.btn_ambush_bet.clicked.connect(self.push_ambush_to_live)
        h_cmd_act.addWidget(self.btn_ambush_bet)
        v_cmd.addLayout(h_cmd_act)
        layout.addWidget(cmd_box)

        # ===== 【改造】本页所有表格统一按标签排列：点击标签显示对应整表（占满整页宽度）=====
        # 原设计把「本金精算表 + 正交雷达表」垂直堆在 40% 窄左栏、右栏再放 3 个回测子标签，
        # 导致每张表都被挤到显示不全。现合并为一排标签，每张表单独占满整页，彻底解决截断。
        # 汇总条作为所有标签共享的顶部信息条；正交说明并入「本金精算表」标签内。

        self.lbl_ambush_bt_summary = QLabel("正在回测正/反向战绩...")
        self.lbl_ambush_bt_summary.setWordWrap(True)
        self.lbl_ambush_bt_summary.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        self.lbl_ambush_bt_summary.setStyleSheet("background-color: #161F2E; color: #34D399; font-weight: bold; padding: 6px 10px; border-radius: 7px; border: 1px solid #263349;")
        layout.addWidget(self.lbl_ambush_bt_summary)

        self.ambush_sub_tabs = QTabWidget()
        self.ambush_sub_tabs.setTabPosition(QTabWidget.TabPosition.North)
        try:
            self.ambush_sub_tabs.setStyleSheet(
                "QTabBar::tab{padding:8px 16px;font-size:13px;}"
                "QTabWidget::pane{border:1px solid #263349;background:#0F1724;}"
            )
        except Exception:
            pass
        self._ambush_last_tab_idx = -1
        # 全页按钮在统一标签下不再需要；保留属性为 None，兼容可能残留的旧引用
        self.btn_ambush_fullpage = None
        self.btn_ambush_left_fullpage = None
        self._ambush_mid_splitter = None
        self._ambush_left_panel = None
        self._ambush_right_panel = None
        self._ambush_fullpage_on = False
        self._ambush_left_fullpage_on = False
        self._ambush_split_sizes = None

        # 标签1：正期望(+EV)本金精算表（含正交反操控说明）
        t_amb_plan = QWidget()
        v_ap = QVBoxLayout(t_amb_plan)
        v_ap.setContentsMargins(4, 4, 4, 4)
        self.lbl_ambush_orth_info = QLabel("正在计算该猎网对 12 生肖与红蓝绿波色的正交打散度...")
        self.lbl_ambush_orth_info.setWordWrap(True)
        self.lbl_ambush_orth_info.setStyleSheet("color: #34D399; font-size: 12px; padding: 4px;")
        v_ap.addWidget(self.lbl_ambush_orth_info)
        self.tbl_ambush_plan = QTableWidget()
        style_modern_table(self.tbl_ambush_plan, 34)
        self.tbl_ambush_plan.setColumnCount(7)
        self.tbl_ambush_plan.setHorizontalHeaderLabels(["狙击步数", "浓缩码数", "单码注额", "当期本金", "累计本金", "当期命中净利", "期望(+EV)"])
        self.tbl_ambush_plan.setToolTip("当期命中净利=返还−当期本金；本轮累计净利（含追号成本）见底部汇总与当期指令面板")
        # 现整页宽度充裕，Stretch 均分即可完整显示 7 列，无需横向滚动
        self.tbl_ambush_plan.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        v_ap.addWidget(self.tbl_ambush_plan, 1)
        self.ambush_sub_tabs.addTab(t_amb_plan, "📐 本金精算表")

        # 标签2：正交几何分区雷达表
        t_amb_radar = QWidget()
        v_arad = QVBoxLayout(t_amb_radar)
        v_arad.setContentsMargins(4, 4, 4, 4)
        self.tbl_ambush_radar = QTableWidget()
        style_modern_table(self.tbl_ambush_radar, 34)
        self.tbl_ambush_radar.setColumnCount(4)
        self.tbl_ambush_radar.setHorizontalHeaderLabels(["正交几何分区", "当前连续遗漏", "历史最大极值", "守株待兔信号"])
        self.tbl_ambush_radar.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        make_table_expandable(self.tbl_ambush_radar, 195)
        v_arad.addWidget(self.tbl_ambush_radar)
        self.ambush_sub_tabs.addTab(t_amb_radar, "🛡️ 正交几何分区雷达")

        # 标签3：逐期潜伏与出击回测明细
        t_amb_det = QWidget()
        v_ad = QVBoxLayout(t_amb_det)
        v_ad.setContentsMargins(4, 4, 4, 4)
        self.tbl_ambush_details = QTableWidget()
        style_modern_table(self.tbl_ambush_details, 30)
        self.tbl_ambush_details.setColumnCount(9)
        self.tbl_ambush_details.setHorizontalHeaderLabels(["期数", "日期", "潜伏/狙击状态", "锁定正交猎网", "购买码数", "开奖特码", "当期投入", "累计净盈利", "战果详情"])
        self.tbl_ambush_details.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        v_ad.addWidget(self.tbl_ambush_details)
        self.ambush_sub_tabs.addTab(t_amb_det, "📋 逐期潜伏与出击回测明细")

        # 标签4：守株待兔月历回测
        t_amb_cal = QWidget()
        v_ac = QVBoxLayout(t_amb_cal)
        v_ac.setContentsMargins(4, 4, 4, 4)
        self.tbl_ambush_cal = QTableWidget()
        style_modern_table(self.tbl_ambush_cal, 29)
        self.tbl_ambush_cal.setColumnCount(8)
        self.tbl_ambush_cal.setHorizontalHeaderLabels(["统计月份", "月内开奖", "实际出击期数", "狙中轮次/断缆", "月总投入", "月总返还", "月度实际盈亏", "月利润率(ROI)"])
        self.tbl_ambush_cal.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        v_ac.addWidget(self.tbl_ambush_cal)
        self.ambush_sub_tabs.addTab(t_amb_cal, "📅 守株待兔月历回测(1~12月)")

        # 标签5：近期+全库双正收益穷举排行
        t_amb_rank = QWidget()
        v_ank = QVBoxLayout(t_amb_rank)
        v_ank.setContentsMargins(4, 4, 4, 4)

        self.lbl_ambush_rank_hint = QLabel("")
        self.lbl_ambush_rank_hint.setWordWrap(True)
        self.lbl_ambush_rank_hint.setMinimumHeight(34)
        self.lbl_ambush_rank_hint.setStyleSheet(
            "color:#FBBF24;font-size:12px;padding:6px 10px;background:#131C2A;"
            "border:1px solid #2A364A;border-radius:6px;"
        )
        v_ank.addWidget(self.lbl_ambush_rank_hint)

        rank_bar = QHBoxLayout()
        self.btn_ambush_rank_refresh = QPushButton("⚡ 立即穷举并刷新排行")
        self.btn_ambush_rank_refresh.setObjectName("btn_amber")
        self.btn_ambush_rank_refresh.setToolTip("重新穷举当前参数空间，硬性筛选近期与全库累计净利同时为正的候选")
        self.btn_ambush_rank_refresh.clicked.connect(self.run_ambush_exhaustive_search)
        rank_bar.addWidget(self.btn_ambush_rank_refresh)
        self.btn_ambush_rank_force = QPushButton("🔄 强制重算")
        self.btn_ambush_rank_force.setObjectName("btn_secondary")
        self.btn_ambush_rank_force.setFixedWidth(96)
        self.btn_ambush_rank_force.setToolTip("忽略缓存，后台重新穷举当前参数空间（开奖数据未变时结果与缓存一致）")
        self.btn_ambush_rank_force.clicked.connect(self.force_recalc_ambush_rank)
        rank_bar.addWidget(self.btn_ambush_rank_force)
        self.btn_push_ambush_rank = QPushButton("🎯 推送选中行至实战看板")
        self.btn_push_ambush_rank.setObjectName("btn_amber")
        self.btn_push_ambush_rank.setToolTip("把当前点选行的号码设为全站焦点→同步预测→下发实战看板（与预测/追号同一口径）")
        self.btn_push_ambush_rank.clicked.connect(self.push_ambush_rank_row_to_live)
        rank_bar.addWidget(self.btn_push_ambush_rank)
        rank_bar.addStretch()
        v_ank.addLayout(rank_bar)

        self.tbl_ambush_rank = QTableWidget()
        style_modern_table(self.tbl_ambush_rank, 29)
        self.tbl_ambush_rank.setColumnCount(9)
        self.tbl_ambush_rank.setHorizontalHeaderLabels(["排名", "正/反向猎网模式", "杀重与追号窗口", "资金风控模式", "近期轮次胜率", "近期净盈利(ROI)", "最大回撤", "全库累计净利", "较上次变化"])
        self.tbl_ambush_rank.setToolTip("硬性筛选：仅保留近期净利与全库累计净利同时为正的候选；按综合质量分(近期ROI+全库净利+胜率−回撤)排序")
        self.tbl_ambush_rank.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_ambush_rank.horizontalHeader().setSectionResizeMode(8, QHeaderView.ResizeMode.Fixed)
        self.tbl_ambush_rank.setColumnWidth(8, 92)
        self.tbl_ambush_rank.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        self.tbl_ambush_rank.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
        self.tbl_ambush_rank.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.tbl_ambush_rank.setToolTip("双击任意一行：把该行参数应用到上方控制器，并切换到月历回测查看")
        self.tbl_ambush_rank.cellDoubleClicked.connect(self.apply_ambush_rank_row)
        v_ank.addWidget(self.tbl_ambush_rank, 1)
        self.ambush_sub_tabs.addTab(t_amb_rank, "🏆 近期+全库双正收益排行(双击应用)")
        self._update_ambush_rank_hint()

        # 【二级页面】单击任一标签 → 弹出独立大窗口显示该表完整内容（主页不切换）
        self._ambush_tab_prev = self.ambush_sub_tabs.currentIndex()
        self._ambush_popup_active = False
        try:
            self.ambush_sub_tabs.currentChanged.connect(self._on_ambush_subtab_changed)
            self.ambush_sub_tabs.tabBarClicked.connect(self._on_ambush_subtab_popup)
        except Exception:
            pass

        # 【只显示按钮】隐藏标签内容区：主页仅保留一排标签按钮，表格内容全部走二级弹窗查看。
        # 表格对象与数据仍驻留内存，弹窗打开时实时复制，因此隐藏不影响任何数据/回调。
        try:
            _stack = self.ambush_sub_tabs.findChild(QStackedWidget)
            if _stack is not None:
                _stack.setFixedHeight(0)
                _stack.hide()
            self.ambush_sub_tabs.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
            # 强制压到仅标签栏高度，避免隐藏内容后仍按 238px 的旧 sizeHint 留出大块空白
            self.ambush_sub_tabs.setMaximumHeight(40)
            self.ambush_sub_tabs.setToolTip("单击任一标签 → 弹出独立大窗口查看该表完整内容")
        except Exception:
            pass
        layout.addWidget(self.ambush_sub_tabs, 0)
        # 排行页操作提示与按钮属于该弹窗，保留在已隐藏的内容区内（v_ank），
        # 打开排行弹窗时由 _on_ambush_subtab_popup 动态注入弹窗，主页不再常显。
        return w

    def _on_ambush_subtab_changed(self, idx):
        """滚动记录标签切换，供弹窗关闭后恢复主页原显示。"""
        if getattr(self, "_ambush_popup_active", False):
            return
        self._ambush_tab_prev = idx

    def _on_ambush_subtab_popup(self, idx):
        """单击反买页子标签：弹出二级页面显示该标签完整表格，主页当前标签保持不变。"""
        if getattr(self, "_ambush_popup_active", False):
            return
        mapping = [
            ("📐 正期望(+EV)本金精算表", "tbl_ambush_plan", None),
            ("🛡️ 正交几何分区雷达", "tbl_ambush_radar", None),
            ("📋 逐期潜伏与出击回测明细", "tbl_ambush_details", None),
            ("📅 守株待兔月历回测(1~12月)", "tbl_ambush_cal", None),
            ("🏆 近期+全库双正收益排行", "tbl_ambush_rank", self.apply_ambush_rank_row),
        ]
        if not (0 <= idx < len(mapping)):
            return
        # currentChanged 在点击时已把 prev 滚动为点击前的标签；弹窗期间冻结记录
        prev_idx = getattr(self, "_ambush_tab_prev", 0)
        self._ambush_popup_active = True
        title, attr, dbl_cb = mapping[idx]
        src = getattr(self, attr, None)
        if src is None:
            self._ambush_popup_active = False
            QMessageBox.information(self, "提示", "该表尚未初始化。")
            return
        # 排行页数据可能尚未渲染，先确保渲染一次再弹出
        if attr == "tbl_ambush_rank" and not (getattr(self, "_ambush_opt_list", None) or []):
            self.render_ambush_tab()
        dlg = AmbushTablePopupDialog(self, title, src, double_click_cb=dbl_cb)
        # 【按钮归属】排行页的提示栏与三个操作按钮属于此弹窗，动态注入到弹窗内，
        # 主页标签内容区已隐藏，不再常显这些按钮。
        if attr == "tbl_ambush_rank":
            dlg.set_hint(getattr(self, "lbl_ambush_rank_hint", None).text()
                         if hasattr(self, "lbl_ambush_rank_hint") else "")
            dlg.add_button("⚡ 立即穷举并刷新排行", "btn_ambush_rank_refresh",
                           self.run_ambush_exhaustive_search,
                           "重新穷举当前参数空间，硬性筛选近期与全库累计净利同时为正的候选")
            dlg.add_button("🔄 强制重算", "btn_ambush_rank_force",
                           self.force_recalc_ambush_rank,
                           "忽略缓存，后台重新穷举（开奖数据未变时结果与缓存一致）", width=110)
            # 推送按钮读取弹窗自己的表格选中行，而非主页隐藏表格
            dlg.add_button("🎯 推送选中行至实战看板", "btn_push_ambush_rank",
                           lambda: self.push_ambush_rank_row_to_live(source_tbl=dlg._tbl),
                           "把弹窗中点选行的号码设为焦点→同步预测→下发实战看板")
            self._ambush_rank_popup = dlg
        dlg.exec()
        if getattr(self, "_ambush_rank_popup", None) is dlg:
            self._ambush_rank_popup = None
        # 主页恢复到点击前的标签，不因查看弹出窗口而切换
        try:
            self.ambush_sub_tabs.blockSignals(True)
            self.ambush_sub_tabs.setCurrentIndex(prev_idx)
            self.ambush_sub_tabs.blockSignals(False)
        except Exception:
            pass
        self._ambush_tab_prev = prev_idx
        self._ambush_popup_active = False

    def _on_ambush_tabbar_clicked(self, idx):
        """再次单击当前已选中的回测标签 → 切换该区域全页显示/还原。"""
        if getattr(self, "_ambush_last_tab_idx", -1) == idx:
            self.toggle_ambush_fullpage()
        self._ambush_last_tab_idx = idx

    def _ambush_restore_split(self):
        """还原左右分栏到进入全页前的尺寸，并复位两侧按钮。"""
        sp = getattr(self, "_ambush_mid_splitter", None)
        if sp is None:
            return
        sizes = getattr(self, "_ambush_split_sizes", None)
        self._ambush_left_panel.setVisible(True)
        self._ambush_right_panel.setVisible(True)
        if sizes and len(sizes) == 2:
            sp.setSizes(sizes)
        else:
            sp.setStretchFactor(0, 4)
            sp.setStretchFactor(1, 6)
        self._ambush_fullpage_on = False
        self._ambush_left_fullpage_on = False
        try:
            if getattr(self, "btn_ambush_fullpage", None):
                self.btn_ambush_fullpage.setText("⛶ 全页显示")
                self.btn_ambush_fullpage.setToolTip("点击将当前回测表全页显示，再次点击还原；也可再次单击已选中的标签")
        except Exception:
            pass
        try:
            if getattr(self, "btn_ambush_left_fullpage", None):
                self.btn_ambush_left_fullpage.setText("⛶ 全页")
                self.btn_ambush_left_fullpage.setToolTip("点击将本精算表全页显示，再次点击还原左右分栏")
        except Exception:
            pass

    def toggle_ambush_fullpage(self):
        """（统一标签后已不使用）右侧回测区全页显示/还原，保留兼容旧调用。"""
        if not getattr(self, "_ambush_mid_splitter", None):
            return
        if getattr(self, "_ambush_fullpage_on", False):
            self._ambush_restore_split()
            return
        sp = self._ambush_mid_splitter
        # 若当前是左侧全页，先整体还原再进入右侧全页
        if getattr(self, "_ambush_left_fullpage_on", False):
            self._ambush_restore_split()
        self._ambush_split_sizes = sp.sizes()
        self._ambush_left_panel.setVisible(False)
        self._ambush_right_panel.setVisible(True)
        QTimer.singleShot(0, lambda: sp.setSizes([0, max(600, sp.width())]))
        self._ambush_fullpage_on = True
        try:
            if getattr(self, "btn_ambush_fullpage", None):
                self.btn_ambush_fullpage.setText("↩ 还原分栏")
                self.btn_ambush_fullpage.setToolTip("点击还原为左右 4:6 分栏")
        except Exception:
            pass

    def toggle_ambush_left_fullpage(self):
        """（统一标签后已不使用）左侧精算表全页显示/还原，保留兼容旧调用。"""
        if not getattr(self, "_ambush_mid_splitter", None):
            return
        if getattr(self, "_ambush_left_fullpage_on", False):
            self._ambush_restore_split()
            return
        sp = self._ambush_mid_splitter
        # 若当前是右侧全页，先整体还原再进入左侧全页
        if getattr(self, "_ambush_fullpage_on", False):
            self._ambush_restore_split()
        self._ambush_split_sizes = sp.sizes()
        self._ambush_right_panel.setVisible(False)
        self._ambush_left_panel.setVisible(True)
        QTimer.singleShot(0, lambda: sp.setSizes([max(600, sp.width()), 0]))
        self._ambush_left_fullpage_on = True
        try:
            if getattr(self, "btn_ambush_left_fullpage", None):
                self.btn_ambush_left_fullpage.setText("↩ 还原分栏")
                self.btn_ambush_left_fullpage.setToolTip("点击还原为左右 4:6 分栏")
        except Exception:
            pass


    def render_ambush_tab(self):
        if not hasattr(self, 'cb_ambush_zone') or self.raw_df is None or len(self.raw_df) < 10:
            return
        zk = self.cb_ambush_zone.currentText()
        trig_m = self.sp_ambush_trig.value()
        chase_w = self.sp_ambush_window.value()
        kill_k = self.sp_ambush_kill.value()
        ev_mode = self.cb_ambush_ev_mode.currentText()
        target_p = self.sp_ambush_target_p.value()
        force_rev = self.chk_ambush_reverse.isChecked()
        odds = self.get_odds()
        base_u = self.sp_base_unit.value() if hasattr(self, 'sp_base_unit') else 10
        span_limit = self.sp_bt_periods.value() if hasattr(self, 'sp_bt_periods') else 30

        res = AntiManipulationAmbushEngine.simulate_ambush_backtest(
            self.raw_df, zone_key=zk, trigger_omission=trig_m, chase_window=chase_w,
            kill_recent_sp=kill_k, ev_mode=ev_mode, base_profit_target=target_p,
            base_unit=base_u, odds=odds, span_limit=span_limit, force_reverse=force_rev
        )
        self._last_ambush_res = res

        latest_date = str(self.raw_df.iloc[0].get("开奖时间", "") or "")
        orth = AntiManipulationAmbushEngine.compute_anti_manipulation_orthogonality(res["next_codes"], latest_date)
        codes_str = ", ".join(f"{n:02d}" for n in res["next_codes"])

        if res["next_state"] == "ATTACK":
            self.lbl_ambush_cmd_title.setText(
                f"🔥 【出击信号已触发！】当前锁定: 【{res['next_zone_name']}】 "
                f"➔ 第 {res['next_step']}/{chase_w} 期狙击 | 购买 {len(res['next_codes'])} 码: {codes_str}"
            )
            self.lbl_ambush_cmd_title.setStyleSheet("font-size: 13.5px; font-weight: bold; color: #10B981;")
            self.lbl_ambush_ev_badge.setText(f"当期正期望出击\nEV: {res['next_math_ev']:+.1f} 元")
            self.lbl_ambush_ev_badge.setStyleSheet("background-color: #064E3B; color: #34D399; font-weight: bold; padding: 5px 12px; border-radius: 7px; border: 1px solid #10B981;")
        else:
            self.lbl_ambush_cmd_title.setText(
                f"🛑 【空仓潜伏中 · 本期投入 0 元】当前重点盯防: 【{res['next_zone_name']}】 "
                f"(需满阈值 {trig_m} 期才出击) ➔ 预备号码({len(res['next_codes'])}码): {codes_str}"
            )
            self.lbl_ambush_cmd_title.setStyleSheet("font-size: 13.5px; font-weight: bold; color: #FBBF24;")
            self.lbl_ambush_ev_badge.setText("空仓观望避险\n本期成本: 0 元")
            self.lbl_ambush_ev_badge.setStyleSheet("background-color: #451A03; color: #FBBF24; font-weight: bold; padding: 5px 12px; border-radius: 7px; border: 1px solid #D97706;")

        # 【勾稽修正】波色是否均衡由实测离散度判断，不再写死"均匀打散"；净利区分当期/本轮口径
        import re as _re
        _cnts = [int(v) for v in _re.findall(r"\d+", str(orth.get("color_dist", "")))]
        _spread = (max(_cnts) - min(_cnts)) if len(_cnts) >= 3 else 0
        _balance = "分布均衡" if _spread <= 3 else ("轻度偏斜" if _spread <= 6 else "明显偏斜")
        _cycle_hit_profit = res.get("next_cycle_hit_profit", res["next_hit_profit"])
        self.lbl_ambush_cmd_sub.setText(
            f"● 反庄家操控免疫指数: {orth['immunity_score']}分 (涵盖 {orth['zodiac_cov']}/12 生肖 · 波色分布 {orth['color_dist']} · {_balance})  |  "
            f"当期回补胜率(近30期实测): {res['next_cond_prob']:.1f}%  |  建议单码: {res['next_bet_unit']}元/码 · "
            f"当期本金 {res['next_cost']}元 ➔ 当期命中净赚 {res['next_hit_profit']:+,}元"
            f"（本轮累计净赚 {_cycle_hit_profit:+,}元，含追号成本）"
        )
        self.lbl_ambush_orth_info.setText(f"🛡️ 正交反操控验证：该猎网涵盖 {orth['zodiac_cov']} 个生肖、{orth['color_dist']}，庄家无论杀哪个热门生肖，掉入本网的数学概率恒定！")

        self.tbl_ambush_plan.setRowCount(0)
        cum_c = 0
        k_cnt = max(1, len(res["next_codes"]))
        cond_p = max(0.48, res["next_cond_prob"] / 100.0)
        for s_i in range(1, chase_w + 1):
            b_u, p_c, tot_c, pay, hit_net, m_ev, cyc_net = AntiManipulationAmbushEngine.calc_positive_ev_bet(
                k_cnt, odds=odds, step=s_i, prev_cum_cost=cum_c,
                cond_win_prob=min(0.72, cond_p + 0.04 * (s_i - 1)), base_profit_target=target_p, ev_mode=ev_mode, base_unit=base_u
            )
            cum_c = tot_c
            r = self.tbl_ambush_plan.rowCount()
            self.tbl_ambush_plan.insertRow(r)
            self.tbl_ambush_plan.setItem(r, 0, create_centered_item(f"第 {s_i} 期"))
            self.tbl_ambush_plan.setItem(r, 1, create_centered_item(f"{k_cnt} 码", "#38BDF8", True))
            self.tbl_ambush_plan.setItem(r, 2, create_centered_item(f"{b_u} 元/码", "#FBBF24", True))
            self.tbl_ambush_plan.setItem(r, 3, create_centered_item(f"{p_c:,} 元"))
            self.tbl_ambush_plan.setItem(r, 4, create_centered_item(f"{tot_c:,} 元", "#94A3B8"))
            _pnl_it = create_centered_item(f"{hit_net:+,} 元", "#10B981" if hit_net >= 0 else "#F87171", True)
            _pnl_it.setToolTip(f"当期口径：返还 {pay:,} − 当期本金 {p_c:,} = {hit_net:+,} 元；本轮累计净利(含追号) {cyc_net:+,} 元")
            self.tbl_ambush_plan.setItem(r, 5, _pnl_it)
            self.tbl_ambush_plan.setItem(r, 6, create_centered_item(f"EV {m_ev:+.0f}元", "#34D399" if m_ev >= 0 else "#F87171", True))

        self.tbl_ambush_radar.setRowCount(0)
        om_map, max_map = res.get("om_now_map", {}), res.get("max_om_map", {})
        for base_k in AntiManipulationAmbushEngine.STATIC_KEYS:
            z_def = AntiManipulationAmbushEngine.AMBUSH_ZONES[base_k]
            r = self.tbl_ambush_radar.rowCount()
            self.tbl_ambush_radar.insertRow(r)
            c_om, m_om = om_map.get(base_k, 0), max_map.get(base_k, 0)
            is_trig = (c_om >= trig_m)
            self.tbl_ambush_radar.setItem(r, 0, create_centered_item(z_def["short"], "#F8FAFC", True))
            self.tbl_ambush_radar.setItem(r, 1, create_centered_item(f"连漏 {c_om} 期", "#10B981" if is_trig else "#94A3B8", is_trig))
            self.tbl_ambush_radar.setItem(r, 2, create_centered_item(f"极值 {m_om} 期"))
            self.tbl_ambush_radar.setItem(r, 3, create_centered_item("🔥 已达阈值·可狙击" if is_trig else f"🛑 潜伏(差{trig_m-c_om}期)", "#10B981" if is_trig else "#FBBF24", is_trig))

        full_year_pnl = sum(d["net_pnl"] for d in res.get("all_details", []))
        pnl_col = "#10B981" if full_year_pnl >= 0 else "#F87171"
        _full_n = len(res.get("all_details", []))
        self.lbl_ambush_bt_summary.setText(
            f"📊 近 {res['total_p']} 期回测 ➔ 空仓避险: {res['ambush_wait_p']} 期 | 实际出击: {res['attack_p']} 期 | "
            f"轮次胜率: {res['round_win_rate']:.1f}% ({res['win_rounds']}胜/{res['bust_rounds']}断) | 近期净利: {res['net_pnl']:+,}元 (ROI: {res['roi']:+.1f}%) | "
            f"全库({_full_n}期)累计总净利: {full_year_pnl:+,}元"
        )
        self.lbl_ambush_bt_summary.setStyleSheet(f"background-color: #161F2E; color: {pnl_col}; font-weight: bold; padding: 6px 10px; border-radius: 7px; border: 1px solid #263349;")

        def fill_amb_det():
            self.tbl_ambush_details.setRowCount(0)
            for d in reversed(res["details"]):
                r = self.tbl_ambush_details.rowCount()
                self.tbl_ambush_details.insertRow(r)
                is_atk = d["is_attack"]
                self.tbl_ambush_details.setItem(r, 0, create_centered_item(d["period"]))
                self.tbl_ambush_details.setItem(r, 1, create_centered_item(d["date"], "#94A3B8"))
                self.tbl_ambush_details.setItem(r, 2, create_centered_item(d["round_title"], "#38BDF8" if is_atk else "#64748B", is_atk))
                self.tbl_ambush_details.setItem(r, 3, create_centered_item(d["zone_short"], "#FBBF24" if is_atk else "#64748B"))
                k_it = create_centered_item(f"{d['chosen_k']} 码" if is_atk else "0码(空仓)")
                if is_atk:
                    k_it.setToolTip("当期所买号码:\n" + ", ".join(f"{n:02d}" for n in d["chosen_codes"]))
                self.tbl_ambush_details.setItem(r, 4, k_it)
                self.tbl_ambush_details.setItem(r, 5, create_centered_item(f"{d['actual_sp']:02d}", "#10B981" if d["is_hit"] else "#E2E8F0", True))
                self.tbl_ambush_details.setItem(r, 6, create_centered_item(f"{d['cost']:,} 元" if is_atk else "0 元"))
                cp = d["cum_pnl"]
                self.tbl_ambush_details.setItem(r, 7, create_centered_item(f"{cp:+,} 元", "#10B981" if cp >= 0 else "#F87171", True))
                st_c = "#10B981" if d["is_hit"] else ("#F87171" if "止损" in d["status"] else ("#FBBF24" if is_atk else "#64748B"))
                self.tbl_ambush_details.setItem(r, 8, create_centered_item(d["status"], st_c, d["is_hit"]))

        fast_fill_table(self.tbl_ambush_details, fill_amb_det)

        target_y = self.cb_cal_year.currentData() if (hasattr(self, 'cb_cal_year') and self.cb_cal_year.currentData()) else datetime.now().year
        cal_rows, _ = Grid7x7ClusterEngine.build_monthly_calendar_summary(self.raw_df, res["all_details"], target_y)
        self.tbl_ambush_cal.setRowCount(0)
        tot_d, tot_ep, tot_w, tot_b, tot_c, tot_p, tot_pnl = 0, 0, 0, 0, 0, 0, 0
        for m_d in cal_rows:
            r = self.tbl_ambush_cal.rowCount()
            self.tbl_ambush_cal.insertRow(r)
            ep, pnl = m_d["exec_periods"], m_d["pnl"]
            tot_d += m_d["draw_count"]
            tot_ep += ep
            tot_w += m_d["win_rounds"]
            tot_b += m_d["bust_rounds"]
            tot_c += m_d["cost"]
            tot_p += m_d["payout"]
            tot_pnl += pnl
            roi = (pnl / m_d["cost"] * 100.0) if m_d["cost"] > 0 else 0.0
            col = "#10B981" if pnl > 0 else ("#F87171" if pnl < 0 else "#64748B")
            self.tbl_ambush_cal.setItem(r, 0, create_centered_item(f"{target_y}年 {m_d['month']:02d}月", "#38BDF8" if ep > 0 else "#64748B", ep > 0))
            self.tbl_ambush_cal.setItem(r, 1, create_centered_item(f"{m_d['draw_count']} 期"))
            self.tbl_ambush_cal.setItem(r, 2, create_centered_item(f"出击 {ep} 期" if ep > 0 else "0 期"))
            self.tbl_ambush_cal.setItem(r, 3, create_centered_item(f"胜 {m_d['win_rounds']} / 断 {m_d['bust_rounds']}" if ep > 0 else "-"))
            self.tbl_ambush_cal.setItem(r, 4, create_centered_item(f"{m_d['cost']:,} 元"))
            self.tbl_ambush_cal.setItem(r, 5, create_centered_item(f"{m_d['payout']:,} 元"))
            self.tbl_ambush_cal.setItem(r, 6, create_centered_item(f"{pnl:+,} 元", col, True))
            self.tbl_ambush_cal.setItem(r, 7, create_centered_item(f"{roi:+.1f}%" if ep > 0 else "-", col, True))

        sum_r = self.tbl_ambush_cal.rowCount()
        self.tbl_ambush_cal.insertRow(sum_r)
        sum_bg = "#182438"
        tot_roi = (tot_pnl / tot_c * 100.0) if tot_c > 0 else 0.0
        sum_col = "#10B981" if tot_pnl >= 0 else "#F87171"
        for c_i, it in enumerate([
            create_centered_item(f"📊 {target_y}年度合计", "#FBBF24", True, sum_bg),
            create_centered_item(f"{tot_d} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"出击 {tot_ep} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"胜 {tot_w} / 断 {tot_b}", "#38BDF8", True, sum_bg),
            create_centered_item(f"{tot_c:,} 元", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_p:,} 元", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{tot_pnl:+,} 元", sum_col, True, sum_bg),
            create_centered_item(f"{tot_roi:+.1f}%", sum_col, True, sum_bg),
        ]):
            self.tbl_ambush_cal.setItem(sum_r, c_i, it)


    def _update_ambush_rank_hint(self, applied_idx=None):
        """维护穷举排行页的空状态、双击指引与应用反馈。"""
        lbl = getattr(self, "lbl_ambush_rank_hint", None)
        if lbl is None:
            return
        rows = getattr(self, "_ambush_opt_list", []) or []
        warn_qss = (
            "color:#FBBF24;font-size:12px;padding:6px 10px;background:#131C2A;"
            "border:1px solid #2A364A;border-radius:6px;"
        )
        ok_qss = (
            "color:#34D399;font-size:12px;padding:6px 10px;background:#0C241D;"
            "border:1px solid #1E6B52;border-radius:6px;"
        )
        if not rows:
            lbl.setText(
                "⚠ 当前暂无排行数据。点击上方【⚡ 穷举并刷新双正收益排行】或本页"
                "【⚡ 立即穷举并刷新排行】生成；生成后双击任意一行即可应用参数。"
            )
            lbl.setStyleSheet(warn_qss)
            return
        if applied_idx is not None and 0 <= applied_idx < len(rows):
            picked = rows[applied_idx]
            lbl.setText(
                f"✅ 已应用第 {applied_idx + 1} 行参数："
                f"{str(picked.get('param_zone_key', ''))[:18]}"
                f"（杀{picked.get('param_kill_k', '-')}重 · 追{picked.get('param_chase_w', '-')}期）。"
                "双击其他行可继续切换。"
            )
        else:
            chg = getattr(self, "_ambush_last_changes", None) or {}
            if chg:
                chg_txt = (
                    f"本次较上次：新入榜 {chg.get('new', 0)} · 名次上升 {chg.get('up', 0)} · "
                    f"名次下降 {chg.get('down', 0)} · 持平 {chg.get('flat', 0)}（末列↑↓标记）。"
                )
            else:
                chg_txt = "首次生成榜单，暂无上次对比基准。"
            lbl.setText(
                f"✅ 已硬性筛出 {len(rows)} 组「近期+全库双正」候选（近期净利>0 且 全库累计净利>0，按综合质量分排序）。"
                + chg_txt
                + "双击任意一行应用参数并自动切到【月历回测】；也可在点选后点【推送选中行至实战看板】联动全站。"
            )
        lbl.setStyleSheet(ok_qss)


    def run_ambush_exhaustive_search(self, force=False):
        """【方案A】穷举刷新走后台线程+缓存：缓存命中秒开，未命中后台算，全程不阻塞 GUI。

        force=True 时忽略缓存强制后台重算（供"强制重算"入口使用）。
        """
        if self.raw_df is None or len(self.raw_df) < 15:
            QMessageBox.information(self, "提示", "开奖数据不足 15 期，无法执行穷举排行。")
            return
        # 已有穷举在跑则忽略重复点击，避免叠加卡顿
        if getattr(self, "_ambush_worker", None) is not None and self._ambush_worker.isRunning():
            if hasattr(self, "lbl_status"):
                self.lbl_status.setText("● 后台穷举进行中，请稍候完成再重试…")
            return
        mp = self.sp_bt_periods.value() if hasattr(self, "sp_bt_periods") else 30
        odds = self.get_odds()
        base = self.sp_base_unit.value() if hasattr(self, "sp_base_unit") else 10
        fp = OptimizeCache.fingerprint(self.raw_df, mp, odds, base)

        # 缓存命中且非强制：直接秒开，并在提示栏说明"数据未变化"这一勾稽事实
        if not force:
            cached = OptimizeCache.load(fp)
            if cached is not None and cached.get("ambush_results"):
                self._apply_ambush_results(cached.get("ambush_results") or [])
                if hasattr(self, "ambush_sub_tabs"):
                    self.ambush_sub_tabs.setCurrentIndex(4)
                if hasattr(self, "lbl_status"):
                    self.lbl_status.setText(
                        "● 已秒开缓存的穷举排行：开奖数据/参数未变化，穷举结果必然一致（如需强制重算请点【强制重算】）"
                    )
                return

        # 未命中或强制：后台线程计算，按钮禁用 + 进度提示，界面不卡
        if hasattr(self, "btn_ambush_rank_refresh"):
            self.btn_ambush_rank_refresh.setEnabled(False)
            self.btn_ambush_rank_refresh.setText("⏳ 后台穷举中…")
        # 弹窗打开时同步禁用弹窗内的穷举按钮（按钮现归属弹窗）
        if getattr(self, "_ambush_rank_popup", None) is not None:
            self._ambush_rank_popup.set_button_busy("btn_ambush_rank_refresh", True)
        if hasattr(self, "lbl_ambush_rank_hint"):
            self.lbl_ambush_rank_hint.setText("⏳ 后台正在全组合穷举，界面可正常使用；完成后自动高亮本次榜单变化…")
        if hasattr(self, "lbl_status"):
            self.lbl_status.setText("● 后台穷举已启动，界面可正常操作，完成后自动刷新…")
        self._ambush_worker = AmbushOptimizeWorker(self.raw_df.copy(), mp, odds, base, self)
        self._ambush_worker.progress_msg.connect(self._on_ambush_progress)
        self._ambush_worker.finished_ok.connect(lambda res, f=fp: self._on_ambush_refresh_finished(res, f))
        self._ambush_worker.start()

    def _on_ambush_progress(self, msg):
        if hasattr(self, "lbl_ambush_rank_hint"):
            self.lbl_ambush_rank_hint.setText(msg)
        if getattr(self, "_ambush_rank_popup", None) is not None:
            self._ambush_rank_popup.set_hint(msg)

    def _on_ambush_refresh_finished(self, results, fp):
        """后台穷举完成：回写缓存（保留上次快照做变化对比）→ 填充榜单 → 恢复按钮。"""
        results = results or []
        if hasattr(self, "btn_ambush_rank_refresh"):
            self.btn_ambush_rank_refresh.setEnabled(True)
            self.btn_ambush_rank_refresh.setText("⚡ 立即穷举并刷新排行")
        cached = OptimizeCache.load(fp) or {}
        OptimizeCache.save(
            fp, cached.get("diag_results") or [], results,
            cached.get("ai_profiles") or {}
        )
        self._apply_ambush_results(results)
        if hasattr(self, "ambush_sub_tabs"):
            self.ambush_sub_tabs.setCurrentIndex(4)
        if hasattr(self, "lbl_status"):
            self.lbl_status.setText(
                f"● 后台穷举完成：硬性筛出 {len(results)} 组「近期+全库双正」候选；本次榜单变化已在排行页高亮"
            )

    def force_recalc_ambush_rank(self):
        """强制重算入口：忽略缓存，后台重新穷举。"""
        self.run_ambush_exhaustive_search(force=True)


    def apply_ambush_rank_row(self, row, col):
        rows = getattr(self, "_ambush_opt_list", []) or []
        if 0 <= row < len(rows):
            picked = rows[row]
            self.cb_ambush_zone.blockSignals(True)
            self.chk_ambush_reverse.blockSignals(True)
            self.sp_ambush_trig.blockSignals(True)
            self.sp_ambush_window.blockSignals(True)
            self.sp_ambush_kill.blockSignals(True)
            self.cb_ambush_ev_mode.blockSignals(True)

            self.cb_ambush_zone.setCurrentText(picked["param_zone_key"])
            self.chk_ambush_reverse.setChecked(bool(picked.get("param_force_rev", False)))
            self.sp_ambush_trig.setValue(picked["param_trig_m"])
            self.sp_ambush_window.setValue(picked["param_chase_w"])
            self.sp_ambush_kill.setValue(picked["param_kill_k"])
            self.cb_ambush_ev_mode.setCurrentText(picked["param_ev_mode"])

            self.cb_ambush_zone.blockSignals(False)
            self.chk_ambush_reverse.blockSignals(False)
            self.sp_ambush_trig.blockSignals(False)
            self.sp_ambush_window.blockSignals(False)
            self.sp_ambush_kill.blockSignals(False)
            self.cb_ambush_ev_mode.blockSignals(False)
            self.render_ambush_tab()
            # 标签顺序：0本金精算 1正交雷达 2逐期明细 3月历 4排行（旧版月历是1）
            self.tbl_ambush_rank.selectRow(row)
            self.ambush_sub_tabs.setCurrentIndex(3)
            self._update_ambush_rank_hint(row)
            # 【方案C】勾稽：选中行设为全站焦点模型 + 同步预测展示，驱动预测/追号/看板同一口径
            self._sync_ambush_rank_focus(row)
            if hasattr(self, "lbl_status"):
                self.lbl_status.setText(
                    f"● 已应用穷举排行第 {row + 1} 行参数，同步全站焦点与预测，并切换到月历回测"
                )


    def _sync_ambush_rank_focus(self, row):
        """【方案C】把排行选中行映射到全站焦点模型：渲染该行参数的号码→设为焦点→同步预测。"""
        rows = getattr(self, "_ambush_opt_list", []) or []
        if not (0 <= row < len(rows)) or self.raw_df is None or len(self.raw_df) < 10:
            return
        picked = rows[row]
        try:
            res = AntiManipulationAmbushEngine.simulate_ambush_backtest(
                self.raw_df, zone_key=picked["param_zone_key"],
                trigger_omission=picked["param_trig_m"], chase_window=picked["param_chase_w"],
                kill_recent_sp=picked["param_kill_k"], ev_mode=picked["param_ev_mode"],
                base_profit_target=(self.sp_ambush_target_p.value() if hasattr(self, "sp_ambush_target_p") else 500),
                base_unit=(self.sp_base_unit.value() if hasattr(self, "sp_base_unit") else 10),
                odds=self.get_odds(),
                span_limit=(self.sp_bt_periods.value() if hasattr(self, "sp_bt_periods") else 30),
                force_reverse=bool(picked.get("param_force_rev", False))
            )
            codes = sorted(set(int(c) for c in res.get("next_codes", []) if 1 <= int(c) <= 49))
            z_short = AntiManipulationAmbushEngine.AMBUSH_ZONES[picked["param_zone_key"]]["short"]
            rev = "反向" if picked.get("param_force_rev") else "正向"
            pseudo_model = {
                "name": f"双正排行TOP{row + 1}:{rev}{z_short}({len(codes)}码)",
                "short": f"双正TOP{row + 1}", "cat": "ambush_rank", "kind": "num",
                "codes": codes,
            }
            self.set_focus_model(pseudo_model)
            self._sync_prediction_from_model(pseudo_model, codes)
        except Exception:
            pass

    def push_ambush_rank_row_to_live(self, source_tbl=None):
        """【方案C】把当前点选的排行行号码真实下发到实战看板（统一快捷投注对话框，写入 live_betting_records）。

        source_tbl：弹窗打开时传入弹窗自己的表格，以弹窗内选中行为准；不传则用主页排行表。
        """
        tbl = source_tbl if source_tbl is not None else getattr(self, "tbl_ambush_rank", None)
        rows = getattr(self, "_ambush_opt_list", []) or []
        if tbl is None or rows == [] or self.raw_df is None or self.raw_df.empty:
            QMessageBox.information(self, "提示", "请先在排行中点选一行并确认有开奖数据。")
            return
        row = tbl.currentRow()
        if not (0 <= row < len(rows)):
            QMessageBox.information(self, "提示", "请先在排行中点选要推送的那一行。")
            return
        picked = rows[row]
        try:
            res = AntiManipulationAmbushEngine.simulate_ambush_backtest(
                self.raw_df, zone_key=picked["param_zone_key"],
                trigger_omission=picked["param_trig_m"], chase_window=picked["param_chase_w"],
                kill_recent_sp=picked["param_kill_k"], ev_mode=picked["param_ev_mode"],
                base_profit_target=(self.sp_ambush_target_p.value() if hasattr(self, "sp_ambush_target_p") else 500),
                base_unit=(self.sp_base_unit.value() if hasattr(self, "sp_base_unit") else 10),
                odds=self.get_odds(),
                span_limit=(self.sp_bt_periods.value() if hasattr(self, "sp_bt_periods") else 30),
                force_reverse=bool(picked.get("param_force_rev", False))
            )
            codes = sorted(set(int(c) for c in res.get("next_codes", []) if 1 <= int(c) <= 49))
        except Exception:
            codes = []
        if not codes:
            QMessageBox.information(self, "提示", "该行当前未生成可投注号码（可能处于空仓潜伏），请换一行或调整参数。")
            return
        # 先设焦点+同步预测，保证看板与预测/追号同一口径
        try:
            self._sync_ambush_rank_focus(row)
        except Exception:
            pass
        z_short = AntiManipulationAmbushEngine.AMBUSH_ZONES[picked["param_zone_key"]]["short"]
        rev = "反买" if picked.get("param_force_rev") else "正向"
        self.popup_quick_bet_dialog(
            "双正排行猎网", [f"{rev}{z_short}"], codes,
            source_tag=f"双正TOP{row + 1}"
        )

    def copy_ambush_codes(self):
        if self._last_ambush_res and self._last_ambush_res.get("next_codes"):
            s = ", ".join(f"{n:02d}" for n in self._last_ambush_res["next_codes"])
            QApplication.clipboard().setText(s)
            self.lbl_status.setText(f"● 已复制猎网【{self._last_ambush_res['next_zone_name']}】号码：{s}")


    def push_ambush_to_live(self):
        if self._last_ambush_res and self._last_ambush_res.get("next_codes"):
            self.popup_quick_bet_dialog("反向镜像收割", [self._last_ambush_res["next_zone_name"]], self._last_ambush_res["next_codes"], source_tag="反买+EV")


    def create_dashboard_tab(self):
        w = QWidget()
        outer = QVBoxLayout(w)
        outer.setContentsMargins(6, 6, 6, 6)
        outer.setSpacing(6)

        # 【勾稽归位】策略档案/动态码数控件从全局顶栏移入本模块，引用与联动保持不变
        ctrl_bar = QFrame()
        ctrl_bar.setStyleSheet("background-color:#131A26;border:1px solid #232E42;border-radius:8px;")
        ctrl_h = QHBoxLayout(ctrl_bar)
        ctrl_h.setContentsMargins(10, 5, 10, 5)
        ctrl_h.addWidget(QLabel("📐 策略档案:"))
        if hasattr(self, "cb_profile"):
            self.cb_profile.setMaximumWidth(240)
            ctrl_h.addWidget(self.cb_profile)
        ctrl_h.addWidget(QLabel("🎯 动态码数模式:"))
        if hasattr(self, "cb_k_mode"):
            self.cb_k_mode.setMaximumWidth(190)
            ctrl_h.addWidget(self.cb_k_mode)
        ctrl_h.addStretch()
        # 【勾稽新增】7×7 大集群逐期/月历回测入口：跳转到专属回测页对应子标签
        self.btn_grid_bt_detail = QPushButton("📊 逐期回测")
        self.btn_grid_bt_detail.setObjectName("btn_secondary")
        self.btn_grid_bt_detail.setToolTip("按 7×7 大集群当前策略逐期 Walk-Forward 回测，查看逐期命中与盈亏穿透明细")
        self.btn_grid_bt_detail.clicked.connect(lambda: self.open_7x7_backtest(1))
        ctrl_h.addWidget(self.btn_grid_bt_detail)
        self.btn_grid_bt_calendar = QPushButton("📅 月历回测")
        self.btn_grid_bt_calendar.setObjectName("btn_secondary")
        self.btn_grid_bt_calendar.setToolTip("按自然月 1~12 月统计 7×7 大集群策略的真实盈亏与命中率")
        self.btn_grid_bt_calendar.clicked.connect(lambda: self.open_7x7_backtest(0))
        ctrl_h.addWidget(self.btn_grid_bt_calendar)
        ctrl_hint = QLabel("（以上为 7×7 大集群模块专用参数，已归位本页；全局顶栏仅保留彩种/赔率）")
        ctrl_hint.setStyleSheet("color:#64748B;font-size:11px;")
        ctrl_h.addWidget(ctrl_hint)
        outer.addWidget(ctrl_bar)

        layout = QHBoxLayout()
        left_box = QGroupBox("7×7 特码空间分布矩阵 (一行7个号码 · 红框=杀上期重号 · 紫底=双对角线轴 · 绿底金框=本期优选集群)")
        v_left = QVBoxLayout(left_box)
        self.grid_widget = Grid7x7HeatmapWidget()
        v_left.addWidget(self.grid_widget, 1)
        self.lbl_grid_legend = QLabel("💡 利用极低重号率强杀上期特码及同行/同列死区，结合对角线无重叠三角分区能量回补，智能锁定 20~25 码集群。")
        self.lbl_grid_legend.setWordWrap(True)
        v_left.addWidget(self.lbl_grid_legend)
        layout.addWidget(left_box, 5)

        # 【排版优化】决策面板与排期表各占右侧一半，可拖动分隔条，不再互相挤压
        right_splitter = QSplitter(Qt.Orientation.Vertical)
        right_splitter.setChildrenCollapsible(False)
        right_splitter.setHandleWidth(6)

        decision_box = QGroupBox("下期大集群选号智能决策面板 (自动判断买多少个号码 20~25码)")
        v_right = QVBoxLayout(decision_box)
        self.lbl_decision_header = QLabel("正在加载开奖数据...")
        self.lbl_decision_header.setWordWrap(True)
        self.lbl_decision_header.setStyleSheet("background-color: #161F2E; border: 1px solid #2A374E; border-radius: 8px; padding: 8px; color: #38BDF8;")
        v_right.addWidget(self.lbl_decision_header)

        codes_card = QFrame()
        codes_card.setStyleSheet("background-color: #0F172A; border: 1px solid #10B981; border-radius: 8px; padding: 8px;")
        v_codes = QVBoxLayout(codes_card)
        self.lbl_smart_k_badge = QLabel("🤖 AI 智能判定本期最佳购买码数: -- 码")
        self.lbl_smart_k_badge.setStyleSheet("color: #34D399; font-size: 14px; font-weight: bold;")
        v_codes.addWidget(self.lbl_smart_k_badge)
        self.lbl_recommended_numbers = QLabel("--")
        self.lbl_recommended_numbers.setWordWrap(True)
        # 【显示修复】号码可达20~25码，需足够高度容纳2~3行，避免被下方按钮遮掩
        self.lbl_recommended_numbers.setMinimumHeight(96)
        self.lbl_recommended_numbers.setSizePolicy(
            QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Expanding)
        self.lbl_recommended_numbers.setStyleSheet(
            "color: #FBBF24; font-size: 18px; font-weight: 900; "
            "background:#0B1220; border:1px solid #1E6E5A; border-radius:6px; padding:8px;")
        v_codes.addWidget(self.lbl_recommended_numbers, 1)

        btn_row = QHBoxLayout()
        self.btn_copy_codes = QPushButton("📋 一键复制推荐号码")
        self.btn_copy_codes.setObjectName("btn_secondary")
        self.btn_copy_codes.clicked.connect(self.copy_recommended_codes)
        btn_row.addWidget(self.btn_copy_codes)
        self.btn_push_cluster_live = QPushButton("🎯 一键跟投推送至【🛡️ 实战看板】➔")
        self.btn_push_cluster_live.setObjectName("btn_green")
        self.btn_push_cluster_live.clicked.connect(self.push_current_cluster_to_live)
        btn_row.addWidget(self.btn_push_cluster_live)
        btn_row.addStretch()
        v_codes.addLayout(btn_row)
        v_right.addWidget(codes_card)
        right_splitter.addWidget(decision_box)

        plan_box = QGroupBox("1:47 赔率下本期集群 3期高利动态注码排期表")
        v_plan = QVBoxLayout(plan_box)

        # 【2026-12-18新增/改三行】动态注码排期表参数控制栏：
        #   第一行 当前追赶方案（状态独占，完整显示不截断）
        #   第二行 目标盈利金额 / 追号期数
        #   第三行 倍投策略模式 / 重新计算排期表
        # 每行只放1-2组，空间充足；每组用独立 QWidget 包裹使标签紧贴控件，组间 addStretch 留白。
        dash_ctrl = QFrame()
        dash_ctrl.setStyleSheet("background-color:#131A26;border:1px solid #232E42;border-radius:8px;")
        dc_v = QVBoxLayout(dash_ctrl)
        dc_v.setContentsMargins(10, 8, 10, 8)
        dc_v.setSpacing(9)

        # ---- 第一行：当前追赶方案（独占，状态文字完整显示） ----
        dc_row1 = QHBoxLayout()
        dc_row1.setSpacing(10)
        dc_row1.addWidget(QLabel("当前追赶方案:"))
        self.lbl_dash_active_scheme = QLabel("未同步 (默认25码)")
        self.lbl_dash_active_scheme.setStyleSheet("color:#FBBF24;font-weight:bold;")
        dc_row1.addWidget(self.lbl_dash_active_scheme)
        dc_row1.addStretch(1)
        dc_v.addLayout(dc_row1)

        # ---- 第二行：目标盈利金额(元) | 追号期数 ----
        dc_row2 = QHBoxLayout()
        dc_row2.setSpacing(10)

        g_profit = QWidget()
        gp = QHBoxLayout(g_profit)
        gp.setContentsMargins(0, 0, 0, 0)
        gp.setSpacing(6)
        gp.addWidget(QLabel("目标盈利金额(元):"))
        self.sp_dash_target_profit = QSpinBox()
        self.sp_dash_target_profit.setRange(10, 100000)
        self.sp_dash_target_profit.setSingleStep(50)
        self.sp_dash_target_profit.setValue(500)
        self.sp_dash_target_profit.setFixedWidth(120)
        gp.addWidget(self.sp_dash_target_profit)
        dc_row2.addWidget(g_profit)
        dc_row2.addStretch(1)

        g_stages = QWidget()
        gst = QHBoxLayout(g_stages)
        gst.setContentsMargins(0, 0, 0, 0)
        gst.setSpacing(6)
        gst.addWidget(QLabel("追号期数:"))
        self.sp_dash_stages = QSpinBox()
        self.sp_dash_stages.setRange(1, 50)
        self.sp_dash_stages.setValue(3)
        self.sp_dash_stages.setSuffix(" 期")
        self.sp_dash_stages.setFixedWidth(120)
        gst.addWidget(self.sp_dash_stages)
        dc_row2.addWidget(g_stages)
        dc_row2.addStretch(1)
        dc_v.addLayout(dc_row2)

        # ---- 第三行：倍投策略模式 | 重新计算排期表 ----
        dc_row3 = QHBoxLayout()
        dc_row3.setSpacing(10)

        g_mode = QWidget()
        gm = QHBoxLayout(g_mode)
        gm.setContentsMargins(0, 0, 0, 0)
        gm.setSpacing(6)
        gm.addWidget(QLabel("倍投策略模式:"))
        self.cb_dash_plan_mode = QComboBox()
        self.cb_dash_plan_mode.addItems([
            "盈利型(恒定每期盈利)",
            "盈利型(递增每期盈利)",
            "防守型(前攻后守保本)",
            "平注均衡型(1:1:1无倍投)"
        ])
        self.cb_dash_plan_mode.setMinimumWidth(210)
        gm.addWidget(self.cb_dash_plan_mode)
        dc_row3.addWidget(g_mode)
        dc_row3.addStretch(1)

        self.btn_dash_recalc = QPushButton("🔄 重新计算排期表")
        self.btn_dash_recalc.setObjectName("btn_secondary")
        self.btn_dash_recalc.setFixedHeight(30)
        self.btn_dash_recalc.clicked.connect(self.recalc_dashboard_staking_plan)
        dc_row3.addWidget(self.btn_dash_recalc)
        dc_v.addLayout(dc_row3)

        v_plan.addWidget(dash_ctrl)

        self.tbl_staking_plan = QTableWidget()
        style_modern_table(self.tbl_staking_plan, 32)
        self.tbl_staking_plan.setColumnCount(6)
        self.tbl_staking_plan.setHorizontalHeaderLabels(["追号阶段", "购买码数(K)", "单码注额", "当期总成本", "中奖总返还(1:47)", "命中净纯利"])
        self.tbl_staking_plan.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        make_table_expandable(self.tbl_staking_plan, 160)
        v_plan.addWidget(self.tbl_staking_plan)

        # 【2026-12-18新增/左移】确认该追号计划并推送至实战看板
        # 摘要文字由原"前stretch推右"改为靠左显示（左侧仅留小幅留白），按钮靠右
        dash_commit_bar = QHBoxLayout()
        _sum_pad = QWidget()
        _sum_pad.setFixedWidth(12)
        dash_commit_bar.addWidget(_sum_pad)
        self.lbl_dash_plan_summary = QLabel("等待计算...")
        self.lbl_dash_plan_summary.setStyleSheet("color:#94A3B8;font-size:12px;")
        dash_commit_bar.addWidget(self.lbl_dash_plan_summary)
        dash_commit_bar.addStretch()
        self.btn_dash_commit = QPushButton("💼 确认该追号计划并推送至【实战看板】➔")
        self.btn_dash_commit.setObjectName("btn_green")
        self.btn_dash_commit.setStyleSheet("padding:6px 14px;font-size:12px;")
        self.btn_dash_commit.clicked.connect(self.commit_dashboard_staking_plan)
        dash_commit_bar.addWidget(self.btn_dash_commit)
        v_plan.addLayout(dash_commit_bar)

        right_splitter.addWidget(plan_box)

        right_splitter.setStretchFactor(0, 1)
        right_splitter.setStretchFactor(1, 1)
        layout.addWidget(right_splitter, 5)
        outer.addLayout(layout, 1)
        return w


    def push_current_cluster_to_live(self):
        if self.current_recommended_codes:
            prof_short = self.cb_profile.currentText().split("_")[0]
            self.popup_quick_bet_dialog("7×7大集群", [f"{prof_short}精选({len(self.current_recommended_codes)}码)"], self.current_recommended_codes, source_tag=prof_short)


    # ========== 【2026-12-18新增】动态注码排期表：目标盈利/追号期数/倍投模式真实勾稽 ==========
    def recalc_dashboard_staking_plan(self):
        """按当前推荐号码 + 目标盈利金额 + 追号期数 + 倍投策略模式重算 1:47 动态注码排期表。
        口径与追号页（update_chase_table）完全一致：复用 AnalyticsEngine.compute_adaptive_bets，
        保证排期表、实战看板推送、统一统计三者是同一套真实精算结果。"""
        if not hasattr(self, "tbl_staking_plan"):
            return
        codes = sorted(set(getattr(self, "current_recommended_codes", None) or []))
        k = len(codes) if codes else max(1, getattr(self, "active_codes_count", 25))
        if hasattr(self, "lbl_dash_active_scheme"):
            self.lbl_dash_active_scheme.setText(f"已同步 {k} 码集群" if codes else "未同步 (默认25码)")

        stages = max(1, self.sp_dash_stages.value()) if hasattr(self, "sp_dash_stages") else 3
        target_p = self.sp_dash_target_profit.value() if hasattr(self, "sp_dash_target_profit") else 500
        mode = self.cb_dash_plan_mode.currentText() if hasattr(self, "cb_dash_plan_mode") else "盈利型(恒定每期盈利)"
        odds = self.get_odds() if hasattr(self, "get_odds") else self.get_current_odds()
        base = self.sp_base_unit.value() if hasattr(self, "sp_base_unit") else 10

        # 与追号页同引擎精算每期单码注额（真实按目标盈利反推倍投）
        step_bets = AnalyticsEngine.compute_adaptive_bets(base, k, stages, odds, mode, target_profit=target_p)
        self._dash_plan_snapshot = {
            "codes": codes, "k": k, "stages": stages, "target_p": target_p,
            "mode": mode, "odds": odds, "step_bets": list(step_bets)
        }

        def fill():
            self.tbl_staking_plan.setRowCount(0)
            cum = 0
            for s in range(1, stages + 1):
                bet = step_bets[s - 1]
                cost = bet * k
                cum += cost
                payout = bet * odds
                net = payout - cum
                r = self.tbl_staking_plan.rowCount()
                self.tbl_staking_plan.insertRow(r)
                self.tbl_staking_plan.setItem(r, 0, create_centered_item(f"第 {s} 期"))
                self.tbl_staking_plan.setItem(r, 1, create_centered_item(f"{k} 码", "#38BDF8", True))
                self.tbl_staking_plan.setItem(r, 2, create_centered_item(f"{bet} 元/码", "#FBBF24", True))
                self.tbl_staking_plan.setItem(r, 3, create_centered_item(f"{cost:,} 元 (累计 {cum:,})"))
                self.tbl_staking_plan.setItem(r, 4, create_centered_item(f"{payout:,} 元"))
                self.tbl_staking_plan.setItem(r, 5, create_centered_item(f"{net:+,} 元", "#10B981" if net >= 0 else "#F87171", True))
        fast_fill_table(self.tbl_staking_plan, fill)

        if hasattr(self, "lbl_dash_plan_summary"):
            last_bet = step_bets[stages - 1] if step_bets else 0
            self.lbl_dash_plan_summary.setText(
                f"{stages}期 · 目标+{target_p}元 · 末期{last_bet}元/码 · 1:{odds}"
            )

    def commit_dashboard_staking_plan(self):
        """确认动态注码排期表方案并推送至实战看板：使用与排期表完全一致的号码/倍投/期数，写入真实投注任务。"""
        snap = getattr(self, "_dash_plan_snapshot", None)
        codes = sorted(set(to_int(c) for c in ((snap or {}).get("codes") or getattr(self, "current_recommended_codes", None) or [])))
        if not codes:
            QMessageBox.warning(self, "提示", "请先在【7×7大集群】智能决策面板生成推荐号码！")
            return
        if self.raw_full_df is None or self.raw_full_df.empty:
            QMessageBox.warning(self, "提示", "当前无开奖数据，无法确定起始期号！")
            return

        stages = (snap or {}).get("stages", 3)
        target_p = (snap or {}).get("target_p", 500)
        mode = (snap or {}).get("mode", "盈利型(恒定每期盈利)")
        odds = (snap or {}).get("odds", self.get_odds() if hasattr(self, "get_odds") else 47)
        step_bets = [to_int(b) for b in (snap or {}).get("step_bets", [])] or AnalyticsEngine.compute_adaptive_bets(
            10, len(codes), stages, odds, mode, target_profit=target_p)
        while len(step_bets) < stages:
            step_bets.append(step_bets[-1] if step_bets else 10)
        step_bets = step_bets[:stages]

        src = self.get_source_code() if hasattr(self, "get_source_code") else ("am" if "澳门" in self.cb_source.currentText() else "hk")
        next_p = int(self.raw_full_df.iloc[0]["期数"]) + 1
        latest_date = str(self.raw_full_df.iloc[0].get("开奖时间", "") or "")
        start_year = clean_year_str(self.raw_full_df.iloc[0].get("年份", ""), latest_date)
        prof_short = self.cb_profile.currentText().split("_")[0] if hasattr(self, "cb_profile") else "7x7"
        t_vals = [f"{n:02d}" for n in codes]

        bet_data = {
            "lottery_type": src,
            "task_name": f"[{prof_short}·动态排期] 号码追号: {'-'.join(t_vals)}",
            "start_period": next_p,
            "start_year": start_year,
            "target_type": "号码",
            "target_values": ", ".join(t_vals),
            "target_codes": codes,
            "stages": stages,
            "base_bet": step_bets[0],
            "plan_mode": mode,
            "step_bets": step_bets
        }
        LottoDatabase.add_live_bet(bet_data)
        # 全局焦点勾稽：把该集群方案设为焦点，联动预测/看板
        try:
            focus_model = {
                "name": f"[{prof_short}·动态排期] 号码追号({len(codes)}码)", "short": prof_short,
                "kind": "num", "codes": codes,
                "_codes_fn": lambda df, _c=codes: set(_c),
            }
            self.set_focus_model(focus_model)
        except Exception:
            pass
        try:
            self.render_live_battle_board()
            self.render_zone_analytics()
        except Exception:
            pass
        try:
            self.tabs.setCurrentWidget(self.tab_live_battle if hasattr(self, "tab_live_battle") else self.tab_live)
        except Exception:
            pass
        QMessageBox.information(self, "成功",
            f"该追号计划已推送至【实战看板】！\n{stages}期 · {len(codes)}码 · 目标+{target_p}元 · {mode}\n首期处于【待确认第1期下注】状态，请在看板确认跟投。")


    def create_diagonal_zone_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        layout.setSpacing(6)

        ctrl_frame = QFrame()
        ctrl_frame.setStyleSheet("background-color: #131A26; border: 1px solid #232E42; border-radius: 8px;")
        ctrl_h = QHBoxLayout(ctrl_frame)
        ctrl_h.setContentsMargins(10, 6, 10, 6)
        ctrl_h.addWidget(QLabel("📐 7×7 空间对角线分区切割模式:"))
        self.cb_diag_scheme = QComboBox()
        self.cb_diag_scheme.addItems(list(PARTITION_SCHEMES.keys()))
        self.cb_diag_scheme.currentIndexChanged.connect(self.render_diagonal_zone_analytics)
        ctrl_h.addWidget(self.cb_diag_scheme)

        ctrl_h.addWidget(QLabel("📊 统计样本周期:"))
        self.cb_diag_span = QComboBox()
        self.cb_diag_span.addItems(["近30期", "近50期", "近100期", "近200期", "全部历史"])
        self.cb_diag_span.setCurrentText("近100期")
        self.cb_diag_span.currentIndexChanged.connect(self.render_diagonal_zone_analytics)
        ctrl_h.addWidget(self.cb_diag_span)
        ctrl_h.addStretch()
        btn_refresh_diag = QPushButton("🔄 刷新对角线分区与AI推荐")
        btn_refresh_diag.setObjectName("btn_green")
        btn_refresh_diag.clicked.connect(self.render_diagonal_zone_analytics)
        ctrl_h.addWidget(btn_refresh_diag)
        layout.addWidget(ctrl_frame)

        rec_box = QGroupBox("🧠 AI 对角线与空间分区智能推荐分析 (Hazard回补率 · 二阶马尔可夫转移 · 极值回归 · 自动杀上期重号)")
        # 【2026-12-18 文字优化】改为上下两行：上排文字整行铺开自动换行，下排置信度+按钮独立成行，互不挤压
        v_rec = QVBoxLayout(rec_box)
        v_rec.setContentsMargins(10, 4, 10, 6)
        v_rec.setSpacing(5)

        v_rec_info = QVBoxLayout()
        self.lbl_diag_rec_title = QLabel("🎯 AI 首选推荐分区: 等待数据加载...")
        self.lbl_diag_rec_title.setWordWrap(True)
        self.lbl_diag_rec_title.setStyleSheet("font-size: 13.5px; font-weight: bold; color: #FBBF24; padding: 2px 0; background: transparent;")
        v_rec_info.addWidget(self.lbl_diag_rec_title)
        self.lbl_diag_rec_params = QLabel("● 推荐依据与历史回测表现: 暂无数据")
        self.lbl_diag_rec_params.setWordWrap(True)
        self.lbl_diag_rec_params.setStyleSheet("font-size: 12px; color: #94A3B8; line-height: 150%; background: transparent;")
        v_rec_info.addWidget(self.lbl_diag_rec_params)
        v_rec.addLayout(v_rec_info)

        h_rec_btns = QHBoxLayout()
        h_rec_btns.setSpacing(8)
        self.lbl_diag_rec_conf = QLabel("综合置信度\n--")
        self.lbl_diag_rec_conf.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.lbl_diag_rec_conf.setMinimumWidth(96)
        self.lbl_diag_rec_conf.setStyleSheet("background-color: #0D3B2E; color: #34D399; font-weight: bold; padding: 4px 10px; border-radius: 7px; border: 1px solid #10B981;")
        h_rec_btns.addWidget(self.lbl_diag_rec_conf)

        btn_bt = QPushButton("📊 推荐历史回测")
        btn_bt.setObjectName("btn_secondary")
        btn_bt.clicked.connect(lambda: self.open_diagonal_zone_backtest_dialog(0))
        h_rec_btns.addWidget(btn_bt)

        btn_cal = QPushButton("📅 月历回测")
        btn_cal.setObjectName("btn_secondary")
        btn_cal.clicked.connect(lambda: self.open_diagonal_zone_backtest_dialog(1))
        h_rec_btns.addWidget(btn_cal)

        btn_cp = QPushButton("📋 复制推荐码")
        btn_cp.setObjectName("btn_secondary")
        btn_cp.clicked.connect(self.copy_current_diag_rec_codes)
        h_rec_btns.addWidget(btn_cp)

        btn_bet = QPushButton("🎯 一键跟投")
        btn_bet.setObjectName("btn_green")
        btn_bet.clicked.connect(self.bet_current_diag_rec)
        h_rec_btns.addWidget(btn_bet)
        h_rec_btns.addStretch()
        v_rec.addLayout(h_rec_btns)
        layout.addWidget(rec_box)

        self.lbl_diag_insight = QLabel("正在计算 49 球对角线无重叠分区统计...")
        self.lbl_diag_insight.setWordWrap(True)
        self.lbl_diag_insight.setStyleSheet("background-color: #161F2E; color: #7DD3FC; font-size: 12px; line-height: 160%; padding: 8px 12px; border-radius: 7px; border: 1px solid #263349;")
        layout.addWidget(self.lbl_diag_insight)

        self.diag_cards_box = QGroupBox("🎯 对角线分区遗漏与冷热实时监控卡片 (暗红格为被独立剥离的对角线/中轴隔离带，金框卡片为 ★AI本期推荐分区)")
        self.diag_cards_layout = QHBoxLayout(self.diag_cards_box)
        layout.addWidget(self.diag_cards_box)

        tl_box = QGroupBox("📈 逐期对角线分区命中与遗漏走势明细 (双击任意行可复制该期命中分区的全部号码)")
        v_tl = QVBoxLayout(tl_box)
        self.tbl_diag_timeline = QTableWidget()
        style_modern_table(self.tbl_diag_timeline, 30)
        self.tbl_diag_timeline.cellDoubleClicked.connect(self.on_diag_timeline_double_clicked)
        v_tl.addWidget(self.tbl_diag_timeline, 1)
        layout.addWidget(tl_box, 1)
        return w


    def open_diagonal_zone_backtest_dialog(self, initial_tab=0):
        if self.raw_df is not None and len(self.raw_df) >= 10:
            DiagonalZoneBacktestDialog(self, raw_df=self.raw_df, init_scheme_name=self.cb_diag_scheme.currentText(), odds=self.get_odds(), initial_tab=initial_tab).exec()


    def copy_current_diag_rec_codes(self):
        if self._current_diag_rec and self._current_diag_rec.get("rec_codes"):
            s = ", ".join(f"{n:02d}" for n in self._current_diag_rec["rec_codes"])
            QApplication.clipboard().setText(s)
            self.lbl_status.setText(f"● 已复制 AI 推荐分区【{self._current_diag_rec['rec_name']}】号码：{s}")


    def bet_current_diag_rec(self):
        if self._current_diag_rec and self._current_diag_rec.get("rec_codes"):
            self.popup_quick_bet_dialog("对角线智能推荐", [self._current_diag_rec["rec_name"]], self._current_diag_rec["rec_codes"], source_tag="AI分区优选")


    def render_diagonal_zone_analytics(self):
        if not hasattr(self, 'cb_diag_scheme'):
            return
        scheme_name = self.cb_diag_scheme.currentText()
        span_txt = self.cb_diag_span.currentText()
        m_span = re.search(r'\d+', span_txt)
        span_param = "all" if "全部" in span_txt else (m_span.group(0) if m_span else "100")

        data = DiagonalZoneAnalyticsEngine.analyze_scheme(self.raw_df, scheme_name, span=span_param)
        self._diag_zone_data = data
        self._diag_filtered_tl = data.get("timeline", [])
        self._current_diag_rec = data.get("recommendation")
        self.lbl_diag_insight.setText(data.get("insight", ""))

        rec = self._current_diag_rec
        if rec and self.raw_df is not None and len(self.raw_df) >= 10:
            bt_30 = DiagonalZoneAnalyticsEngine.simulate_zone_recommendation_backtest(
                self.raw_df, scheme_name=scheme_name, span_limit=30,
                lock_mode="2期锁区追击(防换区踏空)", staking_mode="智能阶梯追号(3期周期保盈)",
                odds=self.get_odds(), base_unit=10, kill_prev_repeat=True
            )
            codes_preview = ", ".join(f"{n:02d}" for n in rec["rec_codes"])
            p1_prob = (rec["codes_count"] / 49.0) * 100.0
            p3_prob = (1.0 - ((1.0 - p1_prob / 100.0) ** 3)) * 100.0
            self.lbl_diag_rec_title.setText(f"🎯 AI 首选推荐: 【{rec['rec_name']}】 (共 {rec['codes_count']} 码 · 第 {bt_30['next_step']}/3 期) ➔ 号码: {codes_preview}")
            self.lbl_diag_rec_params.setText(
                f"● 依据: {rec['reason']} | 近30期回测: 命中 {bt_30['hits']}/{bt_30['total_p']} 期 "
                f"(轮次胜率 {bt_30['round_win_rate']:.1f}% · 净利 {bt_30['net_pnl']:+,}元 · ROI {bt_30['roi']:+.1f}%) | 3期理论胜率: {p3_prob:.1f}%"
            )
            self.lbl_diag_rec_conf.setText(f"综合置信度\n{rec['conf_score']:.1f}%")

        while self.diag_cards_layout.count():
            item = self.diag_cards_layout.takeAt(0)
            if item.widget():
                item.widget().deleteLater()

        src = self.get_source_code()
        for zs in data.get("zone_stats", []):
            nums_sorted = sorted(list(zs["nums"]))
            nums_str = ", ".join(f"{n:02d}" for n in nums_sorted)
            is_rec_card = zs.get("is_recommended", False)
            card = QFrame()
            # 【2026-12-18 改整圈分色】每个分区卡片外框整圈用自身颜色包围；
            # 推荐卡片加粗到 3px 强调，其余 2px，颜色一律取分区 accent（红/蓝/绿/黄等）。
            border_w = 3 if is_rec_card else 2
            border_col = zs['accent']
            card.setStyleSheet(f"QFrame {{ background-color: #0F1622; border: {border_w}px solid {border_col}; border-radius: 9px; }}")
            cv = QVBoxLayout(card)
            cv.setContentsMargins(8, 6, 8, 6)

            top_r = QHBoxLayout()
            top_r.addWidget(ZoneMiniMapWidget(zs["nums"], zs["barrier"], zs["accent"]))
            name_col = QVBoxLayout()
            lbl_n = QLabel(f"{'★ ' if is_rec_card else ''}{zs['name']}")
            lbl_n.setStyleSheet(f"color: {'#FBBF24' if is_rec_card else '#F8FAFC'}; font-weight: bold; border: none;")
            lbl_d = QLabel(zs["desc"])
            lbl_d.setStyleSheet("color: #94A3B8; font-size: 10.5px; border: none;")
            name_col.addWidget(lbl_n)
            name_col.addWidget(lbl_d)
            top_r.addLayout(name_col, 1)
            lbl_om = QLabel(f"漏 {zs['cur_om']} 期")
            lbl_om.setStyleSheet(f"color: {zs['st_fg']}; font-size: 15px; font-weight: 900; border: none;")
            top_r.addWidget(lbl_om)
            cv.addLayout(top_r)

            cv.addWidget(QLabel(f"状态: {zs['st_txt']} | 均漏: {zs['avg_om']}期 | 最大: {zs['sample_max']}期\n命中: {zs['hit_cnt']}次 ({zs['hit_rate']}% vs 理论{zs['theory_rate']}%)"))

            btn_r = QHBoxLayout()
            btn_cp = QPushButton(f"📋 复制{len(nums_sorted)}码")
            btn_cp.setObjectName("btn_secondary")
            btn_cp.clicked.connect(lambda chk, s=nums_str, nm=zs["name"]: self._copy_zone_codes(s, nm))
            is_act = LottoDatabase.is_target_active(src, "对角线分区", zs["name"])
            btn_bet = QPushButton("✔ 已跟投" if is_act else "🎯 一键跟投")
            btn_bet.setObjectName("btn_secondary" if is_act else "btn_green")
            btn_bet.clicked.connect(lambda chk, nm=zs["name"], cds=nums_sorted: self.popup_quick_bet_dialog("对角线分区", [nm], cds))
            btn_r.addWidget(btn_cp)
            btn_r.addWidget(btn_bet)
            cv.addLayout(btn_r)
            self.diag_cards_layout.addWidget(card, 1)

        zone_defs = data.get("zone_defs", [])
        col_headers = ["期数", "开奖日期", "特码", "生肖", "命中分区归属"] + [z["name"] for z in zone_defs]
        self.tbl_diag_timeline.setColumnCount(len(col_headers))
        self.tbl_diag_timeline.setHorizontalHeaderLabels(col_headers)
        self.tbl_diag_timeline.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)

        self.tbl_diag_timeline.setRowCount(0)
        for t in self._diag_filtered_tl[:100]:
            r = self.tbl_diag_timeline.rowCount()
            self.tbl_diag_timeline.insertRow(r)
            hit_set, oms = set(t["hit_keys"]), t["omissions"]
            self.tbl_diag_timeline.setItem(r, 0, create_centered_item(t["period_display"], "#93C5FD", True))
            self.tbl_diag_timeline.setItem(r, 1, create_centered_item(t["draw_date"], "#94A3B8"))
            self.tbl_diag_timeline.setItem(r, 2, create_centered_item(f"{t['sp_num']:02d}", "#FBBF24", True))
            self.tbl_diag_timeline.setItem(r, 3, create_centered_item(t["sp_zod"]))
            self.tbl_diag_timeline.setItem(r, 4, create_centered_item(t["zone_label"], "#34D399", True))
            for z_idx, z_def in enumerate(zone_defs, start=5):
                zk = z_def["key"]
                if zk in hit_set:
                    self.tbl_diag_timeline.setItem(r, z_idx, create_centered_item("✔ 命中", "#34D399", True, "#0B2920"))
                else:
                    om_v = oms[zk]
                    self.tbl_diag_timeline.setItem(r, z_idx, create_centered_item(f"漏 {om_v}", "#F87171" if om_v >= 5 else "#64748B", om_v >= 3))


    def _copy_zone_codes(self, codes_str, zone_name):
        QApplication.clipboard().setText(codes_str)
        self.lbl_status.setText(f"● 已复制【{zone_name}】号码：{codes_str}")


    def on_diag_timeline_double_clicked(self, row, col):
        if 0 <= row < len(self._diag_filtered_tl) and self._diag_zone_data:
            t = self._diag_filtered_tl[row]
            z_map = {z["key"]: z for z in self._diag_zone_data.get("zone_defs", [])}
            codes = sorted({n for zk in t["hit_keys"] if zk in z_map for n in z_map[zk]["nums"]})
            if codes:
                s = ", ".join(f"{n:02d}" for n in codes)
                QApplication.clipboard().setText(s)
                self.lbl_status.setText(f"● 已复制第 {t['period_display']} 命中区号码：{s}")


    def create_live_battle_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        report_ctrl = QHBoxLayout()
        report_ctrl.addWidget(QLabel("📅 实盘战报周期筛选:"))
        self.cb_live_report_span = QComboBox()
        self.cb_live_report_span.addItems(["近单周 (7天)", "近单月 (30天)", "近季度 (90天)", "近半年度 (180天)", "近年度 (365天)", "全周期汇总"])
        self.cb_live_report_span.setCurrentText("全周期汇总")
        self.cb_live_report_span.currentIndexChanged.connect(self.render_live_battle_board)
        report_ctrl.addWidget(self.cb_live_report_span)
        report_ctrl.addStretch()

        btn_pend = QPushButton("📋 挂单明细 (在投详情)")
        btn_pend.clicked.connect(self.open_live_pending_detail_dialog)
        report_ctrl.addWidget(btn_pend)
        btn_arch = QPushButton("📜 实盘历史档案")
        btn_arch.setObjectName("btn_secondary")
        btn_arch.clicked.connect(self.open_live_archive_dialog)
        report_ctrl.addWidget(btn_arch)
        btn_chk = QPushButton("🔍 触发自动对账验奖")
        btn_chk.setObjectName("btn_green")
        btn_chk.clicked.connect(self.auto_verify_live_bets)
        report_ctrl.addWidget(btn_chk)
        layout.addLayout(report_ctrl)

        kpi_row = QHBoxLayout()
        c1, self.lbl_live_cost = self._build_kpi_card("实盘累计投入", "0 元", "#94A3B8")
        c2, self.lbl_live_win = self._build_kpi_card("累计奖金返还", "0 元", "#FBBF24")
        c3, self.lbl_live_pnl = self._build_kpi_card("实盘纯净盈亏", "+0 元", "#10B981")
        c4, self.lbl_live_roi = self._build_kpi_card("实盘回报率 (ROI)", "0.0%", "#3B82F6")
        c5, self.lbl_live_winrate = self._build_kpi_card("计划胜出率", "0.0%", "#38BDF8")
        c6, self.lbl_live_busts = self._build_kpi_card("断缆止损轮次", "0 轮", "#F87171")
        for card in [c1, c2, c3, c4, c5, c6]:
            kpi_row.addWidget(card)
        layout.addLayout(kpi_row)

        eval_box = QGroupBox("🏆 所投方案综合评测分析")
        v_eval = QVBoxLayout(eval_box)
        self.tbl_plan_eval = QTableWidget()
        style_modern_table(self.tbl_plan_eval, 30)
        self.tbl_plan_eval.setColumnCount(7)
        self.tbl_plan_eval.setHorizontalHeaderLabels(["方案策略维度", "执行轮次", "胜出轮次", "胜出胜率", "总投入本金", "净贡献收益", "综合评级"])
        self.tbl_plan_eval.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        make_table_expandable(self.tbl_plan_eval, 140)
        v_eval.addWidget(self.tbl_plan_eval)
        layout.addWidget(eval_box)

        self.lbl_next_bet_prompt = QLabel("当前暂无进行中的追号计划。")
        self.lbl_next_bet_prompt.setWordWrap(True)
        self.lbl_next_bet_prompt.setStyleSheet("background-color: #161F2E; color: #FBBF24; padding: 8px; border-radius: 8px; font-weight: bold;")
        layout.addWidget(self.lbl_next_bet_prompt)

        table_box = QGroupBox("实盘单据跟踪明细列表")
        v_tbl = QVBoxLayout(table_box)
        self.tbl_live_bets = QTableWidget()
        style_modern_table(self.tbl_live_bets, 36)
        self.tbl_live_bets.setColumnCount(11)
        self.tbl_live_bets.setHorizontalHeaderLabels(["单号", "建立时间", "方案目标", "追号进度", "当前期号", "当期单码", "已投成本", "累计返还", "任务状态", "跟投操作", "管理"])
        self.tbl_live_bets.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        v_tbl.addWidget(self.tbl_live_bets)
        layout.addWidget(table_box, 1)
        return w


    def open_live_pending_detail_dialog(self):
        latest_date = str(self.raw_df.iloc[0].get("开奖时间", "") or "") if not self.raw_df.empty else ""
        LivePendingDetailDialog(self, lottery_type=self.get_source_code(), current_odds=self.get_odds(), latest_date=latest_date).exec()


    def open_live_archive_dialog(self):
        LiveBetHistoryDialog(self, lottery_type=self.get_source_code()).exec()
        self.render_live_battle_board()


    def popup_quick_bet_dialog(self, t_type, t_vals, t_cds, source_tag=""):
        if not t_cds:
            return
        src = self.get_source_code()
        next_p = int(self.raw_df.iloc[0]["期数"]) + 1 if not self.raw_df.empty else 1
        latest_date = str(self.raw_df.iloc[0].get("开奖时间", "") or "") if not self.raw_df.empty else ""
        start_year = clean_year_str(self.raw_df.iloc[0].get("年份", "") if not self.raw_df.empty else "", latest_date)

        dlg = QuickBetDialog(self, target_type=t_type, target_values=t_vals, target_codes=t_cds, odds=self.get_odds(), source_tag=source_tag)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            step_bets = dlg.get_step_bets()
            task_prefix = f"[{source_tag}] " if source_tag else ""
            LottoDatabase.add_live_bet({
                "lottery_type": src, "task_name": f"{task_prefix}{t_type}: {', '.join(t_vals)}",
                "start_period": next_p, "start_year": start_year, "target_type": t_type,
                "target_values": ", ".join(t_vals), "target_codes": t_cds, "stages": len(step_bets),
                "base_bet": step_bets[0], "plan_mode": dlg.cb_mode.currentText(), "step_bets": step_bets
            })
            self.render_live_battle_board()
            self.tabs.setCurrentWidget(self.tab_live_battle)


    def auto_verify_live_bets(self):
        src = self.get_source_code()
        if self.raw_df is None or self.raw_df.empty:
            return
        live_df = LottoDatabase.get_live_bets(src, only_active=True)
        if live_df.empty:
            return
        cur_odds = self.get_odds()
        chrono_df = Grid7x7ClusterEngine.ensure_chrono(self.raw_df)
        chrono_records = [
            {"year": clean_year_str(r.get("年份", ""), str(r.get("开奖时间", "") or "")), "period": int(r["期数"]), "sp": int(r["特码"])}
            for _, r in chrono_df.iterrows() if 1 <= int(r["特码"]) <= 49
        ]

        for _, task in live_df.iterrows():
            task_id, status = task["id"], str(task["status"])
            if any(k in status for k in ["已中奖", "胜出", "断缆", "和局", "结束"]):
                continue
            start_p, start_year = int(task["start_period"]), str(task.get("start_year", "") or "").strip()
            stages, cur_s = max(1, int(task["stages"])), max(1, int(task["current_step"]))
            codes = json.loads(task["target_codes"]) if task["target_codes"] else []
            step_bets = [to_int(x, 1) for x in json.loads(task["step_bets"])] if task["step_bets"] else [10]
            is_cur_confirmed = ("已确认下注" in status)
            max_bet_step = cur_s if is_cur_confirmed else (cur_s - 1)
            if max_bet_step <= 0:
                continue

            start_idx = next((i for i in range(len(chrono_records) - 1, -1, -1) if chrono_records[i]["period"] == start_p and (not start_year or chrono_records[i]["year"] == start_year)), None)
            if start_idx is None:
                continue

            running_accum_cost = 0
            for eval_step in range(1, min(max_bet_step, stages) + 1):
                target_idx = start_idx + (eval_step - 1)
                if target_idx >= len(chrono_records):
                    break
                rec = chrono_records[target_idx]
                bet = step_bets[min(eval_step - 1, len(step_bets) - 1)]
                running_accum_cost += bet * len(codes)

                if rec["sp"] in codes:
                    payout = bet * cur_odds
                    LottoDatabase.update_live_bet(task_id, {"current_step": eval_step, "status": f"🎯 已中奖 (第 {eval_step} 期命中)", "accum_cost": running_accum_cost, "total_payout": payout, "net_pnl": payout - running_accum_cost, "hit_period": rec["period"]})
                    break
                elif eval_step >= stages:
                    LottoDatabase.update_live_bet(task_id, {"current_step": stages, "status": f"❌ 计划断缆 (满 {stages} 期未中)", "accum_cost": running_accum_cost, "total_payout": 0, "net_pnl": -running_accum_cost, "hit_period": rec["period"]})
                    break
                elif eval_step == max_bet_step and is_cur_confirmed:
                    LottoDatabase.update_live_bet(task_id, {"current_step": eval_step + 1, "status": f"待确认第 {eval_step + 1} 期下注", "accum_cost": running_accum_cost, "total_payout": 0, "net_pnl": -running_accum_cost})
                    break

        self.render_live_battle_board()


    def render_live_battle_board(self):
        src = self.get_source_code()
        all_df = LottoDatabase.get_live_bets(src, only_active=False)
        self.tbl_live_bets.setRowCount(0)
        self.tbl_plan_eval.setRowCount(0)
        if all_df.empty:
            return

        total_cost = sum(to_int(t["accum_cost"]) for _, t in all_df.iterrows())
        total_payout = sum(to_int(t["total_payout"]) for _, t in all_df.iterrows())
        win_tasks = sum(1 for _, t in all_df.iterrows() if "已中奖" in str(t["status"]) or "胜出" in str(t["status"]))
        bust_tasks = sum(1 for _, t in all_df.iterrows() if "断缆" in str(t["status"]))
        eff = win_tasks + bust_tasks
        net_pnl = total_payout - total_cost
        roi = (net_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        self.lbl_live_cost.setText(f"{total_cost:,} 元")
        self.lbl_live_win.setText(f"{total_payout:,} 元")
        self.lbl_live_pnl.setText(f"{net_pnl:+,} 元")
        self.lbl_live_roi.setText(f"{roi:+.1f}%")
        self.lbl_live_winrate.setText(f"{(win_tasks/eff*100.0) if eff > 0 else 0.0:.1f}% ({win_tasks}/{eff}轮)")
        self.lbl_live_busts.setText(f"{bust_tasks} 轮")

        active_df = LottoDatabase.get_live_bets(src, only_active=True)
        for _, task in active_df.iterrows():
            r = self.tbl_live_bets.rowCount()
            self.tbl_live_bets.insertRow(r)
            tid, st = task["id"], str(task["status"])
            cur_s, stages = max(1, int(task["current_step"])), int(task["stages"])
            codes_list = json.loads(task["target_codes"]) if task["target_codes"] else []
            step_bets = [to_int(x, 1) for x in json.loads(task["step_bets"])] if task["step_bets"] else [10]
            c_bet = step_bets[min(cur_s, len(step_bets)) - 1]

            self.tbl_live_bets.setItem(r, 0, create_centered_item(f"#{tid}"))
            self.tbl_live_bets.setItem(r, 1, create_centered_item(str(task["create_time"])[:16]))
            self.tbl_live_bets.setItem(r, 2, create_centered_item(f"{task['task_name']} ({len(codes_list)}码)", "#FBBF24", True))
            self.tbl_live_bets.setItem(r, 3, create_centered_item(f"第 {cur_s}/{stages} 期"))
            self.tbl_live_bets.setItem(r, 4, create_centered_item(f"第 {int(task['start_period']) + cur_s - 1} 期", "#38BDF8", True))
            self.tbl_live_bets.setItem(r, 5, create_centered_item(f"{c_bet}元/码"))
            self.tbl_live_bets.setItem(r, 6, create_centered_item(f"{to_int(task['accum_cost'])}元"))
            self.tbl_live_bets.setItem(r, 7, create_centered_item(f"{to_int(task['total_payout'])}元"))
            self.tbl_live_bets.setItem(r, 8, create_centered_item(st, "#10B981" if "已中奖" in st else "#FBBF24", True))

            if "已中奖" in st or "断缆" in st:
                btn_op = QPushButton("✔ 归档关闭")
                btn_op.clicked.connect(lambda chk, i=tid: (LottoDatabase.archive_live_bet(i), self.render_live_battle_board()))
                self.tbl_live_bets.setCellWidget(r, 9, btn_op)
            elif "待确认" in st:
                btn_op = QPushButton(f"确认第 {cur_s} 期下注")
                btn_op.setObjectName("btn_green")
                btn_op.clicked.connect(lambda chk, i=tid, tr=task: self.confirm_single_step_live(i, tr))
                self.tbl_live_bets.setCellWidget(r, 9, btn_op)
            else:
                self.tbl_live_bets.setItem(r, 9, create_centered_item("⏳ 待开奖", "#38BDF8"))

            btn_del = QPushButton("🗑️ 删除")
            btn_del.setObjectName("btn_danger")
            btn_del.clicked.connect(lambda chk, i=tid: (LottoDatabase.delete_live_bet(i), self.render_live_battle_board()))
            self.tbl_live_bets.setCellWidget(r, 10, btn_del)


    def confirm_single_step_live(self, task_id, task_data):
        step_bets = [to_int(x, 1) for x in json.loads(task_data["step_bets"])] if task_data["step_bets"] else [10]
        codes = json.loads(task_data["target_codes"]) if task_data["target_codes"] else []
        cur_s = max(1, int(task_data["current_step"]))
        cost = step_bets[min(cur_s - 1, len(step_bets) - 1)] * len(codes)
        accum_cost = to_int(task_data["accum_cost"]) + cost
        LottoDatabase.update_live_bet(task_id, {"accum_cost": accum_cost, "status": f"第 {cur_s} 期已确认下注 (等待开奖)"})
        self.auto_verify_live_bets()


    def create_monthly_backtest_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        ctrl_h = QHBoxLayout()
        # 【勾稽】返回 7×7 盘面（从 dashboard 跳转而来时原路返回）
        self.btn_bt_back_grid = QPushButton("⬅ 返回7×7盘面")
        self.btn_bt_back_grid.setObjectName("btn_secondary")
        self.btn_bt_back_grid.setToolTip("返回 7×7 空间盘面与集群页面")
        self.btn_bt_back_grid.clicked.connect(self.return_from_backtest)
        ctrl_h.addWidget(self.btn_bt_back_grid)
        ctrl_h.addWidget(QLabel("基准测算窗口:"))
        self.sp_bt_periods = QSpinBox()
        self.sp_bt_periods.setRange(10, 365)
        self.sp_bt_periods.setValue(30)
        self.sp_bt_periods.valueChanged.connect(self.refresh_all_views)
        ctrl_h.addWidget(self.sp_bt_periods)

        ctrl_h.addWidget(QLabel("追号锁码策略:"))
        self.cb_lock_mode = QComboBox()
        self.cb_lock_mode.addItems(["2期锁码追击(防换号踏空)", "3期锁码追击(死咬高优集群)", "逐期动态换码(每期重算)"])
        self.cb_lock_mode.currentIndexChanged.connect(self.refresh_all_views)
        ctrl_h.addWidget(self.cb_lock_mode)

        ctrl_h.addWidget(QLabel("资金倍投模型:"))
        self.cb_staking_mode = QComboBox()
        self.cb_staking_mode.addItems(["高利狙击倍投(1:2.2:4.5冲击40%+ROI)", "智能阶梯追号(3期周期保盈)", "温和递进(1:1.6:2.6轻倍投)", "恒定平注(每期固定单码注额)"])
        self.cb_staking_mode.currentIndexChanged.connect(self.refresh_all_views)
        ctrl_h.addWidget(self.cb_staking_mode)

        ctrl_h.addWidget(QLabel("起投(元/码):"))
        self.sp_base_unit = QSpinBox()
        self.sp_base_unit.setRange(1, 1000)
        self.sp_base_unit.setValue(10)
        self.sp_base_unit.valueChanged.connect(self.refresh_all_views)
        ctrl_h.addWidget(self.sp_base_unit)
        ctrl_h.addStretch()
        layout.addLayout(ctrl_h)

        self.lbl_bt_summary = QLabel("等待加载开奖数据进行月历回测...")
        self.lbl_bt_summary.setWordWrap(True)
        self.lbl_bt_summary.setStyleSheet("background-color: #161F2E; padding: 7px 10px; border-radius: 8px; font-weight: bold; color: #34D399;")
        layout.addWidget(self.lbl_bt_summary)

        self.bt_sub_tabs = QTabWidget()
        tab_cal = QWidget()
        v_cal = QVBoxLayout(tab_cal)
        cal_ctrl_h = QHBoxLayout()
        cal_ctrl_h.addWidget(QLabel("📆 统计年份:"))
        self.cb_cal_year = QComboBox()
        self.cb_cal_year.currentIndexChanged.connect(self.render_monthly_calendar_table)
        cal_ctrl_h.addWidget(self.cb_cal_year)
        cal_ctrl_h.addStretch()
        v_cal.addLayout(cal_ctrl_h)

        cal_kpi_h = QHBoxLayout()
        ck1, self.lbl_cal_year_pnl = self._build_kpi_card("年度实际净盈亏 (1~12月)", "+0 元", "#10B981")
        ck2, self.lbl_cal_year_wr = self._build_kpi_card("年度执行期数与命中率", "0.0%", "#38BDF8")
        ck3, self.lbl_cal_month_wl = self._build_kpi_card("盈亏月份分布", "0 盈 / 0 亏", "#FBBF24")
        ck4, self.lbl_cal_best_worst = self._build_kpi_card("年度最佳 / 最差月份", "--", "#A78BFA")
        for c_card in [ck1, ck2, ck3, ck4]:
            cal_kpi_h.addWidget(c_card, 1)
        v_cal.addLayout(cal_kpi_h)

        self.tbl_monthly_cal = QTableWidget()
        style_modern_table(self.tbl_monthly_cal, 30)
        self.tbl_monthly_cal.setColumnCount(10)
        self.tbl_monthly_cal.setHorizontalHeaderLabels(["统计月份", "自然月历区间", "开奖期数", "执行期数", "命中/断缆", "月命中率", "月总投入", "月总返还", "月实际盈亏", "月ROI"])
        self.tbl_monthly_cal.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_monthly_cal.cellDoubleClicked.connect(self.on_monthly_cal_double_clicked)
        v_cal.addWidget(self.tbl_monthly_cal, 1)
        self.bt_sub_tabs.addTab(tab_cal, "📅 月历统计回测 (1~12月自然月实际盈亏)")

        tab_det = QWidget()
        v_det = QVBoxLayout(tab_det)
        det_filter_h = QHBoxLayout()
        det_filter_h.addWidget(QLabel("📅 明细范围筛选:"))
        self.cb_detail_month = QComboBox()
        self.cb_detail_month.addItem("当前回测窗口")
        self.cb_detail_month.currentIndexChanged.connect(self.render_bt_detail_table)
        det_filter_h.addWidget(self.cb_detail_month)
        det_filter_h.addStretch()
        v_det.addLayout(det_filter_h)

        self.tbl_bt_details = QTableWidget()
        style_modern_table(self.tbl_bt_details, 30)
        self.tbl_bt_details.setColumnCount(10)
        self.tbl_bt_details.setHorizontalHeaderLabels(["期数", "开奖日期", "上期特码(杀)", "当期特码", "决定码数", "单码注额", "当期投入", "中奖返还", "累计净盈利", "命中与锁码状态"])
        self.tbl_bt_details.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        v_det.addWidget(self.tbl_bt_details, 1)
        self.bt_sub_tabs.addTab(tab_det, "📋 逐期回测穿透明细")

        opt_group = QGroupBox("🏆 2,500+ 组合超算穷举排行榜 (双击任意行立即应用)")
        v_opt = QVBoxLayout(opt_group)
        self.tbl_opt_rank = QTableWidget()
        style_modern_table(self.tbl_opt_rank, 29)
        self.tbl_opt_rank.setColumnCount(9)
        self.tbl_opt_rank.setHorizontalHeaderLabels(["排名", "7×7 空间超算模型", "码数策略", "锁码模式", "资金倍投", "周期命中率", "周期总投入", "最大回撤", "周期净盈利 (ROI)"])
        self.tbl_opt_rank.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_opt_rank.cellDoubleClicked.connect(self.apply_optimized_row)
        v_opt.addWidget(self.tbl_opt_rank)

        bt_splitter = QSplitter(Qt.Orientation.Vertical)
        bt_splitter.addWidget(self.bt_sub_tabs)
        bt_splitter.addWidget(opt_group)
        layout.addWidget(bt_splitter, 1)

        # 【全站模型Top3】
        allmodel_box = QGroupBox("🌐 全站算法模型 · 月历高利回测 Top3 智能推荐 (统一口径全站模型月历排名)")
        v_am = QVBoxLayout(allmodel_box)
        self.lbl_monthly_allmodel_top3 = QLabel("⏳ 点击刷新获取全站算法模型 Top3 智能推荐…")
        self.lbl_monthly_allmodel_top3.setWordWrap(True)
        self.lbl_monthly_allmodel_top3.setStyleSheet("color:#FBBF24;font-weight:bold;font-size:13px;padding:4px;")
        v_am.addWidget(self.lbl_monthly_allmodel_top3)
        self.tbl_monthly_allmodel_top3 = QTableWidget()
        style_modern_table(self.tbl_monthly_allmodel_top3, 30)
        self.tbl_monthly_allmodel_top3.setColumnCount(6)
        self.tbl_monthly_allmodel_top3.setHorizontalHeaderLabels(["排名", "算法模型", "所属大类", "开出概率", "当前遗漏", "智能评级"])
        self.tbl_monthly_allmodel_top3.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        self.tbl_monthly_allmodel_top3.horizontalHeader().setDefaultAlignment(Qt.AlignmentFlag.AlignCenter)
        make_table_expandable(self.tbl_monthly_allmodel_top3, 120)
        v_am.addWidget(self.tbl_monthly_allmodel_top3)
        layout.addWidget(allmodel_box)
        return w


    def _populate_bt_year_and_month_filters(self, all_details):
        years_set, months_set = set(), set()
        for d in all_details:
            y, mo, _, _ = parse_year_month(d.get("settle_date", ""))
            if y is not None and mo is not None:
                years_set.add(y)
                months_set.add(f"{y:04d}-{mo:02d}")
        if not years_set:
            years_set.add(datetime.now().year)

        self.cb_cal_year.blockSignals(True)
        self.cb_cal_year.clear()
        for y in sorted(years_set, reverse=True):
            self.cb_cal_year.addItem(f"{y}年", y)
        self.cb_cal_year.blockSignals(False)

        self.cb_detail_month.blockSignals(True)
        self.cb_detail_month.clear()
        self.cb_detail_month.addItem("当前回测窗口")
        self.cb_detail_month.addItem("全量历史 (全部月份)")
        for mk in sorted(months_set, reverse=True):
            self.cb_detail_month.addItem(f"{mk} 月明细", mk)
        self.cb_detail_month.blockSignals(False)


    def render_monthly_backtest(self):
        if self.raw_df is None or len(self.raw_df) < 10:
            return
        res = Grid7x7ClusterEngine.backtest_monthly_cycle(
            self.raw_df, month_periods=self.sp_bt_periods.value(), profile_name=self.cb_profile.currentText(),
            k_mode=self.cb_k_mode.currentText(), lock_mode=self.cb_lock_mode.currentText(),
            staking_mode=self.cb_staking_mode.currentText(), odds=self.get_odds(),
            base_unit=self.sp_base_unit.value(), full_history_for_calendar=True
        )
        self._last_bt_res = res
        self.lbl_bt_summary.setText(
            f"📊 近 {res['total_p']} 期汇总 ➔ 命中: {res['hits']} 期 ({res['hit_rate']:.1f}%) | "
            f"总投: {res['total_cost']:,} 元 | 净盈利: {res['net_pnl']:+,} 元 (ROI: {res['roi']:+.1f}%)"
        )
        self._populate_bt_year_and_month_filters(res.get("all_details", []))
        self.render_monthly_calendar_table()
        self.render_bt_detail_table()


    def render_monthly_calendar_table(self):
        if not self._last_bt_res:
            return
        target_y = self.cb_cal_year.currentData() or datetime.now().year
        rows, _ = Grid7x7ClusterEngine.build_monthly_calendar_summary(self.raw_df, self._last_bt_res.get("all_details", []), target_y)
        self._monthly_rows_cache = rows

        total_exec = sum(r["exec_periods"] for r in rows)
        total_hits = sum(r["hit_periods"] for r in rows)
        total_cost = sum(r["cost"] for r in rows)
        total_payout = sum(r["payout"] for r in rows)
        total_pnl = sum(r["pnl"] for r in rows)
        total_wr = (total_hits / total_exec * 100.0) if total_exec > 0 else 0.0
        total_roi = (total_pnl / total_cost * 100.0) if total_cost > 0 else 0.0

        active_months = [r for r in rows if r["exec_periods"] > 0]
        self.lbl_cal_year_pnl.setText(f"{total_pnl:+,} 元 (ROI: {total_roi:+.1f}%)")
        self.lbl_cal_year_wr.setText(f"{total_wr:.1f}% ({total_hits}/{total_exec}期)")
        self.lbl_cal_month_wl.setText(f"{sum(1 for r in active_months if r['pnl']>0)} 盈 / {sum(1 for r in active_months if r['pnl']<0)} 亏")
        if active_months:
            b_m, w_m = max(active_months, key=lambda x: x["pnl"]), min(active_months, key=lambda x: x["pnl"])
            self.lbl_cal_best_worst.setText(f"{b_m['month']:02d}月({b_m['pnl']:+,}) / {w_m['month']:02d}月({w_m['pnl']:+,})")

        self.tbl_monthly_cal.setRowCount(0)
        for m_data in rows:
            r = self.tbl_monthly_cal.rowCount()
            self.tbl_monthly_cal.insertRow(r)
            ep, hits, busts, cost, payout, pnl = m_data["exec_periods"], m_data["hit_periods"], m_data["bust_rounds"], m_data["cost"], m_data["payout"], m_data["pnl"]
            self.tbl_monthly_cal.setItem(r, 0, create_centered_item(f"{target_y}年 {m_data['month']:02d}月", "#38BDF8" if ep > 0 else "#64748B", ep > 0))
            self.tbl_monthly_cal.setItem(r, 1, create_centered_item(m_data["range_str"]))
            self.tbl_monthly_cal.setItem(r, 2, create_centered_item(f"{m_data['draw_count']} 期"))
            if ep == 0:
                for c_i in range(3, 10):
                    self.tbl_monthly_cal.setItem(r, c_i, create_centered_item("-", "#64748B"))
            else:
                wr = hits / ep * 100.0
                roi = (pnl / cost * 100.0) if cost > 0 else 0.0
                col = "#10B981" if pnl > 0 else "#F87171"
                self.tbl_monthly_cal.setItem(r, 3, create_centered_item(f"{ep} 期"))
                self.tbl_monthly_cal.setItem(r, 4, create_centered_item(f"中 {hits} / 断 {busts}"))
                self.tbl_monthly_cal.setItem(r, 5, create_centered_item(f"{wr:.1f}%", "#10B981", True))
                self.tbl_monthly_cal.setItem(r, 6, create_centered_item(f"{cost:,} 元"))
                self.tbl_monthly_cal.setItem(r, 7, create_centered_item(f"{payout:,} 元"))
                self.tbl_monthly_cal.setItem(r, 8, create_centered_item(f"{pnl:+,} 元", col, True))
                self.tbl_monthly_cal.setItem(r, 9, create_centered_item(f"{roi:+.1f}%", col, True))

        # ===== 年度汇总行：月历最后一行（与全站检核口径一致）=====
        total_busts = sum(r["bust_rounds"] for r in rows)
        total_draws = sum(r["draw_count"] for r in rows)
        sr = self.tbl_monthly_cal.rowCount()
        self.tbl_monthly_cal.insertRow(sr)
        sum_bg = "#182438"
        pnl_col = "#10B981" if total_pnl >= 0 else "#F87171"
        sum_items = [
            create_centered_item(f"📊 {target_y}年度汇总", "#FBBF24", True, sum_bg),
            create_centered_item("01月01日 ~ 12月31日", "#FBBF24", True, sum_bg),
            create_centered_item(f"{total_draws} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{total_exec} 期", "#E2E8F0", True, sum_bg),
            create_centered_item(f"中 {total_hits} / 断 {total_busts}", "#38BDF8", True, sum_bg),
            create_centered_item(f"{total_wr:.1f}%", "#10B981" if total_wr >= 45 else "#FBBF24", True, sum_bg),
            create_centered_item(f"{total_cost:,} 元", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{total_payout:,} 元", "#E2E8F0", True, sum_bg),
            create_centered_item(f"{total_pnl:+,} 元", pnl_col, True, sum_bg),
            create_centered_item(f"{total_roi:+.1f}%", pnl_col, True, sum_bg),
        ]
        for c_i, it in enumerate(sum_items):
            self.tbl_monthly_cal.setItem(sr, c_i, it)


    def on_monthly_cal_double_clicked(self, row, col):
        if 0 <= row < len(self._monthly_rows_cache) and self._monthly_rows_cache[row]["exec_periods"] > 0:
            idx = self.cb_detail_month.findData(self._monthly_rows_cache[row]["month_key"])
            if idx >= 0:
                self.cb_detail_month.setCurrentIndex(idx)
                self.bt_sub_tabs.setCurrentIndex(1)


    def render_bt_detail_table(self):
        if not self._last_bt_res:
            return
        sel_txt, sel_mk = self.cb_detail_month.currentText(), self.cb_detail_month.currentData()
        details = self._last_bt_res.get("details", []) if sel_txt == "当前回测窗口" else (
            self._last_bt_res.get("all_details", []) if "全部" in sel_txt else [
                d for d in self._last_bt_res.get("all_details", []) if str(d.get("settle_date", "")).startswith(str(sel_mk))
            ]
        )
        self.tbl_bt_details.setRowCount(0)
        for d in reversed(details):
            r = self.tbl_bt_details.rowCount()
            self.tbl_bt_details.insertRow(r)
            self.tbl_bt_details.setItem(r, 0, create_centered_item(d["period"]))
            self.tbl_bt_details.setItem(r, 1, create_centered_item(d["date"]))
            self.tbl_bt_details.setItem(r, 2, create_centered_item(f"杀 {d['prev_sp']:02d}", "#F87171"))
            self.tbl_bt_details.setItem(r, 3, create_centered_item(f"{d['actual_sp']:02d}", "#FBBF24", True))
            self.tbl_bt_details.setItem(r, 4, create_centered_item(f"{d['chosen_k']} 码", "#38BDF8", True))
            self.tbl_bt_details.setItem(r, 5, create_centered_item(f"{d['bet_unit']} 元/码"))
            self.tbl_bt_details.setItem(r, 6, create_centered_item(f"{d['cost']:,} 元"))
            self.tbl_bt_details.setItem(r, 7, create_centered_item(f"{d['payout']:,} 元"))
            self.tbl_bt_details.setItem(r, 8, create_centered_item(f"{d['cum_pnl']:+,} 元", "#10B981" if d["cum_pnl"] >= 0 else "#F87171", True))
            self.tbl_bt_details.setItem(r, 9, create_centered_item(d["status"], "#10B981" if d["is_hit"] else "#F87171", d["is_hit"]))


    def create_data_pool_tab(self):
        w = QWidget()
        layout = QVBoxLayout(w)
        self.lbl_repeat_stats = QLabel("正在检查本地数据库...")
        self.lbl_repeat_stats.setWordWrap(True)
        self.lbl_repeat_stats.setStyleSheet("background-color: #161F2E; padding: 8px; border-radius: 8px; font-weight: bold; color: #FBBF24;")
        layout.addWidget(self.lbl_repeat_stats)

        self.tbl_pool = QTableWidget()
        style_modern_table(self.tbl_pool, 30)
        self.tbl_pool.setColumnCount(7)
        self.tbl_pool.setHorizontalHeaderLabels(["期数", "开奖日期", "平码一~六", "特码", "7×7 空间坐标(行,列)", "与上期特码是否重号", "与上期特码空间距离"])
        self.tbl_pool.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Stretch)
        layout.addWidget(self.tbl_pool, 1)
        return w


    def get_source_code(self):
        return "am" if "澳门" in self.cb_source.currentText() else "hk"


    def get_odds(self):
        try:
            v = int(self.edit_odds.text().strip())
            return v if v > 0 else 47
        except Exception:
            return 47


    def on_source_changed(self):
        self._has_auto_optimized = False
        self.auto_scan_local_first()


    def auto_scan_local_first(self):
        src = self.get_source_code()
        base_dir = get_app_dir()
        for fpath in [
            os.path.join(base_dir, f"{src}.html"),
            os.path.join(base_dir, "playwright_dump.html"),
            os.path.join(os.getcwd(), f"{src}.html"),
            os.path.join(os.getcwd(), "playwright_dump.html")
        ]:
            if os.path.exists(fpath):
                try:
                    with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                        recs = RealHtmlParser.parse_html_source(f.read(), src, "2026")
                    if recs:
                        LottoDatabase.save_records(recs)
                        break
                except Exception:
                    pass

        df = LottoDatabase.get_records(src)
        if not df.empty:
            self.raw_df = df
            self.lbl_status.setText(f"● 已载入本地数据库：共 {len(df)} 期记录 (最新: 第 {df.iloc[0]['期数']} 期)")
            self.auto_verify_live_bets()
            self.refresh_all_views()
            if not self._has_auto_optimized and len(df) >= 15:
                self._has_auto_optimized = True
                QTimer.singleShot(0, self._schedule_optimization)
        else:
            self.raw_df = pd.DataFrame()
            self.render_live_battle_board()
            self.lbl_repeat_stats.setText("⏳ 本地数据库暂无记录，正在联网同步最新开奖数据...")
            self.trigger_network_sync()


    def _sync_anim_step(self):
        """联网同步动态加载：仅前置图标转圈/沙漏，"联网同步"四字保持不动。"""
        if not getattr(self, "_sync_anim_on", False):
            return
        self._sync_anim_tick = getattr(self, "_sync_anim_tick", 0) + 1
        if IS_MOBILE:
            # 手机端同步按钮是「纯图标圆钮」：不写文字（安卓缺 emoji 字形），
            # 也不写无选择器样式表（会被子控件继承）。只做图标呼吸变色。
            try:
                ic = getattr(self, "_sync_icon", None)
                if ic is not None:
                    ic.set_color(M_AMBER if (self._sync_anim_tick // 4) % 2 else "#FFFFFF")
            except Exception:
                pass
            return
        # 沙漏滴漏与转圈交替，均只替换前缀图标，"联网同步"四字固定不动
        frames = ["⏳", "⌛", "⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"]
        t = self._sync_anim_tick
        ch = frames[t % len(frames)]
        try:
            self.btn_sync.setText(f"{ch} 联网同步")
            self.btn_sync.setStyleSheet("font-weight:bold;color:#FBBF24;")
        except Exception:
            pass

    def _stop_sync_anim(self):
        """停止加载动画，恢复同步按钮静止文字。"""
        self._sync_anim_on = False
        try:
            self._sync_timer.stop()
        except Exception:
            pass
        try:
            self.btn_sync.setEnabled(True)
            if IS_MOBILE:
                ic = getattr(self, "_sync_icon", None)
                if ic is not None:
                    ic.set_color("#FFFFFF")
                return
            self.btn_sync.setText("🔄 联网同步")
            self.btn_sync.setStyleSheet("")
        except Exception:
            pass

    def trigger_network_sync(self):
        if self.crawler_thread and self.crawler_thread.isRunning():
            return
        src = self.get_source_code()
        self.btn_sync.setEnabled(False)
        self._sync_anim_on = True
        self._sync_anim_tick = 0
        # 【动态加载】QTimer 每 110ms 推进一帧，UI 线程驱动不阻塞抓取
        if not hasattr(self, "_sync_timer") or self._sync_timer is None:
            from PySide6.QtCore import QTimer as _QT
            self._sync_timer = _QT(self)
            self._sync_timer.timeout.connect(self._sync_anim_step)
        self._sync_timer.start(110)
        self.crawler_thread = PlaywrightCrawlerThread(src, "2026")
        try:
            self.crawler_thread.setPriority(QThread.Priority.LowestPriority)
        except Exception:
            pass
        self.crawler_thread.status_updated.connect(lambda s: self.lbl_status.setText(f"● {s}"))
        self.crawler_thread.data_loaded.connect(self.on_data_synced)
        # 加载完毕（成功/失败均会 finished）→ 停止动画、恢复静止
        self.crawler_thread.finished.connect(self._stop_sync_anim)
        self.crawler_thread.start()


    def on_data_synced(self, df, inserted_cnt=None, msg=None):  # 兼容新版 data_loaded 仅发 df 一个参数
        if df is not None and not df.empty:
            # 统一写入两版数据属性，保证各模块共用最新数据
            try:
                self._set_unified_df(df)
            except Exception:
                self.raw_df = df
            # 【区域1】同步后立即刷新最近开奖信息条
            try:
                self.refresh_latest_draw_banner()
            except Exception:
                pass
            self.auto_verify_live_bets()
            self.refresh_all_views()
            if not self._has_auto_optimized and len(df) >= 15:
                self._has_auto_optimized = True
                QTimer.singleShot(0, self._schedule_optimization)


    def import_file_or_db(self):
        fpath, _ = QFileDialog.getOpenFileName(
            self, "选择已有数据库 (lotto_history.db) 或网页文件 (*.html)",
            get_app_dir(), "支持的文件 (*.db *.sqlite *.html *.htm *.txt)"
        )
        if not fpath:
            return
        try:
            if fpath.lower().endswith((".db", ".sqlite")):
                LottoDatabase.import_external_db(fpath)
            else:
                with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                    recs = RealHtmlParser.parse_html_source(f.read(), self.get_source_code(), "2026")
                if recs:
                    LottoDatabase.save_records(recs)
            self.raw_df = LottoDatabase.get_records(self.get_source_code())
            if not self.raw_df.empty:
                self.auto_verify_live_bets()
                self.refresh_all_views()
                QTimer.singleShot(0, self._schedule_optimization)
                QMessageBox.information(self, "导入成功", f"成功加载共 {len(self.raw_df)} 期历史记录！")
        except Exception as e:
            QMessageBox.critical(self, "导入失败", f"文件读取错误: {e}")


    def refresh_all_views(self):
        if self.raw_df is None or self.raw_df.empty:
            self.render_live_battle_board()
            return

        chrono_df = Grid7x7ClusterEngine.ensure_chrono(self.raw_df)
        all_sp = chrono_df["特码"].astype(int).tolist()
        ping_cols = ["平一", "平二", "平三", "平四", "平五", "平六"]
        all_pings = chrono_df[ping_cols].values.tolist() if all(c in chrono_df.columns for c in ping_cols) else []

        profile_name = self.cb_profile.currentText()
        k_mode = self.cb_k_mode.currentText()
        odds = self.get_odds()

        scores, smart_codes, smart_k, kill_set, k_reason = Grid7x7ClusterEngine.compute_number_scores(
            all_sp, all_pings, profile_name=profile_name
        )

        if "固定" in k_mode:
            m = re.search(r'(\d+)', k_mode)
            chosen_k = int(m.group(1)) if m else 22
            sorted_cands = [n for n, _ in sorted(scores.items(), key=lambda kv: kv[1], reverse=True) if n not in kill_set]
            chosen_codes = sorted(sorted_cands[:chosen_k])
            k_badge_txt = f"📌 固定集群模式: 共购买 {chosen_k} 码 (单期覆盖率 {chosen_k/49*100:.1f}%)"
        else:
            chosen_k = smart_k
            chosen_codes = smart_codes
            k_badge_txt = f"🤖 AI 智能动态决策: 本期购买 {chosen_k} 码 ➔ {k_reason}"

        self.current_recommended_codes = chosen_codes
        last_sp = all_sp[-1]
        latest_p = chrono_df.iloc[-1]["期数显示"]
        r_last, c_last = Grid7x7ClusterEngine.COORDS[last_sp]
        self.grid_widget.update_grid(scores, chosen_codes, kill_set, last_sp)

        kill_str = ", ".join(f"{n:02d}" for n in sorted(kill_set))
        p1_prob = chosen_k / 49.0 * 100.0
        p3_prob = (1.0 - ((1.0 - p1_prob / 100.0) ** 3)) * 100.0
        self.lbl_decision_header.setText(
            f"● 最新开奖: 【{latest_p}】 特码 {last_sp:02d} (第{r_last+1}行·第{c_last+1}列) | 已强杀重号: [{kill_str}] | 单期胜率: {p1_prob:.1f}% | 3期胜率: {p3_prob:.1f}%"
        )
        self.lbl_smart_k_badge.setText(k_badge_txt)
        self.lbl_recommended_numbers.setText(", ".join(f"{n:02d}" for n in chosen_codes))

        # 【2026-12-18新增】动态注码排期表统一走参数化精算（目标盈利/追号期数/倍投模式），
        # 与追号页及实战看板推送同一口径；codes 即上方刚算出的 current_recommended_codes。
        self.recalc_dashboard_staking_plan()

        self.render_ambush_tab()
        self.render_diagonal_zone_analytics()
        self.render_live_battle_board()
        self.render_monthly_backtest()
        self.render_pool_and_repeat_stats(chrono_df)


    def _schedule_optimization(self):
        """启动后的延迟优化：优先读缓存，未命中则后台计算，全程不阻塞界面。"""
        if self.raw_df is None or len(self.raw_df) < 15:
            return
        if self._opt_worker is not None and self._opt_worker.isRunning():
            return
        mp = self.sp_bt_periods.value()
        odds = self.get_odds()
        base = self.sp_base_unit.value()
        fp = OptimizeCache.fingerprint(self.raw_df, mp, odds, base)
        cached = OptimizeCache.load(fp)
        if cached is not None:
            for k, v in (cached.get("ai_profiles") or {}).items():
                Grid7x7ClusterEngine.STRATEGY_PROFILES[k] = v
            self._apply_opt_results(cached.get("diag_results") or [])
            self._apply_ambush_results(cached.get("ambush_results") or [])
            self.lbl_status.setText("\u25cf \u5df2\u8f7d\u5165\u7f13\u5b58\u7684\u4f18\u5316\u7ed3\u679c\uff08\u6570\u636e\u672a\u53d8\u5316\uff0c\u79d2\u5f00\uff09")
            return
        self.lbl_status.setText("\u25cf \u540e\u53f0\u6b63\u5728\u4f18\u5316\u53c2\u6570\uff0c\u754c\u9762\u53ef\u6b63\u5e38\u4f7f\u7528\u2026")
        self._opt_worker = OptimizeWorker(self.raw_df.copy(), mp, odds, base, self)
        self._opt_worker.finished_ok.connect(self._on_optimize_finished)
        self._opt_worker.start()


    def _on_optimize_finished(self, diag_results, ambush_results, ai_profiles):
        fp = OptimizeCache.fingerprint(
            self.raw_df, self.sp_bt_periods.value(), self.get_odds(), self.sp_base_unit.value()
        )
        OptimizeCache.save(fp, diag_results, ambush_results, ai_profiles)
        self._apply_opt_results(diag_results or [])
        self._apply_ambush_results(ambush_results or [])
        self.lbl_status.setText("\u25cf \u540e\u53f0\u53c2\u6570\u4f18\u5316\u5b8c\u6210\uff0c\u699c\u5355\u5df2\u66f4\u65b0")


    def _apply_opt_results(self, results):
        self.last_opt_results = results[:35]
        cur_prof = self.cb_profile.currentText()
        self.cb_profile.blockSignals(True)
        self.cb_profile.clear()
        self.cb_profile.addItems(list(Grid7x7ClusterEngine.STRATEGY_PROFILES.keys()))
        if cur_prof in Grid7x7ClusterEngine.STRATEGY_PROFILES:
            self.cb_profile.setCurrentText(cur_prof)
        self.cb_profile.blockSignals(False)
        self.tbl_opt_rank.setRowCount(0)
        for rank_idx, r_data in enumerate(self.last_opt_results, start=1):
            row = self.tbl_opt_rank.rowCount()
            self.tbl_opt_rank.insertRow(row)
            is_40 = (r_data["roi"] >= 40.0)
            self.tbl_opt_rank.setItem(row, 0, create_centered_item(f"\U0001f525 TOP {rank_idx}" if is_40 else f"TOP {rank_idx}", "#FBBF24" if is_40 else None, is_40))
            self.tbl_opt_rank.setItem(row, 1, create_centered_item(r_data["profile_name"], "#38BDF8", is_40))
            self.tbl_opt_rank.setItem(row, 2, create_centered_item(r_data["k_mode"], "#A78BFA", is_40))
            self.tbl_opt_rank.setItem(row, 3, create_centered_item(r_data["lock_mode"], "#F472B6", is_40))
            self.tbl_opt_rank.setItem(row, 4, create_centered_item(r_data["staking_mode"]))
            self.tbl_opt_rank.setItem(row, 5, create_centered_item(f"{r_data['hit_rate']:.1f}% ({r_data['hits']}/{r_data['total_p']}\u671f)", "#34D399", True))
            self.tbl_opt_rank.setItem(row, 6, create_centered_item(f"{r_data['total_cost']:,} \u5143"))
            self.tbl_opt_rank.setItem(row, 7, create_centered_item(f"{r_data['max_drawdown']:,} \u5143", "#F87171"))
            self.tbl_opt_rank.setItem(row, 8, create_centered_item(f"{r_data['net_pnl']:+,} \u5143 (ROI: {r_data['roi']:+.1f}%)", "#10B981" if is_40 else "#FBBF24", True))
        if results:
            best = results[0]
            self.cb_profile.setCurrentText(best["profile_name"])
            self.cb_k_mode.setCurrentText(best["k_mode"])
            self.cb_lock_mode.setCurrentText(best["lock_mode"])
            self.cb_staking_mode.setCurrentText(best["staking_mode"])
            self.refresh_all_views()


    def _ambush_param_key(self, r_d):
        """候选的参数指纹（不含收益），用于跨刷新追踪同一方案的变化。"""
        return "|".join([
            str(r_d.get("param_zone_key", "")),
            str(bool(r_d.get("param_force_rev", False))),
            str(r_d.get("param_trig_m", "")), str(r_d.get("param_chase_w", "")),
            str(r_d.get("param_kill_k", "")), str(r_d.get("param_ev_mode", "")),
        ])

    def _apply_ambush_results(self, results):
        results = results or []
        self._ambush_opt_list = results[:30]

        # 【方案B】加载上次快照，计算本次 vs 上次的变化标记
        try:
            fp_now = OptimizeCache.fingerprint(
                self.raw_df,
                self.sp_bt_periods.value() if hasattr(self, "sp_bt_periods") else 30,
                self.get_odds(),
                self.sp_base_unit.value() if hasattr(self, "sp_base_unit") else 10
            )
            prev_snap = OptimizeCache.load_snapshot(fp_now) or {}
        except Exception:
            fp_now, prev_snap = "", {}
        new_snap = {}
        change_by_key = {}
        change_counts = {"new": 0, "up": 0, "down": 0, "flat": 0}
        for idx, d in enumerate(self._ambush_opt_list, start=1):
            k = self._ambush_param_key(d)
            new_snap[k] = {
                "rank": idx,
                "net": round(float(d.get("net_pnl", 0)), 2),
                "roi": round(float(d.get("roi", 0)), 2),
            }
            if k in prev_snap:
                old = prev_snap[k]
                old_rank = int(old.get("rank", idx))
                if idx < old_rank:
                    change_by_key[k] = (f"\u2191{old_rank - idx}", "#34D399")
                    change_counts["up"] += 1
                elif idx > old_rank:
                    change_by_key[k] = (f"\u2193{idx - old_rank}", "#F87171")
                    change_counts["down"] += 1
                else:
                    change_by_key[k] = ("\u25cf", "#64748B")
                    change_counts["flat"] += 1
            else:
                change_by_key[k] = ("\U0001f195\u65b0\u5165\u699c", "#FBBF24")
                change_counts["new"] += 1

        self.tbl_ambush_rank.setRowCount(0)
        self.tbl_ambush_rank.clearSelection()
        for idx, r_d in enumerate(self._ambush_opt_list, start=1):
            r = self.tbl_ambush_rank.rowCount()
            self.tbl_ambush_rank.insertRow(r)
            is_top = idx <= 3
            z_short = AntiManipulationAmbushEngine.AMBUSH_ZONES[r_d["param_zone_key"]]["short"]
            rev_prefix = "\U0001f504\u53cd\u4e70:" if (r_d.get("param_force_rev") and not z_short.startswith(("\U0001f504", "\U0001f451", "\U0001f525", "\U0001f6e1\ufe0f"))) else ""
            fy_pnl = r_d.get("full_year_pnl", r_d["net_pnl"])
            rank_item = create_centered_item(f"\U0001f525 TOP {idx}" if is_top else f"TOP {idx}", "#FBBF24" if is_top else None, is_top)
            rank_item.setToolTip("双击应用该行参数到上方控制器")
            self.tbl_ambush_rank.setItem(r, 0, rank_item)
            self.tbl_ambush_rank.setItem(r, 1, create_centered_item(f"{rev_prefix}{z_short}", "#38BDF8", is_top))
            self.tbl_ambush_rank.setItem(r, 2, create_centered_item(f"\u6740{r_d['param_kill_k']}\u91cd\u00b7\u8ffd{r_d['param_chase_w']}\u671f", "#A78BFA"))
            self.tbl_ambush_rank.setItem(r, 3, create_centered_item(r_d["param_ev_mode"][:10]))
            self.tbl_ambush_rank.setItem(r, 4, create_centered_item(f"{r_d['round_win_rate']:.1f}% ({r_d['win_rounds']}\u80dc/{r_d['bust_rounds']}\u65ad)", "#34D399", True))
            p_col = "#10B981" if r_d["net_pnl"] > 0 else "#F87171"
            self.tbl_ambush_rank.setItem(r, 5, create_centered_item(f"{r_d['net_pnl']:+,}\u5143 ({r_d['roi']:+.1f}%)", p_col, True))
            self.tbl_ambush_rank.setItem(r, 6, create_centered_item(f"{r_d['max_drawdown']:,} \u5143", "#F87171"))
            fy_col = "#10B981" if fy_pnl > 0 else "#F87171"
            self.tbl_ambush_rank.setItem(r, 7, create_centered_item(f"\u5168\u5e93 {fy_pnl:+,} \u5143", fy_col, True))
            # 【方案B】变化标记：与上次快照对比，标记新入榜/名次升降/持平
            chg_txt, chg_col = change_by_key.get(self._ambush_param_key(r_d), ("\u25cf", "#64748B"))
            chg_item = create_centered_item(chg_txt, chg_col, chg_txt != "\u25cf")
            k = self._ambush_param_key(r_d)
            if k in prev_snap:
                old = prev_snap[k]
                try:
                    d_net = float(r_d.get("net_pnl", 0)) - float(old.get("net", 0))
                    d_roi = float(r_d.get("roi", 0)) - float(old.get("roi", 0))
                    chg_item.setToolTip(
                        f"较上次：排名 {int(old.get('rank', idx))} \u2192 {idx}；"
                        f"近期净利 {d_net:+,}元；ROI {d_roi:+.1f}个百分点"
                    )
                except Exception:
                    chg_item.setToolTip("较上次排名有变化")
            else:
                chg_item.setToolTip("该方案上次未入榜（新候选或数据已更新）")
            self.tbl_ambush_rank.setItem(r, 8, chg_item)

        # 持久化本次快照供下次对比
        if fp_now:
            OptimizeCache.save_snapshot(fp_now, new_snap)
        self._ambush_last_changes = change_counts
        self._update_ambush_rank_hint()
        # 弹窗打开时同步刷新其表格快照、提示文本并恢复按钮（穷举/秒开均走此路径）
        if getattr(self, "_ambush_rank_popup", None) is not None:
            try:
                self._ambush_rank_popup.refresh_table()
                if hasattr(self, "lbl_ambush_rank_hint"):
                    self._ambush_rank_popup.set_hint(self.lbl_ambush_rank_hint.text())
                self._ambush_rank_popup.set_button_busy("btn_ambush_rank_refresh", False)
            except Exception:
                pass
        if results:
            best = results[0]
            self.cb_ambush_zone.blockSignals(True)
            self.chk_ambush_reverse.blockSignals(True)
            self.sp_ambush_trig.blockSignals(True)
            self.sp_ambush_window.blockSignals(True)
            self.sp_ambush_kill.blockSignals(True)
            self.cb_ambush_ev_mode.blockSignals(True)
            self.cb_ambush_zone.setCurrentText(best["param_zone_key"])
            self.chk_ambush_reverse.setChecked(bool(best.get("param_force_rev", False)))
            self.sp_ambush_trig.setValue(best["param_trig_m"])
            self.sp_ambush_window.setValue(best["param_chase_w"])
            self.sp_ambush_kill.setValue(best["param_kill_k"])
            self.cb_ambush_ev_mode.setCurrentText(best["param_ev_mode"])
            self.cb_ambush_zone.blockSignals(False)
            self.chk_ambush_reverse.blockSignals(False)
            self.sp_ambush_trig.blockSignals(False)
            self.sp_ambush_window.blockSignals(False)
            self.sp_ambush_kill.blockSignals(False)
            self.cb_ambush_ev_mode.blockSignals(False)
            self.render_ambush_tab()


    def run_exhaustive_search(self, silent=False):
        if self.raw_df is None or len(self.raw_df) < 15:
            return
        results = Grid7x7ClusterEngine.exhaustive_optimize(
            self.raw_df, month_periods=self.sp_bt_periods.value(), odds=self.get_odds(), base_unit=self.sp_base_unit.value()
        )
        self._apply_opt_results(results)


    def apply_optimized_row(self, row, col):
        if 0 <= row < len(self.last_opt_results):
            picked = self.last_opt_results[row]
            self.cb_profile.setCurrentText(picked["profile_name"])
            self.cb_k_mode.setCurrentText(picked["k_mode"])
            self.cb_lock_mode.setCurrentText(picked["lock_mode"])
            self.cb_staking_mode.setCurrentText(picked["staking_mode"])
            self.refresh_all_views()


    def render_pool_and_repeat_stats(self, chrono_df):
        all_sp = chrono_df["特码"].astype(int).tolist()
        total_n = len(all_sp)
        rep1 = sum(1 for i in range(1, total_n) if all_sp[i] == all_sp[i - 1])
        r1_rate = (rep1 / max(1, total_n - 1)) * 100.0
        self.lbl_repeat_stats.setText(
            f"📌 实证统计 (共 {total_n} 期) ➔ 连续两期特码重号仅 {rep1} 次 (重号率 {r1_rate:.2f}%，杀上期重号成功率 {100-r1_rate:.2f}%)"
        )
        self.tbl_pool.setRowCount(0)
        recs = chrono_df.to_dict("records")
        for idx in range(len(recs) - 1, max(-1, len(recs) - 151), -1):
            rec = recs[idx]
            sp = int(rec["特码"])
            r_c, c_c = Grid7x7ClusterEngine.COORDS[sp]
            pings = ", ".join(f"{int(rec.get(c, 0)):02d}" for c in ["平一", "平二", "平三", "平四", "平五", "平六"] if c in rec)
            is_rep = (idx > 0 and sp == int(recs[idx - 1]["特码"]))
            d_str = f"距离 {Grid7x7ClusterEngine.chebyshev_dist(int(recs[idx-1]['特码']), sp)} 格" if idx > 0 else "-"
            row = self.tbl_pool.rowCount()
            self.tbl_pool.insertRow(row)
            self.tbl_pool.setItem(row, 0, create_centered_item(rec.get("期数显示", "")))
            self.tbl_pool.setItem(row, 1, create_centered_item(str(rec.get("开奖时间", ""))[:10]))
            self.tbl_pool.setItem(row, 2, create_centered_item(pings, "#94A3B8"))
            self.tbl_pool.setItem(row, 3, create_centered_item(f"{sp:02d}", "#FBBF24", True))
            self.tbl_pool.setItem(row, 4, create_centered_item(f"第{r_c+1}行·第{c_c+1}列", "#38BDF8"))
            self.tbl_pool.setItem(row, 5, create_centered_item("⚠ 重号" if is_rep else "✔ 未重号", "#F87171" if is_rep else "#10B981", True))
            self.tbl_pool.setItem(row, 6, create_centered_item(d_str))


    def copy_recommended_codes(self):
        if self.current_recommended_codes:
            txt = ", ".join(f"{n:02d}" for n in self.current_recommended_codes)
            QApplication.clipboard().setText(txt)
            self.lbl_status.setText(f"● 已复制推荐号码：{txt}")




# ==============================================================================
# 【统一主窗口】合并两版全部业务方法 + 统一导航 + 分类首页 + 返回首页
# ==============================================================================
class UnifiedLottoApp(ModernLottoSystem, Lotto7x7ClusterSystem, QMainWindow):
    """唯一主窗口：共用数据库 / 实战看板 / 智能推荐；两版所有功能页以模块形式并入。"""

    # 分类模块注册表：(页面属性名, 图标, 标题, 副标题, 配色, 分类)
    PAGE_REGISTRY = [
        # —— 数据中心 ——
        ("tab_raw_data", "📋", "官网开奖数据池", "同步/筛选/查看全量原始开奖记录", "#38BDF8", "数据"),
        ("tab_pool", "📊", "实时监控与智能选号", "多维实时选号与理论命中概率", "#10B981", "数据"),
        ("tab_num_pool", "🔢", "历史号码池与重号率", "号码分布与重号率统计", "#22D3EE", "数据"),
        # —— 分析引擎 ——
        ("tab_smart_rec", "💎", "智能多维分析推荐", "生肖/区域/Bayesian/HMM 全站推荐", "#A78BFA", "分析"),
        ("tab_four_zones", "🧭", "特码四区遗漏监控", "四区遗漏与区域走势", "#34D399", "分析"),
        ("tab_dashboard", "🧩", "7×7 空间盘面与集群", "大集群选号与热力矩阵", "#60A5FA", "分析"),
        ("tab_diag_zones", "📐", "对角线空间分区", "49球对角线与空间分区AI推荐", "#F472B6", "分析"),
        # —— 策略模型 ——
        ("tab_plan", "📈", "追号与对冲倍投", "对冲倍投/阶梯/狙击模型", "#FBBF24", "策略"),
        ("tab_ambush", "👑", "反向买补集·精雕收割", "反操纵埋伏引擎 +EV 模型", "#FB7185", "策略"),
        # —— 回测复盘 ——
        ("tab_backtest", "🤖", "AI策略全量回测", "算法全量回测中心", "#818CF8", "回测"),
        ("tab_monthly_bt", "📅", "月历高利回测排行", "1~12月穿透回测与穷举排行", "#F59E0B", "回测"),
        ("tab_pnl", "💰", "周期盈利分析", "按周期盈亏/ROI 复盘", "#4ADE80", "回测"),
        ("tab_live", "🛡️", "实战看板（共用）", "实盘下注/核对/逐期确认", "#10B981", "实战"),
    ]

    CATEGORY_META = [
        ("数据", "📥", "数据中枢", "#38BDF8"),
        ("分析", "🔬", "分析引擎", "#A78BFA"),
        ("策略", "♟️", "策略模型", "#FBBF24"),
        ("回测", "📈", "回测复盘", "#818CF8"),
        ("实战", "🛡️", "实战中心", "#10B981"),
    ]

    # 底部模块导航短标签（固定 5 模块，不使用 emoji 避免真机缺字形）
    CAT_SHORT = {
        "数据": "数据", "分析": "分析", "策略": "策略", "回测": "回测", "实战": "实战",
    }

    # 手机底部导航短标签：全部用纯中文，避免 Android 字体缺字形显示成方框
    MOBILE_TAB_LABELS = {
        "__home__": "首页",
        "tab_raw_data": "开奖数据", "tab_pool": "智能选号", "tab_num_pool": "号码池",
        "tab_smart_rec": "智能推荐", "tab_four_zones": "四区监控",
        "tab_dashboard": "7×7盘面", "tab_diag_zones": "对角分区",
        "tab_plan": "追号对冲", "tab_ambush": "反买收割",
        "tab_backtest": "策略回测", "tab_monthly_bt": "月历回测",
        "tab_pnl": "盈亏分析", "tab_live": "实战看板",
    }

    def __init__(self):
        # QMainWindow 初始化：跳过两版父类 __init__，直接调用 QMainWindow
        QMainWindow.__init__(self)
        self.setWindowTitle("LottoQuant 统一平台 · 量化选号与空间矩阵一体化终端")
        screen_rect = QApplication.primaryScreen().availableGeometry()
        if IS_MOBILE:
            # 手机竖屏：直接铺满可用区域，绝不设置 1100px 的最小宽度
            tw, th = screen_rect.width(), screen_rect.height()
            self.resize(tw, th)
            self.setMinimumSize(0, 0)
            self.move(screen_rect.x(), screen_rect.y())
        else:
            tw = min(1680, int(screen_rect.width() * 0.95))
            th = min(1000, int(screen_rect.height() * 0.94))
            self.resize(tw, th)
            self.setMinimumSize(1100, 700)
            self.move(screen_rect.x() + (screen_rect.width() - tw) // 2,
                      screen_rect.y() + (screen_rect.height() - th) // 2)

        LottoDatabase.init_db()

        # ===== 数据层（两版共用同一份数据）=====
        self.raw_full_df = pd.DataFrame()   # 新版主数据
        self.raw_df = pd.DataFrame()        # 旧版主数据（与 raw_full_df 同步）
        self.filtered_df = pd.DataFrame()
        self.current_picks = []
        self.active_codes_count = 25
        self.active_stages = 3
        self.current_rec_metrics = []
        self.current_all_rec_metrics = []
        self.current_allmodel_ref_rows = []
        self.last_executed_backtest = None
        self.analytics_worker = None
        self.bt_worker = None
        self.crawler_thread = None
        # 【联网同步动画】动态加载帧定时器
        self._sync_timer = QTimer(self)
        self._sync_timer.setInterval(90)
        self._sync_timer.timeout.connect(self._sync_anim_step)
        self._sync_anim_on = False
        self._sync_anim_tick = 0
        # 【顶栏开奖信息跑马灯】完整文本过长时循环滚动，保证显示完全
        self._draw_marquee_timer = QTimer(self)
        self._draw_marquee_timer.setInterval(150)
        self._draw_marquee_timer.timeout.connect(self._step_draw_marquee)
        self._draw_marquee_text = ""
        self._draw_marquee_pos = 0
        self._active_workers = []
        self._analytics_req_id = 0
        self._bt_req_id = 0
        self._last_saved_odds = self.get_current_odds()

        # 四区监控状态
        self._zone_cards = {}
        self._zone_data_cache = None
        self._zone_filtered_timeline = []
        self._zone_page = 0
        self._zone_page_size = 50

        # 旧版 7x7 状态
        self.current_recommended_codes = []
        self.last_opt_results = []
        self._has_auto_optimized = False
        self._diag_zone_data = None
        self._diag_filtered_tl = []
        self._current_diag_rec = None
        self._last_ambush_res = None
        self._ambush_opt_list = []
        self._last_bt_res = None
        self._opt_worker = None
        self._monthly_rows_cache = []

        self._page_widgets = {}   # 属性名 -> widget
        self._home_widget = None
        self._init_focus_bus()   # 初始化全局焦点模型联动
        self._install_mobile_guard()

        self.apply_theme()
        self.init_ui()
        if IS_MOBILE:
            # 【v10】手机端把「数据加载 + 13 页全量渲染」延后到窗口显示之后：
            # 启动先出界面，再灌数据，避免长时间白屏与 ANR。
            QTimer.singleShot(300, self._deferred_startup)
        else:
            self.auto_scan_local_first()

        self.poll_timer = QTimer(self)
        self.poll_timer.timeout.connect(self.check_auto_sync_schedule)
        self.poll_timer.start(30000)

    def _deferred_startup(self):
        """手机端延后启动：数据加载 + 全量渲染（异常不外泄，避免启动崩溃）。"""
        try:
            self.auto_scan_local_first()
        except Exception as exc:
            print(f"[startup] deferred: {exc}", flush=True)

    def _install_mobile_guard(self):
        """手机端兜底：任何未捕获异常只记录、不让 App 直接退出。"""
        if not IS_MOBILE or getattr(self, "_guard_installed", False):
            return
        self._guard_installed = True
        try:
            import faulthandler
            os.makedirs(get_app_dir(), exist_ok=True)
            _fh = open(os.path.join(get_app_dir(), "lq_crash.log"), "a", encoding="utf-8")
            faulthandler.enable(_fh)
        except Exception:
            pass

        def _hook(exc_type, exc, tb):
            try:
                import traceback
                msg = "".join(traceback.format_exception(exc_type, exc, tb))[-800:]
                print("[LQ-GUARD] " + msg, flush=True)
                try:
                    os.makedirs(get_app_dir(), exist_ok=True)
                    with open(os.path.join(get_app_dir(), "lq_runtime_error.log"),
                              "a", encoding="utf-8") as f:
                        f.write(msg + "\n")
                except Exception:
                    pass
                lbl = getattr(self, "lbl_status", None)
                if lbl is not None:
                    lbl.setText("● 运行异常已拦截：" + str(exc)[:40])
            except Exception:
                pass

        sys.excepthook = _hook

    # ---------- 数据同步：统一入口 ----------
    def _set_unified_df(self, df):
        """同一份数据同时写入两版数据属性，保证各模块共用。"""
        self.raw_full_df = df
        self.raw_df = df
        try:
            # 手机首页概览卡的数据期数 / 最新期号随数据同步刷新
            self._refresh_overview()
        except Exception:
            pass

    def refresh_latest_draw_banner(self):
        """顶栏「区域1」：显示最近一期的开奖日期、期号、平码(含生肖)、特码(含生肖)。"""
        lbl = getattr(self, "lbl_latest_draw", None)
        if lbl is None:
            return
        # 无数据先停跑马灯，避免残留定时器空转
        try:
            self._draw_marquee_timer.stop()
        except Exception:
            pass
        df = getattr(self, "raw_full_df", None)
        if df is None or getattr(df, "empty", True):
            lbl.setText("📡 最近开奖：等待数据同步…")
            lbl.setToolTip("")
            lbl.setStyleSheet(
                "color:%s;font-size:12px;padding:10px 12px;background:%s;"
                "border:1px solid %s;border-radius:14px;"
                % (M_TXT2, M_CARD, M_LINE))
            return
        try:
            r = df.iloc[0]  # get_records 按期数倒序，首行为最新一期
            def _gv(*keys):
                for k in keys:
                    if k in df.columns:
                        v = r.get(k)
                        if v is not None and not (isinstance(v, float) and np.isnan(v)):
                            return v
                return ""
            period_raw = str(_gv("期数显示", "期数") or "").strip()
            _pm = re.search(r"\d+", period_raw)
            period_txt = f"{_pm.group(0)}期" if _pm else (period_raw or "--期")
            date_v = str(_gv("开奖时间", "开奖日期") or "").strip()[:10] or "----"
            ping_parts = []
            for i, cn in enumerate(["一", "二", "三", "四", "五", "六"], start=1):
                num = _gv(f"平{cn}", f"平{i}")
                zo = _gv(f"平{cn}肖", f"平{i}肖", f"平{cn}生肖")
                try:
                    num_s = f"{int(num):02d}" if num not in ("", None) else "--"
                except Exception:
                    num_s = str(num) or "--"
                zo_s = str(zo).strip() if zo not in ("", None) else ""
                ping_parts.append(f"{num_s}（{zo_s}）" if zo_s else num_s)
            sp = _gv("特码")
            try:
                sp_s = f"{int(sp):02d}" if sp not in ("", None) else "--"
            except Exception:
                sp_s = str(sp) or "--"
            sp_zo = _gv("特码生肖", "特码肖")
            sp_zo_s = str(sp_zo).strip() if sp_zo not in ("", None) else ""
            sp_txt = f"{sp_s}（{sp_zo_s}）" if sp_zo_s else sp_s
            # 【2026-12-18 需求】静态黄字整条显示，格式：
            # 351期-2026-12-17；平码： 13（马）-05（虎）…；特码：42（牛）
            full_text = (
                f"📡 {period_txt}-{date_v}；平码： {'-'.join(ping_parts)}；特码：{sp_txt}"
            )
            lbl.setText(full_text)
            lbl.setToolTip(full_text)
            # 保存完整文本并统一排布/自适应字号，避免窗口缩放后尾部被截断
            self._latest_draw_full_text = full_text
            self._fit_latest_draw_font()
        except Exception:
            lbl.setText("📡 最近开奖：数据解析中…")
            lbl.setToolTip("")

    def _short_draw_text(self, full):
        """从完整开奖信息中提取手机端一行摘要：期号 · 日期 · 特码。"""
        try:
            m = re.search(r"(\d+期)-(\d{4}-\d{2}-\d{2})", full)
            period = m.group(1) if m else "最新期"
            day = m.group(2)[5:] if m else ""
            sp = re.search(r"特码[：:]\s*(\d{2}(?:（[^）]*）)?)", full)
            sp_txt = sp.group(1) if sp else "--"
            return f"{period} · {day} · 特码 {sp_txt} ···"
        except Exception:
            return full

    def _toggle_draw_expand(self):
        """点击开奖摘要在「一行简版 / 完整平码」之间切换。"""
        if not IS_MOBILE:
            return
        self._draw_expanded = not getattr(self, "_draw_expanded", False)
        self._fit_latest_draw_font()
        try:
            cur = self.stack.currentWidget()
            if isinstance(cur, MobilePageScrollArea):
                cur.reflow()
        except Exception:
            pass

    def eventFilter(self, obj, event):
        """手机端开奖摘要支持单击展开，桌面端完全不介入。"""
        if (IS_MOBILE and obj is getattr(self, "lbl_latest_draw", None)
                and event.type() == QEvent.Type.MouseButtonPress):
            self._toggle_draw_expand()
            return True
        return super().eventFilter(obj, event)

    def _fit_latest_draw_font(self):
        """整条开奖信息居中显示，并按信息条实际宽度自适应字号，保证尾部不被截断。"""
        lbl = getattr(self, "lbl_latest_draw", None)
        if lbl is None:
            return
        full = getattr(self, "_latest_draw_full_text", "") or lbl.text()
        if not full or "最近开奖" in full:
            return
        if IS_MOBILE:
            # 手机竖屏：完整显示（自动折行），不做任何省略 —— 信息必须原汁原味
            lbl.setAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
            lbl.setWordWrap(True)
            lbl.setText(_clean_text(full))
            try:
                lbl.setMinimumHeight(0)
                lbl.setMaximumHeight(QWIDGETSIZE_MAX)
            except Exception:
                pass
            return
        lbl.setWordWrap(False)
        lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        # 上限 10px、最低 5px。注意：全局 QSS 有 QWidget{font-size:13px}，
        # 若本控件样式表不写 font-size，会被全局 13px 覆盖，导致尾部截断。
        px = 10
        try:
            avail = max(180, lbl.width() - 24)
            f = QFont(lbl.font())
            while px > 5:
                f.setPixelSize(px)
                if QFontMetrics(f).horizontalAdvance(full) <= avail:
                    break
                px -= 1
        except Exception:
            px = 8
        try:
            f.setPixelSize(px)
            lbl.setFont(f)
        except Exception:
            pass
        # 必须把算出的字号写回本控件样式表，优先级高于全局 QWidget 的 13px
        lbl.setStyleSheet(
            f"color:#FBBF24;font-size:{px}px;padding:3px 6px;"
            "background:#131C2A;border:1px solid #2A364A;border-radius:6px;"
        )

    def _fit_rec_summary_height(self):
        """红框汇总信息条：按当前宽度换行后的自然高度向下拉伸 1/3，消除文字拥挤。"""
        lbl = getattr(self, "lbl_rec_summary", None)
        if lbl is None:
            return
        try:
            w = lbl.width()
            if w <= 0:
                return
            natural = lbl.heightForWidth(w)
            if natural <= 0:
                natural = lbl.sizeHint().height()
            # 基于自然换行高度拉伸，而非当前高度，避免重复调用时层层累加
            if IS_MOBILE:
                lbl.setWordWrap(True)
                lbl.setMinimumHeight(0)
                lbl.setMaximumHeight(QWIDGETSIZE_MAX)
                return
            h = int(natural * 4.0 / 3.0)
            lbl.setMinimumHeight(h)
        except Exception:
            pass

    def resizeEvent(self, event):
        """窗口缩放后重新测算信息条字号，避免特码后的生肖被裁掉。"""
        super().resizeEvent(event)
        try:
            QTimer.singleShot(0, self._fit_latest_draw_font)
            QTimer.singleShot(0, self._fit_rec_summary_height)
        except Exception:
            pass

    def showEvent(self, event):
        """首次显示时布局才最终确定，再按真实宽度重排一次。"""
        super().showEvent(event)
        try:
            QTimer.singleShot(0, self._fit_latest_draw_font)
            QTimer.singleShot(0, self._fit_rec_summary_height)
        except Exception:
            pass

    def _render_draw_marquee_frame(self):
        """渲染跑马灯当前一帧：按标签可视宽度截取窗口，超出部分循环滚动。"""
        lbl = getattr(self, "lbl_latest_draw", None)
        full = getattr(self, "_draw_marquee_text", "")
        if lbl is None or not full:
            return
        pos = getattr(self, "_draw_marquee_pos", 0)
        # 可视字符数：标签宽度 / 单字宽（含 padding 余量），至少留 8 字符
        try:
            fm = QFontMetrics(lbl.font())
            char_w = max(1, fm.horizontalAdvance("字"))
            avail_px = max(120, lbl.width() - 24)
            win = max(8, avail_px // char_w)
        except Exception:
            win = 32
        n = len(full)
        if win >= n:
            # 标签足够宽，一次显示完整，无需滚动
            lbl.setText(full)
            try:
                self._draw_marquee_timer.stop()
            except Exception:
                pass
            return
        # 文本尾部拼接分隔符，形成首尾相接的循环带
        band = full + "     "
        m = len(band)
        start = pos % m
        doubled = band + band
        lbl.setText(doubled[start:start + win])

    def _step_draw_marquee(self):
        """跑马灯定时器回调：位置前移一格并重绘一帧。"""
        full = getattr(self, "_draw_marquee_text", "")
        if not full:
            try:
                self._draw_marquee_timer.stop()
            except Exception:
                pass
            return
        self._draw_marquee_pos = getattr(self, "_draw_marquee_pos", 0) + 1
        self._render_draw_marquee_frame()

    def refresh_all_pages(self):
        """统一刷新：一次触发两版所有页面渲染。"""
        df = self.raw_full_df
        # 【区域1】顶栏最近开奖信息随数据同步刷新
        try:
            self.refresh_latest_draw_banner()
        except Exception:
            pass
        if df is None or df.empty:
            try:
                self.clear_all_tables_safely()
            except Exception:
                pass
            try:
                self.render_live_battle_board()
            except Exception:
                pass
            if IS_MOBILE:
                QTimer.singleShot(0, self._reflow_current_mobile_page)
            return
        try:
            self.on_filter_changed()
        except Exception:
            pass
        try:
            self.render_raw_data_table()
        except Exception:
            pass
        try:
            self.refresh_all_views()
        except Exception:
            pass
        try:
            self.render_zone_analytics()
        except Exception:
            pass
        try:
            self.render_ambush_tab()
        except Exception:
            pass
        try:
            self.render_diagonal_zone_analytics()
        except Exception:
            pass
        try:
            self.render_monthly_backtest()
        except Exception:
            pass
        try:
            self.render_pool_and_repeat_stats()
        except Exception:
            pass
        try:
            self.render_unified_omission_table()
        except Exception:
            pass
        try:
            self.auto_verify_live_bets()
        except Exception:
            pass
        try:
            self.render_live_battle_board()
        except Exception:
            pass
        try:
            self.trigger_background_analytics()
        except Exception:
            pass
        if IS_MOBILE:
            QTimer.singleShot(0, self._mobile_rebuild_all_cards)

    def on_full_data_received(self, df):
        """新版数据到达钩子：统一同步两版数据并刷新全部页面。"""
        if df is None or df.empty:
            self._set_unified_df(pd.DataFrame())
            self.refresh_all_pages()
            if IS_MOBILE:
                QTimer.singleShot(0, self._mobile_rebuild_all_cards)
            return
        self._set_unified_df(df)
        try:
            self.lbl_pred_line1.setText("点击下方按钮生成预测方案")
            self.lbl_pred_line2.setText("覆盖码数与单期理论命中概率将在此实时展示")
            self.lbl_pred_line2.setStyleSheet(
                "font-size: 13px; color: #94A3B8; border: none; background: transparent;")
        except Exception:
            pass
        self.refresh_all_pages()
        if len(df) >= 5:
            try:
                self.execute_advanced_backtest()
            except Exception:
                pass
        if IS_MOBILE:
            # 数据刷新后各 render_* 会重建表格布局，需在下一拍重新给所有页装卡片镜像
            QTimer.singleShot(0, self._mobile_rebuild_all_cards)
            QTimer.singleShot(400, self._mobile_rebuild_all_cards)

    def _mobile_rebuild_all_cards(self):
        """数据刷新后：给「已访问过」的页面补装丢失的卡片镜像并同步数据。

        未访问过的页面不处理（它们会在首次进入时懒重排），避免一次性重建 31 张表。
        """
        if not IS_MOBILE:
            return
        try:
            for idx in range(self.stack.count()):
                pg = self.stack.widget(idx)
                if not isinstance(pg, MobilePageScrollArea):
                    continue
                inner = pg.widget()
                if inner is None or inner.property("_lq_native"):
                    continue
                if not int(inner.property("_lq_pass") or 0):
                    continue
                if pg.is_busy(2.0):
                    continue
                try:
                    MobileRelayout.mirror_tables(inner)
                    MobileRelayout.sync_cards(inner)
                except Exception:
                    pass
        except Exception:
            pass

    def auto_scan_local_first(self):
        """统一启动扫描：本地HTML -> 数据库 -> 统一刷新。"""
        src = self.get_source_code()
        base_dir = get_app_dir()
        for fpath in [
            os.path.join(base_dir, f"{src}.html"),
            os.path.join(base_dir, "playwright_dump.html"),
            os.path.join(os.getcwd(), f"{src}.html"),
            os.path.join(os.getcwd(), "playwright_dump.html"),
        ]:
            if os.path.exists(fpath):
                try:
                    with open(fpath, "r", encoding="utf-8", errors="ignore") as f:
                        recs = RealHtmlParser.parse_html_source(f.read(), src, "2026")
                    if recs:
                        LottoDatabase.save_records(recs)
                        break
                except Exception:
                    pass
        df = LottoDatabase.get_records(src)
        if not df.empty:
            self._set_unified_df(df)
            self.on_full_data_received(df)
            self.lbl_status.setText(
                f"● 数据加载成功：共 {len(df)} 期 (最新: 第 {df.iloc[0]['期数']} 期)")
        else:
            self._set_unified_df(pd.DataFrame())
            self.refresh_all_pages()
            self.lbl_status.setText("● 本地暂无数据，请点击「同步官网数据」自动获取。")

    # ---------- 统一导航 UI ----------
    def init_ui(self):
        # 【移动端】桌面布局（顶栏 + 232px 固定侧栏）在手机上会把内容压成一条，
        # 因此这里整体切换到竖屏专用布局；业务逻辑与页面构建函数完全共用。
        if IS_MOBILE:
            self._init_ui_mobile()
            return
        root = QWidget()
        self.setCentralWidget(root)
        outer = QVBoxLayout(root)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(0)

        # ===== 顶部品牌栏 =====
        topbar = QFrame()
        topbar.setObjectName("UniTopBar")
        top_h = QHBoxLayout(topbar)
        # 压缩顶栏左右边距与控件间距，把更多横向空间让给开奖信息条
        top_h.setContentsMargins(10, 8, 10, 8)
        top_h.setSpacing(8)

        brand = QLabel("⚡ LOTTOQUANT")
        brand.setObjectName("UniBrand")
        top_h.addWidget(brand)
        ver = QLabel("一体化量化终端")
        ver.setObjectName("UniSubBrand")
        top_h.addWidget(ver)
        top_h.addSpacing(10)

        top_h.addWidget(QLabel("彩种:"))
        self.cb_source = QComboBox()
        self.cb_source.addItems(["澳门彩 (am)", "香港彩 (hk)"])
        self.cb_source.setFixedWidth(120)
        self.cb_source.currentIndexChanged.connect(self.on_source_changed)
        top_h.addWidget(self.cb_source)

        top_h.addWidget(QLabel("1:"))
        self.edit_global_odds = QLineEdit(
            format_odds_int(LottoDatabase.get_config("global_odds", "47")))
        self.edit_global_odds.setValidator(QIntValidator(1, 99))
        self.edit_global_odds.setFixedWidth(46)
        self.edit_global_odds.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.edit_global_odds.setObjectName("UniOdds")
        self.edit_global_odds.editingFinished.connect(self.on_odds_changed)
        top_h.addWidget(self.edit_global_odds)
        # 旧版 get_odds 依赖同名控件
        self.edit_odds = self.edit_global_odds

        # ===== 【区域1】最近一期开奖信息条：日期/期号/平码(含生肖)/特码(含生肖) =====
        self.lbl_latest_draw = QLabel("📡 最近开奖：加载中…")
        self.lbl_latest_draw.setObjectName("UniLatestDraw")
        self.lbl_latest_draw.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        # 信息条独占剩余宽度并向右延伸到同步按钮前，保证整条开奖信息完整显示
        self.lbl_latest_draw.setMinimumWidth(460)
        self.lbl_latest_draw.setStyleSheet(
            "color:#E2E8F0;font-size:12px;padding:5px 8px;"
            "background:#131C2B;border:1px solid #2A3A52;border-radius:7px;"
        )
        top_h.addWidget(self.lbl_latest_draw, 1)

        # 【勾稽归位】策略档案/动态码数是 7×7 大集群模块专用控件，
        # 已从全局顶栏移到「7×7 空间盘面与集群」页内；此处仅创建控件实例，
        # 保留 self.cb_profile / self.cb_k_mode 引用与 refresh_all_pages 联动不变。
        self.cb_profile = QComboBox()
        self.cb_profile.addItems(list(Grid7x7ClusterEngine.STRATEGY_PROFILES.keys()))
        self.cb_profile.currentIndexChanged.connect(self.refresh_all_pages)
        self.cb_k_mode = QComboBox()
        self.cb_k_mode.addItems([
            "智能动态码数(20~25码)", "固定20码(高赔率强攻)", "固定21码(黄金盈亏比)",
            "固定22码(均衡集群)", "固定23码(中轴覆盖)", "固定24码(宽网稳健)",
            "固定25码(最高命中率)"
        ])
        self.cb_k_mode.currentIndexChanged.connect(self.refresh_all_pages)

        # 【2026-12-18 修正】去掉信息条后的 addStretch——它与信息条的 stretch=1 平分空间，
        # 导致跑马灯只占半行；移除后信息条独占整行剩余宽度，向右延伸到同步按钮前。
        self.btn_sync = QPushButton("🔄 联网同步")
        self.btn_sync.setObjectName("btn_action")
        self.btn_sync.clicked.connect(self.trigger_network_sync)
        top_h.addWidget(self.btn_sync)
        self.btn_import = QPushButton("📁 导入")
        self.btn_import.setObjectName("btn_secondary")
        self.btn_import.clicked.connect(self.import_file_or_db)
        top_h.addWidget(self.btn_import)
        self.btn_home = QPushButton("🏠 返回首页")
        self.btn_home.setObjectName("btn_home")
        self.btn_home.clicked.connect(self.goto_home)
        top_h.addWidget(self.btn_home)
        outer.addWidget(topbar)

        # ===== 主体：左侧分类导航 + 右侧页面栈 =====
        body = QHBoxLayout()
        body.setContentsMargins(0, 0, 0, 0)
        body.setSpacing(0)

        nav = QFrame()
        nav.setObjectName("UniNav")
        nav.setFixedWidth(232)
        nav_v = QVBoxLayout(nav)
        nav_v.setContentsMargins(12, 14, 12, 14)
        nav_v.setSpacing(8)

        nav_title = QLabel("功能模块")
        nav_title.setObjectName("UniNavTitle")
        nav_v.addWidget(nav_title)

        self.nav_buttons = {}
        # 首页按钮
        home_btn = QPushButton("🏠  首页总览")
        home_btn.setObjectName("navbtn_home")
        home_btn.clicked.connect(self.goto_home)
        nav_v.addWidget(home_btn)
        self.nav_buttons["__home__"] = home_btn

        # 分类模块按钮
        for cat, cat_icon, cat_name, cat_color in self.CATEGORY_META:
            cat_lbl = QLabel(f"{cat_icon}  {cat_name}")
            cat_lbl.setObjectName("UniNavCat")
            cat_lbl.setStyleSheet(f"color: {cat_color};")
            nav_v.addWidget(cat_lbl)
            for attr, icon, title, subtitle, color, c in self.PAGE_REGISTRY:
                if c != cat:
                    continue
                b = QPushButton(f"{icon}  {title}")
                b.setObjectName("navbtn")
                b.clicked.connect(lambda checked=False, a=attr: self.goto_page(a))
                nav_v.addWidget(b)
                self.nav_buttons[attr] = b
        nav_v.addStretch()
        body.addWidget(nav)

        # 页面容器 QStackedWidget
        self.stack = QStackedWidget()
        self.stack.setObjectName("UniStack")

        # 首页
        self._home_widget = self._build_home_page()
        self.stack.addWidget(self._home_widget)
        self._page_index = {"__home__": 0}

        # 兼容旧方法：self.tabs 提供 addTab / indexOf / setCurrentWidget / setCurrentIndex
        self.tabs = self._TabCompat(self.stack, self._page_index)

        # 构建各功能页（调用原方法，逐字保留的页面构建逻辑）
        self._build_all_pages()
        body.addWidget(self.stack, 1)
        outer.addLayout(body, 1)

        # ===== 底部状态栏 =====
        self.lbl_status = QLabel("● 系统就绪")
        self.lbl_status.setObjectName("UniStatus")
        self.statusBar().setStyleSheet(
            "background-color:#0F1622;border-top:1px solid #232E42;color:#94A3B8;")
        self.statusBar().addWidget(self.lbl_status, 1)

        for btn in self.findChildren(QPushButton):
            btn.setCursor(Qt.CursorShape.PointingHandCursor)
        self.goto_home()

    # ============ 手机竖屏专用布局（业务逻辑完全复用桌面版）============
    def _ensure_legacy_top_controls(self):
        """桌面顶栏里的隐藏控件：策略档案/动态码数，7×7 页与其他刷新逻辑仍引用。"""
        if not hasattr(self, "cb_profile"):
            self.cb_profile = QComboBox()
            self.cb_profile.addItems(list(Grid7x7ClusterEngine.STRATEGY_PROFILES.keys()))
            self.cb_profile.currentIndexChanged.connect(self.refresh_all_pages)
        if not hasattr(self, "cb_k_mode"):
            self.cb_k_mode = QComboBox()
            self.cb_k_mode.addItems([
                "智能动态码数(20~25码)", "固定20码(高赔率强攻)", "固定21码(黄金盈亏比)",
                "固定22码(均衡集群)", "固定23码(中轴覆盖)", "固定24码(宽网稳健)",
                "固定25码(最高命中率)"
            ])
            self.cb_k_mode.currentIndexChanged.connect(self.refresh_all_pages)

    def _init_ui_mobile(self):
        """手机竖屏：极简双行顶栏 + 页面标题栏 + 底部导航抽屉。"""
        root = QWidget()
        root.setObjectName("MobileRoot")
        self.setCentralWidget(root)
        outer = QVBoxLayout(root)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(0)

        # ---------- 顶栏：品牌行（图标+标题+副标题+同步圆钮+菜单）----------
        top = QFrame()
        top.setObjectName("MobileTop")
        tv = QVBoxLayout(top)
        tv.setContentsMargins(14, 10, 12, 8)
        tv.setSpacing(8)

        brand_row = QHBoxLayout()
        brand_row.setSpacing(6)
        logo = MobileIcon("bolt", M_AMBER, 20)
        brand_row.addWidget(logo, 0, Qt.AlignmentFlag.AlignVCenter)
        brand = QLabel("LottoQuant")
        brand.setObjectName("UniBrand")
        brand_row.addWidget(brand, 0, Qt.AlignmentFlag.AlignVCenter)
        sub = QLabel("每日 21:32~21:45 自动同步")
        sub.setObjectName("UniSubBrand")
        sub.setWordWrap(True)
        brand_row.addWidget(sub, 1, Qt.AlignmentFlag.AlignVCenter)

        # 同步：绿色圆形图标钮（文字改由图标承担，避免安卓缺字形）
        self.btn_sync = QPushButton()
        self.btn_sync.setObjectName("mobile_sync")
        self.btn_sync.setFixedSize(38, 38)
        self.btn_sync.setToolTip("联网同步开奖数据")
        self.btn_sync.clicked.connect(self.trigger_network_sync)
        self._sync_icon = MobileIcon("refresh", "#FFFFFF", 18)
        _sync_lay = QHBoxLayout(self.btn_sync)
        _sync_lay.setContentsMargins(0, 0, 0, 0)
        _sync_lay.addWidget(self._sync_icon, 0, Qt.AlignmentFlag.AlignCenter)
        brand_row.addWidget(self.btn_sync, 0, Qt.AlignmentFlag.AlignVCenter)

        self.btn_menu = QPushButton()
        self.btn_menu.setObjectName("mobile_menu")
        self.btn_menu.setFixedSize(32, 32)
        self.btn_menu.setToolTip("更多")
        _menu_icon = MobileIcon("dots", M_TXT2, 18)
        _menu_lay = QHBoxLayout(self.btn_menu)
        _menu_lay.setContentsMargins(0, 0, 0, 0)
        _menu_lay.addWidget(_menu_icon, 0, Qt.AlignmentFlag.AlignCenter)
        self.btn_menu.clicked.connect(self._open_mobile_menu)
        brand_row.addWidget(self.btn_menu, 0, Qt.AlignmentFlag.AlignVCenter)
        tv.addLayout(brand_row)

        # ---------- 开奖信息卡（点击展开/收起全文，文字永不省略）----------
        self.lbl_latest_draw = QLabel("最近开奖：加载中…")
        self.lbl_latest_draw.setObjectName("UniLatestDraw")
        self.lbl_latest_draw.setWordWrap(True)
        self.lbl_latest_draw.setSizePolicy(
            QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        self.lbl_latest_draw.setCursor(Qt.CursorShape.PointingHandCursor)
        self.lbl_latest_draw.installEventFilter(self)
        tv.addWidget(self.lbl_latest_draw)

        # ---------- 控件行：彩种 / 玩法 / 赔率 / 导入（参考图版式，默认展开）----------
        ctrl = QHBoxLayout()
        ctrl.setSpacing(8)
        self.cb_source = QComboBox()
        self.cb_source.addItems(["澳门彩", "香港彩"])
        self.cb_source.setMinimumWidth(0)
        self.cb_source.setObjectName("MobileSource")
        self.cb_source.currentIndexChanged.connect(self.on_source_changed)
        ctrl.addWidget(self.cb_source, 1)

        play_lbl = QLabel("特码")
        play_lbl.setObjectName("MobilePlayBox")
        play_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        ctrl.addWidget(play_lbl, 0)

        odds_lbl = QLabel("1:")
        odds_lbl.setObjectName("MobileCtrlLabel")
        ctrl.addWidget(odds_lbl, 0)

        self.edit_global_odds = QLineEdit(
            format_odds_int(LottoDatabase.get_config("global_odds", "47")))
        self.edit_global_odds.setValidator(QIntValidator(1, 99))
        self.edit_global_odds.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.edit_global_odds.setObjectName("UniOdds")
        self.edit_global_odds.setFixedWidth(54)
        self.edit_global_odds.editingFinished.connect(self.on_odds_changed)
        self.edit_odds = self.edit_global_odds
        ctrl.addWidget(self.edit_global_odds, 0)

        self.btn_import = QPushButton("导入")
        self.btn_import.setObjectName("btn_secondary")
        self.btn_import.setMinimumWidth(0)
        self.btn_import.setToolTip("导入本地数据文件")
        self.btn_import.clicked.connect(self.import_file_or_db)
        ctrl.addWidget(self.btn_import, 0)

        self.lbl_status = QLabel("● 系统就绪")
        self.lbl_status.setObjectName("UniStatus")
        self.lbl_status.setWordWrap(True)

        # 彩种/赔率/导入/状态 可通过右上角菜单或页面标题栏「设置」收起
        self._top_ctrl_box = QWidget()
        self._top_ctrl_box.setObjectName("TopCtrlBox")
        _cw = QVBoxLayout(self._top_ctrl_box)
        _cw.setContentsMargins(0, 0, 0, 0)
        _cw.setSpacing(6)
        _cw.addLayout(ctrl)
        _cw.addWidget(self.lbl_status)
        self._top_ctrl_box.setVisible(True)
        tv.addWidget(self._top_ctrl_box)
        outer.addWidget(top)

        # ---------- 页面标题栏：仅非首页显示（首页由顶栏 + 概览卡承担）----------
        page_bar = QFrame()
        page_bar.setObjectName("MobilePageBar")
        self._page_bar = page_bar
        pb = QHBoxLayout(page_bar)
        pb.setContentsMargins(16, 8, 12, 4)
        pb.setSpacing(8)
        title_box = QVBoxLayout()
        title_box.setSpacing(1)
        self.lbl_page_title = QLabel("总览")
        self.lbl_page_title.setObjectName("MobilePageTitle")
        self.lbl_page_sub = QLabel("全部功能与核心指标")
        self.lbl_page_sub.setObjectName("MobilePageSub")
        self.lbl_page_sub.setWordWrap(True)
        title_box.addWidget(self.lbl_page_title)
        title_box.addWidget(self.lbl_page_sub)
        pb.addLayout(title_box, 1)

        self.btn_top_toggle = QPushButton("设置")
        self.btn_top_toggle.setObjectName("btn_secondary")
        self.btn_top_toggle.setFixedHeight(32)
        self.btn_top_toggle.setToolTip("展开/收起彩种、赔率、导入与状态")
        self.btn_top_toggle.clicked.connect(self._toggle_top_ctrl)
        pb.addWidget(self.btn_top_toggle, 0, Qt.AlignmentFlag.AlignVCenter)
        page_bar.setVisible(False)
        outer.addWidget(page_bar)

        # ---------- 页面栈：全宽显示 ----------
        self.stack = QStackedWidget()
        self.stack.setObjectName("UniStack")
        self._home_widget = self._build_home_page()
        self.stack.addWidget(self._home_widget)
        self._page_index = {"__home__": 0}
        self.tabs = self._TabCompat(self.stack, self._page_index)
        self._build_all_pages()

        # 所有页面套上「仅纵向滚动」容器。
        # 【v8 懒加载】重排与卡片镜像改为「首次进入该页」时才执行：
        # 启动不再一次性重排 13 个页面 / 31 张表，这是手机端启动慢、内存暴涨、滑动闪退的主因。
        for idx in range(self.stack.count()):
            page = self.stack.widget(idx)
            if isinstance(page, MobilePageScrollArea):
                continue
            try:
                if page.layout() is not None:
                    page.layout().setContentsMargins(12, 12, 12, 40)
                    page.layout().setSpacing(10)
            except Exception:
                pass
            try:
                pal = page.palette()
                pal.setColor(page.backgroundRole(), QColor(M_BG))
                page.setPalette(pal)
                page.setAutoFillBackground(True)
            except Exception:
                pass
            wrapper = MobilePageScrollArea(page)
            self.stack.removeWidget(page)
            self.stack.insertWidget(idx, wrapper)
        outer.addWidget(self.stack, 1)

        # ---------- 底部导航：固定的 5 大模块 + 首页，等宽铺满，绝不拖动 ----------
        try:
            self.statusBar().hide()  # 状态已移到顶栏
        except Exception:
            pass

        nav = QFrame()
        nav.setObjectName("MobileBottomNav")
        nav.setFixedHeight(72)
        nl = QHBoxLayout(nav)
        nl.setContentsMargins(6, 7, 6, 7)
        nl.setSpacing(4)

        self.nav_buttons = {}
        self._mobile_nav_buttons = self.nav_buttons
        # 固定 6 格：首页 + 5 大逻辑模块（数据/分析/策略/回测/实战），图标 + 文字
        nav_defs = [("__home__", "首页", CAT_ICON_KIND.get("__home__", "home"))]
        for cat, icon, cat_name, _color in self.CATEGORY_META:
            nav_defs.append((f"__cat_{cat}__", self.CAT_SHORT.get(cat, cat_name[:2]),
                             CAT_ICON_KIND.get(cat, "dot")))
        for key, label, kind in nav_defs:
            b = QPushButton()
            b.setObjectName("mobile_tab")
            b.setToolTip(label)
            b.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Fixed)
            b.setFixedHeight(58)
            b.setCursor(Qt.CursorShape.PointingHandCursor)
            bl = QVBoxLayout(b)
            bl.setContentsMargins(0, 7, 0, 5)
            bl.setSpacing(3)
            ic = MobileIcon(kind, M_TXT3, 22)
            lb = QLabel(label)
            lb.setObjectName("mobile_tab_label")
            lb.setAlignment(Qt.AlignmentFlag.AlignCenter)
            lb.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
            bl.addWidget(ic, 0, Qt.AlignmentFlag.AlignHCenter)
            bl.addWidget(lb, 0, Qt.AlignmentFlag.AlignHCenter)
            b._lq_icon = ic
            b._lq_label = lb
            b.clicked.connect(lambda checked=False, a=key: self._safe_mobile_tab(a))
            nl.addWidget(b)
            self.nav_buttons[key] = b
        outer.addWidget(nav)

        # 预建 5 个模块主页（二级页面）：列出该模块下所有功能入口
        self._module_pages = {}
        for cat, icon, cat_name, color in self.CATEGORY_META:
            mp = self._build_module_page(cat, icon, cat_name, color)
            self._module_pages[cat] = mp
            wrap = MobilePageScrollArea(mp)
            idx = self.stack.addWidget(wrap)
            self._page_index[f"__cat_{cat}__"] = idx

        self._ensure_legacy_top_controls()
        for btn in self.findChildren(QPushButton):
            btn.setCursor(Qt.CursorShape.PointingHandCursor)

        # 当前页卡片轻量同步：只比对指纹（行数/列数/首尾单元格），
        # 数据真的变了才重建卡片；不做任何结构重排，开销可忽略。
        self._mobile_sync = QTimer(self)
        self._mobile_sync.setInterval(4000)
        self._mobile_sync.timeout.connect(self._mobile_sync_tick)
        self._mobile_sync.start()

        self.goto_home()

    def _toggle_top_ctrl(self):
        """展开 / 收起顶栏的彩种、赔率、导入与状态行。"""
        try:
            box = getattr(self, "_top_ctrl_box", None)
            if box is None:
                return
            box.setVisible(not box.isVisible())
        except Exception:
            pass

    def _open_mobile_menu(self):
        """右上角「⋮」菜单：收起/展开设置栏、同步、导入、返回首页。"""
        try:
            from PySide6.QtWidgets import QMenu
            menu = QMenu(self)
            menu.setStyleSheet(
                "QMenu{background:%s;border:1px solid %s;border-radius:12px;padding:6px;}"
                "QMenu::item{color:%s;font-size:14px;padding:10px 18px;border-radius:8px;}"
                "QMenu::item:selected{background:#1B2A44;color:#FFFFFF;}"
                % (M_CARD, M_LINE, M_TXT)
            )
            box = getattr(self, "_top_ctrl_box", None)
            shown = bool(box is not None and box.isVisible())
            act_toggle = menu.addAction("收起设置栏" if shown else "展开设置栏")
            act_sync = menu.addAction("联网同步开奖数据")
            act_import = menu.addAction("导入本地数据")
            act_home = menu.addAction("返回首页")
            btn = getattr(self, "btn_menu", None)
            if btn is None:
                return
            act = menu.exec(btn.mapToGlobal(QPoint(0, btn.height())))
            if act is None:
                return
            if act is act_toggle:
                self._toggle_top_ctrl()
            elif act is act_sync:
                self.trigger_network_sync()
            elif act is act_import:
                self.import_file_or_db()
            elif act is act_home:
                self.goto_home()
        except Exception as exc:
            try:
                self.lbl_status.setText("● 菜单操作失败：" + str(exc)[:40])
            except Exception:
                pass

    def _mobile_sync_tick(self):
        if not IS_MOBILE:
            return
        try:
            cur = self.stack.currentWidget()
            if not isinstance(cur, MobilePageScrollArea):
                return
            # 【v9】用户正在滑动 / 刚点过：一律不碰布局，避免内容高度突变卡死惯性滚动
            if cur.is_busy(2.5):
                return
            inner = cur.widget()
            if inner is None:
                return
            MobileRelayout.release_inner_scrollers(inner)
            MobileRelayout.mirror_tables(inner)
            MobileRelayout.sync_cards(inner)
            self._refresh_overview()
        except Exception:
            pass

    def _ensure_mobile_page(self, wrapper, _retry=True):
        """首次进入某页时才做重排 + 装卡片镜像（最多两遍，幂等，绝不反复重建）。"""
        if not IS_MOBILE or not isinstance(wrapper, MobilePageScrollArea):
            return
        try:
            inner = wrapper.widget()
            if inner is None or inner.property("_lq_native"):
                return
            # 【v9】用户正在操作时推迟，避免滑动途中被重排打断
            if _retry and wrapper.is_busy(1.0):
                QTimer.singleShot(1200, lambda w=wrapper: self._ensure_mobile_page(w, False))
                return
            passes = int(inner.property("_lq_pass") or 0)
            if passes >= 2:
                MobileRelayout.sync_cards(inner)
                return
            inner.setProperty("_lq_pass", passes + 1)
            vw = wrapper.viewport().width() or self.width()
            MobileRelayout.apply(inner, avail=max(260, vw - 16))
        except Exception as exc:
            print(f"[mobile] ensure page: {exc}", flush=True)

    def _build_module_page(self, cat, icon, cat_name, color):
        """模块二级页面：按逻辑模块分组，列出该模块全部功能，点击进入具体页。"""
        page = QWidget()
        page.setObjectName("ModulePage")
        page.setProperty("_lq_native", True)
        # 必须自带作用域样式：模块页不走页面循环，桌面 QSS 会把它染成浅色（整片白）
        page.setStyleSheet("QWidget#ModulePage{background:%s;}" % M_BG)
        lay = QVBoxLayout(page)
        lay.setContentsMargins(12, 12, 12, 24)
        lay.setSpacing(10)

        entries = [p for p in self.PAGE_REGISTRY if p[5] == cat]

        hero = QFrame()
        hero.setObjectName("ModuleHero")
        hero.setStyleSheet(
            "QFrame#ModuleHero{background:%s;border:1px solid %s;border-radius:%dpx;}"
            % (M_CARD, M_LINE, M_RADIUS))
        hv = QVBoxLayout(hero)
        hv.setContentsMargins(16, 14, 16, 14)
        hv.setSpacing(6)
        hrow = QHBoxLayout()
        hrow.setSpacing(8)
        hrow.addWidget(MobileIcon(CAT_ICON_KIND.get(cat, "dot"), color, 20), 0,
                       Qt.AlignmentFlag.AlignVCenter)
        ht = QLabel(_clean_text(cat_name))
        ht.setStyleSheet("color:%s;font-size:19px;font-weight:900;" % color)
        ht.setWordWrap(True)
        hrow.addWidget(ht, 1)
        hv.addLayout(hrow)
        hd = QLabel(self.MODULE_DESC.get(cat, ""))
        hd.setStyleSheet("color:%s;font-size:13px;" % M_TXT2)
        hd.setWordWrap(True)
        hc = QLabel(f"共 {len(entries)} 个功能页面")
        hc.setStyleSheet("color:%s;font-size:12px;font-weight:700;" % M_TXT3)
        hv.addWidget(hd)
        hv.addWidget(hc)
        lay.addWidget(hero)

        for i, (attr, ic, title, subtitle, pg_color, _c) in enumerate(entries, 1):
            lay.addWidget(self._make_entry_row(attr, ic, title, subtitle, pg_color, index=i))
        lay.addStretch()
        return page

    MODULE_DESC = {
        "数据": "原始开奖数据同步、筛选与号码池统计",
        "分析": "多维指标、空间盘面与分区推荐引擎",
        "策略": "追号对冲、反操纵埋伏等下注模型",
        "回测": "全量算法回测、月历排行与盈亏复盘",
        "实战": "实盘下注、核对与逐期确认看板",
    }

    def _make_entry_row(self, attr, icon, title, subtitle, color, index=None):
        """手机端功能入口卡片：单层圆角描边卡 + 淡色图标块 + 标题/副标题 + 箭头。

        文字、字段全部原样显示，不做任何省略；整卡可点（按下不跳转，抬起才算点击）。
        """
        card = QFrame()
        card.setObjectName("EntryRow")
        card.setStyleSheet(
            "QFrame#EntryRow{background:%s;border:1px solid %s;border-radius:%dpx;}"
            % (M_CARD, M_LINE, M_RADIUS)
        )
        card.setSizePolicy(QSizePolicy.Policy.Expanding, QSizePolicy.Policy.Preferred)
        cl = QHBoxLayout(card)
        cl.setContentsMargins(14, 14, 12, 14)
        cl.setSpacing(12)

        clean_title = _clean_text(title)
        tile = QFrame()
        tile.setObjectName("EntryIconTile")
        tile.setFixedSize(44, 44)
        tile.setStyleSheet(
            "QFrame#EntryIconTile{background:%s;border:none;border-radius:12px;}"
            % _mix(M_CARD2, color, 0.16))
        tile.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        tl = QHBoxLayout(tile)
        tl.setContentsMargins(0, 0, 0, 0)
        tl.addWidget(MobileIcon(PAGE_ICON_KIND.get(attr, "dot"), color, 22), 0,
                     Qt.AlignmentFlag.AlignCenter)
        cl.addWidget(tile, 0, Qt.AlignmentFlag.AlignTop)

        tb = QVBoxLayout()
        tb.setContentsMargins(0, 0, 0, 0)
        tb.setSpacing(4)
        t = QLabel(clean_title)
        t.setStyleSheet("color:%s;font-size:16px;font-weight:800;" % M_TXT)
        t.setWordWrap(True)
        tb.addWidget(t)
        sub = QLabel(_clean_text(subtitle))
        sub.setStyleSheet("color:%s;font-size:13px;" % M_TXT2)
        sub.setWordWrap(True)
        tb.addWidget(sub)
        cl.addLayout(tb, 1)

        arrow = MobileIcon("chevron", M_TXT3, 18)
        cl.addWidget(arrow, 0, Qt.AlignmentFlag.AlignVCenter)

        for w in (t, sub):
            try:
                w.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
            except Exception:
                pass

        card.setCursor(Qt.CursorShape.PointingHandCursor)
        _install_tap(card, lambda a=attr: self._safe_mobile_tab(a))
        return card

    def _make_section_head(self, name, color, count):
        """模块小标题：彩色名称 + 功能数（去掉左侧色条，贴合参考图的干净版式）。"""
        w = QWidget()
        h = QHBoxLayout(w)
        h.setContentsMargins(4, 14, 4, 2)
        h.setSpacing(8)
        t = QLabel(_clean_text(name))
        t.setStyleSheet("color:%s;font-size:16px;font-weight:900;" % color)
        t.setWordWrap(True)
        c = QLabel(f"{count} 项")
        c.setStyleSheet("color:%s;font-size:12px;font-weight:700;" % M_TXT3)
        h.addWidget(t, 1)
        h.addWidget(c, 0, Qt.AlignmentFlag.AlignVCenter)
        return w

    def _make_overview_card(self):
        """首页顶部数据概览大卡（参考图：蓝色图标标题 + 三个指标块）。"""
        card = QFrame()
        card.setObjectName("OverviewCard")
        card.setStyleSheet(
            "QFrame#OverviewCard{background:%s;border:1px solid %s;border-radius:%dpx;}"
            % (M_CARD, M_LINE, M_RADIUS))
        v = QVBoxLayout(card)
        v.setContentsMargins(16, 14, 16, 16)
        v.setSpacing(10)

        head = QHBoxLayout()
        head.setSpacing(8)
        head.addWidget(MobileIcon("chart", M_BLUE_T, 20), 0, Qt.AlignmentFlag.AlignVCenter)
        t = QLabel("六合量化分析系统")
        t.setStyleSheet("color:%s;font-size:18px;font-weight:900;" % M_BLUE_T)
        t.setWordWrap(True)
        head.addWidget(t, 1)
        v.addLayout(head)
        sub = QLabel("数据 · 分析 · 策略 · 回测 · 实战")
        sub.setStyleSheet("color:%s;font-size:13px;" % M_TXT2)
        sub.setWordWrap(True)
        v.addWidget(sub)

        row = QHBoxLayout()
        row.setSpacing(10)
        self._overview_labels = {}
        for key, label in (("periods", "数据期数"), ("latest", "最新期号"),
                           ("pages", "功能页面")):
            box = QFrame()
            box.setObjectName("OverviewBox")
            box.setStyleSheet(
                "QFrame#OverviewBox{background:%s;border:1px solid %s;border-radius:12px;}"
                % (M_CARD2, M_LINE))
            bv = QVBoxLayout(box)
            bv.setContentsMargins(8, 10, 8, 10)
            bv.setSpacing(4)
            val = QLabel("—")
            val.setAlignment(Qt.AlignmentFlag.AlignCenter)
            val.setStyleSheet("color:%s;font-size:18px;font-weight:900;" % M_TXT)
            lab = QLabel(label)
            lab.setAlignment(Qt.AlignmentFlag.AlignCenter)
            lab.setStyleSheet("color:%s;font-size:12px;" % M_TXT2)
            bv.addWidget(val)
            bv.addWidget(lab)
            row.addWidget(box, 1)
            self._overview_labels[key] = val
        v.addLayout(row)
        self._refresh_overview()
        return card

    def _refresh_overview(self):
        """刷新首页概览数字（数据晚到时也能补上）。"""
        try:
            labels = getattr(self, "_overview_labels", None)
            if not labels:
                return
            periods, latest = "—", "—"
            df = getattr(self, "raw_full_df", None)
            if df is not None:
                try:
                    n = len(df)
                    if n:
                        periods = str(n)
                        latest = str(df.iloc[0]["期数"])
                except Exception:
                    pass
            pages = str(len(self.PAGE_REGISTRY))
            for key, val in (("periods", periods), ("latest", latest), ("pages", pages)):
                lab = labels.get(key)
                if lab is not None and lab.text() != val:
                    lab.setText(val)
        except Exception:
            pass

    def _safe_mobile_tab(self, attr):
        """底部标签点击加保护：任何页面异常都不允许把 App 直接带崩。"""
        try:
            if attr == "__home__":
                self.goto_home()
            elif attr.startswith("__cat_"):
                # 模块导航：进入模块二级页
                self.goto_page(attr)
            else:
                self.goto_page(attr)
        except Exception as exc:
            try:
                self.lbl_status.setText("● 页面切换失败：" + str(exc)[:40])
            except Exception:
                pass

    def _style_mobile_tab(self, btn, active=False):
        """底部导航：图标 + 文字；选中项为蓝色实心圆角块（参考图样式）。

        注意：样式必须带 ID 选择器，无选择器的样式表会被 Qt 继承给按钮内的
        图标 / 文字子控件，把它们染成一块色块。
        """
        try:
            ic = getattr(btn, "_lq_icon", None)
            lb = getattr(btn, "_lq_label", None)
            if active:
                btn.setStyleSheet(
                    "QPushButton#mobile_tab{background:%s;border:none;border-radius:12px;"
                    "padding:0;min-height:58px;}" % M_BLUE
                )
                if ic is not None:
                    ic.set_color("#FFFFFF")
                if lb is not None:
                    lb.setStyleSheet(
                        "QLabel#mobile_tab_label{color:#FFFFFF;font-size:11px;"
                        "font-weight:800;background:transparent;}")
            else:
                btn.setStyleSheet(
                    "QPushButton#mobile_tab{background:transparent;border:none;"
                    "border-radius:12px;padding:0;min-height:58px;}"
                )
                if ic is not None:
                    ic.set_color(M_TXT3)
                if lb is not None:
                    lb.setStyleSheet(
                        "QLabel#mobile_tab_label{color:%s;font-size:11px;"
                        "font-weight:700;background:transparent;}" % M_TXT3)
        except Exception:
            pass

    def _apply_mobile_table_policy(self, scope=None):
        """兼容旧调用：只同步卡片数据，不再整窗重排（整窗重排会破坏首页原生布局）。"""
        if not IS_MOBILE:
            return
        try:
            MobileRelayout.sync_cards(scope if scope is not None else self)
        except Exception:
            pass

    def _reflow_current_mobile_page(self):
        """切页后：懒重排（最多两遍）+ 同步当前页卡片数据。"""
        if not IS_MOBILE:
            return
        try:
            cur = self.stack.currentWidget()
            if not isinstance(cur, MobilePageScrollArea):
                return
            self._ensure_mobile_page(cur)
            # 第二次：后台线程 / 渲染函数晚到的控件
            QTimer.singleShot(350, lambda w=cur: self._ensure_mobile_page(w))
            # 延迟同步：表格常由后台分析线程填充，切页瞬间可能还是空的
            for delay in (900, 2500):
                QTimer.singleShot(delay, lambda w=cur: self._sync_page_cards(w))
        except Exception:
            pass

    def _sync_page_cards(self, wrapper):
        if not IS_MOBILE or not isinstance(wrapper, MobilePageScrollArea):
            return
        try:
            if wrapper.is_busy(1.5):
                return
            inner = wrapper.widget()
            if inner is not None:
                MobileRelayout.release_inner_scrollers(inner)
                MobileRelayout.mirror_tables(inner)
                MobileRelayout.sync_cards(inner)
        except Exception:
            pass

    class _TabCompat:
        """让 QStackedWidget 具备 QTabWidget 的常用接口，兼容原方法中的 self.tabs 调用。"""
        def __init__(self, stack, index_map):
            self._stack = stack
            self._map = index_map
        def _resolve(self, widget):
            """手机端页面被包进滚动容器，向上找到真正位于 stack 中的那一层。"""
            cur = widget
            try:
                while cur is not None and cur is not self._stack:
                    if self._stack.indexOf(cur) >= 0:
                        return cur
                    cur = cur.parentWidget()
            except Exception:
                return widget
            return widget
        def addTab(self, widget, name=""):
            idx = self._stack.addWidget(widget)
            return idx
        def indexOf(self, widget):
            return self._stack.indexOf(self._resolve(widget))
        def widget(self, idx):
            w = self._stack.widget(idx)
            if w is not None and isinstance(w, MobilePageScrollArea):
                return w.widget() or w
            return w
        def count(self):
            return self._stack.count()
        def setCurrentIndex(self, idx):
            self._stack.setCurrentIndex(idx)
        def setCurrentWidget(self, widget):
            self._stack.setCurrentWidget(self._resolve(widget))
        def currentIndex(self):
            return self._stack.currentIndex()

    # ============ 全局焦点模型（勾稽联动核心）============
    class _FocusBus(QObject):
        """跨页面焦点模型信号总线"""
        focusChanged = Signal(object)   # 携带模型记录 dict 或 None

    def _init_focus_bus(self):
        """初始化焦点模型总线并连接到各页面高亮槽"""
        if getattr(self, "_focus_bus", None) is not None:
            return
        self._focus_bus = self._FocusBus()
        self._focus_model = None
        self._focus_bus.focusChanged.connect(self._on_focus_changed)

    def set_focus_model(self, model):
        """全站统一设置焦点模型：任一页面选中模型时调用，驱动所有页面联动。"""
        self._init_focus_bus()
        self._focus_model = model
        try:
            self._focus_bus.focusChanged.emit(model)
        except Exception:
            pass
        if model:
            try:
                self.lbl_status.setText(
                    f"● 焦点模型【{model.get('short', '')}】已同步至全站 · {model.get('name', '')[:24]}")
            except Exception:
                pass

    def focus_model_by_name(self, name):
        """按名称从统一清单查找并设为焦点"""
        if not name:
            return
        if not getattr(self, "_model_catalog", None):
            try:
                self._model_catalog = UnifiedModelRegistry.build_catalog(self.raw_full_df)
            except Exception:
                return
        for m in self._model_catalog:
            if m["name"] == name:
                self.set_focus_model(m)
                return

    def _on_focus_changed(self, model):
        """焦点变化：同步下拉框 + 高亮各表格对应行 + 刷新联动面板"""
        if model is None:
            return
        name = model.get("name", "")
        # 1) 同步数据池算法下拉（若存在同名项）
        try:
            if hasattr(self, "cb_algo"):
                idx = self.cb_algo.findText(name)
                if idx >= 0 and self.cb_algo.currentIndex() != idx:
                    self.cb_algo.blockSignals(True)
                    self.cb_algo.setCurrentIndex(idx)
                    self.cb_algo.blockSignals(False)
        except Exception:
            pass
        # 2) 同步回测/盈利的下拉（核心算法名匹配）
        for attr in ("cb_bt_algo", "cb_pnl_algo"):
            try:
                cb = getattr(self, attr, None)
                if cb is not None:
                    idx = cb.findText(name)
                    if idx < 0:
                        # 用 short 标签尝试
                        idx = cb.findText(model.get("short", ""))
                    if idx >= 0 and cb.currentIndex() != idx:
                        cb.blockSignals(True); cb.setCurrentIndex(idx); cb.blockSignals(False)
            except Exception:
                pass
        # 3) 高亮全站遗漏表中对应行
        try:
            if hasattr(self, "tbl_unified_omission"):
                tbl = self.tbl_unified_omission
                for r in range(tbl.rowCount()):
                    it = tbl.item(r, 1)  # 列1=模型/维度（列0已改为序号）
                    if it is not None and it.text() == name:
                        tbl.blockSignals(True)
                        tbl.selectRow(r)
                        tbl.blockSignals(False)
                        break
        except Exception:
            pass
        # 4) 刷新焦点联动摘要（预测页实时展示该模型概率/遗漏）
        try:
            self._render_focus_summary(model)
        except Exception:
            pass

    def _render_focus_summary(self, model):
        """焦点模型联动：在预测卡片区显示该模型的原生号码/生肖全集（勾稽关系可视化）。
        【问题2修复】不再只显示"焦点模型覆盖N码"空壳摘要——选中任一模型即展示其真实号码。"""
        if not hasattr(self, "lbl_pred_line1") or self.raw_full_df is None or self.raw_full_df.empty:
            return
        codes = set()
        try:
            codes = set(model["_codes_fn"](self.raw_full_df) or set())
        except Exception:
            pass
        if not codes:
            return  # 无号码则不覆盖用户已生成的预测结果
        kind = self._model_display_kind(model)
        picks = []
        if kind == "zodiac":
            try:
                _, z_to_nums = self._zodiac_mapping(self.raw_full_df)
                cnt = int(self.sb_z_count.currentText().replace("肖", "")) if hasattr(self, "sb_z_count") else 6
                picks = self._codes_to_zodiacs(codes, cnt, z_to_nums)
            except Exception:
                picks = []
        try:
            self._paint_pred_card(model, codes, picks, kind, title_prefix="🎯 焦点模型：", extra_note=" | 焦点联动")
        except Exception:
            pass

    def _build_all_pages(self):
        builders = {
            "tab_raw_data": "create_raw_data_tab",
            "tab_pool": "create_pool_tab",
            "tab_num_pool": "create_data_pool_tab",
            "tab_smart_rec": "create_smart_rec_tab",
            "tab_four_zones": "create_four_zone_tab",
            "tab_dashboard": "create_dashboard_tab",
            "tab_diag_zones": "create_diagonal_zone_tab",
            "tab_plan": "create_plan_tab",
            "tab_ambush": "create_anti_manipulation_ambush_tab",
            "tab_backtest": "create_backtest_tab",
            "tab_monthly_bt": "create_monthly_backtest_tab",
            "tab_pnl": "create_pnl_tab",
            "tab_live": "create_live_battle_tab",
        }
        for attr, builder in builders.items():
            try:
                w = getattr(self, builder)()
            except Exception as exc:
                # 打印到控制台便于定位真实构建错误，避免被兜底 QLabel 静默吞掉
                import traceback
                print(f"[页面构建失败] {attr} -> {builder}: {exc}", flush=True)
                traceback.print_exc()
                w = QLabel(f"⚠ 页面「{attr}」加载异常：{exc}")
                w.setStyleSheet("color:#F87171;font-size:14px;padding:24px;")
            setattr(self, attr, w)
            self._page_widgets[attr] = w
            idx = self.stack.addWidget(w)
            self._page_index[attr] = idx
        # 页面构建完成后，建立跨页面焦点联动接线
        self._wire_focus_links()

    def _wire_focus_links(self):
        """把各页面表格选中事件接到全局焦点模型，实现跨页勾稽联动。"""
        self._init_focus_bus()
        # 表格 -> 焦点来源映射：selection 事件 -> 从指定列取模型名 -> set_focus_model
        links = [
            ("tbl_unified_omission", 1, None),     # 全站遗漏表：列0=序号，列1=模型名
            ("tbl_bt_allmodel_top3", 1, None),     # 回测Top3：第1列模型名
            ("tbl_monthly_allmodel_top3", 1, None),# 月历Top3
            ("tbl_pnl_allmodel_top3", 1, None),    # 盈利Top3
            ("tbl_rec_all", 1, None),              # 全站70模型参考表：第1列模型名
            ("tbl_allmodel_reverse_bt", 0, None),  # 反向买表：第0列
            ("tbl_algo_status", 0, "core"),        # 核心算法看板：核心算法名
        ]
        for tbl_attr, name_col, kind in links:
            tbl = getattr(self, tbl_attr, None)
            if tbl is None:
                continue
            # 【防御】若某页面构建失败被 QLabel 兜底替换，self 上残留的表格包装其 C++ 对象
            # 已被删除，此时 hasattr/属性访问会抛 RuntimeError，必须就地捕获后跳过，
            # 否则整个应用启动会被这一个悬空引用打断。
            try:
                if not hasattr(tbl, "itemSelectionChanged"):
                    continue
                tbl.itemSelectionChanged.connect(
                    lambda checked=False, t=tbl, c=name_col, k=kind: self._on_table_focus(t, c, k))
            except RuntimeError:
                try:
                    setattr(self, tbl_attr, None)
                except Exception:
                    pass
                continue
            except Exception:
                pass
        # 算法下拉变化也驱动焦点（预测页 cb_algo 覆盖全站模型）
        cb = getattr(self, "cb_algo", None)
        if cb is not None:
            try:
                cb.currentTextChanged.connect(lambda name: self.focus_model_by_name(name))
            except Exception:
                pass

    def _on_table_focus(self, tbl, name_col, kind):
        """表格选中行 -> 解析模型名 -> 设为焦点（避免回环）"""
        try:
            row = tbl.currentRow()
            if row < 0:
                return
            item = tbl.item(row, name_col)
            name = item.text() if item is not None else ""
            if not name:
                return
            if getattr(self, "_focus_setting", False):
                return
            self._focus_setting = True
            try:
                if kind == "core":
                    # 核心算法看板：用 short 标签反查
                    for m in (getattr(self, "_model_catalog", None) or []):
                        if m.get("short") == name or m.get("name") == name:
                            self.set_focus_model(m); break
                else:
                    self.focus_model_by_name(name)
            finally:
                self._focus_setting = False
        except Exception:
            pass

    def _build_home_page_mobile(self):
        """手机首页：按五大逻辑模块纵向分区，每区一串整行入口。

        全部按最终尺寸一次成型（无网格 + 无事后省略号），杜绝「先大后小」的闪动。
        """
        page = QWidget()
        page.setObjectName("UniHome")
        page.setProperty("_lq_native", True)
        lay = QVBoxLayout(page)
        lay.setContentsMargins(12, 12, 12, 24)
        lay.setSpacing(10)

        lay.addWidget(self._make_overview_card())

        for cat, _cat_icon, cat_name, cat_color in self.CATEGORY_META:
            entries = [p for p in self.PAGE_REGISTRY if p[5] == cat]
            if not entries:
                continue
            lay.addWidget(self._make_section_head(cat_name, cat_color, len(entries)))
            for i, (attr, icon, title, subtitle, color, c) in enumerate(entries, 1):
                lay.addWidget(self._make_entry_row(attr, icon, title, subtitle, color, index=i))
        lay.addStretch()
        return page

    def _build_home_page(self):
        if IS_MOBILE:
            return self._build_home_page_mobile()
        page = QWidget()
        page.setObjectName("UniHome")
        lay = QVBoxLayout(page)
        if IS_MOBILE:
            lay.setContentsMargins(8, 8, 8, 8)
            lay.setSpacing(8)
        else:
            lay.setContentsMargins(34, 26, 34, 26)
            lay.setSpacing(14)

        hero = QLabel(
            '<span style="color:#38BDF8;font-size:20px;font-weight:900;">LOTTOQUANT</span>'
            '<span style="color:#F8FAFC;font-size:12px;font-weight:800;"> 一体化量化终端</span>'
        ) if IS_MOBILE else QLabel(
            '<span style="color:#38BDF8;font-size:24px;font-weight:900;">LOTTOQUANT</span>'
            '<span style="color:#F8FAFC;font-size:15px;font-weight:800;"> 一体化量化终端</span>'
        )
        hero.setObjectName("UniHero")
        hero.setTextFormat(Qt.TextFormat.RichText)
        hero.setAlignment(Qt.AlignmentFlag.AlignCenter)
        if not IS_MOBILE:  # 手机端顶栏已有品牌，首页不再重复大标题
            lay.addWidget(hero)

        scroll = None if IS_MOBILE else QScrollArea()
        if scroll is not None:
            scroll.setWidgetResizable(True)
            scroll.setObjectName("UniHomeScroll")
            scroll.setFrameShape(QFrame.Shape.NoFrame)
            scroll.viewport().setStyleSheet("background:#0C121C;border:none;")
        inner = QWidget()
        inner.setObjectName("UniHomeInner")
        inner_lay = QVBoxLayout(inner)
        inner_lay.setContentsMargins(6, 6, 6, 6)
        inner_lay.setSpacing(12)

        # 按分类渲染卡片网格
        for cat, cat_icon, cat_name, cat_color in self.CATEGORY_META:
            sec = QFrame()
            sec.setObjectName("UniHomeSection")
            sec_lay = QVBoxLayout(sec)
            if IS_MOBILE:
                sec_lay.setContentsMargins(8, 8, 8, 10)
                sec_lay.setSpacing(7)
            else:
                sec_lay.setContentsMargins(16, 12, 16, 14)
                sec_lay.setSpacing(10)
            h = QLabel(cat_name if IS_MOBILE else f"{cat_icon}  {cat_name}")
            h.setStyleSheet(UITypography.title(f"color:{cat_color};"))
            sec_lay.addWidget(h)

            grid = QGridLayout()
            grid.setSpacing(8 if IS_MOBILE else 12)
            cols = 2 if IS_MOBILE else 3
            col = 0
            row = 0
            for attr, icon, title, subtitle, color, c in self.PAGE_REGISTRY:
                if c != cat:
                    continue
                card = self._make_module_card(attr, icon, title, subtitle, color)
                grid.addWidget(card, row, col)
                col += 1
                if col >= cols:
                    col = 0
                    row += 1
            sec_lay.addLayout(grid)
            inner_lay.addWidget(sec)
        inner_lay.addStretch()
        if scroll is not None:
            scroll.setWidget(inner)
            lay.addWidget(scroll, 1)
        else:
            lay.addWidget(inner, 1)
        return page

    def _make_module_card(self, attr, icon, title, subtitle, color):
        """卡片样式：外层圆角边框 → 内嵌浅色面板 → 左侧大图标块 + 右侧标题/副标题两行。"""
        card = QFrame()
        card.setObjectName("UniCard")
        card.setCursor(Qt.CursorShape.PointingHandCursor)
        card.setStyleSheet(f"""
            QFrame#UniCard {{
                background-color:#182233;border:1px solid transparent;border-radius:16px;
            }}
            QFrame#UniCard:hover {{ border:1px solid {color};background-color:#1D2A3E; }}
            QFrame#UniCard QFrame#UniCardPanel {{
                background-color:#0F1724;border:1px solid #243044;border-radius:11px;
            }}
            QFrame#UniCard:hover QFrame#UniCardPanel {{ background-color:#131E2E; }}
        """)
        outer = QVBoxLayout(card)
        outer.setContentsMargins(8, 8, 8, 8)
        outer.setSpacing(0)

        # 内嵌面板：横向排布（图标 + 文字）
        panel = QFrame()
        panel.setObjectName("UniCardPanel")
        pv = QHBoxLayout(panel)
        if IS_MOBILE:
            pv.setContentsMargins(8, 6, 8, 6)
            pv.setSpacing(7)
        else:
            pv.setContentsMargins(14, 12, 14, 12)
            pv.setSpacing(14)

        # 左侧：浅色圆角方块内的大图标
        ic = QLabel(icon)
        ic.setAlignment(Qt.AlignmentFlag.AlignCenter)
        ic.setFixedSize(32, 32) if IS_MOBILE else ic.setFixedSize(54, 54)
        ic.setStyleSheet(
            "background-color:#E6EDF7;border-radius:8px;font-size:17px;"
            if IS_MOBILE else
            "background-color:#E6EDF7;border-radius:11px;font-size:30px;"
        )
        pv.addWidget(ic, 0, Qt.AlignmentFlag.AlignVCenter)

        # 右侧：标题 + 副标题两行
        tv = QVBoxLayout()
        tv.setContentsMargins(0, 0, 0, 0)
        tv.setSpacing(4)
        t = QLabel(title)
        t.setStyleSheet(
            "color:#F8FAFC;font-size:11px;font-weight:800;" if IS_MOBILE
            else UITypography.title())
        t.setWordWrap(not IS_MOBILE)
        tv.addWidget(t)
        s = QLabel(subtitle)
        s.setStyleSheet(
            "color:#7C8CA3;font-size:9px;" if IS_MOBILE
            else UITypography.subtitle())
        s.setWordWrap(not IS_MOBILE)
        s.setToolTip(subtitle)
        tv.addWidget(s)
        if IS_MOBILE:
            # 两列卡片固定用省略号，避免长标题把网格最小宽度撑破屏幕
            fmt = QFontMetrics(t.font())
            sub_t = fmt.elidedText(title, Qt.TextElideMode.ElideRight, 118)
            fms = QFontMetrics(s.font())
            sub_s = fms.elidedText(subtitle, Qt.TextElideMode.ElideRight, 118)
            t.setText(sub_t)
            s.setText(sub_s)
        pv.addLayout(tv, 1)

        outer.addWidget(panel)
        _install_tap(card, lambda a=attr: self.goto_page(a))
        return card

    # ---------- 页面导航 ----------
    def goto_home(self):
        self.stack.setCurrentIndex(0)
        self._highlight_nav("__home__")
        if IS_MOBILE:
            QTimer.singleShot(0, self._reflow_current_mobile_page)

    def goto_page(self, attr):
        idx = self._page_index.get(attr)
        if idx is None:
            return
        # 【勾稽】记录进入追号参数页的来源页面，供"返回上级"按钮原路返回
        if attr in ("tab_plan", "tab_monthly_bt"):
            cur = self.stack.currentIndex()
            for key, page_idx in self._page_index.items():
                if page_idx == cur and key not in ("__home__", "tab_plan", "tab_monthly_bt"):
                    if attr == "tab_plan":
                        self._plan_return_source = key
                    else:
                        self._bt_return_source = key
                    break
        self.stack.setCurrentIndex(idx)
        self._highlight_nav(attr)
        if IS_MOBILE:
            QTimer.singleShot(0, self._reflow_current_mobile_page)

    def return_from_plan(self):
        """从追号参数页原路返回进入它的来源页面，保持勾稽链完整。"""
        src = getattr(self, "_plan_return_source", None)
        if src and src in self._page_index:
            self.goto_page(src)
            if hasattr(self, "lbl_status"):
                self.lbl_status.setText("● 已返回来源页面（勾稽链：追号参数 ➔ 来源页）")
        else:
            self.goto_home()

    def open_7x7_backtest(self, sub_tab_idx=0):
        """从 7×7 盘面跳转到回测页并切到指定子标签（0=月历统计, 1=逐期明细）。"""
        # 记录来源为 dashboard，供返回按钮原路返回
        self._bt_return_source = "tab_dashboard"
        try:
            if hasattr(self, "render_monthly_backtest"):
                self.render_monthly_backtest()
        except Exception:
            pass
        self.goto_page("tab_monthly_bt")
        # goto_page 会覆盖来源，这里再显式设回 dashboard，保证返回链正确
        self._bt_return_source = "tab_dashboard"
        try:
            if hasattr(self, "bt_sub_tabs") and 0 <= sub_tab_idx < self.bt_sub_tabs.count():
                self.bt_sub_tabs.setCurrentIndex(sub_tab_idx)
        except Exception:
            pass
        if hasattr(self, "lbl_status"):
            tab_name = "逐期回测穿透明细" if sub_tab_idx == 1 else "月历统计回测"
            self.lbl_status.setText(f"● 7×7 大集群 ➔ {tab_name}（勾稽链已建立）")

    def return_from_backtest(self):
        """从回测页原路返回来源页面（默认回 7×7 盘面）。"""
        src = getattr(self, "_bt_return_source", None)
        if not src or src not in self._page_index:
            src = "tab_dashboard"
        self.goto_page(src)
        if hasattr(self, "lbl_status"):
            self.lbl_status.setText("● 已返回来源页面（勾稽链：回测 ➔ 来源页）")

    def _highlight_nav(self, attr):
        if IS_MOBILE and hasattr(self, "_mobile_nav_buttons"):
            entry = next((p for p in self.PAGE_REGISTRY if p[0] == attr), None)
            active_key = attr
            if attr.startswith("__cat_"):
                cat = attr[len("__cat_"):-2]
                meta = next((m for m in self.CATEGORY_META if m[0] == cat), None)
                if meta and hasattr(self, "lbl_page_title"):
                    self.lbl_page_title.setText(meta[2])
                    self.lbl_page_sub.setText("按逻辑模块分组的全部功能")
            elif entry is not None and hasattr(self, "lbl_page_title"):
                self.lbl_page_title.setText(entry[2])
                self.lbl_page_sub.setText(entry[3])
                active_key = f"__cat_{entry[5]}__"  # 高亮所属模块
            elif hasattr(self, "lbl_page_title"):
                self.lbl_page_title.setText("总览")
                self.lbl_page_sub.setText("全部功能与核心指标")
            # 首页与模块二级页自带标题（概览卡 / 模块卡），不再重复显示页面标题栏
            bar = getattr(self, "_page_bar", None)
            if bar is not None:
                try:
                    bar.setVisible(not (attr == "__home__" or attr.startswith("__cat_")))
                except Exception:
                    pass
            for key, btn in self._mobile_nav_buttons.items():
                self._style_mobile_tab(btn, key == active_key)
            return
        for key, btn in self.nav_buttons.items():
            if key == attr:
                btn.setProperty("active", True)
            else:
                btn.setProperty("active", False)
            btn.style().unpolish(btn)
            btn.style().polish(btn)

    # ---------- 统一主题（在两版基础上补充导航/首页/卡片）----------
    def apply_theme(self):
        super().apply_theme()
        extra = """
        QFrame#UniTopBar { background:#0F1622;border-bottom:1px solid #232E42;border-radius:10px; }
        QLabel#UniBrand { color:#38BDF8;font-size:18px;font-weight:900;letter-spacing:1px; }
        QLabel#UniSubBrand { color:#64748B;font-size:12px;font-weight:600; }
        QLineEdit#UniOdds { background:#0B121C;border:1px solid #D97706;border-radius:6px;color:#FBBF24;font-weight:bold;padding:3px; }
        QFrame#UniNav { background:#0F1622;border-right:1px solid #232E42;border-radius:10px; }
        QLabel#UniNavTitle { color:#F1F5F9;font-size:15px;font-weight:900;padding:2px 6px 6px 6px; }
        QLabel#UniNavCat { font-size:11px;font-weight:800;padding:8px 6px 2px 6px; }
        QPushButton#navbtn, QPushButton#navbtn_home {
            background:transparent;border:1px solid transparent;border-radius:8px;
            color:#CBD5E1;text-align:left;padding:8px 10px;font-size:12.5px;
        }
        QPushButton#navbtn:hover, QPushButton#navbtn_home:hover { background:#182233;color:#F8FAFC; }
        QPushButton#navbtn[active="true"], QPushButton#navbtn_home[active="true"] {
            background:#1C2B40;border:1px solid #38BDF8;color:#F8FAFC;font-weight:800;
        }
        QPushButton#btn_home { background:#1C2B40;border:1px solid #38BDF8;color:#38BDF8;border-radius:8px;padding:7px 12px;font-weight:800; }
        QPushButton#btn_home:hover { background:#38BDF8;color:#0B0F17; }
        QLabel#UniStatus { color:#10B981;font-weight:bold;padding:2px 8px; }
        QWidget#UniHome { background:#0C121C; }
        QLabel#UniHero { padding:14px 6px; }
        QScrollArea#UniHomeScroll { background:#0C121C;border:none; }
        QWidget#UniHomeInner { background:#0C121C; }
        QFrame#UniHomeSection { background:#0F1622;border:none;border-radius:12px; }
        QScrollBar:vertical { background:#0B0F17;width:10px;margin:0; }
        QScrollBar::handle:vertical { background:#334155;border-radius:5px;min-height:24px; }
        QScrollBar::handle:vertical:hover { background:#475569; }
        QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height:0; }
        """
        if IS_MOBILE:
            extra += """
            /* —— v11 参考图风格：深墨蓝底 + 单层圆角描边卡 + 蓝/绿实心按钮 + 图标底栏 —— */
            QMainWindow { background:%(bg)s; }
            QWidget { font-size:14px; }
            QWidget#MobileRoot, QWidget#UniHome, QWidget#ModulePage { background:%(bg)s; }
            QFrame#MobileTop { background:%(bg)s;border:none; }
            QLabel#UniBrand { color:%(blue_t)s;font-size:19px;font-weight:900;letter-spacing:0px; }
            QLabel#UniSubBrand { color:%(txt2)s;font-size:12px;font-weight:500; }
            QLabel#UniLatestDraw {
                background:%(card)s;border:1px solid %(line)s;border-radius:14px;
                color:%(amber)s;font-size:12px;padding:10px 12px;
            }
            QLabel#UniStatus { color:%(green)s;font-size:12px;padding:0 2px; }
            QPushButton#mobile_sync {
                background:%(green)s;border:none;border-radius:19px;
                padding:0;min-height:38px;
            }
            QPushButton#mobile_sync:disabled { background:#17694A; }
            QPushButton#mobile_menu {
                background:transparent;border:none;border-radius:16px;
                padding:0;min-height:32px;
            }
            QLabel#MobileCtrlLabel { color:%(txt2)s;font-size:14px; }
            QLabel#MobilePlayBox {
                background:%(card2)s;border:1px solid %(line2)s;border-radius:10px;
                color:%(txt)s;font-size:14px;padding:8px 14px;min-height:40px;
            }
            QComboBox#MobileSource { background:%(card2)s;border:1px solid %(line2)s;
                border-radius:10px;color:%(txt)s;font-size:14px;padding:6px 10px;min-height:40px; }
            QLineEdit#UniOdds { min-height:40px;font-size:15px;padding:2px;
                background:%(card2)s;border:1px solid #E8912D;border-radius:10px;
                color:%(amber)s;font-weight:800; }
            QFrame#MobilePageBar { background:%(bg)s;border:none; }
            QLabel#MobilePageTitle { color:%(txt)s;font-size:18px;font-weight:900; }
            QLabel#MobilePageSub { color:%(txt2)s;font-size:12px; }
            QFrame#MobileBottomNav { background:#0C121D;border-top:1px solid #18212F; }
            QPushButton#mobile_tab {
                background:transparent;border:none;border-radius:12px;
                padding:0;min-height:58px;
            }
            QPushButton#drawer_close { background:%(card2)s;border:1px solid %(line2)s;
                border-radius:10px;color:%(txt2)s;font-size:13px; }
            QPushButton { min-height:38px;font-size:14px;padding:6px 12px;border-radius:12px;
                background:%(blue)s;border:1px solid #4C8DFF;color:#FFFFFF;font-weight:700; }
            QPushButton#btn_action, QPushButton#btn_green {
                background:%(green)s;border:1px solid #2FBF82;color:#FFFFFF;
            }
            QPushButton#btn_secondary {
                background:%(card2)s;border:1px solid %(line2)s;color:%(txt)s;
            }
            QPushButton#btn_danger { background:%(red)s;border:1px solid #F26B6F; }
            QPushButton#btn_amber { background:#B4761A;border:1px solid %(amber)s; }
            QTableWidget::item { padding:6px 5px;font-size:12px; }
            QHeaderView::section { padding:6px 4px;font-size:11px;
                background:%(card2)s;color:%(txt2)s; }
            QGroupBox { border:none;margin-top:12px;padding:4px 0;font-size:13px; }
            QGroupBox::title { subcontrol-origin:margin;left:2px;padding:0 2px;color:%(blue_t)s;
                font-size:14px;font-weight:800; }
            QLineEdit, QSpinBox, QDoubleSpinBox, QComboBox { min-height:40px;font-size:14px;
                background:%(card2)s;color:%(txt)s;border:1px solid %(line2)s;border-radius:10px; }
            QTextEdit, QPlainTextEdit, QListWidget, QTreeWidget { font-size:13px;
                border:1px solid %(line)s;border-radius:12px;background:%(card)s;color:%(txt)s; }
            QTableWidget { background:%(card)s;color:%(txt)s;border:1px solid %(line)s;
                border-radius:12px; }
            QTabWidget::pane { border:none; }
            QTabBar::tab { background:%(card2)s;color:%(txt2)s;border:1px solid %(line2)s;
                border-radius:10px;padding:7px 12px;margin:2px; }
            QTabBar::tab:selected { background:#1B2A44;color:#FFFFFF;border-color:%(blue)s; }
            QCheckBox, QRadioButton { color:%(txt)s; }
            QProgressBar { background:%(card2)s;border:1px solid %(line2)s;border-radius:6px;
                color:%(txt)s; }
            QWidget#MobileCardTable { background:transparent; }
            QFrame#MCard { background:%(card)s;border:1px solid %(line)s;
                border-radius:%(radius)dpx; }
            QPushButton#card_more {
                background:%(card)s;border:1px dashed %(line2)s;border-radius:12px;
                color:%(blue_t)s;font-size:13px;padding:8px;
            }
            QLabel#ModuleHead { padding:2px 2px 4px 2px; }
            QScrollBar:horizontal { height:0px; }
            QWidget#FlowHolder, QWidget#DialogHost { background:transparent; }
            QWidget#PillBar { background:%(card2)s;border:1px solid %(line2)s;
                border-radius:20px; }
            QPushButton#pill {
                background:transparent;border:1px solid transparent;border-radius:16px;
                color:%(txt2)s;font-size:13px;padding:8px 14px;min-height:36px;
            }
            QPushButton#pill:checked {
                background:#1B2536;border:1px solid #33415C;color:#FFFFFF;font-weight:800;
            }
            QFrame#detail_field:hover { border:1px solid %(blue)s; }
            """ % {
                "bg": M_BG, "card": M_CARD, "card2": M_CARD2, "line": M_LINE,
                "line2": M_LINE2, "txt": M_TXT, "txt2": M_TXT2, "txt3": M_TXT3,
                "blue": M_BLUE, "blue_t": M_BLUE_T, "green": M_GREEN,
                "amber": M_AMBER, "red": M_RED, "radius": M_RADIUS,
            }
        self.setStyleSheet(self.styleSheet() + extra)



# ==============================================================================
# 【兼容别名】HomePage 指向统一主窗口，确保任何旧引用仍可用
# ==============================================================================
class HomePage(UnifiedLottoApp):
    """兼容旧入口：HomePage 即统一平台首页。"""
    pass



if __name__ == "__main__":
    app = QApplication(sys.argv)
    app.setFont(QFont("Microsoft YaHei", UITypography.BODY_SIZE))
    LottoDatabase.init_db()
    win = UnifiedLottoApp()
    win.show()
    sys.exit(app.exec())
