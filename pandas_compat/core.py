# -*- coding: utf-8 -*-
"""纯 Python DataFrame / Series —— 等价替代源码实际用到的 pandas 子集。"""
import sqlite3
import math


# ------------------------------------------------------------------ 缺失值工具
def _is_missing(v):
    if v is None:
        return True
    try:
        return v != v  # NaN
    except Exception:
        return False


def isna_scalar(v):
    return _is_missing(v)


def notna(v):
    """标量或可迭代：逐元素判断非缺失。"""
    if isinstance(v, (list, tuple, Series)):
        return [not _is_missing(x) for x in v]
    return not _is_missing(v)


def isna(v):
    if isinstance(v, (list, tuple, Series)):
        return [_is_missing(x) for x in v]
    return _is_missing(v)


def _to_number(v, errors="coerce"):
    if _is_missing(v) or v == "":
        return float("nan")
    if isinstance(v, bool):
        return int(v)
    if isinstance(v, (int, float)):
        return v
    try:
        s = str(v).strip()
        if not s:
            return float("nan")
        try:
            return int(s)
        except ValueError:
            return float(s)
    except Exception:
        if errors == "raise":
            raise
        return float("nan")


def to_numeric(arg, errors="coerce"):
    if isinstance(arg, Series):
        return Series([_to_number(v, errors) for v in arg._data],
                      name=getattr(arg, "name", None))
    if isinstance(arg, (list, tuple)):
        return Series([_to_number(v, errors) for v in arg])
    return _to_number(arg, errors)


class Series:
    """一维序列，支持源码用到的 tolist/astype/fillna 及迭代/索引。"""

    def __init__(self, data=None, name=None):
        if data is None:
            self._data = []
        elif isinstance(data, Series):
            self._data = list(data._data)
        elif isinstance(data, (list, tuple)):
            self._data = list(data)
        else:
            self._data = [data]
        self.name = name

    # ---- 容器协议 ----
    def __len__(self):
        return len(self._data)

    def __iter__(self):
        return iter(self._data)

    def __getitem__(self, key):
        return self._data[key]

    def __repr__(self):
        return f"Series({self._data!r})"

    # ---- pandas 子集 API ----
    def tolist(self):
        return list(self._data)

    def astype(self, dtype):
        if dtype in (int, "int", "int64", "int32"):
            return Series([0 if _is_missing(v) else int(v) for v in self._data],
                          name=self.name)
        if dtype in (float, "float", "float64"):
            return Series([0.0 if _is_missing(v) else float(v) for v in self._data],
                          name=self.name)
        if dtype in (str, "str"):
            return Series([str(v) for v in self._data], name=self.name)
        return Series(list(self._data), name=self.name)

    def fillna(self, value):
        return Series([value if _is_missing(v) else v for v in self._data],
                      name=self.name)

    def copy(self):
        return Series(list(self._data), name=self.name)


class _LocIloc:
    """占位：让 df.iloc 返回可切片/可索引的代理。"""
    def __init__(self, df):
        self._df = df

    def __getitem__(self, key):
        df = self._df
        if isinstance(key, slice):
            return DataFrame([dict(r) for r in df._rows[key]], columns=list(df.columns))
        idx = int(key)
        if idx < 0:
            idx += len(df._rows)
        if idx < 0 or idx >= len(df._rows):
            raise IndexError("out of range")
        row = dict(df._rows[idx])
        # 行对象需支持 .get 以及 ['列'] 访问 —— 原生 dict 已满足
        return row


class DataFrame:
    """
    二维表，内部以 list[dict] 存储，列名保序。
    行为对齐源码用到的 pandas DataFrame 子集。
    """

    def __init__(self, data=None, columns=None):
        self._cols = []
        self._rows = []
        if columns is not None:
            self._cols = list(columns)
        if data is None:
            return
        if isinstance(data, DataFrame):
            self._cols = list(data.columns)
            self._rows = [dict(r) for r in data._rows]
            return
        if isinstance(data, dict):
            # {col: [values...]}
            cols = list(data.keys())
            lengths = [len(v) if isinstance(v, (list, tuple, Series)) else 1
                       for v in data.values()]
            n = max(lengths) if lengths else 0
            if not self._cols:
                self._cols = cols
            for i in range(n):
                row = {}
                for c in cols:
                    v = data[c]
                    row[c] = v[i] if isinstance(v, (list, tuple, Series)) and i < len(v) else (v if not isinstance(v, (list, tuple, Series)) else None)
                self._rows.append(row)
            return
        if isinstance(data, (list, tuple)):
            for item in data:
                if isinstance(item, dict):
                    self._rows.append(dict(item))
                    for k in item.keys():
                        if k not in self._cols:
                            self._cols.append(k)
                elif isinstance(item, (list, tuple)):
                    row = {}
                    for j, v in enumerate(item):
                        c = self._cols[j] if j < len(self._cols) else f"col_{j}"
                        if c not in self._cols:
                            self._cols.append(c)
                        row[c] = v
                    self._rows.append(row)

    # ---- 基础属性 ----
    @property
    def empty(self):
        return len(self._rows) == 0

    @property
    def columns(self):
        return list(self._cols)

    @property
    def iloc(self):
        return _LocIloc(self)

    @property
    def values(self):
        """返回二维 list，支持 .values.tolist()。"""
        class _Values:
            def __init__(self, rows, cols):
                self._rows = rows
                self._cols = cols
            def tolist(self):
                return [[r.get(c) for c in self._cols] for r in self._rows]
        return _Values(self._rows, self._cols)

    def __len__(self):
        return len(self._rows)

    def __bool__(self):
        return not self.empty

    def __repr__(self):
        return f"DataFrame({self._rows!r}, columns={self._cols!r})"

    # ---- 列访问 ----
    def __getitem__(self, key):
        if isinstance(key, str):
            if key not in self._cols:
                raise KeyError(key)
            return Series([r.get(key) for r in self._rows], name=key)
        if isinstance(key, (list, tuple)):
            cols = list(key)
            return DataFrame([{c: r.get(c) for c in cols} for r in self._rows],
                             columns=cols)
        raise KeyError(key)

    def __setitem__(self, key, value):
        if key not in self._cols:
            self._cols.append(key)
        if isinstance(value, Series):
            vals = list(value._data)
        elif isinstance(value, (list, tuple)):
            vals = list(value)
        else:
            vals = [value] * len(self._rows)
        for i, r in enumerate(self._rows):
            r[key] = vals[i] if i < len(vals) else None

    def get(self, key, default=None):
        try:
            return self.__getitem__(key)
        except KeyError:
            return default

    # ---- 常用方法 ----
    def copy(self):
        return DataFrame([dict(r) for r in self._rows], columns=list(self._cols))

    def head(self, n=5):
        return DataFrame([dict(r) for r in self._rows[:n]], columns=list(self._cols))

    def tail(self, n=5):
        return DataFrame([dict(r) for r in self._rows[-n:]], columns=list(self._cols))

    def sort_values(self, by, ascending=True):
        keys = [by] if isinstance(by, str) else list(by)
        if isinstance(ascending, bool):
            asc_list = [ascending] * len(keys)
        else:
            asc_list = list(ascending)
        rows = list(self._rows)

        # 稳定多键排序：从最后一个键开始排（Python 稳定排序特性）
        for k, asc in reversed(list(zip(keys, asc_list))):
            def sort_key(r, _k=k):
                v = r.get(_k)
                if _is_missing(v):
                    return (0, 0.0 if asc else -0.0, "")
                if isinstance(v, bool):
                    return (1, float(v), "")
                if isinstance(v, (int, float)):
                    return (1, float(v), "")
                return (2, 0.0, str(v))
            rows.sort(key=sort_key, reverse=not asc)
        return DataFrame(rows, columns=list(self._cols))

    def reset_index(self, drop=False):
        return DataFrame([dict(r) for r in self._rows], columns=list(self._cols))

    def rename(self, columns=None, **kwargs):
        mapping = dict(columns or {})
        new_cols = [mapping.get(c, c) for c in self._cols]
        new_rows = [{mapping.get(k, k): v for k, v in r.items()} for r in self._rows]
        return DataFrame(new_rows, columns=new_cols)

    def drop(self, columns=None, **kwargs):
        cols_to_drop = columns or []
        if isinstance(cols_to_drop, str):
            cols_to_drop = [cols_to_drop]
        keep = [c for c in self._cols if c not in cols_to_drop]
        return DataFrame([{c: r.get(c) for c in keep} for r in self._rows],
                         columns=keep)

    def to_dict(self, orient="dict"):
        if orient == "records":
            return [dict(r) for r in self._rows]
        return {c: [r.get(c) for r in self._rows] for c in self._cols}

    def iterrows(self):
        for i, r in enumerate(self._rows):
            yield i, dict(r)

    def dropna(self, subset=None):
        cols = [subset] if isinstance(subset, str) else (list(subset) if subset else self._cols)
        rows = [dict(r) for r in self._rows
                if not any(_is_missing(r.get(c)) for c in cols)]
        return DataFrame(rows, columns=list(self._cols))


def concat(objs, ignore_index=False):
    rows = []
    cols = []
    for o in objs:
        if o is None or (hasattr(o, "empty") and o.empty):
            continue
        for c in o.columns:
            if c not in cols:
                cols.append(c)
        rows.extend([dict(r) for r in o._rows])
    return DataFrame(rows, columns=cols)


def read_sql_query(sql, conn, params=None):
    """用 sqlite3 执行查询并把结果封装为 DataFrame（等价 pd.read_sql_query）。"""
    cur = conn.execute(sql, params or ())
    cols = [d[0] for d in cur.description] if cur.description else []
    rows = [dict(zip(cols, row)) for row in cur.fetchall()]
    return DataFrame(rows, columns=cols)
