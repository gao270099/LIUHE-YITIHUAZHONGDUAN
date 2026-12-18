# -*- coding: utf-8 -*-
"""
轻量 pandas 兼容层（纯 Python，无 C 扩展）
==========================================
专为 Android (python-for-android) 打包设计。原 main_unified.py 仅用到 pandas
的一小部分 API，本模块以等价语义实现，避免把体积庞大、难以交叉编译的 pandas
打进 APK。桌面版用回真实 pandas，行为一致。

已覆盖（经源码全量扫描确认）:
  DataFrame(data=list[dict]|dict|None, columns=[...])
  df.empty / df.columns / len(df)
  df.iloc[i] / df.iloc[::-1] / df.iloc[-1] / df["col"] / df[cols_list]
  df["col"] = series_or_list
  df.copy() / df.head(n) / df.tail(n)
  df.sort_values(by=str|list, ascending=bool|list)
  df.reset_index(drop=True) / df.rename(columns=dict)
  df.drop(columns=[...]) / df.to_dict("records") / df.iterrows()
  df.values.tolist() / df[col].tolist() / df[col].astype(int) / df[col].fillna(0)
  pd.to_numeric(series, errors="coerce") / pd.notna / pd.isna
  pd.read_sql_query(sql, conn, params=...)
"""

__version__ = "2.0.0-android-compat"

from .core import (
    DataFrame, Series, read_sql_query, to_numeric, notna, isna,
    concat, isna_scalar,
)

__all__ = [
    "DataFrame", "Series", "read_sql_query", "to_numeric",
    "notna", "isna", "concat",
]
