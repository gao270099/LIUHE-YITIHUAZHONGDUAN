[app]
title = LottoQuant_Android
project_dir = ./
input_file = ./main.py
project_file = None
exec_directory = ./
icon = None

[python]
python_path = 
version = 3.11

[android]
orientation = portrait
plugins = platforms_qtforandroid,imageformats_qsvg,iconengines_qsvgicon

[qt]
modules = Core,Gui,Widgets

[buildozer]
mode = debug
requirements = pyside6,shiboken6,numpy,requests,urllib3,beautifulsoup4,certifi
android_api = 34
ndk_api = 28
arch = arm64-v8a
orientation = portrait

[extra]
ignore_dirs = dist,build,.git,.github,__pycache__
exclude_modules = pandas,matplotlib,torch,tensorflow,pygame
