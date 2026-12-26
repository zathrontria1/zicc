@echo off
setlocal
"%~dp0..\bin\zicc-build.exe" "%~dp0hello.c" --console --title "HELLO WORLD" -o "%CD%\hello.sfc"
exit /b %errorlevel%
