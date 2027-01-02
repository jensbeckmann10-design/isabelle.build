@echo off
setlocal

REM 1. Zielordner neben der .bat definieren und pruefen
set "TARGET_DIR=%~dp0isabelle.build-main\slots\grin_faser\Vertex_Websocket\isabelle.build-main"

if not exist "%TARGET_DIR%\" (
    echo [FEHLER] Zielordner nicht gefunden:
    echo "%TARGET_DIR%"
    pause
    exit /b 1
)

REM 2. WinPython-Ordner suchen (unterstuetzt "python" und "python-*.amd64")
for /d %%W in ("%~dp0WPy64*") do (
    if exist "%%~fW\python\python.exe" (
        set "WINPYDIR=%%~fW\python"
    ) else (
        for /d %%P in ("%%~fW\python*") do (
            if exist "%%~fP\python.exe" set "WINPYDIR=%%~fP"
        )
    )
)

if not defined WINPYDIR (
    echo [FEHLER] Kein Python-Verzeichnis in WPy64 neben dieser Datei gefunden: %~dp0
    pause
    exit /b 1
)

set "PATH=%~dp0;%WINPYDIR%;%WINPYDIR%\Scripts;%PATH%"

REM 3. VS Code mit dem gefundenen Zielordner starten
if exist "%~dp0VSCode\Code.exe" (
    start "" "%~dp0VSCode\Code.exe" "%TARGET_DIR%"
) else if exist "%WINPYDIR%\..\t\VSCode\Code.exe" (
    start "" "%WINPYDIR%\..\t\VSCode\Code.exe" "%TARGET_DIR%"
) else if exist "%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe" (
    start "" "%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe" "%TARGET_DIR%"
) else if exist "%ProgramFiles%\Microsoft VS Code\Code.exe" (
    start "" "%ProgramFiles%\Microsoft VS Code\Code.exe" "%TARGET_DIR%"
) else (
    call code "%TARGET_DIR%"
)