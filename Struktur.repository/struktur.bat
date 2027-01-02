@echo off
setlocal
chcp 65001 >nul

REM 1. WinPython suchen (neben dieser .bat oder auf dem Desktop)
set "WINPYDIR="
for %%B in ("%~dp0." "%~dp0.." "%USERPROFILE%\Desktop" "C:\Users\MeinPC\Desktop") do (
    if not defined WINPYDIR (
        for /d %%W in ("%%~fB\WPy64*") do (
            if not defined WINPYDIR if exist "%%~fW\python\python.exe" set "WINPYDIR=%%~fW\python"
            for /d %%P in ("%%~fW\python*") do (
                if not defined WINPYDIR if exist "%%~fP\python.exe" set "WINPYDIR=%%~fP"
            )
            for /d %%U in ("%%~fW\WPy64*") do (
                if not defined WINPYDIR if exist "%%~fU\python\python.exe" set "WINPYDIR=%%~fU\python"
                for /d %%P in ("%%~fU\python*") do (
                    if not defined WINPYDIR if exist "%%~fP\python.exe" set "WINPYDIR=%%~fP"
                )
            )
        )
    )
)

if not defined WINPYDIR (
    echo [FEHLER] Kein WinPython auf dem Desktop oder neben dieser .bat gefunden!
    pause
    exit /b 1
)

if exist "%~dp0PortableGit\cmd\git.exe" (
    set "PATH=%~dp0PortableGit\cmd;%PATH%"
) else if exist "%WINPYDIR%\..\t\Git\cmd\git.exe" (
    set "PATH=%WINPYDIR%\..\t\Git\cmd;%PATH%"
)

set "PATH=%~dp0;%WINPYDIR%\Scripts;%WINPYDIR%;%PATH%"

REM 2. struktur.txt direkt in Struktur.repository schreiben
set "TARGET="
if exist "%~dp0isabelle.build-main\" (
    set "TARGET=%~dp0isabelle.build-main"
)

if defined TARGET (
    tree "%TARGET%" /F /A > "%~dp0struktur.txt"
    echo [OK] struktur.txt wurde aktualisiert: "%~dp0struktur.txt"
    set "VSCODE_DIR=%TARGET%"
) else (
    echo [INFO] Ordner isabelle.build-main nicht gefunden - oeffne "%~dp0"
    set "VSCODE_DIR=%~dp0."
)

REM 3. VS Code starten
if exist "%~dp0VSCode\Code.exe" (
    start "" "%~dp0VSCode\Code.exe" "%VSCODE_DIR%"
) else if exist "%WINPYDIR%\..\t\VSCode\Code.exe" (
    start "" "%WINPYDIR%\..\t\VSCode\Code.exe" "%VSCODE_DIR%"
) else if exist "%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe" (
    start "" "%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe" "%VSCODE_DIR%"
) else if exist "%ProgramFiles%\Microsoft VS Code\Code.exe" (
    start "" "%ProgramFiles%\Microsoft VS Code\Code.exe" "%VSCODE_DIR%"
) else (
    call code "%VSCODE_DIR%"
)
