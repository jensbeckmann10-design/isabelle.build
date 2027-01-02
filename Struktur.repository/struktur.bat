@echo off
setlocal
chcp 65001 >nul

REM 1. WinPython direkt in Struktur.repository (%~dp0) suchen (getrennt vom Desktop-WP)
set "WINPYDIR="
for /d %%W in ("%~dp0WPy64*") do (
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

if defined WINPYDIR (
    set "PATH=%WINPYDIR%;%WINPYDIR%\Scripts;%PATH%"
)

REM 2. Repo-Ordner scannen und struktur.txt direkt in Struktur.repository ablegen
set "TARGET="
if exist "%~dp0isabelle.build-main\" (
    set "TARGET=%~dp0isabelle.build-main"
) else if exist "%~dp0isabelle.build\" (
    set "TARGET=%~dp0isabelle.build"
)

if defined TARGET (
    tree "%TARGET%" /F /A > "%~dp0struktur.txt"
    echo [OK] struktur.txt wurde aktualisiert: "%~dp0struktur.txt"
    set "VSCODE_DIR=%TARGET%"
) else (
    echo [INFO] Noch kein Repo-Ordner gefunden - starte VS Code in: "%~dp0"
    set "VSCODE_DIR=%~dp0."
)

REM 3. VS Code starten
set "VSCODE_EXE="
if exist "%~dp0VSCode\Code.exe" set "VSCODE_EXE=%~dp0VSCode\Code.exe"
if not defined VSCODE_EXE if defined WINPYDIR (
    if exist "%WINPYDIR%\..\t\VSCode\Code.exe" set "VSCODE_EXE=%WINPYDIR%\..\t\VSCode\Code.exe"
)
if not defined VSCODE_EXE if exist "%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe" (
    set "VSCODE_EXE=%LOCALAPPDATA%\Programs\Microsoft VS Code\Code.exe"
)
if not defined VSCODE_EXE if exist "%ProgramFiles%\Microsoft VS Code\Code.exe" (
    set "VSCODE_EXE=%ProgramFiles%\Microsoft VS Code\Code.exe"
)

if defined VSCODE_EXE (
    start "" "%VSCODE_EXE%" "%VSCODE_DIR%"
) else (
    call code "%VSCODE_DIR%"
)
