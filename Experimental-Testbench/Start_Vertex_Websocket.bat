@echo off
setlocal EnableDelayedExpansion
chcp 65001 >nul
title BLACK OPAL 3.14 - Vertex WebSocket ^& Pi-5 Mosquitto Cockpit (WPy64-31470)

REM 1. Deine festen Pfade & Links:
set "WPY_OBERORDNER=C:\Users\MeinPC\Desktop\Struktur.repository"
set "LABOR_ORDNER=C:\Users\MeinPC\Desktop\isabelle.build-main\slots\grin_faser"
set "ZIEL_ORDNER=C:\Users\MeinPC\Desktop\isabelle.build-main\slots\grin_faser"
set "WS_LINK=ws://127.0.0.1:8765"
set "WEB_LINK=http://127.0.0.1:8766"

REM 1b. Mosquitto-Verbindung zum Raspberry Pi 5:
set "PI5_MQTT_HOST=127.0.0.1"
set "PI5_MQTT_PORT=1883"
set "PI5_MQTT_AUTOCONNECT=1"
set "MOSQUITTO_WIN_EXE=C:\Program Files\mosquitto\mosquitto.exe"

if not "%~1"=="" set "PI5_MQTT_HOST=%~1"

if not exist "%ZIEL_ORDNER%\" (
    echo [FEHLER] Zielordner nicht gefunden:
    echo          %ZIEL_ORDNER%
    pause
    exit /b 1
)
cd /d "%ZIEL_ORDNER%"

REM Automatisch neueste heruntergeladene vertex_websocket*.py uebernehmen:
set "NEUESTE_VW="
for /f "delims=" %%F in ('dir /b /a-d /o-d "vertex_websocket*.py" 2^>nul') do (
    if not defined NEUESTE_VW set "NEUESTE_VW=%%F"
)
if defined NEUESTE_VW (
    if /i not "!NEUESTE_VW!"=="vertex_websocket.py" (
        echo [UPDATE] Uebernehme neuere Datei "!NEUESTE_VW!" nach "vertex_websocket.py" ...
        copy /y "!NEUESTE_VW!" "vertex_websocket.py" >nul
    )
)

if not exist "%ZIEL_ORDNER%\vertex_websocket.py" (
    echo [FEHLER] "vertex_websocket.py" fehlt im Ordner:
    echo          %ZIEL_ORDNER%
    pause
    exit /b 1
)

REM 2. python.exe in Struktur.repository (und als Reserve auf dem Desktop) suchen:
set "PY_EXE="
for %%B in (
    "%WPY_OBERORDNER%"
    "C:\Users\MeinPC\Desktop"
) do (
    if not defined PY_EXE if exist "%%~B\python\python.exe" set "PY_EXE=%%~B\python\python.exe"
    if not defined PY_EXE if exist "%%~B\python.exe" set "PY_EXE=%%~B\python.exe"
    for /d %%P in ("%%~B\python-*") do (
        if not defined PY_EXE if exist "%%~fP\python.exe" set "PY_EXE=%%~fP\python.exe"
    )
    for /d %%W in ("%%~B\WPy64*") do (
        if not defined PY_EXE if exist "%%~fW\python\python.exe" set "PY_EXE=%%~fW\python\python.exe"
        for /d %%P in ("%%~fW\python-*") do (
            if not defined PY_EXE if exist "%%~fP\python.exe" set "PY_EXE=%%~fP\python.exe"
        )
        for /d %%U in ("%%~fW\WPy64*") do (
            if not defined PY_EXE if exist "%%~fU\python\python.exe" set "PY_EXE=%%~fU\python\python.exe"
            for /d %%P in ("%%~fU\python-*") do (
                if not defined PY_EXE if exist "%%~fP\python.exe" set "PY_EXE=%%~fP\python.exe"
            )
        )
    )
)

REM Fallback, falls der WinPython-Ordner in Struktur.repository anders umbenannt wurde:
if not defined PY_EXE if exist "%WPY_OBERORDNER%\" (
    for /f "delims=" %%P in ('dir /s /b "%WPY_OBERORDNER%\python.exe" 2^>nul') do (
        set "_CAND=%%P"
        if /i "!_CAND:\Lib\venv\=!"=="!_CAND!" (
            if not defined PY_EXE set "PY_EXE=%%P"
        )
    )
)

if not defined PY_EXE (
    echo [FEHLER] Konnte python.exe nicht finden in:
    echo          %WPY_OBERORDNER%
    echo.
    if exist "%WPY_OBERORDNER%\" (
        echo Vorhandene Ordner in Struktur.repository:
        dir /b /ad "%WPY_OBERORDNER%"
    ) else (
        echo Der Ordner "%WPY_OBERORDNER%" wurde auf dem Desktop nicht gefunden.
    )
    echo.
    pause
    exit /b 1
)

REM 3. Optional lokalen Windows-Mosquitto starten (falls 127.0.0.1 & installiert):
if /i "%PI5_MQTT_HOST%"=="127.0.0.1" (
    if exist "%MOSQUITTO_WIN_EXE%" (
        "!PY_EXE!" -B -c "import os,socket,sys; s=socket.socket(); s.settimeout(0.2); p=int(os.environ.get('PI5_MQTT_PORT','1883')); sys.exit(0 if s.connect_ex(('127.0.0.1',p))==0 else 1)"
        if errorlevel 1 (
            echo [MOSQUITTO] Starte lokalen Broker auf 127.0.0.1:%PI5_MQTT_PORT% ...
            start "Mosquitto Broker (OPAL-314-A)" /min "%MOSQUITTO_WIN_EXE%" -p %PI5_MQTT_PORT%
            timeout /t 1 /nobreak >nul
        )
    )
)

REM 4. Optional Button-Abgleich ausfuehren:
if exist "%LABOR_ORDNER%\Kombi_180_Spalte1_Opal90.py" (
    "!PY_EXE!" -B "%LABOR_ORDNER%\Kombi_180_Spalte1_Opal90.py" --install-button >nul 2>&1
)

echo ======================================================================
echo  Python   : !PY_EXE!
echo  Ordner   : %ZIEL_ORDNER%
echo  Mosquitto: %PI5_MQTT_HOST%:%PI5_MQTT_PORT% - Auto-Connect=%PI5_MQTT_AUTOCONNECT%
echo  WebSocket: %WS_LINK%
echo  Cockpit  : %WEB_LINK%
echo ======================================================================

"!PY_EXE!" -B "%ZIEL_ORDNER%\vertex_websocket.py"
echo.
pause