@echo off
setlocal EnableDelayedExpansion
chcp 65001 >nul
title BLACK OPAL 3.14 - Vertex WebSocket ^& Pi-5 Mosquitto Cockpit (WPy64-31470)

REM 1. Deine festen Pfade & Links (WinPython fest in Struktur.repository):
set "WPY_OBERORDNER=C:\Users\MeinPC\Desktop\Struktur.repository"
set "STRUKTUR_REPO_ORDNER=C:\Users\MeinPC\Desktop\Struktur.repository"
set "LABOR_ORDNER=C:\Users\MeinPC\Desktop\isabelle.build-main\slots\grin_faser"
set "ZIEL_ORDNER=C:\Users\MeinPC\Desktop\isabelle.build-main\slots\grin_faser"
set "WS_LINK=ws://127.0.0.1:8765"
set "WEB_LINK=http://127.0.0.1:8766"

REM 1b. Mosquitto-Verbindung zum Raspberry Pi 5 (fuer 650-nm-Laser / ADS131M04 / AD9833):
REM     Lokal am PC: 127.0.0.1 | Echter Pi 5 im LAN/WLAN: z.B. 192.168.178.50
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
cd /d "%ZIEL_ORDNER%" || (
    echo [FEHLER] Zielordner nicht erreichbar:
    echo          %ZIEL_ORDNER%
    pause
    exit /b 1
)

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
    echo Bitte lege vertex_websocket.py und websocket_quellen.csv dort hinein.
    pause
    exit /b 1
)

REM 2. python.exe von WinPython gezielt in Struktur.repository ermitteln:
set "PY_EXE="
for /d %%W in ("%WPY_OBERORDNER%\WPy64*") do (
    if not defined PY_EXE if exist "%%~fW\python\python.exe" set "PY_EXE=%%~fW\python\python.exe"
    for /d %%P in ("%%~fW\python*") do (
        if not defined PY_EXE if exist "%%~fP\python.exe" set "PY_EXE=%%~fP\python.exe"
    )
    for /d %%U in ("%%~fW\WPy64*") do (
        if not defined PY_EXE if exist "%%~fU\python\python.exe" set "PY_EXE=%%~fU\python\python.exe"
        for /d %%P in ("%%~fU\python*") do (
            if not defined PY_EXE if exist "%%~fP\python.exe" set "PY_EXE=%%~fP\python.exe"
        )
    )
)

if not defined PY_EXE (
    echo [FEHLER] Konnte WinPython ^(python.exe^) nicht in "%WPY_OBERORDNER%" finden.
    pause
    exit /b 1
)

for %%I in ("!PY_EXE!") do set "PY_DIR=%%~dpI"
if "!PY_DIR:~-1!"=="\" set "PY_DIR=!PY_DIR:~0,-1!"
set "PATH=!PY_DIR!;!PY_DIR!\Scripts;%PATH%"

REM 3. Optional lokalen Windows-Mosquitto starten (falls PI5_MQTT_HOST=127.0.0.1 & installiert):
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

REM 4. Vorstart-Abgleich fuer Kombi_180_Spalte1_Opal90.py:
if exist "%LABOR_ORDNER%\Kombi_180_Spalte1_Opal90.py" (
    "!PY_EXE!" -B -c "import os; q,nl=chr(39),chr(10); p=os.path.join(os.environ['LABOR_ORDNER'],'Kombi_180_Spalte1_Opal90.py'); t=open(p,encoding='utf-8').read(); u=t.replace('list(gm6.Z2_SWAP_PERM_DEFAULT)','[int(x) for x in gm6.Z2_SWAP_PERM_DEFAULT]'); u=u.replace('ensure_ascii=False)','ensure_ascii=False, default=lambda o: o.tolist() if hasattr(o,'+q+'tolist'+q+') else str(o))') if ('default=lambda' not in u) else u; (compile(u,p,'exec'),open(p,'w',encoding='utf-8',newline=nl).write(u)) if not (u==t) else None"
    "!PY_EXE!" -B "%LABOR_ORDNER%\Kombi_180_Spalte1_Opal90.py" --install-button >nul 2>&1
)

echo ======================================================================
echo  Python   : !PY_EXE!
echo  Ordner   : %ZIEL_ORDNER%
echo  Git-Repo : %STRUKTUR_REPO_ORDNER%\isabelle.build-main
echo  Mosquitto: %PI5_MQTT_HOST%:%PI5_MQTT_PORT% (Auto-Connect=%PI5_MQTT_AUTOCONNECT%)
echo  WebSocket: %WS_LINK%
echo  Cockpit  : %WEB_LINK%
echo ======================================================================

"!PY_EXE!" -B "%ZIEL_ORDNER%\vertex_websocket.py"
pause
