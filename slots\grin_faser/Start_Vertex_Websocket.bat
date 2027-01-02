@echo off
setlocal EnableDelayedExpansion
chcp 65001 >nul
title BLACK OPAL 3.14 - Vertex WebSocket & Pi-5 Mosquitto Cockpit (WPy64-31470)

REM 1. Deine festen Pfade & Links:
set "WPY_BASIS=C:\Users\MeinPC\Desktop\Startprogramm mit Websocket\WPy64-31470"
set "WPY_OBERORDNER=C:\Users\MeinPC\Desktop\Startprogramm mit Websocket"
set "LABOR_ORDNER=C:\Users\MeinPC\Desktop\isabelle.build-main\slots\grin_faser"
set "ZIEL_ORDNER=C:\Users\MeinPC\Desktop\isabelle.build-main\slots\grin_faser\Vertex_Websocket"
set "WS_LINK=ws://127.0.0.1:8765"
set "WEB_LINK=http://127.0.0.1:8766"

REM 1b. Mosquitto-Verbindung zum Raspberry Pi 5 (fuer 650-nm-Laser / ADS131M04 / AD9833):
REM     Lokal am PC: 127.0.0.1 | Echter Pi 5 im LAN/WLAN: z.B. 192.168.178.50
set "PI5_MQTT_HOST=127.0.0.1"
set "PI5_MQTT_PORT=1883"
set "PI5_MQTT_AUTOCONNECT=1"
set "MOSQUITTO_WIN_EXE=C:\Program Files\mosquitto\mosquitto.exe"

if not "%~1"=="" set "PI5_MQTT_HOST=%~1"

if not exist "%ZIEL_ORDNER%" mkdir "%ZIEL_ORDNER%" 2>nul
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

if not exist "vertex_websocket.py" (
    echo [FEHLER] "vertex_websocket.py" fehlt im Ordner:
    echo          %ZIEL_ORDNER%
    echo Bitte lege vertex_websocket.py und websocket_quellen.csv dort hinein.
    pause
    exit /b 1
)

REM 2. python.exe in deinem WPy64-31470 Ordner ermitteln:
set "PY_EXE="
if exist "%WPY_BASIS%\python\python.exe" set "PY_EXE=%WPY_BASIS%\python\python.exe"
if not defined PY_EXE (
    for /d %%D in ("%WPY_BASIS%\python-*") do (
        if exist "%%~fD\python.exe" set "PY_EXE=%%~fD\python.exe"
    )
)
if not defined PY_EXE if exist "%WPY_BASIS%\python.exe" set "PY_EXE=%WPY_BASIS%\python.exe"

if not defined PY_EXE if exist "%WPY_OBERORDNER%" (
    for /f "delims=" %%P in ('dir /s /b "%WPY_OBERORDNER%\python.exe" 2^>nul') do (
        echo "%%P" | find /i "\Lib\venv\" >nul
        if errorlevel 1 if not defined PY_EXE set "PY_EXE=%%P"
    )
)

if not defined PY_EXE (
    echo [FEHLER] Konnte python.exe nicht finden unter:
    echo          %WPY_BASIS%
    pause
    exit /b 1
)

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

REM 4. Vorstart-Abgleich: JSON-int64-Schutz, Ebene-3-Umschalter & Pi-5-Mosquitto-Hook sichern:
"!PY_EXE!" -B -c "import os,subprocess,sys; Q,q1,NL=chr(34),chr(39),chr(10); lab,ziel=os.environ.get('LABOR_ORDNER',''),os.environ.get('ZIEL_ORDNER',''); kp=os.path.join(lab,'Kombi_180_Spalte1_Opal90.py'); kt=open(kp,encoding='utf-8').read() if os.path.isfile(kp) else ''; k2=kt.replace('list(gm6.Z2_SWAP_PERM_DEFAULT)','[int(x) for x in gm6.Z2_SWAP_PERM_DEFAULT]'); k2=k2.replace('ensure_ascii=False)','ensure_ascii=False, default=lambda o: o.tolist() if hasattr(o, '+q1+'tolist'+q1+') else str(o))') if (k2 and 'default=lambda' not in k2) else k2; _=(compile(k2,kp,'exec'),open(kp,'w',encoding='utf-8',newline=NL).write(k2)) if (kt and not (k2==kt)) else None; _=subprocess.run([sys.executable,'-B',kp,'--install-button'],cwd=lab,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL) if kt else None; vp=os.path.join(ziel,'vertex_websocket.py'); vt=open(vp,encoding='utf-8').read().replace(chr(13)+NL,NL) if os.path.isfile(vp) else ''; a1='        '+Q+'host'+Q+': '+Q+'127.0.0.1'+Q+','+NL+'        '+Q+'port'+Q+': 1883,'; r1='        '+Q+'host'+Q+': os.environ.get('+Q+'PI5_MQTT_HOST'+Q+', '+Q+'127.0.0.1'+Q+').strip() or '+Q+'127.0.0.1'+Q+','+NL+'        '+Q+'port'+Q+': int(os.environ.get('+Q+'PI5_MQTT_PORT'+Q+', '+Q+'1883'+Q+')),'; a2='    // MQTT Badge'+NL+'    const mq = st.mqtt || {};'; r2=a2+NL+'    const mhIn = document.getElementById('+Q+'mqttHost'+Q+'); const mpIn = document.getElementById('+Q+'mqttPort'+Q+');'+NL+'    if (mhIn && mq.host && mhIn.getAttribute('+Q+'data-bat'+Q+') === null) { mhIn.value = mq.host; mhIn.setAttribute('+Q+'data-bat'+Q+', '+Q+'1'+Q+'); }'+NL+'    if (mpIn && mq.port && mpIn.getAttribute('+Q+'data-bat'+Q+') === null) { mpIn.value = mq.port; mpIn.setAttribute('+Q+'data-bat'+Q+', '+Q+'1'+Q+'); }'; a3='    threading.Thread(target=http_server.serve_forever, daemon=True).start()'; r3=a3+NL+'    if os.environ.get('+Q+'PI5_MQTT_AUTOCONNECT'+Q+', '+Q+'1'+Q+').strip() == '+Q+'1'+Q+':'+NL+'        threading.Thread(target=lambda: (print('+Q+'[Mosquitto]'+Q+', MQTT_LISTENER.connect(LIVE_INSTRUMENT_STATE['+Q+'mqtt'+Q+']['+Q+'host'+Q+'], int(LIVE_INSTRUMENT_STATE['+Q+'mqtt'+Q+']['+Q+'port'+Q+']))[1]), _schedule_broadcast_live()), daemon=True).start()'; ok=(vt and ('PI5_MQTT_HOST' not in vt) and (a1 in vt) and (a2 in vt) and (a3 in vt)); v2=vt.replace(a1,r1,1).replace(a2,r2,1).replace(a3,r3,1) if ok else vt; _=(compile(v2,vp,'exec'),open(vp,'w',encoding='utf-8',newline=NL).write(v2),print('[UPDATE] Pi-5 Mosquitto-Hook in vertex_websocket.py aktiviert.')) if ok else None"

echo ======================================================================
echo  Python   : !PY_EXE!
echo  Ordner   : %ZIEL_ORDNER%
echo  Mosquitto: %PI5_MQTT_HOST%:%PI5_MQTT_PORT% (Auto-Connect=%PI5_MQTT_AUTOCONNECT%)
echo  WebSocket: %WS_LINK%
echo  Cockpit  : %WEB_LINK%
echo ======================================================================

"!PY_EXE!" -B "%ZIEL_ORDNER%\vertex_websocket.py"
pause