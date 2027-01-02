@echo off
setlocal EnableDelayedExpansion
chcp 65001 >nul
title BLACK OPAL 3.14 - V5.3 Fix (_ACTIVE_S4_LABEL & Cockpit Zone 1A)

set "HERE=%~dp0"
cd /d "%HERE%"

set "WPY_PY=C:\Users\MeinPC\Desktop\Startprogramm mit Websocket\WPy64-31470\python\python.exe"
if exist "%WPY_PY%" (
    set "PY=%WPY_PY%"
) else (
    set "PY=python"
)

echo [1/3] Pruefe pi5_4rail_lockin_bridge.py (fertige V5-Datei liegt bereits direkt bei) ...
"%PY%" -B update_pi5_5plus1_typ_e.py
if errorlevel 1 (
    pause
    exit /b 1
)

echo.
echo [2/3] Ziehe vertex_websocket.py auf V5.3 (Zone-1A Backend-Status & Typ-E-Labels) ...
"%PY%" -B Kombi_180_Spalte1_Opal90.py --install-button
if errorlevel 1 (
    pause
    exit /b 1
)

echo.
echo [3/3] Starte genau deinen 180-Grad-Laserschleifen-Befehl zur Gegenprobe ...
"%PY%" -B pi5_4rail_lockin_bridge.py --backend auto --non-interactive --clock-mode mosfet --mod-freq-hz 1000 --sim-skew-deg 0 --s4-bias-mode type_e_0mA --s4-5plus1-scan --run-lab-pruefer --run-4checks --test-mqtt-loopback --cycles 6 --strict --report-out _cockpit_last_pi5_report.json

echo.
echo [FERTIG] Exit-Code = %ERRORLEVEL%
pause
