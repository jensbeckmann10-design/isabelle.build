@echo off
setlocal EnableDelayedExpansion
chcp 65001 >nul
title BLACK OPAL 3.14 - Demux 1 / Demux 2 (6x6 Nehzati & 120..360 Neuronen)

set "HERE=%~dp0"
cd /d "%HERE%"

set "WPY_PY=C:\Users\MeinPC\Desktop\Startprogramm mit Websocket\WPy64-31470\python\python.exe"
if exist "%WPY_PY%" (
    set "PY=%WPY_PY%"
) else (
    set "PY=python"
)

:MENU
echo.
echo ==============================================================================
echo  BLACK OPAL 3.14 - AUSWAHL: DEMUX 1 / DEMUX 2 (6x6 NEHZATI ^& 120..360 NEUR.)
echo ==============================================================================
echo   [1] DEMUX 1 (Klassisch / Skew-fest): 4x6 = 24 Takte mit --use-muon (ohne 5+1)
echo   [2] DEMUX 2 (90-Grad-Opal, 1 Winkel): 4 Rahmen x 6 Takte (5+1 Quarz + Platz 29)
echo   [3] DEMUX 2 TISCH-LAUF (6 Rahmen x 6 Takte = 4 Reine + 2 Gemische MIT Pause)
echo       - Rahmen 1..4: 0 / +45 / 135 / 90 Grad  ^|  Rahmen 5..6: -22,5 / +67,5 Grad
echo       - Wertet danach alle 36 Takte im 3-Kopf-Nehzati-Transformer aus!
echo   [4] DEMUX 2 DIREKT-TEST (6x6 = 4+2 ohne Pause -^> 3-Kopf-Nehzati-Transformer)
echo   [5] NEURONEN-LEITER (120 / 200 / 280 / 360 Neuronen: --newman-deg 3, 5, 7, 9)
echo   [Q] Beenden
echo ==============================================================================
set "WAHL="
set /p "WAHL=Auswahl [1-5 oder Q]: "

if /i "%WAHL%"=="Q" goto ENDE

if "%WAHL%"=="1" (
    echo.
    echo [DEMUX 1] Starte 24 Takte ^(4x6^) mit Muon-NS5 ^& 360 Neuronen ...
    "%PY%" -B pi5_4rail_lockin_bridge.py --backend auto --non-interactive --clock-mode mosfet --mod-freq-hz 1000 --sim-skew-deg 0 --s4-bias-mode type_e_0mA --use-muon --newman-deg 9 --cycles 24 --report-out _cockpit_last_pi5_report.json
    goto PAUSE_BACK
)

if "%WAHL%"=="2" (
    echo.
    echo [DEMUX 2] Starte 4 Stabilitaetsrahmen x 6 Takte am 90-Grad-Opal ...
    "%PY%" -B pi5_4rail_lockin_bridge.py --backend auto --non-interactive --clock-mode mosfet --mod-freq-hz 1000 --sim-skew-deg 0 --bench-geometry 90_opal --opal-angle-deg 45 --s4-bias-mode type_e_0mA --s4-5plus1-scan --use-muon --newman-deg 9 --cycles 24 --report-out _cockpit_last_pi5_report.json
    goto PAUSE_BACK
)

if "%WAHL%"=="3" (
    set "JL_OUT=_demux2_6x6_tisch.jsonl"
    if exist "!JL_OUT!" del /f /q "!JL_OUT!" >nul 2>&1
    set /a R_NR=0
    for %%E in (
        "Phi_plus_Hel|0,0 Grad (Linear H)"
        "Psi_plus_Beth|+45,0 Grad (Linear +45)"
        "Phi_minus_Hel|135,0 Grad (Linear +135)"
        "Psi_minus_Beth|90,0 Grad (Linear V)"
        "Hel_Gemisch|-22,5 Grad (Gemisch-Stellung 1)"
        "Beth_Gemisch|+67,5 Grad (Gemisch-Stellung 2)"
    ) do (
        for /f "tokens=1,2 delims=|" %%S in ("%%~E") do (
            set /a R_NR+=1
            echo.
            echo ------------------------------------------------------------------------------
            echo  [Rahmen !R_NR!/6 - je 6 Takte] %%S  ^|  Tisch-Folie auf: %%W
            echo ------------------------------------------------------------------------------
            pause
            "%PY%" -B pi5_4rail_lockin_bridge.py --backend auto --non-interactive --clock-mode mosfet --mod-freq-hz 1000 --sim-skew-deg 0 --bench-geometry 90_opal --opal-angle-deg 45 --s4-bias-mode type_e_0mA --s4-5plus1-scan --fixed-state %%S --use-muon --newman-deg 9 --cycles 6 --jsonl-out "!JL_OUT!" --report-out _cockpit_last_pi5_report.json
        )
    )
    echo.
    echo [NEHZATI 3-KOPF-AUSWERTUNG] Sende alle 6 Rahmen ^(36 Takte^) + Platz-29-Anker an MHA ...
    "%PY%" -B Kombi_180_Spalte1_Opal90.py --demux2-nehzati-6x6 --frames-jsonl "!JL_OUT!" --newman-deg 9 --report-out _cockpit_last_pi5_report.json
    goto PAUSE_BACK
)

if "%WAHL%"=="4" (
    echo.
    set "SKEW_IN=0"
    set /p "SKEW_IN=Optionaler Test-Phasenskew in Grad [Enter = 0, z.B. 26]: "
    if "!SKEW_IN!"=="" set "SKEW_IN=0"
    set "NDEG_IN=9"
    set /p "NDEG_IN=Newman-Grad [3=120N, 5=200N, 7=280N, Enter/9=360N]: "
    if "!NDEG_IN!"=="" set "NDEG_IN=9"
    "%PY%" -B Kombi_180_Spalte1_Opal90.py --demux2-nehzati-6x6 --sim-skew-deg !SKEW_IN! --newman-deg !NDEG_IN! --report-out _cockpit_last_pi5_report.json
    goto PAUSE_BACK
)

if "%WAHL%"=="5" (
    for %%D in (3 5 7 9) do (
        echo.
        echo --- Starte 6x6 Nehzati-Auswertung mit Newman-Stufe R_%%D ---
        "%PY%" -B Kombi_180_Spalte1_Opal90.py --demux2-nehzati-6x6 --sim-skew-deg 0 --newman-deg %%D --report-out _cockpit_last_pi5_report.json
    )
    goto PAUSE_BACK
)

echo [HINWEIS] Bitte 1, 2, 3, 4, 5 oder Q eingeben.
goto MENU

:PAUSE_BACK
echo.
pause
goto MENU

:ENDE
endlocal
exit /b 0
