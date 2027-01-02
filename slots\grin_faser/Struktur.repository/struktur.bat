@echo off
setlocal
chcp 65001 >nul

set "TARGET=%~dp0isabelle.build-main"

if exist "%TARGET%\" (
    tree "%TARGET%" /F /A > "%TARGET%\struktur.txt"
    echo [OK] struktur.txt wurde erstellt in:
    echo "%TARGET%\struktur.txt"
) else (
    echo [FEHLER] Ordner wurde neben der .bat nicht gefunden:
    echo "%TARGET%"
    pause
)