#!/usr/bin/env bash
# =============================================================================
# BLACK OPAL 3.14 (OPAL-314-A) — RASPBERRY PI 5 SETUP- & STARTSKRIPT
# Datei: start_pi5_opal314.sh
#
# Verwendung auf dem Raspberry Pi 5:
#   1. Einmalig nach dem Kopieren einrichten:
#        sed -i 's/\r$//' start_pi5_opal314.sh
#        chmod +x start_pi5_opal314.sh
#        ./start_pi5_opal314.sh --setup
#   2. Danach jederzeit starten (zeigt Auswahlmenue 1..4):
#        ./start_pi5_opal314.sh
# =============================================================================

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

BRIDGE_PY="$SCRIPT_DIR/pi5_4rail_lockin_bridge.py"
GAINS_DEFAULT="251,251,251,994.4"
MOD_FREQ_HZ="1000"
AD9833_FREQ_HZ="143000"
MQTT_PORT="1883"

hole_pi_ip() {
    hostname -I 2>/dev/null | awk '{print $1}'
}

fuehre_erstsetup_aus() {
    echo "======================================================================"
    echo " [1/4] Installiere Mosquitto & Pi-5-Python-Pakete (numpy, spidev, lgpio)"
    echo "======================================================================"
    sudo apt-get update
    sudo apt-get install -y mosquitto mosquitto-clients python3-numpy python3-spidev python3-lgpio

    echo ""
    echo "======================================================================"
    echo " [2/4] Aktiviere SPI0-Schnittstelle fuer den 24-Bit-ADS131M04"
    echo "======================================================================"
    if command -v raspi-config >/dev/null 2>&1; then
        sudo raspi-config nonint do_spi 0 || true
        echo "  -> SPI0 in raspi-config aktiviert."
    else
        echo "  -> Hinweis: raspi-config nicht gefunden (bitte SPI manuell pruefen)."
    fi

    echo ""
    echo "======================================================================"
    echo " [3/4] Konfiguriere Mosquitto fuer Verbindung vom Windows-Cockpit"
    echo "       (Hinweis: allow_anonymous gilt fuer dein lokales Heim-/Labornetz)"
    echo "======================================================================"
    sudo mkdir -p /etc/mosquitto/conf.d
    sudo tee /etc/mosquitto/conf.d/opal314.conf >/dev/null <<EOF
# BLACK OPAL 3.14 — Lokaler Labor-Listener fuer Windows-Cockpit & Pi 5
listener ${MQTT_PORT} 0.0.0.0
allow_anonymous true
EOF
    sudo systemctl enable mosquitto
    sudo systemctl restart mosquitto

    PI_IP="$(hole_pi_ip)"
    echo ""
    echo "======================================================================"
    echo " [4/4] EINRICHTUNG ABGESCHLOSSEN!"
    echo "======================================================================"
    echo "  Pi-5 IP-Adresse : ${PI_IP:-unbekannt}"
    echo "  Mosquitto-Port  : ${MQTT_PORT} (aktiv)"
    echo "  SPI-Geraet      : $(ls /dev/spidev0.0 2>/dev/null || echo 'wird nach Neustart sichtbar')"
    echo ""
    echo "  Naechster Schritt am Windows-PC:"
    echo "   -> Trage in Start_Vertex_Websocket.bat oben ein:"
    echo "      set \"PI5_MQTT_HOST=${PI_IP:-DEINE_PI_IP}\""
    echo "   -> Falls /dev/spidev0.0 oben noch nicht stand: einmal 'sudo reboot' ausfuehren."
    echo "======================================================================"
}

pruefe_bridge_datei() {
    if [[ ! -f "$BRIDGE_PY" ]]; then
        echo "[FEHLER] '$BRIDGE_PY' liegt noch nicht in $SCRIPT_DIR."
        echo "Bitte kopiere pi5_4rail_lockin_bridge.py vom Windows-PC in diesen Ordner."
        exit 1
    fi
}

# --- Direkte Kommandozeilen-Modi ---
if [[ "${1:-}" == "--setup" ]]; then
    fuehre_erstsetup_aus
    exit 0
fi

pruefe_bridge_datei
PI_IP="$(hole_pi_ip)"

if [[ "${1:-}" == "--sim" ]]; then
    exec python3 -B "$BRIDGE_PY" --backend sim --clock-mode mosfet --mod-freq-hz "$MOD_FREQ_HZ" \
        --sim-skew-deg 0 --preamp-gains "$GAINS_DEFAULT" --mqtt --mqtt-host 127.0.0.1 --cycles 50
elif [[ "${1:-}" == "--dark" ]]; then
    exec python3 -B "$BRIDGE_PY" --backend ads131m04 --clock-mode mosfet --mod-freq-hz "$MOD_FREQ_HZ" \
        --preamp-gains "$GAINS_DEFAULT" --check-wiring --mqtt --mqtt-host 127.0.0.1 --strict
elif [[ "${1:-}" == "--live" ]]; then
    exec python3 -B "$BRIDGE_PY" --backend auto --non-interactive --clock-mode mosfet \
        --mod-freq-hz "$MOD_FREQ_HZ" --preamp-gains "$GAINS_DEFAULT" \
        --acoustic-driver ad9833 --ad9833-freq-hz "$AD9833_FREQ_HZ" \
        --mqtt --mqtt-host 127.0.0.1 --cycles 200
fi

# --- Interaktives Pi-5-Startmenue (mit [Enter]-Schutz) ---
while true; do
    echo ""
    echo "======================================================================"
    echo " BLACK OPAL 3.14 — RASPBERRY PI 5 STEUERUNG (IP: ${PI_IP:-lokal}:${MQTT_PORT})"
    echo "======================================================================"
    echo "  [1] Trockentest OHNE Elektronik/Laser (sim -> funkt live an Windows-Cockpit)"
    echo "  [2] Hardware-Test 1: Elektronisch Dunkel & 20-uF-Offset (Laser bleibt AUS)"
    echo "  [3] Hardware-Test 2: Gefuehrte 4 Erst-Messungen auf 180° (650-nm-Laser EIN)"
    echo "  [4] Live-Messstream: 1 kHz Laser + AD9833 (143 kHz) -> Windows-Cockpit"
  echo "  [5] Demux-2 Laser-Schleife (Typ-E 0 mA, Platz-29 10um-Waechter -> Zone 1A)"
    echo "  [S] Erst-Einrichtung (--setup) erneut ausfuehren"
    echo "  [0] Beenden (schaltet MOSFET-Takt an GPIO 18 sauber ab)"
    echo "----------------------------------------------------------------------"
    read -r -p "  Auswahl (1-4, S oder 0): " WAHL || exit 0

    if [[ -z "${WAHL// }" ]]; then
        echo "  [Hinweis] Leere Eingabe ignoriert — bitte 1-4, S oder 0 tippen."
        continue
    fi

    case "${WAHL^^}" in
        1)
            echo ""
            echo "  [Starte Trockenlauf -> schau jetzt auf die 4 Live-Balken im Windows-Cockpit!]"
            python3 -B "$BRIDGE_PY" --backend sim --clock-mode mosfet --mod-freq-hz "$MOD_FREQ_HZ" \
                --sim-skew-deg 0 --preamp-gains "$GAINS_DEFAULT" \
                --acoustic-driver ad9833 --ad9833-freq-hz "$AD9833_FREQ_HZ" \
                --mqtt --mqtt-host 127.0.0.1 --cycles 40
            ;;
        2)
            echo ""
            echo "  [Messung 1: GPIO 18 haelt den Laser elektronisch DUNKEL (< 60 mV DC pruefen)]"
            python3 -B "$BRIDGE_PY" --backend ads131m04 --clock-mode mosfet --mod-freq-hz "$MOD_FREQ_HZ" \
                --preamp-gains "$GAINS_DEFAULT" --check-wiring --mqtt --mqtt-host 127.0.0.1 --strict || true
            ;;
        3)
            echo ""
            echo "  [Gefuehrte 4 Erst-Messungen auf 180°-Achse (STRG+C schaltet Laser sofort ab)]"
            python3 -B "$BRIDGE_PY" --backend ads131m04 --clock-mode mosfet --mod-freq-hz "$MOD_FREQ_HZ" \
                --preamp-gains "$GAINS_DEFAULT" --run-4checks --mqtt --mqtt-host 127.0.0.1 --strict || true
            ;;
        4)
            echo ""
            echo "  [Dauer-Stream aktiv (200 Zyklen) — nimmt Befehle aus dem Windows-Cockpit an]"
            python3 -B "$BRIDGE_PY" --backend auto --non-interactive --clock-mode mosfet \
                --mod-freq-hz "$MOD_FREQ_HZ" --preamp-gains "$GAINS_DEFAULT" \
                --acoustic-driver ad9833 --ad9833-freq-hz "$AD9833_FREQ_HZ" \
                --mqtt --mqtt-host 127.0.0.1 --cycles 200 || true
            ;;
        5)
            echo ""
            echo "  [Demux-2 Laser-Schleife: Einzelzustand + Platz-29 10um-Waechter -> Zone 1A]"
            python3 -B "$BRIDGE_PY" --backend auto --non-interactive --clock-mode mosfet \
                --mod-freq-hz "$MOD_FREQ_HZ" --preamp-gains "$GAINS_DEFAULT" \
                --s4-bias-mode type_e_0mA --s4-5plus1-scan \
                --mqtt --mqtt-host 127.0.0.1 --cycles 60 || true
            ;;
        S)
            fuehre_erstsetup_aus
            ;;
        0)
            echo "  Beendet."
            exit 0
            ;;
        *)
            echo "  Ungueltige Eingabe '$WAHL'."
            ;;
    esac
done