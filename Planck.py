#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
MODELL-BRÜCKE (v2): MAKRO-SCHELKUNOFF, TINKHAM-QUANTENLEITWERT G_0 & WKB-BARRIERE
Ersetzt die logistische Platzhalter-Kurve aus Planck.py durch die 3 exakten,
in Isabelle2026 (Spintronic_Sammeltheorie.thy, Abschnitt 5F) verifizierten Skalen:
  1. Makro-Folie (d1 = 0.5 mm, chi = d1/delta < 1): Evaneszente Schelkunoff-Mehrfachreflexion B_dB
  2. Aktiver Sensorfilm (d_film = 0.5..50 nm): Fuchs-Sondheimer & Tinkham-Schirmung über G_0 = 2*e^2/h
  3. Chiraler Isolator-Puffer (d_ci = 0.2..5 nm): Echtes WKB-Elektronentunneln über hbar = h/(2*pi)
=============================================================================
"""

import argparse
import importlib.util
import math
import os
import sys
import numpy as np

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


def _lade_spinmodul_v4():
    skript_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    for datei in ("Spinmodul-v4.py", "Spinmodul.py"):
        pfad = os.path.join(skript_dir, datei)
        if os.path.isfile(pfad):
            with open(pfad, "r", encoding="utf-8") as fh:
                if "def berechne_wkb_ci_isolation" in fh.read():
                    spec = importlib.util.spec_from_file_location("Spinmodul", pfad)
                    mod = importlib.util.module_from_spec(spec)
                    sys.modules["Spinmodul"] = mod
                    spec.loader.exec_module(mod)
                    return mod
    raise ImportError("Spinmodul-v4.py (bzw. aktualisiertes Spinmodul.py) nicht gefunden!")


sm = _lade_spinmodul_v4()


def erzeuge_planck_quanten_vergleich(output_png="Planck_Quanten_Bruecke-v2.png", show_gui=False):
    # -------------------------------------------------------------------------
    # 1. SKALA A: Makro-Folie d1 = 0.5 mm (100 Hz .. 10 MHz) wie in Planck.py
    # -------------------------------------------------------------------------
    frequencies = np.logspace(2, 7, 600)
    d1_foil = 0.0005     # 0.5 mm Schilddicke aus Planck.py
    sigma_cu = 5.8e7     # Kupfer-Leitfähigkeit [S/m]
    mu_0 = sm.MU_0

    omega = 2.0 * np.pi * frequencies
    delta = np.sqrt(2.0 / (omega * mu_0 * sigma_cu))
    chi = d1_foil / delta

    # Klassische Dickschicht-Gerade & alte Sigmoid-Heuristik aus Planck.py (zum Direktvergleich)
    beer_lambert_db = 8.685889638 * chi
    heuristik_prob = 1.0 / (1.0 + np.exp(1.5 * (chi - 1.0)))
    heuristik_eff_db = beer_lambert_db * (1.0 - 0.35 * heuristik_prob)

    # Exakte Schelkunoff-Mehrfachreflexion B_dB(chi) + effektiver Durchgangsverlust A_dB + B_dB
    b_schelk_db = np.array([
        sm.berechne_schelkunoff_mehrfachreflexion_db(d1_foil, float(dl), sigma_cu)[0]
        for dl in delta
    ])
    schelkunoff_intern_db = np.maximum(0.0, beer_lambert_db + b_schelk_db)

    # -------------------------------------------------------------------------
    # 2. SKALA B: Aktiver Kobalt-Sensorfilm d_film = 0.5 .. 50 nm (G_0 = 2*e^2/h)
    # -------------------------------------------------------------------------
    d_film_nm_arr = np.linspace(0.5, 50.0, 300)
    sigma_co = 1.6e7     # hcp-Kobalt [S/m]
    l_mfp_co = 22.0e-9   # Mittlere freie Weglänge in Co [m]

    g_over_g0_arr = []
    se_tinkham_arr = []
    t_tinkham_arr = []
    for df_nm in d_film_nm_arr:
        res_t = sm.berechne_fuchs_sondheimer_tinkham_schirmung(df_nm * 1e-9, sigma_co, l_mfp_m=l_mfp_co)
        g_over_g0_arr.append(res_t["G_over_G0"])
        se_tinkham_arr.append(res_t["se_tinkham_db"])
        t_tinkham_arr.append(res_t["T_tinkham"])

    # -------------------------------------------------------------------------
    # 3. SKALA C: Ultradünner Chiral-Isolator d_ci = 0.2 .. 5.0 nm (WKB mit hbar)
    # -------------------------------------------------------------------------
    d_ci_nm_arr = np.linspace(0.2, 5.0, 300)
    eta_iso_arr = []
    p_wkb_arr = []
    for dci_nm in d_ci_nm_arr:
        eta_i, p_w = sm.berechne_wkb_ci_isolation(
            dci_nm * 1e-9, d_film_m=10.0e-9, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40
        )
        eta_iso_arr.append(eta_i)
        p_wkb_arr.append(p_w)

    # Plot-Aufbau im dunklen Analyse-Design
    plt.rcParams.update({
        "figure.facecolor": "#0B132B",
        "axes.facecolor": "#050A14",
        "axes.edgecolor": "#2B3A67",
        "axes.labelcolor": "#E0E1DD",
        "xtick.color": "#A5A5A5",
        "ytick.color": "#A5A5A5",
        "text.color": "#E0E1DD",
        "grid.color": "#1C2541",
        "font.family": "DejaVu Sans",
    })

    fig, (ax1, ax2, ax3) = plt.subplots(3, 1, figsize=(11.5, 11.8), dpi=160)
    fig.suptitle(
        "Parameterfreie 3-Skalen-Brücke (Isabelle2026 Abschnitt 5F) — Schelkunoff, Tinkham-G₀(h) & WKB(ħ)",
        fontsize=12.5, fontweight="bold", color="#90E0EF", y=0.982
    )

    # Panel 1: Makro-Ebene (0.5 mm Folie)
    ax1.semilogx(frequencies, beer_lambert_db, ls="--", color="#4CC9F0", lw=1.8, label="Reine Skin-Gerade A = 8.686 · (d₁/δ)")
    ax1.semilogx(frequencies, heuristik_eff_db, ls=":", color="#A5A5A5", lw=1.6, label="Alte Logistik-Heuristik aus Planck.py")
    ax1.semilogx(frequencies, schelkunoff_intern_db, color="#F72585", lw=2.3, label="Exakte Welle im Schild max(0, A_dB + B_Schelkunoff)")
    ax1_r = ax1.twinx()
    ax1_r.semilogx(frequencies, b_schelk_db, color="#FFD166", lw=1.6, alpha=0.9, label="Schelkunoff-Mehrfachreflexion B_dB(χ)")
    ax1_r.set_ylabel("Interferenz-Leck B_dB [dB]", color="#FFD166")
    ax1_r.tick_params(axis="y", colors="#FFD166")
    ax1.axvline(frequencies[int(np.argmin(np.abs(chi - 1.0)))], color="#70E000", ls="--", lw=1.1, label="Übergang χ = d₁/δ = 1")
    ax1.set_title("1. Makro-Folie (d₁ = 0.5 mm): Evaneszente Schelkunoff-Mehrfachreflexion statt Sigmoid-Fit", fontsize=10.5, fontweight="bold", color="#00F5D4")
    ax1.set_xlabel("Frequenz f [Hz] (logarithmisch)")
    ax1.set_ylabel("Interne Schilddämpfung [dB]")
    ax1.set_ylim(-2.0, 75.0)
    ax1.grid(True, which="both", ls=":", alpha=0.7)
    l1, lb1 = ax1.get_legend_handles_labels()
    l2, lb2 = ax1_r.get_legend_handles_labels()
    ax1.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=8.0, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 2: Meso-/Nanoskala d_film (Quantenleitwert G_0 = 2e^2/h)
    ax2.plot(d_film_nm_arr, se_tinkham_arr, color="#00F5D4", lw=2.3, label="Tinkham-Schirmung -10·log₁₀(T_Tinkham) [dB]")
    ax2.axvline(10.0, color="#FFD166", ls="--", lw=1.2, label="Standard-Sensorfilm d_film = 10 nm (24.9 dB)")
    ax2_r = ax2.twinx()
    ax2_r.plot(d_film_nm_arr, g_over_g0_arr, color="#F72585", ls="-.", lw=1.8, label="Normierter Flächenleitwert G_□ / G₀ (G₀ = 2e²/h)")
    ax2_r.set_ylabel("Quantenleitwert-Vielfaches G_□ / G₀", color="#F72585")
    ax2_r.tick_params(axis="y", colors="#F72585")
    ax2.set_title("2. Sensorfilm d_film (0.5..50 nm Kobalt): Fuchs-Sondheimer & Tinkham-Quantenleitwert G₀ = 2e²/h", fontsize=10.5, fontweight="bold", color="#00F5D4")
    ax2.set_xlabel("Aktive Sensorfilmdicke d_film [nm]")
    ax2.set_ylabel("Dünnschicht-Schirmung [dB]")
    ax2.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax2.get_legend_handles_labels()
    l2, lb2 = ax2_r.get_legend_handles_labels()
    ax2.legend(l1 + l2, lb1 + lb2, loc="center right", fontsize=8.0, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 3: Atomare Tunnelskala d_ci (WKB mit hbar)
    ax3.semilogy(d_ci_nm_arr, p_wkb_arr, color="#F72585", lw=2.2, label="WKB-Tunnelwahrscheinlichkeit P_WKB = exp(-2κ·d_ci)")
    ax3_r = ax3.twinx()
    ax3_r.plot(d_ci_nm_arr, np.array(eta_iso_arr) * 100.0, color="#70E000", lw=2.2, label="Elektrische Bilayer-Isolation η_iso = 1 - P_WKB [%]")
    ax3_r.set_ylabel("Substrat-Isolation η_iso [%]", color="#70E000")
    ax3_r.tick_params(axis="y", colors="#70E000")
    ax3_r.set_ylim(0.0, 105.0)
    ax3.set_title("3. Chiral-Isolator d_ci (0.2..5 nm Oxid/MgO): Echtes WKB-Elektronentunneln mit ħ = h / 2π", fontsize=10.5, fontweight="bold", color="#FFD166")
    ax3.set_xlabel("Isolator-Pufferdicke d_ci [nm]  (Standard im Bilayer: 500 nm -> P_WKB = 0, η_iso = 100 %)")
    ax3.set_ylabel("Tunnel-Leckrate P_WKB")
    ax3.grid(True, which="both", ls=":", alpha=0.7)
    l1, lb1 = ax3.get_legend_handles_labels()
    l2, lb2 = ax3_r.get_legend_handles_labels()
    ax3.legend(l1 + l2, lb1 + lb2, loc="center right", fontsize=8.0, facecolor="#1C2541", edgecolor="#2B3A67")

    plt.tight_layout(rect=[0.0, 0.0, 1.0, 0.965])
    fig.savefig(output_png, dpi=160)
    print(f"[Planck-v2 Plot gespeichert] {output_png}")
    if show_gui:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="Parameterfreie 3-Skalen-Modellbrücke (Planck-v2)")
    parser.add_argument("--out", default="Planck_Quanten_Bruecke-v2.png", help="Ausgabepfad für PNG")
    parser.add_argument("--no-gui", action="store_true", help="Kein interaktives Fenster öffnen")
    args = parser.parse_args()
    interaktiv = (not args.no_gui) and (os.environ.get("DISPLAY", "") != "" or sys.platform == "win32")
    erzeuge_planck_quanten_vergleich(output_png=args.out, show_gui=interaktiv)


if __name__ == "__main__":
    main()
