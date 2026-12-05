#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
MODELL-BRÜCKE: MAKRO-SCHELKUNOFF, TINKHAM-G0, WKB & SCBA-PORT-ORAKEL (5F & 5G)
Lädt ausschließlich Spinmodul.py und visualisiert die in Isabelle2026
(Spintronic_Sammeltheorie.thy 5F/5G & Drehimpuls_Quantenport_Bridge.thy)
zertifizierten Skalen- und Port-Invarianten:
  1. Makro-Folie (d1 = 0.5 mm): Evaneszente Schelkunoff-Mehrfachreflexion B_dB
  2. Aktiver Sensorfilm (d_film = 0.5..50 nm): Fuchs-Sondheimer & Tinkham über G_0 = 2*e^2/h
  3. Chiraler Isolator-Puffer (d_ci = 0.2..5 nm): WKB-Elektronentunneln über hbar = h/(2*pi)
  4. SCBA-Port-Orakel (5G.1) & Quantenport: Äquivalenz e/hbar * J_L == (G_0/2) * (I_V/A_chan)
  5. Diskrete Shift-Adjungiertheit (5G.2): Rechtecksumme (~1e-19 meV) vs. Trapez-Randgewicht O(1/N)
  6. Spektrale Zweikanal-Bilanz: Kompensation von J_{s,up}(E) und -J_{s,dn}(E) am Energiegitter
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


def _lade_spinmodul():
    skript_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    pfad = os.path.join(skript_dir, "Spinmodul.py")
    if not os.path.isfile(pfad):
        raise FileNotFoundError(f"Spinmodul.py nicht in '{skript_dir}' gefunden!")
    spec = importlib.util.spec_from_file_location("Spinmodul", pfad)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["Spinmodul"] = mod
    spec.loader.exec_module(mod)
    for pflicht_attr in (
        "berechne_wkb_ci_isolation",
        "berechne_quantenport_landauer_bruecke",
        "pruefe_gitter_shift_adjungiertheit_5g",
    ):
        if not hasattr(mod, pflicht_attr):
            raise AttributeError(f"Pflichtfunktion '{pflicht_attr}' fehlt in Spinmodul.py!")
    return mod


sm = _lade_spinmodul()

KOBALT_BILAYER_REFERENZ = {
    "density": 8900.0,
    "cp": 420.0,
    "alpha_v": 3.6e-5,
    "t_melt": 1495.0,
    "gamma_mech": 0.15,
    "d_atomic": 2.034e-10,
    "v_sound": 4720.0,
    "tau_ph": 2.0e-12,
    "omega_ph": 5.5e13,
    "theta_sh": 0.02,
    "Ku": 4.5e5,
    "Ms": 1.4e6,
    "t_curie": 1115.0,
    "lambda_sd": 38.0e-9,
}


def erzeuge_planck_quanten_vergleich(output_png="Planck_Quanten_Bruecke.png", show_gui=False):
    # -------------------------------------------------------------------------
    # 1. SKALA A (5F): Makro-Folie d1 = 0.5 mm (100 Hz .. 10 MHz)
    # -------------------------------------------------------------------------
    frequencies = np.logspace(2, 7, 500)
    d1_foil = 0.0005
    sigma_cu = 5.8e7
    omega = 2.0 * np.pi * frequencies
    delta = np.sqrt(2.0 / (omega * sm.MU_0 * sigma_cu))
    chi = d1_foil / delta

    beer_lambert_db = 8.685889638 * chi
    heuristik_prob = 1.0 / (1.0 + np.exp(1.5 * (chi - 1.0)))
    heuristik_eff_db = beer_lambert_db * (1.0 - 0.35 * heuristik_prob)

    b_schelk_db = np.array([
        sm.berechne_schelkunoff_mehrfachreflexion_db(d1_foil, float(dl), sigma_cu)[0]
        for dl in delta
    ])
    schelkunoff_intern_db = np.maximum(0.0, beer_lambert_db + b_schelk_db)

    # -------------------------------------------------------------------------
    # 2. SKALA B (5F): Aktiver Kobalt-Sensorfilm d_film = 0.5 .. 50 nm (G_0 = 2*e^2/h)
    # -------------------------------------------------------------------------
    d_film_nm_arr = np.linspace(0.5, 50.0, 300)
    sigma_co = 1.6e7
    l_mfp_co = 22.0e-9
    g_over_g0_arr, se_tinkham_arr = [], []
    for df_nm in d_film_nm_arr:
        res_t = sm.berechne_fuchs_sondheimer_tinkham_schirmung(df_nm * 1e-9, sigma_co, l_mfp_m=l_mfp_co)
        g_over_g0_arr.append(res_t["G_over_G0"])
        se_tinkham_arr.append(res_t["se_tinkham_db"])

    # -------------------------------------------------------------------------
    # 3. SKALA C (5F): Chiral-Isolator d_ci = 0.2 .. 5.0 nm (WKB mit hbar)
    # -------------------------------------------------------------------------
    d_ci_nm_arr = np.linspace(0.2, 5.0, 300)
    eta_iso_arr, p_wkb_arr = [], []
    for dci_nm in d_ci_nm_arr:
        eta_i, p_w = sm.berechne_wkb_ci_isolation(
            dci_nm * 1e-9, d_film_m=10.0e-9, d1_sub=0.1, phi_b_ev=1.2, m_eff_rel=0.40
        )
        eta_iso_arr.append(eta_i)
        p_wkb_arr.append(p_w)

    # -------------------------------------------------------------------------
    # 4. ABSCHNITT 5G.1 & QUANTENPORT-BRÜCKE: cpass_port_oracle & Landauer-G_0
    # -------------------------------------------------------------------------
    solver_ora = sm.CPASS_NEGF_Solver(
        KOBALT_BILAYER_REFERENZ, alpha_kopplung=5.0, aspect_ratio=10.0e-9 / 0.3, n_grid=201
    )
    t0_k = 323.15
    dt_junc_grid = np.linspace(-140.0, 140.0, 21)
    j_spin_hbar_ka, j_spin_g0_ka, phase_deg_arr = [], [], []
    max_rel_port_err = 0.0

    for dt_j in dt_junc_grid:
        t_l_akt = max(10.0, t0_k - 0.5 * float(dt_j))
        t_r_akt = max(10.0, t0_k + 0.5 * float(dt_j))
        out_j = solver_ora.loese_selbstkonsistentes_system(
            T_L=t_l_akt, T_R=t_r_akt, mu_L=15.0, ed_shift=-135.0
        )
        port_j = sm.berechne_quantenport_landauer_bruecke(
            out_j["I_s_mev"], solver_ora.d_atomic, ist_hexagonal=True
        )
        j_spin_hbar_ka.append(port_j["j_spin_py"] * 1e-3)
        j_spin_g0_ka.append(port_j["j_spin_landauer_G0"] * 1e-3)
        phase_deg_arr.append(math.degrees(out_j["spin_scatter_phase_rad"]))
        if abs(dt_j) > 1e-9:
            max_rel_port_err = max(max_rel_port_err, port_j["rel_port_abw"])

    kms_idx = int(np.argmin(np.abs(dt_junc_grid)))
    kms_res_mev = abs(
        solver_ora.loese_selbstkonsistentes_system(t0_k, t0_k, mu_L=15.0, ed_shift=-135.0)["I_s_mev"]
    )

    # -------------------------------------------------------------------------
    # 5. ABSCHNITT 5G.2: Gitter-Shift-Adjungiertheit (Rechtecksumme vs. Trapez)
    # -------------------------------------------------------------------------
    n_grid_liste = [81, 121, 161, 201, 301, 401, 601]
    trapz_res_arr, rect_std_arr, rect_exact_arr = [], [], []
    ref_401_audit = None
    ref_port_audit = None

    for n_g in n_grid_liste:
        sol_g = sm.CPASS_NEGF_Solver(
            KOBALT_BILAYER_REFERENZ, alpha_kopplung=5.0, aspect_ratio=10.0e-9 / 0.3, n_grid=n_g
        )
        aud_std = sm.pruefe_gitter_shift_adjungiertheit_5g(
            sol_g, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0, max_iter=40, tol=1e-7
        )
        aud_ex = sm.pruefe_gitter_shift_adjungiertheit_5g(
            sol_g, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0, max_iter=80, tol=1e-16
        )
        trapz_res_arr.append(max(1e-22, aud_ex["trapz_rand_res_mev"]))
        rect_std_arr.append(max(1e-22, aud_std["rect_adjoint_res_mev"]))
        rect_exact_arr.append(max(1e-22, aud_ex["rect_adjoint_res_mev"]))
        if n_g == 401:
            ref_401_audit = aud_ex
            ref_port_audit = sm.berechne_quantenport_landauer_bruecke(
                aud_ex["I_s_up_mev"], sol_g.d_atomic, ist_hexagonal=True
            )

    print("=" * 78)
    print("PLANCK & QUANTENPORT-DIAGNOSE (ISABELLE2026 ABSCHNITT 5F, 5G & LANDAUER-G0)")
    print("=" * 78)
    print(f"  [5F] Tinkham-Schirmung (10 nm Co)      : {sm.berechne_fuchs_sondheimer_tinkham_schirmung(10e-9, sigma_co)['se_tinkham_db']:.2f} dB")
    print(f"  [5G.1] KMS-Ruhepunkt |I_s(T_L = T_R)|  : {kms_res_mev:.3e} meV")
    print(f"  [Port] Rel. Abw. (e/hbar vs. G_0/2)    : {max_rel_port_err:.3e}  (1/hbar^2-Faktor: {ref_port_audit['doppel_hbar_faktor']:.2e}x)")
    print(f"  [5G.2] Trapez-Randresiduum (N=401)     : {ref_401_audit['trapz_rand_res_mev']:.3e} meV")
    print(f"  [5G.2] Rechteck-Adjungiertheit (N=401) : {ref_401_audit['rect_adjoint_res_mev']:.3e} meV (SCBA-Clip: {ref_401_audit['scba_clip_res_mev']:.1e})")
    print("=" * 78)

    # -------------------------------------------------------------------------
    # PLOT-AUFBAU (3x2 Dunkles Analyse-Dashboard)
    # -------------------------------------------------------------------------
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

    fig, axes = plt.subplots(3, 2, figsize=(15.2, 13.0), dpi=160)
    fig.suptitle(
        "Parameterfreie Quanten- & Port-Brücke (Isabelle2026 Abschn. 5F & 5G) — Schelkunoff, Tinkham-G₀(h), WKB(ħ) & SCBA-Orakel",
        fontsize=12.5, fontweight="bold", color="#90E0EF", y=0.985
    )

    # Panel 1 (0, 0): Makro-Folie Schelkunoff
    ax1 = axes[0, 0]
    ax1.semilogx(frequencies, beer_lambert_db, ls="--", color="#4CC9F0", lw=1.7, label="Skin-Gerade A = 8.686·(d₁/δ)")
    ax1.semilogx(frequencies, heuristik_eff_db, ls=":", color="#A5A5A5", lw=1.5, label="Logistische Referenzkurve")
    ax1.semilogx(frequencies, schelkunoff_intern_db, color="#F72585", lw=2.2, label="Exakt max(0, A_dB + B_Schelkunoff)")
    ax1_r = ax1.twinx()
    ax1_r.semilogx(frequencies, b_schelk_db, color="#FFD166", lw=1.5, alpha=0.9, label="Mehrfachreflexion B_dB(χ)")
    ax1_r.set_ylabel("Interferenz-Term B_dB [dB]", color="#FFD166")
    ax1_r.tick_params(axis="y", colors="#FFD166")
    ax1.axvline(frequencies[int(np.argmin(np.abs(chi - 1.0)))], color="#70E000", ls="--", lw=1.1, label="Übergang χ = d₁/δ = 1")
    ax1.set_title("1. [5F] Makro-Folie (0.5 mm Cu): Schelkunoff-Mehrfachreflexion", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax1.set_xlabel("Frequenz f [Hz]")
    ax1.set_ylabel("Interne Schilddämpfung [dB]")
    ax1.set_ylim(-2.0, 75.0)
    ax1.grid(True, which="both", ls=":", alpha=0.7)
    l1, lb1 = ax1.get_legend_handles_labels()
    l2, lb2 = ax1_r.get_legend_handles_labels()
    ax1.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=7.6, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 2 (0, 1): Tinkham-Quantenleitwert G_0
    ax2 = axes[0, 1]
    ax2.plot(d_film_nm_arr, se_tinkham_arr, color="#00F5D4", lw=2.2, label="Tinkham-Schirmung -10·log₁₀(T) [dB]")
    ax2.axvline(10.0, color="#FFD166", ls="--", lw=1.2, label="Sensorfilm d_film = 10 nm (24.9 dB)")
    ax2_r = ax2.twinx()
    ax2_r.plot(d_film_nm_arr, g_over_g0_arr, color="#F72585", ls="-.", lw=1.8, label="Flächenleitwert G_□ / G₀ (G₀ = 2e²/h)")
    ax2_r.set_ylabel("Quantenleitwert-Vielfaches G_□ / G₀", color="#F72585")
    ax2_r.tick_params(axis="y", colors="#F72585")
    ax2.set_title("2. [5F] Sensorfilm d_film (0.5..50 nm Co): Fuchs-Sondheimer & G₀", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax2.set_xlabel("Aktive Sensorfilmdicke d_film [nm]")
    ax2.set_ylabel("Dünnschicht-Schirmung [dB]")
    ax2.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax2.get_legend_handles_labels()
    l2, lb2 = ax2_r.get_legend_handles_labels()
    ax2.legend(l1 + l2, lb1 + lb2, loc="center right", fontsize=7.6, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 3 (1, 0): WKB-Tunnelisolation
    ax3 = axes[1, 0]
    ax3.semilogy(d_ci_nm_arr, p_wkb_arr, color="#F72585", lw=2.2, label="Tunnelrate P_WKB = exp(-2κ·d_ci)")
    ax3_r = ax3.twinx()
    ax3_r.plot(d_ci_nm_arr, np.array(eta_iso_arr) * 100.0, color="#70E000", lw=2.1, label="Bilayer-Isolation η_iso = 1 - P_WKB [%]")
    ax3_r.set_ylabel("Substrat-Isolation η_iso [%]", color="#70E000")
    ax3_r.tick_params(axis="y", colors="#70E000")
    ax3_r.set_ylim(0.0, 105.0)
    ax3.set_title("3. [5F] Chiral-Isolator d_ci (0.2..5 nm): WKB-Tunnelbarriere mit ħ", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax3.set_xlabel("Isolator-Pufferdicke d_ci [nm]  (Bilayer-Standard: 500 nm)")
    ax3.set_ylabel("Tunnel-Leckrate P_WKB")
    ax3.grid(True, which="both", ls=":", alpha=0.7)
    l1, lb1 = ax3.get_legend_handles_labels()
    l2, lb2 = ax3_r.get_legend_handles_labels()
    ax3.legend(l1 + l2, lb1 + lb2, loc="center right", fontsize=7.6, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 4 (1, 1): 5G.1 cpass_port_oracle & Drehimpuls_Quantenport_Bridge
    ax4 = axes[1, 1]
    ax4.plot(dt_junc_grid, j_spin_hbar_ka, color="#4CC9F0", lw=2.3, label="Pfad 1/2: j_spin = (e/ħ)·J_L [kA/m²]")
    ax4.plot(dt_junc_grid, j_spin_g0_ka, "o", color="#FFD166", ms=4.6, alpha=0.9, label="Pfad 3: j_spin = (G₀/2)·(I_V / A_chan)")
    ax4.scatter([dt_junc_grid[kms_idx]], [0.0], color="#70E000", s=55, zorder=6, label="KMS-Ruhepunkt (T_L = T_R ⇒ J_s = 0)")
    ax4.axhline(0.0, color="#2B3A67", lw=0.9)
    ax4.axvline(0.0, color="#2B3A67", lw=0.9)
    ax4_r = ax4.twinx()
    ax4_r.plot(dt_junc_grid, phase_deg_arr, color="#F72585", ls="--", lw=1.7, label="Streuphase δ(ΔT) im Kausalkegel (|δ| < 90°)")
    ax4_r.set_ylabel("Chirale NEGF-Streuphase δ [°]", color="#F72585")
    ax4_r.tick_params(axis="y", colors="#F72585")
    ax4.set_title("4. [5G.1 & Port] cpass_port_oracle & Landauer-Quantenport-Isomorphie", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax4.set_xlabel("Grenzflächen-Gradient ΔT_junc = T_R - T_L [K]  (T₀ = 323.15 K)")
    ax4.set_ylabel("Äquivalenter ISHE-Strom j_spin [kA/m²]")
    ax4.grid(True, ls=":", alpha=0.7)
    l1, lb1 = ax4.get_legend_handles_labels()
    l2, lb2 = ax4_r.get_legend_handles_labels()
    ax4.legend(l1 + l2, lb1 + lb2, loc="upper left", fontsize=7.4, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 5 (2, 0): 5G.2 Diskrete Shift-Adjungiertheit & Gitterkonvergenz
    ax5 = axes[2, 0]
    n_arr = np.array(n_grid_liste, dtype=float)
    ref_o1n = trapz_res_arr[0] * (n_arr[0] / n_arr)
    ax5.loglog(n_arr, trapz_res_arr, "s-", color="#FFD166", lw=2.0, ms=5.0, label="Trapez-Quadratur |I_s,↑ + I_s,↓| (Randgewicht O(1/N))")
    ax5.loglog(n_arr, ref_o1n, ":", color="#A5A5A5", lw=1.4, label="Analytische O(1/N)-Skalierung")
    ax5.loglog(n_arr, rect_std_arr, "^--", color="#4CC9F0", lw=1.6, ms=4.8, label="Rechtecksumme bei Standard-SCBA (tol = 10⁻⁷)")
    ax5.loglog(n_arr, rect_exact_arr, "o-", color="#70E000", lw=2.2, ms=5.2, label="Rechtecksumme Fixpunkt (tol = 10⁻¹⁶, Satz 5G.2)")
    ax5.set_title("5. [5G.2] Exakte Index-Adjungiertheit der Gitter-Shifts (E ∓ k·dE)", fontsize=10.2, fontweight="bold", color="#00F5D4")
    ax5.set_xlabel("Anzahl Energiegitterpunkte N_grid")
    ax5.set_ylabel("Spinerhaltungs-Residuum [meV]")
    ax5.set_ylim(1e-22, 1e-5)
    ax5.grid(True, which="both", ls=":", alpha=0.7)
    ax5.legend(loc="center right", fontsize=7.4, facecolor="#1C2541", edgecolor="#2B3A67")

    # Panel 6 (2, 1): Spektrale Zweikanal-Kompensation am Energiegitter (N=401)
    ax6 = axes[2, 1]
    e_grid = ref_401_audit["energy_grid"]
    mask_e = (e_grid >= -15.0) & (e_grid <= 210.0)
    j_up_spec = (-ref_401_audit["J_s_spectrum"][mask_e] / (2.0 * math.pi)) * 1e6
    j_dn_spec = (ref_401_audit["J_s_dn_spectrum"][mask_e] / (2.0 * math.pi)) * 1e6
    ax6.plot(e_grid[mask_e], j_up_spec, color="#4CC9F0", lw=2.1, label="Vorwärts-Kanal -J_s,↑(E) / 2π")
    ax6.plot(e_grid[mask_e], j_dn_spec, color="#F72585", ls="--", lw=2.0, label="Gegenkanal +J_s,↓(E) / 2π (um ħω verschoben)")
    ax6.fill_between(e_grid[mask_e], j_up_spec, j_dn_spec, color="#70E000", alpha=0.18, label="Phonon-Shift-Differenz (Rechteckintegral = 0)")
    ax6.axvline(15.0, color="#FFD166", ls=":", lw=1.2, label="Chemisches Potenzial μ_L = 15 meV")
    ax6.text(
        0.34, 0.56,
        f"Zertifikats-Audit (Kobalt/Ir, N = 401):\n"
        f"• Rel. Port-Abw. (ħ vs. G₀) : {max_rel_port_err:.2e}\n"
        f"• Schutz 1/ħ²-Skalenfehler : {ref_port_audit['doppel_hbar_faktor']:.2e}×\n"
        f"• KMS |I_s(T_L = T_R)|     : {kms_res_mev:.2e} meV\n"
        f"• Rechteck-Adjungiertheit  : {ref_401_audit['rect_adjoint_res_mev']:.2e} meV\n"
        f"• Trapez-Randgewicht       : {ref_401_audit['trapz_rand_res_mev']:.2e} meV",
        transform=ax6.transAxes, fontsize=7.7, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.38", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax6.set_title("6. [5G.2 & Port] Spektrale Spin-Flip-Bilanz & Landauer-Audit", fontsize=10.2, fontweight="bold", color="#FFD166")
    ax6.set_xlabel("Elektronenenergie E [meV]  (Bandunterkante E = 0)")
    ax6.set_ylabel("Spektrale Stromdichte [10⁻⁶ meV / meV]")
    ax6.grid(True, ls=":", alpha=0.7)
    ax6.legend(loc="upper right", fontsize=7.4, facecolor="#1C2541", edgecolor="#2B3A67")

    plt.tight_layout(rect=[0.0, 0.0, 1.0, 0.968])
    fig.savefig(output_png, dpi=160)
    print(f"[Planck-Brückenplot gespeichert] {output_png}")
    if show_gui:
        plt.show()
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description="Parameterfreie 6-Panel-Modellbrücke (Abschnitt 5F, 5G & Quantenport)")
    parser.add_argument("--out", default="Planck_Quanten_Bruecke.png", help="Ausgabepfad für PNG")
    parser.add_argument("--no-gui", action="store_true", help="Kein interaktives Fenster öffnen")
    args = parser.parse_args()
    interaktiv = (not args.no_gui) and (os.environ.get("DISPLAY", "") != "" or sys.platform == "win32")
    erzeuge_planck_quanten_vergleich(output_png=args.out, show_gui=interaktiv)


if __name__ == "__main__":
    main()
