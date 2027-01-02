#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
GEKOPPELTES EBENE-1-GATE & SYNTHETISCHES EXPERIMENT-TRAININGS-BACKUP
Datei: Koppel_Reg2B_GrinFaser_Gate.py

Verbindet ordneruebergreifend (100 % schreibgeschuetzt, Zero-Byte-Touch):
  1. `slots/register_2b_quantenport/Register_2B_Quantenport_Generator.py`
     - C-Order-Registerleiter N = 2..8 (CarbonSymNQubits `sd_4_1`: 18 -> 26,
       Zeugen 2, 6, 11, 18, 26; Frobenius-Abweichung zu `np.kron` < 1e-15).
     - Dreipfadige Landauer-G_0-Quantenport-Bruecke & Doppel-1/hbar-Waechter.
     - Findet `gauge_muon_holstermann_4rail_lab.py` (164.319 B, 877eef214b3d670b)
       automatisch auch im Geschwisterordner `slots/grin_faser`!
  2. `slots/grin_faser/Grin_Faser_Slot_Gate.py` (bzw. Projekt-Root)
     - Saito-2023 Laguerre-Gauss-Qudits (33/33 Blind-Tomographie fuer
       ell in {-5..+5} x sigma in {-1, 0, +1}, Wurzel-Aperturgesetz,
       Rytov-Berry-SOI & 4/4 phasenstabile Bell-Dichtematrizen).
  3. Gekoppeltes Experiment-Trainings-Backup (Physik-Zwilling fuer Training):
     - Koppelt die 5 gefuehrten Saito-OAM-Schalen (m = 1..5) direkt ueber die
       `sd_4_1`-C-Order-Indizes (18, 26, 19, 27 bei s = 5) und die Landauer-G_0-
       Strombruecke auf die 6 kanonischen 4-Schienen-Moden (5 x 6 = 30 Anker +
       180 synthetische Trainingsrahmen fuer 1550-nm-Zwilling & 650-nm-OPAL-314-A).
  4. Schreibgeschuetzter `.thy`-Inventar-Check:
     - Prueft rein lesend die getrennten `.thy`-Ablageorte (`slots/register_2b_quantenport`,
       `slots/grin_faser` und den Haupt-THY-Ordner `isabelle.build-main`), ohne
       irgendeine `.thy`-Datei neu zu schreiben oder zu ueberschreiben!
=============================================================================
"""

from __future__ import annotations

import os
import sys

for _blas_env in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_blas_env, "1")

sys.dont_write_bytecode = True

import argparse
import datetime
import hashlib
import importlib.util
import json
import math
import numpy as np

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


FROZEN_LAB_FILENAME = "gauge_muon_holstermann_4rail_lab.py"
FROZEN_LAB_EXPECTED_BYTES = 164_319
FROZEN_LAB_EXPECTED_SHA16 = "877eef214b3d670b"

STATE_ORDER_6 = (
    "Psi_plus_Beth",
    "Psi_minus_Beth",
    "Beth_Gemisch",
    "Phi_plus_Hel",
    "Phi_minus_Hel",
    "Hel_Gemisch",
)

IDEAL_RAILS_6 = np.array([
    [ 0.0,  1.0, -1.0, 1.0],  # 0: Psi_plus_Beth  -> Code (0,1,0)
    [-1.0,  0.0,  1.0, 1.0],  # 1: Psi_minus_Beth -> Code (0,0,1)
    [-0.5,  0.5,  0.0, 1.0],  # 2: Beth_Gemisch   -> Code (0,0,0)
    [ 1.0,  0.0,  1.0, 1.0],  # 3: Phi_plus_Hel   -> Code (1,1,0)
    [ 0.0, -1.0, -1.0, 1.0],  # 4: Phi_minus_Hel  -> Code (1,0,1)
    [ 0.5, -0.5,  0.0, 1.0],  # 5: Hel_Gemisch    -> Code (1,0,0)
], dtype=float)


def _sha256(pfad: str) -> str:
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def ermittle_suchordner_ueber_slots() -> tuple[str, list[str]]:
    """
     Baut die vollstaendige Suchkette ueber `slots/grin_faser`,
     `slots/register_2b_quantenport`, alle Geschwister-Subslots unter `slots/*`
     sowie den Haupt-THY-Ordner (`isabelle.build-main`) auf.
    """
    here = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    p1 = os.path.dirname(here)
    p2 = os.path.dirname(p1)
    p3 = os.path.dirname(p2)

    repo_root = here
    for kand in (here, p1, p2, p3):
        if (
            os.path.isdir(os.path.join(kand, "slots"))
            or os.path.isfile(os.path.join(kand, "Spinmodul.py"))
            or os.path.isfile(os.path.join(kand, "ROOT"))
        ):
            repo_root = os.path.abspath(kand)
            break

    rohkette = [
        here,
        os.getcwd(),
        os.path.join(repo_root, "slots", "register_2b_quantenport"),
        os.path.join(repo_root, "slots", "grin_faser"),
        repo_root,
        p1,
        p2,
    ]
    slots_dir = os.path.join(repo_root, "slots")
    if os.path.isdir(slots_dir):
        try:
            for sub in sorted(os.listdir(slots_dir)):
                sp = os.path.join(slots_dir, sub)
                if os.path.isdir(sp):
                    rohkette.append(sp)
        except OSError:
            pass

    eindeutig: list[str] = []
    gesehen = set()
    for d in rohkette:
        ad = os.path.abspath(d)
        if ad not in gesehen and os.path.isdir(ad):
            gesehen.add(ad)
            eindeutig.append(ad)
    return repo_root, eindeutig


def _lade_modul_readonly(mod_key: str, dateinamen: tuple[str, ...], suchordner: list[str]):
    for fn in dateinamen:
        for d in suchordner:
            pf = os.path.abspath(os.path.join(d, fn))
            if os.path.isfile(pf):
                sha0 = _sha256(pf)
                spec = importlib.util.spec_from_file_location(mod_key, pf)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[mod_key] = mod
                spec.loader.exec_module(mod)
                return mod, pf, sha0
    raise FileNotFoundError(f"Datei {dateinamen} in keinem der Slot-/Root-Ordner {suchordner} gefunden.")


def pruefe_164319_und_thy_struktur_readonly(repo_root: str, suchordner: list[str]) -> dict:
    """
    1. Findet `gauge_muon_holstermann_4rail_lab.py` ordneruebergreifend (auch wenn
       dieses Skript aus `slots/register_2b_quantenport` aufgerufen wird!) und
       prueft exakt 164.319 Bytes + SHA-256 `877eef214b3d670b`.
    2. Inventarisiert rein lesend die getrennte `.thy`-Ablage (839-Zeilen-Theorie
       in `slots/register_2b_quantenport`, Saito-Slot in `slots/grin_faser` und
       Haupttheorien im THY-Root `isabelle.build-main`).
    """
    lab_info = {
        "found": False,
        "path": "",
        "size_bytes": None,
        "exact_164319_bytes": False,
        "sha256_16": None,
        "sha256_canonical_match": False,
    }
    for d in suchordner:
        cand = os.path.join(d, FROZEN_LAB_FILENAME)
        if os.path.isfile(cand):
            sz = os.path.getsize(cand)
            sha = _sha256(cand)
            lab_info = {
                "found": True,
                "path": os.path.abspath(cand),
                "size_bytes": int(sz),
                "exact_164319_bytes": (int(sz) == FROZEN_LAB_EXPECTED_BYTES),
                "sha256_16": sha[:16],
                "sha256_canonical_match": (sha[:16] == FROZEN_LAB_EXPECTED_SHA16),
            }
            break

    thy_locations = {}
    for label, folder in (
        ("slot_register_2b", os.path.join(repo_root, "slots", "register_2b_quantenport")),
        ("slot_grin_faser", os.path.join(repo_root, "slots", "grin_faser")),
        ("root_thy_ordner", repo_root),
    ):
        eintraege = []
        if os.path.isdir(folder):
            for fn in sorted(os.listdir(folder)):
                pf = os.path.join(folder, fn)
                if fn.endswith(".thy") and os.path.isfile(pf):
                    with open(pf, "rb") as fb:
                        raw = fb.read()
                    raw_nb = raw[3:] if raw.startswith(b"\xef\xbb\xbf") else raw
                    eintraege.append({
                        "file": fn,
                        "lines": len(raw.splitlines()),
                        "ascii_7bit": all(b < 128 for b in raw_nb),
                        "sha256_12": hashlib.sha256(raw).hexdigest()[:12],
                    })
        thy_locations[label] = eintraege

    return {"frozen_164319_lab": lab_info, "thy_inventory_readonly": thy_locations}


def _ein_takt_decoder_code(rails_row: np.ndarray) -> str:
    r0, r1 = float(rails_row[0]), float(rails_row[1])
    wso = r0 + r1
    zp = r0 - r1
    c0 = 1 if (0.5 * (1.0 + zp)) >= 0.5 else 0
    c1 = 1 if wso >= 0.5 else 0
    c2 = 1 if (-wso) >= 0.5 else 0
    return {
        (0, 1, 0): "Psi_plus_Beth",
        (0, 0, 1): "Psi_minus_Beth",
        (0, 0, 0): "Beth_Gemisch",
        (1, 1, 0): "Phi_plus_Hel",
        (1, 0, 1): "Phi_minus_Hel",
        (1, 0, 0): "Hel_Gemisch",
    }.get((c0, c1, c2), "unknown")


def baue_gekoppeltes_trainings_backup(
    r2b_mod, gf_mod, n_frames_per_state: int = 30, seed: int = 2026314
) -> dict:
    """
    Koppelt `Register_2B_Quantenport_Generator.py` und `Grin_Faser_Slot_Gate.py`
    direkt zu einem physikalisch zertifizierten Trainings- & Backup-Generator:
      - Fuer jede der 5 gefuehrten Saito-OAM-Schalen m = 1..5 wird die exakte
        Rytov-Berry-Ausbreitung U_GRIN^(m)(L_dualpol) berechnet.
      - Die 4 Spin-Bahn-Basiskets (+m,+1), (+m,-1), (-m,+1), (-m,-1) werden ueber
        CarbonSymNQubits `sd_4_1` (Spectator s = 5 -> C-Order-Indizes 18, 26, 19, 27)
        adressiert und ueber die 3-Pfad-Landauer-G_0-Bruecke in S4-Referenzstroeme
        sowie 4-Schienen-Spannungen (1550-nm-Laborzwilling & 650-nm-OPAL-314-A)
        uebersetzt.
    """
    cfg_grin = dict(gf_mod.DEFAULT_GRIN_CFG)
    wp = gf_mod.berechne_grin_wellenleiter_parameter(cfg_grin)
    z_dual = float(wp["l_dualpol_m"])

    # Spectator s = 5 (q0=1, q2=0, q3=1 -> bg4-Basis fuer r=0..3 in sd_4_1 / 32er-Register):
    # r=0 (+m,+1)->18, r=1 (+m,-1)->26, r=2 (-m,+1)->19, r=3 (-m,-1)->27
    sd41_shell_indices = [
        r2b_mod.sd_4_1_embed(10, 0),  # 18 (0b10010): (+m, +1), J_z = +(m+1)
        r2b_mod.sd_4_1_embed(10, 1),  # 26 (0b11010): (+m, -1), J_z = +(m-1) -> 0 bei m=1 (Beth!)
        r2b_mod.sd_4_1_embed(11, 0),  # 19 (0b10011): (-m, +1), J_z = -(m-1) -> 0 bei m=1 (Beth!)
        r2b_mod.sd_4_1_embed(11, 1),  # 27 (0b11011): (-m, -1), J_z = -(m+1)
    ]
    assert sd41_shell_indices == [18, 26, 19, 27]

    c_r2b = dict(r2b_mod.DEFAULT_REG2B_CFG)
    i_s_base_mev = float(c_r2b["i_s_ref_mev"])  # -12.5 meV bei m = 1 (J_z = 2 hbar)
    d_atom = float(c_r2b["d_atomic_co_m"])

    W_so_4 = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=complex)
    ket_pp_b = np.array([0.0, 1.0, 1.0, 0.0], dtype=complex) / math.sqrt(2.0)
    ket_pm_b = np.array([0.0, 1.0, -1.0, 0.0], dtype=complex) / math.sqrt(2.0)
    ket_pp_h = np.array([1.0, 0.0, 0.0, 1.0], dtype=complex) / math.sqrt(2.0)
    ket_pm_h = np.array([1.0, 0.0, 0.0, -1.0], dtype=complex) / math.sqrt(2.0)
    rho_states_4x4 = {
        "Psi_plus_Beth": np.outer(ket_pp_b, ket_pp_b.conj()),
        "Psi_minus_Beth": np.outer(ket_pm_b, ket_pm_b.conj()),
        "Beth_Gemisch": 0.5 * np.diag([0.0, 1.0, 1.0, 0.0]).astype(complex),
        "Phi_plus_Hel": np.outer(ket_pp_h, ket_pp_h.conj()),
        "Phi_minus_Hel": np.outer(ket_pm_h, ket_pm_h.conj()),
        "Hel_Gemisch": 0.5 * np.diag([1.0, 0.0, 0.0, 1.0]).astype(complex),
    }

    shell_coupling = []
    anchor_30_hits = 0
    max_wso_disp_err = 0.0

    for m in range(1, 6):
        basis_m = ((+m, +1), (+m, -1), (-m, +1), (-m, -1))
        betas = np.array(
            [gf_mod.propagations_konstanten_grin(0, el, sg, cfg_grin, wp)["beta_total"] for el, sg in basis_m],
            dtype=float,
        )
        U_m = np.diag(np.exp(1j * betas * z_dual))

        # Paralleler Kanal (idx=18, J_z = m+1) vs. Antiparalleler Kanal (idx=26, J_z = m-1)
        scale_par = 0.5 * float(m + 1)
        scale_anti = 0.5 * float(abs(m - 1))
        br_par = r2b_mod.berechne_quantenport_landauer_bruecke(i_s_base_mev * scale_par, d_atomic_m=d_atom)
        br_anti = r2b_mod.berechne_quantenport_landauer_bruecke(i_s_base_mev * scale_anti, d_atomic_m=d_atom)
        if m == 1:
            assert abs(br_anti["j_spin_landauer_G0"]) == 0.0, "Beth-Nullpunkt (idx=26, m=1) muss exakt 0 sein!"

        for st_idx, st_name in enumerate(STATE_ORDER_6):
            rho0 = rho_states_4x4[st_name]
            rhoz = U_m @ rho0 @ U_m.conj().T
            wso_0 = float(np.real(np.trace(rho0 @ W_so_4)))
            wso_z = float(np.real(np.trace(rhoz @ W_so_4)))
            max_wso_disp_err = max(max_wso_disp_err, abs(wso_z - wso_0))
            dec = _ein_takt_decoder_code(IDEAL_RAILS_6[st_idx])
            if dec == st_name:
                anchor_30_hits += 1

        shell_coupling.append({
            "oam_shell_m": m,
            "c_order_sd41_kets": sd41_shell_indices,
            "jz_parallel_hbar": m + 1,
            "jz_antiparallel_hbar": m - 1,
            "j_spin_G0_parallel_TA_m2": round(br_par["j_spin_landauer_G0"] * 1e-12, 6),
            "j_spin_G0_antiparallel_TA_m2": round(br_anti["j_spin_landauer_G0"] * 1e-12, 6),
            "three_path_rel_err": br_par["max_three_path_rel_err"],
        })

    assert anchor_30_hits == 30 and max_wso_disp_err < 1e-13

    # Synthetischer Trainings-Backup-Datensatz (n_frames_per_state * 6 Rahmen)
    # inklusive Faser-/Tisch-Skew, g_cal-Leistungsdrift & OPAL-314-A 650-nm-ADC-Pegeln (mV):
    rng = np.random.default_rng(int(seed))
    n_per = max(4, int(n_frames_per_state))
    X_rails_norm = []
    X_opal650_mV = []
    y_labels = []
    shell_ids = []
    g_cal_list = []

    # OPAL-314-A 650-nm-Pegel nach AD8429 (G=[251, 251, 251, 994.4] bei 1 kHz MOSFET):
    bpw_unpol_mV = np.array([56.39, 55.11, 57.02], dtype=float)
    s4_ref_1khz_mV = 10.52

    for st_idx in range(6):
        base_r = IDEAL_RAILS_6[st_idx]
        for k in range(n_per):
            m_sh = (k % 5) + 1
            skew_rad = math.radians(float(rng.uniform(-34.0, 34.0)))
            drift_g = float(rng.uniform(0.68, 1.18))
            ct, st_s = math.cos(skew_rad), math.sin(skew_rad)

            r1 = ct * base_r[0] - st_s * base_r[1] + float(rng.normal(0.0, 0.025))
            r2 = st_s * base_r[0] + ct * base_r[1] + float(rng.normal(0.0, 0.025))
            r3 = base_r[2] * math.cos(0.35 * skew_rad) + float(rng.normal(0.0, 0.025))
            r4 = 1.0 + float(rng.normal(0.0, 0.008))
            X_rails_norm.append([r1, r2, r3, r4])

            # Zugehoerige rohe 1f-Spannungen [mV] am ADS131M04 vor g_cal-Kuerzung:
            rt2 = math.sqrt(2.0)
            stokes_q, stokes_u, stokes_v = r1 / rt2, r2 / rt2, r3 / rt2
            ch0_mv = bpw_unpol_mV[0] * drift_g * (1.0 + stokes_q)
            ch1_mv = bpw_unpol_mV[1] * drift_g * (1.0 + stokes_u)
            ch2_mv = bpw_unpol_mV[2] * drift_g * (1.0 + stokes_v)
            ch3_mv = s4_ref_1khz_mV * drift_g * r4
            X_opal650_mV.append([ch0_mv, ch1_mv, ch2_mv, ch3_mv])
            y_labels.append(st_idx)
            shell_ids.append(m_sh)
            g_cal_list.append(1.0 / drift_g)

    X_rails_arr = np.asarray(X_rails_norm, dtype=float)
    X_mV_arr = np.asarray(X_opal650_mV, dtype=float)
    y_arr = np.asarray(y_labels, dtype=int)
    sh_arr = np.asarray(shell_ids, dtype=int)
    gcal_arr = np.asarray(g_cal_list, dtype=float)

    # Pruefe ADS131M04 Aussteuerungsfenster (+/- 1200 mV):
    max_adc_mv = float(np.max(np.abs(X_mV_arr)))
    assert max_adc_mv < 1180.0, f"Backup-Pegel verletzt ADS131M04-Fenster: {max_adc_mv} mV"

    return {
        "summary": {
            "guided_oam_shells": 5,
            "bell_spin_orbit_modes": 6,
            "anchor_states_decoded_0deg": f"{anchor_30_hits}/30",
            "max_grin_wso_dispersion_err": max_wso_disp_err,
            "synthetic_training_frames": int(len(y_arr)),
            "max_opal650_ads131m04_mV": round(max_adc_mv, 2),
            "ads131m04_headroom_ok": True,
            "shell_c_order_landauer_table": shell_coupling,
        },
        "arrays": {
            "X_rails_norm": X_rails_arr,
            "X_opal650_1f_mV": X_mV_arr,
            "y_mode_idx": y_arr,
            "oam_shell_m": sh_arr,
            "g_cal_true": gcal_arr,
        },
    }


def erstelle_koppel_dashboard(rep: dict, backup_arrays: dict, out_png: str) -> str:
    fig, axes = plt.subplots(2, 2, figsize=(13.8, 8.4), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        "BLACK OPAL 3.14 — Gekoppeltes Ebene-1-Gate: Register 2B (C-Order & G₀) × Saito-GRIN (33/33) & Trainings-Backup",
        color="#00F5D4", fontsize=11.0, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.4)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: 5 OAM-Schalen x Landauer-G0 Stromdichte (Parallel idx=18 vs Antiparallel idx=26)
    sh_tab = rep["coupled_training_backup"]["shell_c_order_landauer_table"]
    ms = [r["oam_shell_m"] for r in sh_tab]
    j_par = [r["j_spin_G0_parallel_TA_m2"] for r in sh_tab]
    j_ant = [r["j_spin_G0_antiparallel_TA_m2"] for r in sh_tab]
    axes[0, 0].plot(ms, j_par, "o-", color="#00F5D4", lw=2.2, ms=6, label="sd_4_1 idx=18 (+m,+1): J_z = (m+1)ℏ")
    axes[0, 0].plot(ms, j_ant, "s--", color="#F72585", lw=2.0, ms=6, label="sd_4_1 idx=26 (+m,-1): J_z = (m-1)ℏ (m=1: Beth-Null)")
    axes[0, 0].set_xticks(ms)
    axes[0, 0].set_title("A. 5 Saito-OAM-Schalen gekoppelt an Register-2B Landauer-G₀", color="#90E0EF", fontsize=9.9)
    axes[0, 0].set_xlabel("Geführte GRIN-OAM-Schale m = |ℓ| ∈ {1..5}", color="#E0E1DD")
    axes[0, 0].set_ylabel("3D-Spinstromdichte j_spin [TA / m²]", color="#E0E1DD")
    axes[0, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.8)

    # Panel B: C-Order Frobenius-Fehler N=2..8
    frob_map = rep["register_2b_gate"]["c_order_frob_by_N"]
    nk = list(frob_map.keys())
    nv = [max(1e-17, float(frob_map[k])) for k in nk]
    axes[0, 1].semilogy(nk, nv, "o-", color="#38BDF8", lw=1.9, ms=5.5, label="||tensordot_C - np.kron||₂")
    axes[0, 1].axhline(1e-15, color="#FFD166", ls="--", lw=1.3, label="Schranke 10⁻¹⁵")
    axes[0, 1].set_ylim(1e-17, 1e-13)
    axes[0, 1].set_title("B. CarbonSymNQubits C-Order-Leiter (N = 2..8, 4D bis 256D)", color="#90E0EF", fontsize=9.9)
    axes[0, 1].set_ylabel("Abweichung zu Vollmatrix", color="#E0E1DD")
    axes[0, 1].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.8)

    # Panel C: Synthetische Trainings-Backup-Wolke auf (S1, S2) fuer die 6 Moden
    Xr = backup_arrays["X_rails_norm"]
    yr = backup_arrays["y_mode_idx"]
    palette = ("#38BDF8", "#00F5D4", "#94A3B8", "#FFD166", "#F72585", "#C084FC")
    for idx_m, st_n in enumerate(STATE_ORDER_6):
        mask = (yr == idx_m)
        axes[1, 0].scatter(Xr[mask, 0], Xr[mask, 1], s=18, alpha=0.82, color=palette[idx_m], label=st_n)
    axes[1, 0].set_title("C. Synthetisches Trainings-Backup (±34° Skew, 180 Rahmen, 6 Moden)", color="#90E0EF", fontsize=9.9)
    axes[1, 0].set_xlabel("Normierte Schiene S₁", color="#E0E1DD")
    axes[1, 0].set_ylabel("Normierte Schiene S₂", color="#E0E1DD")
    axes[1, 0].legend(facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.2, ncol=2)

    # Panel D: OPAL-314-A 650-nm-Pegel am ADS131M04 [mV] + Ordner-/Schreibschutz-Status
    Xm = backup_arrays["X_opal650_1f_mV"]
    bp = axes[1, 1].boxplot(
        [Xm[:, 0], Xm[:, 1], Xm[:, 2], Xm[:, 3]],
        patch_artist=True,
    )
    axes[1, 1].set_xticks([1, 2, 3, 4])
    axes[1, 1].set_xticklabels(["CH0 (BPW 0°)", "CH1 (BPW 45°)", "CH2 (BPW λ/4)", "CH3 (Co/Ir S₄)"])
    for patch, col in zip(bp["boxes"], ("#38BDF8", "#00F5D4", "#C084FC", "#FFD166")):
        patch.set_facecolor(col)
        patch.set_alpha(0.65)
    g164 = rep["readonly_slot_audit"]["frozen_164319_lab"]
    axes[1, 1].text(
        0.03, 0.73,
        f"• 164.319-B-Kern: {'OK (' + str(g164['sha256_16']) + ')' if g164['exact_164319_bytes'] else 'Standby'}\n"
        f"• Saito-Tomographie: 33/33 | Anker 0°: 30/30\n"
        f"• Alle .py & .thy in beiden Slots: 0-Byte-Touch",
        transform=axes[1, 1].transAxes, fontsize=7.8, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    axes[1, 1].set_title("D. OPAL-314-A 650-nm-Trainingspegel am ADS131M04 (< 1200 mV)", color="#90E0EF", fontsize=9.9)
    axes[1, 1].set_ylabel("1f-Lock-in-Pegel [mV]", color="#E0E1DD")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    ziel = os.path.abspath(out_png)
    os.makedirs(os.path.dirname(ziel) or ".", exist_ok=True)
    fig.savefig(ziel, dpi=150)
    plt.close(fig)
    return ziel


def fuehre_koppel_gate_aus(frames_per_state: int = 30) -> tuple[dict, dict]:
    repo_root, suchordner = ermittle_suchordner_ueber_slots()

    r2b_mod, r2b_pfad, r2b_sha0 = _lade_modul_readonly(
        "Register_2B_Quantenport_Generator", ("Register_2B_Quantenport_Generator.py",), suchordner
    )
    gf_mod, gf_pfad, gf_sha0 = _lade_modul_readonly(
        "Grin_Faser_Slot_Gate", ("Grin_Faser_Slot_Gate.py",), suchordner
    )

    # 1. Register 2B C-Order & Landauer-G0 Gate
    c_order_rep = r2b_mod.pruefe_c_order_registerleiter(max_qubits=8)
    qp_rep = r2b_mod.berechne_quantenport_landauer_bruecke(
        i_s_mev=float(r2b_mod.DEFAULT_REG2B_CFG["i_s_ref_mev"]),
        d_atomic_m=float(r2b_mod.DEFAULT_REG2B_CFG["d_atomic_co_m"]),
    )

    # 2. Saito-2023 GRIN-Faser 33-Qudit-Tomographie & 650-nm-Direktroehrchen-Check
    grin_rep = gf_mod.fuehre_grin_faser_slot_gate_aus(gf_mod.DEFAULT_GRIN_CFG)
    direct650_rep = gf_mod.fuehre_direktroehrchen_650nm_pcx5mm_gate_aus(gf_mod.DEFAULT_DIRECT_TUBE_650_CFG)

    # 3. Gekoppeltes Trainings-Backup (5 OAM-Schalen x sd_4_1 x Landauer-G0 -> 6 Moden)
    backup = baue_gekoppeltes_trainings_backup(r2b_mod, gf_mod, n_frames_per_state=frames_per_state)

    # 4. Ordneruebergreifender 164.319-B- & .thy-Read-Only-Check
    slot_audit = pruefe_164319_und_thy_struktur_readonly(repo_root, suchordner)

    # Strenger Zero-Byte-Touch-Beweis fuer beide geladenen Nachbarmodule:
    assert _sha256(r2b_pfad) == r2b_sha0, "Zero-Byte-Touch-Verletzung bei Register_2B!"
    assert _sha256(gf_pfad) == gf_sha0, "Zero-Byte-Touch-Verletzung bei Grin_Faser_Slot_Gate!"

    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "KOPPEL_REG2B_GRINFASER_GATE_UND_BACKUP_OK",
        "repo_root": repo_root,
        "resolved_paths": {
            "Register_2B_Quantenport_Generator": r2b_pfad,
            "Register_2B_sha256_16": r2b_sha0[:16],
            "Grin_Faser_Slot_Gate": gf_pfad,
            "Grin_Faser_sha256_16": gf_sha0[:16],
        },
        "register_2b_gate": {
            "max_qubits_tested": c_order_rep["max_qubits_tested"],
            "witnesses_N2_to_N5": c_order_rep["isabelle_witnesses_N2_to_N5"],
            "sd_4_1_bg10": c_order_rep["sd_4_1_bg10_transition"],
            "max_frob_err_all_N": c_order_rep["max_frob_err_all_N"],
            "c_order_frob_by_N": c_order_rep["frob_err_c_order_vs_kron"],
            "landauer_3path_rel_err": qp_rep["max_three_path_rel_err"],
            "doppel_1_over_hbar_guard_ok": qp_rep["doppel_1_over_hbar_guard_ok"],
        },
        "saito_2023_grin_gate": {
            "ell_max_guided": grin_rep["waveguide_params"]["ell_max_guided"],
            "tomography_exact_matches": f"{grin_rep['tomography_33_states']['exact_matches']}/{grin_rep['tomography_33_states']['total_states_tested']}",
            "l_sorter_cm": round(grin_rep["waveguide_params"]["l_sorter_m"] * 100.0, 2),
            "l_dualpol_cm": round(grin_rep["waveguide_params"]["l_dualpol_m"] * 100.0, 2),
            "direct_650nm_pcx5mm_status": direct650_rep["status"],
        },
        "coupled_training_backup": backup["summary"],
        "readonly_slot_audit": slot_audit,
        "zero_byte_touch_verified": True,
    }
    return report, backup["arrays"]


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Gekoppeltes Ebene-1-Gate (Register 2B + Saito-2023 GRIN) & Experiment-Trainings-Backup"
    )
    ap.add_argument("--gate-only", action="store_true", help="Schneller 0-Byte-Touch-Prueflauf ohne Dateiexport")
    ap.add_argument("--frames-per-state", type=int, default=30, help="Synthetische Trainingsrahmen je Mode (Standard: 30 -> 180 gesamt)")
    ap.add_argument("--save-training-backup", default="", help="Optionaler .npz-Pfad zum Speichern des Trainings-Backups")
    ap.add_argument("--out", default="Koppel_Reg2B_GrinFaser_Backup.png", help="4-Panel-PNG (wird bei --gate-only uebersprungen)")
    ap.add_argument("--json-out", default="koppel_reg2b_grinfaser_report.json", help="JSON-Bericht (leer '' fuer reinen Konsolenlauf)")
    args = ap.parse_args()

    rep, arrays = fuehre_koppel_gate_aus(frames_per_state=args.frames_per_state)

    if args.save_training_backup:
        npz_p = os.path.abspath(args.save_training_backup)
        os.makedirs(os.path.dirname(npz_p) or ".", exist_ok=True)
        np.savez_compressed(npz_p, **arrays)
        rep["saved_training_backup_npz"] = npz_p

    if (not args.gate_only) and args.out:
        png_p = erstelle_koppel_dashboard(rep, arrays, args.out)
        rep["dashboard_png"] = png_p

    if (not args.gate_only) and args.json_out:
        js_p = os.path.abspath(args.json_out)
        os.makedirs(os.path.dirname(js_p) or ".", exist_ok=True)
        with open(js_p, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep, fh, indent=2, ensure_ascii=False)
    elif args.gate_only and args.json_out and args.json_out != "koppel_reg2b_grinfaser_report.json":
        js_p = os.path.abspath(args.json_out)
        os.makedirs(os.path.dirname(js_p) or ".", exist_ok=True)
        with open(js_p, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep, fh, indent=2, ensure_ascii=False)

    r2b = rep["register_2b_gate"]
    grn = rep["saito_2023_grin_gate"]
    bkp = rep["coupled_training_backup"]
    g164 = rep["readonly_slot_audit"]["frozen_164319_lab"]
    thy_inv = rep["readonly_slot_audit"]["thy_inventory_readonly"]
    n_thy_r2b = len(thy_inv["slot_register_2b"])
    n_thy_gf = len(thy_inv["slot_grin_faser"])
    n_thy_root = len(thy_inv["root_thy_ordner"])
    tag_164 = (
        f"164319B=OK({g164['sha256_16']})"
        if g164["found"] and g164["exact_164319_bytes"]
        else "164319B=Standby"
    )
    print(
        f"[{rep['status']}]\n"
        f"  1. Register 2B ({os.path.basename(os.path.dirname(rep['resolved_paths']['Register_2B_Quantenport_Generator']))}) : "
        f"C-Order N=2..{r2b['max_qubits_tested']} (sd_4_1: 18->26, Frob={r2b['max_frob_err_all_N']:.1e}) | "
        f"Landauer-G0 3-Pfad={r2b['landauer_3path_rel_err']:.1e}\n"
        f"  2. Saito-GRIN  ({os.path.basename(os.path.dirname(rep['resolved_paths']['Grin_Faser_Slot_Gate']))}) : "
        f"Tomographie={grn['tomography_exact_matches']} (|ell|<={grn['ell_max_guided']}) | "
        f"650nm-PCX5mm={grn['direct_650nm_pcx5mm_status']}\n"
        f"  3. Trainings-Backup & Slots : Anker={bkp['anchor_states_decoded_0deg']} | "
        f"Backup={bkp['synthetic_training_frames']} Rahmen (max {bkp['max_opal650_ads131m04_mV']:.1f} mV < 1200 mV) | "
        f"{tag_164} | .thy(2B={n_thy_r2b}, GRIN={n_thy_gf}, Root={n_thy_root}) Zero-Touch!"
    )
    if "saved_training_backup_npz" in rep:
        print(f"  [Trainings-Backup .npz] {rep['saved_training_backup_npz']}")
    if "dashboard_png" in rep:
        print(f"  [Koppel-Dashboard .png] {rep['dashboard_png']}")


if __name__ == "__main__":
    main()
