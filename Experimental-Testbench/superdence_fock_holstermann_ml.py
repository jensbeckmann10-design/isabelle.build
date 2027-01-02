#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
EIGENSTAENDIGE ERWEITERUNG (SCHRITT 5) — 10-REGISTER-FOCK-SUPERDENCE-BRUECKE,
HOLSTERMANN-ReLU-MACHINE-LEARNING & AUTONOME LASER-SAGNAC-JUSTAGE
Datei: superdence_fock_holstermann_ml.py

Deckt den bisher offenen Schlussteil von Superdence_Coding.thy (10-Register-
Raum `mixed_10_mem` mit Fock-Moden + Teil-6-`pure_state_eq`-Gesetze) komplett
eigenstaendig ab und verbindet ihn mit Machine Learning auf Basis von Jan
Holstermanns ReLU-Netzwerktheorie sowie einer geschlossenen Laser-/Optiktisch-
Justageschleife auf den 4 physischen Co/Ir-Streifen:

  1. 10-Register-Fock-Raum (`sd_10_registers_with_fock_modes`) & Teil 6:
     - Gemischter Tensor `bit x bit x nat x bit x bit x nat x bit x bit x nat x bit`
       mit Alice = Achse 9, Bob = Achse 1, 5 Zuschauer-Qubits (0, 3, 4, 6, 7)
       und 3 bosonischen Fock-Moden (2, 5, 8) der Cutoff-Dimension D_Fock
       (Standard D_Fock = 5 -> 16.000 komplexe Amplituden).
     - Prueft Ket-Zeugen, kohaerente Glauber- & Two-Mode-Squeezed-Fock-Zuschauer,
       Kommutativitaet der 14.9-cm-GRIN-Faser mit der Fock-Gram-Partialspur,
       `superdence_split`, `swap_AB_pure_state` und `five_qubit_nested_reorder`
       inkl. Live-1-Takt-Dekodierung auf allen 4 physischen Co/Ir-Streifen.

  2. Machine Learning I — `swap_AB`-aequivarianter Holstermann-ReLU-Klassifikator:
     - Trainiert (reines NumPy-Adam + Cross-Entropy, ohne externe ML-Pakete) ein
       Z_2-/`swap_AB`-aequivariantes 2-Schicht-ReLU-Netzwerk mit physikalischen
       Co/Ir-Spindioden-Features aus Lemma 6.2 (Quadrierer sigma_h) und Lemma 6.3
       (1-Takt-4-Quadranten-Multiplizierer) gegen Sagnac-Phasenskew & Fock-Rauschen.

  3. Machine Learning II — Datengetriebener PWA-Wootters-Verschraenkungs-Regressor,
     live kompiliert ueber Jan Holstermanns Theorem 1.11 & Theorem 1.12:
     - Lernt aus verrauschten, Fock-gesaettigten 4D-Werner-Messungen die nichtglatte
       Invers-Saettigungs-Concurrence rund um den Peres-Horodecki-Knick p = 1/3 als
       stetiges 6-Regionen-ReLU-Spline (inkl. flacher Totzone -> Fall 1.2 + Fall 1.1)
       und fuehrt das gelernte Modell direkt ueber Theorem 1.11 (Breite-3-Kacheln)
       und Theorem 1.12 (4-Schienen-S_3-Summierer) auf dem Co/Ir-Bus aus.

  4. Autonome geschlossene Laser- & Sagnac-Justageschleife (Optiktisch-Loop):
     - Regelt einen dejustierten 1550-nm-Faserstrahl (lateraler Beam-Walk dx mit
       anomalem Nernst-Leck + Sagnac-HWP-Phasenfehler dtheta) autonom ueber
       Beth-Null-ANKER und 4-Schienen-Bell-Kontrast in < 15 Schritten ein.

Keine Zwischen-JSON noetig: Importiert Spinmodul.py, Planck.py,
Grin_Faser_Slot_Gate.py, co_ir_strip_node.py, holstermann_4rail_arithmetic.py
und tensor_mbob_4rail_analyzer.py strikt lesend (6-fach SHA-256-ueberwacht).
=============================================================================
"""

import argparse
import datetime
import hashlib
import importlib.util
import json
import math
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

import numpy as np

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt


def _sha256(pfad: str) -> str:
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _lade_modul(name: str, kandidaten: tuple):
    if isinstance(kandidaten, str):
        kandidaten = (kandidaten,)
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    p1 = os.path.dirname(basis)
    p2 = os.path.dirname(p1)
    p3 = os.path.dirname(p2)
    suchordner = []
    for d in (basis, p1, p2, p3, os.getcwd()):
        ad = os.path.abspath(d)
        if os.path.isdir(ad) and ad not in suchordner:
            suchordner.append(ad)
    for datei in kandidaten:
        for d in suchordner:
            pfad = os.path.join(d, datei)
            if os.path.isfile(pfad):
                if name in sys.modules:
                    return sys.modules[name], pfad
                spec = importlib.util.spec_from_file_location(name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[name] = mod
                spec.loader.exec_module(mod)
                return mod, pfad
    raise FileNotFoundError(f"Keines der Module {kandidaten} in {suchordner} gefunden.")


# =============================================================================
# 1. 10-REGISTER-FOCK-RAUM (mixed_10_mem) & TEIL-6-PURE-STATE-GESETZE
# =============================================================================
def _coherent_fock_vec(alpha: complex, d_fock: int) -> np.ndarray:
    """Abgeschnittener kohaerenter Glauber-Laserzustand |alpha> in der Fock-Basis {|0>..|D-1>}."""
    ns = np.arange(int(d_fock), dtype=float)
    amps = np.array([(alpha ** int(n)) / math.sqrt(math.factorial(int(n))) for n in ns], dtype=complex)
    return amps / max(1e-30, float(np.linalg.norm(amps)))


def _two_mode_squeezed_fock_mat(r_squeeze: float, phase_rad: float, d_fock: int) -> np.ndarray:
    """Zwei-Moden-gequetschtes Vakuum (TMSV) Sum_n tanh^n(r) exp(i n phi) |n, n> auf Fock-Achsen (5, 8)."""
    mat = np.zeros((int(d_fock), int(d_fock)), dtype=complex)
    th = math.tanh(float(r_squeeze))
    for n in range(int(d_fock)):
        mat[n, n] = (th ** n) * np.exp(1j * n * float(phase_rad))
    return mat / max(1e-30, float(np.linalg.norm(mat)))


def baue_verschraenkten_10register_fock_zustand(d_fock: int = 5, seed: int = 20261222):
    """
    Erzeugt einen verschraenkten Zustand im 10-Register-Raum aus Superdence_Coding.thy:
      mixed_10_mem = bit x bit x nat x bit x bit x nat x bit x bit x nat x bit
      Shape: (2, 2, D_fock, 2, 2, D_fock, 2, 2, D_fock, 2)
      M_Alice = Achse 9, M_Bob = Achse 1,
      Zuschauer-Qubits = (0, 3, 4, 6, 7), Fock-Zuschauermoden = (2, 5, 8).
    """
    rng = np.random.default_rng(seed)
    df = int(d_fock)
    shape_10 = (2, 2, df, 2, 2, df, 2, 2, df, 2)

    coh_0 = _coherent_fock_vec(0.92 * np.exp(1j * 0.35), df)
    coh_1 = _coherent_fock_vec(-0.68 * np.exp(-1j * 0.25), df)
    tmsv_a = _two_mode_squeezed_fock_mat(0.58, 0.30, df)
    tmsv_b = _two_mode_squeezed_fock_mat(0.36, -0.45, df)

    q_sub_a = rng.normal(size=(2, 2, 2, 2)) + 1j * rng.normal(size=(2, 2, 2, 2))
    q_sub_b = rng.normal(size=(2, 2, 2, 2)) + 1j * rng.normal(size=(2, 2, 2, 2))
    q_sub_a /= np.linalg.norm(q_sub_a)
    q_sub_b /= np.linalg.norm(q_sub_b)

    # Zuschauer-Kern auf (q0, n2, q3, q4, n5, q6, q7, n8) -> Form (2, df, 2, 2, df, 2, 2, df)
    spec_core = np.zeros((2, df, 2, 2, df, 2, 2, df), dtype=complex)
    spec_core[0] = np.einsum("a,ijkl,bc->aijbklc", coh_0, q_sub_a, tmsv_a)
    spec_core[1] = np.einsum("a,ijkl,bc->aijbklc", coh_1, q_sub_b, tmsv_b)
    spec_core /= np.linalg.norm(spec_core)

    # Einbetten in alle 10 Register inkl. orthogonalem |1,1>_(A,B)-Anteil gamma (wie sd_3_1_psi_global)
    T_10 = np.zeros(shape_10, dtype=complex)
    # (M_Bob=0, M_Alice=0) mit Gewicht sqrt(0.78), plus orthogonale Zweige (1,1) und (0,1)
    T_10[:, 0, :, :, :, :, :, :, :, 0] = math.sqrt(0.78) * spec_core
    T_10[:, 1, :, :, :, :, :, :, :, 1] = math.sqrt(0.14) * np.conj(spec_core)
    T_10[:, 1, :, :, :, :, :, :, :, 0] = math.sqrt(0.08) * spec_core

    # Mittlere Fock-Photonenzahl <n2 + n5 + n8> auf dem projizierten |0,0>_(A,B)-Zuschauerzweig
    psi_00 = T_10[:, 0, :, :, :, :, :, :, :, 0]
    w_00 = float(np.real(np.vdot(psi_00, psi_00)))
    n_grid = np.arange(df, dtype=float)
    prob_n2 = np.sum(np.abs(psi_00) ** 2, axis=(0, 2, 3, 4, 5, 6, 7)) / w_00
    prob_n5 = np.sum(np.abs(psi_00) ** 2, axis=(0, 1, 2, 3, 5, 6, 7)) / w_00
    prob_n8 = np.sum(np.abs(psi_00) ** 2, axis=(0, 1, 2, 3, 4, 5, 6)) / w_00
    mean_n_fock = float(np.sum(n_grid * (prob_n2 + prob_n5 + prob_n8)))

    return T_10, {
        "shape_10": list(shape_10),
        "total_hilbert_dim": int(np.prod(shape_10)),
        "spectator_columns_4xM": int(np.prod(shape_10) // 4),
        "projected_spectator_weight_w00": round(w_00, 6),
        "mean_fock_photon_number_n2_n5_n8": round(mean_n_fock, 5),
    }


def _lift_general_axes(tm4_mod, T: np.ndarray, M_op: np.ndarray, axes_tuple: tuple[int, ...]) -> np.ndarray:
    """Allgemeines C-Order-Register-Lifting fuer k-Qubit-Operatoren (z.B. k=3 in five_qubit_nested_reorder)."""
    folded = tm4_mod.tens2mat(T, row=axes_tuple)
    return tm4_mod.mat2tens(M_op @ folded, T.shape, row=axes_tuple)


def pruefe_10register_fock_und_pure_state_eq(analyzer, tm4_mod, d_fock: int = 5) -> dict:
    """
    Verifiziert den Schlussteil von Superdence_Coding.thy (mixed_10_mem + Teil 6)
    und speist den 10-Register-Fock-Zustand live in alle 4 physischen Co/Ir-Streifen ein.
    """
    df = max(5, int(d_fock))
    shape_10 = (2, 2, df, 2, 2, df, 2, 2, df, 2)
    ax_a, ax_b = 9, 1  # M_Alice = Achse 9, M_Bob = Achse 1

    # 1a. Exakter Basisket-Satz `lemma sd_10_registers_with_fock_modes`
    #     ket (q0, 0, n2, q3, q4, n5, q6, q7, n8, 0) -> ket (q0, b2, n2, q3, q4, n5, q6, q7, n8, b1)
    q0, n2, q3, q4, n5, q6, q7, n8 = 1, 3, 0, 1, 1, 1, 0, 4
    ket_in = np.zeros(shape_10, dtype=complex)
    ket_in[q0, 0, n2, q3, q4, n5, q6, q7, n8, 0] = 1.0

    max_ket_err = 0.0
    for (b1, b2), (_, m_al) in tm4_mod.ALICE_SUPERDENCE_GATES.items():
        t_out = tm4_mod.tmprod(
            tm4_mod.lift_AB(
                tm4_mod.tmprod(tm4_mod.lift_AB(ket_in, tm4_mod.M_PREP_4, ax_a, ax_b), [m_al], [ax_a]),
                tm4_mod.CNOT4, ax_a, ax_b,
            ),
            [tm4_mod.H2], [ax_a],
        )
        ket_exp = np.zeros(shape_10, dtype=complex)
        ket_exp[q0, b2, n2, q3, q4, n5, q6, q7, n8, b1] = 1.0
        max_ket_err = max(max_ket_err, float(np.linalg.norm(t_out - ket_exp)))
    assert max_ket_err < 1e-14

    # 1b. Verschraenkter 10-Register-Fock-Zustand (Glauber + TMSV) -> Homomorphie, GRIN-Spur & 4-Schienen-Hardware
    T_10, fock_meta = baue_verschraenkten_10register_fock_zustand(d_fock=df)
    max_frob_10_hom = 0.0
    max_grin_ptrace_comm_err = 0.0
    fock_hw_4cases = {}

    for (b1, b2), (bell_name, m_al) in tm4_mod.ALICE_SUPERDENCE_GATES.items():
        t_bell_10 = tm4_mod.tmprod(tm4_mod.lift_AB(T_10, tm4_mod.M_PREP_4, ax_a, ax_b), [m_al], [ax_a])
        t_step_10 = tm4_mod.tmprod(tm4_mod.lift_AB(t_bell_10, tm4_mod.CNOT4, ax_a, ax_b), [tm4_mod.H2], [ax_a])
        t_hom_10 = tm4_mod.lift_AB(T_10, tm4_mod.M_BOB_4 @ np.kron(m_al, tm4_mod.I2) @ tm4_mod.M_PREP_4, ax_a, ax_b)
        max_frob_10_hom = max(max_frob_10_hom, float(np.linalg.norm(t_step_10 - t_hom_10)))

        # Beweis: GRIN-Propagation vor Partialspur == GRIN-Propagation auf der Fock-Gram-Partialspur
        rho4_ab = tm4_mod.gram_ptrace_AB(t_bell_10, ax_a, ax_b)
        rho4_after_lift = tm4_mod.gram_ptrace_AB(tm4_mod.lift_AB(t_bell_10, analyzer.U_grin_4, ax_a, ax_b), ax_a, ax_b)
        rho4_after_mat = analyzer.U_grin_4 @ rho4_ab @ analyzer.U_grin_4.conj().T
        max_grin_ptrace_comm_err = max(max_grin_ptrace_comm_err, float(np.linalg.norm(rho4_after_lift - rho4_after_mat)))

        # Live-1-Takt-Hardwareauswertung auf allen 4 physischen Co/Ir-Streifen
        hw_res = analyzer.messe_zustand_4schienen(
            rho4_ab, gamma_env=0.68, seebeck_extra_uV=75.0, rng=None
        )
        assert hw_res["clock_cycles"] == 1 and hw_res["active_physical_strips"] == 4
        assert hw_res["decoded_state"] == bell_name and hw_res["superdence_bits"] == [b1, b2]
        assert abs(hw_res["spectator_norm_sq_true"] - fock_meta["projected_spectator_weight_w00"]) < 1e-6
        fock_hw_4cases[f"msg_{b1}{b2}"] = {
            "expected_bell": bell_name,
            "decoded_state": hw_res["decoded_state"],
            "superdence_bits": hw_res["superdence_bits"],
            "rails_norm": hw_res["rails_norm"],
            "spectator_fock_weight_true": hw_res["spectator_norm_sq_true"],
            "rail4_scale_measured": hw_res["spectator_total_scale_est"],
            "concurrence_rank4": hw_res["concurrence_bell_diagonal_rank4"],
        }

    assert max_frob_10_hom < 1e-13 and max_grin_ptrace_comm_err < 1e-13

    # 1c. Teil 6 (`Registers.Pure_States` & `by pure_state_eq`):
    # (i) `superdence_split_via_pure_state_eq` & (ii) `swap_AB_pure_state` auf dem 10-Register-Fock-Tensor:
    ket0_1q = np.array([[1.0], [0.0]], dtype=complex)
    max_split_err = 0.0
    max_swap_ab_tensor_err = 0.0
    for b1 in (0, 1):
        for b2 in (0, 1):
            kb1 = np.array([[1.0 - b1], [float(b1)]], dtype=complex)
            kb2 = np.array([[1.0 - b2], [float(b2)]], dtype=complex)
            butt_b1 = kb1 @ ket0_1q.conj().T
            butt_b2 = kb2 @ ket0_1q.conj().T
            butt_b12 = np.kron(kb1, kb2) @ np.kron(ket0_1q, ket0_1q).conj().T
            butt_b21 = np.kron(kb2, kb1) @ np.kron(ket0_1q, ket0_1q).conj().T

            t_pair_ab = tm4_mod.lift_AB(T_10, butt_b12, ax_a, ax_b)
            t_split_ab = tm4_mod.tmprod(tm4_mod.tmprod(T_10, [butt_b2], [ax_b]), [butt_b1], [ax_a])
            t_swap_ba = tm4_mod.lift_AB(T_10, butt_b21, ax_b, ax_a)

            max_split_err = max(max_split_err, float(np.linalg.norm(t_pair_ab - t_split_ab)))
            max_swap_ab_tensor_err = max(max_swap_ab_tensor_err, float(np.linalg.norm(t_pair_ab - t_swap_ba)))

    assert max_split_err < 1e-14 and max_swap_ab_tensor_err < 1e-14

    # (ii-b) Vollprotokoll auf vertauschten Registern (B=1, A=9) liefert |b2, b1> in (A=9, B=1) (`sd_2_0` vs `sd_0_2`):
    _, m_01 = tm4_mod.ALICE_SUPERDENCE_GATES[(0, 1)]
    t_prot_ba_01 = tm4_mod.lift_AB(T_10, tm4_mod.M_BOB_4 @ np.kron(m_01, tm4_mod.I2) @ tm4_mod.M_PREP_4, ax_b, ax_a)
    rho_prot_ba_in_ab = tm4_mod.gram_ptrace_AB(t_prot_ba_01, ax_a, ax_b)
    probs_ba_in_ab = np.real(np.diag(rho_prot_ba_in_ab)) / float(np.real(np.trace(rho_prot_ba_in_ab)))
    assert abs(float(probs_ba_in_ab[2 * 1 + 0]) - 1.0) < 1e-13  # (0,1) auf (B,A) -> |1,0> auf (A,B)!

    # (ii-c) Physische Z_2-Schienenspiegelung R_12(S_1,S_2,S_3,S_4) = (-S_1,-S_2,S_3,S_4) unter Alices ZX-Komplement (0,1)<->(1,0):
    _, m_10 = tm4_mod.ALICE_SUPERDENCE_GATES[(1, 0)]
    t_ab_01 = tm4_mod.tmprod(tm4_mod.lift_AB(T_10, tm4_mod.M_PREP_4, ax_a, ax_b), [m_01], [ax_a])
    t_ab_10 = tm4_mod.tmprod(tm4_mod.lift_AB(T_10, tm4_mod.M_PREP_4, ax_a, ax_b), [m_10], [ax_a])
    hw_ab_01 = analyzer.messe_zustand_4schienen(tm4_mod.gram_ptrace_AB(t_ab_01, ax_a, ax_b), gamma_env=0.72)
    hw_ab_10 = analyzer.messe_zustand_4schienen(tm4_mod.gram_ptrace_AB(t_ab_10, ax_a, ax_b), gamma_env=0.72)
    assert hw_ab_01["superdence_bits"] == [0, 1] and hw_ab_10["superdence_bits"] == [1, 0]
    r_01 = np.array(hw_ab_01["rails_norm"], dtype=float)
    r_10 = np.array(hw_ab_10["rails_norm"], dtype=float)
    swap_rail_involution_err = float(np.max(np.abs(np.array([-r_01[0], -r_01[1], r_01[2], r_01[3]]) - r_10)))
    assert swap_rail_involution_err < 1e-4

    # (iii) `lemma five_qubit_nested_reorder`:
    #       pure_state (P4; (P2; P1)) (|b1> x (|q2> x |b2>)) == pure_state ((P1; P4); P2) ((|b2> x |b1>) x |q2>)
    rng5 = np.random.default_rng(5421)
    T_5q = rng5.normal(size=(2, 2, 2, 2, 2)) + 1j * rng5.normal(size=(2, 2, 2, 2, 2))
    ket000 = np.zeros((8, 1), dtype=complex)
    ket000[0, 0] = 1.0
    max_nested_5q_err = 0.0
    for b1 in (0, 1):
        for q2 in (0, 1):
            for b2 in (0, 1):
                kb1 = np.array([[1.0 - b1], [float(b1)]], dtype=complex)
                kq2 = np.array([[1.0 - q2], [float(q2)]], dtype=complex)
                kb2 = np.array([[1.0 - b2], [float(b2)]], dtype=complex)
                op_lhs_8 = np.kron(kb1, np.kron(kq2, kb2)) @ ket000.conj().T
                op_rhs_8 = np.kron(np.kron(kb2, kb1), kq2) @ ket000.conj().T
                lhs_5q = _lift_general_axes(tm4_mod, T_5q, op_lhs_8, (4, 2, 1))
                rhs_5q = _lift_general_axes(tm4_mod, T_5q, op_rhs_8, (1, 4, 2))
                max_nested_5q_err = max(max_nested_5q_err, float(np.linalg.norm(lhs_5q - rhs_5q)))
    assert max_nested_5q_err < 1e-14

    return {
        "fock_cutoff_D": df,
        **fock_meta,
        "ket_lemma_sd_10_max_err": max_ket_err,
        "homomorphism_10reg_fock_frob_err": max_frob_10_hom,
        "grin_vs_fock_gram_ptrace_comm_err": max_grin_ptrace_comm_err,
        "pure_state_split_10reg_err": max_split_err,
        "swap_AB_10reg_tensor_err": max_swap_ab_tensor_err,
        "swap_AB_4rail_involution_hw_err": round(swap_rail_involution_err, 7),
        "five_qubit_nested_reorder_err": max_nested_5q_err,
        "live_4strip_fock_superdence_cases": fock_hw_4cases,
    }


# =============================================================================
# 2. MACHINE LEARNING I — Z_2-/swap_AB-AEQUIVARIANTER HOLSTERMANN-ReLU-DEKODER
#    (MIT PHYSIKALISCHEN SPINDIODEN-FEATURES AUS LEMMA 6.2 & LEMMA 6.3)
# =============================================================================
# Exakte Z_2-Bahnvertauschung R_12(S_1, S_2, S_3, S_4) = (-S_1, -S_2, S_3, S_4) auf STATE_ORDER:
#   0: Psi_plus_Beth (0,1)  <-> 4: Phi_minus_Hel (1,0)   [swap_AB-Nachrichtenpaar!]
#   1: Psi_minus_Beth (1,1) <-> 3: Phi_plus_Hel (0,0)
#   2: Beth_Gemisch         <-> 5: Hel_Gemisch
Z2_SWAP_PERM = np.array([4, 3, 5, 1, 0, 2], dtype=int)

IDEAL_RAILS_6 = np.array(
    [[ 0.0, +1.0, -1.0, 1.0],   # 0: Psi_plus_Beth
     [-1.0,  0.0, +1.0, 1.0],   # 1: Psi_minus_Beth
     [-0.5, +0.5,  0.0, 1.0],   # 2: Beth_Gemisch
     [+1.0,  0.0, +1.0, 1.0],   # 3: Phi_plus_Hel
     [ 0.0, -1.0, -1.0, 1.0],   # 4: Phi_minus_Hel
     [+0.5, -0.5,  0.0, 1.0]],  # 5: Hel_Gemisch
    dtype=float,
)


def _simuliere_fock_verzerrte_4schienen_stichprobe(
    n_per_class: int,
    skew_max_deg: float,
    noise_sigma: float,
    rng: np.random.Generator,
    fixed_skew_deg: float | None = None,
):
    """
    Erzeugt 4-Schienen-Messvektoren aus Fock-gekoppelten 10-Register-Zustaenden unter:
      - Sagnac-/GRIN-Wellenplatten-Phasenskew theta in der (S_1, S_2)-Interferenzebene,
      - mehrphotoniger bosonischer Fock-Saettigung (n_bar in [0.5, 4.5]),
      - sowie 1-Hz-Hall-/Barkhausen-Rauschen.
    """
    X_list, y_list = [], []
    for cls_idx in range(6):
        base = IDEAL_RAILS_6[cls_idx]
        for _ in range(int(n_per_class)):
            th_deg = float(rng.uniform(-skew_max_deg, skew_max_deg)) if fixed_skew_deg is None else float(fixed_skew_deg)
            th = math.radians(th_deg)
            c_t, s_t = math.cos(th), math.sin(th)
            s1_rot = c_t * base[0] - s_t * base[1]
            s2_rot = s_t * base[0] + c_t * base[1]
            s3_rot = base[2] * math.cos(0.35 * th)

            # Mehrphotonige Fock-Saettigung kappa(n_bar)
            n_bar = float(rng.uniform(0.5, 4.5))
            kap = 0.22 * (1.0 + 0.32 * n_bar)
            norm_sat = math.tanh(kap) / kap
            sat_fn = lambda u: (math.tanh(kap * u) / kap) / norm_sat

            r_noisy = np.array(
                [sat_fn(s1_rot) + float(rng.normal(0.0, noise_sigma)),
                 sat_fn(s2_rot) + float(rng.normal(0.0, noise_sigma)),
                 sat_fn(s3_rot) + float(rng.normal(0.0, noise_sigma)),
                 1.0 + float(rng.normal(0.0, 0.25 * noise_sigma))],
                dtype=float,
            )
            X_list.append(r_noisy)
            y_list.append(cls_idx)

    X_arr = np.array(X_list, dtype=float)
    y_arr = np.array(y_list, dtype=int)
    perm = rng.permutation(len(y_arr))
    return X_arr[perm], y_arr[perm]


def _starrer_1takt_schwellen_dekoder_batch(X_rails: np.ndarray, state_order: tuple) -> np.ndarray:
    """Klassischer unkalibrierter 1-Takt-Schwellendekoder (ohne ML & ohne Lemma-6.2/6.3-Features)."""
    code_map = {
        (0, 1, 0): state_order.index("Psi_plus_Beth"),
        (0, 0, 1): state_order.index("Psi_minus_Beth"),
        (0, 0, 0): state_order.index("Beth_Gemisch"),
        (1, 1, 0): state_order.index("Phi_plus_Hel"),
        (1, 0, 1): state_order.index("Phi_minus_Hel"),
        (1, 0, 0): state_order.index("Hel_Gemisch"),
    }
    preds = np.zeros(len(X_rails), dtype=int)
    for i, (s1, s2, _s3, _s4) in enumerate(X_rails):
        w_so = s1 + s2
        z_par = s1 - s2
        b0 = 1 if np.clip(0.5 * (1.0 + z_par), 0.0, 1.0) >= 0.5 else 0
        b1 = 1 if np.clip(+w_so, 0.0, 1.0) >= 0.5 else 0
        b2 = 1 if np.clip(-w_so, 0.0, 1.0) >= 0.5 else 0
        preds[i] = code_map.get((b0, b1, b2), 2)
    return preds


def _holstermann_spindioden_feature_map(alu, X_rails: np.ndarray) -> np.ndarray:
    """
    Hebt den 4-Schienen-Vektor (S_1, S_2, S_3, S_4) mit den realen Co/Ir-Spindioden-Operationen
    aus Jan Holstermanns Lemma 6.2 (Quadrierer sigma_h) & Lemma 6.3 (4-Quadranten-Produkt S_1*S_2)
    in den 8D-Merkmalsraum:
      Phi(r) = [S_1, S_2, S_3, S_4, sigma_h(S_1+S_2), sigma_h(S_1-S_2), S_1*S_2, sigma_h(S_3)]
    Beachte: 0.5*(sigma_h(S_1+S_2) + sigma_h(S_1-S_2)) == S_1^2 + S_2^2 ist exakt rotationsinvariant!
    """
    s1 = X_rails[:, 0]
    s2 = X_rails[:, 1]
    s3 = X_rails[:, 2]
    s4 = X_rails[:, 3]
    sq_wso = alu._surr_sq_op(s1 + s2)
    sq_zz = alu._surr_sq_op(s1 - s2)
    mul_12 = alu._surr_mul_op_4rail_pair(s1, s2)
    sq_s3 = alu._surr_sq_op(s3)
    return np.column_stack([s1, s2, s3, s4, sq_wso, sq_zz, mul_12, sq_s3])


class SwapEquivariantHolstermannReLUNet:
    """
    Z_2-/`swap_AB`-aequivariantes 2-Schicht-ReLU-Netzwerk (Breite 2 x 6 = 12 ReLUs = 4 Breite-3-Kacheln):
      f_Theta(r) = 0.5 * [ g_Theta(Phi(r)) + P_swap @ g_Theta(Phi(R_12(r))) ]
    Erfuellt konstruktionsbedingt exakt f_Theta(R_12(r)) == P_swap @ f_Theta(r).
    """

    def __init__(self, alu, hidden_width: int = 9, seed: int = 42):
        self.alu = alu
        self.in_dim = 8
        self.hid_dim = int(hidden_width)
        self.out_dim = 6
        rng = np.random.default_rng(seed)
        self.W1 = rng.normal(0.0, math.sqrt(2.0 / self.in_dim), size=(self.in_dim, self.hid_dim))
        self.b1 = np.zeros(self.hid_dim, dtype=float)
        self.W2 = rng.normal(0.0, math.sqrt(2.0 / self.hid_dim), size=(self.hid_dim, self.out_dim))
        self.b2 = np.zeros(self.out_dim, dtype=float)

    @staticmethod
    def _reflect_rails(X_rails: np.ndarray) -> np.ndarray:
        Xr = X_rails.copy()
        Xr[:, 0] = -Xr[:, 0]
        Xr[:, 1] = -Xr[:, 1]
        return Xr

    def _branch_forward(self, Phi: np.ndarray):
        Z1 = Phi @ self.W1 + self.b1
        H1 = np.maximum(0.0, Z1)
        out = H1 @ self.W2 + self.b2
        return Z1, H1, out

    def forward_logits(self, X_rails: np.ndarray) -> np.ndarray:
        Phi_a = _holstermann_spindioden_feature_map(self.alu, X_rails)
        Phi_b = _holstermann_spindioden_feature_map(self.alu, self._reflect_rails(X_rails))
        _, _, out_a = self._branch_forward(Phi_a)
        _, _, out_b = self._branch_forward(Phi_b)
        return 0.5 * (out_a + out_b[:, Z2_SWAP_PERM])

    def predict(self, X_rails: np.ndarray) -> np.ndarray:
        return np.argmax(self.forward_logits(X_rails), axis=1)


def trainiere_swap_aequivarianten_holstermann_relu_klassifikator(
    alu, state_order: tuple, epochs: int = 140
) -> dict:
    rng = np.random.default_rng(202605)
    X_tr, y_tr = _simuliere_fock_verzerrte_4schienen_stichprobe(160, skew_max_deg=40.0, noise_sigma=0.055, rng=rng)
    X_va, y_va = _simuliere_fock_verzerrte_4schienen_stichprobe(70, skew_max_deg=40.0, noise_sigma=0.055, rng=rng)

    Phi_tr_a = _holstermann_spindioden_feature_map(alu, X_tr)
    Phi_tr_b = _holstermann_spindioden_feature_map(alu, SwapEquivariantHolstermannReLUNet._reflect_rails(X_tr))

    net = SwapEquivariantHolstermannReLUNet(alu, hidden_width=9, seed=77)
    params = [net.W1, net.b1, net.W2, net.b2]
    m_adam = [np.zeros_like(p) for p in params]
    v_adam = [np.zeros_like(p) for p in params]
    lr, beta1, beta2, eps_ad, wd = 0.022, 0.9, 0.999, 1e-8, 1e-4

    batch_sz = 120
    step_t = 0
    loss_hist, val_acc_hist = [], []
    inv_perm = np.argsort(Z2_SWAP_PERM)

    for ep in range(int(epochs)):
        idx_perm = rng.permutation(len(y_tr))
        ep_loss = 0.0
        n_b = 0
        for s0 in range(0, len(y_tr), batch_sz):
            bi = idx_perm[s0:s0 + batch_sz]
            pa, pb, yb = Phi_tr_a[bi], Phi_tr_b[bi], y_tr[bi]
            bs = float(len(yb))

            z1_a, h1_a, out_a = net._branch_forward(pa)
            z1_b, h1_b, out_b = net._branch_forward(pb)
            logits = 0.5 * (out_a + out_b[:, Z2_SWAP_PERM])

            l_shift = logits - np.max(logits, axis=1, keepdims=True)
            exp_l = np.exp(l_shift)
            probs = exp_l / np.sum(exp_l, axis=1, keepdims=True)
            ce_loss = -float(np.mean(np.log(np.maximum(1e-15, probs[np.arange(len(yb)), yb]))))
            ep_loss += ce_loss
            n_b += 1

            dlogits = probs.copy()
            dlogits[np.arange(len(yb)), yb] -= 1.0
            dlogits /= bs

            dout_a = 0.5 * dlogits
            dout_b = 0.5 * dlogits[:, inv_perm]

            dW2 = h1_a.T @ dout_a + h1_b.T @ dout_b + wd * net.W2
            db2 = np.sum(dout_a + dout_b, axis=0)
            dh1_a = (dout_a @ net.W2.T) * (z1_a > 0.0)
            dh1_b = (dout_b @ net.W2.T) * (z1_b > 0.0)
            dW1 = pa.T @ dh1_a + pb.T @ dh1_b + wd * net.W1
            db1 = np.sum(dh1_a + dh1_b, axis=0)

            step_t += 1
            for idx_p, (p_arr, g_arr) in enumerate(zip(params, (dW1, db1, dW2, db2))):
                m_adam[idx_p] = beta1 * m_adam[idx_p] + (1.0 - beta1) * g_arr
                v_adam[idx_p] = beta2 * v_adam[idx_p] + (1.0 - beta2) * (g_arr ** 2)
                m_hat = m_adam[idx_p] / (1.0 - (beta1 ** step_t))
                v_hat = v_adam[idx_p] / (1.0 - (beta2 ** step_t))
                p_arr -= lr * m_hat / (np.sqrt(v_hat) + eps_ad)

        loss_hist.append(ep_loss / max(1, n_b))
        val_acc_hist.append(float(np.mean(net.predict(X_va) == y_va)) * 100.0)

    # Exakte Z_2 / swap_AB-Aequivarianz-Pruefung auf dem Validierungssatz:
    log_orig = net.forward_logits(X_va)
    log_refl = net.forward_logits(SwapEquivariantHolstermannReLUNet._reflect_rails(X_va))
    equivariance_err = float(np.max(np.abs(log_refl - log_orig[:, Z2_SWAP_PERM])))
    assert equivariance_err < 1e-14

    rigid_val_acc = float(np.mean(_starrer_1takt_schwellen_dekoder_batch(X_va, state_order) == y_va)) * 100.0
    ml_val_acc = val_acc_hist[-1]
    assert ml_val_acc > 96.5 and ml_val_acc > rigid_val_acc + 12.0

    # Skew-Winkel-Sweep 0..42 Grad: ML-ReLU+Spindiode vs. starrer 1-Takt-Schwellendekoder
    skew_grid = np.linspace(0.0, 42.0, 15)
    acc_ml_sweep, acc_rigid_sweep = [], []
    for sk_deg in skew_grid:
        Xs, ys = _simuliere_fock_verzerrte_4schienen_stichprobe(
            60, skew_max_deg=0.0, noise_sigma=0.045, rng=rng, fixed_skew_deg=float(sk_deg)
        )
        acc_ml_sweep.append(float(np.mean(net.predict(Xs) == ys)) * 100.0)
        acc_rigid_sweep.append(float(np.mean(_starrer_1takt_schwellen_dekoder_batch(Xs, state_order) == ys)) * 100.0)

    assert acc_ml_sweep[-1] > 94.0 and acc_rigid_sweep[-1] < 72.0

    return {
        "architecture": "Z2/swap_AB-Equivariant 2-Layer ReLU + Lemma 6.2/6.3 Co/Ir Spin-Diode Features (8 -> 2x9 ReLU -> 6)",
        "equivalent_holstermann_width3_tiles": 6,
        "epochs_trained": int(epochs),
        "final_cross_entropy_loss": round(loss_hist[-1], 5),
        "val_accuracy_holstermann_ml_pct": round(ml_val_acc, 2),
        "val_accuracy_rigid_threshold_pct": round(rigid_val_acc, 2),
        "accuracy_at_42deg_skew_ml_pct": round(acc_ml_sweep[-1], 2),
        "accuracy_at_42deg_skew_rigid_pct": round(acc_rigid_sweep[-1], 2),
        "exact_swap_AB_equivariance_max_err": equivariance_err,
        "_curves": {
            "loss_hist": np.array(loss_hist, dtype=float),
            "val_acc_hist": np.array(val_acc_hist, dtype=float),
            "skew_grid": skew_grid,
            "acc_ml_sweep": np.array(acc_ml_sweep, dtype=float),
            "acc_rigid_sweep": np.array(acc_rigid_sweep, dtype=float),
        },
    }


# =============================================================================
# 3. MACHINE LEARNING II — GELERNTES 6-REGIONEN-ReLU-SPLINE -> LIVE KOMPILIERT
#    AUF DEN 4-SCHIENEN-BUS PER HOLSTERMANN THEOREM 1.11 & THEOREM 1.12
# =============================================================================
def lerne_und_kompiliere_pwa_wootters_regressor_thm111_112(alu, h4_mod) -> dict:
    """
    Lernt aus verrauschten, Fock-gesaettigten 4D-Werner-Messungen die nichtglatte
    Wootters-Concurrence C(xi) rund um die Peres-Horodecki-Schwelle p = 1/3 als
    stetiges 6-Regionen-ReLU-Spline und kompiliert das gelernte ML-Modell direkt
    ueber Jan Holstermanns Theorem 1.11 (Breite-3-Kaskade) und Theorem 1.12
    (4-Schienen-S_3-Summierer) auf die physischen Co/Ir-Streifen!
    """
    rng = np.random.default_rng(202611)
    beta_sat = 2.6  # Mehrphotonige Fock-/Thermalsaettigung im Detektorpfad
    xi_of_p = lambda p_arr: np.log1p(beta_sat * p_arr) / math.log1p(beta_sat)
    p_of_xi = lambda xi_arr: (np.power(1.0 + beta_sat, xi_arr) - 1.0) / beta_sat
    c_true_of_xi = lambda xi_arr: np.maximum(0.0, 0.5 * (3.0 * p_of_xi(xi_arr) - 1.0))

    xi_crit_true = float(xi_of_p(1.0 / 3.0))  # ~0.4871 (> 1/3!)

    # Verrauschte Trainingsstichprobe {(xi_i, y_i)} aus 260 Schuss
    p_train = rng.uniform(0.0, 1.0, size=260)
    xi_train = np.clip(xi_of_p(p_train) + rng.normal(0.0, 0.012, size=260), 0.0, 1.0)
    y_train = np.clip(np.maximum(0.0, 0.5 * (3.0 * p_train - 1.0)) + rng.normal(0.0, 0.018, size=260), 0.0, 1.0)

    # Lernen der 5 inneren ReLU-Knickstellen + positiv-monotonen Knickgewichte (6 affine Regionen):
    #   C_hat(xi) = Sum_{k=0..4} w_k * ReLU(xi - knot_k), w_k > 0, a_left = 0.0 (exakte Totzone links!)
    best_loss = 1e18
    best_pwa = None
    for k0 in np.linspace(0.42, 0.54, 25):
        knots = np.array([k0, k0 + 0.11 * (1.0 - k0), k0 + 0.32 * (1.0 - k0), k0 + 0.58 * (1.0 - k0), k0 + 0.82 * (1.0 - k0)])
        Phi_k = np.maximum(0.0, xi_train[:, None] - knots[None, :])
        # Regularisierte nichtnegative Kleinste-Quadrate-Loesung (projizierter Gradientenabstieg)
        gram = Phi_k.T @ Phi_k + 1e-3 * np.eye(5)
        rhs = Phi_k.T @ y_train
        w = np.linalg.solve(gram, rhs)
        for _ in range(120):
            grad = gram @ w - rhs
            w = np.maximum(0.05, w - 0.004 * grad)
        pred = Phi_k @ w
        mse = float(np.mean((pred - y_train) ** 2))
        if mse < best_loss:
            best_loss = mse
            ys_knots = [float( np.sum(w * np.maximum(0.0, kv - knots)) ) for kv in knots]
            a_right = float(np.sum(w))
            best_pwa = {
                "xs": [round(float(kv), 6) for kv in knots],
                "ys": [round(float(yv), 6) for yv in ys_knots],
                "a_left": 0.0,
                "a_right": round(a_right, 6),
            }

    # Live-Hardware-Kompilierung des gelernten ML-Modells ueber Jan Holstermanns Theorem 1.11 & 1.12!
    w3_layers, w3_cases = h4_mod.kompiliere_pwa_in_breite3_kaskade(best_pwa)
    xi_eval = np.linspace(0.0, 1.0, 51)
    c_true_eval = c_true_of_xi(xi_eval)
    c_uncal_eval = np.maximum(0.0, 0.5 * (3.0 * xi_eval - 1.0))
    c_pwa_math = h4_mod.eval_pwa_1d(best_pwa, xi_eval)

    hw_112 = alu.evaluiere_thm1_12_4schienen_summierer(best_pwa, xi_eval, gamma_env=0.72, seebeck_extra_uV=65.0)
    hw_111 = alu.evaluiere_thm1_11_breite3_kaskade_zeitmultiplex(
        w3_layers, xi_eval, activation_mode="1clock_threshold", gamma_env=0.72, seebeck_extra_uV=65.0
    )

    rmse_uncal = float(np.sqrt(np.mean((c_uncal_eval - c_true_eval) ** 2)))
    rmse_hw_111 = float(np.sqrt(np.mean((hw_111["values"] - c_true_eval) ** 2)))
    rmse_hw_112 = float(np.sqrt(np.mean((hw_112["values"] - c_true_eval) ** 2)))
    hw_111_vs_112_diff = float(np.max(np.abs(hw_111["values"] - hw_112["values"])))
    false_pos_at_p1_3_uncal = float(np.maximum(0.0, 0.5 * (3.0 * xi_crit_true - 1.0)))
    false_pos_at_p1_3_ml = float(h4_mod.eval_pwa_1d(best_pwa, xi_crit_true))

    assert hw_111_vs_112_diff < 1e-4
    assert rmse_hw_111 < 0.020 and rmse_uncal > 6.0 * rmse_hw_111
    assert "Case_1.2_left_flat" in w3_cases

    return {
        "learned_pwa_6region_spec": best_pwa,
        "true_saturated_wootters_kink_xi": round(xi_crit_true, 5),
        "learned_first_knot_xi0": best_pwa["xs"][0],
        "thm1_11_compiled_width3_tiles": len(w3_layers),
        "thm1_11_inductive_cases_used": w3_cases,
        "thm1_11_bus_clock_cycles": hw_111["clock_cycles"],
        "thm1_12_bus_clock_cycles": hw_112["clock_cycles"],
        "rmse_uncalibrated_wootters": round(rmse_uncal, 5),
        "rmse_holstermann_thm1_11_hw": round(rmse_hw_111, 5),
        "rmse_holstermann_thm1_12_hw": round(rmse_hw_112, 5),
        "error_reduction_factor": round(rmse_uncal / max(1e-9, rmse_hw_111), 2),
        "live_bus_thm111_vs_thm112_max_diff": hw_111_vs_112_diff,
        "separable_p1_3_false_positive_uncal": round(false_pos_at_p1_3_uncal, 4),
        "separable_p1_3_false_positive_ml": round(false_pos_at_p1_3_ml, 4),
        "_curves": {
            "xi_train": xi_train,
            "y_train": y_train,
            "xi_eval": xi_eval,
            "c_true_eval": c_true_eval,
            "c_uncal_eval": c_uncal_eval,
            "c_hw_111": hw_111["values"],
            "c_hw_112": hw_112["values"],
            "c_pwa_math": c_pwa_math,
        },
    }


# =============================================================================
# 4. AUTONOME GESCHLOSSENE LASER- & SAGNAC-OPTIKTISCH-JUSTAGESCHLEIFE
# =============================================================================
def fuehre_autonome_laser_sagnac_justage_aus(analyzer, bank: dict) -> dict:
    """
    Geschlossene Optiktisch-Regelschleife unter realem 1-Hz-Lock-in-Rauschen
    (inspiriert von programmierbaren Optik-Cloud-Laboren wie PICO, arXiv:2609.16413):
      - Kompensiert lateralen 1550-nm-Faser-Beam-Walk dx_um auf dem 200-um-Co/Ir-Streifen
        ueber das Sub-Mikrovolt-Nernst-Signal (ANE) am Beth-Nullpunkt (ell=+1, s3=-1),
      - regelt den Sagnac-Wellenplatten-Phasenfehler dtheta_deg ueber W_SO = S_1 + S_2 ein,
      - und zertifiziert die deterministische 1-Hz-Sub-uV-Spur per kanonischem SHA-256-Hash
        (explizit ohne __pycache__/.pyc-Abhaengigkeit: sys.dont_write_bytecode == True).
    """
    assert sys.dont_write_bytecode is True, "__pycache__/.pyc muss fuer saubere Quelltext-Verifikation deaktiviert sein."
    bus = analyzer.bus
    st0 = bus.strips[0]
    bw_hz = float(bus.bus_cfg["lockin_bw_hz"])
    assert abs(bw_hz - 1.0) < 1e-12

    # Exakte 1-Hz-Rauschbilanz am Sub-Mikrovolt-Beth-Nullpunkt (Johnson-Nyquist + Preamp):
    hall_nv_1hz = st0.v_noise_trans_rms_V * 1e9
    amp_nv_1hz = bus.amp_noise_uV_rms * 1e3
    dualpol_noise_1hz_nV = math.hypot(hall_nv_1hz, amp_nv_1hz) / math.sqrt(2.0)
    ane_slope_nV_per_um = (
        abs(st0.berechne_beam_walk_ane_fehler(1.0)) * 1e3
        * bus.ac_gain_per_strip[0] * bus.g_trim_per_strip[0]
    )
    dx_1hz_noise_limit_um = dualpol_noise_1hz_nV / max(1e-12, ane_slope_nV_per_um)

    rng_1hz = np.random.default_rng(20261223)
    dx_um = 42.0         # Start-Dejustage: +42 um seitlicher Strahlversatz (~280 nV Beth-ANE)
    dtheta_deg = 48.0    # Start-Dejustage: +48 Grad Sagnac-Phasenfehler
    rho_phi_p = bank["Phi_plus_Hel"]

    def _messe_beth_ane_1hz(dx_val: float) -> float:
        beth_lock = bus.messe_streifen_3phasen_lockin(
            0, ell=+1, sam_s3=-1.0, mult_drift_factor=0.78,
            seebeck_extra_uV=60.0, beam_walk_dx_um=dx_val, rng=rng_1hz,
        )
        return float(beth_lock["v_dualpol_uV"])

    def _messe_bell_4rail_1hz(dx_val: float, dth_val: float):
        th = math.radians(dth_val)
        U_skew = np.diag([np.exp(0.5j * th), np.exp(-0.5j * th), np.exp(0.5j * th), np.exp(-0.5j * th)])
        rho_skew = U_skew @ rho_phi_p @ U_skew.conj().T
        hw = analyzer.messe_zustand_4schienen(
            rho_skew, gamma_env=0.78, seebeck_extra_uV=60.0, beam_walk_dx_um=dx_val, rng=rng_1hz,
        )
        return float(hw["w_so_xx"]), float(hw["concurrence_bell_diagonal_rank4"])

    trace_steps, dx_hist, dth_hist, ane_hist, wso_hist = [], [], [], [], []
    eps_dx_um, eps_th_deg = 5.0, 2.0  # Rauschfeste symmetrische 1-Hz-Differenzschritte (SNR_probe > 70)

    for step in range(15):
        ane_now = _messe_beth_ane_1hz(dx_um)
        wso_now, _ = _messe_bell_4rail_1hz(dx_um, dtheta_deg)
        trace_steps.append(step)
        dx_hist.append(dx_um)
        dth_hist.append(dtheta_deg)
        ane_hist.append(abs(ane_now))
        wso_hist.append(wso_now)

        # Symmetrischer 2-Punkt-SPSA/Zentraldifferenz-Schritt auf dem verrauschten Sub-uV-Beth-Kanal:
        ane_p = _messe_beth_ane_1hz(dx_um + eps_dx_um)
        ane_m = _messe_beth_ane_1hz(dx_um - eps_dx_um)
        ane_mid = 0.5 * (ane_p + ane_m)
        slope_dx = (ane_p - ane_m) / (2.0 * eps_dx_um)
        gain_dx = 0.85 if step < 8 else (0.55 / math.sqrt(step - 6.0))
        if abs(slope_dx) > 1e-9:
            dx_um -= float(np.clip(gain_dx * (ane_mid / slope_dx), -16.0, 16.0))

        # Symmetrischer Gradienten-/Newton-Schritt fuer dtheta_deg unter 1-Hz-Rauschen:
        w_p, _ = _messe_bell_4rail_1hz(dx_um, dtheta_deg + eps_th_deg)
        w_m, _ = _messe_bell_4rail_1hz(dx_um, dtheta_deg - eps_th_deg)
        grad_th = (w_p - w_m) / (2.0 * eps_th_deg)
        curv_th = min(-1e-4, (w_p - 2.0 * wso_now + w_m) / (eps_th_deg ** 2))
        gain_th = 0.85 if step < 9 else (0.50 / math.sqrt(step - 7.0))
        dtheta_deg -= float(np.clip(gain_th * (grad_th / curv_th), -12.0, 12.0))

    assert abs(dx_hist[-1]) < 0.35 and abs(dth_hist[-1]) < 0.30 and wso_hist[-1] > 0.998

    # Deterministisches SHA-256-Spurzertifikat (ersetzt ungeeigneten __pycache__-Bytecode-Hash!):
    canonical_trace_payload = json.dumps(
        {
            "bw_hz": round(bw_hz, 3),
            "rng_seed": 20261223,
            "dualpol_noise_1hz_nV": round(dualpol_noise_1hz_nV, 4),
            "dx_um_trace": [round(float(v), 5) for v in dx_hist],
            "dtheta_deg_trace": [round(float(v), 5) for v in dth_hist],
            "beth_ane_nV_trace": [round(float(v) * 1e3, 4) for v in ane_hist],
            "w_so_trace": [round(float(v), 6) for v in wso_hist],
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    trace_sha256 = hashlib.sha256(canonical_trace_payload).hexdigest()

    return {
        "iterations": len(trace_steps),
        "lockin_bandwidth_hz": bw_hz,
        "pycache_bytecode_disabled": bool(sys.dont_write_bytecode),
        "dualpol_1hz_noise_rms_nV": round(dualpol_noise_1hz_nV, 4),
        "beth_null_ane_slope_nV_per_um": round(ane_slope_nV_per_um, 4),
        "physical_1hz_dx_resolution_limit_nm": round(dx_1hz_noise_limit_um * 1e3, 2),
        "initial_beam_walk_dx_um": dx_hist[0],
        "final_beam_walk_dx_um": round(dx_hist[-1], 5),
        "initial_sagnac_skew_deg": dth_hist[0],
        "final_sagnac_skew_deg": round(dth_hist[-1], 5),
        "initial_beth_ane_leak_uV": round(ane_hist[0], 5),
        "final_beth_ane_leak_uV": round(ane_hist[-1], 7),
        "initial_beth_snr_1hz": round((ane_hist[0] * 1e3) / dualpol_noise_1hz_nV, 2),
        "initial_bell_witness_W_SO": round(wso_hist[0], 5),
        "final_bell_witness_W_SO": round(wso_hist[-1], 6),
        "deterministic_1hz_trace_sha256": trace_sha256,
        "_curves": {
            "steps": np.array(trace_steps, dtype=int),
            "dx_hist": np.array(dx_hist, dtype=float),
            "dth_hist": np.array(dth_hist, dtype=float),
            "ane_hist": np.array(ane_hist, dtype=float),
            "wso_hist": np.array(wso_hist, dtype=float),
            "dx_noise_limit_um": dx_1hz_noise_limit_um,
        },
    }


# =============================================================================
# 5. GESAMTAUSFUEHRUNG & EIGENSTAENDIGES 4-PANEL-DASHBOARD
# =============================================================================
def fuehre_schritt5_fock_holstermann_ml_aus(
    cfg: dict | None = None,
    d_fock: int = 5,
    epochs: int = 140,
) -> dict:
    sm, sm_pfad = _lade_modul("Spinmodul", ("Spinmodul.py", "co_ir_strip_node_standalone.py"))
    pl, pl_pfad = _lade_modul("Planck", ("Planck.py", "cpass_sdk_bridge.py"))
    gf, gf_pfad = _lade_modul("Grin_Faser_Slot_Gate", ("Grin_Faser_Slot_Gate.py",))
    csn, csn_pfad = _lade_modul("co_ir_strip_node", ("co_ir_strip_node.py", "co_ir_strip_node_standalone.py"))
    h4, h4_pfad = _lade_modul("holstermann_4rail_arithmetic", ("holstermann_4rail_arithmetic.py",))
    tm4, tm4_pfad = _lade_modul("tensor_mbob_4rail_analyzer", ("tensor_mbob_4rail_analyzer.py",))

    pfade_all = (sm_pfad, pl_pfad, gf_pfad, csn_pfad, h4_pfad, tm4_pfad)
    shas0 = tuple(_sha256(p) for p in pfade_all)

    cfg_use = dict(csn.DEFAULT_STRIP_CFG if cfg is None else cfg)
    alu, _, _ = h4.baue_standard_4schienen_rechenbank(cfg_use)
    analyzer = tm4.TensorMbobFourRailAnalyzer(alu, gf, csn)
    bank = tm4.baue_4x4_bell_und_gemisch_bank()

    p1_fock = pruefe_10register_fock_und_pure_state_eq(analyzer, tm4, d_fock=d_fock)
    p2_ml_cls = trainiere_swap_aequivarianten_holstermann_relu_klassifikator(alu, tm4.STATE_ORDER, epochs=epochs)
    p3_ml_pwa = lerne_und_kompiliere_pwa_wootters_regressor_thm111_112(alu, h4)
    p4_laser = fuehre_autonome_laser_sagnac_justage_aus(analyzer, bank)

    assert tuple(_sha256(p) for p in pfade_all) == shas0

    st0 = alu.bus.strips[0]
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_5_FOCK_PURE_STATE_HOLSTERMANN_ML_OK",
        "intermediate_json_required": False,
        "sha256_guard": {
            "spinmodul_sha256": shas0[0],
            "planck_sha256": shas0[1],
            "grin_faser_sha256": shas0[2],
            "co_ir_strip_node_sha256": shas0[3],
            "holstermann_4rail_arithmetic_sha256": shas0[4],
            "tensor_mbob_4rail_analyzer_sha256": shas0[5],
        },
        "hardware_context": {
            "fabrication_mode": st0.fab_mode,
            "d_co_nominal_nm": round(float(st0.cfg["d_co_m"]) * 1e9, 3),
            "d_ir_nominal_nm": round(float(st0.cfg["d_ir_m"]) * 1e9, 3),
            "active_bus_i_dc_mA": alu.bus.i_dc_mA,
            "u_hel_ref_uV": round(alu.bus.u_hel_ref_uV, 4),
        },
        "pillar1_10register_fock_and_part6_pure_states": p1_fock,
        "pillar2_swap_equivariant_holstermann_relu_classifier": {
            k: v for k, v in p2_ml_cls.items() if not k.startswith("_")
        },
        "pillar3_learned_pwa_compiled_thm1_11_and_1_12": {
            k: v for k, v in p3_ml_pwa.items() if not k.startswith("_")
        },
        "pillar4_autonomous_laser_sagnac_alignment": {
            k: v for k, v in p4_laser.items() if not k.startswith("_")
        },
        "_plot5": {
            "p1": p1_fock,
            "p2": p2_ml_cls,
            "p3": p3_ml_pwa,
            "p4": p4_laser,
        },
    }


def erstelle_schritt5_dashboard(rep: dict, out_png: str):
    hw = rep["hardware_context"]
    p1 = rep["_plot5"]["p1"]
    p2 = rep["_plot5"]["p2"]
    p3 = rep["_plot5"]["p3"]
    p4 = rep["_plot5"]["p4"]

    fig, axes = plt.subplots(2, 2, figsize=(15.0, 9.8), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Eigenständige Erweiterung (`superdence_fock_holstermann_ml.py`): 10-Register-Fock-Raum, Teil-6-`swap_AB` & Holstermann-ReLU-ML "
        f"[{hw['d_co_nominal_nm']:.2f} nm Co, dim={p1['total_hilbert_dim']:,}, ⟨n_Fock⟩={p1['mean_fock_photon_number_n2_n5_n8']:.2f}]",
        color="#00F5D4", fontsize=10.2, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.3)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: 10-Register-Fock-Superdence (mixed_10_mem) auf den 4 physischen Co/Ir-Streifen + Teil-6-Residuen
    cases_keys = ("msg_00", "msg_01", "msg_10", "msg_11")
    cases_lbls = ["b=(0,0)\nΦ⁺_Hel", "b=(0,1)\nΨ⁺_Beth", "b=(1,0)\nΦ⁻_Hel", "b=(1,1)\nΨ⁻_Beth"]
    fc = p1["live_4strip_fock_superdence_cases"]
    x4 = np.arange(4)
    wb = 0.23
    axes[0, 0].bar(x4 - wb, [fc[k]["rails_norm"][0] for k in cases_keys], width=wb, color="#4CC9F0", label="Schiene S₁ (Streifen 0)")
    axes[0, 0].bar(x4,      [fc[k]["rails_norm"][1] for k in cases_keys], width=wb, color="#FFD166", label="Schiene S₂ (Streifen 1, λ/2)")
    axes[0, 0].bar(x4 + wb, [fc[k]["rails_norm"][2] for k in cases_keys], width=wb, color="#00F5D4", label="Schiene S₃ (Streifen 2, -Y⊗Y)")
    axes[0, 0].axhline(0.0, color="#2B3A67", lw=0.9)
    axes[0, 0].set_xticks(x4)
    axes[0, 0].set_xticklabels(cases_lbls, fontsize=8.0)
    axes[0, 0].set_ylim(-1.28, 1.72)
    axes[0, 0].text(
        0.03, 0.75,
        f"Superdence_Coding.thy (Bonus + Teil 6):\n"
        f"• 10-Reg Fock (D={p1['fock_cutoff_D']}): ||T_step-T_hom||={p1['homomorphism_10reg_fock_frob_err']:.1e}\n"
        f"• GRIN ∘ Fock-Gram-Spur: {p1['grin_vs_fock_gram_ptrace_comm_err']:.1e}\n"
        f"• swap_AB & 5Q-Reorder: {max(p1['swap_AB_10reg_tensor_err'], p1['five_qubit_nested_reorder_err']):.1e}",
        transform=axes[0, 0].transAxes, fontsize=7.2, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.33", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    axes[0, 0].set_title("A. 10-Register-Fock-Raum (`mixed_10_mem`, Glauber+TMSV) & Teil-6-`pure_state_eq`", color="#90E0EF", fontsize=9.5)
    axes[0, 0].set_ylabel("S₄-normierte Schienenspannung (1 Takt)", color="#E0E1DD")
    axes[0, 0].legend(loc="lower left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    # Panel B: ML I — swap_AB-aequivarianter Holstermann-ReLU-Klassifikator gegen Sagnac-Phasenskew
    c2 = p2["_curves"]
    axes[0, 1].plot(
        c2["skew_grid"], c2["acc_ml_sweep"], "o-", color="#00F5D4", lw=2.1, ms=4.5,
        label=f"Holstermann-ReLU + Lemma-6.2/6.3-Spindiode ({p2['accuracy_at_42deg_skew_ml_pct']:.1f}% @ 42°)",
    )
    axes[0, 1].plot(
        c2["skew_grid"], c2["acc_rigid_sweep"], "s--", color="#F72585", lw=1.8, ms=4.2,
        label=f"Starrer 1-Takt-Schwellendekoder ({p2['accuracy_at_42deg_skew_rigid_pct']:.1f}% @ 42°)",
    )
    axes[0, 1].axvline(20.0, color="#FFD166", ls=":", lw=1.2, label="Lineare Schwellengrenze (Ψ⁺/Φ⁻ → Gemisch-Kollaps)")
    axes[0, 1].set_ylim(45.0, 103.0)
    axes[0, 1].text(
        0.03, 0.36,
        f"• Exakte swap_AB-Äquivarianz: |Δ| = {p2['exact_swap_AB_equivariance_max_err']:.1e}\n"
        f"• Rotationsinvariante Lemma 6.2: ½[σ_h(S₁+S₂)+σ_h(S₁-S₂)] = S₁²+S₂²\n"
        f"• Validierung (0..40° Skew + Fock-Rauschen): {p2['val_accuracy_holstermann_ml_pct']:.1f}% vs. {p2['val_accuracy_rigid_threshold_pct']:.1f}%",
        transform=axes[0, 1].transAxes, fontsize=7.2, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.33", facecolor="#1C2541", edgecolor="#FFD166", alpha=0.92),
    )
    axes[0, 1].set_title("B. [ML I] `swap_AB`-äquivariantes ReLU-Netz + Spindioden-Features gegen Phasen-Skew", color="#90E0EF", fontsize=9.5)
    axes[0, 1].set_xlabel("Unkalibrierter Sagnac-/GRIN-Phasenfehler θ_skew [Grad]", color="#E0E1DD")
    axes[0, 1].set_ylabel("6-Klassen-Tomographie-Genauigkeit [%]", color="#E0E1DD")
    axes[0, 1].legend(loc="lower right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.9)

    # Panel C: ML II — Gelerntes 6-Regionen-ReLU-Spline -> Live kompiliert via Holstermann Thm. 1.11 & 1.12
    c3 = p3["_curves"]
    axes[1, 0].scatter(c3["xi_train"], c3["y_train"], s=11, color="#4CC9F0", alpha=0.35, label="Verrauschte Fock-4D-Werner-Messpunkte")
    axes[1, 0].plot(c3["xi_eval"], c3["c_true_eval"], ":", color="#FFFFFF", lw=2.0, label="Wahre Wootters-Concurrence C(p(ξ))")
    axes[1, 0].plot(
        c3["xi_eval"], c3["c_uncal_eval"], "--", color="#F72585", lw=1.7,
        label=f"Unkalibriert (Fehlalarm +{p3['separable_p1_3_false_positive_uncal']:.2f} bei p=1/3!)",
    )
    axes[1, 0].plot(
        c3["xi_eval"], c3["c_hw_111"], "-", color="#00F5D4", lw=2.1,
        label=f"ML → Holstermann Thm. 1.11 ({p3['thm1_11_compiled_width3_tiles']}×Breite-3, RMSE={p3['rmse_holstermann_thm1_11_hw']:.4f})",
    )
    axes[1, 0].plot(
        c3["xi_eval"], c3["c_hw_112"], "x", color="#70E000", ms=4.2,
        label=f"ML → Holstermann Thm. 1.12 (S₃-Bus, |Δ₁₁₁-₁₁₂|={p3['live_bus_thm111_vs_thm112_max_diff']:.1e})",
    )
    axes[1, 0].axvline(p3["true_saturated_wootters_kink_xi"], color="#FFD166", ls=":", lw=1.2, label=f"Verschobener p=1/3-Knick ξ_crit={p3['true_saturated_wootters_kink_xi']:.3f}")
    axes[1, 0].set_ylim(-0.05, 1.08)
    axes[1, 0].set_title(
        f"C. [ML II] Gelerntes ReLU-Spline live auf Co/Ir-Bus ({p3['error_reduction_factor']:.1f}× kleinerer Fehler)",
        color="#90E0EF", fontsize=9.5,
    )
    axes[1, 0].set_xlabel("Fock-gesättigter 4-Schienen-Kontrast ξ ∈ [0, 1]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Rekonstruierte Wootters-Concurrence C", color="#E0E1DD")
    axes[1, 0].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.7)

    # Panel D: Autonome geschlossene 1550-nm-Laser- & Sagnac-Optiktisch-Justageschleife
    c4 = p4["_curves"]
    st_arr = c4["steps"]
    axes[1, 1].plot(st_arr, np.abs(c4["dx_hist"]), "o-", color="#FFD166", lw=1.9, ms=4.2, label=f"Strahlversatz |Δx| [µm] ({p4['initial_beam_walk_dx_um']:.0f} → {abs(p4['final_beam_walk_dx_um']):.3f} µm)")
    axes[1, 1].plot(st_arr, np.abs(c4["dth_hist"]), "s--", color="#F72585", lw=1.8, ms=4.0, label=f"Sagnac-Phasenfehler |δθ| [Grad] ({p4['initial_sagnac_skew_deg']:.0f}° → {abs(p4['final_sagnac_skew_deg']):.3f}°)")
    ax_r = axes[1, 1].twinx()
    ax_r.plot(st_arr, c4["wso_hist"], "^-", color="#70E000", lw=2.0, ms=4.4, label=f"4-Schienen-Bell-Zeuge W_SO ({p4['initial_bell_witness_W_SO']:.3f} → {p4['final_bell_witness_W_SO']:.5f})")
    ax_r.set_ylim(min(0.55, float(np.min(c4['wso_hist'])) - 0.06), max(1.06, float(np.max(c4['wso_hist'])) + 0.05))
    ax_r.tick_params(axis="y", colors="#70E000", labelsize=8.2)
    ax_r.set_ylabel("Normierter Bell-Kontrast W_SO = S₁ + S₂", color="#70E000")
    axes[1, 1].axhline(
        c4["dx_noise_limit_um"], color="#00F5D4", ls=":", lw=1.2,
        label=f"1-Hz-Rauschgrenze ({p4['dualpol_1hz_noise_rms_nV']:.2f} nV → {p4['physical_1hz_dx_resolution_limit_nm']:.0f} nm)",
    )
    axes[1, 1].set_title("D. Autonome 1-Hz-Laser- & Sagnac-Justage (Sub-µV-Beth-ANE + SHA-256-Spur)", color="#90E0EF", fontsize=9.4)
    axes[1, 1].set_xlabel("Geschlossener Optiktisch-Regelschritt k", color="#E0E1DD")
    axes[1, 1].set_ylabel("Restdejustage [µm / Grad]", color="#E0E1DD")
    l1, lb1 = axes[1, 1].get_legend_handles_labels()
    l2, lb2 = ax_r.get_legend_handles_labels()
    axes[1, 1].legend(l1 + l2, lb1 + lb2, loc="center right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.9)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Eigenstaendige Erweiterung: 10-Register-Fock-Superdence, Holstermann-ReLU-ML & Laser-Auto-Justage"
    )
    parser.add_argument("--mode", choices=("sputtered_poly", "epitaxial_hcp"), default="sputtered_poly")
    parser.add_argument("--d-co-nm", type=float, default=1.0, help="Kobalt-Schichtdicke in nm (z.B. 1.0 oder 0.95)")
    parser.add_argument("--d-ir-nm", type=float, default=4.0)
    parser.add_argument("--b-ext-T", type=float, default=0.0)
    parser.add_argument("--i-dc-mA", type=float, default=3.5)
    parser.add_argument("--d-fock", type=int, default=5, help="Fock-Cutoff D_Fock >= 5 fuer Achsen 2, 5, 8 (Standard: 5 -> 16.000 Zustaende)")
    parser.add_argument("--epochs", type=int, default=140, help="Trainings-Epochen fuer den swap_AB-ReLU-Klassifikator")
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="superdence_fock_holstermann_ml.png")
    parser.add_argument("--json-out", default="superdence_fock_holstermann_ml_report.json")
    args = parser.parse_args()

    csn, _ = _lade_modul("co_ir_strip_node", ("co_ir_strip_node.py", "co_ir_strip_node_standalone.py"))
    cfg = dict(csn.DEFAULT_STRIP_CFG)
    cfg["fabrication_mode"] = args.mode
    cfg["d_co_m"] = float(args.d_co_nm) * 1e-9
    cfg["d_ir_m"] = float(args.d_ir_nm) * 1e-9
    cfg["b_ext_tesla"] = float(args.b_ext_T)
    cfg["i_dc_default_mA"] = float(args.i_dc_mA)

    rep = fuehre_schritt5_fock_holstermann_ml_aus(cfg, d_fock=args.d_fock, epochs=args.epochs)
    if not args.gate_only and args.out:
        erstelle_schritt5_dashboard(rep, args.out)

    clean = {k: v for k, v in rep.items() if not k.startswith("_")}
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean, fh, indent=2, ensure_ascii=False)

    p1 = clean["pillar1_10register_fock_and_part6_pure_states"]
    p2 = clean["pillar2_swap_equivariant_holstermann_relu_classifier"]
    p3 = clean["pillar3_learned_pwa_compiled_thm1_11_and_1_12"]
    p4 = clean["pillar4_autonomous_laser_sagnac_alignment"]
    print(
        f"[{clean['status']}] 10-Reg-Fock(dim={p1['total_hilbert_dim']}, Frob={p1['homomorphism_10reg_fock_frob_err']:.1e}, "
        f"Part6={p1['five_qubit_nested_reorder_err']:.1e}) | "
        f"ReLU-ML@42deg={p2['accuracy_at_42deg_skew_ml_pct']:.1f}% (vs rigid {p2['accuracy_at_42deg_skew_rigid_pct']:.1f}%) | "
        f"Thm1.11/1.12-Spline={p3['error_reduction_factor']:.1f}x besser | "
        f"LaserAlign: dx={p4['final_beam_walk_dx_um']:+.3f}um, dth={p4['final_sagnac_skew_deg']:+.3f}deg"
    )
    if not args.gate_only and args.out:
        print(f"[Schritt-5-Dashboard gespeichert] {args.out}")
    if args.json_out:
        print(f"[JSON-Report gespeichert] {args.json_out}")


if __name__ == "__main__":
    main()
