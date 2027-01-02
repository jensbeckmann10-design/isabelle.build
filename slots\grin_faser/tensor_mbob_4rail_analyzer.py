#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
SCHRITT 4 VON 4 — REINER NUMPY-(2,)*N-TENSORKERN & 4-SCHIENEN-M_bob-ANALYSATOR
Datei: tensor_mbob_4rail_analyzer.py

Verbindet den reinen C-Order-NumPy-Tensorkern (tens2mat, mat2tens, tmprod,
lift_AB, Gram-Spur F @ F^H) ohne externe pytensorlab-Abhaengigkeit mit:
  - der 1550-nm-Quarzglas-GRIN-Faserpropagation (Grin_Faser_Slot_Gate.py),
  - dem passiven optischen Superdence-Dekoder M_bob = (H_2 x I_2) @ CNOT_4,
  - allen 4 physischen Co/Ir-Streifen am AC-gekoppelten 4-Schienen-Lock-in-Bus
    (CoIrQuartzStripNode & FourRailLockinBus aus co_ir_strip_node_standalone.py),
  - sowie dem Ein-Takt-Schwellen- & Dioden-Reinheitsabgriff aus Schritt 3
    (FourRailArithmeticUnit aus holstermann_4rail_arithmetic.py).

Zentrale Eigenschaften (keine Dummy-Streifen, kein 45-Schichten-Software-R_9):
  1. Exakte C-Order-Isomorphie zur Isabelle-Registerleiter N = 2..5
     (Vertex_Slot_Grin_Faser.thy: Ket-Zeugen 2, 6, 11, 26 & 18 -> 26) sowie
     Homomorphie T_step == T_hom auf voll verschraenkten (2,2,2,2,2)- und
     (2,)*8-Zufallstensoren.
  2. Vollstaendiger Rang-4-Pullback (det(M_4RAILS_TOMO) = -8) hinter M_bob:
       M_bob^H @ (U_1 + U_2) @ M_bob == +sigma_x (x) sigma_x == W_SO
       M_bob^H @ (U_1 - U_2) @ M_bob == +sigma_z (x) sigma_z
       M_bob^H @  U_3        @ M_bob == -sigma_y (x) sigma_y
       M_bob^H @  U_4        @ M_bob ==  I_2     (x) I_2
     Rekonstruiert damit neben den 4 Superdence-/Bell-Zustaenden und 2
     Unterraum-Gemischen auch volle 4D-depolarisierte Werner-Zustaende
     rho_W(p) = p |Psi^-><Psi^-| + ((1-p)/4) I_4 inkl. Wootters-Schwelle p > 1/3.
  3. Echte Ein-Takt-Hardwareauswertung (clock_cycles = 1, 45 ms Einschwingzeit)
     auf allen 4 physischen Sputter-Streifen (+-1 % Dickenstreuung) inkl.
     OES-Boltzmann-Spot-Thermometrie, Arrhenius-SOT-Creep-Waechter und
     Schiene-4-Kollapssperre bei Mehrdomaenenzerfall.

Arbeitet strikt lesend (SHA-256-ueberwacht) auf Spinmodul.py, Planck.py,
Grin_Faser_Slot_Gate.py, co_ir_strip_node_standalone.py und holstermann_4rail_arithmetic.py.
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
    for d in (basis, os.getcwd(), p1, p2):
        for datei in kandidaten:
            pfad = os.path.join(os.path.abspath(d), datei)
            if os.path.isfile(pfad):
                if name in sys.modules:
                    return sys.modules[name], os.path.abspath(pfad)
                spec = importlib.util.spec_from_file_location(name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[name] = mod
                spec.loader.exec_module(mod)
                return mod, os.path.abspath(pfad)
    raise FileNotFoundError(f"Keines der Module {kandidaten} gefunden.")


# =============================================================================
# 1. REINER C-ORDER-NUMPY-(2,)*N-TENSORKERN (ISOMORPH ZU ISABELLE N = 2..5)
# =============================================================================
def tens2mat(T: np.ndarray, row: tuple[int, ...]) -> np.ndarray:
    """Faltet die Achsen `row` strikt in C-Ordnung (r = 2*i_A + i_B) in 4 Zeilen und alle Zuschauer in Spalten."""
    row_ax = tuple(int(a) for a in row)
    col_ax = tuple(ax for ax in range(T.ndim) if ax not in row_ax)
    n_rows = int(np.prod([T.shape[a] for a in row_ax]))
    return np.transpose(T, row_ax + col_ax).reshape(n_rows, -1)


def mat2tens(M: np.ndarray, shape: tuple[int, ...], row: tuple[int, ...]) -> np.ndarray:
    """Inverse C-Order-Faltung einer (4, 2^(N-2))-Matrix zurueck in den N-Qubit-Tensor `shape`."""
    row_ax = tuple(int(a) for a in row)
    col_ax = tuple(ax for ax in range(len(shape)) if ax not in row_ax)
    perm_shape = [shape[a] for a in row_ax + col_ax]
    return np.transpose(M.reshape(perm_shape), np.argsort(row_ax + col_ax))


def tmprod(T: np.ndarray, matrices: list[np.ndarray], modes: list[int]) -> np.ndarray:
    """Modus-Produkt entlang einzelner Qubit-Achsen (reines NumPy-Aequivalent zu tl.tmprod)."""
    out = T
    for U, m in zip(matrices, modes):
        out = np.moveaxis(np.tensordot(U, out, axes=([1], [int(m)])), 0, int(m))
    return out


def lift_AB(T: np.ndarray, M_4x4: np.ndarray, axis_A: int, axis_B: int) -> np.ndarray:
    """Wendet einen 4x4-Zwei-Qubit-Operator auf beliebige disjunkte Achsen (axis_A, axis_B) an."""
    assert int(axis_A) != int(axis_B), "Subsystem-Achsen muessen disjunkt sein (axis_A != axis_B)."
    folded = tens2mat(T, row=(axis_A, axis_B))
    return mat2tens(M_4x4 @ folded, T.shape, row=(axis_A, axis_B))


def gram_ptrace_AB(T: np.ndarray, axis_A: int, axis_B: int) -> np.ndarray:
    """
    Exakte partielle Spur ueber alle N-2 (auch untereinander beliebig verschraenkten!)
    Zuschauer-Qubits in O(16 * 2^(N-2)) ueber das Gram-Produkt rho_4_unnorm = F @ F^H.
    """
    F = tens2mat(T, row=(axis_A, axis_B))
    return F @ F.conj().T


def sd41_compose_idx(r4: int, s8: int) -> int:
    """Bit-exakte Einbettungsformel aus Isabelle (Vertex_Slot_Grin_Faser.thy / sd_4_1)."""
    return (
        (((int(s8) >> 2) & 1) << 4)
        | ((int(r4) & 1) << 3)
        | (((int(s8) >> 1) & 1) << 2)
        | ((int(s8) & 1) << 1)
        | ((int(r4) >> 1) & 1)
    )


# =============================================================================
# 2. QUANTENGATTER, 4-SCHIENEN-PULLBACK-OPERATOREN & ZUSTANDSBANK
# =============================================================================
I2 = np.eye(2, dtype=complex)
H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / math.sqrt(2.0)
X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
Y2 = np.array([[0.0, -1j], [1j, 0.0]], dtype=complex)
Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
CNOT4 = np.array(
    [[1, 0, 0, 0],
     [0, 1, 0, 0],
     [0, 0, 0, 1],
     [0, 0, 1, 0]],
    dtype=complex,
)

V_00 = np.array([[1.0, 0.0, 0.0, 0.0]], dtype=complex).T
V_BETA00 = np.array([[1.0, 0.0, 0.0, 1.0]], dtype=complex).T / math.sqrt(2.0)
M_PREP_4 = V_BETA00 @ V_00.conj().T
M_BOB_4 = np.kron(H2, I2) @ CNOT4

# Die 4 linearen 1.-Ordnung-Messoperatoren hinter M_bob (entsprechen den 4 Zeilen von M_4RAILS_TOMO):
U_RAIL1_4 = np.diag([+1.0,  0.0,  0.0, -1.0]).astype(complex)  # Schiene S_1: Pfad A direkt (ell + sigma)/2
U_RAIL2_4 = np.diag([ 0.0, +1.0, -1.0,  0.0]).astype(complex)  # Schiene S_2: Pfad B lambda/2 (ell - sigma)/2
U_RAIL3_4 = np.diag([+1.0, -1.0, -1.0, +1.0]).astype(complex)  # Schiene S_3: Spin-Bahn-Paritaet (ell * sigma)
U_RAIL4_4 = np.diag([+1.0, +1.0, +1.0, +1.0]).astype(complex)  # Schiene S_4: Gesamtintensitaet / Zuschauer-Spur

W_SO_4 = np.kron(X2, X2)
NEG_YY_4 = -np.kron(Y2, Y2)
ZZ_PARITY_4 = np.kron(Z2, Z2)
II_4 = np.eye(4, dtype=complex)

ALICE_SUPERDENCE_GATES = {
    (0, 0): ("Phi_plus_Hel",   I2),
    (0, 1): ("Psi_plus_Beth",  X2),
    (1, 0): ("Phi_minus_Hel",  Z2),
    (1, 1): ("Psi_minus_Beth", Z2 @ X2),
}

STATE_ORDER = (
    "Psi_plus_Beth",
    "Psi_minus_Beth",
    "Beth_Gemisch",
    "Phi_plus_Hel",
    "Phi_minus_Hel",
    "Hel_Gemisch",
)

EXPECTED_3BIT_CODES = {
    "Psi_plus_Beth":  (0, 1, 0),
    "Psi_minus_Beth": (0, 0, 1),
    "Beth_Gemisch":   (0, 0, 0),
    "Phi_plus_Hel":   (1, 1, 0),
    "Phi_minus_Hel":  (1, 0, 1),
    "Hel_Gemisch":    (1, 0, 0),
}

SUPERDENCE_BITS_BY_BELL = {
    "Phi_plus_Hel":   (0, 0),
    "Psi_plus_Beth":  (0, 1),
    "Phi_minus_Hel":  (1, 0),
    "Psi_minus_Beth": (1, 1),
}


def baue_4x4_bell_und_gemisch_bank() -> dict[str, np.ndarray]:
    s2 = 1.0 / math.sqrt(2.0)
    kp_psi = np.array([0.0, s2, s2, 0.0], dtype=complex)
    km_psi = np.array([0.0, s2, -s2, 0.0], dtype=complex)
    kp_phi = np.array([s2, 0.0, 0.0, s2], dtype=complex)
    km_phi = np.array([s2, 0.0, 0.0, -s2], dtype=complex)
    return {
        "Psi_plus_Beth":  np.outer(kp_psi, np.conj(kp_psi)),
        "Psi_minus_Beth": np.outer(km_psi, np.conj(km_psi)),
        "Beth_Gemisch":   np.diag([0.0, 0.5, 0.5, 0.0]).astype(complex),
        "Phi_plus_Hel":   np.outer(kp_phi, np.conj(kp_phi)),
        "Phi_minus_Hel":  np.outer(km_phi, np.conj(km_phi)),
        "Hel_Gemisch":    np.diag([0.5, 0.0, 0.0, 0.5]).astype(complex),
    }


def baue_unterraum_dephasierte_matrix(base_bell_key: str, visibility_nu: float, bank: dict) -> np.ndarray:
    nu = float(np.clip(visibility_nu, 0.0, 1.0))
    mix_key = "Beth_Gemisch" if "Beth" in base_bell_key else "Hel_Gemisch"
    return nu * bank[base_bell_key] + (1.0 - nu) * bank[mix_key]


def baue_4d_werner_zustand(visibility_p: float, bank: dict, bell_key: str = "Psi_minus_Beth") -> np.ndarray:
    """Isotroper 4D-Werner-Zustand rho_W(p) = p |Bell><Bell| + ((1 - p)/4) * I_4 (verschraenkt iff p > 1/3)."""
    p = float(np.clip(visibility_p, 0.0, 1.0))
    return p * bank[bell_key] + (0.25 * (1.0 - p)) * II_4


def pruefe_numpy_tensor_leiter_und_rang4_pullback(csn_mod) -> dict:
    """
    Prueft:
      1. Isabelle-Registerleiter N = 2..5 (Vertex_Slot_Grin_Faser.thy: Zeugen 2, 6, 11, 26 & 18 -> 26).
      2. Vollstaendigen Rang-4-Pullback von M_4RAILS_TOMO durch M_bob auf {W_SO, ZxZ, -YxY, IxI}.
      3. Tensor-Homomorphie T_step == T_hom auf (2,2,2,2,2) (seed=42, alle 4 Superdence-Faelle)
         sowie auf (2,)*8 (256 Zustaende, 64 verschraenkte Zuschauer-Spalten).
    """
    # 1. Isabelle N = 2..5 Registerleiter-Zeugen
    ladder_specs = (
        ("N2_sd01", 2, (0, 1), (2, 0), 2),
        ("N3_sd02", 3, (0, 2), (2, 1), 6),
        ("N4_sd31", 4, (3, 1), (2, 3), 11),
        ("N5_sd41", 5, (4, 1), (1, 5), 26),
    )
    ladder_witnesses = {}
    for tag, n_q, ax_ab, (r_i, s_i), exp_idx in ladder_specs:
        folded = tens2mat(np.arange(2 ** n_q).reshape((2,) * n_q), row=ax_ab)
        val = int(folded[r_i, s_i])
        assert val == exp_idx
        ladder_witnesses[tag] = val

    folded_5q = tens2mat(np.arange(32).reshape((2, 2, 2, 2, 2)), row=(4, 1))
    isa_grid_5q = np.array([[sd41_compose_idx(r, s) for s in range(8)] for r in range(4)])
    assert np.array_equal(folded_5q, isa_grid_5q)
    assert int(folded_5q[0, 5]) == 18 and int(folded_5q[1, 5]) == 26

    # 2. Vollstaendige Rang-4-Pullback-Algebra von M_4RAILS_TOMO hinter M_bob
    m_tomo = np.asarray(csn_mod.M_4RAILS_TOMO, dtype=float)
    assert np.linalg.matrix_rank(m_tomo) == 4 and abs(np.linalg.det(m_tomo) + 8.0) < 1e-12
    assert np.allclose(np.diag(U_RAIL1_4.real), m_tomo[0])
    assert np.allclose(np.diag(U_RAIL2_4.real), m_tomo[1])
    assert np.allclose(np.diag(U_RAIL3_4.real), m_tomo[2])
    assert np.allclose(np.diag(U_RAIL4_4.real), m_tomo[3])

    err_pb_xx = float(np.linalg.norm(M_BOB_4.conj().T @ (U_RAIL1_4 + U_RAIL2_4) @ M_BOB_4 - W_SO_4))
    err_pb_zz = float(np.linalg.norm(M_BOB_4.conj().T @ (U_RAIL1_4 - U_RAIL2_4) @ M_BOB_4 - ZZ_PARITY_4))
    err_pb_yy = float(np.linalg.norm(M_BOB_4.conj().T @ U_RAIL3_4 @ M_BOB_4 - NEG_YY_4))
    err_pb_ii = float(np.linalg.norm(M_BOB_4.conj().T @ U_RAIL4_4 @ M_BOB_4 - II_4))
    assert max(err_pb_xx, err_pb_zz, err_pb_yy, err_pb_ii) < 1e-14

    # 3. 5-Qubit-Homomorphie (2,2,2,2,2) mit seed=42 ueber alle 4 Superdence-Nachrichten
    rng42 = np.random.default_rng(42)
    t_init_5q = rng42.normal(size=(2, 2, 2, 2, 2)) + 1j * rng42.normal(size=(2, 2, 2, 2, 2))
    ax_a, ax_b = 4, 1
    spec_norm_sq_5q = float(np.real(np.linalg.norm(tens2mat(t_init_5q, row=(ax_a, ax_b))[0, :]) ** 2))

    max_frob_5q = 0.0
    superdence_5q_checks = {}
    for (b1, b2), (st_name, m_al) in ALICE_SUPERDENCE_GATES.items():
        t_step = tmprod(
            lift_AB(
                tmprod(lift_AB(t_init_5q, M_PREP_4, ax_a, ax_b), [m_al], [ax_a]),
                CNOT4, ax_a, ax_b,
            ),
            [H2], [ax_a],
        )
        t_hom = lift_AB(t_init_5q, M_BOB_4 @ np.kron(m_al, I2) @ M_PREP_4, ax_a, ax_b)
        frob = float(np.linalg.norm(t_step - t_hom))
        max_frob_5q = max(max_frob_5q, frob)

        rho4_gram = gram_ptrace_AB(t_hom, ax_a, ax_b)
        tr_gram = float(np.real(np.trace(rho4_gram)))
        assert abs(tr_gram - spec_norm_sq_5q) < 1e-12
        probs = np.real(np.diag(rho4_gram)) / tr_gram
        assert abs(float(probs[2 * b1 + b2]) - 1.0) < 1e-13
        superdence_5q_checks[f"msg_{b1}{b2}_{st_name}"] = {
            "frob_step_vs_hom": frob,
            "spectator_gram_trace": round(tr_gram, 6),
            "bob_basis_probs": [round(float(p), 6) for p in probs],
        }
    assert max_frob_5q < 1e-14

    # 4. 8-Qubit-Skalierungstest (2,)*8 (256 Basiszustaende, 64 verschraenkte Zuschauer-Spalten)
    rng8 = np.random.default_rng(2026)
    t_init_8q = rng8.normal(size=(2,) * 8) + 1j * rng8.normal(size=(2,) * 8)
    m_al_11 = Z2 @ X2
    t8_step = tmprod(
        lift_AB(
            tmprod(lift_AB(t_init_8q, M_PREP_4, 7, 2), [m_al_11], [7]),
            CNOT4, 7, 2,
        ),
        [H2], [7],
    )
    t8_hom = lift_AB(t_init_8q, M_BOB_4 @ np.kron(m_al_11, I2) @ M_PREP_4, 7, 2)
    frob_8q = float(np.linalg.norm(t8_step - t8_hom))
    assert frob_8q < 1e-13

    return {
        "isabelle_n2_to_n5_ket_witnesses": ladder_witnesses,
        "sd41_witness_0_5_and_1_5": [int(folded_5q[0, 5]), int(folded_5q[1, 5])],
        "rank4_pullback_errors": {
            "W_SO_xx": err_pb_xx,
            "parity_zz": err_pb_zz,
            "neg_yy_S3": err_pb_yy,
            "identity_S4": err_pb_ii,
        },
        "seed42_5qubit_spectator_norm_sq": round(spec_norm_sq_5q, 6),
        "max_frob_5qubit_step_vs_hom": max_frob_5q,
        "frob_8qubit_256state_step_vs_hom": frob_8q,
        "superdence_4cases_5qubit": superdence_5q_checks,
    }


# =============================================================================
# 3. 4-SCHIENEN-M_bob-ANALYSATOR AUF ECHTER 4-STREIFEN-BANK (SCHRITT 4)
# =============================================================================
class TensorMbobFourRailAnalyzer:
    """
    Speist nach 14.9-cm-GRIN-Faserpropagation und optischem M_bob-Frontend
    ALLE VIER physischen Co/Ir-Streifeninstanzen (m_z = (+1, -1, +1, +1) mit
    +-1 % Sputter-Dickenstreuung) gleichzeitig ueber FourRailLockinBus und
    wertet den 4-Schienen-Vektor in 1 Lock-in-Takt ueber FourRailArithmeticUnit
    sowie die Rang-4-Inversion (det = -8) aus.
    """

    def __init__(self, alu, gf_mod, csn_mod):
        self.alu = alu
        self.bus = alu.bus
        self.gf = gf_mod
        self.csn = csn_mod

        if len(self.bus.strips) != 4:
            raise ValueError("TensorMbobFourRailAnalyzer erfordert exakt 4 physische Streifen am Bus.")

        # Differentielle AC-Klemmen-Routingmatrix: kompensiert die Polaritaeten m_z = (+1, -1, +1, +1)
        # rein passiv ueber die Kondensator-Belegung Ear+/Ear-, sodass derselbe 4-Streifen-Chip aus
        # Schritt 3 ohne Neumagnetisierung direkt M_4RAILS_TOMO auf (S_1, S_2, S_3, S_4) abbildet!
        self.W_bus_4x4 = np.diag([float(st.m_z) for st in self.bus.strips])

        # Exakte 1550-nm-GRIN-Faserpropagation ueber L_dualpol (~14.90 cm) inkl. Rytov-Berry-SOI
        self.grin_cfg = dict(gf_mod.DEFAULT_GRIN_CFG)
        self.grin_wp = gf_mod.berechne_grin_wellenleiter_parameter(self.grin_cfg)
        basis_4 = ((+1, +1), (+1, -1), (-1, +1), (-1, -1))
        betas = np.array(
            [gf_mod.propagations_konstanten_grin(0, el, sg, self.grin_cfg, self.grin_wp)["beta_total"] for el, sg in basis_4],
            dtype=float,
        )
        self.l_grin_m = float(self.grin_wp["l_dualpol_m"])
        self.U_grin_4 = np.diag(np.exp(1j * betas * self.l_grin_m))

    @staticmethod
    def _chiral_flux_zu_streifen_eingang(phi_val: float) -> dict:
        """
        Uebersetzt den erwarteten chiralen 1.-Ordnung-Drehimpulsfluss Phi_k eines optischen
        Abgriffs hinter M_bob in den faseroptischen Streifenpuls fuer FourRailLockinBus:
          - Phi_k == 0 -> Beth-Nullmode (ell=+1, s3=-1): volle 25 mW Laserheizung & Hall-Rauschen, 0 chiraler Trieb!
          - Phi_k >  0 -> Parallele Helizitaet (+1, +1) mit Skalierung |Phi_k|
          - Phi_k <  0 -> Antiparallele Helizitaet (-1, -1) mit Skalierung |Phi_k|
        """
        if abs(phi_val) <= 1e-12:
            return {"ell": +1, "s3": -1.0, "scale": 1.0}
        if phi_val > 0.0:
            return {"ell": +1, "s3": +1.0, "scale": abs(float(phi_val))}
        return {"ell": -1, "s3": -1.0, "scale": abs(float(phi_val))}

    def messe_zustand_4schienen(
        self,
        state_in: np.ndarray,
        axis_A: int = 4,
        axis_B: int = 1,
        gamma_env: float = 1.0,
        seebeck_extra_uV: float = 0.0,
        beam_walk_dx_um: float = 0.0,
        t_wait_ms: float | None = None,
        rng: np.random.Generator | None = None,
    ) -> dict:
        """
        Propagiert einen verschraenkten (2,)*N-Zustandstensor (N >= 2) oder eine 4x4-Dichtematrix
        durch die GRIN-Faser + optisches M_bob-Frontend, speist ALLE 4 physischen Co/Ir-Streifen
        ueber FourRailLockinBus und wertet das Ergebnis in 1 Takt aus.
        """
        if state_in.ndim >= 2 and state_in.shape == (2,) * state_in.ndim:
            t_after_grin = lift_AB(state_in, self.U_grin_4, axis_A, axis_B)
            t_after_bob = lift_AB(t_after_grin, M_BOB_4, axis_A, axis_B)
            rho4_pre_bob = gram_ptrace_AB(t_after_grin, axis_A, axis_B)
            rho4_bob = gram_ptrace_AB(t_after_bob, axis_A, axis_B)
            input_kind = f"numpy_tensor_{state_in.ndim}qubit"
        elif state_in.shape == (4, 4):
            rho4_pre_bob = self.U_grin_4 @ state_in @ self.U_grin_4.conj().T
            rho4_bob = M_BOB_4 @ rho4_pre_bob @ M_BOB_4.conj().T
            input_kind = "density_matrix_4x4"
        else:
            raise ValueError(f"Ungueltige Zustandsform: {state_in.shape}")

        # Kontrolle: Vor M_bob waere ein einzelner linearer CPASS-Detektor exakt blind (<U_1>_pre == 0):
        pre_bob_linear_uV = (
            self.bus.u_hel_ref_uV * float(gamma_env) * float(np.real(np.trace(rho4_pre_bob @ U_RAIL1_4)))
        )

        # Hinter M_bob bestimmen die 4 Diagonalgewichte p_bob = diag(rho4_bob) alle 4 optischen Abgriffe:
        p_bob_unnorm = np.real(np.diag(rho4_bob))
        spectator_norm_sq_true = float(np.sum(p_bob_unnorm))
        phi_rails_4 = self.csn.M_4RAILS_TOMO @ p_bob_unnorm
        strip_inputs_4 = [self._chiral_flux_zu_streifen_eingang(float(phi_k)) for phi_k in phi_rails_4]

        # Physische 4-Streifen-Messung ueber den AC-gekoppelten 4-Schienen-Lock-in-Bus (Programm 1 + 2):
        bus_cycle = self.bus.messe_4schienen_zyklus(
            strip_inputs_4,
            routing_W_4xN=self.W_bus_4x4,
            gamma_env=gamma_env,
            seebeck_extra_uV=seebeck_extra_uV,
            beam_walk_dx_um=beam_walk_dx_um,
            t_wait_ms=t_wait_ms,
            rng=rng,
        )
        assert len(bus_cycle["strip_channels"]) == 4

        # Ein-Takt-Schwellen- & Dioden-Reinheitsabgriff aus Programm 3 (ohne 45-schichtiges R_9!):
        tap_1clk = self.alu.ein_takt_4schienen_schwellen_abgriff(bus_cycle)

        # Direkte Rang-4-Tomographie-Inversion (det = -8) auf die 4 Bell-Fidelitaeten (F_Phi+, F_Psi+, F_Phi-, F_Psi-):
        bell_fidelities = np.clip(self.bus.rekonstruiere_4basis_gewichte(bus_cycle["rails_norm"]), 0.0, 1.0)
        f_max = float(np.max(bell_fidelities))
        # Exakte Wootters-Concurrence fuer allgemeine Bell-diagonale Zustaende (inkl. 4D-Werner-Zustaende!):
        concurrence_bell_diag = max(0.0, 2.0 * f_max - 1.0)

        # Unkalibrierte Gegenprobe (ohne Schiene-4-g_cal-Normierung, normiert nur auf nominelles U_hel):
        raw_s1, raw_s2 = bus_cycle["rails_raw_uV"][0], bus_cycle["rails_raw_uV"][1]
        concurrence_uncal = float(np.clip(abs(raw_s1 + raw_s2) / max(1e-12, self.bus.u_hel_ref_uV), 0.0, 1.5))

        return {
            "input_kind": input_kind,
            "clock_cycles": tap_1clk["clock_cycles"],
            "active_physical_strips": len(bus_cycle["strip_channels"]),
            "pre_bob_linear_U_uV": round(pre_bob_linear_uV, 10),
            "rails_raw_uV": bus_cycle["rails_raw_uV"],
            "rails_norm": bus_cycle["rails_norm"],
            "t_spot_oes_K": bus_cycle["t_spot_oes_K"],
            "oes_spot_err_K": bus_cycle["oes_spot_err_K"],
            "all_creep_safe": bus_cycle["all_creep_safe"],
            "min_delta_mag": bus_cycle["min_delta_mag"],
            "spectator_norm_sq_true": round(spectator_norm_sq_true, 6),
            "spectator_total_scale_est": bus_cycle["spectator_scale_est"],
            "w_so_xx": tap_1clk["w_so_expect"],
            "parity_zz": tap_1clk["z_parity_expect"],
            "neg_yy_s3": tap_1clk["neg_yy_expect"],
            "threshold_gates_1clock": tap_1clk["threshold_gates_1clock"],
            "code_3bit": tap_1clk["code_3bit"],
            "decoded_state": tap_1clk["decoded_state"],
            "superdence_bits": tap_1clk["superdence_bits"],
            "bell_fidelities_F_PhiP_PsiP_PhiM_PsiM": [round(float(x), 6) for x in bell_fidelities],
            "concurrence_1clock_subspace": tap_1clk["concurrence_1clock"],
            "concurrence_bell_diagonal_rank4": round(concurrence_bell_diag, 6),
            "concurrence_single_shot_ratio": tap_1clk["concurrence_single_shot_ratio"],
            "concurrence_uncalibrated": round(concurrence_uncal, 6),
            "purity_1clock_subspace_diode": tap_1clk["purity_1clock_diode"],
            "purity_rank4_bell_diag_diode": tap_1clk["purity_rank4_bell_diag"],
            "max_dc_cm_leak_uV": bus_cycle["max_dc_cm_leak_uV"],
            "max_kb_cons_res_mev": bus_cycle["max_kb_cons_res_mev"],
        }


# =============================================================================
# 4. VOLLSTAENDIGES SCHRITT-4-VERIFIKATIONSGATE & 4-PANEL-DASHBOARD
# =============================================================================
def fuehre_schritt4_tensor_mbob_4rail_gate_aus(
    cfg: dict | None = None,
    mc_shots_per_state: int = 50,
) -> dict:
    sm, sm_pfad = _lade_modul("Spinmodul", ("Spinmodul.py",))
    pl, pl_pfad = _lade_modul("Planck", ("Planck.py",))
    gf, gf_pfad = _lade_modul("Grin_Faser_Slot_Gate", ("Grin_Faser_Slot_Gate.py",))
    csn, csn_pfad = _lade_modul(
        "co_ir_strip_node_standalone",
        ("co_ir_strip_node_standalone.py",),
    )
    h4, h4_pfad = _lade_modul("holstermann_4rail_arithmetic", ("holstermann_4rail_arithmetic.py",))

    pfade_all = (sm_pfad, pl_pfad, gf_pfad, csn_pfad, h4_pfad)
    shas0 = tuple(_sha256(p) for p in pfade_all)

    # 1. Reiner NumPy-(2,)*N-Tensorkern & Rang-4-Pullback-Beweis
    tensor_rep = pruefe_numpy_tensor_leiter_und_rang4_pullback(csn)

    # 2. Echte 4-Streifen-Bank + 4-Schienen-Bus + Ein-Takt-Arithmetik-Bruecke
    cfg_use = dict(csn.DEFAULT_STRIP_CFG if cfg is None else cfg)
    alu, _, _ = h4.baue_standard_4schienen_rechenbank(cfg_use)
    analyzer = TensorMbobFourRailAnalyzer(alu, gf, csn)
    bank = baue_4x4_bell_und_gemisch_bank()

    # 3. End-to-End-Superdence-Dekodierung direkt auf dem verschraenkten (2,2,2,2,2)-Zufallstensor (seed=42)!
    rng42 = np.random.default_rng(42)
    t_init_5q = rng42.normal(size=(2, 2, 2, 2, 2)) + 1j * rng42.normal(size=(2, 2, 2, 2, 2))
    superdence_hw_5q = {}
    for (b1, b2), (bell_name, m_al) in ALICE_SUPERDENCE_GATES.items():
        t_bell_5q = tmprod(lift_AB(t_init_5q, M_PREP_4, 4, 1), [m_al], [4])
        hw_out = analyzer.messe_zustand_4schienen(
            t_bell_5q, axis_A=4, axis_B=1, gamma_env=0.68, seebeck_extra_uV=75.0, rng=None
        )
        assert hw_out["clock_cycles"] == 1 and hw_out["active_physical_strips"] == 4
        assert abs(hw_out["pre_bob_linear_U_uV"]) < 1e-10
        assert hw_out["decoded_state"] == bell_name and hw_out["superdence_bits"] == [b1, b2]
        assert abs(hw_out["concurrence_bell_diagonal_rank4"] - 1.0) < 1e-4
        superdence_hw_5q[f"msg_{b1}{b2}"] = hw_out

    # 4. Vollstaendige 6-Wege-Tafel auf allen 4 Schienen unter -32 % Drift & +75 uV Seebeck-Offset
    truth_table = {}
    for st_name in STATE_ORDER:
        res = analyzer.messe_zustand_4schienen(
            bank[st_name], gamma_env=0.68, seebeck_extra_uV=75.0, rng=None
        )
        assert abs(res["pre_bob_linear_U_uV"]) < 1e-12
        assert tuple(res["code_3bit"]) == EXPECTED_3BIT_CODES[st_name]
        assert res["decoded_state"] == st_name
        assert res["all_creep_safe"]
        truth_table[st_name] = res

    # 5. Volle 4D-Werner-Zustands-Tomographie rho_W(p) = p |Psi^-_Beth><Psi^-_Beth| + ((1-p)/4) I_4
    #    Beweist den echten Mehrwert von Schiene S_3 (-sigma_y x sigma_y) + S_4 (det = -8):
    p_werner_grid = np.linspace(0.0, 1.0, 11)
    f_psim_arr, f_other_arr, c_werner_hw, c_werner_true, pur_werner_hw, pur_werner_true = [], [], [], [], [], []
    for pv in p_werner_grid:
        rho_w = baue_4d_werner_zustand(float(pv), bank, "Psi_minus_Beth")
        rw = analyzer.messe_zustand_4schienen(rho_w, gamma_env=0.74, seebeck_extra_uV=60.0, rng=None)
        fids = rw["bell_fidelities_F_PhiP_PsiP_PhiM_PsiM"]
        f_psim_arr.append(fids[3])
        f_other_arr.append(float(np.mean(fids[:3])))
        c_werner_hw.append(rw["concurrence_bell_diagonal_rank4"])
        c_werner_true.append(max(0.0, 0.5 * (3.0 * float(pv) - 1.0)))
        pur_werner_hw.append(rw["purity_rank4_bell_diag_diode"])
        pur_werner_true.append(0.25 * (1.0 + 3.0 * (float(pv) ** 2)))

    max_werner_conc_err = float(np.max(np.abs(np.array(c_werner_hw) - np.array(c_werner_true))))
    max_werner_pur_err = float(np.max(np.abs(np.array(pur_werner_hw) - np.array(pur_werner_true))))
    assert max_werner_conc_err < 1e-4 and max_werner_pur_err < 1e-4

    # 6. 40-Fenster-Zeitspur: Phase 1 = -42 % Umwelt-/Domaenendrift bei nu=1, Phase 2 = echter Phasenzerfall
    n_frames = 40
    frames = np.arange(n_frames)
    true_nu_trace = np.where(frames < 20, 1.0, np.linspace(1.0, 0.0, 20)[np.maximum(0, frames - 20)])
    true_pur_trace = 0.5 * (1.0 + true_nu_trace ** 2)
    gamma_trace = 0.82 - 0.24 * (np.sin(np.pi * frames / 19.0) ** 2)

    rng_tr = np.random.default_rng(777)
    c_cal_tr, c_ratio_tr, c_uncal_tr, pur_tr, spec_tr = [], [], [], [], []
    for k in range(n_frames):
        rho_k = baue_unterraum_dephasierte_matrix("Psi_minus_Beth", float(true_nu_trace[k]), bank)
        rk = analyzer.messe_zustand_4schienen(
            rho_k, gamma_env=float(gamma_trace[k]), seebeck_extra_uV=55.0, rng=rng_tr
        )
        c_cal_tr.append(rk["concurrence_1clock_subspace"])
        c_ratio_tr.append(rk["concurrence_single_shot_ratio"])
        c_uncal_tr.append(rk["concurrence_uncalibrated"])
        pur_tr.append(rk["purity_1clock_subspace_diode"])
        spec_tr.append(rk["spectator_total_scale_est"])

    c_cal_np = np.array(c_cal_tr, dtype=float)
    c_ratio_np = np.array(c_ratio_tr, dtype=float)
    c_uncal_np = np.array(c_uncal_tr, dtype=float)
    pur_np = np.array(pur_tr, dtype=float)
    spec_np = np.array(spec_tr, dtype=float)

    max_false_alarm_phase1 = float(np.max(np.abs(c_uncal_np[:20] - 1.0)))
    max_cal_err_phase1 = float(np.max(np.abs(c_cal_np[:20] - 1.0)))
    max_conc_err_all = float(np.max(np.abs(c_cal_np - true_nu_trace)))
    max_ratio_err_all = float(np.max(np.abs(c_ratio_np - true_nu_trace)))
    max_pur_err_all = float(np.max(np.abs(pur_np - true_pur_trace)))
    assert max_false_alarm_phase1 > 0.40
    assert max_cal_err_phase1 < 0.002 and max_conc_err_all < 0.002 and max_ratio_err_all < 0.002

    # 7. Blinde Monte-Carlo-Tomographie auf zufaelligen verschraenkten (2,2,2,2,2)-Tensoren & Gemischen
    rng_mc = np.random.default_rng(20261221)
    n_per = max(5, int(mc_shots_per_state))
    conf_mat = np.zeros((6, 6), dtype=int)
    correct_shots = 0
    total_shots = 6 * n_per

    for idx_true, st_name in enumerate(STATE_ORDER):
        for _ in range(n_per):
            g_rand = float(rng_mc.uniform(0.45, 1.25))
            sb_rand = float(rng_mc.uniform(-90.0, 130.0))
            if st_name in SUPERDENCE_BITS_BY_BELL:
                t_rand = rng_mc.normal(size=(2, 2, 2, 2, 2)) + 1j * rng_mc.normal(size=(2, 2, 2, 2, 2))
                _, m_al = ALICE_SUPERDENCE_GATES[SUPERDENCE_BITS_BY_BELL[st_name]]
                st_in = tmprod(lift_AB(t_rand, M_PREP_4, 4, 1), [m_al], [4])
            else:
                spec_sc = float(rng_mc.uniform(0.6, 4.5))
                st_in = spec_sc * bank[st_name]

            out_mc = analyzer.messe_zustand_4schienen(
                st_in, axis_A=4, axis_B=1, gamma_env=g_rand, seebeck_extra_uV=sb_rand, rng=rng_mc
            )
            if out_mc["decoded_state"] in STATE_ORDER:
                conf_mat[idx_true, STATE_ORDER.index(out_mc["decoded_state"])] += 1
            if out_mc["decoded_state"] == st_name:
                correct_shots += 1
    assert correct_shots == total_shots

    # 8. Negativprobe: Schiene-4-Kollapswaechter blockiert 1.5-nm-Mehrdomaenenzerfall (0 T) auf dem Analysator
    cfg_bad15 = {
        **cfg_use,
        "fabrication_mode": "sputtered_poly",
        "d_co_m": 1.5e-9,
        "b_ext_tesla": 0.0,
        "enforce_multidomain_collapse": True,
    }
    kobalt = dict(
        getattr(pl, "KOBALT_BILAYER_REFERENZ", getattr(csn, "KOBALT_BILAYER_REFERENZ", getattr(pl, "KOBALT_REFERENZ", {})))
    )
    strips_bad = [
        csn.CoIrQuartzStripNode(k, m_z=(+1 if k != 1 else -1), eps_d_mev=-135.0, cfg=cfg_bad15, sm_mod=sm, kobalt_prop=kobalt)
        for k in range(4)
    ]
    bus_bad = csn.FourRailLockinBus(strips_bad, i_dc_mA=alu.bus.i_dc_mA)
    bus_bad.u_hel_ref_uV = alu.bus.u_hel_ref_uV
    bus_bad.g_trim_per_strip = [1.0] * 4
    alu_bad = h4.FourRailArithmeticUnit(bus_bad, csn, pl)
    analyzer_bad = TensorMbobFourRailAnalyzer(alu_bad, gf, csn)
    collapse_blocked = False
    try:
        analyzer_bad.messe_zustand_4schienen(bank["Phi_plus_Hel"])
    except ZeroDivisionError:
        collapse_blocked = True
    assert collapse_blocked

    assert tuple(_sha256(p) for p in pfade_all) == shas0

    st0 = alu.bus.strips[0]
    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_4_TENSOR_MBOB_4RAIL_ANALYZER_OK",
        "sha256_guard": {
            "spinmodul_sha256": shas0[0],
            "planck_sha256": shas0[1],
            "grin_faser_sha256": shas0[2],
            "co_ir_strip_node_standalone_sha256": shas0[3],
            "holstermann_4rail_arithmetic_sha256": shas0[4],
        },
        "numpy_c_order_tensor_and_pullback": tensor_rep,
        "four_rail_hardware_topology": {
            "optical_frontend": f"GRIN ({analyzer.l_grin_m*100:.2f} cm) -> Optical M_bob=(H2xI2)CNOT4 -> 4 Optical Taps (U_1..U_4)",
            "electronic_backend": "4 Physical Co/Ir Strips (+-1% thickness spread) -> 2.2 uF AC 4-Rail Bus (det=-8) -> 1-Clock Tap",
            "fabrication_mode": st0.fab_mode,
            "d_co_nominal_nm": round(float(st0.cfg["d_co_m"]) * 1e9, 3),
            "d_ir_nominal_nm": round(float(st0.cfg["d_ir_m"]) * 1e9, 3),
            "strip_polarities_m_z": [s.m_z for s in alu.bus.strips],
            "strip_thickness_scales": [s.thickness_scale for s in alu.bus.strips],
            "bank_i_dc_safe_max_mA": round(alu.bus.bank_i_dc_safe_max_mA, 4),
            "active_bus_i_dc_mA": alu.bus.i_dc_mA,
            "u_hel_1st_order_ac_uV": round(alu.bus.u_hel_ref_uV, 4),
            "clock_cycles_per_state": 1,
            "dummy_strips_count": 0,
            "uses_software_45layer_newman_r9": False,
            "multidomain_1p5nm_collapse_blocked": collapse_blocked,
        },
        "superdence_5qubit_seed42_4rail_decode": superdence_hw_5q,
        "six_state_4rail_truth_table": truth_table,
        "werner_4d_full_rank4_tomography": {
            "entanglement_threshold_p": round(1.0 / 3.0, 6),
            "max_wootters_concurrence_err": round(max_werner_conc_err, 7),
            "max_rank4_diode_purity_err": round(max_werner_pur_err, 7),
        },
        "drift_vs_decoherence_40frames": {
            "uncalibrated_false_alarm_phase1": round(max_false_alarm_phase1, 4),
            "calibrated_4rail_err_phase1": round(max_cal_err_phase1, 6),
            "max_concurrence_tracking_err": round(max_conc_err_all, 6),
            "max_single_shot_ratio_err": round(max_ratio_err_all, 6),
            "max_diode_purity_tracking_err": round(max_pur_err_all, 6),
        },
        "monte_carlo_22222_blind_4rail_tomography": {
            "shots_per_state": n_per,
            "total_shots": total_shots,
            "correct_shots": correct_shots,
            "accuracy_pct": round(100.0 * correct_shots / total_shots, 2),
            "confusion_matrix_6x6": conf_mat.tolist(),
        },
        "_plot4": {
            "truth_table": truth_table,
            "frames": frames,
            "true_nu_trace": true_nu_trace,
            "c_cal_np": c_cal_np,
            "c_ratio_np": c_ratio_np,
            "c_uncal_np": c_uncal_np,
            "spec_np": spec_np,
            "p_werner_grid": p_werner_grid,
            "f_psim_arr": np.array(f_psim_arr, dtype=float),
            "f_other_arr": np.array(f_other_arr, dtype=float),
            "c_werner_hw": np.array(c_werner_hw, dtype=float),
            "c_werner_true": np.array(c_werner_true, dtype=float),
            "pur_werner_hw": np.array(pur_werner_hw, dtype=float),
            "pur_werner_true": np.array(pur_werner_true, dtype=float),
            "conf_mat": conf_mat,
            "n_per": n_per,
        },
    }


def erstelle_schritt4_dashboard(rep: dict, out_png: str):
    p = rep["_plot4"]
    hw = rep["four_rail_hardware_topology"]
    tc = rep["numpy_c_order_tensor_and_pullback"]
    dd = rep["drift_vs_decoherence_40frames"]
    wn = rep["werner_4d_full_rank4_tomography"]
    mc = rep["monte_carlo_22222_blind_4rail_tomography"]
    tt = p["truth_table"]

    fig, axes = plt.subplots(2, 2, figsize=(14.9, 9.8), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        f"Schritt 4/4 (`tensor_mbob_4rail_analyzer.py`): NumPy-(2,)*N-Tensorkern & 1-Takt-4-Schienen-M_bob-Analysator "
        f"[{hw['d_co_nominal_nm']:.2f} nm Co, I_DC={hw['active_bus_i_dc_mA']:.3f} mA, det=-8, Frob={tc['max_frob_5qubit_step_vs_hom']:.1e}]",
        color="#00F5D4", fontsize=10.4, fontweight="bold", y=0.978,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.3)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Alle 4 normierten Schienen (S_1, S_2, S_3) + W_SO = S_1+S_2 in 1 Takt auf echten 4 Streifen
    short_lbls = [
        "Ψ⁺_Beth\nb=(0,1)→(0,1,0)",
        "Ψ⁻_Beth\nb=(1,1)→(0,0,1)",
        "ρ_mix,Beth\nGemisch→(0,0,0)",
        "Φ⁺_Hel\nb=(0,0)→(1,1,0)",
        "Φ⁻_Hel\nb=(1,0)→(1,0,1)",
        "ρ_mix,Hel\nGemisch→(1,0,0)",
    ]
    xi = np.arange(len(STATE_ORDER))
    s1_v = [tt[k]["rails_norm"][0] for k in STATE_ORDER]
    s2_v = [tt[k]["rails_norm"][1] for k in STATE_ORDER]
    s3_v = [tt[k]["rails_norm"][2] for k in STATE_ORDER]
    pre_v = [tt[k]["pre_bob_linear_U_uV"] for k in STATE_ORDER]

    wb = 0.24
    axes[0, 0].bar(xi - wb, s1_v, width=wb, color="#4CC9F0", label="Schiene S₁ (Streifen 0): p₀₀ - p₁₁")
    axes[0, 0].bar(xi,      s2_v, width=wb, color="#FFD166", label="Schiene S₂ (Streifen 1, λ/2): p₀₁ - p₁₀")
    axes[0, 0].bar(xi + wb, s3_v, width=wb, color="#00F5D4", label="Schiene S₃ (Streifen 2): ⟨-σ_y⊗σ_y⟩")
    axes[0, 0].plot(xi, pre_v, "o:", color="#F72585", lw=1.4, ms=4.2, label="Vor M_bob: ⟨U_cpass⟩ ≡ 0 (blind)")
    axes[0, 0].axhline(0.0, color="#2B3A67", lw=0.9)
    axes[0, 0].set_xticks(xi)
    axes[0, 0].set_xticklabels(short_lbls, fontsize=7.3)
    axes[0, 0].set_ylim(-1.25, 1.44)
    axes[0, 0].set_title(
        "A. [1 TAKT, 4 PHYSISCHE STREIFEN] Rang-4-Signale hinter M_bob (-32% Drift & ±1% Dicke kompensiert)",
        color="#90E0EF", fontsize=9.5,
    )
    axes[0, 0].set_ylabel("S₄-normierte Schienenspannung [-1 .. +1]", color="#E0E1DD")
    axes[0, 0].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.9, ncol=2)

    # Panel B: 40-Fenster-Live-Spur: Schiene-4-g_cal & Einzelschuss-Quotient gegen -42% Drift
    fr = p["frames"]
    axes[0, 1].plot(fr, p["true_nu_trace"], ":", color="#FFFFFF", lw=2.0, label="Wahre Quanten-Concurrence ν(t)")
    axes[0, 1].plot(
        fr, p["c_cal_np"], "o-", color="#00F5D4", lw=1.9, ms=3.5,
        label=f"1-Takt 4-Schienen-Abgriff (S₄-g_cal, |Δ|≤{dd['max_concurrence_tracking_err']:.4f})",
    )
    axes[0, 1].plot(
        fr, p["c_ratio_np"], "x", color="#70E000", ms=4.7,
        label=f"Einzelschuss |S₁+S₂|/|S₁-S₂| (|Δ|≤{dd['max_single_shot_ratio_err']:.4f})",
    )
    axes[0, 1].plot(
        fr, p["c_uncal_np"], "s--", color="#F72585", lw=1.5, ms=3.0,
        label=f"Ohne S₄-Normierung (Fehlalarm -{dd['uncalibrated_false_alarm_phase1']*100:.0f}%)",
    )
    axes[0, 1].plot(fr, p["spec_np"], "^-.", color="#FFD166", lw=1.3, ms=3.0, label="Schiene S₄ Zuschauer-Spur γ_env(t)")
    axes[0, 1].axvline(19.5, color="#90E0EF", ls="--", lw=1.1)
    axes[0, 1].text(0.8, 0.10, "Phase 1: ν=1 (rein verschränkt)\n-42% Umwelt-/Domänendrift", color="#70E000", fontsize=7.4, fontweight="bold")
    axes[0, 1].text(20.6, 0.10, "Phase 2: Echte Dekohärenz\nΨ⁻_Beth → Gemisch (ν: 1→0)", color="#FFD166", fontsize=7.4, fontweight="bold")
    axes[0, 1].set_ylim(-0.06, 1.28)
    axes[0, 1].set_title("B. Drift- vs. Dekohärenz-Trennung über 40 verrauschte 1-Hz-Lock-in-Fenster", color="#90E0EF", fontsize=9.6)
    axes[0, 1].set_xlabel("Messfenster k hinter 14.9 cm GRIN-Faser + optischem M_bob", color="#E0E1DD")
    axes[0, 1].set_ylabel("Concurrence / Zuschauer-Skala", color="#E0E1DD")
    axes[0, 1].legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.8)

    # Panel C: Volle 4D-Werner-Zustands-Tomographie ueber INV_M_4RAILS_TOMO (det = -8) & Dioden-Reinheit
    pw = p["p_werner_grid"]
    axes[1, 0].plot(pw, p["f_psim_arr"], "o--", color="#4CC9F0", lw=1.7, ms=4.2, label="Rekonstruierte Singulett-Fidelität F_(Ψ⁻) = (1+3p)/4")
    axes[1, 0].plot(pw, p["f_other_arr"], "v:", color="#A5A5A5", lw=1.5, ms=3.8, label="3 Stör-Bell-Fidelitäten F_(Φ⁺,Ψ⁺,Φ⁻) = (1-p)/4")
    axes[1, 0].plot(
        pw, p["c_werner_hw"], "s-", color="#F72585", lw=2.1, ms=4.4,
        label=f"Rang-4 Wootters-Concurrence C_BD (|Δ|={wn['max_wootters_concurrence_err']:.1e})",
    )
    axes[1, 0].plot(
        pw, p["pur_werner_hw"], "^-", color="#FFD166", lw=2.0, ms=4.4,
        label=f"1-Takt-Diodenreinheit Σ σ_h(F_k) = Tr(ρ_W²) (|Δ|={wn['max_rank4_diode_purity_err']:.1e})",
    )
    axes[1, 0].axvline(1.0 / 3.0, color="#70E000", ls="--", lw=1.2, label="Peres-Horodecki-Schwelle p = 1/3 (F_(Ψ⁻) = 1/2)")
    axes[1, 0].set_ylim(-0.04, 1.08)
    axes[1, 0].set_title("C. Warum alle 4 Schienen (det=-8) nötig sind: 4D-Werner-Tomographie ρ_W(p)", color="#90E0EF", fontsize=9.5)
    axes[1, 0].set_xlabel("4D-Werner-Parameter p ∈ [0 = I₄/4 maximal gemischt .. 1 = |Ψ⁻_Beth⟩]", color="#E0E1DD")
    axes[1, 0].set_ylabel("Fidelität / Concurrence / Reinheit", color="#E0E1DD")
    axes[1, 0].legend(loc="upper left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.8)

    # Panel D: Blinde (2,2,2,2,2)-Monte-Carlo-Konfusionsmatrix auf allen 4 physischen Streifen
    cm = p["conf_mat"]
    n_per = p["n_per"]
    axes[1, 1].imshow(cm, cmap="YlGnBu", vmin=0, vmax=n_per, aspect="auto")
    lbls_cm = ["Ψ⁺(0,1)", "Ψ⁻(1,1)", "ρ_mix,B", "Φ⁺(0,0)", "Φ⁻(1,0)", "ρ_mix,H"]
    axes[1, 1].set_xticks(np.arange(6))
    axes[1, 1].set_yticks(np.arange(6))
    axes[1, 1].set_xticklabels(lbls_cm, fontsize=8.0)
    axes[1, 1].set_yticklabels(lbls_cm, fontsize=8.0)
    axes[1, 1].grid(False)
    for r_i in range(6):
        for c_i in range(6):
            val_c = int(cm[r_i, c_i])
            txt_col = "#050A14" if val_c > (0.5 * n_per) else "#E0E1DD"
            axes[1, 1].text(c_i, r_i, f"{val_c}", ha="center", va="center", color=txt_col, fontsize=9.2, fontweight="bold")
    axes[1, 1].set_title(
        f"D. Blinde (2,2,2,2,2)-Monte-Carlo-Prüfung (4 echte Streifen): {mc['correct_shots']}/{mc['total_shots']} ({mc['accuracy_pct']:.1f}%)",
        color="#90E0EF", fontsize=9.5,
    )
    axes[1, 1].set_xlabel("1-Takt-4-Schienen-Dekoder (inkl. ±1% Dicke, Drift & 1-Hz-Rauschen)", color="#E0E1DD")
    axes[1, 1].set_ylabel("Eingespeister (2,2,2,2,2)-Tensorzustand", color="#E0E1DD")

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.955])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Schritt 4 von 4: Reiner NumPy-(2,)*N-Tensorkern & 4-Schienen-M_bob-Analysator (tensor_mbob_4rail_analyzer.py)"
    )
    parser.add_argument("--mode", choices=("sputtered_poly", "epitaxial_hcp"), default="sputtered_poly")
    parser.add_argument("--d-co-nm", type=float, default=1.0, help="Kobalt-Schichtdicke in nm (z.B. 1.0 oder 0.95)")
    parser.add_argument("--d-ir-nm", type=float, default=4.0)
    parser.add_argument("--b-ext-T", type=float, default=0.0)
    parser.add_argument("--i-dc-mA", type=float, default=3.5)
    parser.add_argument("--mc-per-state", type=int, default=50, help="Monte-Carlo-Schuesse pro Zustandsklasse (Standard: 50 -> 300 Schuesse)")
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="tensor_mbob_4rail_analyzer_step4.png")
    parser.add_argument("--json-out", default="tensor_mbob_4rail_analyzer_report.json")
    args = parser.parse_args()

    csn, _ = _lade_modul(
        "co_ir_strip_node_standalone",
        ("co_ir_strip_node_standalone.py",),
    )
    cfg = dict(csn.DEFAULT_STRIP_CFG)
    cfg["fabrication_mode"] = args.mode
    cfg["d_co_m"] = float(args.d_co_nm) * 1e-9
    cfg["d_ir_m"] = float(args.d_ir_nm) * 1e-9
    cfg["b_ext_tesla"] = float(args.b_ext_T)
    cfg["i_dc_default_mA"] = float(args.i_dc_mA)

    rep = fuehre_schritt4_tensor_mbob_4rail_gate_aus(cfg, mc_shots_per_state=args.mc_per_state)
    if not args.gate_only and args.out:
        erstelle_schritt4_dashboard(rep, args.out)

    clean = {k: v for k, v in rep.items() if not k.startswith("_")}
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean, fh, indent=2, ensure_ascii=False)

    tc = clean["numpy_c_order_tensor_and_pullback"]
    hw = clean["four_rail_hardware_topology"]
    wn = clean["werner_4d_full_rank4_tomography"]
    dd = clean["drift_vs_decoherence_40frames"]
    mc = clean["monte_carlo_22222_blind_4rail_tomography"]
    print(
        f"[{clean['status']}] {hw['fabrication_mode']} ({hw['d_co_nominal_nm']:.2f}nm Co, I_active={hw['active_bus_i_dc_mA']:.4f} mA, "
        f"U_hel={hw['u_hel_1st_order_ac_uV']:.2f} uV, dummy_strips={hw['dummy_strips_count']}) | "
        f"NumPy-(2,)*N Frob={tc['max_frob_5qubit_step_vs_hom']:.1e} (8Q={tc['frob_8qubit_256state_step_vs_hom']:.1e}) | "
        f"Werner4D_Err={wn['max_wootters_concurrence_err']:.1e} | "
        f"Drift_Err={dd['max_concurrence_tracking_err']:.4f} | "
        f"MC={mc['correct_shots']}/{mc['total_shots']} ({mc['accuracy_pct']:.1f}%)"
    )
    if not args.gate_only and args.out:
        print(f"[Schritt-4-Dashboard gespeichert] {args.out}")
    if args.json_out:
        print(f"[JSON-Report gespeichert] {args.json_out}")


if __name__ == "__main__":
    main()
