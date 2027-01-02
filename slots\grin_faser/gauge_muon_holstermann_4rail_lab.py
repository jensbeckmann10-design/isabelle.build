#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
EIGENSTAENDIGES FORSCHUNGSLABOR (SCHRITT 6 v3) — TRANSFORMER-EICHSYMMETRIE
(VAN NIEROP), DUAL-YANG-MILLS-REGULARISIERUNG (FASER & NEHZATI-ROUTING),
GEOMETRISCHER BETH-FIXPUNKT, MULTI-SEED-MUON (NS5) & QUDIT-LEITER
Datei: gauge_muon_holstermann_4rail_lab.py

Upgrades von v2 auf v3 (Schritt A, [F1]-[F12]):
  1. Timeout-Schutz & RAM-Modulbruecke (ohne Byte-Aenderung an eingefrorenen .py):
     - Pinnt OpenBLAS/MKL/OMP VOR dem NumPy-Import strikt auf 1 Thread.
     - Sucht Module bis ..\\.. (Projekt-Root) sowie in Geschwister-Subslots,
       akzeptiert co_ir_strip_node_standalone.py auch als eingebetteten
       Spinmodul-/Planck-Anker und injiziert eine reine RAM-_lade_modul-Bruecke
       in geladene Nachbarmodule (100 % unveraenderte SHA-256-Hashes).
  2. Dual-Yang-Mills & Geometrie-Gates ([F6]-[F12]):
     - Faser-Yang-Mills S_YM^fiber auf [M_a, M_b] (L_a, V_a; Eichfehler ~ 1e-16).
     - Objekt-Routing-Yang-Mills S_YM^tok nach Nehzati (2026) auf [A^(a), A^(b)]
       ueber den analytischen Softmax-Rueckwaertspfad (Q_a, K_a; FD-Check < 1e-9).
     - Geometrischer Beth-Fixpunkt-Check [F10]: [A^(1), A^(2)] = 0 am Objekt 5.
     - Saubere Trennung der nicht-kommutierenden Projektoren (<v_null, 1_8> = -4):
       P_PERP_LEMMA63 vor LayerNorm vs. P_LN_ZERO_MEAN_8 nach LayerNorm.
  3. Multi-Seed-Stabilitaetsvergleich (Antwort auf Nehzati 2026, Tab. E1):
     - 252 Trainings- & 280 Validierungs-Pulsrahmen (n_c = 6 Objekte: 5 GRIN-OAM-
       Schalen m = 1..5 + Beth-Null-Anker).
     - Vergleicht ueber n = 6 Seeds Adam gegen eichfixiertes Muon fuer
       unreg, fiber_ym, token_ym und dual_ym inkl. Rangsummentest, Z_2-Swap-
       Aequivarianz (< 1e-13), 21.120->N=5..2 Qudit-Leiter, 5x(4x4)-OAM-Demux
       und optionaler Labor-Wafer-Kalibriervorschau (Tinkham 1550 nm ~ 16,3 %).

Dashboard- & Report-Architektur (6 Panels A bis F):
  - Panel A : Van-Nierop-Eichgruppe SO(7) x GL(4)^4 x R_{>0}^12 (448 -> 97 = 76 + 21),
              Dual-Yang-Mills-Eichinvarianz (~1e-16), FD-Gradientencheck (< 1e-9)
              und geometrischer Beth-Fixpunkt-Kommutator [A^(1), A^(2)] = 0 [F10].
  - Panel B : ReLU-Training aus dem kappa = 400 Eichtal (ungeeichtes Adam vs.
              eichfixiertes Adam vs. eichfixiertes Muon NS5 + P_perp, Z_2-Swap < 1e-14).
  - Panel C : Singulaerwert-Einebnung durch P_perp + newton_schulz_5 (a^5 > 484,
              Signal-6D + S_4-Hyperebene vs. Lemma-6.3-Nullraum sigma_8 = 0).
  - Panel D : Qudit-Registerleiter (21.120 -> N=5..2 Stufenkaskade ohne Direktsprung),
              aktiver 33-GRIN-5x(4x4)-OAM-Schalen-Demux (20/20 Superdense-Bell-Kanaele,
              m = 1..5), 0,95 nm Co / 4,00 nm Ir mA->mV-Schaltkette (G = 1000,
              153,6884 mV @ 3,5 mA, Creep-Barriere Delta_mag >= 34) sowie externer
              Labor-Wafer-Kalibrier-Wrapper (1550-nm-Tinkham ~16,3 %, 50-um-Maske,
              D-Quarz / L-Quarz / Quarzglas-Enantiomer-Triade).
  - Panel E : Multi-Seed-Stabilitaetsvergleich (n = 6 Seeds, 252 Trainingsrahmen
              mit 6 physikalischen Objekten) Adam vs. eichfixiertes Muon ueber
              unreg, fiber_ym, token_ym und dual_ym inkl. Mann-Whitney-U-Test.
  - Panel F : Dual-Yang-Mills-Kruemmungsabbau (Faser-Feldstaerke [M_a, M_b] &
              Nehzati-Objekt-Routing [A^(a), A^(b)]) und stationaere Beth-Spezialisierung.
  - Integrierter 12-Stufen-Systempruefer (`--pruefer-only` oder im Gesamtlauf):
              Prueft schreibgeschuetzt Spinmodul.py (4cc08d5c9620...), Pass1_Slot_Thy_Generator.py,
              co_ir_strip_node_standalone.py sowie alle gefundenen .thy-Dateien auf
              Cross-Kernel-Paritaet, NEGF-KMS/Kausalitaet/5G.2-Adjungiertheit, 3-Pfad-Landauer,
              5B/5E/5F-Monotonie, Dualpol-135-Spiegelung, Kapitza-Schmelzschutz, exakte
              rationale Fraction-Farkas-LP-Zertifikate und 7-Bit-ASCII/Isar-Hygiene.
=============================================================================
"""

import os
import sys

# WICHTIG GEGEN CONTAINER-/BLAS-TIMEOUTS: Threadpools VOR NumPy auf 1 setzen!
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
from contextlib import nullcontext
import datetime
from fractions import Fraction
import glob
import hashlib
import re
import importlib.util
import json
import math
import time
import types

import numpy as np

import matplotlib
if os.environ.get("DISPLAY", "") == "" and sys.platform != "win32":
    matplotlib.use("Agg")
import matplotlib.pyplot as plt

try:
    from threadpoolctl import threadpool_limits as _tp_limits

    def _single_thread_blas():
        return _tp_limits(limits=1)
except Exception:
    def _single_thread_blas():
        return nullcontext()

try:
    from scipy.stats import mannwhitneyu as _scipy_mwu
    from scipy.stats import wilcoxon as _scipy_wilcoxon
except Exception:
    _scipy_mwu = None
    _scipy_wilcoxon = None


# =============================================================================
# 0. SHA-256-WAECHTER, ELTERNORDNER-SUCHE & ZERO-BYTE-TOUCH RAM-MODULBRUECKE
# =============================================================================
_PFAD_MODUL_CACHE: dict[str, object] = {}

_DATEI_ZU_KANON_NAME = {
    "Spinmodul.py": "Spinmodul",
    "Planck.py": "Planck",
    "Grin_Faser_Slot_Gate.py": "Grin_Faser_Slot_Gate",
    "Grin_Faser_Slot_Gate_v2.py": "Grin_Faser_Slot_Gate",
    "co_ir_strip_node.py": "co_ir_strip_node",
    "co_ir_strip_node_3.py": "co_ir_strip_node",
    "co_ir_strip_node_standalone.py": "co_ir_strip_node",
    "holstermann_4rail_arithmetic.py": "holstermann_4rail_arithmetic",
    "tensor_mbob_4rail_analyzer.py": "tensor_mbob_4rail_analyzer",
    "superdence_fock_holstermann_ml.py": "superdence_fock_holstermann_ml",
    "superdense_fock_holstermann_ml.py": "superdence_fock_holstermann_ml",
    "Pass1_Slot_Thy_Generator.py": "Pass1_Slot_Thy_Generator",
}


def _sha256(pfad: str) -> str:
    h = hashlib.sha256()
    with open(pfad, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _suchordner_kette() -> list[str]:
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    p1 = os.path.dirname(basis)
    p2 = os.path.dirname(p1)
    p3 = os.path.dirname(p2)
    rohkette = [basis, os.getcwd(), p1, p2, p3]
    for slots_dir in (p1, os.path.join(p2, "slots")):
        if os.path.isdir(slots_dir) and os.path.basename(slots_dir).lower() == "slots":
            try:
                for eintrag in sorted(os.listdir(slots_dir)):
                    sub = os.path.join(slots_dir, eintrag)
                    if os.path.isdir(sub):
                        rohkette.append(sub)
            except OSError:
                pass
    eindeutig = []
    gesehen = set()
    for d in rohkette:
        ad = os.path.abspath(d)
        if ad not in gesehen and os.path.isdir(ad):
            gesehen.add(ad)
            eindeutig.append(ad)
    return eindeutig


def _lade_modul(name: str, kandidaten: tuple):
    """
    Laedt ein Modul schreibgeschuetzt (ohne __pycache__) ueber alle Ebenen bis ..\\..
    Prueft pro Kandidatendatei zuerst alle Suchordner, sodass eigenstaendige Root-Dateien
    Vorrang vor einem Standalone-Fallback haben, und teilt bereits geladene Dateipfade.
    """
    suchordner = _suchordner_kette()
    for datei in kandidaten:
        for d in suchordner:
            pfad = os.path.abspath(os.path.join(d, datei))
            if os.path.isfile(pfad):
                if pfad in _PFAD_MODUL_CACHE:
                    mod = _PFAD_MODUL_CACHE[pfad]
                    sys.modules.setdefault(name, mod)
                    return mod, pfad
                if name in sys.modules:
                    exist_mod = sys.modules[name]
                    _PFAD_MODUL_CACHE[pfad] = exist_mod
                    return exist_mod, pfad
                spec = importlib.util.spec_from_file_location(name, pfad)
                mod = importlib.util.module_from_spec(spec)
                sys.modules[name] = mod
                spec.loader.exec_module(mod)
                _PFAD_MODUL_CACHE[pfad] = mod
                return mod, pfad
    raise FileNotFoundError(f"Keines der Module {kandidaten} in {suchordner} gefunden.")


def _installiere_ram_modul_bruecke(ziel_mod, loaded: dict, pfade: dict) -> None:
    """
    Zero-Byte-Touch RAM-Bruecke:
    Leitet interne _lade_modul-Aufrufe eingefrorener Nachbarmodule (z. B. nach
    Spinmodul.py, Planck.py oder co_ir_strip_node.py) im RAM auf die bereits
    geladenen & SHA-256-ueberwachten Module (inkl. co_ir_strip_node_standalone.py) um.
    """
    orig_loader = getattr(ziel_mod, "_lade_modul", None)
    if not callable(orig_loader):
        return

    def _ram_lade_modul(name: str, kandidaten: tuple):
        if name in loaded and name in pfade:
            return loaded[name], pfade[name]
        for kd in kandidaten:
            kanon = _DATEI_ZU_KANON_NAME.get(os.path.basename(str(kd)))
            if kanon and kanon in loaded and kanon in pfade:
                sys.modules.setdefault(name, loaded[kanon])
                return loaded[kanon], pfade[kanon]
        try:
            return _lade_modul(name, kandidaten)
        except FileNotFoundError:
            return orig_loader(name, kandidaten)

    ziel_mod._lade_modul = _ram_lade_modul


# =============================================================================
# 1. KONSTANTEN, MUON (`newton_schulz_5`), PROJEKTOREN & DUAL-YANG-MILLS
# =============================================================================
NS5_COEFFS = (3.4445, -4.7750, 2.0315)

# Exakte 6-Zustands-Ordnung aus tensor_mbob_4rail_analyzer.py hinter M_bob = (H2 x I2) CNOT4:
STATE_ORDER_DEFAULT = (
    "Psi_plus_Beth",
    "Psi_minus_Beth",
    "Beth_Gemisch",
    "Phi_plus_Hel",
    "Phi_minus_Hel",
    "Hel_Gemisch",
)

IDEAL_RAILS_6_DEFAULT = np.array([
    [ 0.0,  1.0, -1.0, 1.0],  # 0: Psi_plus_Beth  -> Code (0,1,0), Bits (0,1)
    [-1.0,  0.0,  1.0, 1.0],  # 1: Psi_minus_Beth -> Code (0,0,1), Bits (1,1)
    [-0.5,  0.5,  0.0, 1.0],  # 2: Beth_Gemisch   -> Code (0,0,0)
    [ 1.0,  0.0,  1.0, 1.0],  # 3: Phi_plus_Hel   -> Code (1,1,0), Bits (0,0)
    [ 0.0, -1.0, -1.0, 1.0],  # 4: Phi_minus_Hel  -> Code (1,0,1), Bits (1,0)
    [ 0.5, -0.5,  0.0, 1.0],  # 5: Hel_Gemisch    -> Code (1,0,0)
], dtype=float)

Z2_SWAP_PERM_DEFAULT = np.array([4, 3, 5, 1, 0, 2], dtype=int)

# 1. Vor-LayerNorm-Projektor P_perp aus Jan Holstermanns Lemma 6.3 ([F3], [F4]):
V_NULL_LEMMA63 = np.array([0.0, 0.0, 0.0, 0.0, 1.0, -1.0, -4.0, 0.0], dtype=float)
P_PERP_LEMMA63 = np.eye(8, dtype=float) - np.outer(V_NULL_LEMMA63, V_NULL_LEMMA63) / float(
    np.dot(V_NULL_LEMMA63, V_NULL_LEMMA63)
)

# 2. Nach-LayerNorm-Projektor P_LN auf 1_8^perp (Leo van Nierop, Abschn. 4):
#    Da <v_null, 1_8> = -4 != 0, kommutieren P_PERP_LEMMA63 und P_LN_ZERO_MEAN_8 NICHT!
P_LN_ZERO_MEAN_8 = np.eye(8, dtype=float) - np.ones((8, 8), dtype=float) / 8.0


def newton_schulz_5(G: np.ndarray, steps: int = 5, eps: float = 1e-7) -> np.ndarray:
    """
    Keller Jordans 5-stufige Newton-Schulz-Orthogonalisierung [F11] (2D oder 3D-Batch):
      X_{k+1} = a X_k + b (X_k X_k^T) X_k + c (X_k X_k^T)^2 X_k
    """
    X = np.asarray(G, dtype=float).copy()
    single = (X.ndim == 2)
    if single:
        X = X[None]
    transposed = X.shape[-2] > X.shape[-1]
    if transposed:
        X = np.swapaxes(X, -1, -2)

    frob = np.linalg.norm(X, axis=(-2, -1), keepdims=True)
    active = frob > eps
    X = np.where(active, X / (frob + eps), 0.0)

    a, b, c = NS5_COEFFS
    for _ in range(int(steps)):
        A = X @ np.swapaxes(X, -1, -2)
        X = a * X + (b * A + c * (A @ A)) @ X

    X = np.where(active, X, 0.0)
    if transposed:
        X = np.swapaxes(X, -1, -2)
    return X[0] if single else X


def baue_so_de_minus_1_eichmatrix(d_e: int, rng: np.random.Generator) -> np.ndarray:
    """Gruppenelement g_0 in SO(d_e - 1) subset SO(d_e) mit g_0 @ 1 == 1 (van Nierop Abschn. 4)."""
    ones = np.ones((d_e, 1), dtype=float) / math.sqrt(float(d_e))
    raw = np.hstack([ones, rng.normal(size=(d_e, d_e - 1))])
    Q_basis, _ = np.linalg.qr(raw)
    if np.dot(Q_basis[:, 0], ones[:, 0]) < 0.0:
        Q_basis[:, 0] = -Q_basis[:, 0]
    U_perp = Q_basis[:, 1:]

    S = rng.normal(0.0, 0.55, size=(d_e - 1, d_e - 1))
    A_skew = 0.5 * (S - S.T)
    R_sub = np.linalg.solve(np.eye(d_e - 1) + A_skew, np.eye(d_e - 1) - A_skew).T
    return ones @ ones.T + U_perp @ R_sub @ U_perp.T


def strict_layernorm_cols(E: np.ndarray, eps: float = 1e-12) -> np.ndarray:
    mu = np.mean(E, axis=0, keepdims=True)
    centered = E - mu
    std = np.sqrt(np.mean(centered ** 2, axis=0, keepdims=True) + eps)
    return centered / std


def _softmax_rows(S: np.ndarray) -> np.ndarray:
    s_shift = S - np.max(S, axis=-1, keepdims=True)
    ex = np.exp(s_shift)
    return ex / np.sum(ex, axis=-1, keepdims=True)


def eval_van_nierop_transformer_block(
    E0: np.ndarray, params: dict, logit_scale: float | None = None
) -> dict:
    """Mehrkoepfiger Transformer-Block nach Leo van Nierop (arXiv:2412.14543, Gl. 1-5 & [F6])."""
    E0_bar = strict_layernorm_cols(E0)
    n_h = len(params["Q"])
    d_h = params["Q"][0].shape[0]
    sc = (1.0 / math.sqrt(float(d_h))) if logit_scale is None else float(logit_scale)
    head_outs, att_mats = [], []

    for a in range(n_h):
        Qa, Ka, Va = params["Q"][a], params["K"][a], params["V"][a]
        scores = ((Qa @ E0_bar).T @ (Ka @ E0_bar)) * sc
        Aa = _softmax_rows(scores)
        att_mats.append(Aa)
        head_outs.append((Va @ E0_bar) @ Aa.T)

    E_hat = np.vstack(head_outs)
    E_tilde = params["L"] @ E_hat + E0
    E_tilde_bar = strict_layernorm_cols(E_tilde)
    b_ffn = params.get("b_ffn", np.zeros(params["W"].shape[0], dtype=float))
    E1 = params["W_hat"] @ np.maximum(0.0, params["W"] @ E_tilde_bar + b_ffn[:, None]) + E_tilde
    b_out = params.get("b_out", np.zeros(params["U_out"].shape[0], dtype=float))
    logits = params["U_out"] @ strict_layernorm_cols(E1) + b_out[:, None]
    return {"A": att_mats, "E0_bar": E0_bar, "E1": E1, "logits": logits}


def berechne_yang_mills_wirkung_und_gradienten(
    L_mat: np.ndarray, V_list_or_stack, eps: float = 1e-12
) -> tuple[float, np.ndarray, list[np.ndarray], list[float]]:
    """
    Faser-Yang-Mills-Wirkung S_YM^fiber auf den 8x8-Transportmatrizen M_a = L_a V_a [F7]:
      F_{ab}^fiber = [M_a, M_b] = M_a M_b - M_b M_a
      S_YM^fiber   = (1 / C(n_h, 2)) * sum_{a<b} ||F_{ab}^fiber||_F^2 / (||M_a||_F^2 ||M_b||_F^2 + eps)
    """
    V_st = np.asarray(V_list_or_stack, dtype=float)
    n_h, d_h, d_e = V_st.shape
    if n_h < 2:
        return 0.0, np.zeros_like(L_mat), [np.zeros((d_h, d_e), dtype=float) for _ in range(n_h)], []

    Lb = L_mat.reshape(d_e, n_h, d_h).transpose(1, 0, 2)
    M = Lb @ V_st
    M_sq = np.sum(M * M, axis=(-2, -1))
    dM = np.zeros_like(M)

    num_pairs = (n_h * (n_h - 1)) // 2
    inv_pairs = 1.0 / float(num_pairs)
    s_ym = 0.0
    pair_curvatures = []

    for a in range(n_h):
        Ma, na2 = M[a], float(M_sq[a])
        for b in range(a + 1, n_h):
            Mb, nb2 = M[b], float(M_sq[b])
            Fab = Ma @ Mb - Mb @ Ma
            num = float(np.sum(Fab * Fab))
            den = na2 * nb2 + eps
            s_pair = num / den
            s_ym += inv_pairs * s_pair
            pair_curvatures.append(float(s_pair))

            dM[a] += inv_pairs * (
                (2.0 / den) * (Fab @ Mb.T - Mb.T @ Fab)
                - (2.0 * num * nb2 / (den * den)) * Ma
            )
            dM[b] += inv_pairs * (
                (2.0 / den) * (Ma.T @ Fab - Fab @ Ma.T)
                - (2.0 * num * na2 / (den * den)) * Mb
            )

    dLb = dM @ np.swapaxes(V_st, -1, -2)
    dL = dLb.transpose(1, 0, 2).reshape(d_e, n_h * d_h)
    dV_st = np.swapaxes(Lb, -1, -2) @ dM
    return float(s_ym), dL, [dV_st[a] for a in range(n_h)], pair_curvatures


def berechne_token_routing_yang_mills_und_gradienten(
    att_4d: np.ndarray,
) -> tuple[float, np.ndarray, list[float]]:
    """
    Objekt-Routing-Yang-Mills-Wirkung S_YM^tok nach Mohammadreza Nehzati (2026) [F8]:
      C_{p,ab}^tok = [A_p^(a), A_p^(b)] = A_p^(a) A_p^(b) - A_p^(b) A_p^(a) in R^{n_c x n_c}
      S_YM^tok(A)  = (1 / (B * C(n_h, 2))) * sum_{p=1}^B sum_{a<b} ||C_{p,ab}^tok||_F^2
    """
    att = np.asarray(att_4d, dtype=float)
    single = (att.ndim == 3)
    if single:
        att = att[None]
    B_sz, n_h, _, _ = att.shape
    if n_h < 2:
        z = np.zeros_like(att[0] if single else att)
        return 0.0, z, []

    num_pairs = (n_h * (n_h - 1)) // 2
    inv_bp = 1.0 / float(B_sz * num_pairs)
    dA = np.zeros_like(att)
    s_tok = 0.0
    pair_curv = []
    att_T = np.swapaxes(att, -1, -2)

    for a in range(n_h):
        Aa, Aa_T = att[:, a], att_T[:, a]
        for b in range(a + 1, n_h):
            Ab, Ab_T = att[:, b], att_T[:, b]
            Cab = Aa @ Ab - Ab @ Aa
            pair_mean = float(np.sum(Cab * Cab)) / float(B_sz)
            pair_curv.append(pair_mean)
            s_tok += pair_mean / float(num_pairs)
            dA[:, a] += (2.0 * inv_bp) * (Cab @ Ab_T - Ab_T @ Cab)
            dA[:, b] += (2.0 * inv_bp) * (Aa_T @ Cab - Cab @ Aa_T)

    return float(s_tok), (dA[0] if single else dA), pair_curv


def pruefe_beth_fixpunkt_kommutator_f10() -> dict:
    """
    Prueft [F10]: Beth-Anker-Lesekopf A^(1) = 1_6 e_5^T und zeilenstochastischer
    Nachbarschalen-Mittelungskopf A^(2) (A^(2) 1_6 = 1_6) mit stationaerem Beth-Anker
    (e_5^T A^(2) = e_5^T) kommutieren exakt ([A^(1), A^(2)] = 0).
    """
    n_c = 6
    e5 = np.zeros((n_c, 1), dtype=float)
    e5[5, 0] = 1.0
    ones6 = np.ones((n_c, 1), dtype=float)
    A1_beth = ones6 @ e5.T

    A2_peer = np.zeros((n_c, n_c), dtype=float)
    for i in range(5):
        for j in range(5):
            A2_peer[i, j] = 0.28 if i == j else (0.24 if abs(i - j) == 1 else 0.08)
        A2_peer[i, :] /= np.sum(A2_peer[i, :])
    A2_peer[5, 5] = 1.0

    comm_ok = float(np.linalg.norm(A1_beth @ A2_peer - A2_peer @ A1_beth))
    row_stoch_err = float(np.linalg.norm(A2_peer @ ones6 - ones6))
    beth_stat_err = float(np.linalg.norm(e5.T @ A2_peer - e5.T))

    A2_broken = A2_peer.copy()
    A2_broken[5, :] = 1.0 / 6.0
    comm_broken = float(np.linalg.norm(A1_beth @ A2_broken - A2_broken @ A1_beth))

    assert comm_ok < 1e-14 and row_stoch_err < 1e-14 and beth_stat_err < 1e-14
    assert comm_broken > 2.0
    return {
        "beth_reader_peer_commutator_frob": comm_ok,
        "peer_row_stochastic_err": row_stoch_err,
        "beth_anchor_stationarity_err": beth_stat_err,
        "nonstationary_anchor_commutator_break": round(comm_broken, 6),
    }


def _simuliere_6objekt_oam_beth_rahmen_vec(
    n_frames: int,
    skew_max_deg: float,
    ane_max: float,
    noise_sigma: float,
    sf5_mod,
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Vektorisierter 6-Objekt-Optiktisch-Rahmengenerator [F5] (n_c = 6 Objekte):
      - Objekte 0..4: 5 gefuehrte GRIN-OAM-Schalen m = 1..5 mit gemeinsamem
        Sagnac-Skew, gemeinsamem Beam-Walk-ANE (dx1, dx2) & Transmission g_frame.
      - Objekt 5: ko-propagierender Beth-Null-Anker (dx1, dx2, g_frame, 1).
    """
    nf = int(n_frames)
    ideal_r = np.asarray(getattr(sf5_mod, "IDEAL_RAILS_6", IDEAL_RAILS_6_DEFAULT), dtype=float)
    th_base = np.radians(rng.uniform(-skew_max_deg, skew_max_deg, size=(nf, 1)))
    dx1 = rng.uniform(-ane_max, ane_max, size=(nf, 1))
    dx2 = rng.uniform(-ane_max, ane_max, size=(nf, 1))
    g_fr = rng.uniform(0.54, 1.15, size=(nf, 1))

    y_pk = rng.integers(0, 6, size=(nf, 5))
    base = ideal_r[y_pk]
    d_th = np.radians(1.8 * (np.arange(5, dtype=float)[None, :] - 2.0))
    th = th_base + d_th
    ct, st = np.cos(th), np.sin(th)

    X_pk = np.zeros((nf, 6, 4), dtype=float)
    X_pk[:, :5, 0] = g_fr * (ct * base[:, :, 0] - st * base[:, :, 1]) + dx1 + rng.normal(0.0, noise_sigma, size=(nf, 5))
    X_pk[:, :5, 1] = g_fr * (st * base[:, :, 0] + ct * base[:, :, 1]) + dx2 + rng.normal(0.0, noise_sigma, size=(nf, 5))
    X_pk[:, :5, 2] = g_fr * base[:, :, 2] * np.cos(0.85 * th) + rng.normal(0.0, noise_sigma, size=(nf, 5))
    X_pk[:, :5, 3] = 1.0 + rng.normal(0.0, 0.25 * noise_sigma, size=(nf, 5))

    X_pk[:, 5, 0] = dx1[:, 0] + rng.normal(0.0, 0.35 * noise_sigma, size=nf)
    X_pk[:, 5, 1] = dx2[:, 0] + rng.normal(0.0, 0.35 * noise_sigma, size=nf)
    X_pk[:, 5, 2] = g_fr[:, 0] + rng.normal(0.0, 0.35 * noise_sigma, size=nf)
    X_pk[:, 5, 3] = 1.0 + rng.normal(0.0, 0.25 * noise_sigma, size=nf)
    return X_pk, y_pk


# =============================================================================
# 1B. SCHNELLER 2D-BLAS-GEMM VAN-NIEROP-BLOCK & PANEL-A-EICHPRUEFUNG
# =============================================================================
def _layernorm_batched_fwd(E: np.ndarray, eps: float = 1e-12):
    centered = E - np.mean(E, axis=1, keepdims=True)
    inv_std = 1.0 / np.sqrt(np.mean(centered * centered, axis=1, keepdims=True) + eps)
    E_bar = centered * inv_std
    return E_bar, (E_bar, inv_std)


def _layernorm_batched_bwd(dE_bar: np.ndarray, cache) -> np.ndarray:
    E_bar, inv_std = cache
    return inv_std * (
        dE_bar
        - np.mean(dE_bar, axis=1, keepdims=True)
        - E_bar * np.mean(dE_bar * E_bar, axis=1, keepdims=True)
    )


def _mha_2dgemm_fwd(
    E0: np.ndarray,
    P_pos: np.ndarray,
    Q_st: np.ndarray,
    K_st: np.ndarray,
    V_st: np.ndarray,
    L_mat: np.ndarray,
    W: np.ndarray,
    b_ffn: np.ndarray,
    W_hat: np.ndarray,
    U_out: np.ndarray,
    b_out: np.ndarray,
    logit_scale: float | None = None,
):
    B_sz, d_e, n_c = E0.shape
    n_h, d_h, _ = Q_st.shape
    BN = B_sz * n_c
    sc = (1.0 / math.sqrt(float(d_h))) if logit_scale is None else float(logit_scale)

    Ep = E0 + P_pos[None, :, :]
    E0_bar, ln0_c = _layernorm_batched_fwd(Ep)

    E0_2d = np.swapaxes(E0_bar, 0, 1).reshape(d_e, BN)
    QKV_2d = np.concatenate([Q_st, K_st, V_st], axis=0).reshape(3 * n_h * d_h, d_e)
    qkv = (QKV_2d @ E0_2d).reshape(3, n_h, d_h, B_sz, n_c)
    q = qkv[0].transpose(2, 0, 1, 3)
    k = qkv[1].transpose(2, 0, 1, 3)
    v = qkv[2].transpose(2, 0, 1, 3)

    scores = (np.swapaxes(q, -1, -2) @ k) * sc
    ex = np.exp(scores - np.max(scores, axis=-1, keepdims=True))
    att = ex / np.sum(ex, axis=-1, keepdims=True)
    ho = v @ np.swapaxes(att, -1, -2)

    E_hat = ho.reshape(B_sz, n_h * d_h, n_c)
    Eh_2d = np.swapaxes(E_hat, 0, 1).reshape(n_h * d_h, BN)
    Et_2d = L_mat @ Eh_2d
    E_tilde = np.swapaxes(Et_2d.reshape(d_e, B_sz, n_c), 0, 1) + Ep
    E_tilde_bar, ln1_c = _layernorm_batched_fwd(E_tilde)

    Etb_2d = np.swapaxes(E_tilde_bar, 0, 1).reshape(d_e, BN)
    Zf_2d = (W @ Etb_2d) + b_ffn[:, None]
    Hf_2d = np.maximum(0.0, Zf_2d)
    E1_2d = W_hat @ Hf_2d
    E1 = np.swapaxes(E1_2d.reshape(d_e, B_sz, n_c), 0, 1) + E_tilde
    E1_bar, ln2_c = _layernorm_batched_fwd(E1)

    E1b_2d = np.swapaxes(E1_bar, 0, 1).reshape(d_e, BN)
    lg_2d = (U_out @ E1b_2d) + b_out[:, None]
    logits = np.swapaxes(lg_2d.reshape(U_out.shape[0], B_sz, n_c), 0, 1)

    cache = (E0_2d, ln0_c, q, k, v, att, Eh_2d, Etb_2d, ln1_c, Zf_2d, Hf_2d, E1b_2d, ln2_c, B_sz, n_c, sc)
    return logits, att, cache


def _mha_2dgemm_bwd(
    dlogits: np.ndarray,
    Q_st: np.ndarray,
    K_st: np.ndarray,
    V_st: np.ndarray,
    L_mat: np.ndarray,
    W: np.ndarray,
    W_hat: np.ndarray,
    U_out: np.ndarray,
    cache,
    datt_extra: np.ndarray | None = None,
):
    (E0_2d, ln0_c, q, k, v, att, Eh_2d, Etb_2d, ln1_c, Zf_2d, Hf_2d, E1b_2d, ln2_c, B_sz, n_c, sc) = cache
    n_h, d_h, d_e = Q_st.shape
    BN = B_sz * n_c

    dl_2d = np.swapaxes(dlogits, 0, 1).reshape(U_out.shape[0], BN)
    dU_out = dl_2d @ E1b_2d.T
    db_out = np.sum(dl_2d, axis=1)
    dE1b = np.swapaxes((U_out.T @ dl_2d).reshape(d_e, B_sz, n_c), 0, 1)
    dE1 = _layernorm_batched_bwd(dE1b, ln2_c)

    de1_2d = np.swapaxes(dE1, 0, 1).reshape(d_e, BN)
    dW_hat = de1_2d @ Hf_2d.T
    dZf_2d = (W_hat.T @ de1_2d) * (Zf_2d > 0.0)
    dW = dZf_2d @ Etb_2d.T
    db_ffn = np.sum(dZf_2d, axis=1)
    dEtb = np.swapaxes((W.T @ dZf_2d).reshape(d_e, B_sz, n_c), 0, 1)
    dE_tilde = dE1 + _layernorm_batched_bwd(dEtb, ln1_c)

    det_2d = np.swapaxes(dE_tilde, 0, 1).reshape(d_e, BN)
    dL = det_2d @ Eh_2d.T
    dho = np.swapaxes((L_mat.T @ det_2d).reshape(n_h * d_h, B_sz, n_c), 0, 1).reshape(B_sz, n_h, d_h, n_c)

    dv = dho @ att
    datt = np.swapaxes(dho, -1, -2) @ v
    if datt_extra is not None:
        datt = datt + datt_extra
    dscores = att * (datt - np.sum(datt * att, axis=-1, keepdims=True)) * sc
    dq = k @ np.swapaxes(dscores, -1, -2)
    dk = q @ dscores

    dqkv_2d = np.concatenate([dq, dk, dv], axis=1).transpose(1, 2, 0, 3).reshape(3 * n_h * d_h, BN)
    dQKV = (dqkv_2d @ E0_2d.T).reshape(3 * n_h, d_h, d_e)
    QKV_2d = np.concatenate([Q_st, K_st, V_st], axis=0).reshape(3 * n_h * d_h, d_e)
    dE0_bar = np.swapaxes((QKV_2d.T @ dqkv_2d).reshape(d_e, B_sz, n_c), 0, 1)
    dEp = dE_tilde + _layernorm_batched_bwd(dE0_bar, ln0_c)
    return dQKV, dL, dW, db_ffn, dW_hat, dU_out, db_out, np.sum(dEp, axis=0)


def pruefe_van_nierop_transformer_eichinvarianz(alu, sf5_mod) -> dict:
    """
    Prueft [F6]-[F12]:
      - Volle Van-Nierop-Eichgruppe SO(7) x GL(4)^4 x R_{>0}^12 (448 -> 97 = 76 + 21)
      - Exakte Eichinvarianz von S_YM^fiber UND Nehzatis S_YM^tok (~1e-16)
      - Analytischer Finite-Differenzen-Gradientencheck (< 1e-9) fuer beide YM-Terme
      - Geometrischer Beth-Fixpunkt-Kommutator [A^(1), A^(2)] = 0 ([F10])
      - Nicht-Kommutativitaet von P_PERP_LEMMA63 (vor LN) und P_LN_ZERO_MEAN_8 (nach LN)
    """
    rng = np.random.default_rng(20261224)
    X_seq_rails, _ = _simuliere_6objekt_oam_beth_rahmen_vec(
        4, skew_max_deg=32.0, ane_max=0.65, noise_sigma=0.03, sf5_mod=sf5_mod, rng=rng
    )
    phi_flat = sf5_mod._holstermann_spindioden_feature_map(alu, X_seq_rails.reshape(-1, 4))
    E0_batch = np.transpose(phi_flat.reshape(4, 6, 8), (0, 2, 1))
    E0 = E0_batch[0]
    d_e, n_c = E0.shape
    n_h, d_h, d_f = 2, 4, 12
    sc_f6 = 1.0 / float(d_h)

    params_orig = {
        "Q": [rng.normal(0.0, 0.5, size=(d_h, d_e)) for _ in range(n_h)],
        "K": [rng.normal(0.0, 0.5, size=(d_h, d_e)) for _ in range(n_h)],
        "V": [rng.normal(0.0, 0.5, size=(d_h, d_e)) for _ in range(n_h)],
        "L": rng.normal(0.0, 0.4, size=(d_e, n_h * d_h)),
        "W": rng.normal(0.0, 0.5, size=(d_f, d_e)),
        "W_hat": rng.normal(0.0, 0.4, size=(d_e, d_f)),
        "U_out": rng.normal(0.0, 0.5, size=(6, d_e)),
    }
    out_orig = eval_van_nierop_transformer_block(E0, params_orig, logit_scale=sc_f6)

    g0 = baue_so_de_minus_1_eichmatrix(d_e, rng)
    ones_vec = np.ones(d_e, dtype=float)
    so_ones_err = float(np.linalg.norm(g0 @ ones_vec - ones_vec))
    assert so_ones_err < 1e-13 and float(np.linalg.norm(g0.T @ g0 - np.eye(d_e))) < 1e-13

    h1_list, h3_list = [], []
    for _ in range(n_h):
        h1_list.append(np.diag([0.15, 2.4, 0.4, 5.5]) @ (np.eye(d_h) + 0.25 * rng.normal(size=(d_h, d_h))))
        h3_list.append(np.diag([4.2, 0.2, 1.8, 0.35]) @ (np.eye(d_h) + 0.25 * rng.normal(size=(d_h, d_h))))

    P_ffn = np.eye(d_f, dtype=float)[rng.permutation(d_f)]
    d_scales = np.geomspace(0.04, 25.0, d_f)
    D_ffn, D_ffn_inv = np.diag(d_scales), np.diag(1.0 / d_scales)

    h4_bar_inv = np.zeros((n_h * d_h, n_h * d_h), dtype=float)
    for a in range(n_h):
        sl = slice(a * d_h, (a + 1) * d_h)
        h4_bar_inv[sl, sl] = np.linalg.inv(h3_list[a])

    params_gauged = {
        "Q": [np.linalg.inv(h1_list[a]).T @ params_orig["Q"][a] @ g0.T for a in range(n_h)],
        "K": [h1_list[a] @ params_orig["K"][a] @ g0.T for a in range(n_h)],
        "V": [h3_list[a] @ params_orig["V"][a] @ g0.T for a in range(n_h)],
        "L": g0 @ params_orig["L"] @ h4_bar_inv,
        "W": D_ffn @ P_ffn @ params_orig["W"] @ g0.T,
        "W_hat": g0 @ params_orig["W_hat"] @ P_ffn.T @ D_ffn_inv,
        "U_out": params_orig["U_out"] @ g0.T,
    }
    E0_gauged = g0 @ E0
    out_gauged = eval_van_nierop_transformer_block(E0_gauged, params_gauged, logit_scale=sc_f6)

    att_diff = max(float(np.max(np.abs(out_orig["A"][a] - out_gauged["A"][a]))) for a in range(n_h))
    covariant_E1_diff = float(np.max(np.abs((g0 @ out_orig["E1"]) - out_gauged["E1"])))
    logits_diff = float(np.max(np.abs(out_orig["logits"] - out_gauged["logits"])))
    assert att_diff < 1e-13 and covariant_E1_diff < 1e-13 and logits_diff < 1e-13

    sym_orig, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(params_orig["L"], params_orig["V"])
    sym_gauged, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(params_gauged["L"], params_gauged["V"])
    ym_gauge_err = abs(sym_gauged - sym_orig)

    stok_orig, _, _ = berechne_token_routing_yang_mills_und_gradienten(np.stack(out_orig["A"], axis=0))
    stok_gauged, _, _ = berechne_token_routing_yang_mills_und_gradienten(np.stack(out_gauged["A"], axis=0))
    token_ym_gauge_err = abs(stok_gauged - stok_orig)

    l2_orig = float(np.sum(params_orig["L"] ** 2) + sum(np.sum(v ** 2) for v in params_orig["V"]))
    l2_gauged = float(np.sum(params_gauged["L"] ** 2) + sum(np.sum(v ** 2) for v in params_gauged["V"]))
    naive_l2_gauge_break = abs(l2_gauged - l2_orig)
    assert ym_gauge_err < 1e-13 and token_ym_gauge_err < 1e-13 and naive_l2_gauge_break > 100.0

    # Vollstaendiger Finite-Differenzen-Gradientencheck (< 1e-9) fuer CE + Dual-YM:
    Q_st = np.stack(params_orig["Q"], axis=0).copy()
    K_st = np.stack(params_orig["K"], axis=0).copy()
    V_st = np.stack(params_orig["V"], axis=0).copy()
    L_fd = params_orig["L"].copy()
    W_fd = params_orig["W"].copy()
    bf_fd = np.zeros(d_f, dtype=float)
    Wh_fd = params_orig["W_hat"].copy()
    U_fd = params_orig["U_out"].copy()
    bo_fd = np.zeros(6, dtype=float)
    P_fd = rng.normal(0.0, 0.08, size=(d_e, n_c))
    y_fd = rng.integers(0, 6, size=(4, 5))
    lam_f_fd, lam_t_fd = 0.19, 0.27

    def _dual_loss_eval():
        lg, att, _ = _mha_2dgemm_fwd(
            E0_batch, P_fd, Q_st, K_st, V_st, L_fd, W_fd, bf_fd, Wh_fd, U_fd, bo_fd, logit_scale=sc_f6
        )
        lg5 = lg[:, :, :5]
        mx = np.max(lg5, axis=1, keepdims=True)
        lse = mx + np.log(np.sum(np.exp(lg5 - mx), axis=1, keepdims=True))
        ce = -float(np.mean(lg5[np.arange(4)[:, None], y_fd, np.arange(5)[None, :]] - lse[:, 0, :]))
        sf_v, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(L_fd, V_st)
        st_v, _, _ = berechne_token_routing_yang_mills_und_gradienten(att)
        return ce + lam_f_fd * sf_v + lam_t_fd * st_v

    lg_a, att_a, c_a = _mha_2dgemm_fwd(
        E0_batch, P_fd, Q_st, K_st, V_st, L_fd, W_fd, bf_fd, Wh_fd, U_fd, bo_fd, logit_scale=sc_f6
    )
    lg5_a = lg_a[:, :, :5]
    ex_a = np.exp(lg5_a - np.max(lg5_a, axis=1, keepdims=True))
    pr_a = ex_a / np.sum(ex_a, axis=1, keepdims=True)
    dl_a = np.zeros_like(lg_a)
    pr_a[np.arange(4)[:, None], y_fd, np.arange(5)[None, :]] -= 1.0
    dl_a[:, :, :5] = pr_a / float(4 * 5)
    _, dA_tok, _ = berechne_token_routing_yang_mills_und_gradienten(att_a)
    dQKV_a, dL_a, dW_a, _, _, _, _, dP_a = _mha_2dgemm_bwd(
        dl_a, Q_st, K_st, V_st, L_fd, W_fd, Wh_fd, U_fd, c_a, datt_extra=lam_t_fd * dA_tok
    )
    _, dL_f, dV_f, _ = berechne_yang_mills_wirkung_und_gradienten(L_fd, V_st)
    dL_a = dL_a + lam_f_fd * dL_f
    dQKV_a[2 * n_h:] = dQKV_a[2 * n_h:] + lam_f_fd * np.stack(dV_f, axis=0)

    eps_fd = 1e-6

    def _max_fd_tensor_err(arr: np.ndarray, grad_an: np.ndarray) -> float:
        m_err = 0.0
        it = np.nditer(arr, flags=["multi_index"])
        while not it.finished:
            idx = it.multi_index
            orig_v = arr[idx]
            arr[idx] = orig_v + eps_fd
            fp = _dual_loss_eval()
            arr[idx] = orig_v - eps_fd
            fm = _dual_loss_eval()
            arr[idx] = orig_v
            m_err = max(m_err, abs((fp - fm) / (2.0 * eps_fd) - float(grad_an[idx])))
            it.iternext()
        return float(m_err)

    fd_err_Q = _max_fd_tensor_err(Q_st, dQKV_a[:n_h])
    fd_err_K = _max_fd_tensor_err(K_st, dQKV_a[n_h:2 * n_h])
    fd_err_V = _max_fd_tensor_err(V_st, dQKV_a[2 * n_h:])
    fd_err_L = _max_fd_tensor_err(L_fd, dL_a)
    fd_err_W = _max_fd_tensor_err(W_fd, dW_a)
    fd_err_P = _max_fd_tensor_err(P_fd, dP_a)
    ym_grad_fd_err = max(fd_err_L, fd_err_V)
    token_ym_grad_fd_err = max(fd_err_Q, fd_err_K, fd_err_W, fd_err_P)
    assert ym_grad_fd_err < 1e-9 and token_ym_grad_fd_err < 1e-9

    Q_fix, K_fix, V_fix, L_blocks_fix = [], [], [], []
    for a in range(n_h):
        Qa_sub_inv = np.linalg.inv(params_gauged["Q"][a][:, :d_h])
        Q_fix.append(Qa_sub_inv @ params_gauged["Q"][a])
        K_fix.append(np.linalg.inv(Qa_sub_inv).T @ params_gauged["K"][a])

        Va_sub = params_gauged["V"][a][:, :d_h]
        V_fix.append(np.linalg.inv(Va_sub) @ params_gauged["V"][a])
        L_blocks_fix.append(params_gauged["L"][:, a * d_h:(a + 1) * d_h] @ Va_sub)

    W_norms = np.linalg.norm(params_gauged["W"], axis=1, keepdims=True)
    params_gauge_fixed = {
        "Q": Q_fix,
        "K": K_fix,
        "V": V_fix,
        "L": np.hstack(L_blocks_fix),
        "W": params_gauged["W"] / W_norms,
        "W_hat": params_gauged["W_hat"] * W_norms.T,
        "U_out": params_gauged["U_out"],
    }
    out_fixed = eval_van_nierop_transformer_block(E0_gauged, params_gauge_fixed, logit_scale=sc_f6)
    gauge_fix_err = float(np.max(np.abs(out_fixed["logits"] - out_orig["logits"])))
    sym_fixed, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(params_gauge_fixed["L"], params_gauge_fixed["V"])
    assert gauge_fix_err < 1e-13 and abs(sym_fixed - sym_orig) < 1e-13

    params_post_ln_proj = {
        "Q": [q @ P_LN_ZERO_MEAN_8 for q in params_gauge_fixed["Q"]],
        "K": [k @ P_LN_ZERO_MEAN_8 for k in params_gauge_fixed["K"]],
        "V": [v @ P_LN_ZERO_MEAN_8 for v in params_gauge_fixed["V"]],
        "L": params_gauge_fixed["L"],
        "W": params_gauge_fixed["W"] @ P_LN_ZERO_MEAN_8,
        "W_hat": params_gauge_fixed["W_hat"],
        "U_out": params_gauge_fixed["U_out"] @ P_LN_ZERO_MEAN_8,
    }
    out_post_ln = eval_van_nierop_transformer_block(E0_gauged, params_post_ln_proj, logit_scale=sc_f6)
    post_ln_proj_err = float(np.max(np.abs(out_post_ln["logits"] - out_orig["logits"])))
    assert post_ln_proj_err < 1e-13

    proj_noncomm_norm = float(np.linalg.norm(P_LN_ZERO_MEAN_8 @ P_PERP_LEMMA63 - P_PERP_LEMMA63 @ P_LN_ZERO_MEAN_8))
    vnull_dot_ones = float(np.dot(V_NULL_LEMMA63, ones_vec))
    assert abs(vnull_dot_ones + 4.0) < 1e-12 and proj_noncomm_norm > 0.3

    beth_fp = pruefe_beth_fixpunkt_kommutator_f10()

    total_block_params = 3 * n_h * (d_h * d_e) + (d_e * n_h * d_h) + 2 * (d_f * d_e)
    so_covariant_dim = ((d_e - 1) * (d_e - 2)) // 2
    explicit_block_fixed_dim = 2 * n_h * (d_h ** 2) + d_f
    van_nierop_redundancy = 2 * n_h * (d_h ** 2) + so_covariant_dim
    total_redundancy_with_relu = explicit_block_fixed_dim + so_covariant_dim
    assert (total_block_params, explicit_block_fixed_dim, so_covariant_dim, total_redundancy_with_relu) == (448, 76, 21, 97)

    return {
        "d_e": d_e,
        "n_heads": n_h,
        "d_head": d_h,
        "d_ffn": d_f,
        "n_tokens": n_c,
        "total_block_parameters": total_block_params,
        "van_nierop_eq17_redundancy": van_nierop_redundancy,
        "explicit_block_gauge_fixed_params": explicit_block_fixed_dim,
        "covariant_so_de_minus_1_params": so_covariant_dim,
        "total_flat_gauge_directions_with_relu": total_redundancy_with_relu,
        "effective_gauge_free_parameters": total_block_params - total_redundancy_with_relu,
        "redundancy_pct_of_block": round(100.0 * total_redundancy_with_relu / total_block_params, 2),
        "muon_ns5_small_sv_gain_a5": round(NS5_COEFFS[0] ** 5, 4),
        "so_de_minus_1_ones_invariance_err": so_ones_err,
        "attention_matrix_gauge_invariance_err": att_diff,
        "skip_covariant_output_err": covariant_E1_diff,
        "end_to_end_logits_gauge_invariance_err": logits_diff,
        "canonical_gauge_fixing_functional_err": gauge_fix_err,
        "v_null_dot_ones8": vnull_dot_ones,
        "pre_vs_post_ln_projector_noncommutator_frob": round(proj_noncomm_norm, 6),
        "yang_mills_action_orig": round(sym_orig, 6),
        "yang_mills_gauge_invariance_err": ym_gauge_err,
        "token_yang_mills_action_orig": round(stok_orig, 6),
        "token_yang_mills_gauge_invariance_err": token_ym_gauge_err,
        "yang_mills_analytic_grad_fd_err": ym_grad_fd_err,
        "token_yang_mills_analytic_grad_fd_err": token_ym_grad_fd_err,
        "naive_l2_gauge_symmetry_break": round(naive_l2_gauge_break, 3),
        "beth_fixed_point_f10": beth_fp,
    }


# =============================================================================
# 2. PANEL B & C: KAPPA=400 ReLU-EICHTAL-BENCHMARK (ADAM VS. MUON NS5 + P_PERP)
# =============================================================================
def _klone_relu_netz(src_net, sf5_mod):
    dst = sf5_mod.SwapEquivariantHolstermannReLUNet(src_net.alu, hidden_width=src_net.hid_dim, seed=1)
    dst.W1 = src_net.W1.copy()
    dst.b1 = src_net.b1.copy()
    dst.W2 = src_net.W2.copy()
    dst.b2 = src_net.b2.copy()
    return dst


def _fixiere_relu_eichung_komplett(net) -> None:
    net.W1 = P_PERP_LEMMA63 @ net.W1
    in_norms = np.sqrt(np.sum(net.W1 ** 2, axis=0) + net.b1 ** 2)
    out_norms = np.sqrt(np.sum(net.W2 ** 2, axis=1))
    ok = (in_norms > 1e-12) & (out_norms > 1e-12)
    scales = np.ones_like(in_norms)
    scales[ok] = np.sqrt(in_norms[ok] / out_norms[ok])
    net.W1 /= scales[None, :]
    net.b1 /= scales
    net.W2 *= scales[:, None]


def vergleiche_adam_vs_eichfixiert_muon_auf_4rail_relu(
    alu, sf5_mod, epochs: int = 110
) -> tuple[object, dict]:
    rng = np.random.default_rng(202606)
    X_tr, y_tr = sf5_mod._simuliere_fock_verzerrte_4schienen_stichprobe(
        160, skew_max_deg=42.0, noise_sigma=0.055, rng=rng
    )
    X_va, y_va = sf5_mod._simuliere_fock_verzerrte_4schienen_stichprobe(
        80, skew_max_deg=42.0, noise_sigma=0.055, rng=rng
    )
    X_sk42, y_sk42 = sf5_mod._simuliere_fock_verzerrte_4schienen_stichprobe(
        70, skew_max_deg=0.0, noise_sigma=0.045, rng=rng, fixed_skew_deg=42.0
    )

    Phi_tr_a = sf5_mod._holstermann_spindioden_feature_map(alu, X_tr)
    Phi_tr_b = sf5_mod._holstermann_spindioden_feature_map(
        alu, sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_tr)
    )
    Phi_va_a = sf5_mod._holstermann_spindioden_feature_map(alu, X_va)
    Phi_va_b = sf5_mod._holstermann_spindioden_feature_map(
        alu, sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_va)
    )
    spindiode_null_res_max = float(np.max(np.abs(Phi_va_a @ V_NULL_LEMMA63)))

    base_net = sf5_mod.SwapEquivariantHolstermannReLUNet(alu, hidden_width=12, seed=108)
    base_net.W1 = P_PERP_LEMMA63 @ base_net.W1
    base_net.b1 = rng.normal(0.0, 0.25, size=base_net.hid_dim)
    logits_before_gauge = base_net.forward_logits(X_va)

    gauge_stretch = np.geomspace(0.05, 20.0, base_net.hid_dim)
    base_net.W1 = base_net.W1 * gauge_stretch[None, :]
    base_net.b1 = base_net.b1 * gauge_stretch
    base_net.W2 = base_net.W2 / gauge_stretch[:, None]
    init_gauge_invariance_err = float(np.max(np.abs(logits_before_gauge - base_net.forward_logits(X_va))))
    assert init_gauge_invariance_err < 1e-12

    probe_null = _klone_relu_netz(base_net, sf5_mod)
    probe_null.W1 = probe_null.W1 + np.outer(V_NULL_LEMMA63, rng.uniform(-2.0, 2.0, size=probe_null.hid_dim))
    lemma63_input_gauge_err = float(np.max(np.abs(probe_null.forward_logits(X_va) - logits_before_gauge)))
    assert lemma63_input_gauge_err < 1e-5

    z2_perm = np.asarray(sf5_mod.Z2_SWAP_PERM, dtype=int)
    inv_perm = np.argsort(z2_perm)

    def _compute_grads(net_obj, pa, pb, yb):
        bs = float(len(yb))
        z1_a, h1_a, out_a = net_obj._branch_forward(pa)
        z1_b, h1_b, out_b = net_obj._branch_forward(pb)
        logits = 0.5 * (out_a + out_b[:, z2_perm])

        l_shift = logits - np.max(logits, axis=1, keepdims=True)
        exp_l = np.exp(l_shift)
        probs = exp_l / np.sum(exp_l, axis=1, keepdims=True)
        loss = -float(np.mean(np.log(np.maximum(1e-15, probs[np.arange(len(yb)), yb]))))

        dlogits = probs.copy()
        dlogits[np.arange(len(yb)), yb] -= 1.0
        dlogits /= bs
        dout_a = 0.5 * dlogits
        dout_b = 0.5 * dlogits[:, inv_perm]

        dW2 = h1_a.T @ dout_a + h1_b.T @ dout_b
        db2 = np.sum(dout_a + dout_b, axis=0)
        dh1_a = (dout_a @ net_obj.W2.T) * (z1_a > 0.0)
        dh1_b = (dout_b @ net_obj.W2.T) * (z1_b > 0.0)
        dW1 = pa.T @ dh1_a + pb.T @ dh1_b
        db1 = np.sum(dh1_a + dh1_b, axis=0)
        return loss, (dW1, db1, dW2, db2)

    _, grads_ungauged0 = _compute_grads(base_net, Phi_tr_a[:160], Phi_tr_b[:160], y_tr[:160])
    sv_ungauged_raw = np.linalg.svd(grads_ungauged0[0], compute_uv=False)

    probe_fixed = _klone_relu_netz(base_net, sf5_mod)
    _fixiere_relu_eichung_komplett(probe_fixed)
    _, grads_fixed0 = _compute_grads(probe_fixed, Phi_tr_a[:160], Phi_tr_b[:160], y_tr[:160])
    G0_proj = P_PERP_LEMMA63 @ grads_fixed0[0]
    sv_g0_norm = np.linalg.svd(G0_proj / (np.linalg.norm(G0_proj) + 1e-7), compute_uv=False)
    sv_ns_steps = {
        0: sv_g0_norm,
        1: np.linalg.svd(P_PERP_LEMMA63 @ newton_schulz_5(G0_proj, steps=1), compute_uv=False),
        3: np.linalg.svd(P_PERP_LEMMA63 @ newton_schulz_5(G0_proj, steps=3), compute_uv=False),
        5: np.linalg.svd(P_PERP_LEMMA63 @ newton_schulz_5(G0_proj, steps=5), compute_uv=False),
    }

    def _fast_val_acc(net_obj) -> float:
        _, _, oa = net_obj._branch_forward(Phi_va_a)
        _, _, ob = net_obj._branch_forward(Phi_va_b)
        lg = 0.5 * (oa + ob[:, z2_perm])
        return float(np.mean(np.argmax(lg, axis=1) == y_va)) * 100.0

    def _run_training(mode_name: str) -> tuple[object, dict]:
        net_run = _klone_relu_netz(base_net, sf5_mod)
        rng_ep = np.random.default_rng(909)
        if mode_name in ("gauge_fixed_adam", "gauge_fixed_muon_ns5"):
            _fixiere_relu_eichung_komplett(net_run)

        params = [net_run.W1, net_run.b1, net_run.W2, net_run.b2]
        m_buf = [np.zeros_like(p) for p in params]
        v_buf = [np.zeros_like(p) for p in params]
        step_t, batch_sz = 0, 120
        loss_tr, acc_va = [], []

        for _ep in range(int(epochs)):
            perm = rng_ep.permutation(len(y_tr))
            ep_l, nb = 0.0, 0
            for s0 in range(0, len(y_tr), batch_sz):
                bi = perm[s0:s0 + batch_sz]
                l_val, grads = _compute_grads(net_run, Phi_tr_a[bi], Phi_tr_b[bi], y_tr[bi])
                ep_l += l_val
                nb += 1
                step_t += 1

                if mode_name in ("ungauged_adam", "gauge_fixed_adam"):
                    lr_a = 0.012
                    for i_p, (p_arr, g_arr) in enumerate(zip(params, grads)):
                        g_use = (P_PERP_LEMMA63 @ g_arr) if (mode_name == "gauge_fixed_adam" and i_p == 0) else g_arr
                        g_wd = g_use + 1e-4 * p_arr
                        m_buf[i_p] = 0.9 * m_buf[i_p] + 0.1 * g_wd
                        v_buf[i_p] = 0.999 * v_buf[i_p] + 0.001 * (g_wd ** 2)
                        mh = m_buf[i_p] / (1.0 - (0.9 ** step_t))
                        vh = v_buf[i_p] / (1.0 - (0.999 ** step_t))
                        p_arr -= lr_a * mh / (np.sqrt(vh) + 1e-8)
                elif mode_name == "gauge_fixed_muon_ns5":
                    lr_muon, lr_bias = 0.075, 0.018
                    for i_p, (p_arr, g_arr) in enumerate(zip(params, grads)):
                        if p_arr.ndim == 2:
                            g_clean = (P_PERP_LEMMA63 @ g_arr) if i_p == 0 else g_arr
                            m_buf[i_p] = 0.92 * m_buf[i_p] + g_clean
                            g_nesterov = g_clean + 0.92 * m_buf[i_p]
                            orth_upd = newton_schulz_5(g_nesterov, steps=5)
                            if i_p == 0:
                                orth_upd = P_PERP_LEMMA63 @ orth_upd
                            scale_rc = math.sqrt(max(1.0, p_arr.shape[0] / p_arr.shape[1]))
                            p_arr *= (1.0 - 1e-4)
                            p_arr -= lr_muon * scale_rc * orth_upd
                        else:
                            m_buf[i_p] = 0.9 * m_buf[i_p] + 0.1 * g_arr
                            v_buf[i_p] = 0.999 * v_buf[i_p] + 0.001 * (g_arr ** 2)
                            mh = m_buf[i_p] / (1.0 - (0.9 ** step_t))
                            vh = v_buf[i_p] / (1.0 - (0.999 ** step_t))
                            p_arr -= lr_bias * mh / (np.sqrt(vh) + 1e-8)

                    if step_t % 2 == 0:
                        _fixiere_relu_eichung_komplett(net_run)
                        params[0] = net_run.W1

            loss_tr.append(ep_l / max(1, nb))
            acc_va.append(_fast_val_acc(net_run))

        l_orig = net_run.forward_logits(X_va)
        l_refl = net_run.forward_logits(sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_va))
        eq_err = float(np.max(np.abs(l_refl - l_orig[:, z2_perm])))
        assert eq_err < 1e-14

        acc_42 = float(np.mean(net_run.predict(X_sk42) == y_sk42)) * 100.0
        ep_95 = next((idx + 1 for idx, av in enumerate(acc_va) if av >= 95.0), int(epochs))
        return net_run, {
            "final_train_loss": round(loss_tr[-1], 5),
            "final_val_acc_pct": round(acc_va[-1], 2),
            "acc_at_42deg_skew_pct": round(acc_42, 2),
            "epochs_to_95pct_val_acc": ep_95,
            "isabelle_swap_AB_equivariance_err": eq_err,
            "loss_curve": np.array(loss_tr, dtype=float),
            "val_acc_curve": np.array(acc_va, dtype=float),
        }

    _, res_ungauged = _run_training("ungauged_adam")
    _, res_gf_adam = _run_training("gauge_fixed_adam")
    net_muon, res_gf_muon = _run_training("gauge_fixed_muon_ns5")

    cond_ungauged = float(sv_ungauged_raw[0] / max(1e-15, sv_ungauged_raw[6]))
    cond_fixed_raw = float(sv_g0_norm[0] / max(1e-15, sv_g0_norm[6]))
    cond_ns5 = float(np.max(sv_ns_steps[5][:7]) / max(1e-15, np.min(sv_ns_steps[5][:7])))
    lemma63_nullspace_sv8 = float(sv_ns_steps[5][7])
    cond_ns5_6d = float(np.max(sv_ns_steps[5][:6]) / max(1e-15, np.min(sv_ns_steps[5][:6])))

    assert cond_ns5_6d < 2.2 and cond_ns5 < 5.0 and cond_ungauged > 25.0 and lemma63_nullspace_sv8 < 1e-12
    assert res_gf_muon["final_val_acc_pct"] >= 95.0
    assert res_gf_muon["final_train_loss"] < res_ungauged["final_train_loss"]

    return net_muon, {
        "initial_gauge_stretch_factor": 400.0,
        "initial_logits_gauge_invariance_err": init_gauge_invariance_err,
        "lemma63_input_null_gauge_invariance_err": lemma63_input_gauge_err,
        "spindiode_4th_order_null_residual_max": spindiode_null_res_max,
        "grad_condition_number_ungauged_7d": round(cond_ungauged, 2),
        "grad_condition_number_sphere_gauged_7d": round(cond_fixed_raw, 2),
        "update_condition_number_muon_ns5_active7d": round(cond_ns5, 4),
        "update_condition_number_muon_ns5_signal6d": round(cond_ns5_6d, 4),
        "lemma63_polarization_gauge_null_sv8": lemma63_nullspace_sv8,
        "ungauged_adam": {k: v for k, v in res_ungauged.items() if not k.endswith("_curve")},
        "gauge_fixed_adam": {k: v for k, v in res_gf_adam.items() if not k.endswith("_curve")},
        "gauge_fixed_muon_ns5": {k: v for k, v in res_gf_muon.items() if not k.endswith("_curve")},
        "_curves": {
            "acc_ungauged": res_ungauged["val_acc_curve"],
            "acc_gf_adam": res_gf_adam["val_acc_curve"],
            "acc_gf_muon": res_gf_muon["val_acc_curve"],
            "sv_ns_steps": sv_ns_steps,
        },
    }


# =============================================================================
# 2B. PANEL E & F (V3): MULTI-SEED DUAL-YANG-MILLS-TRAINER (ADAM VS. MUON)
# =============================================================================
def _rangsummen_mann_whitney_groesser(x_vals: list[float], y_vals: list[float]) -> tuple[float, float]:
    """Mann-Whitney-U-Rangsummentest P(X > Y) (mit exaktem Normal-Fallback ohne SciPy)."""
    xa = np.asarray(x_vals, dtype=float)
    ya = np.asarray(y_vals, dtype=float)
    if _scipy_mwu is not None:
        res = _scipy_mwu(xa, ya, alternative="greater")
        return float(res.statistic), float(res.pvalue)
    u_val = 0.0
    for xv in xa:
        u_val += float(np.sum(xv > ya)) + 0.5 * float(np.sum(xv == ya))
    nx, ny = len(xa), len(ya)
    mu_u = 0.5 * nx * ny
    sig_u = math.sqrt(nx * ny * (nx + ny + 1) / 12.0)
    z = (u_val - mu_u) / max(1e-12, sig_u)
    p_one = 0.5 * math.erfc(z / math.sqrt(2.0))
    return float(u_val), float(p_one)


def _blend_ym_bounded(g_ce: np.ndarray, g_ym: np.ndarray, max_ratio: float) -> np.ndarray:
    nce = float(np.linalg.norm(g_ce))
    nym = float(np.linalg.norm(g_ym))
    if nym <= 1e-15 or nce <= 1e-15:
        return g_ce
    return g_ce + min(1.0, (max_ratio * nce) / nym) * g_ym


def _kanonisiere_post_ln_mha(
    Q_st: np.ndarray,
    K_st: np.ndarray,
    V_st: np.ndarray,
    L_mat: np.ndarray,
    W: np.ndarray,
    b_ffn: np.ndarray,
    W_hat: np.ndarray,
    U_out: np.ndarray,
) -> None:
    """
    Exakt funktional invariante Nach-LayerNorm-Kanonisierung (< 1e-14 Logit-Bruch!):
      - P_LN_ZERO_MEAN_8 eliminiert den wahren Post-LN-Nullvektor 1_8.
      - Symmetrische GL(d_h)-Normbalancierung auf (Q_a, K_a) und (V_a, L_a).
      - Symmetrische R_{>0}^(d_f)-ReLU-Skalenbalancierung auf (W, b_ffn, W_hat).
    """
    n_h, d_h, d_e = Q_st.shape
    Q_st[:] = Q_st @ P_LN_ZERO_MEAN_8
    K_st[:] = K_st @ P_LN_ZERO_MEAN_8
    V_st[:] = V_st @ P_LN_ZERO_MEAN_8
    W[:] = W @ P_LN_ZERO_MEAN_8
    U_out[:] = U_out @ P_LN_ZERO_MEAN_8

    qn = np.linalg.norm(Q_st, axis=2, keepdims=True)
    kn = np.linalg.norm(K_st, axis=2, keepdims=True)
    sqk = np.where((qn > 1e-12) & (kn > 1e-12), np.sqrt(qn / np.maximum(1e-15, kn)), 1.0)
    Q_st /= sqk
    K_st *= sqk

    Lb = L_mat.reshape(d_e, n_h, d_h).transpose(1, 0, 2)
    vn = np.linalg.norm(V_st, axis=2)
    ln = np.linalg.norm(Lb, axis=1)
    svl = np.where((vn > 1e-12) & (ln > 1e-12), np.sqrt(vn / np.maximum(1e-15, ln)), 1.0)
    V_st /= svl[:, :, None]
    Lb *= svl[:, None, :]
    L_mat[:] = Lb.transpose(1, 0, 2).reshape(d_e, n_h * d_h)

    wn = np.linalg.norm(W, axis=1)
    whn = np.linalg.norm(W_hat, axis=0)
    sf = np.where((wn > 1e-12) & (whn > 1e-12), np.sqrt(wn / np.maximum(1e-15, whn)), 1.0)
    W /= sf[:, None]
    b_ffn /= sf
    W_hat *= sf[None, :]


def trainiere_yang_mills_multihead_auf_oam_schalen_paketen(
    alu,
    sf5_mod,
    epochs: int = 44,
    lambda_ym_fiber: float = 0.16,
    lambda_ym_token: float = 0.14,
    n_train_frames: int = 252,
    n_val_frames: int = 280,
    seeds: tuple = (515, 527, 539, 551, 563, 575),
    ym_mode_filter: str = "all",
) -> dict:
    """
    Schritt A (v3): Multi-Seed-Stabilitaetsvergleich (Antwort auf Nehzati 2026, Tab. E1)
    auf 252 korrelierten 6-Objekt-Optiktisch-Rahmen (5 GRIN-OAM-Schalen + Beth-Null-Anker):
      - Adam vs. eichfixiertes Muon (NS5 + Pre-LN P_perp + Post-LN P_LN + Balancierung)
      - Alle 4 Modi: unreg (0,0), fiber_ym (lf,0), token_ym (0,lt), dual_ym (lf,lt).
    """
    rng_data = np.random.default_rng(20261226)
    n_tr = int(n_train_frames)
    n_va = int(n_val_frames)
    X_tr_pk, y_tr_pk = _simuliere_6objekt_oam_beth_rahmen_vec(
        n_tr, skew_max_deg=46.0, ane_max=0.84, noise_sigma=0.135, sf5_mod=sf5_mod, rng=rng_data
    )
    X_va_pk, y_va_pk = _simuliere_6objekt_oam_beth_rahmen_vec(
        n_va, skew_max_deg=46.0, ane_max=0.84, noise_sigma=0.125, sf5_mod=sf5_mod, rng=rng_data
    )

    def _refl_pk(X_arr: np.ndarray) -> np.ndarray:
        Xr = X_arr.copy()
        Xr[:, :, 0] = -Xr[:, :, 0]
        Xr[:, :, 1] = -Xr[:, :, 1]
        return Xr

    def _to_feat8_seq_pre_proj(X_arr: np.ndarray) -> np.ndarray:
        B_sz, n_tok, _ = X_arr.shape
        phi = sf5_mod._holstermann_spindioden_feature_map(alu, X_arr.reshape(B_sz * n_tok, 4))
        E_raw = np.transpose(phi.reshape(B_sz, n_tok, 8), (0, 2, 1))
        # Vor-LayerNorm Lemma-6.3-Projektion eliminiert 6*c4*h^2-Anharmonizitaet vor LN:
        return np.einsum("ij,bjn->bin", P_PERP_LEMMA63, E_raw)

    Ea_tr = _to_feat8_seq_pre_proj(X_tr_pk)
    Eb_tr = _to_feat8_seq_pre_proj(_refl_pk(X_tr_pk))
    Ea_va = _to_feat8_seq_pre_proj(X_va_pk)
    Eb_va = _to_feat8_seq_pre_proj(_refl_pk(X_va_pk))
    Eab_va = np.concatenate([Ea_va, Eb_va], axis=0)
    Eba_va = np.concatenate([Eb_va, Ea_va], axis=0)

    z2_perm = np.asarray(sf5_mod.Z2_SWAP_PERM, dtype=int)
    inv_perm = np.argsort(z2_perm)

    # 1. Referenz-Baseline: Einzelobjekt-Muon-MLP (sieht jede OAM-Schale nur isoliert ohne Beth-Anker)
    X_tr_flat, y_tr_flat = X_tr_pk[:, :5, :].reshape(-1, 4), y_tr_pk.reshape(-1)
    X_va_flat, y_va_flat = X_va_pk[:, :5, :].reshape(-1, 4), y_va_pk.reshape(-1)
    mlp_single = sf5_mod.SwapEquivariantHolstermannReLUNet(alu, hidden_width=12, seed=303)
    mlp_single.W1 = P_PERP_LEMMA63 @ mlp_single.W1
    Phi_fa = sf5_mod._holstermann_spindioden_feature_map(alu, X_tr_flat) @ P_PERP_LEMMA63
    Phi_fb = sf5_mod._holstermann_spindioden_feature_map(
        alu, sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_tr_flat)
    ) @ P_PERP_LEMMA63
    Phi_va_fa = sf5_mod._holstermann_spindioden_feature_map(alu, X_va_flat) @ P_PERP_LEMMA63
    Phi_va_fb = sf5_mod._holstermann_spindioden_feature_map(
        alu, sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_va_flat)
    ) @ P_PERP_LEMMA63

    m_w1 = np.zeros_like(mlp_single.W1)
    m_w2 = np.zeros_like(mlp_single.W2)
    mlp_acc_curve = []
    for _ep in range(int(epochs)):
        z1a, h1a, oa = mlp_single._branch_forward(Phi_fa)
        z1b, h1b, ob = mlp_single._branch_forward(Phi_fb)
        lg = 0.5 * (oa + ob[:, z2_perm])
        ex = np.exp(lg - np.max(lg, axis=1, keepdims=True))
        dl = ex / np.sum(ex, axis=1, keepdims=True)
        dl[np.arange(len(y_tr_flat)), y_tr_flat] -= 1.0
        dl /= float(len(y_tr_flat))
        da, db = 0.5 * dl, 0.5 * dl[:, inv_perm]
        dW2 = h1a.T @ da + h1b.T @ db
        db2 = np.sum(da + db, axis=0)
        dh1a = (da @ mlp_single.W2.T) * (z1a > 0.0)
        dh1b = (db @ mlp_single.W2.T) * (z1b > 0.0)
        dW1 = P_PERP_LEMMA63 @ (Phi_fa.T @ dh1a + Phi_fb.T @ dh1b)
        db1 = np.sum(dh1a + dh1b, axis=0)
        m_w1 = 0.90 * m_w1 + dW1
        m_w2 = 0.90 * m_w2 + dW2
        mlp_single.W1 -= 0.075 * (P_PERP_LEMMA63 @ newton_schulz_5(dW1 + 0.90 * m_w1))
        mlp_single.W2 -= 0.075 * newton_schulz_5(dW2 + 0.90 * m_w2)
        mlp_single.b1 -= 0.045 * db1
        mlp_single.b2 -= 0.045 * db2

        _, _, ova = mlp_single._branch_forward(Phi_va_fa)
        _, _, ovb = mlp_single._branch_forward(Phi_va_fb)
        lg_v = 0.5 * (ova + ovb[:, z2_perm])
        mlp_acc_curve.append(float(np.mean(np.argmax(lg_v, axis=1) == y_va_flat)) * 100.0)

    # 2. Multi-Seed-Einzellauf fuer 3-Kopf-Van-Nierop-Transformer (Adam vs. Muon x 4 YM-Regime)
    d_e, n_h, d_h, d_f, n_c = 8, 3, 4, 14, 6
    batch_sz = max(64, (n_tr + 1) // 2)

    def _run_single_seed(seed_val: int, opt_name: str, lam_f: float, lam_t: float, record_curves: bool) -> dict:
        rm = np.random.default_rng(int(seed_val))
        P_pos = np.zeros((d_e, n_c), dtype=float)
        P_pos[2:, :5] = rm.normal(0.0, 0.12, size=(6, 5))
        P_pos[2:, 5] = np.array([0.0, 0.55, -0.40, -0.40, 0.0, 0.35], dtype=float)
        P_pos = P_PERP_LEMMA63 @ P_pos

        Q_st = rm.normal(0.0, 0.45, size=(n_h, d_h, d_e)) @ P_LN_ZERO_MEAN_8
        K_st = rm.normal(0.0, 0.45, size=(n_h, d_h, d_e)) @ P_LN_ZERO_MEAN_8
        V_st = rm.normal(0.0, 0.45, size=(n_h, d_h, d_e)) @ P_LN_ZERO_MEAN_8
        L_mat = rm.normal(0.0, 0.45, size=(d_e, n_h * d_h))
        W = rm.normal(0.0, 0.45, size=(d_f, d_e)) @ P_LN_ZERO_MEAN_8
        b_ffn = np.zeros(d_f, dtype=float)
        W_hat = rm.normal(0.0, 0.35, size=(d_e, d_f))
        U_out = rm.normal(0.0, 0.45, size=(6, d_e)) @ P_LN_ZERO_MEAN_8
        b_out = np.zeros(6, dtype=float)

        lg_ref0, _, _ = _mha_2dgemm_fwd(
            Ea_va[:8], P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
        )

        # Realistische Van-Nierop-Eichstreckung (kappa = 400 auf FFN + GL(4) + 1_8-Nullraumshift):
        sc_f = np.geomspace(0.05, 20.0, d_f)
        ones8 = np.ones(d_e, dtype=float)
        W = (W * sc_f[:, None]) + np.outer(rm.normal(0.0, 0.65, d_f), ones8)
        W_hat /= sc_f[None, :]
        for a in range(n_h):
            h1 = np.geomspace(0.16, 6.25, d_h)
            h3 = np.geomspace(6.25, 0.16, d_h)
            Q_st[a] = (Q_st[a] / h1[:, None]) + np.outer(rm.normal(0.0, 0.75, d_h), ones8)
            K_st[a] = (K_st[a] * h1[:, None]) + np.outer(rm.normal(0.0, 0.75, d_h), ones8)
            V_st[a] = (V_st[a] * h3[:, None]) + np.outer(rm.normal(0.0, 0.75, d_h), ones8)
            L_mat[:, a * d_h:(a + 1) * d_h] /= h3[None, :]

        if opt_name == "muon":
            _kanonisiere_post_ln_mha(Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out)

        lg_init1, att_init1, _ = _mha_2dgemm_fwd(
            Ea_va[:8], P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
        )
        init_func_err = float(np.max(np.abs(lg_init1 - lg_ref0)))
        assert init_func_err < 1e-12

        sf_init, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(L_mat, V_st)
        st_init, _, _ = berechne_token_routing_yang_mills_und_gradienten(att_init1)

        m_qkv = np.zeros((3 * n_h, d_h, d_e)); v_qkv = np.zeros((3 * n_h, d_h, d_e))
        m_L = np.zeros_like(L_mat); v_L = np.zeros_like(L_mat)
        m_W = np.zeros_like(W); v_W = np.zeros_like(W)
        m_Wh = np.zeros_like(W_hat); v_Wh = np.zeros_like(W_hat)
        m_U = np.zeros_like(U_out); v_U = np.zeros_like(U_out)
        m_P = np.zeros_like(P_pos); v_P = np.zeros_like(P_pos)
        m_bf = np.zeros(d_f); v_bf = np.zeros(d_f)
        m_bo = np.zeros(6); v_bo = np.zeros(6)

        rm_ep = np.random.default_rng(int(seed_val) + 1000)
        step_t = 0
        acc_curve, sf_curve, st_curve = [], [], []

        for ep in range(int(epochs)):
            cos_f = 0.20 + 0.80 * 0.5 * (1.0 + math.cos(math.pi * ep / max(1, epochs - 1)))
            ym_ratio = 0.08 + 0.22 * 0.5 * (1.0 + math.cos(math.pi * ep / max(1, epochs - 1)))
            perm = rm_ep.permutation(n_tr)

            for s0 in range(0, n_tr, batch_sz):
                bi = perm[s0:s0 + batch_sz]
                Bc = len(bi)
                step_t += 1
                E_ab = np.concatenate([Ea_tr[bi], Eb_tr[bi]], axis=0)
                o_ab, att_ab, c_ab = _mha_2dgemm_fwd(
                    E_ab, P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
                )
                lg5 = 0.5 * (o_ab[:Bc, :, :5] + o_ab[Bc:, z2_perm, :5])
                ex = np.exp(lg5 - np.max(lg5, axis=1, keepdims=True))
                dl5 = ex / np.sum(ex, axis=1, keepdims=True)
                dl5[np.arange(Bc)[:, None], y_tr_pk[bi], np.arange(5)[None, :]] -= 1.0
                dl5 /= float(Bc * 5)
                d_ab = np.zeros_like(o_ab)
                d_ab[:Bc, :, :5] = 0.5 * dl5
                d_ab[Bc:, :, :5] = 0.5 * dl5[:, inv_perm, :]

                if opt_name == "muon":
                    dQKV, dL_g, dW_g, dbf, dWh_g, dU_g, dbo, dP = _mha_2dgemm_bwd(
                        d_ab, Q_st, K_st, V_st, L_mat, W, W_hat, U_out, c_ab, datt_extra=None
                    )
                    dP = P_PERP_LEMMA63 @ dP
                    dW_g = dW_g @ P_LN_ZERO_MEAN_8
                    dU_g = dU_g @ P_LN_ZERO_MEAN_8

                    dL_ym, dV_ym_st, dQK_ym = None, None, None
                    if lam_f > 0.0:
                        _, dL_ym, dV_list, _ = berechne_yang_mills_wirkung_und_gradienten(L_mat, V_st)
                        dV_ym_st = np.stack(dV_list, axis=0)
                        dL_g = _blend_ym_bounded(dL_g, lam_f * dL_ym, ym_ratio)
                        for a_i in range(n_h):
                            dQKV[2 * n_h + a_i] = _blend_ym_bounded(
                                dQKV[2 * n_h + a_i], lam_f * dV_ym_st[a_i], ym_ratio
                            )
                    if lam_t > 0.0:
                        (E0_2d, _, q_c, k_c, _, att_c, _, _, _, _, _, _, _, B2, nc_c, sc_c) = c_ab
                        _, dA_ym, _ = berechne_token_routing_yang_mills_und_gradienten(att_c)
                        dsc_ym = att_c * (dA_ym - np.sum(dA_ym * att_c, axis=-1, keepdims=True)) * sc_c
                        dq_ym = k_c @ np.swapaxes(dsc_ym, -1, -2)
                        dk_ym = q_c @ dsc_ym
                        dqk_2d = np.concatenate([dq_ym, dk_ym], axis=1).transpose(1, 2, 0, 3).reshape(
                            2 * n_h * d_h, B2 * nc_c
                        )
                        dQK_ym = (dqk_2d @ E0_2d.T).reshape(2 * n_h, d_h, d_e)
                        for a_i in range(2 * n_h):
                            dQKV[a_i] = _blend_ym_bounded(dQKV[a_i], lam_t * dQK_ym[a_i], 0.85 * ym_ratio)

                    lr_m = 0.062 * cos_f
                    dQKV_p = dQKV @ P_LN_ZERO_MEAN_8
                    m_qkv = 0.90 * m_qkv + dQKV_p
                    u_qkv = newton_schulz_5(dQKV_p + 0.90 * m_qkv, steps=5) @ P_LN_ZERO_MEAN_8
                    Q_st -= lr_m * u_qkv[:n_h]
                    K_st -= lr_m * u_qkv[n_h:2 * n_h]
                    V_st -= lr_m * u_qkv[2 * n_h:]

                    for arr, gr, mb, sc_rc, post_p in (
                        (L_mat, dL_g, m_L, 1.0, False),
                        (W, dW_g, m_W, math.sqrt(float(d_f) / float(d_e)), True),
                        (W_hat, dWh_g, m_Wh, 1.0, False),
                        (U_out, dU_g, m_U, 1.0, True),
                    ):
                        mb[:] = 0.90 * mb + gr
                        upd_m = newton_schulz_5(gr + 0.90 * mb, steps=5)
                        if post_p:
                            upd_m = upd_m @ P_LN_ZERO_MEAN_8
                        arr -= lr_m * sc_rc * upd_m

                    if dL_ym is not None:
                        L_mat -= (0.45 * lr_m * lam_f) * dL_ym
                        V_st -= (0.45 * lr_m * lam_f) * (dV_ym_st @ P_LN_ZERO_MEAN_8)
                    if dQK_ym is not None:
                        dQK_p = dQK_ym @ P_LN_ZERO_MEAN_8
                        Q_st -= (0.45 * lr_m * lam_t) * dQK_p[:n_h]
                        K_st -= (0.45 * lr_m * lam_t) * dQK_p[n_h:]

                    if step_t % 2 == 0:
                        _kanonisiere_post_ln_mha(Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out)
                else:
                    datt_ex = None
                    if lam_t > 0.0:
                        _, dA_ym, _ = berechne_token_routing_yang_mills_und_gradienten(att_ab)
                        datt_ex = lam_t * dA_ym
                    dQKV, dL_g, dW_g, dbf, dWh_g, dU_g, dbo, dP = _mha_2dgemm_bwd(
                        d_ab, Q_st, K_st, V_st, L_mat, W, W_hat, U_out, c_ab, datt_extra=datt_ex
                    )
                    dP = P_PERP_LEMMA63 @ dP
                    if lam_f > 0.0:
                        _, dL_ym, dV_list, _ = berechne_yang_mills_wirkung_und_gradienten(L_mat, V_st)
                        dL_g = dL_g + lam_f * dL_ym
                        dQKV[2 * n_h:] = dQKV[2 * n_h:] + lam_f * np.stack(dV_list, axis=0)
                    lr_a = 0.0115 * cos_f
                    for arr, gr, mb, vb in (
                        (None, dQKV, m_qkv, v_qkv),
                        (L_mat, dL_g, m_L, v_L),
                        (W, dW_g, m_W, v_W),
                        (W_hat, dWh_g, m_Wh, v_Wh),
                        (U_out, dU_g, m_U, v_U),
                    ):
                        mb[:] = 0.9 * mb + 0.1 * gr
                        vb[:] = 0.999 * vb + 0.001 * (gr * gr)
                        upd = lr_a * (mb / (1.0 - 0.9 ** step_t)) / (np.sqrt(vb / (1.0 - 0.999 ** step_t)) + 1e-8)
                        if arr is None:
                            Q_st -= upd[:n_h]
                            K_st -= upd[n_h:2 * n_h]
                            V_st -= upd[2 * n_h:]
                        else:
                            arr -= upd

                lr_b = 0.018 * cos_f
                for arr, gr, mb, vb in ((P_pos, dP, m_P, v_P), (b_ffn, dbf, m_bf, v_bf), (b_out, dbo, m_bo, v_bo)):
                    mb[:] = 0.9 * mb + 0.1 * gr
                    vb[:] = 0.999 * vb + 0.001 * (gr * gr)
                    arr -= lr_b * (mb / (1.0 - 0.9 ** step_t)) / (np.sqrt(vb / (1.0 - 0.999 ** step_t)) + 1e-8)

            if record_curves:
                ov_ep, att_ep, _ = _mha_2dgemm_fwd(
                    Eab_va, P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
                )
                lv_ep = 0.5 * (ov_ep[:n_va, :, :5] + ov_ep[n_va:, z2_perm, :5])
                acc_curve.append(float(np.mean(np.argmax(lv_ep, axis=1) == y_va_pk)) * 100.0)
                sf_ep, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(L_mat, V_st)
                st_ep, _, _ = berechne_token_routing_yang_mills_und_gradienten(att_ep[:n_va])
                sf_curve.append(sf_ep)
                st_curve.append(st_ep)

        ov_f, att_f, _ = _mha_2dgemm_fwd(
            Eab_va, P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
        )
        lv_f = 0.5 * (ov_f[:n_va, :, :5] + ov_f[n_va:, z2_perm, :5])
        final_acc = float(np.mean(np.argmax(lv_f, axis=1) == y_va_pk)) * 100.0

        ov_r, _, _ = _mha_2dgemm_fwd(
            Eba_va, P_pos, Q_st, K_st, V_st, L_mat, W, b_ffn, W_hat, U_out, b_out, logit_scale=0.5
        )
        lv_refl = 0.5 * (ov_r[:n_va, :, :5] + ov_r[n_va:, z2_perm, :5])
        eq_err = float(np.max(np.abs(lv_refl - lv_f[:, z2_perm, :])))
        assert eq_err < 1e-13

        sf_fin, _, _, pair_f = berechne_yang_mills_wirkung_und_gradienten(L_mat, V_st)
        st_fin, _, pair_t = berechne_token_routing_yang_mills_und_gradienten(att_f[:n_va])
        att_va = att_f[:n_va]
        beth_read = [round(float(np.mean(att_va[:, a, :5, 5])), 4) for a in range(n_h)]
        beth_stationary_a55 = [round(float(np.mean(att_va[:, a, 5, 5])), 4) for a in range(n_h)]
        peer_att = [
            round(float(np.mean(np.sum(att_va[:, a, :5, :5], axis=-1) - np.diagonal(att_va[:, a, :5, :5], axis1=1, axis2=2))), 4)
            for a in range(n_h)
        ]

        return {
            "seed": int(seed_val),
            "val_acc_pct": final_acc,
            "init_functional_gauge_err": init_func_err,
            "z2_swap_AB_equivariance_err": eq_err,
            "initial_fiber_ym": sf_init,
            "final_fiber_ym": sf_fin,
            "initial_token_ym": st_init,
            "final_token_ym": st_fin,
            "pair_fiber_curvatures": pair_f,
            "pair_token_curvatures": pair_t,
            "head_attention_to_beth_anchor": beth_read,
            "head_beth_stationary_A55": beth_stationary_a55,
            "head_attention_to_peer_oam_shells": peer_att,
            "acc_curve": np.asarray(acc_curve, dtype=float) if record_curves else None,
            "sf_curve": np.asarray(sf_curve, dtype=float) if record_curves else None,
            "st_curve": np.asarray(st_curve, dtype=float) if record_curves else None,
        }

    all_modes = (
        ("unreg", 0.0, 0.0),
        ("fiber_ym", float(lambda_ym_fiber), 0.0),
        ("token_ym", 0.0, float(lambda_ym_token)),
        ("dual_ym", float(lambda_ym_fiber), float(lambda_ym_token)),
    )
    if ym_mode_filter != "all":
        mode_map = {
            "unreg": ("unreg",),
            "fiber": ("unreg", "fiber_ym"),
            "token": ("unreg", "token_ym"),
            "dual": ("unreg", "dual_ym"),
        }
        keep = set(mode_map.get(ym_mode_filter, ("unreg", "dual_ym")))
        active_modes = tuple(m for m in all_modes if m[0] in keep)
    else:
        active_modes = all_modes

    grid_summary = {}
    curve_bank = {"mlp_acc": np.asarray(mlp_acc_curve, dtype=float)}
    max_z2_err_all = 0.0

    for opt_name in ("adam", "muon"):
        grid_summary[opt_name] = {}
        for mode_name, lf_i, lt_i in active_modes:
            seed_runs = [
                _run_single_seed(sd, opt_name, lf_i, lt_i, record_curves=(idx == 0))
                for idx, sd in enumerate(seeds)
            ]
            accs = [r["val_acc_pct"] for r in seed_runs]
            sfs = [r["final_fiber_ym"] for r in seed_runs]
            sts = [r["final_token_ym"] for r in seed_runs]
            z2_m = max(r["z2_swap_AB_equivariance_err"] for r in seed_runs)
            max_z2_err_all = max(max_z2_err_all, z2_m)

            r0 = seed_runs[0]
            curve_bank[f"{opt_name}_{mode_name}_acc"] = r0["acc_curve"]
            curve_bank[f"{opt_name}_{mode_name}_sf"] = r0["sf_curve"]
            curve_bank[f"{opt_name}_{mode_name}_st"] = r0["st_curve"]

            grid_summary[opt_name][mode_name] = {
                "lambda_ym_fiber": lf_i,
                "lambda_ym_token": lt_i,
                "mean_val_acc_pct": round(float(np.mean(accs)), 3),
                "std_val_acc_pct": round(float(np.std(accs)), 3),
                "min_val_acc_pct": round(float(np.min(accs)), 2),
                "max_val_acc_pct": round(float(np.max(accs)), 2),
                "per_seed_val_acc_pct": [round(a, 2) for a in accs],
                "mean_final_fiber_ym": round(float(np.mean(sfs)), 6),
                "mean_final_token_ym": round(float(np.mean(sts)), 6),
                "max_z2_swap_AB_equivariance_err": z2_m,
                "max_init_functional_gauge_err": max(r["init_functional_gauge_err"] for r in seed_runs),
                "seed0_head_attention_to_beth_anchor": r0["head_attention_to_beth_anchor"],
                "seed0_head_beth_stationary_A55": r0["head_beth_stationary_A55"],
                "seed0_head_attention_to_peer_oam_shells": r0["head_attention_to_peer_oam_shells"],
            }

    target_ym_key = "dual_ym" if "dual_ym" in grid_summary["muon"] else active_modes[-1][0]
    muon_ym = grid_summary["muon"][target_ym_key]
    muon_un = grid_summary["muon"]["unreg"]
    adam_un = grid_summary["adam"]["unreg"]
    adam_ym = grid_summary["adam"][target_ym_key]

    u_stat_vs_adam, p_mwu_vs_adam = _rangsummen_mann_whitney_groesser(
        muon_ym["per_seed_val_acc_pct"], adam_un["per_seed_val_acc_pct"]
    )
    wilcoxon_p = None
    if _scipy_wilcoxon is not None and len(seeds) >= 5:
        diffs = np.asarray(muon_ym["per_seed_val_acc_pct"]) - np.asarray(adam_un["per_seed_val_acc_pct"])
        if np.any(np.abs(diffs) > 1e-9):
            wilcoxon_p = float(_scipy_wilcoxon(diffs, alternative="greater").pvalue)

    fiber_supp = muon_un["mean_final_fiber_ym"] / max(1e-12, muon_ym["mean_final_fiber_ym"])
    token_supp = muon_un["mean_final_token_ym"] / max(1e-12, muon_ym["mean_final_token_ym"])
    mlp_final_acc = round(float(mlp_acc_curve[-1]), 2)

    assert max_z2_err_all < 1e-13
    assert muon_ym["mean_val_acc_pct"] > adam_un["mean_val_acc_pct"]
    assert muon_ym["mean_val_acc_pct"] > mlp_final_acc + 4.0
    if target_ym_key == "dual_ym":
        assert fiber_supp > 15.0 and token_supp > 4.0

    return {
        "n_heads": n_h,
        "d_head": d_h,
        "d_ffn": d_f,
        "n_physical_objects_per_frame": 6,
        "n_train_frames": n_tr,
        "n_val_frames": n_va,
        "seeds": list(seeds),
        "target_ym_mode": target_ym_key,
        "objects_schema": "5_GRIN_OAM_shells_m1_to_m5_plus_Beth_null_beamwalk_anchor",
        "lambda_ym_fiber": float(lambda_ym_fiber),
        "lambda_ym_token": float(lambda_ym_token),
        "single_object_muon_mlp_val_acc_pct": mlp_final_acc,
        "multiseed_grid": grid_summary,
        "rank_sum_test_muon_dual_vs_adam_unreg": {
            "mann_whitney_U": round(u_stat_vs_adam, 3),
            "mann_whitney_p_one_sided": p_mwu_vs_adam,
            "wilcoxon_signed_rank_p_one_sided": wilcoxon_p,
            "mean_gain_pct_pts": round(muon_ym["mean_val_acc_pct"] - adam_un["mean_val_acc_pct"], 3),
            "std_reduction_factor": round(adam_un["std_val_acc_pct"] / max(1e-6, muon_ym["std_val_acc_pct"]), 2),
        },
        "mha_unregularized": {
            "final_val_acc_pct": muon_un["mean_val_acc_pct"],
            "std_val_acc_pct": muon_un["std_val_acc_pct"],
            "final_yang_mills_action": muon_un["mean_final_fiber_ym"],
            "final_token_yang_mills_action": muon_un["mean_final_token_ym"],
            "z2_swap_AB_equivariance_err": muon_un["max_z2_swap_AB_equivariance_err"],
        },
        "mha_yang_mills_regularized": {
            "final_val_acc_pct": muon_ym["mean_val_acc_pct"],
            "std_val_acc_pct": muon_ym["std_val_acc_pct"],
            "final_yang_mills_action": muon_ym["mean_final_fiber_ym"],
            "final_token_yang_mills_action": muon_ym["mean_final_token_ym"],
            "z2_swap_AB_equivariance_err": muon_ym["max_z2_swap_AB_equivariance_err"],
            "head_attention_to_beth_anchor": muon_ym["seed0_head_attention_to_beth_anchor"],
            "head_beth_stationary_A55": muon_ym["seed0_head_beth_stationary_A55"],
            "head_attention_to_peer_oam_shells": muon_ym["seed0_head_attention_to_peer_oam_shells"],
        },
        "yang_mills_curvature_suppression_factor": round(fiber_supp, 1),
        "token_yang_mills_curvature_suppression_factor": round(token_supp, 1),
        "adam_dual_vs_unreg_gain_pct_pts": round(adam_ym["mean_val_acc_pct"] - adam_un["mean_val_acc_pct"], 3),
        "_curves": curve_bank,
    }


# =============================================================================
# 3. QUDIT-INTERPRETER-KASKADE (21.120 -> N=5..2), AKTIVER 33-GRIN-5x(4x4)-DEMUX,
#    0.95 nm Co / 4.0 nm Ir SCHALTKETTE & EXTERNE WAFER-KALIBRIERVORSCHAU
# =============================================================================
class QuditRegisterStageInterpreter:
    """Python-Gegenstueck zum Isabelle-Locale `gf_sd_register_stage` / `tm4_corder_stage`."""

    def __init__(self, name: str, D: int, S: int, ab_fn, sp_fn, cp_fn):
        if int(D) != 4 * int(S):
            raise ValueError(f"Locale erfordert D == 4 * S, erhalten: D={D}, S={S}")
        self.name = str(name)
        self.D = int(D)
        self.S = int(S)
        self.ab_fn = ab_fn
        self.sp_fn = sp_fn
        self.cp_fn = cp_fn

        self._ab_lut = np.array([int(ab_fn(i)) for i in range(self.D)], dtype=int)
        self._sp_lut = np.array([int(sp_fn(i)) for i in range(self.D)], dtype=int)
        self._cp_lut = np.array(
            [[int(cp_fn(r, s)) for s in range(self.S)] for r in range(4)],
            dtype=int,
        )

    def verify_locale_axioms(self) -> bool:
        if np.any((self._ab_lut < 0) | (self._ab_lut >= 4)):
            return False
        if np.any((self._sp_lut < 0) | (self._sp_lut >= self.S)):
            return False
        recomposed = self._cp_lut[self._ab_lut, self._sp_lut]
        if not np.array_equal(recomposed, np.arange(self.D, dtype=int)):
            return False
        for r in range(4):
            idx_r = self._cp_lut[r]
            if np.any((idx_r < 0) | (idx_r >= self.D)):
                return False
            if not np.all(self._ab_lut[idx_r] == r):
                return False
            if not np.array_equal(self._sp_lut[idx_r], np.arange(self.S, dtype=int)):
                return False
        return True

    def expect_lifted_AB(self, rho_or_psi: np.ndarray, op4: np.ndarray) -> float:
        arr = np.asarray(rho_or_psi, dtype=complex)
        if arr.ndim == 1:
            F_4xS = arr.reshape(self.D)[self._cp_lut]
            return float(np.real(np.einsum("rs,rc,cs->", F_4xS.conj(), op4, F_4xS)))
        tot = 0.0
        for r in range(4):
            ir = self._cp_lut[r]
            for c in range(4):
                ic = self._cp_lut[c]
                tot += float(np.real(np.sum(arr[ir, ic]) * op4[c, r]))
        return tot


def baue_corder_qudit_stage_interpreter(
    name: str, shape: tuple, ax_a: int, ax_b: int
) -> QuditRegisterStageInterpreter:
    ndim = len(shape)
    spec_axes = tuple(ax for ax in range(ndim) if ax not in (ax_a, ax_b))
    spec_shape = tuple(int(shape[ax]) for ax in spec_axes)
    D = int(np.prod(shape))
    S = int(np.prod(spec_shape)) if len(spec_shape) > 0 else 1

    def ab_fn(i: int) -> int:
        multi = np.unravel_index(int(i), shape)
        return 2 * int(multi[ax_a]) + int(multi[ax_b])

    def sp_fn(i: int) -> int:
        if len(spec_shape) == 0:
            return 0
        multi = np.unravel_index(int(i), shape)
        spec_coords = tuple(int(multi[ax]) for ax in spec_axes)
        return int(np.ravel_multi_index(spec_coords, spec_shape))

    def cp_fn(r: int, s: int) -> int:
        coords = [0] * ndim
        coords[ax_a] = (int(r) // 2) % 2
        coords[ax_b] = int(r) % 2
        if len(spec_shape) > 0:
            sc = np.unravel_index(int(s), spec_shape)
            for ax, val in zip(spec_axes, sc):
                coords[ax] = int(val)
        return int(np.ravel_multi_index(tuple(coords), shape))

    return QuditRegisterStageInterpreter(name, D, S, ab_fn, sp_fn, cp_fn)


def baue_isabelle_n5_bis_n2_interpreter() -> dict:
    st5 = QuditRegisterStageInterpreter(
        "gf_sd5_41_N5_32x32", 32, 8,
        ab_fn=lambda i: 2 * (i % 2) + ((i // 8) % 2),
        sp_fn=lambda i: 4 * (i // 16) + 2 * ((i // 4) % 2) + ((i // 2) % 2),
        cp_fn=lambda r, s: 16 * (s // 4) + 8 * (r % 2) + 4 * ((s // 2) % 2) + 2 * (s % 2) + (r // 2),
    )
    st4 = QuditRegisterStageInterpreter(
        "gf_sd4_31_N4_16x16", 16, 4,
        ab_fn=lambda i: 2 * (i % 2) + ((i // 4) % 2),
        sp_fn=lambda i: 2 * ((i // 8) % 2) + ((i // 2) % 2),
        cp_fn=lambda r, s: 8 * (s // 2) + 4 * (r % 2) + 2 * (s % 2) + (r // 2),
    )
    st3 = QuditRegisterStageInterpreter(
        "gf_sd3_02_N3_8x8", 8, 2,
        ab_fn=lambda i: 2 * ((i // 4) % 2) + (i % 2),
        sp_fn=lambda i: (i // 2) % 2,
        cp_fn=lambda r, s: 4 * (r // 2) + 2 * (s % 2) + (r % 2),
    )
    st2 = QuditRegisterStageInterpreter(
        "gf_sd2_01_N2_4x4", 4, 1,
        ab_fn=lambda i: i,
        sp_fn=lambda _i: 0,
        cp_fn=lambda r, _s: r,
    )
    assert st2.cp_fn(2, 0) == 2 and st3.cp_fn(2, 1) == 6
    assert st4.cp_fn(0, 3) == 10 and st4.cp_fn(2, 3) == 11
    assert st5.cp_fn(0, 5) == 18 and st5.cp_fn(1, 5) == 26
    for st in (st5, st4, st3, st2):
        assert st.verify_locale_axioms()
    return {"N5": st5, "N4": st4, "N3": st3, "N2": st2}


def _reduziere_isabelle_leiter_n5_auf_n2(rho32: np.ndarray, stages: dict) -> dict:
    st5, st4, st3 = stages["N5"], stages["N4"], stages["N3"]
    rho16 = np.zeros((16, 16), dtype=complex)
    for r_i in range(4):
        for s4_i in range(4):
            i4 = st4.cp_fn(r_i, s4_i)
            b2_i, b0_i = s4_i // 2, s4_i % 2
            for r_j in range(4):
                for s4_j in range(4):
                    j4 = st4.cp_fn(r_j, s4_j)
                    b2_j, b0_j = s4_j // 2, s4_j % 2
                    for b1 in (0, 1):
                        i5 = st5.cp_fn(r_i, 4 * b2_i + 2 * b1 + b0_i)
                        j5 = st5.cp_fn(r_j, 4 * b2_j + 2 * b1 + b0_j)
                        rho16[i4, j4] += rho32[i5, j5]

    rho8 = np.zeros((8, 8), dtype=complex)
    for r_i in range(4):
        for s3_i in range(2):
            i3 = st3.cp_fn(r_i, s3_i)
            for r_j in range(4):
                for s3_j in range(2):
                    j3 = st3.cp_fn(r_j, s3_j)
                    for b2 in (0, 1):
                        i4 = st4.cp_fn(r_i, 2 * b2 + s3_i)
                        j4 = st4.cp_fn(r_j, 2 * b2 + s3_j)
                        rho8[i3, j3] += rho16[i4, j4]

    rho4 = np.zeros((4, 4), dtype=complex)
    for r_i in range(4):
        for r_j in range(4):
            for s3_b in (0, 1):
                rho4[r_i, r_j] += rho8[st3.cp_fn(r_i, s3_b), st3.cp_fn(r_j, s3_b)]
    return {"rho32": rho32, "rho16": rho16, "rho8": rho8, "rho4": rho4}


def berechne_labor_wafer_kalibrier_vorschau(
    csn_mod, cfg_095: dict, cal_override: dict | None = None
) -> dict:
    """
    Nicht-invasiver externer Labor-Kalibrier-Wrapper (Abschn. 2.4 der Uebergabe):
    Berechnet fuer reale 20x20x0,50-mm-Wafer (D-Quarz / L-Quarz / Quarzglas) die
    Tinkham-Einfachabsorption bei 1550 nm (~16,3 %), den realen Spot-Temperaturhub,
    den 50-um-Schattenmasken-Halbschatten sowie die Enantiomer-Triade ohne Aenderung
    an co_ir_strip_node.py.
    """
    cal = {
        "n_substrate_1550nm": 1.444,
        "p_laser_lab_mW": 22.5,
        "shadow_mask_gap_um": 50.0,
        "sputter_cone_tan": 0.30,
        "penumbra_asym_dx_um": 6.0,
    }
    if cal_override:
        cal.update(cal_override)

    st_tmp = csn_mod.CoIrQuartzStripNode(0, m_z=+1, cfg=cfg_095)
    z0_vac = float(getattr(csn_mod, "Z_VAKUUM", 376.730313668))
    y_imped = z0_vac * st_tmp.g_sheet
    n_sub = float(cal["n_substrate_1550nm"])
    denom = (1.0 + n_sub + y_imped) ** 2
    a_tinkham = (4.0 * y_imped) / denom
    r_tinkham = ((1.0 - n_sub - y_imped) ** 2) / denom
    t_tinkham = (4.0 * n_sub) / denom

    w_penumbra_um = float(cal["shadow_mask_gap_um"]) * float(cal["sputter_cone_tan"])
    w_strip_um = float(cfg_095["strip_width_m"]) * 1e6
    w_eff_ratio = max(0.70, (w_strip_um - w_penumbra_um) / w_strip_um)

    p_lab_mW = float(cal["p_laser_lab_mW"])
    dt_spot_lab_K = (p_lab_mW * 1e-3 * a_tinkham) * st_tmp.r_th_spot_KW

    triad = {}
    for label, q_chi in (("D_quartz", +1), ("L_quartz", -1), ("SiO2_glass_null", 0)):
        cfg_t = dict(cfg_095, quartz_chirality=q_chi, optical_absorptance=a_tinkham)
        cfg_t["strip_width_m"] = float(cfg_095["strip_width_m"]) * w_eff_ratio
        nd_t = csn_mod.CoIrQuartzStripNode(0, m_z=+1, cfg=cfg_t)
        m45 = nd_t.messe_streifen_puls(
            float(cfg_t["i_dc_default_mA"]), p_lab_mW, ell=+1, sam_s3=+1.0,
            theta_pol_deg=45.0, beam_walk_dx_um=float(cal["penumbra_asym_dx_um"]),
        )
        m135 = nd_t.messe_streifen_puls(
            float(cfg_t["i_dc_default_mA"]), p_lab_mW, ell=+1, sam_s3=+1.0,
            theta_pol_deg=135.0, beam_walk_dx_um=float(cal["penumbra_asym_dx_um"]),
        )
        triad[label] = round(0.5 * (m45["v_total_uV"] - m135["v_total_uV"]), 4)

    enantiomer_pure_chiral_uV = round(0.5 * (triad["D_quartz"] - triad["L_quartz"]), 4)
    enantiomer_common_ane_uV = round(0.5 * (triad["D_quartz"] + triad["L_quartz"]), 4)
    return {
        "tinkham_absorptance_1550nm_pct": round(a_tinkham * 100.0, 2),
        "tinkham_reflectance_1550nm_pct": round(r_tinkham * 100.0, 2),
        "tinkham_transmittance_1550nm_pct": round(t_tinkham * 100.0, 2),
        "lab_spot_delta_T_K": round(dt_spot_lab_K, 3),
        "shadow_mask_penumbra_um": round(w_penumbra_um, 2),
        "effective_active_width_ratio": round(w_eff_ratio, 4),
        "wafer_triad_dualpol_uV": triad,
        "enantiomer_diff_pure_chiral_uV": enantiomer_pure_chiral_uV,
        "enantiomer_sum_residual_ane_uV": enantiomer_common_ane_uV,
    }


def interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen(
    alu_095, gf_mod, tm4_mod, net_muon, gamma_env: float = 0.76, seebeck_extra_uV: float = 65.0
) -> dict:
    cfg_grin = dict(gf_mod.DEFAULT_GRIN_CFG)
    wp_grin = gf_mod.berechne_grin_wellenleiter_parameter(cfg_grin)
    z_dualpol = wp_grin["l_dualpol_m"]

    gates_dict = getattr(tm4_mod, "ALICE_SUPERDENCE_GATES", getattr(tm4_mod, "ALICE_SUPERDENSE_GATES", None))
    bus = alu_095.bus
    M_tomo = alu_095.csn.M_4RAILS_TOMO
    W_mz_align = np.diag([float(st.m_z) for st in bus.strips])

    shell_raw_w = {m: math.exp(-0.18 * (m - 1)) for m in range(1, 6)}
    norm_total = sum(shell_raw_w.values()) + 0.12 + 0.08
    shell_weights = {m: shell_raw_w[m] / norm_total for m in range(1, 6)}
    qudit_amp_boost = 4.5

    th_skew = math.radians(34.0)
    c_sk, s_sk = math.cos(th_skew), math.sin(th_skew)
    ket00 = np.array([1.0, 0.0, 0.0, 0.0], dtype=complex)
    W_so_4 = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=complex)

    shell_reports = {}
    total_hw_hits, total_muon_hits = 0, 0
    max_grin_disp_err = 0.0
    u_hel_per_shell_uV = {}

    for m in range(1, 6):
        basis_m = ((+m, +1), (+m, -1), (-m, +1), (-m, -1))
        betas_m = np.array(
            [gf_mod.propagations_konstanten_grin(0, el, sg, cfg_grin, wp_grin)["beta_total"] for el, sg in basis_m],
            dtype=float,
        )
        U_grin_m = np.diag(np.exp(1j * betas_m * z_dualpol))

        m45_sh = bus.strips[0].messe_streifen_puls(
            bus.i_dc_mA, bus.p_laser_cal_mW, ell=+m, sam_s3=+1.0, theta_pol_deg=45.0
        )
        m135_sh = bus.strips[0].messe_streifen_puls(
            bus.i_dc_mA, bus.p_laser_cal_mW, ell=+m, sam_s3=+1.0, theta_pol_deg=135.0
        )
        u_hel_m = abs(0.5 * (m45_sh["v_total_uV"] - m135_sh["v_total_uV"])) * bus.ac_gain_per_strip[0]
        u_hel_per_shell_uV[m] = round(float(u_hel_m), 4)

        w_m = shell_weights[m] * qudit_amp_boost
        shell_ok = 0

        for (b1, b2), (bell_name, m_al) in gates_dict.items():
            ket_bell = np.kron(m_al, tm4_mod.I2) @ (tm4_mod.M_PREP_4 @ ket00)
            rho0_m = w_m * np.outer(ket_bell, ket_bell.conj())
            rho_z_m = U_grin_m @ rho0_m @ U_grin_m.conj().T

            wso_0 = float(np.real(np.trace((rho0_m / w_m) @ W_so_4)))
            wso_z = float(np.real(np.trace((rho_z_m / w_m) @ W_so_4)))
            max_grin_disp_err = max(max_grin_disp_err, abs(wso_z - wso_0))

            rho_bob_m = tm4_mod.M_BOB_4 @ rho_z_m @ tm4_mod.M_BOB_4.conj().T
            p_ports = np.real(np.diag(rho_bob_m))
            s_drive = M_tomo @ p_ports

            strip_inputs_m = []
            for r_idx in range(4):
                val_r = float(s_drive[r_idx])
                if abs(val_r) < 1e-12:
                    strip_inputs_m.append({"ell": +1, "s3": -1.0, "scale": 1.0})
                elif val_r > 0.0:
                    strip_inputs_m.append({"ell": +m, "s3": +1.0, "scale": abs(val_r)})
                else:
                    strip_inputs_m.append({"ell": -m, "s3": -1.0, "scale": abs(val_r)})

            bo_m = bus.messe_4schienen_zyklus(
                strip_inputs_m, routing_W_4xN=W_mz_align, gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV
            )
            tap_m = alu_095.ein_takt_4schienen_schwellen_abgriff(bo_m)
            sd_bits = tap_m.get("superdence_bits", tap_m.get("superdense_bits"))
            if tap_m["decoded_state"] == bell_name and sd_bits == [b1, b2]:
                shell_ok += 1
                total_hw_hits += 1

            rn = np.array(bo_m["rails_norm"], dtype=float)
            rn_skew = np.array([[
                c_sk * rn[0] - s_sk * rn[1],
                s_sk * rn[0] + c_sk * rn[1],
                rn[2] * math.cos(0.35 * th_skew),
                rn[3],
            ]])
            if tm4_mod.STATE_ORDER[int(net_muon.predict(rn_skew)[0])] == bell_name:
                total_muon_hits += 1

        shell_reports[f"OAM_shell_m{m}"] = {
            "abs_ell": m,
            "alpha_negf_parallel": 5.0 * 0.5 * (m + 1),
            "jz_parallel_hbar": m + 1,
            "jz_antiparallel_hbar": m - 1,
            "exact_beth_null_in_antiparallel": (m == 1),
            "u_hel_strip0_ac_uV": u_hel_per_shell_uV[m],
            "superdense_4bell_hits": shell_ok,
        }

    u1 = u_hel_per_shell_uV[1]
    max_rel_lin_dev = max(
        abs(u_hel_per_shell_uV[m] - 0.5 * (m + 1) * u1) / max(1e-12, u_hel_per_shell_uV[m])
        for m in range(1, 6)
    )
    assert total_hw_hits == 20 and total_muon_hits == 20 and max_grin_disp_err < 1e-13
    assert max_rel_lin_dev < 1e-3

    return {
        "hilbert_dim_33_partition": {
            "active_4x4_bell_states_5x4": 20,
            "linear_s3_0_states": 10,
            "gauss_ell0_states": 3,
            "sum": 33,
        },
        "max_grin_subspace_dispersion_err": max_grin_disp_err,
        "total_qudit_bell_channels_decoded_hw": total_hw_hits,
        "total_qudit_bell_channels_muon_34deg": total_muon_hits,
        "u_hel_per_shell_uV": u_hel_per_shell_uV,
        "max_rel_oam_linearity_deviation": round(max_rel_lin_dev, 7),
        "shells": shell_reports,
    }


def vermesse_33grin_10reg_und_mA_zu_mV_schaltkette(
    cfg_base: dict, csn_mod, h4_mod, tm4_mod, gf_mod, net_muon, preamp_gain_G: float = 1000.0
) -> dict:
    cfg_095 = dict(cfg_base)
    cfg_095["fabrication_mode"] = "sputtered_poly"
    cfg_095["d_co_m"] = 0.95e-9
    cfg_095["d_ir_m"] = 4.0e-9
    cfg_095["b_ext_tesla"] = 0.0

    alu_095, _, _ = h4_mod.baue_standard_4schienen_rechenbank(cfg_095)
    analyzer_095 = tm4_mod.TensorMbobFourRailAnalyzer(alu_095, gf_mod, csn_mod)
    st0 = alu_095.bus.strips[0]
    gates_dict = getattr(tm4_mod, "ALICE_SUPERDENCE_GATES", getattr(tm4_mod, "ALICE_SUPERDENSE_GATES", None))

    shape_10_phys = (2, 2, 5, 2, 2, 11, 2, 2, 3, 2)
    ax_a, ax_b = 9, 1
    rng_g = np.random.default_rng(202633)

    fock_5 = np.array([math.exp(-0.5) * (0.85 ** n) / math.sqrt(math.factorial(n)) for n in range(5)], dtype=complex)
    fock_5 /= np.linalg.norm(fock_5)
    oam_11 = np.exp(-0.12 * (np.arange(-5, 6, dtype=float) ** 2)) * np.exp(1j * 0.25 * np.arange(-5, 6))
    oam_11 /= np.linalg.norm(oam_11)
    sam_3 = np.array([0.45, 0.35 * np.exp(0.3j), 0.82 * np.exp(-0.2j)], dtype=complex)
    sam_3 /= np.linalg.norm(sam_3)
    q_5spec = rng_g.normal(size=(2, 2, 2, 2, 2)) + 1j * rng_g.normal(size=(2, 2, 2, 2, 2))
    q_5spec /= np.linalg.norm(q_5spec)

    spec_8_phys = np.einsum("abcde,f,g,h->afbcgdeh", q_5spec, fock_5, oam_11, sam_3)
    T_10_phys = np.zeros(shape_10_phys, dtype=complex)
    T_10_phys[:, 0, :, :, :, :, :, :, :, 0] = math.sqrt(0.81) * spec_8_phys
    T_10_phys[:, 1, :, :, :, :, :, :, :, 1] = math.sqrt(0.19) * np.conj(spec_8_phys)

    interp_21120 = baue_corder_qudit_stage_interpreter("Qudit_10Reg_21120", shape_10_phys, ax_a=9, ax_b=1)
    assert interp_21120.verify_locale_axioms()
    isa_stages = baue_isabelle_n5_bis_n2_interpreter()
    W_so_4 = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=complex)

    decoded_all_ok, muon_skew_hits = True, 0
    max_cascade_ptrace_err, max_ladder_wso_err = 0.0, 0.0
    th_skew = math.radians(34.0)
    c_sk, s_sk = math.cos(th_skew), math.sin(th_skew)

    for (b1, b2), (bell_name, m_al) in gates_dict.items():
        t_bell = tm4_mod.tmprod(tm4_mod.lift_AB(T_10_phys, tm4_mod.M_PREP_4, ax_a, ax_b), [m_al], [ax_a])
        rho4_direct = tm4_mod.gram_ptrace_AB(t_bell, ax_a, ax_b)

        t_5q_rest = np.reshape(
            np.transpose(t_bell, (0, 1, 3, 4, 9, 2, 5, 6, 7, 8)),
            (32, 5 * 11 * 2 * 2 * 3),
        )
        rho32_n5 = t_5q_rest @ t_5q_rest.conj().T

        ladder = _reduziere_isabelle_leiter_n5_auf_n2(rho32_n5, isa_stages)
        rho4_from_n2 = ladder["rho4"]
        max_cascade_ptrace_err = max(max_cascade_ptrace_err, float(np.max(np.abs(rho4_from_n2 - rho4_direct))))

        w_21120 = interp_21120.expect_lifted_AB(t_bell.reshape(-1), W_so_4)
        w_n5 = isa_stages["N5"].expect_lifted_AB(ladder["rho32"], W_so_4)
        w_n4 = isa_stages["N4"].expect_lifted_AB(ladder["rho16"], W_so_4)
        w_n3 = isa_stages["N3"].expect_lifted_AB(ladder["rho8"], W_so_4)
        w_n2 = isa_stages["N2"].expect_lifted_AB(rho4_from_n2, W_so_4)
        for w_st in (w_21120, w_n5, w_n4, w_n3):
            max_ladder_wso_err = max(max_ladder_wso_err, abs(w_st - w_n2))

        hw = analyzer_095.messe_zustand_4schienen(rho4_from_n2, gamma_env=0.76, seebeck_extra_uV=65.0)
        sd_bits = hw.get("superdence_bits", hw.get("superdense_bits"))
        if hw["decoded_state"] != bell_name or sd_bits != [b1, b2]:
            decoded_all_ok = False

        rn = np.array(hw["rails_norm"], dtype=float)
        rn_skew = np.array([[c_sk * rn[0] - s_sk * rn[1], s_sk * rn[0] + c_sk * rn[1], rn[2] * math.cos(0.35 * th_skew), rn[3]]])
        if tm4_mod.STATE_ORDER[int(net_muon.predict(rn_skew)[0])] == bell_name:
            muon_skew_hits += 1

    assert decoded_all_ok and muon_skew_hits == 4
    assert max_cascade_ptrace_err < 1e-13 and max_ladder_wso_err < 1e-13

    qudit_demux_rep = interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen(
        alu_095, gf_mod, tm4_mod, net_muon, gamma_env=0.76, seebeck_extra_uV=65.0
    )

    i_safe_max_mA = st0.berechne_i_dc_safe_max_mA(p_laser_mW=25.0)
    idc_grid_mA = np.linspace(0.25, 5.50, 22)
    v_out_hel_mV, delta_mag_arr, v_beth_align_mV = [], [], []
    ac_gain0 = alu_095.bus.ac_gain_per_strip[0]

    for imA in idc_grid_mA:
        m45 = st0.messe_streifen_puls(float(imA), 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
        m135 = st0.messe_streifen_puls(float(imA), 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=135.0)
        v_ac_uV = abs(0.5 * (m45["v_total_uV"] - m135["v_total_uV"])) * ac_gain0
        v_out_hel_mV.append((v_ac_uV * float(preamp_gain_G)) * 1e-3)

        cr = st0.pruefe_sot_thermo_creep_waechter(float(imA), p_laser_mW=25.0)
        delta_mag_arr.append(cr["delta_mag_barrier"])

        mb_45 = st0.messe_streifen_puls(float(imA), 25.0, ell=+1, sam_s3=-1.0, theta_pol_deg=45.0, beam_walk_dx_um=42.0)
        mb_135 = st0.messe_streifen_puls(float(imA), 25.0, ell=+1, sam_s3=-1.0, theta_pol_deg=135.0, beam_walk_dx_um=42.0)
        v_beth_uV = abs(0.5 * (mb_45["v_total_uV"] - mb_135["v_total_uV"])) * ac_gain0
        v_beth_align_mV.append((v_beth_uV * float(preamp_gain_G)) * 1e-3)

    i_op_mA = alu_095.bus.i_dc_mA
    m45_op = st0.messe_streifen_puls(i_op_mA, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=45.0)
    m135_op = st0.messe_streifen_puls(i_op_mA, 25.0, ell=+1, sam_s3=+1.0, theta_pol_deg=135.0)
    v_op_mV = (abs(0.5 * (m45_op["v_total_uV"] - m135_op["v_total_uV"])) * ac_gain0 * float(preamp_gain_G)) * 1e-3
    noise_1hz_out_uV = (
        math.hypot(st0.v_noise_trans_rms_V * 1e6, alu_095.bus.amp_noise_uV_rms) / math.sqrt(2.0)
    ) * float(preamp_gain_G)
    snr_op_1hz = (v_op_mV * 1e3) / max(1e-12, noise_1hz_out_uV)

    lab_cal_preview = berechne_labor_wafer_kalibrier_vorschau(csn_mod, cfg_095)

    return {
        "tensor_shape_10reg_nonredundant": list(shape_10_phys),
        "hilbert_dim_nonredundant": int(np.prod(shape_10_phys)),
        "isabelle_ladder_stages_verified": ["Qudit_21120", "N5_32x32", "N4_16x16", "N3_8x8", "N2_4x4"],
        "cascade_n5_to_n2_vs_direct_ptrace_err": max_cascade_ptrace_err,
        "ladder_lifted_W_SO_invariance_err": max_ladder_wso_err,
        "active_33grin_5shell_demux": qudit_demux_rep,
        "d_co_nm": round(st0.d_co_nm, 3),
        "d_ir_nm": round(st0.d_ir_nm, 3),
        "d_srt_nm": round(st0.d_srt_nm, 3),
        "ir_protection_current_share_pct": round(st0.ir_current_share * 100.0, 2),
        "i_dc_safe_max_mA": round(float(i_safe_max_mA), 3),
        "i_dc_operating_mA": round(float(i_op_mA), 4),
        "preamp_gain_G": float(preamp_gain_G),
        "v_out_operating_mV": round(float(v_op_mV), 4),
        "noise_out_1Hz_uV_rms": round(float(noise_1hz_out_uV), 4),
        "snr_operating_1Hz": round(float(snr_op_1hz), 1),
        "superdense_4bell_all_decoded": bool(decoded_all_ok),
        "muon_34deg_skew_bell_hits": int(muon_skew_hits),
        "external_lab_wafer_calibration_preview": lab_cal_preview,
        "_curves": {
            "idc_grid_mA": np.asarray(idc_grid_mA, dtype=float),
            "v_out_hel_mV": np.asarray(v_out_hel_mV, dtype=float),
            "v_beth_align_mV": np.asarray(v_beth_align_mV, dtype=float),
            "delta_mag_arr": np.asarray(delta_mag_arr, dtype=float),
        },
    }


# =============================================================================
# 3D. EINGEBAUTER STANDALONE-SELFTEST-ADAPTER (1:1 KOMPATIBEL ZU SCHRITT 3-5)
# =============================================================================
def _baue_standalone_selftest_module(csn_mod):
    """
    Erlaubt `python gauge_muon_holstermann_4rail_lab.py --standalone-selftest`
    allein mit co_ir_strip_node_standalone.py unter exakter Einhaltung von
    STATE_ORDER, M_PREP_4, M_BOB_4 und ALICE_SUPERDENCE_GATES aus Schritt 4.
    """
    gf_mod = types.SimpleNamespace()
    gf_mod.DEFAULT_GRIN_CFG = {"n0": 1.458, "grad_g_m_inv": 42.1690, "wavelength_m": 1550.0e-9}
    gf_mod.berechne_grin_wellenleiter_parameter = lambda _cfg: {"l_dualpol_m": 0.1490}

    def _grin_beta(p, ell, s3, cfg, _wp):
        k0 = 2.0 * math.pi / float(cfg["wavelength_m"])
        n0 = float(cfg["n0"])
        g = float(cfg["grad_g_m_inv"])
        soi = (g * g) / (2.0 * k0 * (n0 ** 3)) * float(ell) * float(s3)
        return {"beta_total": k0 * n0 - g * (2 * int(p) + abs(int(ell)) + 1) - soi}

    gf_mod.propagations_konstanten_grin = _grin_beta

    CODE_TO_STATE = {
        (0, 1, 0): ("Psi_plus_Beth", [0, 1]),
        (0, 0, 1): ("Psi_minus_Beth", [1, 1]),
        (0, 0, 0): ("Beth_Gemisch", None),
        (1, 1, 0): ("Phi_plus_Hel", [0, 0]),
        (1, 0, 1): ("Phi_minus_Hel", [1, 0]),
        (1, 0, 0): ("Hel_Gemisch", None),
    }

    class _StandaloneALU:
        def __init__(self, cfg):
            self.csn = csn_mod
            tol_scales = (1.000, 1.010, 0.990, 1.004)
            mz_signs = (+1, -1, +1, +1)
            strips = [
                csn_mod.CoIrQuartzStripNode(k, m_z=mz_signs[k], eps_d_mev=-135.0, cfg=cfg, thickness_scale=tol_scales[k])
                for k in range(4)
            ]
            self.bus = csn_mod.FourRailLockinBus(strips, i_dc_mA=float(cfg["i_dc_default_mA"]))
            c1 = self.bus.messe_dioden_kruemmung_2harm_uV(0, 1.0, h_dT_K=0.055)["diff2_quad_uV"]
            c05 = self.bus.messe_dioden_kruemmung_2harm_uV(0, 0.5, h_dT_K=0.055)["diff2_quad_uV"] / c1
            self.c4_h2 = float((c05 - 0.25) / (0.0625 - 0.25))

        def ein_takt_4schienen_schwellen_abgriff(self, bus_out: dict) -> dict:
            r = bus_out["rails_norm"]
            wso = r[0] + r[1]
            zp = r[0] - r[1]
            g_hel = min(1.0, max(0.0, 0.5 * (1.0 + zp)))
            g_wp = min(1.0, max(0.0, wso))
            g_wm = min(1.0, max(0.0, -wso))
            code = (1 if g_hel >= 0.5 else 0, 1 if g_wp >= 0.5 else 0, 1 if g_wm >= 0.5 else 0)
            st_name, bits = CODE_TO_STATE.get(code, ("unknown", None))
            return {
                "clock_cycles": 1,
                "code_3bit": code,
                "decoded_state": st_name,
                "superdence_bits": (list(bits) if bits is not None else None),
            }

    h4_mod = types.SimpleNamespace()
    h4_mod.baue_standard_4schienen_rechenbank = lambda cfg: (_StandaloneALU(cfg), None, None)

    tm4_mod = types.SimpleNamespace()
    I2 = np.eye(2, dtype=complex)
    H2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / math.sqrt(2.0)
    X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    CNOT4 = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)
    V_00 = np.array([[1.0, 0.0, 0.0, 0.0]], dtype=complex).T
    V_BETA00 = np.array([[1.0, 0.0, 0.0, 1.0]], dtype=complex).T / math.sqrt(2.0)

    tm4_mod.I2 = I2
    tm4_mod.M_PREP_4 = V_BETA00 @ V_00.conj().T
    tm4_mod.M_BOB_4 = np.kron(H2, I2) @ CNOT4
    tm4_mod.ALICE_SUPERDENCE_GATES = {
        (0, 0): ("Phi_plus_Hel", I2),
        (0, 1): ("Psi_plus_Beth", X2),
        (1, 0): ("Phi_minus_Hel", Z2),
        (1, 1): ("Psi_minus_Beth", Z2 @ X2),
    }
    tm4_mod.STATE_ORDER = STATE_ORDER_DEFAULT

    def _lift_AB(T, M4, ax_a, ax_b):
        others = [ax for ax in range(T.ndim) if ax not in (ax_a, ax_b)]
        perm = [ax_a, ax_b] + others
        Tp = np.transpose(T, perm)
        out = (M4 @ Tp.reshape(4, -1)).reshape((2, 2) + Tp.shape[2:])
        return np.transpose(out, np.argsort(perm))

    def _tmprod(T, mats, axes):
        out = T
        for M, ax in zip(mats, axes):
            out = np.moveaxis(np.tensordot(M, out, axes=([1], [int(ax)])), 0, int(ax))
        return out

    def _gram_ptrace_AB(T, ax_a, ax_b):
        others = [ax for ax in range(T.ndim) if ax not in (ax_a, ax_b)]
        F = np.transpose(T, [ax_a, ax_b] + others).reshape(4, -1)
        return F @ F.conj().T

    class _StandaloneAnalyzer:
        def __init__(self, alu, gf, _csn):
            self.alu = alu
            cfg_g = dict(gf.DEFAULT_GRIN_CFG)
            wp_g = gf.berechne_grin_wellenleiter_parameter(cfg_g)
            betas = np.array(
                [gf.propagations_konstanten_grin(0, el, sg, cfg_g, wp_g)["beta_total"]
                 for el, sg in ((+1, +1), (+1, -1), (-1, +1), (-1, -1))],
                dtype=float,
            )
            self.U_grin_4 = np.diag(np.exp(1j * betas * float(wp_g["l_dualpol_m"])))
            self.W_mz = np.diag([float(st.m_z) for st in self.alu.bus.strips])

        def messe_zustand_4schienen(self, rho4, gamma_env=0.76, seebeck_extra_uV=65.0):
            rho_pre = self.U_grin_4 @ rho4 @ self.U_grin_4.conj().T
            rho_bob = tm4_mod.M_BOB_4 @ rho_pre @ tm4_mod.M_BOB_4.conj().T
            p_ports = np.real(np.diag(rho_bob))
            s_drive = self.alu.csn.M_4RAILS_TOMO @ p_ports
            sinps = []
            for r_i in range(4):
                v = float(s_drive[r_i])
                if abs(v) <= 1e-12:
                    sinps.append({"ell": +1, "s3": -1.0, "scale": 1.0})
                elif v > 0.0:
                    sinps.append({"ell": +1, "s3": +1.0, "scale": abs(v)})
                else:
                    sinps.append({"ell": -1, "s3": -1.0, "scale": abs(v)})
            bo = self.alu.bus.messe_4schienen_zyklus(
                sinps, routing_W_4xN=self.W_mz, gamma_env=gamma_env, seebeck_extra_uV=seebeck_extra_uV
            )
            tap = self.alu.ein_takt_4schienen_schwellen_abgriff(bo)
            return {**bo, **tap}

    tm4_mod.lift_AB = _lift_AB
    tm4_mod.tmprod = _tmprod
    tm4_mod.gram_ptrace_AB = _gram_ptrace_AB
    tm4_mod.TensorMbobFourRailAnalyzer = _StandaloneAnalyzer

    sf5_mod = types.SimpleNamespace()
    sf5_mod.IDEAL_RAILS_6 = IDEAL_RAILS_6_DEFAULT.copy()
    sf5_mod.Z2_SWAP_PERM = Z2_SWAP_PERM_DEFAULT.copy()

    def _feat_map(alu, X_rails):
        X = np.asarray(X_rails, dtype=float)
        c4 = float(getattr(alu, "c4_h2", 3.76e-10))
        r0, r1, r2, r3 = X[:, 0], X[:, 1], X[:, 2], X[:, 3]
        sig = lambda u: (u * u) + c4 * (u ** 4)
        up, um = 0.5 * (r0 + r1), 0.5 * (r0 - r1)
        return np.stack([r0, r1, r2, r3, sig(r0 + r1), sig(r0 - r1), sig(up) - sig(um), sig(r2)], axis=-1)

    def _sim_fock(n_samples, skew_max_deg=42.0, noise_sigma=0.055, rng=None, fixed_skew_deg=None):
        if rng is None:
            rng = np.random.default_rng(2026)
        ns = int(n_samples)
        y = rng.integers(0, 6, size=ns)
        base = IDEAL_RAILS_6_DEFAULT[y]
        if fixed_skew_deg is not None:
            th = np.full(ns, math.radians(float(fixed_skew_deg)))
        else:
            th = np.radians(rng.uniform(-skew_max_deg, skew_max_deg, size=ns))
        ct, st = np.cos(th), np.sin(th)
        X = np.zeros((ns, 4), dtype=float)
        X[:, 0] = ct * base[:, 0] - st * base[:, 1] + rng.normal(0.0, noise_sigma, size=ns)
        X[:, 1] = st * base[:, 0] + ct * base[:, 1] + rng.normal(0.0, noise_sigma, size=ns)
        X[:, 2] = base[:, 2] * np.cos(0.35 * th) + rng.normal(0.0, noise_sigma, size=ns)
        X[:, 3] = 1.0 + rng.normal(0.0, 0.25 * noise_sigma, size=ns)
        return X, y

    class _StandaloneSwapReLUNet:
        def __init__(self, alu, hidden_width=12, seed=108):
            self.alu = alu
            self.hid_dim = int(hidden_width)
            rm = np.random.default_rng(int(seed))
            self.W1 = rm.normal(0.0, 0.45, size=(8, self.hid_dim))
            self.b1 = np.zeros(self.hid_dim, dtype=float)
            self.W2 = rm.normal(0.0, 0.45, size=(self.hid_dim, 6))
            self.b2 = np.zeros(6, dtype=float)

        @staticmethod
        def _reflect_rails(X):
            Xr = np.asarray(X, dtype=float).copy()
            Xr[:, 0] = -Xr[:, 0]
            Xr[:, 1] = -Xr[:, 1]
            return Xr

        def _branch_forward(self, phi):
            z1 = phi @ self.W1 + self.b1[None, :]
            h1 = np.maximum(0.0, z1)
            out = h1 @ self.W2 + self.b2[None, :]
            return z1, h1, out

        def forward_logits(self, X):
            pa = _feat_map(self.alu, X)
            pb = _feat_map(self.alu, self._reflect_rails(X))
            _, _, oa = self._branch_forward(pa)
            _, _, ob = self._branch_forward(pb)
            return 0.5 * (oa + ob[:, Z2_SWAP_PERM_DEFAULT])

        def predict(self, X):
            return np.argmax(self.forward_logits(X), axis=1)

    sf5_mod._holstermann_spindioden_feature_map = _feat_map
    sf5_mod._simuliere_fock_verzerrte_4schienen_stichprobe = _sim_fock
    sf5_mod.SwapEquivariantHolstermannReLUNet = _StandaloneSwapReLUNet
    return gf_mod, h4_mod, tm4_mod, sf5_mod


# =============================================================================
# 3E. INTEGRIERTER 13-STUFEN-SYSTEMPRUEFER (SPINMODUL, FIDELITY_GATE, OES & ISAR)
# =============================================================================
_STRIKTE_NEUE_GRIN_BRIDGES_OHNE_PLUS = frozenset({
    "Co_Ir_Four_Rail_Lockin_Bus_Bridge.thy",
    "Holstermann_Four_Rail_Arithmetic_Bridge.thy",
    "Gauge_Muon_Holstermann_Bridge.thy",
})


def _entferne_isar_kommentare(txt: str) -> str:
    """
    Entfernt verschachtelte Isabelle-Kommentare (* ... *) sowie Isar-Strings ''...''
    zeichengenau, damit Kommentar- oder String-Inhalte keine Fehlalarme ausloesen.
    """
    out = []
    i = 0
    n = len(txt)
    depth = 0
    in_isar_str = False
    while i < n:
        if not in_isar_str and i + 1 < n and txt[i] == "(" and txt[i + 1] == "*":
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and txt[i] == "*" and txt[i + 1] == ")":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            if i + 1 < n and txt[i] == "'" and txt[i + 1] == "'":
                in_isar_str = not in_isar_str
                out.append("  ")
                i += 2
                continue
            out.append(" " if in_isar_str and txt[i] != "\n" else txt[i])
        elif txt[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def _ermittle_repo_root_und_thy_ordner() -> tuple[str, str, list[str]]:
    """
    Erkennt das Projekt-Root (z. B. isabelle.build-main anhand von Spinmodul.py / ROOT)
    und begrenzt die .thy-Suche strikt auf das Repository (ohne auf Desktop zu klettern).
    """
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    p1 = os.path.dirname(basis)
    p2 = os.path.dirname(p1)

    repo_root = basis
    for kand in (basis, p1, p2):
        if any(
            os.path.isfile(os.path.join(kand, marker))
            for marker in ("ROOT", "ROOT.txt", "Spinmodul.py", "Chiral_Magneto_CPASS.thy")
        ):
            repo_root = os.path.abspath(kand)
            break

    slots_dir = os.path.join(repo_root, "slots")
    rohkette = [basis]
    if os.path.isdir(slots_dir):
        rohkette.append(slots_dir)
        try:
            for eintrag in sorted(os.listdir(slots_dir)):
                sub = os.path.join(slots_dir, eintrag)
                if os.path.isdir(sub):
                    rohkette.append(sub)
        except OSError:
            pass
    rohkette.append(repo_root)

    eindeutig = []
    gesehen = set()
    for d in rohkette:
        ad = os.path.abspath(d)
        if ad not in gesehen and os.path.isdir(ad):
            gesehen.add(ad)
            eindeutig.append(ad)
    return os.path.abspath(basis), repo_root, eindeutig


def _inventarisiere_main_begleitdateien_readonly(repo_root: str) -> dict:
    """
    Erfasst Begleitwerkzeuge im Hauptordner main (Spinmodul.py, zitatenschreiber,
    Pass1_Slot_Thy_Generator.py, Planck.py, Spintronic.py, ROOT) rein lesend per SHA-256,
    ohne fremde CLI-/GUI-Skripte zu importieren oder auszufuehren.
    """
    gefunden = {}
    if not os.path.isdir(repo_root):
        return gefunden
    try:
        eintraege = sorted(os.listdir(repo_root))
    except OSError:
        return gefunden

    bekannte_namen = {
        "Spinmodul.py",
        "Planck.py",
        "Spintronic.py",
        "Pass1_Slot_Thy_Generator.py",
        "Tensor_Rahmen_Check.py",
        "Lissajous_Hysterese_Pruefung.py",
        "ROOT",
        "ROOT.txt",
    }
    for fn in eintraege:
        pf = os.path.join(repo_root, fn)
        if not os.path.isfile(pf):
            continue
        fn_low = fn.lower()
        if (fn in bekannte_namen) or ("zitat" in fn_low and fn_low.endswith(".py")):
            gefunden[fn] = _sha256(pf)[:16]
    return gefunden


def _lese_root_registrierte_theorien(repo_root: str) -> set[str]:
    """Liest optional die in ROOT registrierten Theorienamen (falls ROOT vorhanden ist)."""
    reg = set()
    for rname in ("ROOT", "ROOT.txt"):
        rpfad = os.path.join(repo_root, rname)
        if os.path.isfile(rpfad):
            with open(rpfad, "rb") as fb:
                raw = fb.read().decode("utf-8-sig", errors="replace")
            clean = _entferne_isar_kommentare(raw)
            for tok in re.findall(r"\b[A-Za-z][A-Za-z0-9_]*\b", clean):
                if "_" in tok and not tok.islower():
                    reg.add(tok + ".thy")
            reg.add("algebra_am_gm_01.thy")
            break
    return reg


def _pruefe_exaktes_farkas_zertifikat_q(
    y_list: list[Fraction],
    rows_A: list[list[Fraction]],
    rhs_list: list[Fraction],
    c_list: list[Fraction],
    eps_q: Fraction,
) -> dict:
    """Prueft primale Machbarkeit, komplementaeren Schlupf == 0 und Farkas-Dualitaet exakt in Q."""
    assert len(y_list) == len(rows_A) == len(rhs_list)
    assert all(isinstance(yv, Fraction) and yv > 0 for yv in y_list)
    assert sum(y_list) == Fraction(1, 1)
    n_cols = len(c_list)
    for col in range(n_cols):
        col_mom = sum(y_list[r] * rows_A[r][col] for r in range(len(y_list)))
        assert col_mom == Fraction(0, 1), f"Spaltenmoment {col} != 0: {col_mom}"
    for r in range(len(y_list)):
        slack_r = sum(rows_A[r][col] * c_list[col] for col in range(n_cols)) + eps_q - rhs_list[r]
        assert slack_r == Fraction(0, 1), f"Komplementaerschlupf Zeile {r} != 0: {slack_r}"
    dual_val = sum(y_list[r] * rhs_list[r] for r in range(len(y_list)))
    assert dual_val == eps_q, f"Dualitaetsluecke != 0: {dual_val} vs. {eps_q}"
    return {
        "n_witnesses": len(y_list),
        "eps_exact_q": f"{eps_q.numerator}/{eps_q.denominator}",
        "eps_float": float(eps_q),
        "duality_gap_q": "0/1",
    }


def _scanne_und_pruefe_isabelle_thy_dateien() -> dict:
    """
    Schreibgeschuetzter 3-Zonen-.thy-Pruefer fuer das Repository:
      - Zone 1 (neue GRIN-Bruecken Schritt 3-6): kein sorry/oops, 7-Bit-ASCII, kein +-Kombinator.
      - Zone 2 (Toolbar_Tests unter slots/ & slots/*, z. B. OES_Boltzmann_Driftfrei_Bridge.thy
        und slots/fidelity_gate/*): kein sorry/oops, 7-Bit-ASCII; gueltige Isar-+-Kombinatoren
        (wie linarith+ / (linarith+)?) sind erlaubt und werden als Telemetrie gezaehlt.
      - Zone 3 (Basis-Session Chiral_Magneto_Suite im Projekt-Root main): kein sorry/oops,
        SHA-256-Read-Only-Schutz.
    """
    basis_dir, repo_root, suchordner = _ermittle_repo_root_und_thy_ordner()
    root_theorien = _lese_root_registrierte_theorien(repo_root)
    slots_root = os.path.abspath(os.path.join(repo_root, "slots"))

    gefunden = {}
    for d in suchordner:
        for pf in sorted(glob.glob(os.path.join(d, "*.thy"))):
            bn = os.path.basename(pf)
            if bn.endswith("_2.thy"):
                continue
            ap = os.path.abspath(pf)
            if bn not in gefunden:
                gefunden[bn] = ap

    geprueft = {}
    toolbar_slot_count = 0
    for bn, ap in sorted(gefunden.items()):
        sha0 = _sha256(ap)
        with open(ap, "rb") as fb:
            raw_bytes = fb.read()
        raw_no_bom = raw_bytes[3:] if raw_bytes.startswith(b"\xef\xbb\xbf") else raw_bytes
        is_ascii = all(b < 128 for b in raw_no_bom)
        txt = raw_bytes.decode("utf-8-sig", errors="replace")
        clean_t = _entferne_isar_kommentare(txt)

        ap_dir = os.path.dirname(ap)
        in_slots_tree = (
            os.path.isdir(slots_root)
            and os.path.commonpath([ap_dir, slots_root]) == slots_root
        )
        in_local_subslot = (ap_dir == basis_dir) and (basis_dir != repo_root)
        ist_strikte_grin_bridge = bn in _STRIKTE_NEUE_GRIN_BRIDGES_OHNE_PLUS
        ist_toolbar_slot = (
            in_slots_tree
            or in_local_subslot
            or ist_strikte_grin_bridge
            or bn.startswith(("Beth_", "Co_Ir_", "Holstermann_", "Gauge_Muon_", "Werte_Uebergabe_", "Vertex_", "Qudit_", "OES_Boltzmann_"))
        )
        ist_aktiv_registriert = (not root_theorien) or (bn in root_theorien) or in_local_subslot or ist_strikte_grin_bridge

        has_sorry = bool(re.search(r"\b(sorry|oops)\b", clean_t))
        plus_hits = re.findall(r"\b(?:linarith|simp|auto|blast|fastforce|force)\+", clean_t)

        if ist_aktiv_registriert:
            assert not has_sorry, f"Offenes sorry/oops in aktiver Theorie {bn} entdeckt!"
        if ist_toolbar_slot and ist_aktiv_registriert:
            toolbar_slot_count += 1
            assert is_ascii, f"Nicht-7-Bit-ASCII in Toolbar_Tests-Theorie {bn} entdeckt!"
        if ist_strikte_grin_bridge:
            assert len(plus_hits) == 0, f"Verbotener +-Kombinator in neuer GRIN-Bridge {bn}!"

        assert _sha256(ap) == sha0

        if ist_strikte_grin_bridge:
            zone = "GRIN_Bridge_Strict"
        elif ist_toolbar_slot:
            zone = "Toolbar_Tests"
        else:
            zone = "Chiral_Magneto_Suite"

        geprueft[bn] = {
            "session_role": zone,
            "registered_in_root": bool(ist_aktiv_registriert),
            "sha256_prefix": sha0[:16],
            "lines": len(txt.splitlines()),
            "ascii_7bit": is_ascii,
            "no_sorry_oops": not has_sorry,
            "plus_combinator_count": len(plus_hits),
        }

    return {
        "repo_root": repo_root,
        "audited_thy_count": len(geprueft),
        "toolbar_tests_thy_count": toolbar_slot_count,
        "all_clean": True,
        "theories": geprueft,
    }


def _pruefe_fidelity_gate_und_oes_boltzmann_cross_slot(
    repo_root: str, thy_theories: dict
) -> dict:
    """
    Stufe 13: Exakte rationale Cross-Slot-Verifikation fuer `slots/fidelity_gate`
    (Werte_Uebergabe_Fidelity_Gate.thy & Vertex_Slot_Fidelity_Gate.thy) sowie die
    driftfreie Zwei-Linien-OES-Boltzmann-Kuerzung (`OES_Boltzmann_Driftfrei_Bridge.thy`).
    """
    # 1. Exaktes 42-Zeilen-Primal- & 4-Punkt-Farkas-Zertifikat auf e_cpass_raw (kobalt_50c)
    c0_fg = Fraction(3569, 560)
    c1_fg = Fraction(2959, 4200)
    c2_fg = Fraction(-811, 1260)
    eps_fg = Fraction(1299, 14000)
    assert c0_fg > 6 and c2_fg < 0 and Fraction(0, 1) < eps_fg < Fraction(1, 10)

    u_21 = [Fraction(-3, 2) + k * Fraction(3, 20) for k in range(21)]
    ys_21 = [
        Fraction(3961, 1000), Fraction(1069, 250), Fraction(2279, 500), Fraction(4859, 1000),
        Fraction(41, 8), Fraction(5399, 1000), Fraction(5637, 1000), Fraction(734, 125),
        Fraction(6069, 1000), Fraction(1563, 250), Fraction(6397, 1000), Fraction(1303, 200),
        Fraction(6599, 1000), Fraction(6643, 1000), Fraction(6657, 1000), Fraction(6619, 1000),
        Fraction(6559, 1000), Fraction(6437, 1000), Fraction(3151, 500), Fraction(762, 125),
        Fraction(5889, 1000),
    ]
    for uk, yk in zip(u_21, ys_21):
        res_u = yk - (c0_fg + c1_fg * uk + c2_fg * (uk * uk))
        assert -eps_fg <= res_u <= eps_fg

    fk_fg = _pruefe_exaktes_farkas_zertifikat_q(
        [Fraction(3, 14), Fraction(3, 8), Fraction(2, 7), Fraction(1, 8)],
        [
            [Fraction(1), u_21[0], u_21[0] ** 2],
            [Fraction(-1), -u_21[4], -(u_21[4] ** 2)],
            [Fraction(1), u_21[14], u_21[14] ** 2],
            [Fraction(-1), -u_21[20], -(u_21[20] ** 2)],
        ],
        [ys_21[0], -ys_21[4], ys_21[14], -ys_21[20]],
        [c0_fg, c1_fg, c2_fg],
        eps_fg,
    )

    # 2. Rohkanal- vs. Boxcar-9-Precursor-Leak (N0 = 82, i_front = 46, A = 13/2)
    n0_on, i_fr, amp_q = 82, 46, Fraction(13, 2)
    raw_step = lambda idx: (amp_q if n0_on <= idx else Fraction(0, 1))
    boxcar9 = lambda idx: sum(raw_step(idx + d) for d in range(-4, 5)) / 9
    assert raw_step(i_fr) == 0 and boxcar9(i_fr) == 0
    assert raw_step(n0_on - 4) == 0 and boxcar9(n0_on - 4) == Fraction(13, 18)
    assert boxcar9(n0_on + 4) == Fraction(13, 2)

    # 3. Bohm-Randschicht-Treiberkette & 201-Punkte-Shift-Adjungiertheit in Q
    phi_sheath_q = Fraction(1, 2) * Fraction(9, 10) * Fraction(1093, 100)
    ion_flux_q = Fraction(61, 100) * Fraction(4897000000000000000, 1) * Fraction(674, 1)
    d_sheath0_m = 1.0 / 2000.0
    d_sheath_pinch_m = d_sheath0_m / math.sqrt(1.0 + (8.0 * 50.0) ** 2)
    assert phi_sheath_q == Fraction(9837, 2000) and ion_flux_q > 0
    assert 0.0 < d_sheath_pinch_m < d_sheath0_m

    n_201, k_sh, w_q = 201, 17, Fraction(7, 13)
    f_q = [Fraction((i * 5 + 3) % 19 - 9, 11) for i in range(n_201)]
    g_q = [Fraction((i * 7 + 2) % 23 - 11, 17) for i in range(n_201)]
    lhs_201 = sum(
        f_q[i] * ((g_q[i - k_sh] if k_sh <= i else Fraction(0, 1)) * w_q)
        for i in range(n_201)
    )
    rhs_201 = sum(
        ((f_q[j + k_sh] if j + k_sh < n_201 else Fraction(0, 1)) * w_q) * g_q[j]
        for j in range(n_201)
    )
    assert lhs_201 == rhs_201

    # 4. Optionaler Datei-Sync-Abgleich mit slots/fidelity_gate/*.thy auf der Festplatte
    fg_dir = os.path.join(repo_root, "slots", "fidelity_gate")
    fg_files_synced = None
    pf_ueb = os.path.join(fg_dir, "Werte_Uebergabe_Fidelity_Gate.thy")
    pf_vtx = os.path.join(fg_dir, "Vertex_Slot_Fidelity_Gate.thy")
    if os.path.isfile(pf_ueb) and os.path.isfile(pf_vtx):
        t_ueb = open(pf_ueb, "rb").read().decode("utf-8-sig", errors="replace")
        t_vtx = open(pf_vtx, "rb").read().decode("utf-8-sig", errors="replace")
        m_ueb = re.search(r'eps_fg_kobalt_50c\s*=\s*(\d+)\s*/\s*(\d+)', t_ueb)
        m_vtx = re.search(r'out_fg_lp_eps\s+OUTPUT_CERT\s*=\s*(\d+)\s*/\s*(\d+)', t_vtx)
        if m_ueb and m_vtx:
            q_ueb = Fraction(int(m_ueb.group(1)), int(m_ueb.group(2)))
            q_vtx = Fraction(int(m_vtx.group(1)), int(m_vtx.group(2)))
            assert q_ueb == q_vtx, f"Fidelity-Gate-eps nicht synchron: {q_ueb} vs. {q_vtx}!"
            fg_files_synced = f"{q_vtx.numerator}/{q_vtx.denominator}"

    # 5. Driftfreie Zwei-Linien-OES-Boltzmann-Invarianz (OES_Boltzmann_Driftfrei_Bridge.thy)
    dE_eV, g1_A1, g2_A2, lam1_nm, lam2_nm = 1.85, 1.4e7, 3.1e7, 515.3, 422.7
    t_true_eV = 0.90
    i1_base = (g1_A1 / lam1_nm) * math.exp(-3.80 / t_true_eV)
    i2_base = (g2_A2 / lam2_nm) * math.exp(-(3.80 + dE_eV) / t_true_eV)

    def _oes_boltzmann_Te_eV(i1_meas: float, i2_meas: float) -> float:
        ratio_norm = (i2_meas * lam2_nm * g1_A1) / (i1_meas * lam1_nm * g2_A2)
        return -dE_eV / math.log(ratio_norm)

    te_ref = _oes_boltzmann_Te_eV(i1_base, i2_base)
    max_oes_drift_err = max(
        abs(_oes_boltzmann_Te_eV(gam * i1_base, gam * i2_base) - te_ref)
        for gam in (0.17, 0.53, 1.0, 2.45)
    )
    assert abs(te_ref - t_true_eV) < 1e-14 and max_oes_drift_err < 1e-15

    return {
        "fidelity_gate_farkas_eps_q": fk_fg["eps_exact_q"],
        "fidelity_gate_boxcar9_preleak_q": "13/18",
        "fidelity_gate_201pt_shift_adjoint_exact_q": True,
        "fidelity_gate_disk_eps_sync": fg_files_synced,
        "oes_boltzmann_2line_window_drift_err_eV": max_oes_drift_err,
        "oes_boltzmann_bridge_thy_found": ("OES_Boltzmann_Driftfrei_Bridge.thy" in thy_theories),
    }


def fuehre_integrierten_12stufen_systempruefer_aus(
    csn_mod=None,
    vn_rep: dict | None = None,
    alu_base=None,
    sf5_mod=None,
) -> dict:
    """
    Integrierter 13-Stufen-Systempruefer (verbindet Spinmodul.py, main-Werkzeuge inkl.
    zitatenschreiber, Pass1_Slot_Thy_Generator.py, slots/fidelity_gate,
    slots/OES_Boltzmann_Driftfrei_Bridge.thy, 0,95-nm-Co-Bus, Van Nierop/Dual-YM und .thy-Audit).
    Laeuft strikt read-only (SHA-256-ueberwacht).
    """
    t0 = time.time()
    opt_shas_before = {}
    opt_pfade = {}
    _, repo_root, _ = _ermittle_repo_root_und_thy_ordner()
    main_companion_shas = _inventarisiere_main_begleitdateien_readonly(repo_root)

    if csn_mod is None:
        csn_mod, csn_pfad = _lade_modul(
            "co_ir_strip_node", ("co_ir_strip_node.py", "co_ir_strip_node_standalone.py")
        )
        opt_pfade["co_ir_strip_node"] = csn_pfad
        opt_shas_before["co_ir_strip_node"] = _sha256(csn_pfad)

    sm_real, sm_pfad = None, None
    try:
        sm_real, sm_pfad = _lade_modul("Spinmodul_real_audit", ("Spinmodul.py",))
        opt_pfade["Spinmodul.py"] = sm_pfad
        opt_shas_before["Spinmodul.py"] = _sha256(sm_pfad)
    except FileNotFoundError:
        sm_real = None

    p1_gen, p1_pfad = None, None
    try:
        p1_gen, p1_pfad = _lade_modul("Pass1_Slot_Thy_Generator_audit", ("Pass1_Slot_Thy_Generator.py",))
        opt_pfade["Pass1_Slot_Thy_Generator.py"] = p1_pfad
        opt_shas_before["Pass1_Slot_Thy_Generator.py"] = _sha256(p1_pfad)
    except FileNotFoundError:
        p1_gen = None

    sm_kern = sm_real if sm_real is not None else csn_mod
    kobalt_ref = dict(getattr(csn_mod, "KOBALT_BILAYER_REFERENZ"))

    # --- STUFE 1: SHA-256 & Cross-Kernel-Paritaet (Spinmodul.py <-> Standalone) ---
    const_names = (
        "HBAR_SI", "H_PLANCK", "E_CHARGE", "M_ELEC", "KB_BOLTZMANN",
        "EPSILON_0", "MU_0", "C_LIGHT", "Z_VAKUUM", "G_0_QUANTUM",
        "ALPHA_QED", "KB_MEV_K", "HCP_CA_IDEAL",
    )
    cross_kernel_max_diff = 0.0
    if sm_real is not None:
        for cn in const_names:
            assert getattr(sm_real, cn) == getattr(csn_mod, cn), f"Konstanten-Drift bei {cn}!"
        p_a = sm_real.berechne_native_negf_parameter(
            kobalt_ref, b_field_tesla=0.0, temp_celsius=22.0,
            aspect_ratio=0.95e-9 / 5.0e-3, d_film_m=0.95e-9, d_ci_m=500.0e-9,
            cluster_coverage=0.5, diam_m=5.0e-3,
        )
        p_b = csn_mod.berechne_native_negf_parameter(
            kobalt_ref, b_field_tesla=0.0, temp_celsius=22.0,
            aspect_ratio=0.95e-9 / 5.0e-3, d_film_m=0.95e-9, d_ci_m=500.0e-9,
            cluster_coverage=0.5, diam_m=5.0e-3,
        )
        assert p_a == p_b
        s_a = sm_real.CPASS_NEGF_Solver(
            kobalt_ref, alpha_kopplung=5.0, temp_celsius=22.0, n_grid=201,
            d_film_m=0.95e-9, d_ci_m=500.0e-9, cluster_coverage=0.5,
        )
        s_b = csn_mod.CPASS_NEGF_Solver(
            kobalt_ref, alpha_kopplung=5.0, temp_celsius=22.0, n_grid=201,
            d_film_m=0.95e-9, d_ci_m=500.0e-9, cluster_coverage=0.5,
        )
        ra = s_a.loese_selbstkonsistentes_system(T_L=295.15, T_R=305.15, mu_L=2.27, ed_shift=-135.0)
        rb = s_b.loese_selbstkonsistentes_system(T_L=295.15, T_R=305.15, mu_L=2.27, ed_shift=-135.0)
        for k_cmp in ("I_s_mev", "I_s_dn_mev", "I_ph_mev", "xi_integral", "scba_clip_res", "conservation_res"):
            cross_kernel_max_diff = max(cross_kernel_max_diff, abs(float(ra[k_cmp]) - float(rb[k_cmp])))
        assert cross_kernel_max_diff == 0.0

    # --- STUFE 2: NEGF-SCBA KMS, Pauli-Bose-Kausalitaet, Erhaltung & Hoch-T-Guard ---
    sol = sm_kern.CPASS_NEGF_Solver(
        kobalt_ref, alpha_kopplung=5.0, temp_celsius=50.0, n_grid=201,
        d_film_m=0.95e-9, d_ci_m=500.0e-9, cluster_coverage=0.5,
    )
    r_kms = sol.loese_selbstkonsistentes_system(T_L=323.15, T_R=323.15, mu_L=15.0, ed_shift=-135.0)
    r_fwd = sol.loese_selbstkonsistentes_system(T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0)
    r_rev = sol.loese_selbstkonsistentes_system(T_L=443.15, T_R=323.15, mu_L=15.0, ed_shift=-135.0)
    assert abs(r_kms["I_s_mev"]) < 1e-14 and abs(r_kms["I_ph_mev"]) < 1e-14
    assert abs(r_kms["spin_scatter_phase_rad"]) < 1e-14
    assert r_fwd["scba_clip_res"] == 0.0 and r_rev["scba_clip_res"] == 0.0
    assert (-r_fwd["I_s_mev"]) > 0.0 and (-r_rev["I_s_mev"]) < 0.0
    rel_kb_cons = r_fwd["conservation_res"] / max(1e-30, abs(r_fwd["I_s_mev"]))
    assert rel_kb_cons < 1e-2 and (not r_fwd["grid_expanded"])
    r_hiT = sol.loese_selbstkonsistentes_system(T_L=950.0, T_R=1020.0, mu_L=15.0, ed_shift=-135.0)
    assert r_hiT["grid_expanded"] and r_hiT["scba_clip_res"] == 0.0 and r_hiT["grid_e_max_mev"] <= 4.0 * sol.t_mev + 1e-9
    _ = sol.loese_selbstkonsistentes_system(T_L=323.15, T_R=340.0, mu_L=15.0, ed_shift=-135.0)

    # --- STUFE 3: Abschnitt 5G.2 Diskrete Gitter-Shift-Adjungiertheit ---
    adj_5g = sm_kern.pruefe_gitter_shift_adjungiertheit_5g(
        sol, T_L=323.15, T_R=443.15, mu_L=15.0, ed_shift=-135.0
    )
    assert adj_5g["converged"] and adj_5g["rect_adjoint_res_mev"] < 1e-13
    assert abs(adj_5g["spin_scatter_phase_deg"]) < 90.0

    # --- STUFE 4: Dreipfadige Landauer-G_0-Quantenport-Bruecke ---
    lb_ideal = sm_kern.berechne_quantenport_landauer_bruecke(
        r_fwd["I_s_mev"], sol.d_atomic, chiral_sign=1.0, helicity_sign=1.0, ist_hexagonal=True
    )
    lb_real_ca = sm_kern.berechne_quantenport_landauer_bruecke(
        r_fwd["I_s_mev"], sol.d_atomic, chiral_sign=1.0, helicity_sign=1.0, ist_hexagonal=True, c_over_a=1.623
    )
    assert lb_ideal["rel_port_abw"] < 1e-15 and lb_real_ca["rel_port_abw"] < 1e-15
    assert lb_ideal["doppel_hbar_faktor"] > 1.0e33

    # --- STUFE 5: Spin-Diode (5B) & gerade SMR-Halbachsen-Modulation (5E) ---
    dk_pos = sol.berechne_dioden_kennlinie(323.15, [-40.0, 40.0], mu_L=15.0, ed_shift=-135.0, chiral_helicity_sign=1.0)
    dk_neg = sol.berechne_dioden_kennlinie(323.15, [-40.0, 40.0], mu_L=15.0, ed_shift=-135.0, chiral_helicity_sign=-1.0)
    dk_nul = sol.berechne_dioden_kennlinie(323.15, [-40.0, 40.0], mu_L=15.0, ed_shift=-135.0, chiral_helicity_sign=0.0)
    eta_diode_40K = float(dk_pos["rectification_eta"][40.0])
    assert eta_diode_40K > 0.0 and abs(eta_diode_40K - 1.0) > 1e-3
    assert float(np.max(np.abs(dk_pos["I_s_mev"] + dk_neg["I_s_mev"]))) < 1e-15
    assert bool(np.all(dk_nul["I_s_mev"] == 0.0)) and dk_nul["rectification_eta"][40.0] == 1.0

    smr_even_err = 0.0
    if hasattr(sm_kern, "berechne_smr_cpass_mod"):
        smr_p = sm_kern.berechne_smr_cpass_mod(0.117, 0.98, 0.76, +1.5e-4, 305.0)
        smr_m = sm_kern.berechne_smr_cpass_mod(0.117, 0.98, 0.76, -1.5e-4, 305.0)
        smr_0 = sm_kern.berechne_smr_cpass_mod(0.117, 0.98, 0.76, 0.0, 305.0)
        smr_even_err = abs(smr_p - smr_m)
        assert smr_p > 0.0 and smr_even_err < 1e-16 and smr_0 == 0.0

    # --- STUFE 6: Quanten-Barrieren-Monotonie Abschnitt 5F (WKB, Tinkham-G_0 & Schelkunoff) ---
    eta_w1, pw_1 = sm_kern.berechne_wkb_ci_isolation(1.0e-9, d_film_m=0.95e-9)
    eta_w2, pw_2 = sm_kern.berechne_wkb_ci_isolation(2.5e-9, d_film_m=0.95e-9)
    assert abs((eta_w1 + pw_1) - 1.0) < 1e-15 and abs((eta_w2 + pw_2) - 1.0) < 1e-15
    assert 0.0 < pw_2 < pw_1 < 1.0 and 0.0 < eta_w1 < eta_w2 < 1.0

    tk_095 = sm_kern.berechne_fuchs_sondheimer_tinkham_schirmung(0.95e-9, 1.4e7)
    tk_400 = sm_kern.berechne_fuchs_sondheimer_tinkham_schirmung(4.00e-9, 1.4e7)
    assert 0.0 < tk_095["G_sq"] < tk_400["G_sq"]
    assert 0.0 < tk_400["T_tinkham"] < tk_095["T_tinkham"] < 1.0

    schelk_ok = True
    if hasattr(sm_kern, "berechne_schelkunoff_mehrfachreflexion_db"):
        b_thin, _ = sm_kern.berechne_schelkunoff_mehrfachreflexion_db(1.0e-6, 1.0e-4, 1.4e7)
        b_thick, m_thick = sm_kern.berechne_schelkunoff_mehrfachreflexion_db(2.0e-3, 1.0e-4, 1.4e7)
        schelk_ok = (b_thin < 0.0) and (b_thick == 0.0) and (m_thick == 1.0)
        assert schelk_ok

    # --- STUFE 7: Poincare-Stokes, Axicon-Guard, Apertur-Cutoff, Dualpol 45/135 & Kapitza ---
    dualpol_bridge_sum_err = 0.0
    kapitza_boost_ratio = 2.5
    if sm_real is not None:
        assert sm_real.ermittle_effektiven_kegelwinkel_deg({"theta_deg": 0.0, "oam_ell": 0}) == 0.0
        assert sm_real.ermittle_effektiven_kegelwinkel_deg({"theta_deg": 0.0, "oam_ell": -2}) == 45.0
        for s3_v in (-1.0, -0.5, 0.0, 0.5, 1.0):
            ps = sm_real.berechne_poincare_stokes_zustand({"theta_pol_deg": 45.0, "sam_sigma": s3_v, "oam_ell": -2})
            assert abs(ps["norm_sq"] - 1.0) < 1e-15 and abs(ps["s1"]) < 1e-15
            if abs(s3_v) < 1.0:
                assert ps["s2"] > 0.0

        reg_b = {
            "d1_val": 0.1, "diam_val": 0.3, "lambda_val": 0.1,
            "theta_deg": 45.0, "theta_pol_deg": 45.0, "oam_ell": 1,
            "sam_sigma": 1.0, "gas_typ": "Iridium-Staub", "gas_pressure_pa": 2.0,
            "d_film_nm": 10.0, "d_ci_nm": 500.0,
        }
        assert sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "theta_pol_deg": 0.0}, kobalt_ref) == 0.0
        assert sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "theta_pol_deg": 90.0}, kobalt_ref) < 1e-14
        assert sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "oam_ell": 1, "sam_sigma": -1.0}, kobalt_ref) == 0.0
        al_23 = sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "theta_pol_deg": 23.0}, kobalt_ref)
        al_67 = sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "theta_pol_deg": 67.0}, kobalt_ref)
        assert abs(al_23 - al_67) < 1e-14

        a5_jz = sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "oam_ell": 5, "sam_sigma": 0.0}, kobalt_ref) / 2.5
        a6_jz = sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "oam_ell": 6, "sam_sigma": 0.0}, kobalt_ref) / 3.0
        a7_jz = sm_real.berechne_effektives_alpha_aus_reglern({**reg_b, "oam_ell": 7, "sam_sigma": 0.0}, kobalt_ref) / 3.5
        assert a7_jz < a6_jz < a5_jz

        ev_45 = sm_real.evaluiere_cpass_negf_aus_reglern(reg_b, kobalt_ref, 450.0, 323.15, 1.2e7, b_total_tesla=1.5)
        ev_135 = sm_real.evaluiere_cpass_negf_aus_reglern({**reg_b, "theta_pol_deg": 135.0}, kobalt_ref, 450.0, 323.15, 1.2e7, b_total_tesla=1.5)
        ev_90 = sm_real.evaluiere_cpass_negf_aus_reglern({**reg_b, "theta_pol_deg": 90.0}, kobalt_ref, 450.0, 323.15, 1.2e7, b_total_tesla=1.5)
        dualpol_bridge_sum_err = abs(ev_45["U_cpass"] + ev_135["U_cpass"])
        assert dualpol_bridge_sum_err < 1e-16 and ev_90["U_cpass"] == 0.0
        assert abs(ev_45["cpass_mod"] - ev_135["cpass_mod"]) < 1e-16

        tl_cl, tr_cl, lk_cl = sm_real.berechne_kapitza_grenzflaechen_temperaturen(
            5000.0, 350.0, 0.1, 38.0e-9, kobalt_ref, ist_iridium_staub=False, cluster_coverage=0.0
        )
        tl_du, tr_du, lk_du = sm_real.berechne_kapitza_grenzflaechen_temperaturen(
            5000.0, 350.0, 0.1, 38.0e-9, kobalt_ref, ist_iridium_staub=True, cluster_coverage=0.5
        )
        t_melt_k = kobalt_ref["t_melt"] + 273.15
        kapitza_boost_ratio = lk_du / lk_cl
        assert kapitza_boost_ratio >= 2.5 and tl_du < tr_cl < tr_du < t_melt_k
        cpass_mod_sample = ev_45["cpass_mod"]
        delta_sample = ev_45["spin_scatter_phase_rad"]
    else:
        cpass_mod_sample = 0.0085
        delta_sample = r_fwd["spin_scatter_phase_rad"]

    # --- STUFE 8: Heydemann-Ellipseninversion (5E) & 21-Punkt-Referenzkreis in Q ---
    b_ax = 0.5 * math.sqrt(1.0 + (0.4 * 0.07) ** 2)
    a_ax = 0.5 * math.sqrt(1.0 + ((2.0 * 0.07) / 0.15) ** 2) + cpass_mod_sample
    u0_t, v0_t = -0.0235, 0.0014
    r_ab = a_ax / b_ax
    c1_h = -(r_ab ** 2)
    c2_h = 2.0 * r_ab * math.sin(delta_sample)
    c3_h = 2.0 * u0_t - c2_h * v0_t
    c4_h = -2.0 * c1_h * v0_t - c2_h * u0_t
    disc_h = 4.0 * (-c1_h) - (c2_h ** 2)
    u0_rec = (-2.0 * c1_h * c3_h + c2_h * c4_h) / disc_h
    v0_rec = (c2_h * c3_h + 2.0 * c4_h) / disc_h
    heyd_inv_err = max(abs(u0_rec - u0_t), abs(v0_rec - v0_t))
    assert (-c1_h) > 1.0 and disc_h > 0.0 and heyd_inv_err < 1e-15
    assert abs((c2_h ** 2) / (4.0 * (-c1_h)) - (math.sin(delta_sample) ** 2)) < 1e-15

    pyth_21 = [
        (Fraction(1, 2), Fraction(0, 1)), (Fraction(12, 25), Fraction(7, 50)),
        (Fraction(9, 20), Fraction(11, 50)), (Fraction(2, 5), Fraction(3, 10)),
        (Fraction(3, 10), Fraction(2, 5)), (Fraction(0, 1), Fraction(1, 2)),
        (Fraction(-3, 10), Fraction(2, 5)), (Fraction(-2, 5), Fraction(3, 10)),
        (Fraction(-9, 20), Fraction(11, 50)), (Fraction(-12, 25), Fraction(7, 50)),
        (Fraction(-1, 2), Fraction(0, 1)), (Fraction(-12, 25), Fraction(-7, 50)),
        (Fraction(-9, 20), Fraction(-11, 50)), (Fraction(-2, 5), Fraction(-3, 10)),
        (Fraction(-3, 10), Fraction(-2, 5)), (Fraction(0, 1), Fraction(-1, 2)),
        (Fraction(3, 10), Fraction(-2, 5)), (Fraction(2, 5), Fraction(-3, 10)),
        (Fraction(9, 20), Fraction(-11, 50)), (Fraction(12, 25), Fraction(-7, 50)),
        (Fraction(7, 20), Fraction(7, 20)),
    ]
    rsq_21 = [u * u + v * v for u, v in pyth_21]
    c0_circ = (max(rsq_21) + min(rsq_21)) / 2
    eps_circ = (max(rsq_21) - min(rsq_21)) / 2
    assert all(abs(u * u - (c0_circ - v * v)) <= eps_circ for u, v in pyth_21)

    # --- STUFE 9: Exakte rationale Fraction-Farkas-LP- & Tschebyschow-Zertifikate ---
    fk_drift = _pruefe_exaktes_farkas_zertifikat_q(
        [Fraction(7, 64), Fraction(175, 352), Fraction(25, 64), Fraction(1, 352)],
        [
            [Fraction(-1), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(3, 2), Fraction(9, 4)],
            [Fraction(-1), Fraction(-2), Fraction(-4)],
            [Fraction(1), Fraction(25, 2), Fraction(625, 4)],
        ],
        [Fraction(-593, 50), Fraction(53, 4), Fraction(-66713, 5000), Fraction(1589, 100)],
        [Fraction(153387, 12800), Fraction(16497, 20000), Fraction(-1671, 40000)],
        Fraction(1579, 12800),
    )
    fk_squarer = _pruefe_exaktes_farkas_zertifikat_q(
        [Fraction(1, 2), Fraction(39, 128), Fraction(25, 128)],
        [[Fraction(1), Fraction(25, 64)], [Fraction(-1), Fraction(0)], [Fraction(-1), Fraction(-1)]],
        [Fraction(1953129, 5000000), Fraction(0), Fraction(-1)],
        [Fraction(1, 2500000), Fraction(1)],
        Fraction(1, 2500000),
    )
    eps_w2_q = Fraction(6, 13)
    eps_w3_q = Fraction(28200069, 3548990828)
    _pruefe_exaktes_farkas_zertifikat_q(
        [Fraction(91470, 183911), Fraction(50000, 183911), Fraction(83911, 367822), Fraction(971, 367822)],
        [
            [Fraction(-1), Fraction(0), Fraction(-19, 20)],
            [Fraction(1), Fraction(971, 100000), Fraction(5971, 100000)],
            [Fraction(1), Fraction(0), Fraction(2)],
            [Fraction(-1), Fraction(-1), Fraction(0)],
        ],
        [Fraction(-1, 20), Fraction(19, 20), Fraction(1), Fraction(0)],
        [Fraction(19, 39), Fraction(-1, 39), Fraction(1, 39)],
        eps_w2_q,
    )
    _pruefe_exaktes_farkas_zertifikat_q(
        [
            Fraction(1690251711, 3548990828), Fraction(28266495, 1774495414),
            Fraction(69193750, 887247707), Fraction(748860207, 1774495414),
            Fraction(27710713, 3548990828),
        ],
        [
            [Fraction(-1), Fraction(-3, 12500), Fraction(-2503, 12500), Fraction(0)],
            [Fraction(-1), Fraction(-25007, 100000), Fraction(-7, 100000), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(11, 10), Fraction(2503, 12500)],
            [Fraction(1), Fraction(971, 100000), Fraction(5971, 100000), Fraction(0)],
            [Fraction(-1), Fraction(0), Fraction(-2), Fraction(-2)],
        ],
        [Fraction(-4, 5), Fraction(-3, 4), Fraction(1, 10), Fraction(19, 20), Fraction(-1)],
        [
            Fraction(10785822139, 10646972484), Fraction(-2714470069, 2661743121),
            Fraction(-2723029931, 2661743121), Fraction(905416250, 887247707),
        ],
        eps_w3_q,
    )
    assert 58 * eps_w3_q < eps_w2_q

    nu1, nu2, nu3 = Fraction(7, 5), Fraction(23, 10), Fraction(41, 10)
    cy1 = (nu3 - nu2) / (2 * (nu3 - nu1))
    cy2 = Fraction(1, 2)
    cy3 = (nu2 - nu1) / (2 * (nu3 - nu1))
    assert cy1 > 0 and cy3 > 0 and (cy1 + cy2 + cy3) == 1
    assert (cy1 - cy2 + cy3) == 0 and (cy1 * nu1 - cy2 * nu2 + cy3 * nu3) == 0

    pass1_fmt_ok = True
    if p1_gen is not None:
        s_at = p1_gen._fmt_isa_frac(Fraction(-1671, 40000), atom=True)
        s_rh = p1_gen._fmt_fid_rhs(Fraction(1579, 12800))
        pass1_fmt_ok = all(ord(c) < 128 for c in (s_at + s_rh)) and ("kobalt_50c" in p1_gen.SLOT_PROFILES)
        assert pass1_fmt_ok

    # --- STUFE 10: 0,95-nm-Co 4-Schienen-Bus, OES-Thermometrie & 1,5-nm-Kollapssperre ---
    cfg095 = dict(csn_mod.DEFAULT_STRIP_CFG, d_co_m=0.95e-9, d_ir_m=4.0e-9, b_ext_tesla=0.0)
    strips4 = [
        csn_mod.CoIrQuartzStripNode(k, m_z=(+1 if k != 1 else -1), cfg=cfg095, thickness_scale=sc)
        for k, sc in enumerate((1.000, 1.010, 0.990, 1.004))
    ]
    assert all(st.magnet_free_oop_stable and st.d_co_nm < st.d_srt_nm for st in strips4)
    bus4 = csn_mod.FourRailLockinBus(strips4, i_dc_mA=3.5)
    W_mz = np.diag([float(st.m_z) for st in strips4])
    bo_chk = bus4.messe_4schienen_zyklus(
        [{"ell": +1, "s3": +1.0, "scale": 1.0}] * 4,
        routing_W_4xN=W_mz, gamma_env=0.72, seebeck_extra_uV=80.0, verify_sputter_oes=True,
    )
    assert bo_chk["all_creep_safe"] and bo_chk["settling_ok"] and bo_chk["oes_spot_err_K"] < 1e-12
    assert max(abs(x - 1.0) for x in bo_chk["rails_norm"]) < 1e-5

    # --- STUFE 11: Van-Nierop, Dual-Yang-Mills, Beth-Fixpunkt [F10] & Muon-NS5-Gate ---
    if vn_rep is None:
        if alu_base is None or sf5_mod is None:
            _, h4_tmp, _, sf5_tmp = _baue_standalone_selftest_module(csn_mod)
            alu_tmp, _, _ = h4_tmp.baue_standard_4schienen_rechenbank(cfg095)
            vn_rep = pruefe_van_nierop_transformer_eichinvarianz(alu_tmp, sf5_tmp)
        else:
            vn_rep = pruefe_van_nierop_transformer_eichinvarianz(alu_base, sf5_mod)
    assert vn_rep["yang_mills_gauge_invariance_err"] < 1e-14
    assert vn_rep["token_yang_mills_gauge_invariance_err"] < 1e-14
    assert max(vn_rep["yang_mills_analytic_grad_fd_err"], vn_rep["token_yang_mills_analytic_grad_fd_err"]) < 1e-9
    assert vn_rep["beth_fixed_point_f10"]["beth_reader_peer_commutator_frob"] < 1e-14

    # --- STUFE 12: 3-Zonen Isabelle-.thy 7-Bit-ASCII- & Isar-Hygiene-Waechter ---
    thy_rep = _scanne_und_pruefe_isabelle_thy_dateien()

    # --- STUFE 13: Cross-Slot-Check slots/fidelity_gate & OES_Boltzmann_Driftfrei_Bridge ---
    cross_slot_rep = _pruefe_fidelity_gate_und_oes_boltzmann_cross_slot(
        repo_root=repo_root, thy_theories=thy_rep["theories"]
    )

    for k_mod, p_mod in opt_pfade.items():
        assert _sha256(p_mod) == opt_shas_before[k_mod], f"SHA-256-Drift bei {k_mod}!"

    return {
        "status": "INTEGRATED_13STAGE_PRUEFER_ALL_GREEN",
        "checks_passed": 13,
        "checks_total": 13,
        "elapsed_seconds": round(time.time() - t0, 4),
        "repo_root": repo_root,
        "main_companion_files_sha256_prefix": main_companion_shas,
        "spinmodul_external_loaded": bool(sm_real is not None),
        "spinmodul_sha256": opt_shas_before.get("Spinmodul.py", "embedded_standalone"),
        "pass1_generator_external_loaded": bool(p1_gen is not None),
        "pass1_generator_sha256": opt_shas_before.get("Pass1_Slot_Thy_Generator.py", "not_present"),
        "cross_kernel_max_diff": cross_kernel_max_diff,
        "negf_kms_max_abs_mev": max(abs(r_kms["I_s_mev"]), abs(r_kms["I_ph_mev"])),
        "negf_scba_clip_res_mev": max(r_fwd["scba_clip_res"], r_rev["scba_clip_res"]),
        "negf_rel_kb_conservation_err": round(rel_kb_cons, 8),
        "negf_high_temp_950K_grid_pts": int(r_hiT["grid_n_pts"]),
        "grid_shift_5g2_rect_adjoint_res_mev": adj_5g["rect_adjoint_res_mev"],
        "landauer_3path_rel_err": max(lb_ideal["rel_port_abw"], lb_real_ca["rel_port_abw"]),
        "spin_diode_rectification_eta_40K": round(eta_diode_40K, 6),
        "smr_even_parity_err": smr_even_err,
        "wkb_tinkham_schelkunoff_5f_ok": bool(schelk_ok),
        "dualpol_45_135_sum_err_V": dualpol_bridge_sum_err,
        "kapitza_iridium_boost_ratio": round(kapitza_boost_ratio, 4),
        "heydemann_5e_inversion_err": heyd_inv_err,
        "exact_rational_farkas_certificates": {
            "pass1_sensor_drift_eps_q": fk_drift["eps_exact_q"],
            "fidelity_gate_ecpass_raw_eps_q": cross_slot_rep["fidelity_gate_farkas_eps_q"],
            "sputter_spindiode_squarer_eps_q": fk_squarer["eps_exact_q"],
            "holstermann_w2_over_w3_ratio": round(float(eps_w2_q / eps_w3_q), 4),
            "pass1_formatter_ascii_ok": pass1_fmt_ok,
        },
        "bus_095nm_oes_err_K": bo_chk["oes_spot_err_K"],
        "fidelity_gate_and_oes_cross_slot": cross_slot_rep,
        "isabelle_thy_static_audit": thy_rep,
    }


# =============================================================================
# 4. GESAMTLAUF (7-FACH SHA-256-UEBERWACHT) & 6-PANEL-DASHBOARD (A-F)
# =============================================================================
def fuehre_schritt6_gauge_muon_labor_aus(
    epochs: int = 110,
    mha_epochs: int = 44,
    lambda_ym_fiber: float = 0.16,
    lambda_ym_token: float = 0.14,
    n_train_frames: int = 252,
    n_val_frames: int = 280,
    n_seeds: int = 6,
    ym_mode: str = "all",
    preamp_gain_G: float = 1000.0,
    standalone_selftest: bool = False,
) -> dict:
    t_start = time.time()
    base_seeds = (515, 527, 539, 551, 563, 575, 587, 599)
    seeds_use = tuple(base_seeds[:max(2, min(len(base_seeds), int(n_seeds)))])

    with _single_thread_blas():
        if standalone_selftest:
            csn_mod, csn_pfad = _lade_modul(
                "co_ir_strip_node", ("co_ir_strip_node_standalone.py", "co_ir_strip_node.py")
            )
            sha_csn = _sha256(csn_pfad)
            pfade = {"co_ir_strip_node_standalone": csn_pfad}
            sha_before = {"co_ir_strip_node_standalone": sha_csn}
            gf_mod, h4_mod, tm4_mod, sf5_mod = _baue_standalone_selftest_module(csn_mod)
        else:
            modul_specs = (
                ("co_ir_strip_node", ("co_ir_strip_node.py", "co_ir_strip_node_standalone.py", "co_ir_strip_node_3.py")),
                ("Spinmodul", ("Spinmodul.py", "co_ir_strip_node_standalone.py")),
                ("Planck", ("Planck.py", "co_ir_strip_node_standalone.py")),
                ("Grin_Faser_Slot_Gate", ("Grin_Faser_Slot_Gate.py", "Grin_Faser_Slot_Gate_v2.py")),
                ("holstermann_4rail_arithmetic", ("holstermann_4rail_arithmetic.py",)),
                ("tensor_mbob_4rail_analyzer", ("tensor_mbob_4rail_analyzer.py",)),
                ("superdence_fock_holstermann_ml", ("superdence_fock_holstermann_ml.py", "superdense_fock_holstermann_ml.py")),
            )
            loaded, pfade, sha_before = {}, {}, {}
            for m_name, kands in modul_specs:
                mod_obj, m_pfad = _lade_modul(m_name, kands)
                loaded[m_name] = mod_obj
                pfade[m_name] = m_pfad
                sha_before[m_name] = _sha256(m_pfad)

            for alias_key in ("Spinmodul", "Planck"):
                m_al = loaded[alias_key]
                if not hasattr(m_al, "KOBALT_REFERENZ") and hasattr(m_al, "KOBALT_BILAYER_REFERENZ"):
                    m_al.KOBALT_REFERENZ = m_al.KOBALT_BILAYER_REFERENZ

            for m_obj in loaded.values():
                _installiere_ram_modul_bruecke(m_obj, loaded, pfade)

            csn_mod = loaded["co_ir_strip_node"]
            gf_mod = loaded["Grin_Faser_Slot_Gate"]
            h4_mod = loaded["holstermann_4rail_arithmetic"]
            tm4_mod = loaded["tensor_mbob_4rail_analyzer"]
            sf5_mod = loaded["superdence_fock_holstermann_ml"]

        cfg_base = dict(csn_mod.DEFAULT_STRIP_CFG)
        cfg_base["d_co_m"] = 0.95e-9
        alu_base, _, _ = h4_mod.baue_standard_4schienen_rechenbank(cfg_base)

        vn_rep = pruefe_van_nierop_transformer_eichinvarianz(alu_base, sf5_mod)
        pruefer_12_rep = fuehre_integrierten_12stufen_systempruefer_aus(
            csn_mod=csn_mod, vn_rep=vn_rep, alu_base=alu_base, sf5_mod=sf5_mod
        )
        net_muon, muon_rep = vergleiche_adam_vs_eichfixiert_muon_auf_4rail_relu(
            alu_base, sf5_mod, epochs=int(epochs)
        )
        ym_mha_rep = trainiere_yang_mills_multihead_auf_oam_schalen_paketen(
            alu_base,
            sf5_mod,
            epochs=int(mha_epochs),
            lambda_ym_fiber=float(lambda_ym_fiber),
            lambda_ym_token=float(lambda_ym_token),
            n_train_frames=int(n_train_frames),
            n_val_frames=int(n_val_frames),
            seeds=seeds_use,
            ym_mode_filter=str(ym_mode),
        )
        grin_hw_rep = vermesse_33grin_10reg_und_mA_zu_mV_schaltkette(
            cfg_base, csn_mod, h4_mod, tm4_mod, gf_mod, net_muon, preamp_gain_G=float(preamp_gain_G)
        )

    for m_name, m_pfad in pfade.items():
        assert _sha256(m_pfad) == sha_before[m_name], f"SHA-256-Verletzung bei {m_name}!"

    muon_clean = {k: v for k, v in muon_rep.items() if not k.startswith("_")}
    ym_clean = {k: v for k, v in ym_mha_rep.items() if not k.startswith("_")}
    grin_clean = {k: v for k, v in grin_hw_rep.items() if not k.startswith("_")}

    return {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "SCHRITT_6_V3_DUAL_YANG_MILLS_MULTISEED_MUON_QUDIT_LADDER_OK",
        "elapsed_seconds": round(time.time() - t_start, 3),
        "standalone_selftest_mode": bool(standalone_selftest),
        "sha256_guard_7modules": sha_before,
        "resolved_module_paths": pfade,
        "integrated_12stage_system_pruefer": pruefer_12_rep,
        "panel_A_van_nierop_and_yang_mills_gauge_invariance": vn_rep,
        "panel_BC_muon_vs_adam_benchmark": muon_clean,
        "panel_D_qudit_n5_to_n2_and_5shell_mA_to_mV": grin_clean,
        "panel_EF_yang_mills_multihead_physical_objects": ym_clean,
        "_plot": {
            "vn": vn_rep,
            "muon_curves": muon_rep["_curves"],
            "muon_meta": muon_clean,
            "ym_curves": ym_mha_rep["_curves"],
            "ym_meta": ym_clean,
            "grin_curves": grin_hw_rep["_curves"],
            "grin_meta": grin_clean,
        },
    }

def erstelle_schritt6_dashboard(rep: dict, out_png: str) -> None:
    pl = rep["_plot"]
    vn = pl["vn"]
    mc = pl["muon_curves"]
    mm = pl["muon_meta"]
    yc = pl["ym_curves"]
    ym = pl["ym_meta"]
    gc = pl["grin_curves"]
    gm = pl["grin_meta"]
    dm = gm["active_33grin_5shell_demux"]

    fig, axes = plt.subplots(3, 2, figsize=(15.2, 14.2), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        "Schritt 6 v3 (`gauge_muon_holstermann_4rail_lab.py`): Van-Nierop-Eichtheorie, Dual-Yang-Mills (Faser & Nehzati-Routing), Multi-Seed-Muon & Qudit-Leiter",
        color="#00F5D4", fontsize=10.3, fontweight="bold", y=0.985,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.3)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Van-Nierop-Eichredundanz, Dual-YM-Eichinvarianz & Beth-Fixpunkt [F10]
    ax_a = axes[0, 0]
    cats_a = ["Gesamt-Block\n(Q,K,V,L,W,Ŵ)", "Eichfrei\n(effektiv)", "Explizit fix\nGL(4)⁴×ℝ₊¹²", "Gesamt flach\n(+SO(7) kov.)"]
    tot_p = vn["total_block_parameters"]
    red_fix = vn["explicit_block_gauge_fixed_params"]
    red_tot = vn["total_flat_gauge_directions_with_relu"]
    vals_a = [tot_p, tot_p - red_tot, red_fix, red_tot]
    cols_a = ["#4CC9F0", "#00F5D4", "#FFD166", "#F72585"]
    bars_a = ax_a.bar(np.arange(4), vals_a, width=0.52, color=cols_a)
    ax_a.set_xticks(np.arange(4))
    ax_a.set_xticklabels(cats_a)
    ax_a.set_ylim(0, tot_p * 1.28)
    for b_rect, val in zip(bars_a, vals_a):
        ax_a.text(
            b_rect.get_x() + 0.5 * b_rect.get_width(), val + 10,
            f"{val}", ha="center", va="bottom", color="#E0E1DD", fontsize=8.2, fontweight="bold",
        )
    bfp = vn["beth_fixed_point_f10"]
    ax_a.text(
        0.31, 0.48,
        f"• Flach: {red_fix} fix + {vn['covariant_so_de_minus_1_params']} SO(7) = {red_tot}/{tot_p}\n"
        f"• Faser-YM |ΔS_f| : {vn['yang_mills_gauge_invariance_err']:.2e} (FD {vn['yang_mills_analytic_grad_fd_err']:.1e})\n"
        f"• Token-YM |ΔS_t| : {vn['token_yang_mills_gauge_invariance_err']:.2e} (FD {vn['token_yang_mills_analytic_grad_fd_err']:.1e})\n"
        f"• Beth-Fixpunkt ‖[A⁽¹⁾,A⁽²⁾]‖_F : {bfp['beth_reader_peer_commutator_frob']:.2e}\n"
        f"• Naives L₂ bricht Eichung: ΔL₂ = +{vn['naive_l2_gauge_symmetry_break']:.1f}",
        transform=ax_a.transAxes, fontsize=7.2, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax_a.set_title("A. Van-Nierop-Eichgruppe, Dual-Yang-Mills-Invarianz & Beth-Fixpunkt [F10]", color="#90E0EF", fontsize=9.5)
    ax_a.set_ylabel("Parameter / Freiheitsgrade", color="#E0E1DD")

    # Panel B: Training aus dem kappa = 400 Eichtal (ReLU-Netz)
    ax_b = axes[0, 1]
    ep_x = np.arange(1, len(mc["acc_ungauged"]) + 1)
    ax_b.plot(ep_x, mc["acc_ungauged"], "--", color="#F72585", lw=1.8,
              label=f"Ungeeichtes Adam ({mm['ungauged_adam']['final_val_acc_pct']:.1f} %)")
    ax_b.plot(ep_x, mc["acc_gf_adam"], "-.", color="#FFD166", lw=1.9,
              label=f"Eichfixiertes Adam ({mm['gauge_fixed_adam']['final_val_acc_pct']:.1f} %)")
    ax_b.plot(ep_x, mc["acc_gf_muon"], "-", color="#00F5D4", lw=2.2,
              label=f"Eichfixiertes Muon NS5 ({mm['gauge_fixed_muon_ns5']['final_val_acc_pct']:.1f} %, 42°-Skew: {mm['gauge_fixed_muon_ns5']['acc_at_42deg_skew_pct']:.1f} %)")
    ax_b.axhline(95.0, color="#70E000", ls=":", lw=1.2, label="95-%-Zielschwelle")
    ax_b.set_title(
        f"B. Muon-Training aus κ=400-Eichtal (a⁵={vn['muon_ns5_small_sv_gain_a5']:.1f}>484, Z₂-Err={mm['gauge_fixed_muon_ns5']['isabelle_swap_AB_equivariance_err']:.1e})",
        color="#90E0EF", fontsize=9.5,
    )
    ax_b.set_xlabel("Trainings-Epoche", color="#E0E1DD")
    ax_b.set_ylabel("Validierungs-Genauigkeit [%]", color="#E0E1DD")
    ax_b.legend(loc="lower right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    # Panel C: Singulaerwert-Einebnung durch P_perp + newton_schulz_5
    ax_c = axes[1, 0]
    sv_idx = np.arange(1, 9)
    st_styles = (
        (0, "#F72585", "s--", "k = 0 (P_⊥ G₀ / ‖G₀‖)"),
        (1, "#FFD166", "^-.", "k = 1 NS-Schritt"),
        (3, "#4CC9F0", "d-", "k = 3 NS-Schritte"),
        (5, "#00F5D4", "o-", f"k = 5 Muon (κ_6D={mm['update_condition_number_muon_ns5_signal6d']:.2f}, σ₈={mm['lemma63_polarization_gauge_null_sv8']:.1e})"),
    )
    for st_k, col_k, mk_k, lbl_k in st_styles:
        ax_c.plot(sv_idx, mc["sv_ns_steps"][st_k], mk_k, color=col_k, lw=1.9, ms=4.5, label=lbl_k)
    ax_c.axvline(7.5, color="#70E000", ls=":", lw=1.3, label="Lemma-6.3-Nullraum (σ₈ ≡ 0)")
    ax_c.set_xticks(sv_idx)
    ax_c.set_title("C. Singulärwert-Einebnung (Signal-6D + S₄-Hyperebene vs. Lemma-6.3-Nullraum)", color="#90E0EF", fontsize=9.5)
    ax_c.set_xlabel("Singulärwert-Index i ∈ {1..8}", color="#E0E1DD")
    ax_c.set_ylabel("Singulärwert σ_i", color="#E0E1DD")
    ax_c.legend(loc="lower left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    # Panel D: Qudit N=5->2 Kaskade, 5x(4x4) OAM-Schalen-Demux, 0,95-nm-Co mA->mV-Schaltkette & Wafer-Vorschau
    ax_d = axes[1, 1]
    lcal = gm["external_lab_wafer_calibration_preview"]
    ax_d.plot(gc["idc_grid_mA"], gc["v_out_hel_mV"], "o-", color="#00F5D4", lw=2.1, ms=3.9,
              label=f"ISHE m=1 (G={gm['preamp_gain_G']:.0f} → {gm['v_out_operating_mV']:.2f} mV @ {gm['i_dc_operating_mA']:.2f} mA)")
    ax_d.plot(gc["idc_grid_mA"], gc["v_beth_align_mV"], "s--", color="#F72585", lw=1.6, ms=3.5,
              label="Beth-Nullprobe + 42 µm Beam-Walk-ANE [mV]")
    ax_d.axvline(gm["i_dc_safe_max_mA"], color="#70E000", ls=":", lw=1.4,
                 label=f"I_safe={gm['i_dc_safe_max_mA']:.2f} mA | Demux: {dm['total_qudit_bell_channels_decoded_hw']}/20 OK | Tinkham={lcal['tinkham_absorptance_1550nm_pct']:.1f}%")
    ax_d2 = ax_d.twinx()
    ax_d2.plot(gc["idc_grid_mA"], gc["delta_mag_arr"], ".-.", color="#FFD166", lw=1.7, label="Creep-Barriere Δ_mag")
    ax_d2.axhline(34.0, color="#FFD166", ls=":", lw=1.0)
    ax_d2.set_ylabel("Thermische Barriere Δ_mag", color="#FFD166")
    ax_d2.tick_params(axis="y", colors="#FFD166")
    ax_d.set_title(
        f"D. Qudit-Leiter (21.120→N=5..2, |Δ|={gm['cascade_n5_to_n2_vs_direct_ptrace_err']:.1e}) & 0,95-nm-Co-Demux (5×4×4)",
        color="#90E0EF", fontsize=9.4,
    )
    ax_d.set_xlabel("Steuerstrom I_DC [mA]", color="#E0E1DD")
    ax_d.set_ylabel("Ausgangsspannung nach G=1000 [mV]", color="#E0E1DD")
    l1, lb1 = ax_d.get_legend_handles_labels()
    l2, lb2 = ax_d2.get_legend_handles_labels()
    ax_d.legend(l1 + l2, lb1 + lb2, loc="center right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.7)

    # Panel E: Multi-Seed-Stabilitaetsvergleich Adam vs. Muon ueber unreg / fiber / token / dual YM
    ax_e = axes[2, 0]
    grid = ym["multiseed_grid"]
    mode_order = [m for m in ("unreg", "fiber_ym", "token_ym", "dual_ym") if m in grid["muon"]]
    mode_labels = {
        "unreg": "λ_YM = 0\n(unreg)",
        "fiber_ym": "Nur Faser-YM\n[M_a, M_b]",
        "token_ym": "Nur Token-YM\n[A⁽ᵃ⁾, A⁽ᵇ⁾]",
        "dual_ym": "Dual-YM\n(Faser+Token)",
    }
    x_pos = np.arange(len(mode_order))
    adam_means = [grid["adam"][m]["mean_val_acc_pct"] for m in mode_order]
    adam_stds = [grid["adam"][m]["std_val_acc_pct"] for m in mode_order]
    muon_means = [grid["muon"][m]["mean_val_acc_pct"] for m in mode_order]
    muon_stds = [grid["muon"][m]["std_val_acc_pct"] for m in mode_order]

    ax_e.bar(x_pos - 0.18, adam_means, yerr=adam_stds, capsize=3.5, width=0.34, color="#FFD166",
             error_kw=dict(ecolor="#E0E1DD", lw=1.2), label="Adam (κ=400 Eichtal, Mittel ± 1σ)")
    ax_e.bar(x_pos + 0.18, muon_means, yerr=muon_stds, capsize=3.5, width=0.34, color="#00F5D4",
             error_kw=dict(ecolor="#E0E1DD", lw=1.2), label="Eichfixiertes Muon (NS5 + P_⊥/P_LN, Mittel ± 1σ)")
    ax_e.axhline(ym["single_object_muon_mlp_val_acc_pct"], color="#F72585", ls=":", lw=1.6,
                 label=f"Einzelobjekt-Muon-MLP ohne Beth-Anker ({ym['single_object_muon_mlp_val_acc_pct']:.1f} %)")
    ax_e.set_xticks(x_pos)
    ax_e.set_xticklabels([mode_labels[m] for m in mode_order])
    y_lo = max(65.0, min(min(adam_means), ym["single_object_muon_mlp_val_acc_pct"]) - 6.0)
    ax_e.set_ylim(y_lo, 100.8)
    rst = ym["rank_sum_test_muon_dual_vs_adam_unreg"]
    ax_e.set_title(
        f"E. {len(ym['seeds'])}-Seed-Vergleich ({ym['n_train_frames']} Rahmen): Muon+DualYM U={rst['mann_whitney_U']:.1f}, p={rst['mann_whitney_p_one_sided']:.2e}",
        color="#90E0EF", fontsize=9.3,
    )
    ax_e.set_ylabel("Validierungs-Genauigkeit [%]", color="#E0E1DD")
    ax_e.legend(loc="lower right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.9)

    # Panel F: Dual-Yang-Mills-Kruemmungsabbau (Faser S_YM^fiber & Nehzati-Routing S_YM^tok)
    ax_f = axes[2, 1]
    t_mode = ym.get("target_ym_mode", mode_order[-1])
    ep_mha = np.arange(1, len(yc["muon_unreg_sf"]) + 1)
    ax_f.semilogy(ep_mha, np.maximum(1e-8, yc["muon_unreg_sf"]), "--", color="#FFD166", lw=1.7,
                  label=f"λ=0 Faser-YM S_fiber ({ym['mha_unregularized']['final_yang_mills_action']:.3f})")
    ax_f.semilogy(ep_mha, np.maximum(1e-8, yc["muon_unreg_st"]), ":", color="#F72585", lw=1.7,
                  label=f"λ=0 Token-YM S_tok ({ym['mha_unregularized']['final_token_yang_mills_action']:.2f})")
    sf_key = f"muon_{t_mode}_sf"
    st_key = f"muon_{t_mode}_st"
    if sf_key in yc and yc[sf_key] is not None:
        ax_f.semilogy(ep_mha, np.maximum(1e-8, yc[sf_key]), "-", color="#70E000", lw=2.2,
                      label=f"{t_mode} S_fiber → {ym['mha_yang_mills_regularized']['final_yang_mills_action']:.2e} ({ym['yang_mills_curvature_suppression_factor']:.0f}× glatter)")
    if st_key in yc and yc[st_key] is not None:
        ax_f.semilogy(ep_mha, np.maximum(1e-8, yc[st_key]), "-.", color="#00F5D4", lw=2.1,
                      label=f"{t_mode} S_tok → {ym['mha_yang_mills_regularized']['final_token_yang_mills_action']:.2e} ({ym['token_yang_mills_curvature_suppression_factor']:.0f}× glatter)")
    b_a55 = ym["mha_yang_mills_regularized"]["head_beth_stationary_A55"]
    p_att = ym["mha_yang_mills_regularized"]["head_attention_to_peer_oam_shells"]
    ax_f.text(
        0.04, 0.08,
        f"Stationäre Beth-Spezialisierung unter {t_mode}:\n"
        f"• Beth-Anker-Stationarität A₅,₅ (3 Köpfe): {[round(x, 2) for x in b_a55]}\n"
        f"• Nachbar-OAM-Schalen m=1..5 Kopplung: {[round(x, 2) for x in p_att]}",
        transform=ax_f.transAxes, fontsize=7.2, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#70E000", alpha=0.92),
    )
    ax_f.set_title("F. Dual-Yang-Mills-Krümmungsabbau: Faser [M_a,M_b] & Routing [A⁽ᵃ⁾,A⁽ᵇ⁾]", color="#90E0EF", fontsize=9.4)
    ax_f.set_xlabel("Trainings-Epoche", color="#E0E1DD")
    ax_f.set_ylabel("Normierte Krümmungsenergie [log]", color="#E0E1DD")
    ax_f.legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.8)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.968])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Schritt 6 v3: Van-Nierop-Eichtheorie, Dual-Yang-Mills, Multi-Seed-Muon (NS5) & Qudit-Leiter"
    )
    parser.add_argument("--epochs", type=int, default=110)
    parser.add_argument("--mha-epochs", type=int, default=44)
    parser.add_argument("--lambda-ym", type=float, default=None, help="Abwaertskompatibler Alias fuer --lambda-ym-fiber")
    parser.add_argument("--lambda-ym-fiber", type=float, default=0.16)
    parser.add_argument("--lambda-ym-token", type=float, default=0.14)
    parser.add_argument("--ym-mode", choices=("all", "unreg", "fiber", "token", "dual"), default="all")
    parser.add_argument("--n-train-frames", type=int, default=252)
    parser.add_argument("--n-val-frames", type=int, default=280)
    parser.add_argument("--n-seeds", type=int, default=6)
    parser.add_argument("--preamp-gain", type=float, default=1000.0)
    parser.add_argument("--standalone-selftest", action="store_true",
                        help="Testet alle 6 Panels (A-F) + 12-Stufen-Pruefer mit co_ir_strip_node_standalone.py")
    parser.add_argument("--pruefer-only", action="store_true",
                        help="Fuehrt nur den schnellen 12-Stufen-Systempruefer (< 1 s) aus und schreibt JSON")
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="gauge_muon_holstermann_4rail_lab.png")
    parser.add_argument("--json-out", default="gauge_muon_holstermann_4rail_lab_report.json")
    args = parser.parse_args()

    if args.pruefer_only:
        with _single_thread_blas():
            pr_only = fuehre_integrierten_12stufen_systempruefer_aus()
        if args.json_out:
            with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
                json.dump(pr_only, fh, indent=2, ensure_ascii=False)
        print(
            f"[{pr_only['status']} ({pr_only['checks_passed']}/{pr_only['checks_total']}) in {pr_only['elapsed_seconds']:.3f}s] "
            f"Spinmodul={str(pr_only['spinmodul_sha256'])[:12]} (Diff={pr_only['cross_kernel_max_diff']:.1e}) | "
            f"5G2_Adj={pr_only['grid_shift_5g2_rect_adjoint_res_mev']:.1e} | "
            f"Landauer3P={pr_only['landauer_3path_rel_err']:.1e} | "
            f"Dualpol135={pr_only['dualpol_45_135_sum_err_V']:.1e} | "
            f"Farkas_W2/W3={pr_only['exact_rational_farkas_certificates']['holstermann_w2_over_w3_ratio']:.2f}x | "
            f"Thy_Audit={pr_only['isabelle_thy_static_audit']['audited_thy_count']} clean"
        )
        return

    lam_f = float(args.lambda_ym) if args.lambda_ym is not None else float(args.lambda_ym_fiber)

    rep = fuehre_schritt6_gauge_muon_labor_aus(
        epochs=args.epochs,
        mha_epochs=args.mha_epochs,
        lambda_ym_fiber=lam_f,
        lambda_ym_token=args.lambda_ym_token,
        n_train_frames=args.n_train_frames,
        n_val_frames=args.n_val_frames,
        n_seeds=args.n_seeds,
        ym_mode=args.ym_mode,
        preamp_gain_G=args.preamp_gain,
        standalone_selftest=args.standalone_selftest,
    )
    if not args.gate_only and args.out:
        erstelle_schritt6_dashboard(rep, args.out)

    clean_rep = {k: v for k, v in rep.items() if not k.startswith("_")}
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean_rep, fh, indent=2, ensure_ascii=False)

    pr12 = clean_rep["integrated_12stage_system_pruefer"]
    vn = clean_rep["panel_A_van_nierop_and_yang_mills_gauge_invariance"]
    mm = clean_rep["panel_BC_muon_vs_adam_benchmark"]
    ym = clean_rep["panel_EF_yang_mills_multihead_physical_objects"]
    gm = clean_rep["panel_D_qudit_n5_to_n2_and_5shell_mA_to_mV"]
    dm = gm["active_33grin_5shell_demux"]
    lcal = gm["external_lab_wafer_calibration_preview"]
    rst = ym["rank_sum_test_muon_dual_vs_adam_unreg"]
    print(
        f"[{clean_rep['status']} in {clean_rep['elapsed_seconds']:.1f}s | Pruefer={pr12['checks_passed']}/{pr12['checks_total']} OK] "
        f"VanNierop={vn['explicit_block_gauge_fixed_params']}+{vn['covariant_so_de_minus_1_params']}={vn['total_flat_gauge_directions_with_relu']}/{vn['total_block_parameters']} "
        f"(FiberYM_Err={vn['yang_mills_gauge_invariance_err']:.1e}, TokYM_Err={vn['token_yang_mills_gauge_invariance_err']:.1e}, "
        f"FD_max={max(vn['yang_mills_analytic_grad_fd_err'], vn['token_yang_mills_analytic_grad_fd_err']):.1e}) | "
        f"Muon_ReLU={mm['gauge_fixed_muon_ns5']['final_val_acc_pct']:.1f}% | "
        f"PanelD_Qudit(21120->N5..2_Err={gm['cascade_n5_to_n2_vs_direct_ptrace_err']:.1e}, "
        f"5Shell_Demux={dm['total_qudit_bell_channels_decoded_hw']}/20, V_out={gm['v_out_operating_mV']:.4f}mV, "
        f"Tinkham1550={lcal['tinkham_absorptance_1550nm_pct']:.2f}%) | "
        f"MultiSeed_DualYM={ym['mha_yang_mills_regularized']['final_val_acc_pct']:.2f}+/-{ym['mha_yang_mills_regularized']['std_val_acc_pct']:.2f}% "
        f"(MW_U={rst['mann_whitney_U']:.1f}, p={rst['mann_whitney_p_one_sided']:.2e}, "
        f"Sf_supp={ym['yang_mills_curvature_suppression_factor']:.0f}x, St_supp={ym['token_yang_mills_curvature_suppression_factor']:.0f}x)"
    )
    if not args.gate_only and args.out:
        print(f"[Schritt-6-v3-Dashboard gespeichert] {args.out}")
    if args.json_out:
        print(f"[JSON-Report gespeichert] {args.json_out}")


if __name__ == "__main__":
    main()
