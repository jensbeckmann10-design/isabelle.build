#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
EIGENSTAENDIGES FORSCHUNGSLABOR (SCHRITT 6 v2) — TRANSFORMER-EICHSYMMETRIE
(VAN NIEROP), YANG-MILLS-KRUEMMUNGSREGULARISIERUNG, MUON (NS5) & QUDIT-LEITER
Datei: gauge_muon_holstermann_4rail_lab.py

Arbeitet strikt lesend (7-fach SHA-256-ueberwacht) auf Spinmodul.py, Planck.py,
Grin_Faser_Slot_Gate.py, co_ir_strip_node.py, holstermann_4rail_arithmetic.py,
tensor_mbob_4rail_analyzer.py und superdence_fock_holstermann_ml.py.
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
    basis = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    for d in (basis, os.getcwd(), os.path.dirname(basis)):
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
# 1. KELLER JORDANS MUON-POLYNOM (`newtonschulz5`) & VAN-NIEROP-EICHFIXIERUNG
# =============================================================================
NS5_COEFFS = (3.4445, -4.7750, 2.0315)

# Exakter 1D-Eich-Nullvektor aus Holstermanns Lemma-6.3-Polarisationsidentitaet:
#   sigma_h(S1 + S2) - sigma_h(S1 - S2) - 4 * (S1 * S2) == 0
V_NULL_LEMMA63 = np.array([0.0, 0.0, 0.0, 0.0, 1.0, -1.0, -4.0, 0.0], dtype=float)
P_PERP_LEMMA63 = np.eye(8, dtype=float) - np.outer(V_NULL_LEMMA63, V_NULL_LEMMA63) / float(
    np.dot(V_NULL_LEMMA63, V_NULL_LEMMA63)
)


def newton_schulz_5(G: np.ndarray, steps: int = 5, eps: float = 1e-7) -> np.ndarray:
    """
    Keller Jordans 5-stufige Newton-Schulz-Orthogonalisierung aus Muon:
      X_{k+1} = a X_k + b (X_k X_k^T) X_k + c (X_k X_k^T)^2 X_k
    """
    X = np.asarray(G, dtype=float).copy()
    transposed = False
    if X.shape[0] > X.shape[1]:
        X = X.T
        transposed = True

    frob = float(np.linalg.norm(X))
    if frob <= eps:
        return np.zeros_like(G, dtype=float)
    X /= (frob + eps)

    a, b, c = NS5_COEFFS
    for _ in range(int(steps)):
        A = X @ X.T
        B = b * A + c * (A @ A)
        X = a * X + B @ X

    return X.T if transposed else X


def baue_so_de_minus_1_eichmatrix(d_e: int, rng: np.random.Generator) -> np.ndarray:
    """Gruppenelement g in SO(d_e - 1) subset SO(d_e) mit g @ 1 == 1 (van Nierop Abschn. 4)."""
    ones = np.ones((d_e, 1), dtype=float) / math.sqrt(float(d_e))
    raw = np.hstack([ones, rng.normal(size=(d_e, d_e - 1))])
    Q_basis, _ = np.linalg.qr(raw)
    if np.dot(Q_basis[:, 0], ones[:, 0]) < 0.0:
        Q_basis[:, 0] = -Q_basis[:, 0]
    U_perp = Q_basis[:, 1:]

    R_sub, _ = np.linalg.qr(rng.normal(size=(d_e - 1, d_e - 1)))
    if np.linalg.det(R_sub) < 0.0:
        R_sub[:, 0] = -R_sub[:, 0]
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


def eval_van_nierop_transformer_block(E0: np.ndarray, params: dict) -> dict:
    """Mehrkoepfiger Transformer-Block nach Leo van Nierop (arXiv:2412.14543, Gl. 1-5)."""
    E0_bar = strict_layernorm_cols(E0)
    n_h = len(params["Q"])
    d_h = params["Q"][0].shape[0]
    head_outs, att_mats = [], []

    for a in range(n_h):
        Qa, Ka, Va = params["Q"][a], params["K"][a], params["V"][a]
        scores = ((Qa @ E0_bar).T @ (Ka @ E0_bar)) / math.sqrt(float(d_h))
        Aa = _softmax_rows(scores)
        att_mats.append(Aa)
        head_outs.append((Va @ E0_bar) @ Aa.T)

    E_hat = np.vstack(head_outs)
    E_tilde = params["L"] @ E_hat + E0
    E_tilde_bar = strict_layernorm_cols(E_tilde)
    E1 = params["W_hat"] @ np.maximum(0.0, params["W"] @ E_tilde_bar) + E_tilde
    logits = params["U_out"] @ strict_layernorm_cols(E1)
    return {"A": att_mats, "E1": E1, "logits": logits}


def berechne_yang_mills_wirkung_und_gradienten(
    L_mat: np.ndarray, V_list: list[np.ndarray], eps: float = 1e-12
) -> tuple[float, np.ndarray, list[np.ndarray], list[float]]:
    """
    Nicht-abelsche Yang-Mills-Kruemmungswirkung ueber n_h Attention-Koepfe:
      - Eichkovarianter Kopf-Transport: M_a = L_a @ V_a in R^{d_e x d_e}
        (invariant unter h_{3,a} in GL(d_h), adjungiert-kovariant M_a -> g_0 M_a g_0^T unter SO(d_e-1))
      - Feldstaerke / Kruemmung zwischen Kopf a und Kopf b:
        F_{ab} = [M_a, M_b] = M_a @ M_b - M_b @ M_a
      - Skalen- & eichinvariante Yang-Mills-Strafe:
        S_YM = (1 / C(n_h, 2)) * Sum_{a < b} ||F_{ab}||_F^2 / (||M_a||_F^2 * ||M_b||_F^2 + eps)
    Liefert (S_YM, dL_mat, dV_list, paarweise_kruemmungen).
    """
    n_h = len(V_list)
    d_h, d_e = V_list[0].shape
    if n_h < 2:
        return 0.0, np.zeros_like(L_mat), [np.zeros_like(v) for v in V_list], []

    L_blocks = [L_mat[:, a * d_h:(a + 1) * d_h] for a in range(n_h)]
    M_list = [L_blocks[a] @ V_list[a] for a in range(n_h)]
    M_sq = [float(np.sum(M * M)) for M in M_list]
    dM_list = [np.zeros((d_e, d_e), dtype=float) for _ in range(n_h)]

    num_pairs = (n_h * (n_h - 1)) // 2
    inv_pairs = 1.0 / float(num_pairs)
    s_ym = 0.0
    pair_curvatures = []

    for a in range(n_h):
        Ma, na2 = M_list[a], M_sq[a]
        for b in range(a + 1, n_h):
            Mb, nb2 = M_list[b], M_sq[b]
            Fab = Ma @ Mb - Mb @ Ma
            num = float(np.sum(Fab * Fab))
            den = na2 * nb2 + eps
            s_pair = num / den
            s_ym += inv_pairs * s_pair
            pair_curvatures.append(float(s_pair))

            dM_list[a] += inv_pairs * (
                (2.0 / den) * (Fab @ Mb.T - Mb.T @ Fab)
                - (2.0 * num * nb2 / (den * den)) * Ma
            )
            dM_list[b] += inv_pairs * (
                (2.0 / den) * (Ma.T @ Fab - Fab @ Ma.T)
                - (2.0 * num * na2 / (den * den)) * Mb
            )

    dL_blocks = [dM_list[a] @ V_list[a].T for a in range(n_h)]
    dV_list = [L_blocks[a].T @ dM_list[a] for a in range(n_h)]
    return float(s_ym), np.hstack(dL_blocks), dV_list, pair_curvatures


def pruefe_van_nierop_transformer_eichinvarianz(alu, sf5_mod) -> dict:
    rng = np.random.default_rng(20261224)
    X_seq_rails, _ = sf5_mod._simuliere_fock_verzerrte_4schienen_stichprobe(
        2, skew_max_deg=32.0, noise_sigma=0.03, rng=rng
    )
    E0 = sf5_mod._holstermann_spindioden_feature_map(alu, X_seq_rails).T  # (8, 12)
    d_e, n_c = E0.shape
    n_h, d_h, d_f = 2, 4, 12

    params_orig = {
        "Q": [rng.normal(0.0, 0.5, size=(d_h, d_e)) for _ in range(n_h)],
        "K": [rng.normal(0.0, 0.5, size=(d_h, d_e)) for _ in range(n_h)],
        "V": [rng.normal(0.0, 0.5, size=(d_h, d_e)) for _ in range(n_h)],
        "L": rng.normal(0.0, 0.4, size=(d_e, n_h * d_h)),
        "W": rng.normal(0.0, 0.5, size=(d_f, d_e)),
        "W_hat": rng.normal(0.0, 0.4, size=(d_e, d_f)),
        "U_out": rng.normal(0.0, 0.5, size=(6, d_e)),
    }
    out_orig = eval_van_nierop_transformer_block(E0, params_orig)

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
    out_gauged = eval_van_nierop_transformer_block(E0_gauged, params_gauged)

    att_diff = max(float(np.max(np.abs(out_orig["A"][a] - out_gauged["A"][a]))) for a in range(n_h))
    covariant_E1_diff = float(np.max(np.abs((g0 @ out_orig["E1"]) - out_gauged["E1"])))
    logits_diff = float(np.max(np.abs(out_orig["logits"] - out_gauged["logits"])))
    assert att_diff < 1e-13 and covariant_E1_diff < 1e-13 and logits_diff < 1e-13

    # Pruefe exakte Eichinvarianz der Yang-Mills-Wirkung S_YM gegen naiven L2-Weight-Decay:
    sym_orig, dL_ym0, _, _ = berechne_yang_mills_wirkung_und_gradienten(params_orig["L"], params_orig["V"])
    sym_gauged, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(params_gauged["L"], params_gauged["V"])
    ym_gauge_err = abs(sym_gauged - sym_orig)
    l2_orig = float(np.sum(params_orig["L"] ** 2) + sum(np.sum(v ** 2) for v in params_orig["V"]))
    l2_gauged = float(np.sum(params_gauged["L"] ** 2) + sum(np.sum(v ** 2) for v in params_gauged["V"]))
    naive_l2_gauge_break = abs(l2_gauged - l2_orig)
    assert ym_gauge_err < 1e-13 and naive_l2_gauge_break > 100.0

    # Numerischer Finite-Differenzen-Check des analytischen Yang-Mills-Gradienten:
    eps_fd = 1e-6
    Lp = params_orig["L"].copy(); Lp[1, 3] += eps_fd
    Lm = params_orig["L"].copy(); Lm[1, 3] -= eps_fd
    fd_L13 = (
        berechne_yang_mills_wirkung_und_gradienten(Lp, params_orig["V"])[0]
        - berechne_yang_mills_wirkung_und_gradienten(Lm, params_orig["V"])[0]
    ) / (2.0 * eps_fd)
    ym_grad_fd_err = abs(fd_L13 - float(dL_ym0[1, 3]))
    assert ym_grad_fd_err < 1e-9

    # Kanonische Eichfixierung: Q_a[:, :d_h] = I, V_a[:, :d_h] = I, ||W_{I,:}||_2 = 1 (76 explizit + 21 kovariant = 97)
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
    out_fixed = eval_van_nierop_transformer_block(E0_gauged, params_gauge_fixed)
    gauge_fix_err = float(np.max(np.abs(out_fixed["logits"] - out_orig["logits"])))
    sym_fixed, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(params_gauge_fixed["L"], params_gauge_fixed["V"])
    assert gauge_fix_err < 1e-13 and abs(sym_fixed - sym_orig) < 1e-13

    total_block_params = 3 * n_h * (d_h * d_e) + (d_e * n_h * d_h) + 2 * (d_f * d_e)
    so_covariant_dim = ((d_e - 1) * (d_e - 2)) // 2
    explicit_block_fixed_dim = 2 * n_h * (d_h ** 2) + d_f
    van_nierop_redundancy = 2 * n_h * (d_h ** 2) + so_covariant_dim
    total_redundancy_with_relu = explicit_block_fixed_dim + so_covariant_dim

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
        "redundancy_pct_of_block": round(100.0 * total_redundancy_with_relu / total_block_params, 2),
        "so_de_minus_1_ones_invariance_err": so_ones_err,
        "attention_matrix_gauge_invariance_err": att_diff,
        "skip_covariant_output_err": covariant_E1_diff,
        "end_to_end_logits_gauge_invariance_err": logits_diff,
        "canonical_gauge_fixing_functional_err": gauge_fix_err,
        "yang_mills_action_orig": round(sym_orig, 6),
        "yang_mills_gauge_invariance_err": ym_gauge_err,
        "yang_mills_analytic_grad_fd_err": ym_grad_fd_err,
        "naive_l2_gauge_symmetry_break": round(naive_l2_gauge_break, 3),
    }


# =============================================================================
# 2. BENCHMARK: UNGEEICHTES ADAM VS. EICHFIXIERTES ADAM VS. EICHFIXIERTES MUON
# =============================================================================
def _klone_relu_netz(src_net, sf5_mod):
    dst = sf5_mod.SwapEquivariantHolstermannReLUNet(src_net.alu, hidden_width=src_net.hid_dim, seed=1)
    dst.W1 = src_net.W1.copy()
    dst.b1 = src_net.b1.copy()
    dst.W2 = src_net.W2.copy()
    dst.b2 = src_net.b2.copy()
    return dst


def _fixiere_relu_eichung_komplett(net) -> None:
    """
    1. Projiziert den flachen Lemma-6.3-Polarisations-Nullvektor v_null aus W1 heraus.
    2. Balanciert entlang der R_{>0}^H-Skalierungseichung ||[W1[:,h]; b1[h]]||_2 == ||W2[h,:]||_2.
    """
    net.W1 = P_PERP_LEMMA63 @ net.W1
    in_norms = np.sqrt(np.sum(net.W1 ** 2, axis=0) + net.b1 ** 2)
    out_norms = np.sqrt(np.sum(net.W2 ** 2, axis=1))
    for h in range(net.hid_dim):
        if in_norms[h] > 1e-12 and out_norms[h] > 1e-12:
            target = math.sqrt(float(in_norms[h] * out_norms[h]))
            scale = float(in_norms[h]) / target
            net.W1[:, h] /= scale
            net.b1[h] /= scale
            net.W2[h, :] *= scale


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

    base_net = sf5_mod.SwapEquivariantHolstermannReLUNet(alu, hidden_width=12, seed=108)
    base_net.W1 = P_PERP_LEMMA63 @ base_net.W1
    base_net.b1 = rng.normal(0.0, 0.25, size=base_net.hid_dim)
    logits_before_gauge = base_net.forward_logits(X_va)

    gauge_stretch = np.geomspace(0.05, 20.0, base_net.hid_dim)  # Eich-Streckung kappa = 400
    base_net.W1 = base_net.W1 * gauge_stretch[None, :]
    base_net.b1 = base_net.b1 * gauge_stretch
    base_net.W2 = base_net.W2 / gauge_stretch[:, None]
    init_gauge_invariance_err = float(np.max(np.abs(logits_before_gauge - base_net.forward_logits(X_va))))
    assert init_gauge_invariance_err < 1e-12

    probe_null = _klone_relu_netz(base_net, sf5_mod)
    probe_null.W1 = probe_null.W1 + np.outer(V_NULL_LEMMA63, rng.uniform(-2.0, 2.0, size=probe_null.hid_dim))
    lemma63_input_gauge_err = float(np.max(np.abs(probe_null.forward_logits(X_va) - logits_before_gauge)))
    assert lemma63_input_gauge_err < 1e-5

    inv_perm = np.argsort(sf5_mod.Z2_SWAP_PERM)

    def _compute_grads(net_obj, pa, pb, yb):
        bs = float(len(yb))
        z1_a, h1_a, out_a = net_obj._branch_forward(pa)
        z1_b, h1_b, out_b = net_obj._branch_forward(pb)
        logits = 0.5 * (out_a + out_b[:, sf5_mod.Z2_SWAP_PERM])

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
            acc_va.append(float(np.mean(net_run.predict(X_va) == y_va)) * 100.0)

        l_orig = net_run.forward_logits(X_va)
        l_refl = net_run.forward_logits(sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_va))
        eq_err = float(np.max(np.abs(l_refl - l_orig[:, sf5_mod.Z2_SWAP_PERM])))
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
# 2B. MULTI-HEAD-ATTENTION UEBER 6 PHYSIKALISCHE OBJEKTE (5 OAM-SCHALEN + BETH-ANKER)
#     MIT NICHT-ABELSCHER YANG-MILLS-KRUEMMUNGSREGULARISIERUNG & MUON
# =============================================================================
def _simuliere_6objekt_oam_beth_rahmen(
    n_frames: int,
    skew_max_deg: float,
    ane_max: float,
    noise_sigma: float,
    sf5_mod,
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Erzeugt korrelierte 6-Objekt-Optiktisch-Rahmen (n_c = 6 physikalische Objekte):
      - Objekte 0..4: Die 5 gefuehrten GRIN-OAM-Schalen m in {1..5} desselben Laserpulses.
        Alle 5 Schalen teilen denselben unbekannten Sagnac-Phasenskew theta_skew, denselben
        lateralen Beam-Walk-ANE-Versatz (dx1, dx2) und denselben Transmissions-/Fock-Faktor g_frame,
        tragen aber unabhaengige Quantenzustaende y_{p,m} in {0..5}.
      - Objekt 5: Der ko-propagierende Beth-Null-Ankerkanal (ell=+1, s3=-1 -> J_z = 0),
        der keinen chiralen Hub traegt und dadurch (dx1, dx2, g_frame, 1) als Referenzobjekt misst.
    """
    X_pk = np.zeros((int(n_frames), 6, 4), dtype=float)
    y_pk = np.zeros((int(n_frames), 5), dtype=int)
    for p in range(int(n_frames)):
        th_base = math.radians(float(rng.uniform(-skew_max_deg, skew_max_deg)))
        dx1 = float(rng.uniform(-ane_max, ane_max))
        dx2 = float(rng.uniform(-ane_max, ane_max))
        g_frame = float(rng.uniform(0.54, 1.15))

        for m_idx in range(5):
            cls_i = int(rng.integers(0, 6))
            y_pk[p, m_idx] = cls_i
            base = sf5_mod.IDEAL_RAILS_6[cls_i]
            th = th_base + math.radians(1.8 * (m_idx - 2))
            ct, st = math.cos(th), math.sin(th)
            X_pk[p, m_idx, 0] = g_frame * (ct * base[0] - st * base[1]) + dx1 + float(rng.normal(0.0, noise_sigma))
            X_pk[p, m_idx, 1] = g_frame * (st * base[0] + ct * base[1]) + dx2 + float(rng.normal(0.0, noise_sigma))
            X_pk[p, m_idx, 2] = g_frame * base[2] * math.cos(0.85 * th) + float(rng.normal(0.0, noise_sigma))
            X_pk[p, m_idx, 3] = 1.0 + float(rng.normal(0.0, 0.25 * noise_sigma))

        X_pk[p, 5, 0] = dx1 + float(rng.normal(0.0, 0.35 * noise_sigma))
        X_pk[p, 5, 1] = dx2 + float(rng.normal(0.0, 0.35 * noise_sigma))
        X_pk[p, 5, 2] = g_frame + float(rng.normal(0.0, 0.35 * noise_sigma))
        X_pk[p, 5, 3] = 1.0 + float(rng.normal(0.0, 0.25 * noise_sigma))

    return X_pk, y_pk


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


def _mha_van_nierop_batched_fwd(E0: np.ndarray, P_pos: np.ndarray, params: dict):
    Ep = E0 + P_pos[None, :, :]
    E0_bar, ln0_c = _layernorm_batched_fwd(Ep)
    n_h = len(params["Q"])
    d_h = params["Q"][0].shape[0]
    scale = 1.0 / math.sqrt(float(d_h))

    q_list, k_list, v_list, att_list, head_outs = [], [], [], [], []
    for a in range(n_h):
        q = np.einsum("hd,bdn->bhn", params["Q"][a], E0_bar)
        k = np.einsum("hd,bdn->bhn", params["K"][a], E0_bar)
        v = np.einsum("hd,bdn->bhn", params["V"][a], E0_bar)
        scores = np.einsum("bhn,bhm->bnm", q, k) * scale
        ex = np.exp(scores - np.max(scores, axis=-1, keepdims=True))
        Aa = ex / np.sum(ex, axis=-1, keepdims=True)
        q_list.append(q)
        k_list.append(k)
        v_list.append(v)
        att_list.append(Aa)
        head_outs.append(np.einsum("bhm,bnm->bhn", v, Aa))

    E_hat = np.concatenate(head_outs, axis=1)
    E_tilde = np.einsum("dh,bhn->bdn", params["L"], E_hat) + Ep
    E_tilde_bar, ln1_c = _layernorm_batched_fwd(E_tilde)
    Z_ffn = np.einsum("fd,bdn->bfn", params["W"], E_tilde_bar) + params["b_ffn"][None, :, None]
    H_ffn = np.maximum(0.0, Z_ffn)
    E1 = np.einsum("df,bfn->bdn", params["W_hat"], H_ffn) + E_tilde
    E1_bar, ln2_c = _layernorm_batched_fwd(E1)
    logits = np.einsum("cd,bdn->bcn", params["U_out"], E1_bar) + params["b_out"][None, :, None]
    cache = (E0_bar, ln0_c, q_list, k_list, v_list, att_list, E_hat, E_tilde_bar, ln1_c, Z_ffn, H_ffn, E1_bar, ln2_c)
    return logits, att_list, cache


def _mha_van_nierop_batched_bwd(dlogits: np.ndarray, params: dict, cache) -> dict:
    (E0_bar, ln0_c, q_list, k_list, v_list, att_list, E_hat, E_tilde_bar, ln1_c, Z_ffn, H_ffn, E1_bar, ln2_c) = cache
    n_h = len(params["Q"])
    d_h = params["Q"][0].shape[0]
    scale = 1.0 / math.sqrt(float(d_h))

    dU_out = np.einsum("bcn,bdn->cd", dlogits, E1_bar)
    db_out = np.sum(dlogits, axis=(0, 2))
    dE1 = _layernorm_batched_bwd(np.einsum("cd,bcn->bdn", params["U_out"], dlogits), ln2_c)

    dW_hat = np.einsum("bdn,bfn->df", dE1, H_ffn)
    dZ_ffn = np.einsum("df,bdn->bfn", params["W_hat"], dE1) * (Z_ffn > 0.0)
    dW = np.einsum("bfn,bdn->fd", dZ_ffn, E_tilde_bar)
    db_ffn = np.sum(dZ_ffn, axis=(0, 2))
    dE_tilde = dE1 + _layernorm_batched_bwd(np.einsum("fd,bfn->bdn", params["W"], dZ_ffn), ln1_c)

    dL = np.einsum("bdn,bhn->dh", dE_tilde, E_hat)
    dE_hat = np.einsum("dh,bdn->bhn", params["L"], dE_tilde)

    dE0_bar = np.zeros_like(E0_bar)
    dQ_list, dK_list, dV_list = [], [], []
    for a in range(n_h):
        dho = dE_hat[:, a * d_h:(a + 1) * d_h, :]
        dv = np.einsum("bhn,bnm->bhm", dho, att_list[a])
        dAa = np.einsum("bhn,bhm->bnm", dho, v_list[a])
        dscores = att_list[a] * (dAa - np.sum(dAa * att_list[a], axis=-1, keepdims=True)) * scale
        dq = np.einsum("bnm,bhm->bhn", dscores, k_list[a])
        dk = np.einsum("bnm,bhn->bhm", dscores, q_list[a])
        dQ_list.append(np.einsum("bhn,bdn->hd", dq, E0_bar))
        dK_list.append(np.einsum("bhn,bdn->hd", dk, E0_bar))
        dV_list.append(np.einsum("bhn,bdn->hd", dv, E0_bar))
        dE0_bar += (
            np.einsum("hd,bhn->bdn", params["Q"][a], dq)
            + np.einsum("hd,bhn->bdn", params["K"][a], dk)
            + np.einsum("hd,bhn->bdn", params["V"][a], dv)
        )

    dEp = dE_tilde + _layernorm_batched_bwd(dE0_bar, ln0_c)
    return {
        "Q": dQ_list, "K": dK_list, "V": dV_list, "L": dL,
        "W": dW, "b_ffn": db_ffn, "W_hat": dW_hat,
        "U_out": dU_out, "b_out": db_out, "P_pos": np.sum(dEp, axis=0),
    }


def trainiere_yang_mills_multihead_auf_oam_schalen_paketen(
    alu, sf5_mod, epochs: int = 65, lambda_ym: float = 0.14
) -> dict:
    """
    Trainiert einen Z_2-/swap_AB-aequivarianten 3-Kopf-Transformer (n_h=3, d_h=4, d_e=8)
    mit eichfixiertem Muon + Yang-Mills-Kruemmungsstrafe S_YM auf korrelierten 6-Objekt-
    Optiktisch-Rahmen (5 OAM-Schalen m=1..5 + Beth-Null-Beam-Walk-Anker) und vergleicht ihn
    mit unregularisierter Multi-Head-Attention (lambda_YM = 0) sowie einem Einzelpuls-Muon-MLP.
    """
    rng_data = np.random.default_rng(20261226)
    X_tr_pk, y_tr_pk = _simuliere_6objekt_oam_beth_rahmen(
        72, skew_max_deg=44.0, ane_max=0.78, noise_sigma=0.052, sf5_mod=sf5_mod, rng=rng_data
    )
    X_va_pk, y_va_pk = _simuliere_6objekt_oam_beth_rahmen(
        130, skew_max_deg=44.0, ane_max=0.78, noise_sigma=0.052, sf5_mod=sf5_mod, rng=rng_data
    )

    def _to_feat8_seq(X_arr: np.ndarray) -> np.ndarray:
        B_sz, n_tok, _ = X_arr.shape
        phi = sf5_mod._holstermann_spindioden_feature_map(alu, X_arr.reshape(B_sz * n_tok, 4))
        return np.transpose(phi.reshape(B_sz, n_tok, 8), (0, 2, 1))

    def _refl_pk(X_arr: np.ndarray) -> np.ndarray:
        Xr = X_arr.copy()
        Xr[:, :, 0] = -Xr[:, :, 0]
        Xr[:, :, 1] = -Xr[:, :, 1]
        return Xr

    Ea_tr, Eb_tr = _to_feat8_seq(X_tr_pk), _to_feat8_seq(_refl_pk(X_tr_pk))
    Ea_va, Eb_va = _to_feat8_seq(X_va_pk), _to_feat8_seq(_refl_pk(X_va_pk))
    inv_perm = np.argsort(sf5_mod.Z2_SWAP_PERM)

    # 1. Referenz: Einzelobjekt-Muon-MLP (sieht jede OAM-Schale nur isoliert ohne Beth-Anker/Nachbarschalen)
    X_tr_flat, y_tr_flat = X_tr_pk[:, :5, :].reshape(-1, 4), y_tr_pk.reshape(-1)
    X_va_flat, y_va_flat = X_va_pk[:, :5, :].reshape(-1, 4), y_va_pk.reshape(-1)
    mlp_single = sf5_mod.SwapEquivariantHolstermannReLUNet(alu, hidden_width=12, seed=303)
    mlp_single.W1 = P_PERP_LEMMA63 @ mlp_single.W1
    Phi_fa = sf5_mod._holstermann_spindioden_feature_map(alu, X_tr_flat)
    Phi_fb = sf5_mod._holstermann_spindioden_feature_map(
        alu, sf5_mod.SwapEquivariantHolstermannReLUNet._reflect_rails(X_tr_flat)
    )
    m_w1 = np.zeros_like(mlp_single.W1)
    m_w2 = np.zeros_like(mlp_single.W2)
    mlp_acc_curve = []
    for _ep in range(int(epochs)):
        z1a, h1a, oa = mlp_single._branch_forward(Phi_fa)
        z1b, h1b, ob = mlp_single._branch_forward(Phi_fb)
        lg = 0.5 * (oa + ob[:, sf5_mod.Z2_SWAP_PERM])
        ex = np.exp(lg - np.max(lg, axis=1, keepdims=True))
        pr = ex / np.sum(ex, axis=1, keepdims=True)
        dl = pr.copy()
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
        mlp_acc_curve.append(float(np.mean(mlp_single.predict(X_va_flat) == y_va_flat)) * 100.0)

    # 2. 3-Kopf-Van-Nierop-Transformer (einmal ohne Yang-Mills, einmal mit Yang-Mills-Regularisierung)
    def _run_mha_variant(lam_val: float) -> dict:
        rm = np.random.default_rng(515)
        d_e, n_h, d_h, d_f, n_c = 8, 3, 4, 14, 6
        P_pos = np.zeros((d_e, n_c), dtype=float)
        P_pos[2:, :5] = rm.normal(0.0, 0.12, size=(6, 5))
        P_pos[2:, 5] = np.array([0.0, 0.55, -0.40, -0.40, 0.0, 0.35], dtype=float)
        pr = {
            "Q": [rm.normal(0.0, 0.45, size=(d_h, d_e)) @ P_PERP_LEMMA63 for _ in range(n_h)],
            "K": [rm.normal(0.0, 0.45, size=(d_h, d_e)) @ P_PERP_LEMMA63 for _ in range(n_h)],
            "V": [rm.normal(0.0, 0.45, size=(d_h, d_e)) @ P_PERP_LEMMA63 for _ in range(n_h)],
            "L": rm.normal(0.0, 0.45, size=(d_e, n_h * d_h)),
            "W": rm.normal(0.0, 0.45, size=(d_f, d_e)),
            "b_ffn": np.zeros(d_f, dtype=float),
            "W_hat": rm.normal(0.0, 0.35, size=(d_e, d_f)),
            "U_out": rm.normal(0.0, 0.45, size=(6, d_e)),
            "b_out": np.zeros(6, dtype=float),
        }
        sym_init, _, _, _ = berechne_yang_mills_wirkung_und_gradienten(pr["L"], pr["V"])
        mat_keys = (
            [("L", None), ("W", None), ("W_hat", None), ("U_out", None)]
            + [(k_n, a_i) for k_n in ("Q", "K", "V") for a_i in range(n_h)]
        )
        mom = {
            mk: np.zeros_like(pr[mk[0]] if mk[1] is None else pr[mk[0]][mk[1]])
            for mk in mat_keys
        }
        m_pos = np.zeros_like(P_pos); v_pos = np.zeros_like(P_pos)
        m_bf = np.zeros(d_f); v_bf = np.zeros(d_f)
        m_bo = np.zeros(6); v_bo = np.zeros(6)

        step_t, batch_sz = 0, 36
        acc_hist, sym_hist = [], []
        for ep in range(int(epochs)):
            perm = rm.permutation(len(X_tr_pk))
            for s0 in range(0, len(X_tr_pk), batch_sz):
                bi = perm[s0:s0 + batch_sz]
                B_cur = len(bi)
                step_t += 1

                oa, _, ca = _mha_van_nierop_batched_fwd(Ea_tr[bi], P_pos, pr)
                ob, _, cb = _mha_van_nierop_batched_fwd(Eb_tr[bi], P_pos, pr)
                logits_5 = 0.5 * (oa[:, :, :5] + ob[:, sf5_mod.Z2_SWAP_PERM, :5])
                ex = np.exp(logits_5 - np.max(logits_5, axis=1, keepdims=True))
                probs = ex / np.sum(ex, axis=1, keepdims=True)

                dl5 = probs.copy()
                bg, mg = np.meshgrid(np.arange(B_cur), np.arange(5), indexing="ij")
                dl5[bg, y_tr_pk[bi], mg] -= 1.0
                dl5 /= float(B_cur * 5)

                da = np.zeros_like(oa); da[:, :, :5] = 0.5 * dl5
                db = np.zeros_like(ob); db[:, :, :5] = 0.5 * dl5[:, inv_perm, :]
                ga = _mha_van_nierop_batched_bwd(da, pr, ca)
                gb = _mha_van_nierop_batched_bwd(db, pr, cb)
                _, dL_ym, dV_ym, _ = berechne_yang_mills_wirkung_und_gradienten(pr["L"], pr["V"])

                lr_m = 0.052 if ep < int(0.68 * epochs) else 0.024
                for kn, hi in mat_keys:
                    pa = pr[kn] if hi is None else pr[kn][hi]
                    g_mat = (ga[kn] + gb[kn]) if hi is None else (ga[kn][hi] + gb[kn][hi])
                    if kn == "L" and lam_val > 0.0:
                        g_mat = g_mat + lam_val * dL_ym
                    elif kn == "V" and lam_val > 0.0:
                        g_mat = g_mat + lam_val * dV_ym[hi]
                    if hi is not None:
                        g_mat = g_mat @ P_PERP_LEMMA63
                    mom[(kn, hi)] = 0.90 * mom[(kn, hi)] + g_mat
                    upd = newton_schulz_5(g_mat + 0.90 * mom[(kn, hi)], steps=5)
                    if hi is not None:
                        upd = upd @ P_PERP_LEMMA63
                    pa -= lr_m * math.sqrt(max(1.0, pa.shape[0] / pa.shape[1])) * upd

                if step_t % 2 == 0:
                    wn = np.linalg.norm(pr["W"], axis=1, keepdims=True)
                    whn = np.linalg.norm(pr["W_hat"], axis=0, keepdims=True).T
                    ok = (wn[:, 0] > 1e-12) & (whn[:, 0] > 1e-12)
                    sc_f = wn[ok, 0] / np.sqrt(wn[ok, 0] * whn[ok, 0])
                    pr["W"][ok] /= sc_f[:, None]
                    pr["b_ffn"][ok] /= sc_f
                    pr["W_hat"][:, ok] *= sc_f[None, :]

                gp = ga["P_pos"] + gb["P_pos"]
                m_pos = 0.9 * m_pos + 0.1 * gp; v_pos = 0.999 * v_pos + 0.001 * (gp ** 2)
                P_pos -= 0.015 * (m_pos / (1.0 - 0.9 ** step_t)) / (np.sqrt(v_pos / (1.0 - 0.999 ** step_t)) + 1e-8)

                gf = ga["b_ffn"] + gb["b_ffn"]
                m_bf = 0.9 * m_bf + 0.1 * gf; v_bf = 0.999 * v_bf + 0.001 * (gf ** 2)
                pr["b_ffn"] -= 0.015 * (m_bf / (1.0 - 0.9 ** step_t)) / (np.sqrt(v_bf / (1.0 - 0.999 ** step_t)) + 1e-8)

                go = ga["b_out"] + gb["b_out"]
                m_bo = 0.9 * m_bo + 0.1 * go; v_bo = 0.999 * v_bo + 0.001 * (go ** 2)
                pr["b_out"] -= 0.015 * (m_bo / (1.0 - 0.9 ** step_t)) / (np.sqrt(v_bo / (1.0 - 0.999 ** step_t)) + 1e-8)

            oav, att_v, _ = _mha_van_nierop_batched_fwd(Ea_va, P_pos, pr)
            obv, _, _ = _mha_van_nierop_batched_fwd(Eb_va, P_pos, pr)
            lv = 0.5 * (oav[:, :, :5] + obv[:, sf5_mod.Z2_SWAP_PERM, :5])
            acc_hist.append(float(np.mean(np.argmax(lv, axis=1) == y_va_pk)) * 100.0)
            sym_now, _, _, pair_c = berechne_yang_mills_wirkung_und_gradienten(pr["L"], pr["V"])
            sym_hist.append(sym_now)

        # Exakte Z_2-/swap_AB-Aequivarianz des gesamten 3-Kopf-Transformers:
        oar, _, _ = _mha_van_nierop_batched_fwd(Eb_va, P_pos, pr)
        obr, _, _ = _mha_van_nierop_batched_fwd(Ea_va, P_pos, pr)
        lv_refl = 0.5 * (oar[:, :, :5] + obr[:, sf5_mod.Z2_SWAP_PERM, :5])
        eq_err = float(np.max(np.abs(lv_refl - lv[:, sf5_mod.Z2_SWAP_PERM, :])))
        assert eq_err < 1e-13

        beth_att = [round(float(np.mean(att_v[a][:, :5, 5])), 4) for a in range(n_h)]
        peer_att = [
            round(float(np.mean(np.sum(att_v[a][:, :5, :5], axis=-1) - np.diagonal(att_v[a][:, :5, :5], axis1=1, axis2=2))), 4)
            for a in range(n_h)
        ]
        self_att = [round(float(np.mean(np.diagonal(att_v[a][:, :5, :5], axis1=1, axis2=2))), 4) for a in range(n_h)]
        return {
            "lambda_ym": float(lam_val),
            "initial_yang_mills_action": round(sym_init, 6),
            "final_yang_mills_action": round(sym_hist[-1], 6),
            "pairwise_head_curvatures_F12_F13_F23": [round(c, 6) for c in pair_c],
            "final_val_acc_pct": round(acc_hist[-1], 2),
            "z2_swap_AB_equivariance_err": eq_err,
            "head_attention_to_beth_anchor": beth_att,
            "head_attention_to_peer_oam_shells": peer_att,
            "head_self_attention": self_att,
            "acc_curve": np.array(acc_hist, dtype=float),
            "sym_curve": np.array(sym_hist, dtype=float),
        }

    res_unreg = _run_mha_variant(0.0)
    res_ym = _run_mha_variant(float(lambda_ym))

    mlp_final_acc = round(mlp_acc_curve[-1], 2)
    curvature_suppression_factor = res_unreg["final_yang_mills_action"] / max(1e-12, res_ym["final_yang_mills_action"])
    assert res_ym["final_val_acc_pct"] > mlp_final_acc + 4.0
    assert curvature_suppression_factor > 100.0

    return {
        "n_heads": 3,
        "d_head": 4,
        "n_physical_objects_per_frame": 6,
        "objects_schema": "5_GRIN_OAM_shells_m1_to_m5_plus_Beth_null_beamwalk_anchor",
        "lambda_ym": float(lambda_ym),
        "single_object_muon_mlp_val_acc_pct": mlp_final_acc,
        "mha_unregularized": {k: v for k, v in res_unreg.items() if not k.endswith("_curve")},
        "mha_yang_mills_regularized": {k: v for k, v in res_ym.items() if not k.endswith("_curve")},
        "yang_mills_curvature_suppression_factor": round(curvature_suppression_factor, 1),
        "_curves": {
            "mlp_acc": np.array(mlp_acc_curve, dtype=float),
            "mha_unreg_acc": res_unreg["acc_curve"],
            "mha_ym_acc": res_ym["acc_curve"],
            "sym_unreg": res_unreg["sym_curve"],
            "sym_ym": res_ym["sym_curve"],
        },
    }


# =============================================================================
# 3. QUDIT-INTERPRETER-KASKADE (21.120 -> N=5..2), AKTIVER 33-GRIN-5x(4x4)-DEMUX
#    & 0.95 nm Co / 4.0 nm Ir mA -> mV SCHALTKETTE
# =============================================================================
class QuditRegisterStageInterpreter:
    """
    Python-Gegenstueck zum Isabelle-Locale `gf_sd_register_stage` / `tm4_corder_stage`
    (Vertex_Slot_Grin_Faser.thy & Vertex_Slot_Tensor_Mbob_Four_Rail.thy), verallgemeinert
    auf beliebige Qudit-Zuschauerdimensionen S >= 1 mit D = 4 * S.
    """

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

    def ptrace_from_state_vec(self, psi_flat: np.ndarray) -> np.ndarray:
        """Gram-Partialspur rho_4[r, c] = Sum_{s=0..S-1} psi[cp(r,s)] * conj(psi[cp(c,s)])."""
        F_4xS = np.asarray(psi_flat, dtype=complex).reshape(self.D)[self._cp_lut]
        return F_4xS @ F_4xS.conj().T

    def ptrace_to4(self, rho_D: np.ndarray) -> np.ndarray:
        """Dichtematrix-Reduktion ptrace_to4(RD)[r, c] = Sum_{s=0..S-1} RD[cp(r,s), cp(c,s)]."""
        out = np.zeros((4, 4), dtype=complex)
        for r in range(4):
            ir = self._cp_lut[r]
            for c in range(4):
                ic = self._cp_lut[c]
                out[r, c] = np.sum(rho_D[ir, ic])
        return out

    def expect_lifted_AB(self, rho_or_psi: np.ndarray, op4: np.ndarray) -> float:
        """Berechnet Tr(RD * lift_AB(op4)) direkt auf Stufe D ohne vorherige 4x4-Reduktion."""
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
    """Erzeugt einen exakten Locale-Interpreter fuer beliebige gemischte Qubit-/Qudit-Tensoren."""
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
    """1:1 die vier bewiesenen Isabelle-Interpreter aus Vertex_Slot_Grin_Faser.thy."""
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
    """
    Rechnet explizit die Stufen-Reduktionen N=5 (32x32) -> N=4 (16x16) -> N=3 (8x8) -> N=2 (4x4)
    statt eines blinden Direktsprungs auf 4x4.
    """
    st5, st4, st3 = stages["N5"], stages["N4"], stages["N3"]

    # N=5 (32x32) -> N=4 (16x16): Spur ueber Mittelbit b1 = (s5 // 2) % 2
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

    # N=4 (16x16) -> N=3 (8x8): Spur ueber Mediumbit b2 = s4 // 2 + Registerordnung sd_0_2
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

    # N=3 (8x8) -> N=2 (4x4): Spur ueber Poincare-/CPT-Zuschauerbit s3
    rho4 = np.zeros((4, 4), dtype=complex)
    for r_i in range(4):
        for r_j in range(4):
            for s3_b in (0, 1):
                rho4[r_i, r_j] += rho8[st3.cp_fn(r_i, s3_b), st3.cp_fn(r_j, s3_b)]

    return {"rho32": rho32, "rho16": rho16, "rho8": rho8, "rho4": rho4}


def interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen(
    alu_095, gf_mod, tm4_mod, net_muon, gamma_env: float = 0.76, seebeck_extra_uV: float = 65.0
) -> dict:
    """
    Aktiver Qudit-Sektor-Interpreter: Zerlegt den 33-Zustands-GRIN-Raum
    (ell in {-5..+5} x s3 in {-1, 0, +1}) ohne OAM-Doppelzaehlung in
      - 5 aktive 4x4-(N=2)-Spin-Bahn-Bell-Schalen m = |ell| in {1..5} (20 Zustaende),
      - 10 linear polarisierte OAM-Zustaende |+-m, 0>,
      - 3 Gauss-Kernzustaende |0, s3>  (Summe = 33)
    und misst alle 5 x 4 = 20 Superdense-Qudit-Bell-Kanaele bei ihrem realen
    OAM-Drehimpuls ell = +-m (alpha_NEGF = 5.0 * (m + 1) / 2) auf dem 0.95-nm-Co-Bus.
    """
    cfg_grin = dict(gf_mod.DEFAULT_GRIN_CFG)
    wp_grin = gf_mod.berechne_grin_wellenleiter_parameter(cfg_grin)
    z_dualpol = wp_grin["l_dualpol_m"]  # 14.90 cm

    gates_dict = getattr(tm4_mod, "ALICE_SUPERDENCE_GATES", getattr(tm4_mod, "ALICE_SUPERDENSE_GATES", None))
    bus = alu_095.bus
    M_tomo = alu_095.csn.M_4RAILS_TOMO
    W_mz_align = np.diag([float(st.m_z) for st in bus.strips])

    shell_raw_w = {m: math.exp(-0.18 * (m - 1)) for m in range(1, 6)}
    lin_raw_w = 0.12
    gauss0_raw_w = 0.08
    norm_total = sum(shell_raw_w.values()) + lin_raw_w + gauss0_raw_w
    shell_weights = {m: shell_raw_w[m] / norm_total for m in range(1, 6)}
    qudit_amp_boost = 4.5

    th_skew = math.radians(34.0)
    c_sk, s_sk = math.cos(th_skew), math.sin(th_skew)

    ket00 = np.array([1.0, 0.0, 0.0, 0.0], dtype=complex)
    W_so_4 = np.array([[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], dtype=complex)

    shell_reports = {}
    total_hw_hits = 0
    total_muon_hits = 0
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

    assert total_hw_hits == 20 and total_muon_hits == 20 and max_grin_disp_err < 1e-13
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

    # 3A. Nicht-redundanter 10-Register-Qudit-Tensor (ohne 11x33-OAM-Doppelzaehlung):
    #     (q0=2, Bob=2, Fock=5, q3=2, q4=2, OAM=11, q6=2, q7=2, SAM=3, Alice=2) -> dim = 21.120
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
    max_cascade_ptrace_err = 0.0
    max_ladder_wso_err = 0.0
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

    # 3B. Aktiver 33-GRIN-Qudit-Demultiplexer ueber alle 5 gefuehrten OAM-Schalen m = 1..5 (20 Bell-Kanaele)
    qudit_demux_rep = interpretiere_33grin_qudit_als_5x4x4_oam_bell_schalen(
        alu_095, gf_mod, tm4_mod, net_muon, gamma_env=0.76, seebeck_extra_uV=65.0
    )

    # 3C. 0.95 nm Co / 4.0 nm Ir Steuerstrom-Kennlinie (mA rein -> G = 1000 -> mV raus)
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
        "_curves": {
            "idc_grid_mA": np.asarray(idc_grid_mA, dtype=float),
            "v_out_hel_mV": np.asarray(v_out_hel_mV, dtype=float),
            "v_beth_align_mV": np.asarray(v_beth_align_mV, dtype=float),
            "delta_mag_arr": np.asarray(delta_mag_arr, dtype=float),
        },
    }


# =============================================================================
# 4. GESAMTLAUF (7-FACH SHA-256-UEBERWACHT) & 6-PANEL-DASHBOARD (A-F)
# =============================================================================
def fuehre_schritt6_gauge_muon_labor_aus(
    epochs: int = 110, mha_epochs: int = 65, lambda_ym: float = 0.14, preamp_gain_G: float = 1000.0
) -> dict:
    modul_specs = (
        ("Spinmodul", ("Spinmodul.py",)),
        ("Planck", ("Planck.py",)),
        ("Grin_Faser_Slot_Gate", ("Grin_Faser_Slot_Gate.py",)),
        ("co_ir_strip_node", ("co_ir_strip_node.py", "co_ir_strip_node_standalone.py")),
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

    csn_mod = loaded["co_ir_strip_node"]
    gf_mod = loaded["Grin_Faser_Slot_Gate"]
    h4_mod = loaded["holstermann_4rail_arithmetic"]
    tm4_mod = loaded["tensor_mbob_4rail_analyzer"]
    sf5_mod = loaded["superdence_fock_holstermann_ml"]

    cfg_base = dict(csn_mod.DEFAULT_STRIP_CFG)
    alu_base, _, _ = h4_mod.baue_standard_4schienen_rechenbank(cfg_base)

    vn_rep = pruefe_van_nierop_transformer_eichinvarianz(alu_base, sf5_mod)
    net_muon, muon_rep = vergleiche_adam_vs_eichfixiert_muon_auf_4rail_relu(
        alu_base, sf5_mod, epochs=int(epochs)
    )
    ym_mha_rep = trainiere_yang_mills_multihead_auf_oam_schalen_paketen(
        alu_base, sf5_mod, epochs=int(mha_epochs), lambda_ym=float(lambda_ym)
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
        "status": "SCHRITT_6_V2_YANG_MILLS_GAUGE_MUON_QUDIT_LADDER_OK",
        "sha256_guard_7modules": sha_before,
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

    fig, axes = plt.subplots(3, 2, figsize=(15.0, 14.0), dpi=150)
    fig.patch.set_facecolor("#0B132B")
    fig.suptitle(
        "Schritt 6 v2 (`gauge_muon_holstermann_4rail_lab.py`): Van-Nierop-Eichtheorie, Yang-Mills-Multi-Head-Attention, Muon (NS5) & Qudit-Leiter",
        color="#00F5D4", fontsize=10.5, fontweight="bold", y=0.985,
    )
    for ax in axes.flat:
        ax.set_facecolor("#050A14")
        ax.tick_params(colors="#E0E1DD", labelsize=8.3)
        ax.grid(True, ls=":", alpha=0.65, color="#1C2541")
        for sp_e in ax.spines.values():
            sp_e.set_color("#2B3A67")

    # Panel A: Van-Nierop-Eichredundanz & Yang-Mills-Eichinvarianz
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
    ax_a.set_ylim(0, tot_p * 1.24)
    for b_rect, val in zip(bars_a, vals_a):
        ax_a.text(
            b_rect.get_x() + 0.5 * b_rect.get_width(), val + 10,
            f"{val}", ha="center", va="bottom", color="#E0E1DD", fontsize=8.2, fontweight="bold",
        )
    ax_a.text(
        0.34, 0.54,
        f"• Flach: {red_fix} fix + {vn['covariant_so_de_minus_1_params']} SO(7) = {red_tot}/{tot_p}\n"
        f"• Gauge-Fix |ΔLogits| : {vn['canonical_gauge_fixing_functional_err']:.2e}\n"
        f"• Yang-Mills |ΔS_YM|  : {vn['yang_mills_gauge_invariance_err']:.2e} (exakt!)\n"
        f"• Naives L₂ bricht Eichung: ΔL₂ = +{vn['naive_l2_gauge_symmetry_break']:.1f}",
        transform=ax_a.transAxes, fontsize=7.4, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#00F5D4", alpha=0.92),
    )
    ax_a.set_title("A. Van-Nierop-Eichgruppe & exakte Eichinvarianz der Yang-Mills-Wirkung", color="#90E0EF", fontsize=9.6)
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
        f"B. Muon-Training aus κ=400-Eichtal (Z₂-Swap-Fehler = {mm['gauge_fixed_muon_ns5']['isabelle_swap_AB_equivariance_err']:.1e})",
        color="#90E0EF", fontsize=9.6,
    )
    ax_b.set_xlabel("Trainings-Epoche", color="#E0E1DD")
    ax_b.set_ylabel("Validierungs-Genauigkeit [%]", color="#E0E1DD")
    ax_b.legend(loc="lower right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.1)

    # Panel C: Singulaerwert-Einebnung durch P_perp + newtonschulz5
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
    ax_c.set_title("C. Singulärwert-Einebnung (Signal-6D + S₄-Hyperebene vs. Lemma-6.3-Nullraum)", color="#90E0EF", fontsize=9.6)
    ax_c.set_xlabel("Singulärwert-Index i ∈ {1..8}", color="#E0E1DD")
    ax_c.set_ylabel("Singulärwert σ_i", color="#E0E1DD")
    ax_c.legend(loc="lower left", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    # Panel D: Qudit N=5->2 Kaskade, 5x(4x4) OAM-Schalen-Demux & mA -> mV Schaltkette
    ax_d = axes[1, 1]
    ax_d.plot(gc["idc_grid_mA"], gc["v_out_hel_mV"], "o-", color="#00F5D4", lw=2.1, ms=3.9,
              label=f"ISHE m=1 (G={gm['preamp_gain_G']:.0f} → {gm['v_out_operating_mV']:.2f} mV @ {gm['i_dc_operating_mA']:.2f} mA)")
    ax_d.plot(gc["idc_grid_mA"], gc["v_beth_align_mV"], "s--", color="#F72585", lw=1.6, ms=3.5,
              label="Beth-Nullprobe + 42 µm Beam-Walk-ANE [mV]")
    ax_d.axvline(gm["i_dc_safe_max_mA"], color="#70E000", ls=":", lw=1.4,
                 label=f"I_safe={gm['i_dc_safe_max_mA']:.2f} mA | 5-Schalen-Demux: {dm['total_qudit_bell_channels_decoded_hw']}/20 OK")
    ax_d2 = ax_d.twinx()
    ax_d2.plot(gc["idc_grid_mA"], gc["delta_mag_arr"], ".-.", color="#FFD166", lw=1.7, label="Creep-Barriere Δ_mag")
    ax_d2.axhline(34.0, color="#FFD166", ls=":", lw=1.0)
    ax_d2.set_ylabel("Thermische Barriere Δ_mag", color="#FFD166")
    ax_d2.tick_params(axis="y", colors="#FFD166")
    ax_d.set_title(
        f"D. Qudit-Leiter (21.120→N=5..2, |Δ|={gm['cascade_n5_to_n2_vs_direct_ptrace_err']:.1e}) & 5×(4×4)-OAM-Demux",
        color="#90E0EF", fontsize=9.4,
    )
    ax_d.set_xlabel("Steuerstrom I_DC [mA]", color="#E0E1DD")
    ax_d.set_ylabel("Ausgangsspannung nach G=1000 [mV]", color="#E0E1DD")
    l1, lb1 = ax_d.get_legend_handles_labels()
    l2, lb2 = ax_d2.get_legend_handles_labels()
    ax_d.legend(l1 + l2, lb1 + lb2, loc="center right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=6.8)

    # Panel E: Multi-Head-Attention ueber 6 physikalische Objekte vs. Einzelpuls-MLP
    ax_e = axes[2, 0]
    ep_mha = np.arange(1, len(yc["mha_ym_acc"]) + 1)
    ax_e.plot(ep_mha, yc["mlp_acc"], ":", color="#F72585", lw=1.9,
              label=f"Einzelobjekt-Muon-MLP ohne Objektkopplung ({ym['single_object_muon_mlp_val_acc_pct']:.1f} %)")
    ax_e.plot(ep_mha, yc["mha_unreg_acc"], "--", color="#FFD166", lw=1.8,
              label=f"3-Kopf-Attention ohne Yang-Mills λ=0 ({ym['mha_unregularized']['final_val_acc_pct']:.1f} %)")
    ax_e.plot(ep_mha, yc["mha_ym_acc"], "-", color="#00F5D4", lw=2.2,
              label=f"3-Kopf-Attention + Yang-Mills λ={ym['lambda_ym']:.2f} ({ym['mha_yang_mills_regularized']['final_val_acc_pct']:.1f} %)")
    ax_e.set_title(
        f"E. 3-Kopf-Attention verknüpft 5 OAM-Schalen + Beth-Anker (Z₂-Fehler = {ym['mha_yang_mills_regularized']['z2_swap_AB_equivariance_err']:.1e})",
        color="#90E0EF", fontsize=9.5,
    )
    ax_e.set_xlabel("Trainings-Epoche (6-Objekt-Optiktisch-Rahmen mit ±0.78 ANE-Drift)", color="#E0E1DD")
    ax_e.set_ylabel("Validierungs-Genauigkeit [%]", color="#E0E1DD")
    ax_e.legend(loc="lower right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    # Panel F: Yang-Mills-Kruemmungsabbau S_YM = ||[M_a, M_b]||^2 & Kopf-Kooperation
    ax_f = axes[2, 1]
    ax_f.semilogy(ep_mha, np.maximum(1e-8, yc["sym_unreg"]), "--", color="#FFD166", lw=1.9,
                  label=f"Ohne Strafe (λ=0): S_YM steigt auf {ym['mha_unregularized']['final_yang_mills_action']:.4f}")
    ax_f.semilogy(ep_mha, np.maximum(1e-8, yc["sym_ym"]), "-", color="#70E000", lw=2.2,
                  label=f"Mit Yang-Mills (λ={ym['lambda_ym']:.2f}): S_YM → {ym['mha_yang_mills_regularized']['final_yang_mills_action']:.2e} ({ym['yang_mills_curvature_suppression_factor']:.0f}× glatter)")
    b_att = ym["mha_yang_mills_regularized"]["head_attention_to_beth_anchor"]
    p_att = ym["mha_yang_mills_regularized"]["head_attention_to_peer_oam_shells"]
    ax_f.text(
        0.04, 0.14,
        f"Gelernte Objekt-Beziehungen (3 kommutierende Köpfe [M_a,M_b]≈0):\n"
        f"• Blick auf Beth-Null-Anker (Objekt 6): {[round(x, 2) for x in b_att]}\n"
        f"• Blick auf Nachbar-OAM-Schalen m=1..5: {[round(x, 2) for x in p_att]}",
        transform=ax_f.transAxes, fontsize=7.3, color="#E0E1DD",
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#1C2541", edgecolor="#70E000", alpha=0.92),
    )
    ax_f.set_title("F. Yang-Mills-Krümmungsenergie S_YM = ⟨‖[M_a, M_b]‖²_F / (‖M_a‖²‖M_b‖²)⟩", color="#90E0EF", fontsize=9.5)
    ax_f.set_xlabel("Trainings-Epoche", color="#E0E1DD")
    ax_f.set_ylabel("Normierte Feldstärke-Energie S_YM [log]", color="#E0E1DD")
    ax_f.legend(loc="upper right", facecolor="#0B132B", edgecolor="#2B3A67", labelcolor="#E0E1DD", fontsize=7.0)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.968])
    fig.savefig(out_png, dpi=150)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(
        description="Schritt 6 v2: Van-Nierop-Eichtheorie, Yang-Mills-Multi-Head-Attention, Muon (NS5) & Qudit-Leiter"
    )
    parser.add_argument("--epochs", type=int, default=110)
    parser.add_argument("--mha-epochs", type=int, default=65)
    parser.add_argument("--lambda-ym", type=float, default=0.14)
    parser.add_argument("--preamp-gain", type=float, default=1000.0)
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument("--out", default="gauge_muon_holstermann_4rail_lab.png")
    parser.add_argument("--json-out", default="gauge_muon_holstermann_4rail_lab_report.json")
    args = parser.parse_args()

    rep = fuehre_schritt6_gauge_muon_labor_aus(
        epochs=args.epochs,
        mha_epochs=args.mha_epochs,
        lambda_ym=args.lambda_ym,
        preamp_gain_G=args.preamp_gain,
    )
    if not args.gate_only and args.out:
        erstelle_schritt6_dashboard(rep, args.out)

    clean_rep = {k: v for k, v in rep.items() if not k.startswith("_")}
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(clean_rep, fh, indent=2, ensure_ascii=False)

    vn = clean_rep["panel_A_van_nierop_and_yang_mills_gauge_invariance"]
    mm = clean_rep["panel_BC_muon_vs_adam_benchmark"]
    ym = clean_rep["panel_EF_yang_mills_multihead_physical_objects"]
    gm = clean_rep["panel_D_qudit_n5_to_n2_and_5shell_mA_to_mV"]
    dm = gm["active_33grin_5shell_demux"]
    print(
        f"[{clean_rep['status']}] VanNierop={vn['explicit_block_gauge_fixed_params']}+{vn['covariant_so_de_minus_1_params']}={vn['total_flat_gauge_directions_with_relu']}/{vn['total_block_parameters']} "
        f"(YM_GaugeErr={vn['yang_mills_gauge_invariance_err']:.1e}) | "
        f"Muon_Val={mm['gauge_fixed_muon_ns5']['final_val_acc_pct']:.1f}% | "
        f"3Head_YM={ym['mha_yang_mills_regularized']['final_val_acc_pct']:.1f}% vs SingleMLP={ym['single_object_muon_mlp_val_acc_pct']:.1f}% "
        f"(S_YM {ym['yang_mills_curvature_suppression_factor']:.0f}x kleiner) | "
        f"5Shell_Demux={dm['total_qudit_bell_channels_decoded_hw']}/20 | V_out={gm['v_out_operating_mV']:.3f} mV"
    )
    if not args.gate_only and args.out:
        print(f"[Schritt-6-v2-Dashboard gespeichert] {args.out}")
    if args.json_out:
        print(f"[JSON-Report gespeichert] {args.json_out}")


if __name__ == "__main__":
    main()
