#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
CPASS 4-RAIL SDK & ZERO-BYTE-TOUCH RAM BRIDGE
Datei: cpass_sdk_bridge.py

Verbindet die byte-identischen Originalmodule (6er-4-Schienen-Stack plus
optional Spinmodul.py, Planck.py & Begleitmodule) rein im Arbeitsspeicher
(Zero-Byte-Touch, SHA-256-ueberwacht) mit PyTorch-PINNs, schnellen NEGF-
Surrogaten und differenzierbaren 4-Schienen-Digital-Twins.
=============================================================================
"""

import os
import sys

for _env in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env, "1")

sys.dont_write_bytecode = True

from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations
import time
import types
import numpy as np

try:
    from scipy.optimize import linprog as _scipy_linprog
except Exception:
    _scipy_linprog = None


CORE_6_FILES = (
    "co_ir_strip_node_standalone.py",
    "Grin_Faser_Slot_Gate.py",
    "holstermann_4rail_arithmetic.py",
    "tensor_mbob_4rail_analyzer.py",
    "superdence_fock_holstermann_ml.py",
    "gauge_muon_holstermann_4rail_lab.py",
)

OPTIONAL_COMPANION_FILES = (
    "Spinmodul.py",
    "Planck.py",
    "Pass1_Slot_Thy_Generator.py",
    "Lissajous_Hysterese_Pruefung.py",
    "Beth_Qudit_Tomographie_Gate.py",
)


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fb:
        for chunk in iter(lambda: fb.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _solve_exact_q_linear_system(A_q: list[list[Fraction]], b_q: list[Fraction]):
    """Exakte Gauss-Elimination ueber Q (fractions.Fraction) ohne Rundungsfehler."""
    n = len(b_q)
    M = [[Fraction(A_q[i][j]) for j in range(n)] + [Fraction(b_q[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][k] - fac * M[col][k] for k in range(n + 1)]
    return [M[i][n] for i in range(n)]


def loese_exaktes_farkas_zertifikat_fallback(M_rows: list[list[Fraction]], rhs: list[Fraction]):
    """Eingebauter rationaler Farkas-LP-Fallback ueber Q, falls Planck.py nicht im Ordner liegt."""
    m = len(M_rows)
    p = len(M_rows[0])
    A_ub = np.zeros((m, p + 1), dtype=float)
    b_ub = np.zeros(m, dtype=float)
    for i in range(m):
        for j in range(p):
            A_ub[i, j] = -float(M_rows[i][j])
        A_ub[i, p] = -1.0
        b_ub[i] = -float(rhs[i])

    cand_idx = []
    if _scipy_linprog is not None:
        c_obj = np.zeros(p + 1, dtype=float)
        c_obj[p] = 1.0
        bounds = [(None, None)] * p + [(0.0, None)]
        res = _scipy_linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if res.success and hasattr(res, "ineqlin") and res.ineqlin is not None:
            duals = -np.asarray(res.ineqlin.marginals, dtype=float)
            cand_idx = [int(i) for i in np.argsort(-duals) if duals[i] > 1e-11]
        if len(cand_idx) < p + 1 and res.success:
            slacks = np.abs(b_ub - (A_ub @ res.x))
            cand_idx = [int(i) for i in np.argsort(slacks)[: p + 5]]

    for subset in combinations(cand_idx[: min(len(cand_idx), p + 6)], p + 1):
        A_prim = [list(M_rows[i]) + [Fraction(1)] for i in subset]
        b_prim = [Fraction(rhs[i]) for i in subset]
        sol_p = _solve_exact_q_linear_system(A_prim, b_prim)
        if sol_p is None:
            continue
        c_q, eps_q = sol_p[:p], sol_p[p]
        if eps_q < 0:
            continue
        if not all(sum(M_rows[r][j] * c_q[j] for j in range(p)) + eps_q >= rhs[r] for r in range(m)):
            continue
        A_dual = [[M_rows[i][j] for i in subset] for j in range(p)] + [[Fraction(1)] * (p + 1)]
        b_dual = [Fraction(0)] * p + [Fraction(1)]
        y_sub = _solve_exact_q_linear_system(A_dual, b_dual)
        if y_sub is None or any(yk < 0 for yk in y_sub):
            continue
        if sum(y_sub[k] * rhs[subset[k]] for k in range(p + 1)) == eps_q:
            wit = [(int(subset[k]), y_sub[k]) for k in range(p + 1) if y_sub[k] > 0]
            return c_q, eps_q, wit
    raise RuntimeError("Kein exaktes rationales Farkas-Zertifikat gefunden.")


def load_cpass_4rail_stack(base_dir: str | None = None) -> dict:
    """
    Laedt den gesamten CPASS-/GRIN-/4-Schienen-/Holstermann-/Muon-Stack rein lesend
    (Zero-Byte-Touch). Nutzt bevorzugt echte Spinmodul.py & Planck.py, falls vorhanden,
    und faellt andernfalls nahtlos auf co_ir_strip_node_standalone.py zurueck.
    """
    root = os.path.abspath(base_dir or os.path.dirname(os.path.abspath(__file__)))
    paths = {}
    shas_before = {}
    for fname in CORE_6_FILES:
        fpath = os.path.join(root, fname)
        if not os.path.isfile(fpath):
            raise FileNotFoundError(f"Kernmodul fehlt im Paketordner: {fpath}")
        paths[fname] = fpath
        shas_before[fname] = sha256_file(fpath)

    for fname in OPTIONAL_COMPANION_FILES:
        fpath = os.path.join(root, fname)
        if os.path.isfile(fpath):
            paths[fname] = fpath
            shas_before[fname] = sha256_file(fpath)

    def _load_single(mod_name: str, fpath: str):
        if mod_name in sys.modules:
            return sys.modules[mod_name]
        spec = importlib.util.spec_from_file_location(mod_name, fpath)
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
        return mod

    csn = _load_single("co_ir_strip_node_standalone", paths["co_ir_strip_node_standalone.py"])
    gf = _load_single("Grin_Faser_Slot_Gate", paths["Grin_Faser_Slot_Gate.py"])

    if "Spinmodul.py" in paths:
        sm = _load_single("Spinmodul", paths["Spinmodul.py"])
        sm_path = paths["Spinmodul.py"]
    else:
        sm = csn
        sm_path = paths["co_ir_strip_node_standalone.py"]
        sys.modules["Spinmodul"] = sm

    if "Planck.py" in paths:
        pl = _load_single("Planck", paths["Planck.py"])
        pl_path = paths["Planck.py"]
    else:
        pl = types.ModuleType("Planck")
        pl.__file__ = paths["co_ir_strip_node_standalone.py"]
        pl.KOBALT_BILAYER_REFERENZ = csn.KOBALT_BILAYER_REFERENZ
        pl.KOBALT_REFERENZ = csn.KOBALT_BILAYER_REFERENZ
        pl.loese_exaktes_farkas_zertifikat = loese_exaktes_farkas_zertifikat_fallback
        pl_path = paths["co_ir_strip_node_standalone.py"]
        sys.modules["Planck"] = pl

    sys.modules["co_ir_strip_node"] = csn

    alias_map = {
        "Spinmodul": (sm, sm_path),
        "Planck": (pl, pl_path),
        "co_ir_strip_node": (csn, paths["co_ir_strip_node_standalone.py"]),
        "co_ir_strip_node_standalone": (csn, paths["co_ir_strip_node_standalone.py"]),
        "Grin_Faser_Slot_Gate": (gf, paths["Grin_Faser_Slot_Gate.py"]),
    }

    def _patch_ram_loader(target_mod):
        orig_ldr = getattr(target_mod, "_lade_modul", None)
        if not callable(orig_ldr):
            return

        def _ram_ldr(name: str, kandidaten: tuple):
            if name in alias_map:
                return alias_map[name]
            return orig_ldr(name, kandidaten)

        target_mod._lade_modul = _ram_ldr

    h4 = _load_single("holstermann_4rail_arithmetic", paths["holstermann_4rail_arithmetic.py"])
    _patch_ram_loader(h4)
    alias_map["holstermann_4rail_arithmetic"] = (h4, paths["holstermann_4rail_arithmetic.py"])

    tm4 = _load_single("tensor_mbob_4rail_analyzer", paths["tensor_mbob_4rail_analyzer.py"])
    _patch_ram_loader(tm4)
    alias_map["tensor_mbob_4rail_analyzer"] = (tm4, paths["tensor_mbob_4rail_analyzer.py"])

    sf5 = _load_single("superdence_fock_holstermann_ml", paths["superdence_fock_holstermann_ml.py"])
    _patch_ram_loader(sf5)
    alias_map["superdence_fock_holstermann_ml"] = (sf5, paths["superdence_fock_holstermann_ml.py"])

    gm6 = _load_single("gauge_muon_holstermann_4rail_lab", paths["gauge_muon_holstermann_4rail_lab.py"])

    for fname, fpath in paths.items():
        if sha256_file(fpath) != shas_before[fname]:
            raise RuntimeError(f"Zero-Byte-Touch-Verletzung erkannt bei {fname}!")

    return {
        "sm": sm,
        "pl": pl,
        "csn": csn,
        "gf": gf,
        "h4": h4,
        "tm4": tm4,
        "sf5": sf5,
        "gm6": gm6,
        "paths": paths,
        "sha256": shas_before,
    }


def sample_negf_scba_dataset(
    n_samples: int = 384,
    d_co_nm: float = 0.95,
    seed: int = 20261229,
    n_grid: int = 201,
) -> dict:
    """
    Erzeugt exakte Dyson-Keldysh-NEGF-SCBA-Referenzpunkte fuer das Training und
    Benchmarking von physik-informierten neuronalen Surrogaten / PINNs:
      Inputs  X = [alpha_chiral, T_base_K, dT_opt_K, mu_L_mev]
      Targets Y = [I_s_mev, I_ph_mev, xi_integral, spin_scatter_phase_rad]
    Enthaelt explizite KMS-Gleichgewichtsanker (dT=0) und Beth-Nullanker (alpha=0).
    """
    stack = load_cpass_4rail_stack()
    csn = stack["csn"]
    sm = stack["sm"]
    rng = np.random.default_rng(seed)

    cfg = dict(csn.DEFAULT_STRIP_CFG)
    cfg["d_co_m"] = float(d_co_nm) * 1e-9
    strip = csn.CoIrQuartzStripNode(0, m_z=+1, eps_d_mev=-135.0, cfg=cfg, sm_mod=sm)
    solver = sm.CPASS_NEGF_Solver(
        material_prop=strip.mat_prop,
        alpha_kopplung=5.0,
        b_field_tesla=0.0,
        temp_celsius=float(cfg["t_sink_K"]) - 273.15,
        aspect_ratio=strip.d_co_m / float(cfg["strip_length_m"]),
        n_grid=int(n_grid),
        d_film_m=strip.d_co_m,
        d_ci_m=500.0e-9,
        cluster_coverage=float(strip.fab["ir_coverage"]),
    )

    n_tot = int(n_samples)
    n_zero = max(16, n_tot // 12)
    n_reg = n_tot - 2 * n_zero

    alpha_reg = rng.uniform(0.15, 15.0, size=n_reg)
    t_base_reg = rng.uniform(293.0, 312.0, size=n_reg)
    dt_opt_reg = rng.uniform(-18.0, 24.0, size=n_reg)
    mu_l_reg = rng.uniform(1.5, 3.8, size=n_reg)

    alpha_kms = rng.uniform(0.5, 15.0, size=n_zero)
    t_base_kms = rng.uniform(293.0, 312.0, size=n_zero)
    dt_opt_kms = np.zeros(n_zero, dtype=float)
    mu_l_kms = rng.uniform(1.5, 3.8, size=n_zero)

    alpha_beth = np.zeros(n_zero, dtype=float)
    t_base_beth = rng.uniform(293.0, 312.0, size=n_zero)
    dt_opt_beth = rng.uniform(-18.0, 24.0, size=n_zero)
    mu_l_beth = rng.uniform(1.5, 3.8, size=n_zero)

    alphas = np.concatenate([alpha_reg, alpha_kms, alpha_beth])
    t_bases = np.concatenate([t_base_reg, t_base_kms, t_base_beth])
    dts = np.concatenate([dt_opt_reg, dt_opt_kms, dt_opt_beth])
    mus = np.concatenate([mu_l_reg, mu_l_kms, mu_l_beth])

    perm = rng.permutation(n_tot)
    X = np.column_stack([alphas[perm], t_bases[perm], dts[perm], mus[perm]])
    Y = np.zeros((n_tot, 4), dtype=float)

    t0 = time.perf_counter()
    for i in range(n_tot):
        a_val, tb_val, dt_val, mu_val = X[i]
        solver.alpha = float(a_val)
        res = solver.loese_selbstkonsistentes_system(
            T_L=float(tb_val),
            T_R=max(20.0, float(tb_val + dt_val)),
            mu_L=float(mu_val),
            ed_shift=strip.eps_d_mev,
        )
        Y[i, 0] = float(res["I_s_mev"])
        Y[i, 1] = float(res["I_ph_mev"])
        Y[i, 2] = float(res["xi_integral"])
        Y[i, 3] = float(res["spin_scatter_phase_rad"])
    elapsed_s = time.perf_counter() - t0

    br_unit = sm.berechne_quantenport_landauer_bruecke(
        -1.0, solver.d_atomic, chiral_sign=1.0, helicity_sign=1.0, ist_hexagonal=True
    )
    l_active = float(cfg["spot_diam_m"]) * 6.0
    uV_per_neg_Is_mev = (
        (strip.theta_sh_eff / strip.sigma_eff)
        * br_unit["j_spin_landauer_G0"]
        * strip.eta_spin
        * strip.zeta_sml
        * strip.stack_spin_injection_factor
        * strip.m_z_retention
        * l_active
        * 1e6
    )

    return {
        "X": X,
        "Y": Y,
        "negf_cpu_seconds": elapsed_s,
        "negf_ms_per_eval": (elapsed_s * 1e3) / n_tot,
        "uV_per_neg_Is_mev": float(uV_per_neg_Is_mev),
        "d_co_nm": float(d_co_nm),
        "sha256_verified": stack["sha256"],
    }


if __name__ == "__main__":
    st = load_cpass_4rail_stack()
    print(f"[CPASS SDK OK] {len(st['sha256'])} Originalmodule Zero-Byte-Touch geladen & verifiziert:")
    for k, v in st["sha256"].items():
        print(f"  - {k:40s}: {v[:16]}...")
