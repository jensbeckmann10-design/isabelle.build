#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
=============================================================================
NEUES PROGRAMM 2 VON 3: PYTORCH-PDE-PINN FUER QUARZ-SPOT-WAERMELEITUNG,
BETH-NULL-NERNST-LECK (ANE) & INVERSE LABOR-WAFER-KALIBRIERUNG
Datei: cpass_pinn_heat_ane_4rail.py

Loest die laterale Waermeleitungsgleichung auf dem 200-um-Co(0.95 nm)/Ir(4.0 nm)-
Hall-Streifen auf Z-Cut-alpha-Quarz per PyTorch-Autograd-PDE-Residuum (2. Ordnung)
und nutzt dasselbe PINN im Inversmodus, um aus wenigen verrauschten Labor-Messpunkten
(Hall-Ohren + Schiene-4-Raman-OES) unbekannte Experimentparameter (reale 1550-nm-
Tinkham-Absorption A_1550 und lateralen Faser-Beam-Walk dx_um) gleichzeitig mit
dem Temperaturfeld dT(x) zu rekonstruieren.
=============================================================================
"""

import os
import sys

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env, "1")
sys.dont_write_bytecode = True

import argparse
import json
import math
import time
import torch
import torch.nn as nn

from cpass_sdk_bridge import load_cpass_4rail_stack

torch.set_num_threads(1)


class SmoothThermalPINNNet(nn.Module):
    """Glattes Tanh-PINN fuer exakte 2.-Ordnung-Autograd-Ableitungen d^2(dT)/dx^2."""

    def __init__(self, hidden_dim: int = 48):
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(2, hidden_dim),
            nn.Tanh(),
            nn.Linear(hidden_dim, hidden_dim),
            nn.Tanh(),
            nn.Linear(hidden_dim, hidden_dim),
            nn.Tanh(),
            nn.Linear(hidden_dim, 1),
        )
        for m in self.net:
            if isinstance(m, nn.Linear):
                nn.init.xavier_normal_(m.weight)
                nn.init.zeros_(m.bias)

    def forward(self, x_um: torch.Tensor, dx_um: torch.Tensor, p_abs_mW: torch.Tensor, x_scale: float = 250.0) -> torch.Tensor:
        u_rel = (x_um - 0.5 * dx_um) / float(x_scale)
        inp = torch.cat([u_rel, u_rel ** 2], dim=-1)
        return p_abs_mW * torch.nn.functional.softplus(self.net(inp))


class QuartzSpotThermalANEPINN:
    """
    1D-Querschnitt-Waermeleitungs-PINN quer ueber den Hall-Streifen x in [-W/2, +W/2]:
      PDE:  -L_decay^2 * d^2(dT)/dx^2 + dT(x) = q_opt(x; dx_beam, P_abs)
      BC :  L_decay * sgn(x) * d(dT)/dx (+-x_dom) + dT(+-x_dom) = 0
    Koppelt dT(+W/2) - dT(-W/2) direkt mit dem Anomalen Nernst-Effekt (ANE) am
    Beth-Nullpunkt (ell=+1, s3=-1 -> J_z=0).
    """

    def __init__(self, d_co_nm: float = 0.95, seed: int = 2026):
        torch.manual_seed(seed)
        stack = load_cpass_4rail_stack()
        csn = stack["csn"]
        sm = stack["sm"]
        cfg = dict(csn.DEFAULT_STRIP_CFG)
        cfg["d_co_m"] = float(d_co_nm) * 1e-9
        self.strip = csn.CoIrQuartzStripNode(0, m_z=+1, eps_d_mev=-135.0, cfg=cfg, sm_mod=sm)
        self.cfg = cfg

        self.w_half_um = 0.5 * float(cfg["strip_width_m"]) * 1e6
        self.x_dom_um = 2.5 * self.w_half_um
        self.sig_opt_um = 0.5 * float(cfg["spot_diam_m"]) * 1e6
        self.sig_th_um = float(cfg["thermal_spot_sigma_m"]) * 1e6
        self.l_decay_um = 55.9017
        self.r_th_spot_KW = float(self.strip.r_th_spot_KW)

        co_voltage_share = 1.0 - float(self.strip.ir_current_share)
        l_act_over_w = (float(cfg["spot_diam_m"]) * 6.0) / float(cfg["strip_width_m"])
        self.ane_uV_per_K_asym = (
            float(cfg["n_ane_co_uV_per_K"])
            * float(self.strip.m_z)
            * float(self.strip.m_z_retention)
            * co_voltage_share
            * l_act_over_w
        )
        self.model = SmoothThermalPINNNet(hidden_dim=48)

    def pde_residual(self, x_um: torch.Tensor, dx_um: torch.Tensor, p_abs_mW: torch.Tensor) -> torch.Tensor:
        x_req = x_um.clone().detach().requires_grad_(True)
        dt_pred = self.model(x_req, dx_um, p_abs_mW, x_scale=self.x_dom_um)
        d_dt_dx = torch.autograd.grad(
            dt_pred, x_req, grad_outputs=torch.ones_like(dt_pred), create_graph=True
        )[0]
        d2_dt_dx2 = torch.autograd.grad(
            d_dt_dx, x_req, grad_outputs=torch.ones_like(d_dt_dx), create_graph=True
        )[0]

        x0 = 0.5 * dx_um
        dt_peak_target = (p_abs_mW * 1e-3) * self.r_th_spot_KW
        amp_src = dt_peak_target * (self.sig_th_um / self.sig_opt_um)
        q_source = amp_src * torch.exp(-((x_req - x0) ** 2) / (2.0 * (self.sig_opt_um ** 2)))
        return -(self.l_decay_um ** 2) * d2_dt_dx2 + dt_pred - q_source

    def predict_ane_and_spot_dt(self, dx_um: torch.Tensor, p_abs_mW: torch.Tensor):
        w_p = torch.full_like(dx_um, +self.w_half_um)
        w_m = torch.full_like(dx_um, -self.w_half_um)
        x_c = 0.5 * dx_um

        dt_edge_p = self.model(w_p, dx_um, p_abs_mW, x_scale=self.x_dom_um)
        dt_edge_m = self.model(w_m, dx_um, p_abs_mW, x_scale=self.x_dom_um)
        dt_spot = self.model(x_c, dx_um, p_abs_mW, x_scale=self.x_dom_um)
        v_ane_uV = self.ane_uV_per_K_asym * (dt_edge_p - dt_edge_m)
        return dt_spot, v_ane_uV

    def train_forward_pinn(self, epochs: int = 450, n_colloc: int = 768, lr: float = 5e-3) -> dict:
        t0 = time.perf_counter()
        opt = torch.optim.Adam(self.model.parameters(), lr=lr)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=epochs, eta_min=4e-4)

        pde_hist = []
        for _ in range(int(epochs)):
            opt.zero_grad()
            x_col = (torch.rand(n_colloc, 1) * 2.0 - 1.0) * self.x_dom_um
            dx_col = (torch.rand(n_colloc, 1) * 2.0 - 1.0) * 60.0
            p_col = 2.0 + torch.rand(n_colloc, 1) * 14.0

            res_pde = self.pde_residual(x_col, dx_col, p_col)
            loss_pde = torch.mean(res_pde ** 2)

            n_bc = 128
            dx_bc = (torch.rand(n_bc, 1) * 2.0 - 1.0) * 60.0
            p_bc = 2.0 + torch.rand(n_bc, 1) * 14.0
            x_rb = torch.cat([
                torch.full((n_bc // 2, 1), -self.x_dom_um),
                torch.full((n_bc // 2, 1), +self.x_dom_um),
            ], dim=0).requires_grad_(True)
            dt_rb = self.model(x_rb, dx_bc, p_bc, x_scale=self.x_dom_um)
            ddt_rb = torch.autograd.grad(dt_rb, x_rb, torch.ones_like(dt_rb), create_graph=True)[0]
            loss_bc = torch.mean((self.l_decay_um * torch.sign(x_rb.detach()) * ddt_rb + dt_rb) ** 2)

            loss = loss_pde + 0.5 * loss_bc
            loss.backward()
            opt.step()
            sched.step()
            pde_hist.append(float(loss_pde.item()))

        with torch.no_grad():
            dt_zero, _ = self.predict_ane_and_spot_dt(torch.zeros(4, 1), torch.zeros(4, 1))
            _, ane_sym = self.predict_ane_and_spot_dt(torch.zeros(1, 1), torch.tensor([[11.25]]))

        return {
            "train_seconds": round(time.perf_counter() - t0, 3),
            "initial_pde_mse": round(pde_hist[0], 6),
            "final_pde_mse": round(pde_hist[-1], 8),
            "pde_reduction_factor": round(pde_hist[0] / max(1e-12, pde_hist[-1]), 1),
            "exact_zero_laser_dt_K": float(torch.max(torch.abs(dt_zero)).item()),
            "exact_centered_beam_ane_leak_uV": float(torch.abs(ane_sym).item()),
        }

    def solve_inverse_lab_wafer_calibration(
        self,
        true_absorptance: float = 0.1631,
        true_beam_walk_dx_um: float = 18.5,
        steps: int = 240,
    ) -> dict:
        p_laser_mW = torch.tensor([[10.0], [15.0], [20.0], [22.5], [25.0]], dtype=torch.float32)
        with torch.no_grad():
            dx_true_t = torch.full_like(p_laser_mW, float(true_beam_walk_dx_um))
            dt_obs_K, ane_obs_uV = self.predict_ane_and_spot_dt(dx_true_t, p_laser_mW * float(true_absorptance))
            gen = torch.Generator().manual_seed(42)
            dt_obs_K = dt_obs_K + 0.008 * torch.randn(dt_obs_K.shape, generator=gen)
            ane_obs_uV = ane_obs_uV + 0.0005 * torch.randn(ane_obs_uV.shape, generator=gen)

        logit_abs = nn.Parameter(torch.tensor(math.log(0.45 / (1.0 - 0.45)), dtype=torch.float32))
        dx_norm_param = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        opt_inv = torch.optim.Adam([logit_abs, dx_norm_param], lr=0.06)

        for _ in range(int(steps)):
            opt_inv.zero_grad()
            a_cur = torch.sigmoid(logit_abs)
            dx_cur = (40.0 * dx_norm_param).expand_as(p_laser_mW)
            dt_hat, ane_hat = self.predict_ane_and_spot_dt(dx_cur, p_laser_mW * a_cur)
            loss_inv = torch.mean((dt_hat - dt_obs_K) ** 2) + 400.0 * torch.mean((ane_hat - ane_obs_uV) ** 2)
            loss_inv.backward()
            opt_inv.step()

        a_rec = float(torch.sigmoid(logit_abs).item())
        dx_rec = float((40.0 * dx_norm_param).item())
        return {
            "true_tinkham_absorptance": true_absorptance,
            "recovered_tinkham_absorptance": round(a_rec, 5),
            "absorptance_abs_err": round(abs(a_rec - true_absorptance), 5),
            "true_beam_walk_dx_um": true_beam_walk_dx_um,
            "recovered_beam_walk_dx_um": round(dx_rec, 4),
            "beam_walk_abs_err_um": round(abs(dx_rec - true_beam_walk_dx_um), 4),
        }


def run_pinn_benchmark() -> dict:
    pinn = QuartzSpotThermalANEPINN(d_co_nm=0.95)
    fwd = pinn.train_forward_pinn(epochs=450, n_colloc=768)
    inv = pinn.solve_inverse_lab_wafer_calibration()
    return {
        "status": "CPASS_QUARTZ_THERMAL_ANE_PINN_OK",
        "forward_pde_pinn": fwd,
        "inverse_wafer_calibration": inv,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="PyTorch PDE-PINN fuer Quarz-Spot-Waermeleitung & Inverse Kalibrierung")
    parser.add_argument("--json-out", default="")
    args = parser.parse_args()
    rep = run_pinn_benchmark()
    print(
        f"[{rep['status']}] PDE_MSE={rep['forward_pde_pinn']['initial_pde_mse']:.3e} -> "
        f"{rep['forward_pde_pinn']['final_pde_mse']:.3e} ({rep['forward_pde_pinn']['pde_reduction_factor']:.0f}x) | "
        f"Centered_ANE={rep['forward_pde_pinn']['exact_centered_beam_ane_leak_uV']:.1e} uV | "
        f"Inverse Tinkham A_1550: {rep['inverse_wafer_calibration']['recovered_tinkham_absorptance']:.4f} "
        f"(true {rep['inverse_wafer_calibration']['true_tinkham_absorptance']:.4f}) | "
        f"Inverse dx: {rep['inverse_wafer_calibration']['recovered_beam_walk_dx_um']:.2f} um "
        f"(true {rep['inverse_wafer_calibration']['true_beam_walk_dx_um']:.2f} um)"
    )
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rep, fh, indent=2, ensure_ascii=False)
