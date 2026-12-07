theory Vertex_Slot_Grasp_Dualpol
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Grasp_Dualpol
begin

(* =========================================================================
   SCHICHT 3 (SUBSLOT GRASP_DUALPOL): ANNAHMENFREIER VERTEX-ENDPUNKT
   Zertifiziert Dualpol (45<->135 Grad), Gesamt-Helizitaet (+2<->-2),
   reinen OAM-Flip bei linearer Polarisation (+1<->-1, sigma=0),
   Beth-Spin-Orbit-Ausloeschung (ell+sam=0) & Heydemann-Kanaltrennung.
   ========================================================================= *)

record vertex_grasp_dualpol_ausgabe =
  out_heyd_plus       :: vertex_heydemann_ausgabe
  out_heyd_minus      :: vertex_heydemann_ausgabe
  out_wkb_iso         :: real
  out_E_pol45_pp      :: real
  out_E_pol135_pp     :: real
  out_E_pol45_mm      :: real
  out_E_oam_lin_p1    :: real
  out_E_oam_lin_m1    :: real
  out_E_beth_cancel   :: real
  out_ph_pol45_pp     :: real
  out_ph_pol135_pp    :: real
  out_ph_oam_lin_p1   :: real
  out_ph_oam_lin_m1   :: real
  out_ph_beth_cancel  :: real

definition eval_vertex_grasp_dualpol :: "grasp_dualpol_register \<Rightarrow> vertex_grasp_dualpol_ausgabe" where
  "eval_vertex_grasp_dualpol reg =
     (let eta_iso = wkb_bilayer_isolation (gdp_kappa_nm reg) (gdp_d_ci_nm reg);
          eb      = gdp_E_base_uV reg;
          zs      = gdp_zeta_sml reg;
          pr      = gdp_ph_raw_rad reg;
          xw      = gdp_xi_weight reg;
          s_45_pp = grasp_total_sgn (pi / 4) 1 1;
          s_135   = grasp_total_sgn ((3 * pi) / 4) 1 1;
          s_45_mm = grasp_total_sgn (pi / 4) (- 1) (- 1);
          s_oam_p = grasp_total_sgn (pi / 4) 1 0;
          s_oam_m = grasp_total_sgn (pi / 4) (- 1) 0;
          s_canc  = grasp_total_sgn (pi / 4) (- 1) 1
      in \<lparr>
         out_heyd_plus      = eval_vertex_heydemann (gdp_enc_plus reg),
         out_heyd_minus     = eval_vertex_heydemann (heyd_dualpol_mirror_reg (gdp_enc_plus reg)),
         out_wkb_iso        = eta_iso,
         out_E_pol45_pp     = grasp_signed_port eb zs eta_iso s_45_pp,
         out_E_pol135_pp    = grasp_signed_port eb zs eta_iso s_135,
         out_E_pol45_mm     = grasp_signed_port eb zs eta_iso s_45_mm,
         out_E_oam_lin_p1   = grasp_signed_port eb zs eta_iso s_oam_p,
         out_E_oam_lin_m1   = grasp_signed_port eb zs eta_iso s_oam_m,
         out_E_beth_cancel  = grasp_signed_port eb zs eta_iso s_canc,
         out_ph_pol45_pp    = grasp_signed_phase pr xw s_45_pp,
         out_ph_pol135_pp   = grasp_signed_phase pr xw s_135,
         out_ph_oam_lin_p1  = grasp_signed_phase pr xw s_oam_p,
         out_ph_oam_lin_m1  = grasp_signed_phase pr xw s_oam_m,
         out_ph_beth_cancel = grasp_signed_phase pr xw s_canc \<rparr>)"

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_grasp_dualpol_kobalt_50c''"

definition INPUT_VARS :: grasp_dualpol_register where
  "INPUT_VARS = reg_grasp_kobalt_50c"

definition OUTPUT_CERT :: vertex_grasp_dualpol_ausgabe where
  "OUTPUT_CERT = eval_vertex_grasp_dualpol INPUT_VARS"

theorem execute_task:
  shows "0 < out_wkb_iso OUTPUT_CERT \<and> out_wkb_iso OUTPUT_CERT < 1"
    and "0 < out_E_pol45_pp OUTPUT_CERT"
    and "out_E_pol45_pp OUTPUT_CERT + out_E_pol135_pp OUTPUT_CERT = 0"
    and "out_E_pol45_pp OUTPUT_CERT + out_E_pol45_mm OUTPUT_CERT = 0"
    and "0 < out_E_oam_lin_p1 OUTPUT_CERT"
    and "out_E_oam_lin_p1 OUTPUT_CERT + out_E_oam_lin_m1 OUTPUT_CERT = 0"
    and "out_E_beth_cancel OUTPUT_CERT = 0"
    and "out_ph_pol45_pp OUTPUT_CERT + out_ph_pol135_pp OUTPUT_CERT = 0"
    and "out_ph_oam_lin_p1 OUTPUT_CERT + out_ph_oam_lin_m1 OUTPUT_CERT = 0"
    and "out_ph_beth_cancel OUTPUT_CERT = 0"
    and "- (pi / 2) < out_ph_pol45_pp OUTPUT_CERT \<and> out_ph_pol45_pp OUTPUT_CERT < pi / 2"
    and "7 < out_disc (out_heyd_plus OUTPUT_CERT)"
    and "out_disc (out_heyd_minus OUTPUT_CERT) = out_disc (out_heyd_plus OUTPUT_CERT)"
    and "out_axis_ratio_sq (out_heyd_minus OUTPUT_CERT) = out_axis_ratio_sq (out_heyd_plus OUTPUT_CERT)"
    and "out_a_sq (out_heyd_minus OUTPUT_CERT) = out_a_sq (out_heyd_plus OUTPUT_CERT)"
    and "out_b_sq (out_heyd_minus OUTPUT_CERT) = out_b_sq (out_heyd_plus OUTPUT_CERT)"
    and "out_sin_sq_delta (out_heyd_minus OUTPUT_CERT) = out_sin_sq_delta (out_heyd_plus OUTPUT_CERT)"
    and "out_u0 (out_heyd_minus OUTPUT_CERT) = out_u0 (out_heyd_plus OUTPUT_CERT)"
    and "out_v0 (out_heyd_minus OUTPUT_CERT) = - out_v0 (out_heyd_plus OUTPUT_CERT)"
proof -
  let ?eta = "wkb_bilayer_isolation (7 / 2) 500"
  have hE: "(0 :: real) < 13 / 2" by simp
  have hzeta: "(0 :: real) < 935 / 1000" by simp
  have hkap: "(0 :: real) < 7 / 2" by simp
  have hdci: "(0 :: real) < 500" by simp
  have h_abs_raw: "abs (- (1061 / 25000 :: real)) = 1061 / 25000" by simp
  have hraw: "abs (- (1061 / 25000 :: real)) \<le> pi / 2"
    unfolding h_abs_raw using pi_ge_two by linarith
  have hxi0: "(0 :: real) \<le> 19 / 20" by simp
  have hxi1: "(19 / 20 :: real) < 1" by simp

  have sel_wkb: "out_wkb_iso OUTPUT_CERT = ?eta"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def by simp
  have hwkb_b: "0 < ?eta \<and> ?eta < 1"
    by (rule grasp_port_and_phase_channel_separation(1)[OF
          hE hzeta hkap hdci hraw hxi0 hxi1])
  show "0 < out_wkb_iso OUTPUT_CERT \<and> out_wkb_iso OUTPUT_CERT < 1"
    unfolding sel_wkb by (rule hwkb_b)

  have heta_pos: "0 < ?eta" by (rule conjunct1[OF hwkb_b])
  have hs_45: "dualpol_chiral_sgn (pi / 4) = 1"
    by (rule dualpol_angle_evaluations(1))
  have hs_135: "dualpol_chiral_sgn ((3 * pi) / 4) = - 1"
    by (rule dualpol_angle_evaluations(2))
  have hh_pp: "helicity_sgn 1 1 = 1"
    unfolding helicity_sgn_def beth_jz_hbar_def real_sgn_def by simp
  have hh_mm: "helicity_sgn (- 1) (- 1) = - 1"
    unfolding helicity_sgn_def beth_jz_hbar_def real_sgn_def by simp
  have hh_p0: "helicity_sgn 1 0 = 1"
    unfolding helicity_sgn_def beth_jz_hbar_def real_sgn_def by simp
  have hh_m0: "helicity_sgn (- 1) 0 = - 1"
    unfolding helicity_sgn_def beth_jz_hbar_def real_sgn_def by simp
  have hh_mp: "helicity_sgn (- 1) 1 = 0"
    unfolding helicity_sgn_def beth_jz_hbar_def real_sgn_def by simp

  have h_eb_zs: "0 < (13 / 2 :: real) * (935 / 1000)" by simp
  have h_amp_pos: "0 < ((13 / 2 :: real) * (935 / 1000)) * ?eta"
    by (rule mult_pos_pos[OF h_eb_zs heta_pos])

  show "0 < out_E_pol45_pp OUTPUT_CERT"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_port_def
              grasp_total_sgn_def hs_45 hh_pp
    using h_amp_pos by simp

  show "out_E_pol45_pp OUTPUT_CERT + out_E_pol135_pp OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_port_def
              grasp_total_sgn_def hs_45 hs_135 hh_pp
    by linarith

  show "out_E_pol45_pp OUTPUT_CERT + out_E_pol45_mm OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_port_def
              grasp_total_sgn_def hs_45 hh_pp hh_mm
    by linarith

  show "0 < out_E_oam_lin_p1 OUTPUT_CERT"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_port_def
              grasp_total_sgn_def hs_45 hh_p0
    using h_amp_pos by simp

  show "out_E_oam_lin_p1 OUTPUT_CERT + out_E_oam_lin_m1 OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_port_def
              grasp_total_sgn_def hs_45 hh_p0 hh_m0
    by linarith

  show "out_E_beth_cancel OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_port_def
              grasp_total_sgn_def hh_mp
    by simp

  show "out_ph_pol45_pp OUTPUT_CERT + out_ph_pol135_pp OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_phase_def
              grasp_total_sgn_def hs_45 hs_135 hh_pp
    by linarith

  show "out_ph_oam_lin_p1 OUTPUT_CERT + out_ph_oam_lin_m1 OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_phase_def
              grasp_total_sgn_def hs_45 hh_p0 hh_m0
    by linarith

  show "out_ph_beth_cancel OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def grasp_signed_phase_def
              grasp_total_sgn_def hh_mp
    by simp

  have sel_ph45:
    "out_ph_pol45_pp OUTPUT_CERT
     = grasp_signed_phase (- (1061 / 25000)) (19 / 20) (grasp_total_sgn (pi / 4) 1 1)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def by simp
  have hph_lo:
    "- (pi / 2) < grasp_signed_phase (- (1061 / 25000)) (19 / 20) (grasp_total_sgn (pi / 4) 1 1)"
    by (rule grasp_port_and_phase_channel_separation(8)[OF
          hE hzeta hkap hdci hraw hxi0 hxi1])
  have hph_hi:
    "grasp_signed_phase (- (1061 / 25000)) (19 / 20) (grasp_total_sgn (pi / 4) 1 1) < pi / 2"
    by (rule grasp_port_and_phase_channel_separation(9)[OF
          hE hzeta hkap hdci hraw hxi0 hxi1])
  show "- (pi / 2) < out_ph_pol45_pp OUTPUT_CERT \<and> out_ph_pol45_pp OUTPUT_CERT < pi / 2"
    unfolding sel_ph45 by (rule conjI[OF hph_lo hph_hi])

  have sel_hp: "out_heyd_plus OUTPUT_CERT = eval_vertex_heydemann aktives_enc_register"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def by simp
  have sel_hm:
    "out_heyd_minus OUTPUT_CERT
     = eval_vertex_heydemann (heyd_dualpol_mirror_reg aktives_enc_register)"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_grasp_dualpol_def
              reg_grasp_kobalt_50c_def Let_def by simp

  show "7 < out_disc (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hp eval_vertex_heydemann_def heyd_disc_def
              aktives_enc_register_def c1_enc_def c2_enc_def
    by (simp add: power2_eq_square)

  show "out_disc (out_heyd_minus OUTPUT_CERT) = out_disc (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(1))
  show "out_axis_ratio_sq (out_heyd_minus OUTPUT_CERT) = out_axis_ratio_sq (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(2))
  show "out_a_sq (out_heyd_minus OUTPUT_CERT) = out_a_sq (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(7))
  show "out_b_sq (out_heyd_minus OUTPUT_CERT) = out_b_sq (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(8))
  show "out_sin_sq_delta (out_heyd_minus OUTPUT_CERT) = out_sin_sq_delta (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(3))
  show "out_u0 (out_heyd_minus OUTPUT_CERT) = out_u0 (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(5))
  show "out_v0 (out_heyd_minus OUTPUT_CERT) = - out_v0 (out_heyd_plus OUTPUT_CERT)"
    unfolding sel_hm sel_hp eval_vertex_heydemann_def select_convs
    by (rule heyd_dualpol_mirror_invariance(6))
qed

end
