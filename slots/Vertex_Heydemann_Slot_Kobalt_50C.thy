theory Vertex_Heydemann_Slot_Kobalt_50C
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Kobalt_50C
begin

(* =========================================================================
   SCHICHT 3: ANNAHMENFREIER VERTEX-STECKPLATZ (SLOT KOBALT_50C - ELLIPSE)
   ========================================================================= *)

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_heydemann_kobalt_50c''"

definition INPUT_VARS :: enc_kalib_register where
  "INPUT_VARS = reg_kobalt_50c"

definition OUTPUT_CERT :: vertex_heydemann_ausgabe where
  "OUTPUT_CERT = eval_vertex_heydemann INPUT_VARS"

theorem execute_task:
  shows "7 < out_disc OUTPUT_CERT"
    and "1 < out_axis_ratio_sq OUTPUT_CERT"
    and "0 < out_b_sq OUTPUT_CERT"
    and "out_b_sq OUTPUT_CERT < out_a_sq OUTPUT_CERT"
    and "0 < out_sin_sq_delta OUTPUT_CERT"
    and "out_cos_sq_delta OUTPUT_CERT < 1"
    and "out_sin_sq_delta OUTPUT_CERT + out_cos_sq_delta OUTPUT_CERT = 1"
    and "2 * (out_u0 OUTPUT_CERT) - (reg_enc_c2 INPUT_VARS) * (out_v0 OUTPUT_CERT) = reg_enc_c3 INPUT_VARS"
    and "- (2 * (reg_enc_c1 INPUT_VARS) * (out_v0 OUTPUT_CERT)) - (reg_enc_c2 INPUT_VARS) * (out_u0 OUTPUT_CERT) = reg_enc_c4 INPUT_VARS"
    and "out_lp_eps OUTPUT_CERT = eps_kobalt_50c"
proof -
  have hc0: "0 < reg_enc_c0 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kobalt_50c_bridge_guards(1))
  have hdisc: "0 < heyd_disc INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kobalt_50c_bridge_guards(2))
  have hfl: "7 < heyd_disc INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kobalt_50c_bridge_guards(3))
  have hell: "1 < - reg_enc_c1 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kobalt_50c_bridge_guards(4))
  have hc2_nz: "reg_enc_c2 INPUT_VARS \<noteq> 0"
    unfolding INPUT_VARS_def by (rule kobalt_50c_bridge_guards(5))

  show "7 < out_disc OUTPUT_CERT"
    unfolding OUTPUT_CERT_def eval_vertex_heydemann_def using hfl by simp
  show "1 < out_axis_ratio_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(1)[OF hc0 hdisc hell])
  show "0 < out_b_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(2)[OF hc0 hdisc hell])
  show "out_b_sq OUTPUT_CERT < out_a_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(3)[OF hc0 hdisc hell])

  have h_imp:
    "reg_enc_c2 INPUT_VARS \<noteq> 0
     \<longrightarrow> 0 < out_sin_sq_delta OUTPUT_CERT \<and> out_cos_sq_delta OUTPUT_CERT < 1"
    unfolding OUTPUT_CERT_def
    by (rule vertex_heydemann_active_ellipse_cert(5)[OF hc0 hdisc hell])
  have h_phase: "0 < out_sin_sq_delta OUTPUT_CERT \<and> out_cos_sq_delta OUTPUT_CERT < 1"
    by (rule mp[OF h_imp hc2_nz])
  show "0 < out_sin_sq_delta OUTPUT_CERT"
    by (rule conjunct1[OF h_phase])
  show "out_cos_sq_delta OUTPUT_CERT < 1"
    by (rule conjunct2[OF h_phase])
  show "out_sin_sq_delta OUTPUT_CERT + out_cos_sq_delta OUTPUT_CERT = 1"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_active_ellipse_cert(4)[OF hc0 hdisc hell])

  show "2 * (out_u0 OUTPUT_CERT) - (reg_enc_c2 INPUT_VARS) * (out_v0 OUTPUT_CERT) = reg_enc_c3 INPUT_VARS"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_universal_cert(11)[OF hc0 hdisc])
  show "- (2 * (reg_enc_c1 INPUT_VARS) * (out_v0 OUTPUT_CERT)) - (reg_enc_c2 INPUT_VARS) * (out_u0 OUTPUT_CERT) = reg_enc_c4 INPUT_VARS"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_universal_cert(12)[OF hc0 hdisc])
  show "out_lp_eps OUTPUT_CERT = eps_kobalt_50c"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_heydemann_def reg_kobalt_50c_def
    by simp
qed

end
