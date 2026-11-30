theory Vertex_Heydemann_Slot_Kryo_80K
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Kryo_80K
begin

(* =========================================================================
   SCHICHT 3: ANNAHMENFREIER VERTEX-STECKPLATZ (SLOT KRYO_80K - ELLIPSE)
   ========================================================================= *)

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_heydemann_kryo_80k''"

definition INPUT_VARS :: enc_kalib_register where
  "INPUT_VARS = reg_kryo_80k"

definition OUTPUT_CERT :: vertex_heydemann_ausgabe where
  "OUTPUT_CERT = eval_vertex_heydemann INPUT_VARS"

theorem execute_task:
  shows "4 < out_disc OUTPUT_CERT"
    and "1 < out_axis_ratio_sq OUTPUT_CERT"
    and "0 < out_b_sq OUTPUT_CERT"
    and "out_b_sq OUTPUT_CERT < out_a_sq OUTPUT_CERT"
    and "0 < out_sin_sq_delta OUTPUT_CERT"
    and "out_cos_sq_delta OUTPUT_CERT < 1"
    and "out_sin_sq_delta OUTPUT_CERT + out_cos_sq_delta OUTPUT_CERT = 1"
    and "2 * (out_u0 OUTPUT_CERT) - (reg_enc_c2 INPUT_VARS) * (out_v0 OUTPUT_CERT) = reg_enc_c3 INPUT_VARS"
    and "- (2 * (reg_enc_c1 INPUT_VARS) * (out_v0 OUTPUT_CERT)) - (reg_enc_c2 INPUT_VARS) * (out_u0 OUTPUT_CERT) = reg_enc_c4 INPUT_VARS"
    and "out_lp_eps OUTPUT_CERT = eps_kryo_80k"
proof -
  have hc0: "0 < reg_enc_c0 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kryo_80k_bridge_guards(1))
  have hdisc: "0 < heyd_disc INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kryo_80k_bridge_guards(2))
  have hfl: "4 < heyd_disc INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kryo_80k_bridge_guards(3))
  have hell: "1 < - reg_enc_c1 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule kryo_80k_bridge_guards(4))
  have hc2_nz: "reg_enc_c2 INPUT_VARS \<noteq> 0"
    unfolding INPUT_VARS_def by (rule kryo_80k_bridge_guards(5))

  show "4 < out_disc OUTPUT_CERT"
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
  show "out_lp_eps OUTPUT_CERT = eps_kryo_80k"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_heydemann_def reg_kryo_80k_def
    by simp
qed

end
