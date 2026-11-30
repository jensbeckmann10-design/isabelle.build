theory Vertex_Heydemann_Slot_Dunkelfenster
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Dunkelfenster
begin

(* =========================================================================
   SCHICHT 3: ANNAHMENFREIER VERTEX-STECKPLATZ (SLOT DUNKELFENSTER - KREIS)
   ========================================================================= *)

definition TOOL_ID :: string where
  "TOOL_ID = ''vertex_heydemann_dunkelfenster''"

definition INPUT_VARS :: enc_kalib_register where
  "INPUT_VARS = reg_dunkelfenster"

definition OUTPUT_CERT :: vertex_heydemann_ausgabe where
  "OUTPUT_CERT = eval_vertex_heydemann INPUT_VARS"

theorem execute_task:
  shows "out_disc OUTPUT_CERT = 4"
    and "out_axis_ratio_sq OUTPUT_CERT = 1"
    and "out_sin_sq_delta OUTPUT_CERT = 0"
    and "out_cos_sq_delta OUTPUT_CERT = 1"
    and "0 < out_a_sq OUTPUT_CERT"
    and "out_b_sq OUTPUT_CERT = out_a_sq OUTPUT_CERT"
    and "out_lp_eps OUTPUT_CERT = eps_dunkelfenster"
proof -
  have hc0: "0 < reg_enc_c0 INPUT_VARS"
    unfolding INPUT_VARS_def by (rule dunkelfenster_circle_identities(1))
  have hcirc: "- reg_enc_c1 INPUT_VARS = 1"
    unfolding INPUT_VARS_def by (rule dunkelfenster_circle_identities(2))
  have hnoskew: "reg_enc_c2 INPUT_VARS = 0"
    unfolding INPUT_VARS_def by (rule dunkelfenster_circle_identities(3))

  show "out_disc OUTPUT_CERT = 4"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(1)[OF hc0 hcirc hnoskew])
  show "out_axis_ratio_sq OUTPUT_CERT = 1"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(2)[OF hc0 hcirc hnoskew])
  show "out_sin_sq_delta OUTPUT_CERT = 0"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(3)[OF hc0 hcirc hnoskew])
  show "out_cos_sq_delta OUTPUT_CERT = 1"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(4)[OF hc0 hcirc hnoskew])
  show "0 < out_a_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(5)[OF hc0 hcirc hnoskew])
  show "out_b_sq OUTPUT_CERT = out_a_sq OUTPUT_CERT"
    unfolding OUTPUT_CERT_def by (rule vertex_heydemann_dark_circle_cert(6)[OF hc0 hcirc hnoskew])
  show "out_lp_eps OUTPUT_CERT = eps_dunkelfenster"
    unfolding OUTPUT_CERT_def INPUT_VARS_def eval_vertex_heydemann_def reg_dunkelfenster_def
    by simp
qed

end
