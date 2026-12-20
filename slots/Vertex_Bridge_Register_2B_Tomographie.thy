Zwischen dem mikroskopischen $32\times 32$-Quantenport-Slot (Werte_Uebergabe_Register_2B_Quantenport.thy und Vertex_Slot_Register_2B_Quantenport.thy) und der makroskopischen 2D-Scheibentomographie (Beth_Qudit_Tomographie_Gate.py, cpass_beth_qudit_handover.json und dem 4-Panel-Dashboard) gibt es eine exakte physikalische und algebraische Nahtstelle, über die sich beide Endpunkte ohne Änderung bestehender Dateien direkt zusammenschließen lassen.   Die 4 Pfeiler der Brücke1. Dynamische ed_shift-Hülle $\to$ globale 2B-Dyson-Polfreiheit auf dem 32er-Register: Während Werte_Uebergabe_Register_2B_Quantenport.thy den statischen Gleichgewichtsanker $\varepsilon_d = -135\text{ meV}$ nutzt, durchläuft Spintronic.py in den 33 Tomographie-Läufen dynamische Raumladungs- und Cluster-Dipolverschiebungen im Klemmfenster $|\varepsilon_d| \le 350\text{ meV}$ (am Pulsscheitel von kobalt_50c etwa $+213{,}09\text{ meV}$). Da $350 + \frac{1}{2}\cdot \frac{7}{80} < \frac{23023}{25} = 920{,}92\text{ meV}$ gilt, greift sd41_cpass_2b_dyson_pos_and_beth_silence über das gesamte dynamische Pulsfenster aller 33 Qudit-Zustände auf beiden Spin-Zuschauerzweigen ($q_0 \in \{0, 1\} \leftrightarrow \pm\text{zeeman}$).2. Landauer-$G_0$-Spinstrom (so_port_lin) $\to$ Randspannung $U_{\mathrm{cpass}}$ ($\ell = +1$) mit Farkas-Zertifikat: Auf der Stufe $\ell = +1$ liefert das Handover-JSON die drei gemessenen Pulsscheitel $U_{\mathrm{cpass}}(1, -1) = 0\ \mu\text{V}$ (Beth-Singulett), $U_{\mathrm{cpass}}(1, 0) = \frac{6287}{2000}\ \mu\text{V}$ ($3{,}1435\ \mu\text{V}$) und $U_{\mathrm{cpass}}(1, +1) = \frac{62751}{10000}\ \mu\text{V}$ ($6{,}2751\ \mu\text{V}$). Mit harter Beth-Nebenbedingung ($e_i = 0$: $c_{0,U} - c_{1,U} = 0$) liefert so_farkas_3pt_epscol_weak_duality das exakte Optimum $c_{0,U} = c_{1,U} = \frac{47093}{15000}\ \mu\text{V}$ bei $\varepsilon_U = \frac{119}{30000}\ \mu\text{V}$ ($\approx 3{,}97\text{ nV}$) und die exakte rationale Transferimpedanz$$\kappa_{\mathrm{2B\to tomo}} = \frac{c_{0,U}}{c_{0,\mathrm{so,oam}}} = \frac{47093 / 15000}{872041 / 1375} = \frac{518023}{104644920}\ \frac{\mu\text{V}}{\text{kA/m}^2} > 0,$$sodass $\kappa_{\mathrm{2B\to tomo}} \cdot \mathrm{so\_port\_lin}\ c_{0,\mathrm{so,oam}}\ c_{1,\mathrm{so,sam}}\ s_3 = \mathrm{so\_port\_lin}\ c_{0,U}\ c_{1,U}\ s_3$ für alle $s_3 \in [-1, 1]$ exakt gilt.3. Blinde 33/33-Volltomographie, elliptische Poincaré-Checks & Apertur-Cutoff auf den realen Handover-Daten: Kalibriert ausschließlich auf den 6 nichtnegativen Ankern $m \in \{0,\dots,5\}$ aus cpass_beth_qudit_handover.json, dekodiert der blinde 3-Stufen-Dekoder alle 33 gemessenen Zustände $(\ell, \sigma) \in \{-5,\dots,+5\}\times\{-1, 0, +1\}$ (einschließlich der 15 negativen OAM-Moden, der geraden Moden $\ell = \pm 2, \pm 4$ über 2D_jf_odd_mirror_antisym und der realen SMR-Störung -c1 = 14.001 bei $(\mp 4, \pm 1)$) fehlerfrei, erfüllt exakt $U(-\ell, -\sigma) = -U(\ell, \sigma)$, hält bei den drei elliptischen Poincaré-Tests ($s_3 = \pm 0{,}5$) die Fehlerschranke $< \frac{3}{1000}$ ein und trennt den Scheiben-Cutoff $r_{\mathrm{peak}}(5) = 0{,}13055\text{ m} \le 0{,}15\text{ m} < 0{,}15305\text{ m} = r_{\mathrm{peak}}(6)$.4. $32\times 32$-sd_4_1-Skalenkovarianz & Dual-Kanal-Bell-Tomographie (Panel D): Auf dem 5-Qubit-Register skaliert sd41_bell_signature_32 (kap * j_sp) kovariant gemäß $(v, w) \mapsto (\kappa^2 v, w)$, lässt den Verschränkungszeugen $\langle \mathrm{sd41\_AB}(\mathrm{bell\_W\_so})\rangle_{32} \in \{+1, -1, 0\}$ sowie die 6-Wege-Trennung aller Bell-Zustände invariant und ergänzt auf $32\times 32$ den zweiten Messkanal sd41_AB (bell_JF_op (80623249 / 1000000)) aus dem Handover-JSON.   1. Isabelle/HOL-Brückentheorie: Vertex_Bridge_Register_2B_Tomographie.thyDie Theorie importiert direkt Werte_Uebergabe_Register_2B_Quantenport sowie Vertex_Slot_Register_2B_Quantenport (7-Bit-ASCII, binärer Fallsplit $\le 6$ Fälle pro linarith-Aufruf, ohne sum32_idx-Entfaltung) und kann als eigener Subslot z. B. unter slots/register_2b_tomographie_bridge/Vertex_Bridge_Register_2B_Tomographie.thy in Toolbar_Tests/ROOT eingehängt werden:

theory Vertex_Bridge_Register_2B_Tomographie
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Werte_Uebergabe_Register_2B_Quantenport
    Vertex_Slot_Register_2B_Quantenport
begin

hide_const (open)
  Beth_Qudit_Tomographie_Bridge.TOOL_ID
  Beth_Qudit_Tomographie_Bridge.OUTPUT_CERT
  Vertex_Slot_Register_2B_Quantenport.TOOL_ID
  Vertex_Slot_Register_2B_Quantenport.INPUT_VARS
  Vertex_Slot_Register_2B_Quantenport.OUTPUT_CERT

(* =========================================================================
   BRUECKENTHEORIE: REGISTER_2B_QUANTENPORT (32x32 / CPASS 2B / LANDAUER-G0)
   <-> BETH_QUDIT_TOMOGRAPHIE_GATE (33-ZUSTANDS-HANDOVER & 2D-BELL-PORT)
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- 1. Dynamische Spintronic-ed_shift-Huelle [-350, +350] meV -> 2B-Polfreiheit --- *)

lemma r2bt_spintronic_dynamic_ed_envelope_dyson_2b_pole_free:
  fixes E ed_dyn omega mu_e kT_L kT_R_in W_base :: real and i32 :: nat
  assumes h_ed_clamp: "abs ed_dyn \<le> 350"
  shows "0 < sd41_dyson_abs_G_sq_2b E (23023 / 25) ed_dyn (7 / 80) W_base omega mu_e kT_L kT_R_in i32"
proof -
  have ht: "(0 :: real) < 23023 / 25" by simp
  have hz_abs: "abs (7 / 80 :: real) = 7 / 80" by simp
  have h_gap: "abs ed_dyn + (1 / 2) * abs (7 / 80 :: real) < 23023 / 25"
    using h_ed_clamp unfolding hz_abs by linarith
  show ?thesis
    by (rule sd41_cpass_2b_dyson_pos_and_beth_silence(1)[OF ht h_gap])
qed

(* --- 2. Landauer-zu-Randspannung Transferimpedanz & Farkas-LP auf ell = +1 --- *)

definition c0_ho_u_oam_uV :: real where "c0_ho_u_oam_uV = 47093 / 15000"
definition c1_ho_u_sam_uV :: real where "c1_ho_u_sam_uV = 47093 / 15000"
definition eps_ho_u_port_uV :: real where "eps_ho_u_port_uV = 119 / 30000"
definition kappa_2b_to_tomo_uV_per_ka :: real where
  "kappa_2b_to_tomo_uV_per_ka = 518023 / 104644920"

lemma r2bt_transimpedance_scales_2b_port_to_handover_u_cpass:
  fixes s3 :: real
  shows "0 < kappa_2b_to_tomo_uV_per_ka"
    and "kappa_2b_to_tomo_uV_per_ka * c0_so_oam_ka = c0_ho_u_oam_uV"
    and "kappa_2b_to_tomo_uV_per_ka * c1_so_sam_ka = c1_ho_u_sam_uV"
    and "kappa_2b_to_tomo_uV_per_ka * so_port_lin c0_so_oam_ka c1_so_sam_ka s3
         = so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV s3"
  unfolding kappa_2b_to_tomo_uV_per_ka_def so_port_lin_def
            c0_so_oam_ka_def c1_so_sam_ka_def
            c0_ho_u_oam_uV_def c1_ho_u_sam_uV_def
  by (simp_all add: distrib_left)

lemma ho_ell1_u_cpass_primal_7rows:
  shows "c0_ho_u_oam_uV - c1_ho_u_sam_uV = 0"
    and "0 - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV (- 1) \<le> eps_ho_u_port_uV"
    and "- eps_ho_u_port_uV \<le> 0 - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV (- 1)"
    and "(6287 / 2000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 0 \<le> eps_ho_u_port_uV"
    and "- eps_ho_u_port_uV \<le> (6287 / 2000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 0"
    and "(62751 / 10000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 1 \<le> eps_ho_u_port_uV"
    and "- eps_ho_u_port_uV \<le> (62751 / 10000) - so_port_lin c0_ho_u_oam_uV c1_ho_u_sam_uV 1"
  unfolding so_port_lin_def c0_ho_u_oam_uV_def c1_ho_u_sam_uV_def eps_ho_u_port_uV_def
  by simp_all

lemma ho_ell1_u_cpass_farkas_optimal:
  fixes c0 c1 eps :: real
  assumes hw0: "(6287 / 2000) - so_port_lin c0 c1 0 \<le> eps"
      and hw1: "c0 - c1 = 0"
      and hw2: "- eps \<le> (62751 / 10000) - so_port_lin c0 c1 1"
  shows "eps_ho_u_port_uV \<le> eps"
proof -
  let ?y0 = "2 / 3 :: real"
  let ?y1 = "1 / 3 :: real"
  let ?y2 = "1 / 3 :: real"
  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hf0_eq: "so_lp_slack 1 0 1 (6287 / 2000) c0 c1 eps = eps - ((6287 / 2000) - so_port_lin c0 c1 0)"
    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)
  have hf0: "0 \<le> so_lp_slack 1 0 1 (6287 / 2000) c0 c1 eps"
    using hw0 unfolding hf0_eq by linarith
  have hf1_eq: "so_lp_slack (- 1) 1 0 0 c0 c1 eps = - (c0 - c1)"
    unfolding so_lp_slack_def by (simp add: algebra_simps)
  have hf1: "0 \<le> so_lp_slack (- 1) 1 0 0 c0 c1 eps"
    using hw1 unfolding hf1_eq by linarith
  have hf2_eq:
    "so_lp_slack (- 1) (- 1) 1 (- (62751 / 10000)) c0 c1 eps
     = ((62751 / 10000) - so_port_lin c0 c1 1) + eps"
    unfolding so_lp_slack_def so_port_lin_def by (simp add: algebra_simps)
  have hf2: "0 \<le> so_lp_slack (- 1) (- 1) 1 (- (62751 / 10000)) c0 c1 eps"
    using hw2 unfolding hf2_eq by linarith
  have hm0: "?y0 * 1 + ?y1 * (- 1) + ?y2 * (- 1) = 0" by simp
  have hm1: "?y0 * 0 + ?y1 * 1 + ?y2 * (- 1) = 0" by simp
  have he1: "?y0 * 1 + ?y1 * 0 + ?y2 * 1 = 1" by simp
  have h_dual: "?y0 * (6287 / 2000) + ?y1 * 0 + ?y2 * (- (62751 / 10000)) \<le> eps"
    by (rule so_farkas_3pt_epscol_weak_duality[OF hy0 hy1 hy2 hm0 hm1 he1 hf0 hf1 hf2])
  have h_eq: "?y0 * (6287 / 2000) + ?y1 * 0 + ?y2 * (- (62751 / 10000)) = eps_ho_u_port_uV"
    unfolding eps_ho_u_port_uV_def by simp
  show ?thesis using h_dual unfolding h_eq .
qed

(* --- 3. 32x32-Bell-Skalenkovarianz & Dual-Kanal-Handover (U_cpass + j_front) --- *)

definition u_hel_handover_uV :: real where "u_hel_handover_uV = 6275126 / 1000000"
definition jf_hel_handover_Am2 :: real where "jf_hel_handover_Am2 = 80623249 / 1000000"

lemma mat4_bell_U_op_scale:
  fixes Rho4 :: mat4_real and kap j_sp :: real
  shows "mat4_expect Rho4 (bell_U_op (kap * j_sp)) = kap * mat4_expect Rho4 (bell_U_op j_sp)"
    and "mat4_variance Rho4 (bell_U_op (kap * j_sp)) = (kap ^ 2) * mat4_variance Rho4 (bell_U_op j_sp)"
  unfolding mat4_variance_def mat4_expect_def mat4_trace_def mat4_mul_def
            sum4_idx_def bell_U_op_def mat4_diag_def vec4_at_def
  by (simp_all add: power2_eq_square algebra_simps)

theorem sd41_32x32_bell_transimpedance_covariance:
  fixes R32 :: mat32_real and Spec8 :: mat8_real and kap j_sp jf_amp :: real
  shows "mat32_expect R32 (sd41_AB (bell_U_op (kap * j_sp)))
         = kap * mat32_expect R32 (sd41_AB (bell_U_op j_sp))"
    and "mat32_variance R32 (sd41_AB (bell_U_op (kap * j_sp)))
         = (kap ^ 2) * mat32_variance R32 (sd41_AB (bell_U_op j_sp))"
    and "sd41_bell_signature_32 (kap * j_sp) R32
         = ((kap ^ 2) * fst (sd41_bell_signature_32 j_sp