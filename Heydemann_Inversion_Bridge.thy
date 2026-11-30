theory Heydemann_Inversion_Bridge
  imports Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 1 DER 3-DATEIEN-VERTEX-ARCHITEKTUR (STATISCHE INVERSIONS-BRUECKE)
   1. Exakte algebraische Heydemann-Operatoren auf enc_kalib_register
   2. Allgemeine 6-Punkt-Farkas-Dualitaet & Minimax-Optimalitaet (5 Parameter)
   3. Universeller Kegelschnitt-, SOS- & Phasen-Zerlegungssatz (Ellipsen & Kreise)
   4. Regime-Spezialisierung: Aktive Bilayer-Ellipse vs. Dunkelfenster-Referenzkreis
   ========================================================================= *)

definition heyd_disc :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_disc reg = 4 * (- reg_enc_c1 reg) - (reg_enc_c2 reg) ^ 2"

definition heyd_axis_ratio_sq :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_axis_ratio_sq reg = - reg_enc_c1 reg"

definition heyd_sin_sq_delta :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_sin_sq_delta reg = ((reg_enc_c2 reg) ^ 2) / (4 * (- reg_enc_c1 reg))"

definition heyd_cos_sq_delta :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_cos_sq_delta reg = (heyd_disc reg) / (4 * (- reg_enc_c1 reg))"

definition heyd_u0 :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_u0 reg =
     (- (2 * reg_enc_c1 reg * reg_enc_c3 reg) + reg_enc_c2 reg * reg_enc_c4 reg)
     / heyd_disc reg"

definition heyd_v0 :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_v0 reg =
     (reg_enc_c2 reg * reg_enc_c3 reg + 2 * reg_enc_c4 reg)
     / heyd_disc reg"

definition heyd_r_eff_sq :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_r_eff_sq reg =
     reg_enc_c0 reg + (heyd_u0 reg) ^ 2
     + (- reg_enc_c1 reg) * ((heyd_v0 reg) ^ 2)
     - reg_enc_c2 reg * (heyd_u0 reg) * (heyd_v0 reg)"

definition heyd_b_semi_sq :: "enc_kalib_register \<Rightarrow> real" where
  "heyd_b_semi_sq reg = (heyd_r_eff_sq reg) / (- reg_enc_c1 reg)"

record vertex_heydemann_ausgabe =
  out_disc          :: real
  out_axis_ratio_sq :: real
  out_sin_sq_delta  :: real
  out_cos_sq_delta  :: real
  out_u0            :: real
  out_v0            :: real
  out_a_sq          :: real
  out_b_sq          :: real
  out_lp_eps        :: real

definition eval_vertex_heydemann :: "enc_kalib_register \<Rightarrow> vertex_heydemann_ausgabe" where
  "eval_vertex_heydemann reg = \<lparr>
     out_disc          = heyd_disc reg,
     out_axis_ratio_sq = heyd_axis_ratio_sq reg,
     out_sin_sq_delta  = heyd_sin_sq_delta reg,
     out_cos_sq_delta  = heyd_cos_sq_delta reg,
     out_u0            = heyd_u0 reg,
     out_v0            = heyd_v0 reg,
     out_a_sq          = heyd_r_eff_sq reg,
     out_b_sq          = heyd_b_semi_sq reg,
     out_lp_eps        = reg_enc_eps reg \<rparr>"

(* --- Allgemeine 6-Punkt-Farkas-Dualitaet fuer 5-Parameter-Heydemann-Fits --- *)

definition heyd_lin_slack ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "heyd_lin_slack a0 a1 a2 a3 a4 rhs c0 c1 c2 c3 c4 eps =
     a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + a4 * c4 + eps - rhs"

lemma weight_heyd_lin_slack:
  fixes y a0 a1 a2 a3 a4 rhs c0 c1 c2 c3 c4 eps :: real
  shows "y * heyd_lin_slack a0 a1 a2 a3 a4 rhs c0 c1 c2 c3 c4 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * a2) * c2
         + (y * a3) * c3 + (y * a4) * c4 + y * eps - y * rhs"
  unfolding heyd_lin_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma farkas_6pt_heydemann_algebraic_id:
  fixes y0 y1 y2 y3 y4 y5 :: real
    and a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 :: real
    and a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 :: real
    and a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 :: real
    and a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 :: real
    and a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 :: real
    and a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 :: real
    and c0 c1 c2 c3 c4 eps :: real
  assumes hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 + y5 * a0_5 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 + y5 * a1_5 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 + y5 * a2_5 = 0"
    and hm3: "y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 + y5 * a3_5 = 0"
    and hm4: "y0 * a4_0 + y1 * a4_1 + y2 * a4_2 + y3 * a4_3 + y4 * a4_4 + y5 * a4_5 = 0"
    and hnorm: "y0 + y1 + y2 + y3 + y4 + y5 = 1"
  shows "y0 * heyd_lin_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps
       + y1 * heyd_lin_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps
       + y2 * heyd_lin_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps
       + y3 * heyd_lin_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps
       + y4 * heyd_lin_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps
       + y5 * heyd_lin_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps
       = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 + y4 * rhs4 + y5 * rhs5)"
proof -
  have hc0:
    "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
     + (y3 * a0_3) * c0 + (y4 * a0_4) * c0 + (y5 * a0_5) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
          + (y3 * a0_3) * c0 + (y4 * a0_4) * c0 + (y5 * a0_5) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 + y5 * a0_5) * c0"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm0 by simp
    finally show ?thesis .
  qed
  have hc1:
    "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1
     + (y3 * a1_3) * c1 + (y4 * a1_4) * c1 + (y5 * a1_5) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1
          + (y3 * a1_3) * c1 + (y4 * a1_4) * c1 + (y5 * a1_5) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 + y5 * a1_5) * c1"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm1 by simp
    finally show ?thesis .
  qed
  have hc2:
    "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2
     + (y3 * a2_3) * c2 + (y4 * a2_4) * c2 + (y5 * a2_5) * c2 = 0"
  proof -
    have "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2
          + (y3 * a2_3) * c2 + (y4 * a2_4) * c2 + (y5 * a2_5) * c2
          = (y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 + y5 * a2_5) * c2"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm2 by simp
    finally show ?thesis .
  qed
  have hc3:
    "(y0 * a3_0) * c3 + (y1 * a3_1) * c3 + (y2 * a3_2) * c3
     + (y3 * a3_3) * c3 + (y4 * a3_4) * c3 + (y5 * a3_5) * c3 = 0"
  proof -
    have "(y0 * a3_0) * c3 + (y1 * a3_1) * c3 + (y2 * a3_2) * c3
          + (y3 * a3_3) * c3 + (y4 * a3_4) * c3 + (y5 * a3_5) * c3
          = (y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 + y5 * a3_5) * c3"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm3 by simp
    finally show ?thesis .
  qed
  have hc4:
    "(y0 * a4_0) * c4 + (y1 * a4_1) * c4 + (y2 * a4_2) * c4
     + (y3 * a4_3) * c4 + (y4 * a4_4) * c4 + (y5 * a4_5) * c4 = 0"
  proof -
    have "(y0 * a4_0) * c4 + (y1 * a4_1) * c4 + (y2 * a4_2) * c4
          + (y3 * a4_3) * c4 + (y4 * a4_4) * c4 + (y5 * a4_5) * c4
          = (y0 * a4_0 + y1 * a4_1 + y2 * a4_2 + y3 * a4_3 + y4 * a4_4 + y5 * a4_5) * c4"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm4 by simp
    finally show ?thesis .
  qed
  have heps: "y0 * eps + y1 * eps + y2 * eps + y3 * eps + y4 * eps + y5 * eps = eps"
  proof -
    have "y0 * eps + y1 * eps + y2 * eps + y3 * eps + y4 * eps + y5 * eps
          = (y0 + y1 + y2 + y3 + y4 + y5) * eps"
      by (simp add: distrib_right)
    also have "... = eps" unfolding hnorm by simp
    finally show ?thesis .
  qed
  show ?thesis
    unfolding weight_heyd_lin_slack
    using hc0 hc1 hc2 hc3 hc4 heps by linarith
qed

lemma farkas_6pt_heydemann_weak_duality:
  fixes y0 y1 y2 y3 y4 y5 :: real
    and a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 :: real
    and a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 :: real
    and a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 :: real
    and a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 :: real
    and a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 :: real
    and a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 :: real
    and c0 c1 c2 c3 c4 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3" "0 \<le> y4" "0 \<le> y5"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 + y5 * a0_5 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 + y5 * a1_5 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 + y5 * a2_5 = 0"
    and hm3: "y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 + y5 * a3_5 = 0"
    and hm4: "y0 * a4_0 + y1 * a4_1 + y2 * a4_2 + y3 * a4_3 + y4 * a4_4 + y5 * a4_5 = 0"
    and hnorm: "y0 + y1 + y2 + y3 + y4 + y5 = 1"
    and hfeas:
      "0 \<le> heyd_lin_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps"
      "0 \<le> heyd_lin_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps"
      "0 \<le> heyd_lin_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps"
      "0 \<le> heyd_lin_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps"
      "0 \<le> heyd_lin_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps"
      "0 \<le> heyd_lin_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps"
  shows "y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 + y4 * rhs4 + y5 * rhs5 \<le> eps"
proof -
  have p0: "0 \<le> y0 * heyd_lin_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(1) hfeas(1)])
  have p1: "0 \<le> y1 * heyd_lin_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(2) hfeas(2)])
  have p2: "0 \<le> y2 * heyd_lin_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(3) hfeas(3)])
  have p3: "0 \<le> y3 * heyd_lin_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(4) hfeas(4)])
  have p4: "0 \<le> y4 * heyd_lin_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(5) hfeas(5)])
  have p5: "0 \<le> y5 * heyd_lin_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps"
    by (rule mult_nonneg_nonneg[OF hy(6) hfeas(6)])
  have fid:
    "y0 * heyd_lin_slack a0_0 a1_0 a2_0 a3_0 a4_0 rhs0 c0 c1 c2 c3 c4 eps
     + y1 * heyd_lin_slack a0_1 a1_1 a2_1 a3_1 a4_1 rhs1 c0 c1 c2 c3 c4 eps
     + y2 * heyd_lin_slack a0_2 a1_2 a2_2 a3_2 a4_2 rhs2 c0 c1 c2 c3 c4 eps
     + y3 * heyd_lin_slack a0_3 a1_3 a2_3 a3_3 a4_3 rhs3 c0 c1 c2 c3 c4 eps
     + y4 * heyd_lin_slack a0_4 a1_4 a2_4 a3_4 a4_4 rhs4 c0 c1 c2 c3 c4 eps
     + y5 * heyd_lin_slack a0_5 a1_5 a2_5 a3_5 a4_5 rhs5 c0 c1 c2 c3 c4 eps
     = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 + y4 * rhs4 + y5 * rhs5)"
    by (rule farkas_6pt_heydemann_algebraic_id[OF hm0 hm1 hm2 hm3 hm4 hnorm])
  show ?thesis
    using p0 p1 p2 p3 p4 p5 fid by linarith
qed

(* --- Divisionsfreie Ring- & SOS-Identitaeten der Heydemann-Inversion --- *)

lemma h4_real_expand:
  fixes x :: real
  shows "4 * x = (x + x) + (x + x)"
proof -
  have "4 * x = (2 :: real) * (2 * x)" by simp
  also have "... = (x + x) + (x + x)" unfolding mult_2 ..
  finally show ?thesis .
qed

lemma linear_comb_div_same:
  fixes p a q b d :: real
  shows "p * (a / d) - q * (b / d) = (p * a - q * b) / d"
    and "- (p * (b / d)) - q * (a / d) = (- (p * b) - q * a) / d"
  by (simp_all add: diff_divide_distrib)

lemma heyd_quadratic_sos_identity:
  fixes du dv c1 c2 :: real
  shows "du ^ 2 - c2 * du * dv + (- c1) * (dv ^ 2)
         = (du - (c2 / 2) * dv) ^ 2 + ((4 * (- c1) - c2 ^ 2) / 4) * (dv ^ 2)"
proof -
  have poly4:
    "4 * (du ^ 2 - c2 * du * dv + (- c1) * (dv ^ 2))
     = (2 * du - c2 * dv) ^ 2 + (4 * (- c1) - c2 ^ 2) * (dv ^ 2)"
    unfolding power2_eq_square h4_real_expand mult_2
    by (simp add: algebra_simps)
  have sq_div:
    "(du - (c2 / 2) * dv) ^ 2 = ((2 * du - c2 * dv) ^ 2) / 4"
  proof -
    have step1: "du - (c2 / 2) * dv = (2 * du - c2 * dv) / 2"
      by (simp add: diff_divide_distrib)
    have two_sq: "(2 :: real) ^ 2 = 4"
      by (simp add: power2_eq_square)
    show ?thesis
      unfolding step1 power_divide two_sq ..
  qed
  have term2_div:
    "((4 * (- c1) - c2 ^ 2) / 4) * (dv ^ 2)
     = ((4 * (- c1) - c2 ^ 2) * (dv ^ 2)) / 4"
    by (rule times_divide_eq_left)
  have rhs4:
    "(du - (c2 / 2) * dv) ^ 2 + ((4 * (- c1) - c2 ^ 2) / 4) * (dv ^ 2)
     = ((2 * du - c2 * dv) ^ 2 + (4 * (- c1) - c2 ^ 2) * (dv ^ 2)) / 4"
    unfolding sq_div term2_div
    by (rule add_divide_distrib[symmetric])
  show ?thesis
    unfolding rhs4 poly4[symmetric] by simp
qed

(* =========================================================================
   3. UNIVERSELLER KEGELSCHNITT-, SOS- & PHASEN-ZERLEGUNGSSATZ
   Beweist Mittelpunktsgleichungen, verschobene Kegelschnittform,
   sin^2(delta) + cos^2(delta) = 1 sowie 0 < a^2 und 0 < b^2 rein symbolisch
   ueber die Quadratsummen-Zerlegung (ohne 27-stellige Zaehler auszuquadrieren).
   ========================================================================= *)

lemma heyd_center_linear_system:
  fixes reg :: enc_kalib_register
  assumes hdisc: "0 < heyd_disc reg"
  shows "2 * (heyd_u0 reg) - (reg_enc_c2 reg) * (heyd_v0 reg) = reg_enc_c3 reg"
    and "- (2 * (reg_enc_c1 reg) * (heyd_v0 reg)) - (reg_enc_c2 reg) * (heyd_u0 reg) = reg_enc_c4 reg"
proof -
  let ?c1 = "reg_enc_c1 reg"
  let ?c2 = "reg_enc_c2 reg"
  let ?c3 = "reg_enc_c3 reg"
  let ?c4 = "reg_enc_c4 reg"
  let ?D  = "heyd_disc reg"
  let ?a  = "- (2 * ?c1 * ?c3) + ?c2 * ?c4"
  let ?b  = "?c2 * ?c3 + 2 * ?c4"

  have hD_neq: "?D \<noteq> 0"
    using hdisc by linarith

  have s1: "2 * (?a / ?D) - ?c2 * (?b / ?D) = (2 * ?a - ?c2 * ?b) / ?D"
    by (rule linear_comb_div_same(1))
  have num1: "2 * ?a - ?c2 * ?b = ?c3 * ?D"
    unfolding heyd_disc_def power2_eq_square h4_real_expand mult_2
    by (simp add: algebra_simps)
  have "(2 * ?a - ?c2 * ?b) / ?D = (?c3 * ?D) / ?D"
    unfolding num1 ..
  also have "... = ?c3"
    by (rule nonzero_mult_div_cancel_right[OF hD_neq])
  finally show "2 * (heyd_u0 reg) - ?c2 * (heyd_v0 reg) = ?c3"
    unfolding heyd_u0_def heyd_v0_def s1 .

  have s2: "- ((2 * ?c1) * (?b / ?D)) - ?c2 * (?a / ?D) = (- ((2 * ?c1) * ?b) - ?c2 * ?a) / ?D"
    by (rule linear_comb_div_same(2))
  have num2: "- ((2 * ?c1) * ?b) - ?c2 * ?a = ?c4 * ?D"
    unfolding heyd_disc_def power2_eq_square h4_real_expand mult_2
    by (simp add: algebra_simps)
  have "(- ((2 * ?c1) * ?b) - ?c2 * ?a) / ?D = (?c4 * ?D) / ?D"
    unfolding num2 ..
  also have "... = ?c4"
    by (rule nonzero_mult_div_cancel_right[OF hD_neq])
  finally show "- (2 * ?c1 * (heyd_v0 reg)) - ?c2 * (heyd_u0 reg) = ?c4"
    unfolding heyd_u0_def heyd_v0_def s2 .
qed

lemma heyd_shifted_conic_residual:
  fixes reg :: enc_kalib_register
    and u v :: real
  assumes hdisc: "0 < heyd_disc reg"
  shows "(u - heyd_u0 reg) ^ 2
         - (reg_enc_c2 reg) * (u - heyd_u0 reg) * (v - heyd_v0 reg)
         + (- reg_enc_c1 reg) * ((v - heyd_v0 reg) ^ 2)
         - heyd_r_eff_sq reg
         = u ^ 2 - (reg_enc_c0 reg + (reg_enc_c1 reg) * (v ^ 2)
                    + (reg_enc_c2 reg) * u * v
                    + (reg_enc_c3 reg) * u + (reg_enc_c4 reg) * v)"
proof -
  have eq_c3: "reg_enc_c3 reg = 2 * (heyd_u0 reg) - (reg_enc_c2 reg) * (heyd_v0 reg)"
    using heyd_center_linear_system(1)[OF hdisc] by simp
  have eq_c4: "reg_enc_c4 reg = - (2 * (reg_enc_c1 reg) * (heyd_v0 reg)) - (reg_enc_c2 reg) * (heyd_u0 reg)"
    using heyd_center_linear_system(2)[OF hdisc] by simp
  show ?thesis
    unfolding heyd_r_eff_sq_def eq_c3 eq_c4 power2_eq_square mult_2
    by (simp add: algebra_simps)
qed

lemma heyd_r_eff_sq_sos_decomposition:
  fixes reg :: enc_kalib_register
  shows "heyd_r_eff_sq reg
         = reg_enc_c0 reg
           + (heyd_u0 reg - ((reg_enc_c2 reg) / 2) * (heyd_v0 reg)) ^ 2
           + ((heyd_disc reg) / 4) * ((heyd_v0 reg) ^ 2)"
proof -
  let ?u0 = "heyd_u0 reg"
  let ?v0 = "heyd_v0 reg"
  let ?c1 = "reg_enc_c1 reg"
  let ?c2 = "reg_enc_c2 reg"
  have rearrange:
    "reg_enc_c0 reg + ?u0 ^ 2 + (- ?c1) * (?v0 ^ 2) - ?c2 * ?u0 * ?v0
     = reg_enc_c0 reg + (?u0 ^ 2 - ?c2 * ?u0 * ?v0 + (- ?c1) * (?v0 ^ 2))"
    by linarith
  have sos:
    "?u0 ^ 2 - ?c2 * ?u0 * ?v0 + (- ?c1) * (?v0 ^ 2)
     = (?u0 - (?c2 / 2) * ?v0) ^ 2 + ((heyd_disc reg) / 4) * (?v0 ^ 2)"
    unfolding heyd_disc_def
    by (rule heyd_quadratic_sos_identity)
  show ?thesis
    unfolding heyd_r_eff_sq_def rearrange sos by linarith
qed

theorem vertex_heydemann_universal_cert:
  fixes reg :: enc_kalib_register
  assumes hc0: "0 < reg_enc_c0 reg"
    and hdisc: "0 < heyd_disc reg"
  defines "out \<equiv> eval_vertex_heydemann reg"
  shows "0 < out_disc out"
    and "0 < out_axis_ratio_sq out"
    and "0 \<le> out_sin_sq_delta out"
    and "out_sin_sq_delta out < 1"
    and "0 < out_cos_sq_delta out"
    and "out_cos_sq_delta out \<le> 1"
    and "out_sin_sq_delta out + out_cos_sq_delta out = 1"
    and "0 < out_a_sq out"
    and "0 < out_b_sq out"
    and "reg_enc_c0 reg \<le> out_a_sq out"
    and "2 * (out_u0 out) - (reg_enc_c2 reg) * (out_v0 out) = reg_enc_c3 reg"
    and "- (2 * (reg_enc_c1 reg) * (out_v0 out)) - (reg_enc_c2 reg) * (out_u0 out) = reg_enc_c4 reg"
proof -
  have eq_disc: "out_disc out = heyd_disc reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_ax: "out_axis_ratio_sq out = heyd_axis_ratio_sq reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_sin: "out_sin_sq_delta out = heyd_sin_sq_delta reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_cos: "out_cos_sq_delta out = heyd_cos_sq_delta reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_u0: "out_u0 out = heyd_u0 reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_v0: "out_v0 out = heyd_v0 reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_a: "out_a_sq out = heyd_r_eff_sq reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_b: "out_b_sq out = heyd_b_semi_sq reg"
    unfolding out_def eval_vertex_heydemann_def by simp

  have hc2_nn: "0 \<le> (reg_enc_c2 reg) ^ 2" by simp
  have h4c1_pos: "0 < 4 * (- reg_enc_c1 reg)"
    using hdisc hc2_nn unfolding heyd_disc_def by linarith
  have h4c1_neq: "4 * (- reg_enc_c1 reg) \<noteq> 0"
    using h4c1_pos by linarith
  have hc1_pos: "0 < - reg_enc_c1 reg"
    using h4c1_pos by linarith

  show "0 < out_disc out"
    unfolding eq_disc by (rule hdisc)
  show "0 < out_axis_ratio_sq out"
    unfolding eq_ax heyd_axis_ratio_sq_def by (rule hc1_pos)

  have pyth_sum: "heyd_sin_sq_delta reg + heyd_cos_sq_delta reg = 1"
  proof -
    have num_id: "(reg_enc_c2 reg) ^ 2 + heyd_disc reg = 4 * (- reg_enc_c1 reg)"
      unfolding heyd_disc_def by linarith
    have "heyd_sin_sq_delta reg + heyd_cos_sq_delta reg
          = ((reg_enc_c2 reg) ^ 2 + heyd_disc reg) / (4 * (- reg_enc_c1 reg))"
      unfolding heyd_sin_sq_delta_def heyd_cos_sq_delta_def
      by (rule add_divide_distrib[symmetric])
    also have "... = (4 * (- reg_enc_c1 reg)) / (4 * (- reg_enc_c1 reg))"
      unfolding num_id ..
    also have "... = 1"
      by (rule divide_self[OF h4c1_neq])
    finally show ?thesis .
  qed

  have hsin_nn: "0 \<le> heyd_sin_sq_delta reg"
  proof (cases "(reg_enc_c2 reg) ^ 2 = 0")
    case True
    then show ?thesis unfolding heyd_sin_sq_delta_def by simp
  next
    case False
    have hc2_pos: "0 < (reg_enc_c2 reg) ^ 2"
      using hc2_nn False by linarith
    have "0 < heyd_sin_sq_delta reg"
      unfolding heyd_sin_sq_delta_def by (rule divide_pos_pos[OF hc2_pos h4c1_pos])
    then show ?thesis by linarith
  qed

  have hcos_pos: "0 < heyd_cos_sq_delta reg"
    unfolding heyd_cos_sq_delta_def by (rule divide_pos_pos[OF hdisc h4c1_pos])

  show "0 \<le> out_sin_sq_delta out"
    unfolding eq_sin by (rule hsin_nn)
  show "out_sin_sq_delta out < 1"
    unfolding eq_sin using pyth_sum hcos_pos by linarith
  show "0 < out_cos_sq_delta out"
    unfolding eq_cos by (rule hcos_pos)
  show "out_cos_sq_delta out \<le> 1"
    unfolding eq_cos using pyth_sum hsin_nn by linarith
  show "out_sin_sq_delta out + out_cos_sq_delta out = 1"
    unfolding eq_sin eq_cos by (rule pyth_sum)

  have h4_pos: "(0 :: real) < 4" by simp
  have hd4_pos: "0 < (heyd_disc reg) / 4"
    by (rule divide_pos_pos[OF hdisc h4_pos])
  have hd4_nn: "0 \<le> (heyd_disc reg) / 4"
    using hd4_pos by linarith
  have hv0_sq_nn: "0 \<le> (heyd_v0 reg) ^ 2" by simp
  have hterm1_nn: "0 \<le> (heyd_u0 reg - ((reg_enc_c2 reg) / 2) * (heyd_v0 reg)) ^ 2" by simp
  have hterm2_nn: "0 \<le> ((heyd_disc reg) / 4) * ((heyd_v0 reg) ^ 2)"
    by (rule mult_nonneg_nonneg[OF hd4_nn hv0_sq_nn])
  have ha_ge_c0: "reg_enc_c0 reg \<le> heyd_r_eff_sq reg"
    unfolding heyd_r_eff_sq_sos_decomposition
    using hterm1_nn hterm2_nn by linarith
  have ha_pos: "0 < heyd_r_eff_sq reg"
    using hc0 ha_ge_c0 by linarith
  have hb_pos: "0 < heyd_b_semi_sq reg"
    unfolding heyd_b_semi_sq_def
    by (rule divide_pos_pos[OF ha_pos hc1_pos])

  show "0 < out_a_sq out"
    unfolding eq_a by (rule ha_pos)
  show "0 < out_b_sq out"
    unfolding eq_b by (rule hb_pos)
  show "reg_enc_c0 reg \<le> out_a_sq out"
    unfolding eq_a by (rule ha_ge_c0)
  show "2 * (out_u0 out) - (reg_enc_c2 reg) * (out_v0 out) = reg_enc_c3 reg"
    unfolding eq_u0 eq_v0 by (rule heyd_center_linear_system(1)[OF hdisc])
  show "- (2 * (reg_enc_c1 reg) * (out_v0 out)) - (reg_enc_c2 reg) * (out_u0 out) = reg_enc_c4 reg"
    unfolding eq_u0 eq_v0 by (rule heyd_center_linear_system(2)[OF hdisc])
qed

(* =========================================================================
   4. REGIME-SPEZIALISIERUNG: AKTIVE BILAYER-ELLIPSE VS. REFERENZKREIS
   ========================================================================= *)

(* Regime A: Aktiver Bilayer-Puls (1 < -c1 erzwingt strikt 0 < b^2 < a^2) *)
theorem vertex_heydemann_active_ellipse_cert:
  fixes reg :: enc_kalib_register
  assumes hc0: "0 < reg_enc_c0 reg"
    and hdisc: "0 < heyd_disc reg"
    and hellipse: "1 < - reg_enc_c1 reg"
  defines "out \<equiv> eval_vertex_heydemann reg"
  shows "1 < out_axis_ratio_sq out"
    and "0 < out_b_sq out"
    and "out_b_sq out < out_a_sq out"
    and "out_sin_sq_delta out + out_cos_sq_delta out = 1"
    and "reg_enc_c2 reg \<noteq> 0 \<longrightarrow> 0 < out_sin_sq_delta out \<and> out_cos_sq_delta out < 1"
proof -
  let ?a2 = "heyd_r_eff_sq reg"
  let ?r2 = "- reg_enc_c1 reg"

  have eq_ax: "out_axis_ratio_sq out = ?r2"
    unfolding out_def eval_vertex_heydemann_def heyd_axis_ratio_sq_def by simp
  have eq_sin: "out_sin_sq_delta out = heyd_sin_sq_delta reg"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_a: "out_a_sq out = ?a2"
    unfolding out_def eval_vertex_heydemann_def by simp
  have eq_b: "out_b_sq out = ?a2 / ?r2"
    unfolding out_def eval_vertex_heydemann_def heyd_b_semi_sq_def by simp

  show "1 < out_axis_ratio_sq out"
    unfolding eq_ax by (rule hellipse)
  show hb_out_pos: "0 < out_b_sq out"
    unfolding out_def by (rule vertex_heydemann_universal_cert(9)[OF hc0 hdisc])

  have hb_pos: "0 < ?a2 / ?r2"
    using hb_out_pos unfolding eq_b .
  have hr_pos: "0 < ?r2"
    using hellipse by linarith
  have hr_neq: "?r2 \<noteq> 0"
    using hr_pos by linarith
  have h_mul: "(?a2 / ?r2) * 1 < (?a2 / ?r2) * ?r2"
    by (rule mult_strict_left_mono[OF hellipse hb_pos])
  have h_cancel: "(?a2 / ?r2) * ?r2 = ?a2"
  proof -
    have "(?a2 / ?r2) * ?r2 = (?a2 * ?r2) / ?r2"
      by (rule times_divide_eq_left)
    also have "... = ?a2"
      by (rule nonzero_mult_div_cancel_right[OF hr_neq])
    finally show ?thesis .
  qed
  show "out_b_sq out < out_a_sq out"
    unfolding eq_b eq_a using h_mul unfolding mult_1_right h_cancel .

  show hsum: "out_sin_sq_delta out + out_cos_sq_delta out = 1"
    unfolding out_def by (rule vertex_heydemann_universal_cert(7)[OF hc0 hdisc])

  show "reg_enc_c2 reg \<noteq> 0 \<longrightarrow> 0 < out_sin_sq_delta out \<and> out_cos_sq_delta out < 1"
  proof
    assume hc2_nz: "reg_enc_c2 reg \<noteq> 0"
    have hc2_sq_pos: "0 < (reg_enc_c2 reg) ^ 2"
      using hc2_nz by simp
    have h4_pos: "(0 :: real) < 4" by simp
    have h4r_pos: "0 < 4 * ?r2"
      by (rule mult_pos_pos[OF h4_pos hr_pos])
    have hsin_pos: "0 < out_sin_sq_delta out"
      unfolding eq_sin heyd_sin_sq_delta_def
      by (rule divide_pos_pos[OF hc2_sq_pos h4r_pos])
    have hcos_lt1: "out_cos_sq_delta out < 1"
      using hsin_pos hsum by linarith
    show "0 < out_sin_sq_delta out \<and> out_cos_sq_delta out < 1"
      by (rule conjI[OF hsin_pos hcos_lt1])
  qed
qed

(* Regime B: Dunkelfenster-Referenzkreis (-c1 = 1 und c2 = 0 erzwingen a^2 = b^2, sin^2 delta = 0) *)
theorem vertex_heydemann_dark_circle_cert:
  fixes reg :: enc_kalib_register
  assumes hc0: "0 < reg_enc_c0 reg"
    and hcircle: "- reg_enc_c1 reg = 1"
    and hnoskew: "reg_enc_c2 reg = 0"
  defines "out \<equiv> eval_vertex_heydemann reg"
  shows "out_disc out = 4"
    and "out_axis_ratio_sq out = 1"
    and "out_sin_sq_delta out = 0"
    and "out_cos_sq_delta out = 1"
    and "0 < out_a_sq out"
    and "out_b_sq out = out_a_sq out"
proof -
  have hdisc_eq4: "heyd_disc reg = 4"
    unfolding heyd_disc_def hcircle hnoskew by simp
  have hdisc_pos: "0 < heyd_disc reg"
    unfolding hdisc_eq4 by simp

  show "out_disc out = 4"
    unfolding out_def eval_vertex_heydemann_def hdisc_eq4 by simp
  show "out_axis_ratio_sq out = 1"
    unfolding out_def eval_vertex_heydemann_def heyd_axis_ratio_sq_def hcircle by simp
  show "out_sin_sq_delta out = 0"
    unfolding out_def eval_vertex_heydemann_def heyd_sin_sq_delta_def hnoskew by simp
  show "out_cos_sq_delta out = 1"
    unfolding out_def eval_vertex_heydemann_def heyd_cos_sq_delta_def hdisc_eq4 hcircle by simp
  show "0 < out_a_sq out"
    unfolding out_def by (rule vertex_heydemann_universal_cert(8)[OF hc0 hdisc_pos])
  show "out_b_sq out = out_a_sq out"
    unfolding out_def eval_vertex_heydemann_def heyd_b_semi_sq_def hcircle by simp
qed

(* Soforttest auf aktives_enc_register aus Spintronic_Sammeltheorie *)
corollary heydemann_bridge_aktives_register_check:
  defines "out_akt \<equiv> eval_vertex_heydemann aktives_enc_register"
  shows "1 < out_axis_ratio_sq out_akt"
    and "0 < out_b_sq out_akt"
    and "out_b_sq out_akt < out_a_sq out_akt"
    and "0 < out_sin_sq_delta out_akt"
    and "out_cos_sq_delta out_akt < 1"
    and "out_sin_sq_delta out_akt + out_cos_sq_delta out_akt = 1"
proof -
  have hc0: "0 < reg_enc_c0 aktives_enc_register"
    unfolding aktives_enc_register_def c0_enc_def by simp
  have hdisc: "0 < heyd_disc aktives_enc_register"
    unfolding heyd_disc_def aktives_enc_register_def c1_enc_def c2_enc_def
    by (simp add: power2_eq_square)
  have hell: "1 < - reg_enc_c1 aktives_enc_register"
    unfolding aktives_enc_register_def c1_enc_def by simp
  have hc2_nz: "reg_enc_c2 aktives_enc_register \<noteq> 0"
    unfolding aktives_enc_register_def c2_enc_def by simp

  show "1 < out_axis_ratio_sq out_akt"
    unfolding out_akt_def by (rule vertex_heydemann_active_ellipse_cert(1)[OF hc0 hdisc hell])
  show "0 < out_b_sq out_akt"
    unfolding out_akt_def by (rule vertex_heydemann_active_ellipse_cert(2)[OF hc0 hdisc hell])
  show "out_b_sq out_akt < out_a_sq out_akt"
    unfolding out_akt_def by (rule vertex_heydemann_active_ellipse_cert(3)[OF hc0 hdisc hell])

  have h5: "reg_enc_c2 aktives_enc_register \<noteq> 0
            \<longrightarrow> 0 < out_sin_sq_delta out_akt \<and> out_cos_sq_delta out_akt < 1"
    unfolding out_akt_def by (rule vertex_heydemann_active_ellipse_cert(5)[OF hc0 hdisc hell])
  have h_both: "0 < out_sin_sq_delta out_akt \<and> out_cos_sq_delta out_akt < 1"
    by (rule mp[OF h5 hc2_nz])
  show "0 < out_sin_sq_delta out_akt"
    by (rule conjunct1[OF h_both])
  show "out_cos_sq_delta out_akt < 1"
    by (rule conjunct2[OF h_both])
  show "out_sin_sq_delta out_akt + out_cos_sq_delta out_akt = 1"
    unfolding out_akt_def by (rule vertex_heydemann_active_ellipse_cert(4)[OF hc0 hdisc hell])
qed

end