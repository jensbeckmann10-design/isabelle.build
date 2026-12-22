theory Holstermann_Four_Rail_Arithmetic_Bridge
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Co_Ir_Four_Rail_Lockin_Bus_Bridge
begin

(* =========================================================================
   THEORIE 2 VON 3 (BAUSTEIN 3): ANALOGER 4-SCHIENEN-RECHEN- & ReLU-COMPILER
   Formale Isabelle/HOL-Bruecke zu holstermann_4rail_arithmetic.py (Schritt 3/4):
     1. Ein-Takt-Diodenkruemmung sigma_h(u) ~ u^2 (Lemma 6.2) & Farkas-Zertifikat
     2. Ein-Takt-4-Quadranten-Multiplizierer x * y (Lemma 6.3) auf (S_1, S_2)
     3. Ein-Takt-(3+1)-Kachel vs. Breite-2-Flaschenhals (Farkas-Trennung > 58x)
     4. Ein-Takt-Schwellen- & Reinheitsabgriff (Bruecke zu Schritt 4 / M_bob)
     5. Zeitmultiplex-Operationen: Theorem 1.12 (S_3-Summierer), Theorem 1.11
        (3-Kachel-Breite-3-Faltung) & Lemma-6.5-Taktbudget (45x8 / 87 Takte).
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- 1. Ein-Takt-Diodenkruemmung sigma_h(u) ~ u^2 & Farkas-Zertifikat --- *)

definition holst_diff2_quad :: "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "holst_diff2_quad rho alpha_dT hu =
     rho (alpha_dT + hu) - 2 * rho alpha_dT + rho (alpha_dT - hu)"

definition holst_diode_sigma_h_cal ::
  "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "holst_diode_sigma_h_cal rho alpha_dT hu g_cal ref_curv =
     pass1_i_red_true g_cal 1 (holst_diff2_quad rho alpha_dT hu) 1 / ref_curv"

lemma holst_diff2_exact_on_parabola_and_driftfree:
  fixes a0 a1 a2 alpha_dT h u gamma_env :: real
  assumes hgam: "0 < gamma_env"
    and ha2: "a2 \<noteq> 0"
    and hh: "h \<noteq> 0"
  shows "holst_diff2_quad (\<lambda>t. a0 + a1 * t + a2 * (t ^ 2)) alpha_dT (h * u)
         = (2 * a2 * (h ^ 2)) * (u ^ 2)"
    and "holst_diode_sigma_h_cal
           (\<lambda>t. gamma_env * (a0 + a1 * t + a2 * (t ^ 2)))
           alpha_dT (h * u) (1 / gamma_env) (2 * a2 * (h ^ 2))
         = u ^ 2"
proof -
  show "holst_diff2_quad (\<lambda>t. a0 + a1 * t + a2 * (t ^ 2)) alpha_dT (h * u)
        = (2 * a2 * (h ^ 2)) * (u ^ 2)"
    unfolding holst_diff2_quad_def
    by (simp add: power2_eq_square algebra_simps)

  let ?rc = "2 * a2 * (h ^ 2)"
  have hgam_neq: "gamma_env \<noteq> 0" using hgam by linarith
  have hrc_neq: "?rc \<noteq> 0" using ha2 hh by simp
  have h_scaled:
    "holst_diff2_quad (\<lambda>t. gamma_env * (a0 + a1 * t + a2 * (t ^ 2))) alpha_dT (h * u)
     = gamma_env * (?rc * (u ^ 2))"
    unfolding holst_diff2_quad_def
    by (simp add: power2_eq_square algebra_simps)

  have "(1 / gamma_env) * gamma_env = (1 * gamma_env) / gamma_env"
    by (rule times_divide_eq_left)
  also have "... = 1"
    by (rule nonzero_mult_div_cancel_right[OF hgam_neq])
  finally have h_ginv: "(1 / gamma_env) * gamma_env = 1" .

  have "pass1_i_red_true (1 / gamma_env) 1 (gamma_env * (?rc * (u ^ 2))) 1
        = ((1 / gamma_env) * gamma_env) * (?rc * (u ^ 2))"
    unfolding pass1_i_red_true_def by (simp add: mult.assoc)
  also have "... = ?rc * (u ^ 2)"
    unfolding h_ginv by simp
  also have "... = (u ^ 2) * ?rc"
    by (rule mult.commute)
  finally have h_p1:
    "pass1_i_red_true (1 / gamma_env) 1 (gamma_env * (?rc * (u ^ 2))) 1 = (u ^ 2) * ?rc" .

  show "holst_diode_sigma_h_cal
          (\<lambda>t. gamma_env * (a0 + a1 * t + a2 * (t ^ 2)))
          alpha_dT (h * u) (1 / gamma_env) ?rc
        = u ^ 2"
    unfolding holst_diode_sigma_h_cal_def h_scaled h_p1
    by (rule nonzero_mult_div_cancel_right[OF hrc_neq])
qed

definition c0_sq_sputter :: real where "c0_sq_sputter = 1 / 2500000"
definition c2_sq_sputter :: real where "c2_sq_sputter = 1"
definition eps_sq_sputter :: real where "eps_sq_sputter = 1 / 2500000"

definition sq_lp_model :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "sq_lp_model c0 c2 u_sq = c0 + c2 * u_sq"

definition sq_lp_slack ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "sq_lp_slack a0 a2 rhs c0 c2 eps = a0 * c0 + a2 * c2 + eps - rhs"

lemma weight_sq_lp_slack:
  fixes y a0 a2 rhs c0 c2 eps :: real
  shows "y * sq_lp_slack a0 a2 rhs c0 c2 eps
         = (y * a0) * c0 + (y * a2) * c2 + y * eps - y * rhs"
  unfolding sq_lp_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma sq_lp_slack_upper_eq:
  fixes u_sq y_val c0 c2 eps :: real
  shows "sq_lp_slack 1 u_sq y_val c0 c2 eps = eps - (y_val - sq_lp_model c0 c2 u_sq)"
  unfolding sq_lp_slack_def sq_lp_model_def by (simp add: algebra_simps)

lemma sq_lp_slack_lower_eq:
  fixes u_sq y_val c0 c2 eps :: real
  shows "sq_lp_slack (- 1) (- u_sq) (- y_val) c0 c2 eps = (y_val - sq_lp_model c0 c2 u_sq) + eps"
  unfolding sq_lp_slack_def sq_lp_model_def by (simp add: algebra_simps)

lemma sq_farkas_3pt_weak_duality:
  fixes y0 y1 y2 a0_0 a2_0 r0 a0_1 a2_1 r1 a0_2 a2_2 r2 c0 c2 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 = 0"
    and he:  "y0 + y1 + y2 = 1"
    and hf:  "0 \<le> sq_lp_slack a0_0 a2_0 r0 c0 c2 eps"
             "0 \<le> sq_lp_slack a0_1 a2_1 r1 c0 c2 eps"
             "0 \<le> sq_lp_slack a0_2 a2_2 r2 c0 c2 eps"
  shows "y0 * r0 + y1 * r1 + y2 * r2 \<le> eps"
proof -
  have p0: "0 \<le> y0 * sq_lp_slack a0_0 a2_0 r0 c0 c2 eps" by (rule mult_nonneg_nonneg[OF hy(1) hf(1)])
  have p1: "0 \<le> y1 * sq_lp_slack a0_1 a2_1 r1 c0 c2 eps" by (rule mult_nonneg_nonneg[OF hy(2) hf(2)])
  have p2: "0 \<le> y2 * sq_lp_slack a0_2 a2_2 r2 c0 c2 eps" by (rule mult_nonneg_nonneg[OF hy(3) hf(3)])
  have hc0: "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2) * c0"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm0 by simp
    finally show ?thesis .
  qed
  have hc2: "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 = 0"
  proof -
    have "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2
          = (y0 * a2_0 + y1 * a2_1 + y2 * a2_2) * c2"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm2 by simp
    finally show ?thesis .
  qed
  have hep: "y0 * eps + y1 * eps + y2 * eps = eps"
  proof -
    have "y0 * eps + y1 * eps + y2 * eps = (y0 + y1 + y2) * eps"
      by (simp add: distrib_right)
    also have "... = eps" unfolding he by simp
    finally show ?thesis .
  qed
  have h_id:
    "y0 * sq_lp_slack a0_0 a2_0 r0 c0 c2 eps
     + y1 * sq_lp_slack a0_1 a2_1 r1 c0 c2 eps
     + y2 * sq_lp_slack a0_2 a2_2 r2 c0 c2 eps
     = eps - (y0 * r0 + y1 * r1 + y2 * r2)"
    unfolding weight_sq_lp_slack using hc0 hc2 hep by linarith
  show ?thesis using p0 p1 p2 h_id by linarith
qed

theorem sputter_diode_squarer_farkas_optimal:
  fixes c0 c2 eps :: real
  assumes hw0: "(1953129 / 5000000) - sq_lp_model c0 c2 (25 / 64) \<le> eps"
    and hw1: "- eps \<le> 0 - sq_lp_model c0 c2 0"
    and hw2: "- eps \<le> 1 - sq_lp_model c0 c2 1"
  shows "0 < eps_sq_sputter \<and> eps_sq_sputter < 1 / 1000000"
    and "(1953129 / 5000000) - sq_lp_model c0_sq_sputter c2_sq_sputter (25 / 64) \<le> eps_sq_sputter
         \<and> - eps_sq_sputter \<le> 0 - sq_lp_model c0_sq_sputter c2_sq_sputter 0
         \<and> - eps_sq_sputter \<le> 1 - sq_lp_model c0_sq_sputter c2_sq_sputter 1"
    and "eps_sq_sputter \<le> eps"
proof -
  show "0 < eps_sq_sputter \<and> eps_sq_sputter < 1 / 1000000"
    unfolding eps_sq_sputter_def by simp
  show "(1953129 / 5000000) - sq_lp_model c0_sq_sputter c2_sq_sputter (25 / 64) \<le> eps_sq_sputter
        \<and> - eps_sq_sputter \<le> 0 - sq_lp_model c0_sq_sputter c2_sq_sputter 0
        \<and> - eps_sq_sputter \<le> 1 - sq_lp_model c0_sq_sputter c2_sq_sputter 1"
    unfolding sq_lp_model_def c0_sq_sputter_def c2_sq_sputter_def eps_sq_sputter_def by simp

  let ?y0 = "1 / 2 :: real"
  let ?y1 = "39 / 128 :: real"
  let ?y2 = "25 / 128 :: real"
  have hy0: "0 \<le> ?y0" and hy1: "0 \<le> ?y1" and hy2: "0 \<le> ?y2" by simp_all

  have hf0_eq: "sq_lp_slack 1 (25 / 64) (1953129 / 5000000) c0 c2 eps
                = eps - ((1953129 / 5000000) - sq_lp_model c0 c2 (25 / 64))"
    by (rule sq_lp_slack_upper_eq)
  have hf0: "0 \<le> sq_lp_slack 1 (25 / 64) (1953129 / 5000000) c0 c2 eps"
    using hw0 unfolding hf0_eq by linarith

  have m0: "- (0 :: real) = 0" by simp
  have hf1_eq: "sq_lp_slack (- 1) 0 0 c0 c2 eps = (0 - sq_lp_model c0 c2 0) + eps"
    using sq_lp_slack_lower_eq[of 0 0 c0 c2 eps] unfolding m0 .
  have hf1: "0 \<le> sq_lp_slack (- 1) 0 0 c0 c2 eps"
    using hw1 unfolding hf1_eq by linarith

  have hf2_eq: "sq_lp_slack (- 1) (- 1) (- 1) c0 c2 eps = (1 - sq_lp_model c0 c2 1) + eps"
    by (rule sq_lp_slack_lower_eq)
  have hf2: "0 \<le> sq_lp_slack (- 1) (- 1) (- 1) c0 c2 eps"
    using hw2 unfolding hf2_eq by linarith

  have hm0: "?y0 * 1 + ?y1 * (- 1) + ?y2 * (- 1) = 0" by simp
  have hm2: "?y0 * (25 / 64) + ?y1 * 0 + ?y2 * (- 1) = 0" by simp
  have he1: "?y0 + ?y1 + ?y2 = 1" by simp
  have h_dual: "?y0 * (1953129 / 5000000) + ?y1 * 0 + ?y2 * (- 1) \<le> eps"
    by (rule sq_farkas_3pt_weak_duality[OF hy0 hy1 hy2 hm0 hm2 he1 hf0 hf1 hf2])
  have h_eq: "?y0 * (1953129 / 5000000) + ?y1 * 0 + ?y2 * (- 1) = eps_sq_sputter"
    unfolding eps_sq_sputter_def by simp
  show "eps_sq_sputter \<le> eps" using h_dual unfolding h_eq .
qed

(* --- 2. Ein-Takt-4-Quadranten-Multiplizierer x * y auf (S_1, S_2) --- *)

definition four_quad_u_plus :: "real \<Rightarrow> real \<Rightarrow> real" where
  "four_quad_u_plus x y = (1 / 2) * (x + y)"

definition four_quad_u_minus :: "real \<Rightarrow> real \<Rightarrow> real" where
  "four_quad_u_minus x y = (1 / 2) * (x - y)"

definition four_quad_bus_mul ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "four_quad_bus_mul g_cal ref_curv_s0 g_trim_2h s1_quad s2_quad s3_beth_leak =
     pass1_i_red_true g_cal 1 (s1_quad + g_trim_2h * s2_quad + s3_beth_leak) 1 / ref_curv_s0"

theorem four_quadrant_4rail_multiplier_exact_and_trimmed:
  fixes x y gamma_env ref_curv_s0 ref_curv_s1 :: real
  assumes hgam: "0 < gamma_env"
    and hc0: "ref_curv_s0 \<noteq> 0"
    and hc1: "ref_curv_s1 \<noteq> 0"
  shows "(four_quad_u_plus x y) ^ 2 - (four_quad_u_minus x y) ^ 2 = x * y"
    and "four_quad_bus_mul (1 / gamma_env) ref_curv_s0 1
           (gamma_env * ref_curv_s0 * ((four_quad_u_plus x y) ^ 2))
           (gamma_env * (- ref_curv_s0) * ((four_quad_u_minus x y) ^ 2))
           0
         = x * y"
    and "four_quad_bus_mul (1 / gamma_env) ref_curv_s0 ((- ref_curv_s0) / ref_curv_s1)
           (gamma_env * ref_curv_s0 * ((four_quad_u_plus x y) ^ 2))
           (gamma_env * ref_curv_s1 * ((four_quad_u_minus x y) ^ 2))
           0
         = x * y"
proof -
  have h_pol4: "((x + y) ^ 2) - ((x - y) ^ 2) = 4 * (x * y)"
    by (simp add: power2_eq_square algebra_simps)
  have hp_sq: "((1 / 2 :: real) * (x + y)) ^ 2 = ((1 / 2) ^ 2) * ((x + y) ^ 2)"
    by (rule power_mult_distrib)
  have hm_sq: "((1 / 2 :: real) * (x - y)) ^ 2 = ((1 / 2) ^ 2) * ((x - y) ^ 2)"
    by (rule power_mult_distrib)
  have h_q4: "((1 / 2 :: real) ^ 2) = 1 / 4"
    by (simp add: power2_eq_square)

  have "(four_quad_u_plus x y) ^ 2 - (four_quad_u_minus x y) ^ 2
        = (1 / 4) * (((x + y) ^ 2) - ((x - y) ^ 2))"
    unfolding four_quad_u_plus_def four_quad_u_minus_def hp_sq hm_sq h_q4
    by (rule right_diff_distrib[symmetric])
  also have "... = ((1 / 4) * 4) * (x * y)"
    unfolding h_pol4 by (simp only: mult.assoc)
  also have "... = x * y"
    by simp
  finally show h_pol: "(four_quad_u_plus x y) ^ 2 - (four_quad_u_minus x y) ^ 2 = x * y" .

  let ?up2 = "(four_quad_u_plus x y) ^ 2"
  let ?um2 = "(four_quad_u_minus x y) ^ 2"
  have hgam_neq: "gamma_env \<noteq> 0" using hgam by linarith

  have "(1 / gamma_env) * gamma_env = (1 * gamma_env) / gamma_env"
    by (rule times_divide_eq_left)
  also have "... = 1"
    by (rule nonzero_mult_div_cancel_right[OF hgam_neq])
  finally have h_ginv: "(1 / gamma_env) * gamma_env = 1" .

  have h_core_eval:
    "pass1_i_red_true (1 / gamma_env) 1 (gamma_env * (ref_curv_s0 * (x * y))) 1 / ref_curv_s0
     = x * y"
  proof -
    have "pass1_i_red_true (1 / gamma_env) 1 (gamma_env * (ref_curv_s0 * (x * y))) 1
          = ((1 / gamma_env) * gamma_env) * (ref_curv_s0 * (x * y))"
      unfolding pass1_i_red_true_def by (simp add: mult.assoc)
    also have "... = ref_curv_s0 * (x * y)"
      unfolding h_ginv by simp
    also have "... = (x * y) * ref_curv_s0"
      by (rule mult.commute)
    finally have h_p1:
      "pass1_i_red_true (1 / gamma_env) 1 (gamma_env * (ref_curv_s0 * (x * y))) 1
       = (x * y) * ref_curv_s0" .
    show ?thesis
      unfolding h_p1 by (rule nonzero_mult_div_cancel_right[OF hc0])
  qed

  have h_sum_matched:
    "gamma_env * ref_curv_s0 * ?up2 + 1 * (gamma_env * (- ref_curv_s0) * ?um2) + 0
     = gamma_env * (ref_curv_s0 * (?up2 - ?um2))"
    by (simp add: algebra_simps)
  show "four_quad_bus_mul (1 / gamma_env) ref_curv_s0 1
          (gamma_env * ref_curv_s0 * ?up2)
          (gamma_env * (- ref_curv_s0) * ?um2)
          0
        = x * y"
    unfolding four_quad_bus_mul_def h_sum_matched h_pol
    by (rule h_core_eval)

  have "((- ref_curv_s0) / ref_curv_s1) * ref_curv_s1
        = ((- ref_curv_s0) * ref_curv_s1) / ref_curv_s1"
    by (rule times_divide_eq_left)
  also have "... = - ref_curv_s0"
    by (rule nonzero_mult_div_cancel_right[OF hc1])
  finally have h_trim: "((- ref_curv_s0) / ref_curv_s1) * ref_curv_s1 = - ref_curv_s0" .

  have "((- ref_curv_s0) / ref_curv_s1) * (gamma_env * ref_curv_s1 * ?um2)
        = gamma_env * (((- ref_curv_s0) / ref_curv_s1) * ref_curv_s1) * ?um2"
    by (simp only: mult.assoc mult.commute mult.left_commute)
  also have "... = 1 * (gamma_env * (- ref_curv_s0) * ?um2)"
    unfolding h_trim by simp
  finally have h_s2_tr:
    "((- ref_curv_s0) / ref_curv_s1) * (gamma_env * ref_curv_s1 * ?um2)
     = 1 * (gamma_env * (- ref_curv_s0) * ?um2)" .

  show "four_quad_bus_mul (1 / gamma_env) ref_curv_s0 ((- ref_curv_s0) / ref_curv_s1)
          (gamma_env * ref_curv_s0 * ?up2)
          (gamma_env * ref_curv_s1 * ?um2)
          0
        = x * y"
    unfolding four_quad_bus_mul_def h_s2_tr h_sum_matched h_pol
    by (rule h_core_eval)
qed

(* --- 3. Ein-Takt-(3+1)-Kachel vs. Breite-2-Flaschenhals (Farkas > 58x) --- *)

definition holst_relu :: "real \<Rightarrow> real" where
  "holst_relu x = max 0 x"

lemma holst_relu_nonpos:
  fixes u :: real
  assumes hu: "u \<le> 0"
  shows "holst_relu u = 0"
proof (cases "0 \<le> u")
  case True
  have h0: "u = 0" using hu True by linarith
  show ?thesis unfolding holst_relu_def h0 max_def by simp
next
  case False
  show ?thesis unfolding holst_relu_def max_def using hu False by simp
qed

lemma holst_relu_nonneg:
  fixes u :: real
  assumes hu: "0 \<le> u"
  shows "holst_relu u = u"
proof (cases "u = 0")
  case True
  show ?thesis unfolding holst_relu_def True max_def by simp
next
  case False
  have hpos: "0 < u" using hu False by linarith
  have hnle: "\<not> (u \<le> 0)" using hpos by linarith
  show ?thesis unfolding holst_relu_def max_def using hu hpos hnle by simp
qed

definition holst_fig1_target :: "real \<Rightarrow> real" where
  "holst_fig1_target x =
     1 - holst_relu (1 - 3 * x) - holst_relu (3 * x - 1) + holst_relu (6 * x - 4)"

definition c0_w2_bottleneck :: real where "c0_w2_bottleneck = 19 / 39"
definition c1_w2_bottleneck :: real where "c1_w2_bottleneck = - (1 / 39)"
definition c2_w2_bottleneck :: real where "c2_w2_bottleneck = 1 / 39"
definition eps_w2_bottleneck :: real where "eps_w2_bottleneck = 6 / 13"

definition w2_lp_model ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "w2_lp_model c0 c1 c2 f1 f2 = c0 + c1 * f1 + c2 * f2"

definition w2_lp_slack ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "w2_lp_slack a0 a1 a2 rhs c0 c1 c2 eps = a0 * c0 + a1 * c1 + a2 * c2 + eps - rhs"

lemma weight_w2_lp_slack:
  fixes y a0 a1 a2 rhs c0 c1 c2 eps :: real
  shows "y * w2_lp_slack a0 a1 a2 rhs c0 c1 c2 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * a2) * c2 + y * eps - y * rhs"
  unfolding w2_lp_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma w2_lp_slack_upper_eq:
  fixes f1 f2 y_val c0 c1 c2 eps :: real
  shows "w2_lp_slack 1 f1 f2 y_val c0 c1 c2 eps = eps - (y_val - w2_lp_model c0 c1 c2 f1 f2)"
  unfolding w2_lp_slack_def w2_lp_model_def by (simp add: algebra_simps)

lemma w2_lp_slack_lower_eq:
  fixes f1 f2 y_val c0 c1 c2 eps :: real
  shows "w2_lp_slack (- 1) (- f1) (- f2) (- y_val) c0 c1 c2 eps
         = (y_val - w2_lp_model c0 c1 c2 f1 f2) + eps"
  unfolding w2_lp_slack_def w2_lp_model_def by (simp add: algebra_simps)

lemma w2_farkas_4pt_weak_duality:
  fixes y0 y1 y2 y3
        a0_0 a1_0 a2_0 r0
        a0_1 a1_1 a2_1 r1
        a0_2 a1_2 a2_2 r2
        a0_3 a1_3 a2_3 r3
        c0 c1 c2 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 = 0"
    and he:  "y0 + y1 + y2 + y3 = 1"
    and hf:  "0 \<le> w2_lp_slack a0_0 a1_0 a2_0 r0 c0 c1 c2 eps"
             "0 \<le> w2_lp_slack a0_1 a1_1 a2_1 r1 c0 c1 c2 eps"
             "0 \<le> w2_lp_slack a0_2 a1_2 a2_2 r2 c0 c1 c2 eps"
             "0 \<le> w2_lp_slack a0_3 a1_3 a2_3 r3 c0 c1 c2 eps"
  shows "y0 * r0 + y1 * r1 + y2 * r2 + y3 * r3 \<le> eps"
proof -
  have p0: "0 \<le> y0 * w2_lp_slack a0_0 a1_0 a2_0 r0 c0 c1 c2 eps" by (rule mult_nonneg_nonneg[OF hy(1) hf(1)])
  have p1: "0 \<le> y1 * w2_lp_slack a0_1 a1_1 a2_1 r1 c0 c1 c2 eps" by (rule mult_nonneg_nonneg[OF hy(2) hf(2)])
  have p2: "0 \<le> y2 * w2_lp_slack a0_2 a1_2 a2_2 r2 c0 c1 c2 eps" by (rule mult_nonneg_nonneg[OF hy(3) hf(3)])
  have p3: "0 \<le> y3 * w2_lp_slack a0_3 a1_3 a2_3 r3 c0 c1 c2 eps" by (rule mult_nonneg_nonneg[OF hy(4) hf(4)])
  have hc0: "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 + (y3 * a0_3) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 + (y3 * a0_3) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3) * c0"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm0 by simp
    finally show ?thesis .
  qed
  have hc1: "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 + (y3 * a1_3) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 + (y3 * a1_3) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3) * c1"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm1 by simp
    finally show ?thesis .
  qed
  have hc2: "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 + (y3 * a2_3) * c2 = 0"
  proof -
    have "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 + (y3 * a2_3) * c2
          = (y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3) * c2"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm2 by simp
    finally show ?thesis .
  qed
  have hep: "y0 * eps + y1 * eps + y2 * eps + y3 * eps = eps"
  proof -
    have "y0 * eps + y1 * eps + y2 * eps + y3 * eps = (y0 + y1 + y2 + y3) * eps"
      by (simp add: distrib_right)
    also have "... = eps" unfolding he by simp
    finally show ?thesis .
  qed
  have h_id:
    "y0 * w2_lp_slack a0_0 a1_0 a2_0 r0 c0 c1 c2 eps
     + y1 * w2_lp_slack a0_1 a1_1 a2_1 r1 c0 c1 c2 eps
     + y2 * w2_lp_slack a0_2 a1_2 a2_2 r2 c0 c1 c2 eps
     + y3 * w2_lp_slack a0_3 a1_3 a2_3 r3 c0 c1 c2 eps
     = eps - (y0 * r0 + y1 * r1 + y2 * r2 + y3 * r3)"
    unfolding weight_w2_lp_slack using hc0 hc1 hc2 hep by linarith
  show ?thesis using p0 p1 p2 p3 h_id by linarith
qed

definition c0_w3_tile :: real where "c0_w3_tile = 10785822139 / 10646972484"
definition c1_w3_tile :: real where "c1_w3_tile = - (2714470069 / 2661743121)"
definition c2_w3_tile :: real where "c2_w3_tile = - (2723029931 / 2661743121)"
definition c3_w3_tile :: real where "c3_w3_tile = 905416250 / 887247707"
definition eps_w3_tile :: real where "eps_w3_tile = 28200069 / 3548990828"

definition w3_lp_model ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "w3_lp_model c0 c1 c2 c3 f1 f2 f3 = c0 + c1 * f1 + c2 * f2 + c3 * f3"

definition w3_lp_slack ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "w3_lp_slack a0 a1 a2 a3 rhs c0 c1 c2 c3 eps =
     a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + eps - rhs"

lemma weight_w3_lp_slack:
  fixes y a0 a1 a2 a3 rhs c0 c1 c2 c3 eps :: real
  shows "y * w3_lp_slack a0 a1 a2 a3 rhs c0 c1 c2 c3 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * a2) * c2 + (y * a3) * c3 + y * eps - y * rhs"
  unfolding w3_lp_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma w3_lp_slack_upper_eq:
  fixes f1 f2 f3 y_val c0 c1 c2 c3 eps :: real
  shows "w3_lp_slack 1 f1 f2 f3 y_val c0 c1 c2 c3 eps
         = eps - (y_val - w3_lp_model c0 c1 c2 c3 f1 f2 f3)"
  unfolding w3_lp_slack_def w3_lp_model_def by (simp add: algebra_simps)

lemma w3_lp_slack_lower_eq:
  fixes f1 f2 f3 y_val c0 c1 c2 c3 eps :: real
  shows "w3_lp_slack (- 1) (- f1) (- f2) (- f3) (- y_val) c0 c1 c2 c3 eps
         = (y_val - w3_lp_model c0 c1 c2 c3 f1 f2 f3) + eps"
  unfolding w3_lp_slack_def w3_lp_model_def by (simp add: algebra_simps)

lemma w3_farkas_5pt_weak_duality:
  fixes y0 y1 y2 y3 y4
        a0_0 a1_0 a2_0 a3_0 r0
        a0_1 a1_1 a2_1 a3_1 r1
        a0_2 a1_2 a2_2 a3_2 r2
        a0_3 a1_3 a2_3 a3_3 r3
        a0_4 a1_4 a2_4 a3_4 r4
        c0 c1 c2 c3 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3" "0 \<le> y4"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4 = 0"
    and hm3: "y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4 = 0"
    and he:  "y0 + y1 + y2 + y3 + y4 = 1"
    and hf:  "0 \<le> w3_lp_slack a0_0 a1_0 a2_0 a3_0 r0 c0 c1 c2 c3 eps"
             "0 \<le> w3_lp_slack a0_1 a1_1 a2_1 a3_1 r1 c0 c1 c2 c3 eps"
             "0 \<le> w3_lp_slack a0_2 a1_2 a2_2 a3_2 r2 c0 c1 c2 c3 eps"
             "0 \<le> w3_lp_slack a0_3 a1_3 a2_3 a3_3 r3 c0 c1 c2 c3 eps"
             "0 \<le> w3_lp_slack a0_4 a1_4 a2_4 a3_4 r4 c0 c1 c2 c3 eps"
  shows "y0 * r0 + y1 * r1 + y2 * r2 + y3 * r3 + y4 * r4 \<le> eps"
proof -
  have p0: "0 \<le> y0 * w3_lp_slack a0_0 a1_0 a2_0 a3_0 r0 c0 c1 c2 c3 eps" by (rule mult_nonneg_nonneg[OF hy(1) hf(1)])
  have p1: "0 \<le> y1 * w3_lp_slack a0_1 a1_1 a2_1 a3_1 r1 c0 c1 c2 c3 eps" by (rule mult_nonneg_nonneg[OF hy(2) hf(2)])
  have p2: "0 \<le> y2 * w3_lp_slack a0_2 a1_2 a2_2 a3_2 r2 c0 c1 c2 c3 eps" by (rule mult_nonneg_nonneg[OF hy(3) hf(3)])
  have p3: "0 \<le> y3 * w3_lp_slack a0_3 a1_3 a2_3 a3_3 r3 c0 c1 c2 c3 eps" by (rule mult_nonneg_nonneg[OF hy(4) hf(4)])
  have p4: "0 \<le> y4 * w3_lp_slack a0_4 a1_4 a2_4 a3_4 r4 c0 c1 c2 c3 eps" by (rule mult_nonneg_nonneg[OF hy(5) hf(5)])
  have hc0: "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 + (y3 * a0_3) * c0 + (y4 * a0_4) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 + (y3 * a0_3) * c0 + (y4 * a0_4) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 + y4 * a0_4) * c0"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm0 by simp
    finally show ?thesis .
  qed
  have hc1: "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 + (y3 * a1_3) * c1 + (y4 * a1_4) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 + (y3 * a1_3) * c1 + (y4 * a1_4) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 + y4 * a1_4) * c1"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm1 by simp
    finally show ?thesis .
  qed
  have hc2: "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 + (y3 * a2_3) * c2 + (y4 * a2_4) * c2 = 0"
  proof -
    have "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 + (y3 * a2_3) * c2 + (y4 * a2_4) * c2
          = (y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 + y4 * a2_4) * c2"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm2 by simp
    finally show ?thesis .
  qed
  have hc3: "(y0 * a3_0) * c3 + (y1 * a3_1) * c3 + (y2 * a3_2) * c3 + (y3 * a3_3) * c3 + (y4 * a3_4) * c3 = 0"
  proof -
    have "(y0 * a3_0) * c3 + (y1 * a3_1) * c3 + (y2 * a3_2) * c3 + (y3 * a3_3) * c3 + (y4 * a3_4) * c3
          = (y0 * a3_0 + y1 * a3_1 + y2 * a3_2 + y3 * a3_3 + y4 * a3_4) * c3"
      by (simp add: distrib_right)
    also have "... = 0" unfolding hm3 by simp
    finally show ?thesis .
  qed
  have hep: "y0 * eps + y1 * eps + y2 * eps + y3 * eps + y4 * eps = eps"
  proof -
    have "y0 * eps + y1 * eps + y2 * eps + y3 * eps + y4 * eps
          = (y0 + y1 + y2 + y3 + y4) * eps"
      by (simp add: distrib_right)
    also have "... = eps" unfolding he by simp
    finally show ?thesis .
  qed
  have h_id:
    "y0 * w3_lp_slack a0_0 a1_0 a2_0 a3_0 r0 c0 c1 c2 c3 eps
     + y1 * w3_lp_slack a0_1 a1_1 a2_1 a3_1 r1 c0 c1 c2 c3 eps
     + y2 * w3_lp_slack a0_2 a1_2 a2_2 a3_2 r2 c0 c1 c2 c3 eps
     + y3 * w3_lp_slack a0_3 a1_3 a2_3 a3_3 r3 c0 c1 c2 c3 eps
     + y4 * w3_lp_slack a0_4 a1_4 a2_4 a3_4 r4 c0 c1 c2 c3 eps
     = eps - (y0 * r0 + y1 * r1 + y2 * r2 + y3 * r3 + y4 * r4)"
    unfolding weight_w3_lp_slack using hc0 hc1 hc2 hc3 hep by linarith
  show ?thesis using p0 p1 p2 p3 p4 h_id by linarith
qed

theorem holstermann_width3_vs_width2_farkas_separation_58x:
  fixes b0 b1 b2 eps2 c0 c1 c2 c3 eps3 :: real
  assumes hw2_0: "- eps2 \<le> (1 / 20) - w2_lp_model b0 b1 b2 0 (19 / 20)"
    and hw2_1: "(19 / 20) - w2_lp_model b0 b1 b2 (971 / 100000) (5971 / 100000) \<le> eps2"
    and hw2_2: "1 - w2_lp_model b0 b1 b2 0 2 \<le> eps2"
    and hw2_3: "- eps2 \<le> 0 - w2_lp_model b0 b1 b2 1 0"
    and hw3_0: "- eps3 \<le> (4 / 5) - w3_lp_model c0 c1 c2 c3 (3 / 12500) (2503 / 12500) 0"
    and hw3_1: "- eps3 \<le> (3 / 4) - w3_lp_model c0 c1 c2 c3 (25007 / 100000) (7 / 100000) 0"
    and hw3_2: "(1 / 10) - w3_lp_model c0 c1 c2 c3 0 (11 / 10) (2503 / 12500) \<le> eps3"
    and hw3_3: "(19 / 20) - w3_lp_model c0 c1 c2 c3 (971 / 100000) (5971 / 100000) 0 \<le> eps3"
    and hw3_4: "- eps3 \<le> 1 - w3_lp_model c0 c1 c2 c3 0 2 2"
  shows "holst_fig1_target 0 = 0 \<and> holst_fig1_target (1 / 3) = 1
         \<and> holst_fig1_target (2 / 3) = 0 \<and> holst_fig1_target 1 = 1"
    and "0 < eps_w3_tile \<and> eps_w3_tile < 1 / 125"
    and "58 * eps_w3_tile < eps_w2_bottleneck"
    and "eps_w2_bottleneck \<le> eps2"
    and "eps_w3_tile \<le> eps3"
proof -
  show "holst_fig1_target 0 = 0 \<and> holst_fig1_target (1 / 3) = 1
        \<and> holst_fig1_target (2 / 3) = 0 \<and> holst_fig1_target 1 = 1"
    unfolding holst_fig1_target_def holst_relu_def max_def by simp
  show "0 < eps_w3_tile \<and> eps_w3_tile < 1 / 125"
    unfolding eps_w3_tile_def by simp
  show "58 * eps_w3_tile < eps_w2_bottleneck"
    unfolding eps_w3_tile_def eps_w2_bottleneck_def by simp

  have m0: "- (0 :: real) = 0" by simp

  (* 1. Breite-2-Flaschenhals (4 Farkas-Zeugen -> eps2 >= 6 / 13) *)
  let ?u0 = "91470 / 183911 :: real"
  let ?u1 = "50000 / 183911 :: real"
  let ?u2 = "83911 / 367822 :: real"
  let ?u3 = "971 / 367822 :: real"
  have hu0: "0 \<le> ?u0" and hu1: "0 \<le> ?u1" and hu2: "0 \<le> ?u2" and hu3: "0 \<le> ?u3"
    by simp_all
  have hg0_eq: "w2_lp_slack (- 1) 0 (- (19 / 20)) (- (1 / 20)) b0 b1 b2 eps2
                = ((1 / 20) - w2_lp_model b0 b1 b2 0 (19 / 20)) + eps2"
    using w2_lp_slack_lower_eq[of 0 "19 / 20" "1 / 20" b0 b1 b2 eps2] unfolding m0 .
  have hg0: "0 \<le> w2_lp_slack (- 1) 0 (- (19 / 20)) (- (1 / 20)) b0 b1 b2 eps2"
    using hw2_0 unfolding hg0_eq by linarith
  have hg1_eq: "w2_lp_slack 1 (971 / 100000) (5971 / 100000) (19 / 20) b0 b1 b2 eps2
                = eps2 - ((19 / 20) - w2_lp_model b0 b1 b2 (971 / 100000) (5971 / 100000))"
    by (rule w2_lp_slack_upper_eq)
  have hg1: "0 \<le> w2_lp_slack 1 (971 / 100000) (5971 / 100000) (19 / 20) b0 b1 b2 eps2"
    using hw2_1 unfolding hg1_eq by linarith
  have hg2_eq: "w2_lp_slack 1 0 2 1 b0 b1 b2 eps2 = eps2 - (1 - w2_lp_model b0 b1 b2 0 2)"
    by (rule w2_lp_slack_upper_eq)
  have hg2: "0 \<le> w2_lp_slack 1 0 2 1 b0 b1 b2 eps2"
    using hw2_2 unfolding hg2_eq by linarith
  have hg3_eq: "w2_lp_slack (- 1) (- 1) 0 0 b0 b1 b2 eps2
                = (0 - w2_lp_model b0 b1 b2 1 0) + eps2"
    using w2_lp_slack_lower_eq[of 1 0 0 b0 b1 b2 eps2] unfolding m0 .
  have hg3: "0 \<le> w2_lp_slack (- 1) (- 1) 0 0 b0 b1 b2 eps2"
    using hw2_3 unfolding hg3_eq by linarith

  have h2m0: "?u0 * (- 1) + ?u1 * 1 + ?u2 * 1 + ?u3 * (- 1) = 0" by simp
  have h2m1: "?u0 * 0 + ?u1 * (971 / 100000) + ?u2 * 0 + ?u3 * (- 1) = 0" by simp
  have h2m2: "?u0 * (- (19 / 20)) + ?u1 * (5971 / 100000) + ?u2 * 2 + ?u3 * 0 = 0" by simp
  have h2e1: "?u0 + ?u1 + ?u2 + ?u3 = 1" by simp
  have h2_dual: "?u0 * (- (1 / 20)) + ?u1 * (19 / 20) + ?u2 * 1 + ?u3 * 0 \<le> eps2"
    by (rule w2_farkas_4pt_weak_duality[OF hu0 hu1 hu2 hu3 h2m0 h2m1 h2m2 h2e1 hg0 hg1 hg2 hg3])
  have h2_eq: "?u0 * (- (1 / 20)) + ?u1 * (19 / 20) + ?u2 * 1 + ?u3 * 0 = eps_w2_bottleneck"
    unfolding eps_w2_bottleneck_def by simp
  show "eps_w2_bottleneck \<le> eps2" using h2_dual unfolding h2_eq .

  (* 2. Breite-3-(3+1)-Kachel (5 Farkas-Zeugen -> eps3 >= 28200069 / 3548990828) *)
  let ?y0 = "1690251711 / 3548990828 :: real"
  let ?y1 = "28266495 / 1774495414 :: real"
  let ?y2 = "69193750 / 887247707 :: real"
  let ?y3 = "748860207 / 1774495414 :: real"
  let ?y4 = "27710713 / 3548990828 :: real"
  have hy0: "0 \<le> ?y0" and hy1: "0 \<le> ?y1" and hy2: "0 \<le> ?y2"
   and hy3: "0 \<le> ?y3" and hy4: "0 \<le> ?y4" by simp_all

  have hf0_eq: "w3_lp_slack (- 1) (- (3 / 12500)) (- (2503 / 12500)) 0 (- (4 / 5)) c0 c1 c2 c3 eps3
                = ((4 / 5) - w3_lp_model c0 c1 c2 c3 (3 / 12500) (2503 / 12500) 0) + eps3"
    using w3_lp_slack_lower_eq[of "3 / 12500" "2503 / 12500" 0 "4 / 5" c0 c1 c2 c3 eps3] unfolding m0 .
  have hf0: "0 \<le> w3_lp_slack (- 1) (- (3 / 12500)) (- (2503 / 12500)) 0 (- (4 / 5)) c0 c1 c2 c3 eps3"
    using hw3_0 unfolding hf0_eq by linarith

  have hf1_eq: "w3_lp_slack (- 1) (- (25007 / 100000)) (- (7 / 100000)) 0 (- (3 / 4)) c0 c1 c2 c3 eps3
                = ((3 / 4) - w3_lp_model c0 c1 c2 c3 (25007 / 100000) (7 / 100000) 0) + eps3"
    using w3_lp_slack_lower_eq[of "25007 / 100000" "7 / 100000" 0 "3 / 4" c0 c1 c2 c3 eps3] unfolding m0 .
  have hf1: "0 \<le> w3_lp_slack (- 1) (- (25007 / 100000)) (- (7 / 100000)) 0 (- (3 / 4)) c0 c1 c2 c3 eps3"
    using hw3_1 unfolding hf1_eq by linarith

  have hf2_eq: "w3_lp_slack 1 0 (11 / 10) (2503 / 12500) (1 / 10) c0 c1 c2 c3 eps3
                = eps3 - ((1 / 10) - w3_lp_model c0 c1 c2 c3 0 (11 / 10) (2503 / 12500))"
    by (rule w3_lp_slack_upper_eq)
  have hf2: "0 \<le> w3_lp_slack 1 0 (11 / 10) (2503 / 12500) (1 / 10) c0 c1 c2 c3 eps3"
    using hw3_2 unfolding hf2_eq by linarith

  have hf3_eq: "w3_lp_slack 1 (971 / 100000) (5971 / 100000) 0 (19 / 20) c0 c1 c2 c3 eps3
                = eps3 - ((19 / 20) - w3_lp_model c0 c1 c2 c3 (971 / 100000) (5971 / 100000) 0)"
    by (rule w3_lp_slack_upper_eq)
  have hf3: "0 \<le> w3_lp_slack 1 (971 / 100000) (5971 / 100000) 0 (19 / 20) c0 c1 c2 c3 eps3"
    using hw3_3 unfolding hf3_eq by linarith

  have hf4_eq: "w3_lp_slack (- 1) 0 (- 2) (- 2) (- 1) c0 c1 c2 c3 eps3
                = (1 - w3_lp_model c0 c1 c2 c3 0 2 2) + eps3"
    using w3_lp_slack_lower_eq[of 0 2 2 1 c0 c1 c2 c3 eps3] unfolding m0 .
  have hf4: "0 \<le> w3_lp_slack (- 1) 0 (- 2) (- 2) (- 1) c0 c1 c2 c3 eps3"
    using hw3_4 unfolding hf4_eq by linarith

  have h3m0: "?y0 * (- 1) + ?y1 * (- 1) + ?y2 * 1 + ?y3 * 1 + ?y4 * (- 1) = 0" by simp
  have h3m1: "?y0 * (- (3 / 12500)) + ?y1 * (- (25007 / 100000)) + ?y2 * 0 + ?y3 * (971 / 100000) + ?y4 * 0 = 0" by simp
  have h3m2: "?y0 * (- (2503 / 12500)) + ?y1 * (- (7 / 100000)) + ?y2 * (11 / 10) + ?y3 * (5971 / 100000) + ?y4 * (- 2) = 0" by simp
  have h3m3: "?y0 * 0 + ?y1 * 0 + ?y2 * (2503 / 12500) + ?y3 * 0 + ?y4 * (- 2) = 0" by simp
  have h3e1: "?y0 + ?y1 + ?y2 + ?y3 + ?y4 = 1" by simp
  have h3_dual: "?y0 * (- (4 / 5)) + ?y1 * (- (3 / 4)) + ?y2 * (1 / 10) + ?y3 * (19 / 20) + ?y4 * (- 1) \<le> eps3"
    by (rule w3_farkas_5pt_weak_duality[OF hy0 hy1 hy2 hy3 hy4 h3m0 h3m1 h3m2 h3m3 h3e1 hf0 hf1 hf2 hf3 hf4])
  have h3_eq: "?y0 * (- (4 / 5)) + ?y1 * (- (3 / 4)) + ?y2 * (1 / 10) + ?y3 * (19 / 20) + ?y4 * (- 1) = eps_w3_tile"
    unfolding eps_w3_tile_def by simp
  show "eps_w3_tile \<le> eps3" using h3_dual unfolding h3_eq .
qed

(* --- 4. Ein-Takt-Schwellen- & Reinheitsabgriff (Bruecke zu Schritt 4) --- *)

definition holst_clip01 :: "real \<Rightarrow> real" where
  "holst_clip01 u = min 1 (max 0 u)"

lemma holst_clip01_in_unit_interval:
  fixes u :: real
  assumes h0: "0 \<le> u"
    and h1: "u \<le> 1"
  shows "holst_clip01 u = u"
proof -
  have h_max: "max 0 u = u"
    using holst_relu_nonneg[OF h0] unfolding holst_relu_def .
  have h_min: "min 1 u = u"
  proof (cases "u = 1")
    case True
    show ?thesis unfolding True min_def by simp
  next
    case False
    have hlt: "u < 1" using h1 False by linarith
    have hnle: "\<not> (1 \<le> u)" using hlt by linarith
    show ?thesis unfolding min_def using h1 hlt hnle by simp
  qed
  show ?thesis unfolding holst_clip01_def h_max by (rule h_min)
qed

definition tap4_w_so :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_w_so r = r 0 + r 1"

definition tap4_z_parity :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_z_parity r = r 0 - r 1"

definition tap4_neg_yy :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_neg_yy r = r 2"

definition tap4_gate_hel :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_gate_hel r = holst_clip01 ((1 / 2) * (1 + tap4_z_parity r))"

definition tap4_gate_wp :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_gate_wp r = holst_clip01 (tap4_w_so r)"

definition tap4_gate_wm :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_gate_wm r = holst_clip01 (- tap4_w_so r)"

definition tap4_bit :: "real \<Rightarrow> nat" where
  "tap4_bit u = (if 1 / 2 \<le> u then 1 else 0)"

definition tap4_code_3bit :: "(nat \<Rightarrow> real) \<Rightarrow> nat \<times> nat \<times> nat" where
  "tap4_code_3bit r =
     (tap4_bit (tap4_gate_hel r), tap4_bit (tap4_gate_wp r), tap4_bit (tap4_gate_wm r))"

definition tap4_concurrence :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_concurrence r = holst_clip01 (tap4_gate_wp r + tap4_gate_wm r)"

definition tap4_single_shot_ratio :: "real \<Rightarrow> real \<Rightarrow> real" where
  "tap4_single_shot_ratio s1_raw s2_raw =
     (if abs (s1_raw - s2_raw) = 0 then 0
      else holst_clip01 (abs (s1_raw + s2_raw) / abs (s1_raw - s2_raw)))"

definition tap4_purity_subspace :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_purity_subspace r = (1 / 2) * (1 + (tap4_concurrence r) ^ 2)"

definition tap4_purity_rank4 :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "tap4_purity_rank4 r =
     sum4_idx (\<lambda>k. (holst_clip01 (mat4_vec_mul inv_M_4rails_tomo r k)) ^ 2)"

theorem single_clock_4rail_bell_codes_and_purity_exact:
  fixes G nu :: real
  assumes hG: "0 < G"
    and hnu0: "0 \<le> nu"
    and hnu1: "nu \<le> 1"
  shows "tap4_code_3bit (vec4_at 1 0 1 1) = (1, 1, 0)
         \<and> tap4_code_3bit (vec4_at 0 1 (- 1) 1) = (0, 1, 0)
         \<and> tap4_code_3bit (vec4_at 0 (- 1) (- 1) 1) = (1, 0, 1)
         \<and> tap4_code_3bit (vec4_at (- 1) 0 1 1) = (0, 0, 1)
         \<and> tap4_code_3bit (vec4_at (1 / 2) (- (1 / 2)) 0 1) = (1, 0, 0)
         \<and> tap4_code_3bit (vec4_at (- (1 / 2)) (1 / 2) 0 1) = (0, 0, 0)"
    and "distinct
           [tap4_code_3bit (vec4_at 1 0 1 1),
            tap4_code_3bit (vec4_at 0 1 (- 1) 1),
            tap4_code_3bit (vec4_at 0 (- 1) (- 1) 1),
            tap4_code_3bit (vec4_at (- 1) 0 1 1),
            tap4_code_3bit (vec4_at (1 / 2) (- (1 / 2)) 0 1),
            tap4_code_3bit (vec4_at (- (1 / 2)) (1 / 2) 0 1)]"
    and "tap4_purity_subspace (vec4_at 1 0 1 1) = 1
         \<and> tap4_purity_rank4 (vec4_at 1 0 1 1) = 1
         \<and> tap4_purity_subspace (vec4_at (- (1 / 2)) (1 / 2) 0 1) = 1 / 2
         \<and> tap4_purity_rank4 (vec4_at (- (1 / 2)) (1 / 2) 0 1) = 1 / 2"
    and "tap4_single_shot_ratio (G * (- ((1 + nu) / 2))) (G * ((1 - nu) / 2)) = nu"
proof -
  show "tap4_code_3bit (vec4_at 1 0 1 1) = (1, 1, 0)
        \<and> tap4_code_3bit (vec4_at 0 1 (- 1) 1) = (0, 1, 0)
        \<and> tap4_code_3bit (vec4_at 0 (- 1) (- 1) 1) = (1, 0, 1)
        \<and> tap4_code_3bit (vec4_at (- 1) 0 1 1) = (0, 0, 1)
        \<and> tap4_code_3bit (vec4_at (1 / 2) (- (1 / 2)) 0 1) = (1, 0, 0)
        \<and> tap4_code_3bit (vec4_at (- (1 / 2)) (1 / 2) 0 1) = (0, 0, 0)"
    unfolding tap4_code_3bit_def tap4_bit_def tap4_gate_hel_def tap4_gate_wp_def
              tap4_gate_wm_def tap4_w_so_def tap4_z_parity_def holst_clip01_def
              vec4_at_def min_def max_def
    by simp

  show "distinct
          [tap4_code_3bit (vec4_at 1 0 1 1),
           tap4_code_3bit (vec4_at 0 1 (- 1) 1),
           tap4_code_3bit (vec4_at 0 (- 1) (- 1) 1),
           tap4_code_3bit (vec4_at (- 1) 0 1 1),
           tap4_code_3bit (vec4_at (1 / 2) (- (1 / 2)) 0 1),
           tap4_code_3bit (vec4_at (- (1 / 2)) (1 / 2) 0 1)]"
    unfolding tap4_code_3bit_def tap4_bit_def tap4_gate_hel_def tap4_gate_wp_def
              tap4_gate_wm_def tap4_w_so_def tap4_z_parity_def holst_clip01_def
              vec4_at_def min_def max_def
    by simp

  show "tap4_purity_subspace (vec4_at 1 0 1 1) = 1
        \<and> tap4_purity_rank4 (vec4_at 1 0 1 1) = 1
        \<and> tap4_purity_subspace (vec4_at (- (1 / 2)) (1 / 2) 0 1) = 1 / 2
        \<and> tap4_purity_rank4 (vec4_at (- (1 / 2)) (1 / 2) 0 1) = 1 / 2"
    unfolding tap4_purity_subspace_def tap4_purity_rank4_def tap4_concurrence_def
              tap4_gate_wp_def tap4_gate_wm_def tap4_w_so_def holst_clip01_def
              inv_M_4rails_tomo_def mat4_rows_def mat4_vec_mul_def sum4_idx_def
              vec4_at_def min_def max_def
    by simp

  let ?s1 = "G * (- ((1 + nu) / 2))"
  let ?s2 = "G * ((1 - nu) / 2)"
  have hG_nn: "0 \<le> G" using hG by linarith
  have hG_neq: "G \<noteq> 0" using hG by linarith

  have h_num_s: "(1 - nu) - (1 + nu) = 2 * (- nu)" by linarith
  have "- ((1 + nu) / 2) + (1 - nu) / 2 = (1 - nu) / 2 - (1 + nu) / 2" by linarith
  also have "... = ((1 - nu) - (1 + nu)) / 2" by (rule diff_divide_distrib[symmetric])
  also have "... = (2 * (- nu)) / 2" unfolding h_num_s ..
  also have "... = - nu" by simp
  finally have h_u_sum: "- ((1 + nu) / 2) + (1 - nu) / 2 = - nu" .

  have h_num_d: "(1 + nu) + (1 - nu) = 2" by linarith
  have "(1 + nu) / 2 + (1 - nu) / 2 = ((1 + nu) + (1 - nu)) / 2"
    by (rule add_divide_distrib[symmetric])
  also have "... = (2 :: real) / 2" unfolding h_num_d ..
  also have "... = 1" by simp
  finally have "(1 + nu) / 2 + (1 - nu) / 2 = 1" .
  then have h_u_dif: "- ((1 + nu) / 2) - (1 - nu) / 2 = - 1" by linarith

  have "?s1 + ?s2 = G * (- ((1 + nu) / 2) + (1 - nu) / 2)"
    by (rule distrib_left[symmetric])
  also have "... = - (G * nu)"
    unfolding h_u_sum by (rule mult_minus_right)
  finally have hs_sum: "?s1 + ?s2 = - (G * nu)" .

  have "?s1 - ?s2 = G * (- ((1 + nu) / 2) - (1 - nu) / 2)"
    by (rule right_diff_distrib[symmetric])
  also have "... = - G"
    unfolding h_u_dif by simp
  finally have hs_dif: "?s1 - ?s2 = - G" .

  have hGn_nn: "0 \<le> G * nu" by (rule mult_nonneg_nonneg[OF hG_nn hnu0])
  have habs_sum: "abs (?s1 + ?s2) = G * nu"
    unfolding hs_sum using hGn_nn by linarith
  have habs_dif: "abs (?s1 - ?s2) = G"
    unfolding hs_dif using hG by linarith
  have h_not0: "\<not> (abs (?s1 - ?s2) = 0)"
    unfolding habs_dif using hG_neq by simp
  have h_quot: "(G * nu) / G = nu"
    unfolding mult.commute[of G nu]
    by (rule nonzero_mult_div_cancel_right[OF hG_neq])
  have h_clip: "holst_clip01 nu = nu"
    by (rule holst_clip01_in_unit_interval[OF hnu0 hnu1])

  have "tap4_single_shot_ratio ?s1 ?s2 = holst_clip01 (abs (?s1 + ?s2) / abs (?s1 - ?s2))"
    unfolding tap4_single_shot_ratio_def by (rule if_not_P[OF h_not0])
  also have "... = holst_clip01 nu"
    unfolding habs_sum habs_dif h_quot ..
  also have "... = nu"
    by (rule h_clip)
  finally show "tap4_single_shot_ratio ?s1 ?s2 = nu" .
qed

(* --- 5. Zeitmultiplex: Theorem 1.12 (S_3), Theorem 1.11 & Lemma-6.5-Budget --- *)

definition pwa6_target :: "real \<Rightarrow> real" where
  "pwa6_target x =
     (if x < 3 / 25 then 17 / 20 + (5 / 2) * (x - 3 / 25)
      else if x < 3 / 10 then 17 / 20 + (- (35 / 6)) * (x - 3 / 25)
      else if x < 13 / 25 then - (1 / 5) + (115 / 22) * (x - 3 / 10)
      else if x < 37 / 50 then 19 / 20 + (- (85 / 22)) * (x - 13 / 25)
      else if x < 22 / 25 then 1 / 10 + (55 / 14) * (x - 37 / 50)
      else 13 / 20 + (- (9 / 5)) * (x - 22 / 25))"

definition pwa6_thm1_12_4rail_sum :: "real \<Rightarrow> real" where
  "pwa6_thm1_12_4rail_sum x =
     17 / 20 + (5 / 2) * (x - 3 / 25)
     + ((365 / 33) * holst_relu (x - 3 / 10) + (600 / 77) * holst_relu (x - 37 / 50))
     - ((25 / 3) * holst_relu (x - 3 / 25) + (100 / 11) * holst_relu (x - 13 / 25)
        + (401 / 70) * holst_relu (x - 22 / 25))"

definition w3_tile_eval ::
  "real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real"
where
  "w3_tile_eval bias w0 a0 b0 w1 a1 b1 w2 a2 b2 x =
     bias
     + w0 * holst_relu (a0 * x + b0)
     + w1 * holst_relu (a1 * x + b1)
     + w2 * holst_relu (a2 * x + b2)"

definition pwa6_thm1_11_layer0 :: "real \<Rightarrow> real" where
  "pwa6_thm1_11_layer0 x =
     w3_tile_eval (3 / 25)
       (- 1) (- 1) (3 / 25)
       (- (7 / 3)) 1 (- (3 / 25))
       (146 / 33) 1 (- (3 / 10)) x"

definition pwa6_thm1_11_layer1 :: "real \<Rightarrow> real" where
  "pwa6_thm1_11_layer1 x =
     w3_tile_eval (31 / 50)
       (- 1) (- 1) (31 / 50)
       (- (121 / 119)) 1 (- (31 / 50))
       (4411 / 2975) 1 (- (251 / 275)) x"

definition pwa6_thm1_11_layer2 :: "real \<Rightarrow> real" where
  "pwa6_thm1_11_layer2 x =
     w3_tile_eval (19 / 20)
       (- (5 / 2)) (- 1) (4 / 25)
       (- (85 / 46)) 1 (- (4 / 25))
       0 1 (- (29 / 25)) x"

definition pwa6_thm1_11_cascade :: "real \<Rightarrow> real" where
  "pwa6_thm1_11_cascade x =
     pwa6_thm1_11_layer2 (pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x))"

lemma real_lin_eq_intro:
  fixes a1 a2 b1 b2 x :: real
  assumes ha: "a1 = a2"
    and hb: "b1 = b2"
  shows "a1 * x + b1 = a2 * x + b2"
  unfolding ha hb ..

lemma real_seg_to_affine:
  fixes y0 sl x x0 :: real
  shows "y0 + sl * (x - x0) = sl * x + (y0 - sl * x0)"
  by (simp add: algebra_simps)

lemma real_diff_as_affine:
  fixes x d :: real
  shows "x - d = 1 * x + (- d)"
  by simp

lemma real_zero_as_affine:
  fixes x :: real
  shows "0 = 0 * x + 0"
  by simp

lemma real_neuron_arg_comp:
  fixes aj A x B bj :: real
  shows "aj * (A * x + B) + bj = (aj * A) * x + (aj * B + bj)"
  by (simp add: algebra_simps)

lemma real_tile_collect:
  fixes bias w0 m0 c0 w1 m1 c1 w2 m2 c2 x :: real
  shows "bias + w0 * (m0 * x + c0) + w1 * (m1 * x + c1) + w2 * (m2 * x + c2)
         = (w0 * m0 + w1 * m1 + w2 * m2) * x + (bias + w0 * c0 + w1 * c1 + w2 * c2)"
  by (simp add: algebra_simps)

lemma real_tile_collect_w2_zero:
  fixes bias w0 m0 c0 w1 m1 c1 u2 x :: real
  shows "bias + w0 * (m0 * x + c0) + w1 * (m1 * x + c1) + 0 * u2
         = (w0 * m0 + w1 * m1) * x + (bias + w0 * c0 + w1 * c1)"
  by (simp add: algebra_simps)

lemma real_thm1_12_collect:
  fixes y0 a0 d0 kp1 mp1 cp1 kp2 mp2 cp2 kn0 mn0 cn0 kn1 mn1 cn1 kn2 mn2 cn2 x :: real
  shows "y0 + a0 * (x - d0)
         + (kp1 * (mp1 * x + cp1) + kp2 * (mp2 * x + cp2))
         - (kn0 * (mn0 * x + cn0) + kn1 * (mn1 * x + cn1) + kn2 * (mn2 * x + cn2))
         = (a0 + kp1 * mp1 + kp2 * mp2 - kn0 * mn0 - kn1 * mn1 - kn2 * mn2) * x
           + (y0 - a0 * d0 + kp1 * cp1 + kp2 * cp2 - kn0 * cn0 - kn1 * cn1 - kn2 * cn2)"
  by (simp add: algebra_simps)

lemma affine_nonneg_from_lo_pos:
  fixes m c lo x :: real
  assumes hm: "0 < m"
    and hbd: "0 \<le> m * lo + c"
    and hlo: "lo \<le> x"
  shows "0 \<le> m * x + c"
proof -
  have hm_nn: "0 \<le> m" using hm by linarith
  have "m * lo \<le> m * x" by (rule mult_left_mono[OF hlo hm_nn])
  then show ?thesis using hbd by linarith
qed

lemma affine_nonpos_from_hi_pos:
  fixes m c hi x :: real
  assumes hm: "0 < m"
    and hbd: "m * hi + c \<le> 0"
    and hhi: "x \<le> hi"
  shows "m * x + c \<le> 0"
proof -
  have hm_nn: "0 \<le> m" using hm by linarith
  have "m * x \<le> m * hi" by (rule mult_left_mono[OF hhi hm_nn])
  then show ?thesis using hbd by linarith
qed

lemma affine_nonneg_from_hi_neg:
  fixes m c hi x :: real
  assumes hm: "m < 0"
    and hbd: "0 \<le> m * hi + c"
    and hhi: "x \<le> hi"
  shows "0 \<le> m * x + c"
proof -
  have hmm_nn: "0 \<le> - m" using hm by linarith
  have "(- m) * x \<le> (- m) * hi" by (rule mult_left_mono[OF hhi hmm_nn])
  then have "m * hi \<le> m * x" unfolding mult_minus_left by linarith
  then show ?thesis using hbd by linarith
qed

lemma affine_nonpos_from_lo_neg:
  fixes m c lo x :: real
  assumes hm: "m < 0"
    and hbd: "m * lo + c \<le> 0"
    and hlo: "lo \<le> x"
  shows "m * x + c \<le> 0"
proof -
  have hmm_nn: "0 \<le> - m" using hm by linarith
  have "(- m) * lo \<le> (- m) * x" by (rule mult_left_mono[OF hlo hmm_nn])
  then have "m * x \<le> m * lo" unfolding mult_minus_left by linarith
  then show ?thesis using hbd by linarith
qed

lemma pwa6_interval_0_equiv:
  fixes x :: real
  assumes hhi_s: "x < 3 / 25"
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
proof -
  have hhi: "x \<le> 3 / 25" using hhi_s by linarith
  have h_targ_raw: "pwa6_target x = 17 / 20 + (5 / 2) * (x - 3 / 25)"
    unfolding pwa6_target_def using hhi_s by simp
  have h_targ: "pwa6_target x = (5 / 2) * x + (11 / 20)"
    unfolding h_targ_raw real_seg_to_affine
    by (rule real_lin_eq_intro) simp_all
  have hk_0_np: "x - 3 / 25 \<le> 0" using hhi by linarith
  have hr_0: "holst_relu (x - 3 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_0_np] real_zero_as_affine[of x]])
  have hk_1_np: "x - 3 / 10 \<le> 0" using hhi by linarith
  have hr_1: "holst_relu (x - 3 / 10) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_1_np] real_zero_as_affine[of x]])
  have hk_2_np: "x - 13 / 25 \<le> 0" using hhi by linarith
  have hr_2: "holst_relu (x - 13 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_2_np] real_zero_as_affine[of x]])
  have hk_3_np: "x - 37 / 50 \<le> 0" using hhi by linarith
  have hr_3: "holst_relu (x - 37 / 50) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_3_np] real_zero_as_affine[of x]])
  have hk_4_np: "x - 22 / 25 \<le> 0" using hhi by linarith
  have hr_4: "holst_relu (x - 22 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_4_np] real_zero_as_affine[of x]])
  have h_112: "pwa6_thm1_12_4rail_sum x = (5 / 2) * x + (11 / 20)"
    unfolding pwa6_thm1_12_4rail_sum_def hr_0 hr_1 hr_2 hr_3 hr_4 real_thm1_12_collect
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_12_4rail_sum x = pwa6_target x" unfolding h_112 h_targ ..
  have hbd_0_0: "0 \<le> (- 1) * x + (3 / 25)"
    by (rule affine_nonneg_from_hi_neg[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_0_0: "holst_relu ((- 1) * x + (3 / 25)) = (- 1) * x + (3 / 25)"
    by (rule holst_relu_nonneg[OF hbd_0_0])
  have hbd_0_1: "1 * x + (- (3 / 25)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_0_1: "holst_relu (1 * x + (- (3 / 25))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_1] real_zero_as_affine[of x]])
  have hbd_0_2: "1 * x + (- (3 / 10)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_0_2: "holst_relu (1 * x + (- (3 / 10))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_2] real_zero_as_affine[of x]])
  have h_L0: "pwa6_thm1_11_layer0 x = 1 * x + 0"
    unfolding pwa6_thm1_11_layer0_def w3_tile_eval_def
    unfolding hnr_0_0 hnr_0_1 hnr_0_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_1_0: "(- 1) * (1 * x + 0) + (31 / 50) = (- 1) * x + (31 / 50)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_0: "0 \<le> (- 1) * x + (31 / 50)"
    by (rule affine_nonneg_from_hi_neg[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_1_0: "holst_relu ((- 1) * x + (31 / 50)) = (- 1) * x + (31 / 50)"
    by (rule holst_relu_nonneg[OF hbd_1_0])
  have harg_1_1: "1 * (1 * x + 0) + (- (31 / 50)) = 1 * x + (- (31 / 50))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_1: "1 * x + (- (31 / 50)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_1_1: "holst_relu (1 * x + (- (31 / 50))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_1] real_zero_as_affine[of x]])
  have harg_1_2: "1 * (1 * x + 0) + (- (251 / 275)) = 1 * x + (- (251 / 275))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_2: "1 * x + (- (251 / 275)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_1_2: "holst_relu (1 * x + (- (251 / 275))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_2] real_zero_as_affine[of x]])
  have h_L1: "pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x) = 1 * x + 0"
    unfolding pwa6_thm1_11_layer1_def w3_tile_eval_def h_L0
    unfolding harg_1_0 harg_1_1 harg_1_2 hnr_1_0 hnr_1_1 hnr_1_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_2_0: "(- 1) * (1 * x + 0) + (4 / 25) = (- 1) * x + (4 / 25)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_0: "0 \<le> (- 1) * x + (4 / 25)"
    by (rule affine_nonneg_from_hi_neg[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_2_0: "holst_relu ((- 1) * x + (4 / 25)) = (- 1) * x + (4 / 25)"
    by (rule holst_relu_nonneg[OF hbd_2_0])
  have harg_2_1: "1 * (1 * x + 0) + (- (4 / 25)) = 1 * x + (- (4 / 25))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_1: "1 * x + (- (4 / 25)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "3 / 25"]) (simp_all add: hhi)
  have hnr_2_1: "holst_relu (1 * x + (- (4 / 25))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_2_1] real_zero_as_affine[of x]])
  have h_L2: "pwa6_thm1_11_cascade x = (5 / 2) * x + (11 / 20)"
    unfolding pwa6_thm1_11_cascade_def pwa6_thm1_11_layer2_def w3_tile_eval_def h_L1
    unfolding harg_2_0 harg_2_1 hnr_2_0 hnr_2_1 real_tile_collect_w2_zero
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_11_cascade x = pwa6_target x" unfolding h_L2 h_targ ..
qed
lemma pwa6_interval_1_equiv:
  fixes x :: real
  assumes hlo: "3 / 25 \<le> x"
    and hhi_s: "x < 3 / 10"
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
proof -
  have hhi: "x \<le> 3 / 10" using hhi_s by linarith
  have h_not_0: "\<not> (x < 3 / 25)" using hlo by linarith
  have h_targ_raw: "pwa6_target x = 17 / 20 + (- (35 / 6)) * (x - 3 / 25)"
    unfolding pwa6_target_def using hhi_s h_not_0 by simp
  have h_targ: "pwa6_target x = (- (35 / 6)) * x + (31 / 20)"
    unfolding h_targ_raw real_seg_to_affine
    by (rule real_lin_eq_intro) simp_all
  have hk_0_nn: "0 \<le> x - 3 / 25" using hlo by linarith
  have hr_0: "holst_relu (x - 3 / 25) = 1 * x + (- (3 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_0_nn] real_diff_as_affine])
  have hk_1_np: "x - 3 / 10 \<le> 0" using hhi by linarith
  have hr_1: "holst_relu (x - 3 / 10) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_1_np] real_zero_as_affine[of x]])
  have hk_2_np: "x - 13 / 25 \<le> 0" using hhi by linarith
  have hr_2: "holst_relu (x - 13 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_2_np] real_zero_as_affine[of x]])
  have hk_3_np: "x - 37 / 50 \<le> 0" using hhi by linarith
  have hr_3: "holst_relu (x - 37 / 50) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_3_np] real_zero_as_affine[of x]])
  have hk_4_np: "x - 22 / 25 \<le> 0" using hhi by linarith
  have hr_4: "holst_relu (x - 22 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_4_np] real_zero_as_affine[of x]])
  have h_112: "pwa6_thm1_12_4rail_sum x = (- (35 / 6)) * x + (31 / 20)"
    unfolding pwa6_thm1_12_4rail_sum_def hr_0 hr_1 hr_2 hr_3 hr_4 real_thm1_12_collect
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_12_4rail_sum x = pwa6_target x" unfolding h_112 h_targ ..
  have hbd_0_0: "(- 1) * x + (3 / 25) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_0_0: "holst_relu ((- 1) * x + (3 / 25)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_0] real_zero_as_affine[of x]])
  have hbd_0_1: "0 \<le> 1 * x + (- (3 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_0_1: "holst_relu (1 * x + (- (3 / 25))) = 1 * x + (- (3 / 25))"
    by (rule holst_relu_nonneg[OF hbd_0_1])
  have hbd_0_2: "1 * x + (- (3 / 10)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "3 / 10"]) (simp_all add: hhi)
  have hnr_0_2: "holst_relu (1 * x + (- (3 / 10))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_2] real_zero_as_affine[of x]])
  have h_L0: "pwa6_thm1_11_layer0 x = (- (7 / 3)) * x + (2 / 5)"
    unfolding pwa6_thm1_11_layer0_def w3_tile_eval_def
    unfolding hnr_0_0 hnr_0_1 hnr_0_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_1_0: "(- 1) * ((- (7 / 3)) * x + (2 / 5)) + (31 / 50) = (7 / 3) * x + (11 / 50)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_0: "0 \<le> (7 / 3) * x + (11 / 50)"
    by (rule affine_nonneg_from_lo_pos[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_1_0: "holst_relu ((7 / 3) * x + (11 / 50)) = (7 / 3) * x + (11 / 50)"
    by (rule holst_relu_nonneg[OF hbd_1_0])
  have harg_1_1: "1 * ((- (7 / 3)) * x + (2 / 5)) + (- (31 / 50)) = (- (7 / 3)) * x + (- (11 / 50))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_1: "(- (7 / 3)) * x + (- (11 / 50)) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_1_1: "holst_relu ((- (7 / 3)) * x + (- (11 / 50))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_1] real_zero_as_affine[of x]])
  have harg_1_2: "1 * ((- (7 / 3)) * x + (2 / 5)) + (- (251 / 275)) = (- (7 / 3)) * x + (- (141 / 275))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_2: "(- (7 / 3)) * x + (- (141 / 275)) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_1_2: "holst_relu ((- (7 / 3)) * x + (- (141 / 275))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_2] real_zero_as_affine[of x]])
  have h_L1: "pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x) = (- (7 / 3)) * x + (2 / 5)"
    unfolding pwa6_thm1_11_layer1_def w3_tile_eval_def h_L0
    unfolding harg_1_0 harg_1_1 harg_1_2 hnr_1_0 hnr_1_1 hnr_1_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_2_0: "(- 1) * ((- (7 / 3)) * x + (2 / 5)) + (4 / 25) = (7 / 3) * x + (- (6 / 25))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_0: "0 \<le> (7 / 3) * x + (- (6 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_2_0: "holst_relu ((7 / 3) * x + (- (6 / 25))) = (7 / 3) * x + (- (6 / 25))"
    by (rule holst_relu_nonneg[OF hbd_2_0])
  have harg_2_1: "1 * ((- (7 / 3)) * x + (2 / 5)) + (- (4 / 25)) = (- (7 / 3)) * x + (6 / 25)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_1: "(- (7 / 3)) * x + (6 / 25) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "3 / 25"]) (simp_all add: hlo)
  have hnr_2_1: "holst_relu ((- (7 / 3)) * x + (6 / 25)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_2_1] real_zero_as_affine[of x]])
  have h_L2: "pwa6_thm1_11_cascade x = (- (35 / 6)) * x + (31 / 20)"
    unfolding pwa6_thm1_11_cascade_def pwa6_thm1_11_layer2_def w3_tile_eval_def h_L1
    unfolding harg_2_0 harg_2_1 hnr_2_0 hnr_2_1 real_tile_collect_w2_zero
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_11_cascade x = pwa6_target x" unfolding h_L2 h_targ ..
qed
lemma pwa6_interval_2_equiv:
  fixes x :: real
  assumes hlo: "3 / 10 \<le> x"
    and hhi_s: "x < 13 / 25"
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
proof -
  have hhi: "x \<le> 13 / 25" using hhi_s by linarith
  have h_not_0: "\<not> (x < 3 / 25)" using hlo by linarith
  have h_not_1: "\<not> (x < 3 / 10)" using hlo by linarith
  have h_targ_raw: "pwa6_target x = - (1 / 5) + (115 / 22) * (x - 3 / 10)"
    unfolding pwa6_target_def using hhi_s h_not_0 h_not_1 by simp
  have h_targ: "pwa6_target x = (115 / 22) * x + (- (389 / 220))"
    unfolding h_targ_raw real_seg_to_affine
    by (rule real_lin_eq_intro) simp_all
  have hk_0_nn: "0 \<le> x - 3 / 25" using hlo by linarith
  have hr_0: "holst_relu (x - 3 / 25) = 1 * x + (- (3 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_0_nn] real_diff_as_affine])
  have hk_1_nn: "0 \<le> x - 3 / 10" using hlo by linarith
  have hr_1: "holst_relu (x - 3 / 10) = 1 * x + (- (3 / 10))"
    by (rule trans[OF holst_relu_nonneg[OF hk_1_nn] real_diff_as_affine])
  have hk_2_np: "x - 13 / 25 \<le> 0" using hhi by linarith
  have hr_2: "holst_relu (x - 13 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_2_np] real_zero_as_affine[of x]])
  have hk_3_np: "x - 37 / 50 \<le> 0" using hhi by linarith
  have hr_3: "holst_relu (x - 37 / 50) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_3_np] real_zero_as_affine[of x]])
  have hk_4_np: "x - 22 / 25 \<le> 0" using hhi by linarith
  have hr_4: "holst_relu (x - 22 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_4_np] real_zero_as_affine[of x]])
  have h_112: "pwa6_thm1_12_4rail_sum x = (115 / 22) * x + (- (389 / 220))"
    unfolding pwa6_thm1_12_4rail_sum_def hr_0 hr_1 hr_2 hr_3 hr_4 real_thm1_12_collect
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_12_4rail_sum x = pwa6_target x" unfolding h_112 h_targ ..
  have hbd_0_0: "(- 1) * x + (3 / 25) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "3 / 10"]) (simp_all add: hlo)
  have hnr_0_0: "holst_relu ((- 1) * x + (3 / 25)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_0] real_zero_as_affine[of x]])
  have hbd_0_1: "0 \<le> 1 * x + (- (3 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "3 / 10"]) (simp_all add: hlo)
  have hnr_0_1: "holst_relu (1 * x + (- (3 / 25))) = 1 * x + (- (3 / 25))"
    by (rule holst_relu_nonneg[OF hbd_0_1])
  have hbd_0_2: "0 \<le> 1 * x + (- (3 / 10))"
    by (rule affine_nonneg_from_lo_pos[where lo = "3 / 10"]) (simp_all add: hlo)
  have hnr_0_2: "holst_relu (1 * x + (- (3 / 10))) = 1 * x + (- (3 / 10))"
    by (rule holst_relu_nonneg[OF hbd_0_2])
  have h_L0: "pwa6_thm1_11_layer0 x = (23 / 11) * x + (- (51 / 55))"
    unfolding pwa6_thm1_11_layer0_def w3_tile_eval_def
    unfolding hnr_0_0 hnr_0_1 hnr_0_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_1_0: "(- 1) * ((23 / 11) * x + (- (51 / 55))) + (31 / 50) = (- (23 / 11)) * x + (851 / 550)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_0: "0 \<le> (- (23 / 11)) * x + (851 / 550)"
    by (rule affine_nonneg_from_hi_neg[where hi = "13 / 25"]) (simp_all add: hhi)
  have hnr_1_0: "holst_relu ((- (23 / 11)) * x + (851 / 550)) = (- (23 / 11)) * x + (851 / 550)"
    by (rule holst_relu_nonneg[OF hbd_1_0])
  have harg_1_1: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (31 / 50)) = (23 / 11) * x + (- (851 / 550))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_1: "(23 / 11) * x + (- (851 / 550)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "13 / 25"]) (simp_all add: hhi)
  have hnr_1_1: "holst_relu ((23 / 11) * x + (- (851 / 550))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_1] real_zero_as_affine[of x]])
  have harg_1_2: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (251 / 275)) = (23 / 11) * x + (- (46 / 25))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_2: "(23 / 11) * x + (- (46 / 25)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "13 / 25"]) (simp_all add: hhi)
  have hnr_1_2: "holst_relu ((23 / 11) * x + (- (46 / 25))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_2] real_zero_as_affine[of x]])
  have h_L1: "pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x) = (23 / 11) * x + (- (51 / 55))"
    unfolding pwa6_thm1_11_layer1_def w3_tile_eval_def h_L0
    unfolding harg_1_0 harg_1_1 harg_1_2 hnr_1_0 hnr_1_1 hnr_1_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_2_0: "(- 1) * ((23 / 11) * x + (- (51 / 55))) + (4 / 25) = (- (23 / 11)) * x + (299 / 275)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_0: "0 \<le> (- (23 / 11)) * x + (299 / 275)"
    by (rule affine_nonneg_from_hi_neg[where hi = "13 / 25"]) (simp_all add: hhi)
  have hnr_2_0: "holst_relu ((- (23 / 11)) * x + (299 / 275)) = (- (23 / 11)) * x + (299 / 275)"
    by (rule holst_relu_nonneg[OF hbd_2_0])
  have harg_2_1: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (4 / 25)) = (23 / 11) * x + (- (299 / 275))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_1: "(23 / 11) * x + (- (299 / 275)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "13 / 25"]) (simp_all add: hhi)
  have hnr_2_1: "holst_relu ((23 / 11) * x + (- (299 / 275))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_2_1] real_zero_as_affine[of x]])
  have h_L2: "pwa6_thm1_11_cascade x = (115 / 22) * x + (- (389 / 220))"
    unfolding pwa6_thm1_11_cascade_def pwa6_thm1_11_layer2_def w3_tile_eval_def h_L1
    unfolding harg_2_0 harg_2_1 hnr_2_0 hnr_2_1 real_tile_collect_w2_zero
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_11_cascade x = pwa6_target x" unfolding h_L2 h_targ ..
qed
lemma pwa6_interval_3_equiv:
  fixes x :: real
  assumes hlo: "13 / 25 \<le> x"
    and hhi_s: "x < 37 / 50"
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
proof -
  have hhi: "x \<le> 37 / 50" using hhi_s by linarith
  have h_not_0: "\<not> (x < 3 / 25)" using hlo by linarith
  have h_not_1: "\<not> (x < 3 / 10)" using hlo by linarith
  have h_not_2: "\<not> (x < 13 / 25)" using hlo by linarith
  have h_targ_raw: "pwa6_target x = 19 / 20 + (- (85 / 22)) * (x - 13 / 25)"
    unfolding pwa6_target_def using hhi_s h_not_0 h_not_1 h_not_2 by simp
  have h_targ: "pwa6_target x = (- (85 / 22)) * x + (651 / 220)"
    unfolding h_targ_raw real_seg_to_affine
    by (rule real_lin_eq_intro) simp_all
  have hk_0_nn: "0 \<le> x - 3 / 25" using hlo by linarith
  have hr_0: "holst_relu (x - 3 / 25) = 1 * x + (- (3 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_0_nn] real_diff_as_affine])
  have hk_1_nn: "0 \<le> x - 3 / 10" using hlo by linarith
  have hr_1: "holst_relu (x - 3 / 10) = 1 * x + (- (3 / 10))"
    by (rule trans[OF holst_relu_nonneg[OF hk_1_nn] real_diff_as_affine])
  have hk_2_nn: "0 \<le> x - 13 / 25" using hlo by linarith
  have hr_2: "holst_relu (x - 13 / 25) = 1 * x + (- (13 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_2_nn] real_diff_as_affine])
  have hk_3_np: "x - 37 / 50 \<le> 0" using hhi by linarith
  have hr_3: "holst_relu (x - 37 / 50) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_3_np] real_zero_as_affine[of x]])
  have hk_4_np: "x - 22 / 25 \<le> 0" using hhi by linarith
  have hr_4: "holst_relu (x - 22 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_4_np] real_zero_as_affine[of x]])
  have h_112: "pwa6_thm1_12_4rail_sum x = (- (85 / 22)) * x + (651 / 220)"
    unfolding pwa6_thm1_12_4rail_sum_def hr_0 hr_1 hr_2 hr_3 hr_4 real_thm1_12_collect
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_12_4rail_sum x = pwa6_target x" unfolding h_112 h_targ ..
  have hbd_0_0: "(- 1) * x + (3 / 25) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "13 / 25"]) (simp_all add: hlo)
  have hnr_0_0: "holst_relu ((- 1) * x + (3 / 25)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_0] real_zero_as_affine[of x]])
  have hbd_0_1: "0 \<le> 1 * x + (- (3 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "13 / 25"]) (simp_all add: hlo)
  have hnr_0_1: "holst_relu (1 * x + (- (3 / 25))) = 1 * x + (- (3 / 25))"
    by (rule holst_relu_nonneg[OF hbd_0_1])
  have hbd_0_2: "0 \<le> 1 * x + (- (3 / 10))"
    by (rule affine_nonneg_from_lo_pos[where lo = "13 / 25"]) (simp_all add: hlo)
  have hnr_0_2: "holst_relu (1 * x + (- (3 / 10))) = 1 * x + (- (3 / 10))"
    by (rule holst_relu_nonneg[OF hbd_0_2])
  have h_L0: "pwa6_thm1_11_layer0 x = (23 / 11) * x + (- (51 / 55))"
    unfolding pwa6_thm1_11_layer0_def w3_tile_eval_def
    unfolding hnr_0_0 hnr_0_1 hnr_0_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_1_0: "(- 1) * ((23 / 11) * x + (- (51 / 55))) + (31 / 50) = (- (23 / 11)) * x + (851 / 550)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_0: "0 \<le> (- (23 / 11)) * x + (851 / 550)"
    by (rule affine_nonneg_from_hi_neg[where hi = "37 / 50"]) (simp_all add: hhi)
  have hnr_1_0: "holst_relu ((- (23 / 11)) * x + (851 / 550)) = (- (23 / 11)) * x + (851 / 550)"
    by (rule holst_relu_nonneg[OF hbd_1_0])
  have harg_1_1: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (31 / 50)) = (23 / 11) * x + (- (851 / 550))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_1: "(23 / 11) * x + (- (851 / 550)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "37 / 50"]) (simp_all add: hhi)
  have hnr_1_1: "holst_relu ((23 / 11) * x + (- (851 / 550))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_1] real_zero_as_affine[of x]])
  have harg_1_2: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (251 / 275)) = (23 / 11) * x + (- (46 / 25))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_2: "(23 / 11) * x + (- (46 / 25)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "37 / 50"]) (simp_all add: hhi)
  have hnr_1_2: "holst_relu ((23 / 11) * x + (- (46 / 25))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_2] real_zero_as_affine[of x]])
  have h_L1: "pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x) = (23 / 11) * x + (- (51 / 55))"
    unfolding pwa6_thm1_11_layer1_def w3_tile_eval_def h_L0
    unfolding harg_1_0 harg_1_1 harg_1_2 hnr_1_0 hnr_1_1 hnr_1_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_2_0: "(- 1) * ((23 / 11) * x + (- (51 / 55))) + (4 / 25) = (- (23 / 11)) * x + (299 / 275)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_0: "(- (23 / 11)) * x + (299 / 275) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "13 / 25"]) (simp_all add: hlo)
  have hnr_2_0: "holst_relu ((- (23 / 11)) * x + (299 / 275)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_2_0] real_zero_as_affine[of x]])
  have harg_2_1: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (4 / 25)) = (23 / 11) * x + (- (299 / 275))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_1: "0 \<le> (23 / 11) * x + (- (299 / 275))"
    by (rule affine_nonneg_from_lo_pos[where lo = "13 / 25"]) (simp_all add: hlo)
  have hnr_2_1: "holst_relu ((23 / 11) * x + (- (299 / 275))) = (23 / 11) * x + (- (299 / 275))"
    by (rule holst_relu_nonneg[OF hbd_2_1])
  have h_L2: "pwa6_thm1_11_cascade x = (- (85 / 22)) * x + (651 / 220)"
    unfolding pwa6_thm1_11_cascade_def pwa6_thm1_11_layer2_def w3_tile_eval_def h_L1
    unfolding harg_2_0 harg_2_1 hnr_2_0 hnr_2_1 real_tile_collect_w2_zero
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_11_cascade x = pwa6_target x" unfolding h_L2 h_targ ..
qed
lemma pwa6_interval_4_equiv:
  fixes x :: real
  assumes hlo: "37 / 50 \<le> x"
    and hhi_s: "x < 22 / 25"
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
proof -
  have hhi: "x \<le> 22 / 25" using hhi_s by linarith
  have h_not_0: "\<not> (x < 3 / 25)" using hlo by linarith
  have h_not_1: "\<not> (x < 3 / 10)" using hlo by linarith
  have h_not_2: "\<not> (x < 13 / 25)" using hlo by linarith
  have h_not_3: "\<not> (x < 37 / 50)" using hlo by linarith
  have h_targ_raw: "pwa6_target x = 1 / 10 + (55 / 14) * (x - 37 / 50)"
    unfolding pwa6_target_def using hhi_s h_not_0 h_not_1 h_not_2 h_not_3 by simp
  have h_targ: "pwa6_target x = (55 / 14) * x + (- (393 / 140))"
    unfolding h_targ_raw real_seg_to_affine
    by (rule real_lin_eq_intro) simp_all
  have hk_0_nn: "0 \<le> x - 3 / 25" using hlo by linarith
  have hr_0: "holst_relu (x - 3 / 25) = 1 * x + (- (3 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_0_nn] real_diff_as_affine])
  have hk_1_nn: "0 \<le> x - 3 / 10" using hlo by linarith
  have hr_1: "holst_relu (x - 3 / 10) = 1 * x + (- (3 / 10))"
    by (rule trans[OF holst_relu_nonneg[OF hk_1_nn] real_diff_as_affine])
  have hk_2_nn: "0 \<le> x - 13 / 25" using hlo by linarith
  have hr_2: "holst_relu (x - 13 / 25) = 1 * x + (- (13 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_2_nn] real_diff_as_affine])
  have hk_3_nn: "0 \<le> x - 37 / 50" using hlo by linarith
  have hr_3: "holst_relu (x - 37 / 50) = 1 * x + (- (37 / 50))"
    by (rule trans[OF holst_relu_nonneg[OF hk_3_nn] real_diff_as_affine])
  have hk_4_np: "x - 22 / 25 \<le> 0" using hhi by linarith
  have hr_4: "holst_relu (x - 22 / 25) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hk_4_np] real_zero_as_affine[of x]])
  have h_112: "pwa6_thm1_12_4rail_sum x = (55 / 14) * x + (- (393 / 140))"
    unfolding pwa6_thm1_12_4rail_sum_def hr_0 hr_1 hr_2 hr_3 hr_4 real_thm1_12_collect
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_12_4rail_sum x = pwa6_target x" unfolding h_112 h_targ ..
  have hbd_0_0: "(- 1) * x + (3 / 25) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "37 / 50"]) (simp_all add: hlo)
  have hnr_0_0: "holst_relu ((- 1) * x + (3 / 25)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_0] real_zero_as_affine[of x]])
  have hbd_0_1: "0 \<le> 1 * x + (- (3 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "37 / 50"]) (simp_all add: hlo)
  have hnr_0_1: "holst_relu (1 * x + (- (3 / 25))) = 1 * x + (- (3 / 25))"
    by (rule holst_relu_nonneg[OF hbd_0_1])
  have hbd_0_2: "0 \<le> 1 * x + (- (3 / 10))"
    by (rule affine_nonneg_from_lo_pos[where lo = "37 / 50"]) (simp_all add: hlo)
  have hnr_0_2: "holst_relu (1 * x + (- (3 / 10))) = 1 * x + (- (3 / 10))"
    by (rule holst_relu_nonneg[OF hbd_0_2])
  have h_L0: "pwa6_thm1_11_layer0 x = (23 / 11) * x + (- (51 / 55))"
    unfolding pwa6_thm1_11_layer0_def w3_tile_eval_def
    unfolding hnr_0_0 hnr_0_1 hnr_0_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_1_0: "(- 1) * ((23 / 11) * x + (- (51 / 55))) + (31 / 50) = (- (23 / 11)) * x + (851 / 550)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_0: "(- (23 / 11)) * x + (851 / 550) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "37 / 50"]) (simp_all add: hlo)
  have hnr_1_0: "holst_relu ((- (23 / 11)) * x + (851 / 550)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_0] real_zero_as_affine[of x]])
  have harg_1_1: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (31 / 50)) = (23 / 11) * x + (- (851 / 550))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_1: "0 \<le> (23 / 11) * x + (- (851 / 550))"
    by (rule affine_nonneg_from_lo_pos[where lo = "37 / 50"]) (simp_all add: hlo)
  have hnr_1_1: "holst_relu ((23 / 11) * x + (- (851 / 550))) = (23 / 11) * x + (- (851 / 550))"
    by (rule holst_relu_nonneg[OF hbd_1_1])
  have harg_1_2: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (251 / 275)) = (23 / 11) * x + (- (46 / 25))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_2: "(23 / 11) * x + (- (46 / 25)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "22 / 25"]) (simp_all add: hhi)
  have hnr_1_2: "holst_relu ((23 / 11) * x + (- (46 / 25))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_2] real_zero_as_affine[of x]])
  have h_L1: "pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x) = (- (253 / 119)) * x + (261 / 119)"
    unfolding pwa6_thm1_11_layer1_def w3_tile_eval_def h_L0
    unfolding harg_1_0 harg_1_1 harg_1_2 hnr_1_0 hnr_1_1 hnr_1_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_2_0: "(- 1) * ((- (253 / 119)) * x + (261 / 119)) + (4 / 25) = (253 / 119) * x + (- (6049 / 2975))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_0: "(253 / 119) * x + (- (6049 / 2975)) \<le> 0"
    by (rule affine_nonpos_from_hi_pos[where hi = "22 / 25"]) (simp_all add: hhi)
  have hnr_2_0: "holst_relu ((253 / 119) * x + (- (6049 / 2975))) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_2_0] real_zero_as_affine[of x]])
  have harg_2_1: "1 * ((- (253 / 119)) * x + (261 / 119)) + (- (4 / 25)) = (- (253 / 119)) * x + (6049 / 2975)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_1: "0 \<le> (- (253 / 119)) * x + (6049 / 2975)"
    by (rule affine_nonneg_from_hi_neg[where hi = "22 / 25"]) (simp_all add: hhi)
  have hnr_2_1: "holst_relu ((- (253 / 119)) * x + (6049 / 2975)) = (- (253 / 119)) * x + (6049 / 2975)"
    by (rule holst_relu_nonneg[OF hbd_2_1])
  have h_L2: "pwa6_thm1_11_cascade x = (55 / 14) * x + (- (393 / 140))"
    unfolding pwa6_thm1_11_cascade_def pwa6_thm1_11_layer2_def w3_tile_eval_def h_L1
    unfolding harg_2_0 harg_2_1 hnr_2_0 hnr_2_1 real_tile_collect_w2_zero
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_11_cascade x = pwa6_target x" unfolding h_L2 h_targ ..
qed
lemma pwa6_interval_5_equiv:
  fixes x :: real
  assumes hlo: "22 / 25 \<le> x"
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
proof -
  have h_not_0: "\<not> (x < 3 / 25)" using hlo by linarith
  have h_not_1: "\<not> (x < 3 / 10)" using hlo by linarith
  have h_not_2: "\<not> (x < 13 / 25)" using hlo by linarith
  have h_not_3: "\<not> (x < 37 / 50)" using hlo by linarith
  have h_not_4: "\<not> (x < 22 / 25)" using hlo by linarith
  have h_targ_raw: "pwa6_target x = 13 / 20 + (- (9 / 5)) * (x - 22 / 25)"
    unfolding pwa6_target_def using h_not_0 h_not_1 h_not_2 h_not_3 h_not_4 by simp
  have h_targ: "pwa6_target x = (- (9 / 5)) * x + (1117 / 500)"
    unfolding h_targ_raw real_seg_to_affine
    by (rule real_lin_eq_intro) simp_all
  have hk_0_nn: "0 \<le> x - 3 / 25" using hlo by linarith
  have hr_0: "holst_relu (x - 3 / 25) = 1 * x + (- (3 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_0_nn] real_diff_as_affine])
  have hk_1_nn: "0 \<le> x - 3 / 10" using hlo by linarith
  have hr_1: "holst_relu (x - 3 / 10) = 1 * x + (- (3 / 10))"
    by (rule trans[OF holst_relu_nonneg[OF hk_1_nn] real_diff_as_affine])
  have hk_2_nn: "0 \<le> x - 13 / 25" using hlo by linarith
  have hr_2: "holst_relu (x - 13 / 25) = 1 * x + (- (13 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_2_nn] real_diff_as_affine])
  have hk_3_nn: "0 \<le> x - 37 / 50" using hlo by linarith
  have hr_3: "holst_relu (x - 37 / 50) = 1 * x + (- (37 / 50))"
    by (rule trans[OF holst_relu_nonneg[OF hk_3_nn] real_diff_as_affine])
  have hk_4_nn: "0 \<le> x - 22 / 25" using hlo by linarith
  have hr_4: "holst_relu (x - 22 / 25) = 1 * x + (- (22 / 25))"
    by (rule trans[OF holst_relu_nonneg[OF hk_4_nn] real_diff_as_affine])
  have h_112: "pwa6_thm1_12_4rail_sum x = (- (9 / 5)) * x + (1117 / 500)"
    unfolding pwa6_thm1_12_4rail_sum_def hr_0 hr_1 hr_2 hr_3 hr_4 real_thm1_12_collect
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_12_4rail_sum x = pwa6_target x" unfolding h_112 h_targ ..
  have hbd_0_0: "(- 1) * x + (3 / 25) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_0_0: "holst_relu ((- 1) * x + (3 / 25)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_0_0] real_zero_as_affine[of x]])
  have hbd_0_1: "0 \<le> 1 * x + (- (3 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_0_1: "holst_relu (1 * x + (- (3 / 25))) = 1 * x + (- (3 / 25))"
    by (rule holst_relu_nonneg[OF hbd_0_1])
  have hbd_0_2: "0 \<le> 1 * x + (- (3 / 10))"
    by (rule affine_nonneg_from_lo_pos[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_0_2: "holst_relu (1 * x + (- (3 / 10))) = 1 * x + (- (3 / 10))"
    by (rule holst_relu_nonneg[OF hbd_0_2])
  have h_L0: "pwa6_thm1_11_layer0 x = (23 / 11) * x + (- (51 / 55))"
    unfolding pwa6_thm1_11_layer0_def w3_tile_eval_def
    unfolding hnr_0_0 hnr_0_1 hnr_0_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_1_0: "(- 1) * ((23 / 11) * x + (- (51 / 55))) + (31 / 50) = (- (23 / 11)) * x + (851 / 550)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_0: "(- (23 / 11)) * x + (851 / 550) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_1_0: "holst_relu ((- (23 / 11)) * x + (851 / 550)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_1_0] real_zero_as_affine[of x]])
  have harg_1_1: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (31 / 50)) = (23 / 11) * x + (- (851 / 550))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_1: "0 \<le> (23 / 11) * x + (- (851 / 550))"
    by (rule affine_nonneg_from_lo_pos[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_1_1: "holst_relu ((23 / 11) * x + (- (851 / 550))) = (23 / 11) * x + (- (851 / 550))"
    by (rule holst_relu_nonneg[OF hbd_1_1])
  have harg_1_2: "1 * ((23 / 11) * x + (- (51 / 55))) + (- (251 / 275)) = (23 / 11) * x + (- (46 / 25))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_1_2: "0 \<le> (23 / 11) * x + (- (46 / 25))"
    by (rule affine_nonneg_from_lo_pos[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_1_2: "holst_relu ((23 / 11) * x + (- (46 / 25))) = (23 / 11) * x + (- (46 / 25))"
    by (rule holst_relu_nonneg[OF hbd_1_2])
  have h_L1: "pwa6_thm1_11_layer1 (pwa6_thm1_11_layer0 x) = (414 / 425) * x + (- (5683 / 10625))"
    unfolding pwa6_thm1_11_layer1_def w3_tile_eval_def h_L0
    unfolding harg_1_0 harg_1_1 harg_1_2 hnr_1_0 hnr_1_1 hnr_1_2 real_tile_collect
    by (rule real_lin_eq_intro) simp_all
  have harg_2_0: "(- 1) * ((414 / 425) * x + (- (5683 / 10625))) + (4 / 25) = (- (414 / 425)) * x + (7383 / 10625)"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_0: "(- (414 / 425)) * x + (7383 / 10625) \<le> 0"
    by (rule affine_nonpos_from_lo_neg[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_2_0: "holst_relu ((- (414 / 425)) * x + (7383 / 10625)) = 0 * x + 0"
    by (rule trans[OF holst_relu_nonpos[OF hbd_2_0] real_zero_as_affine[of x]])
  have harg_2_1: "1 * ((414 / 425) * x + (- (5683 / 10625))) + (- (4 / 25)) = (414 / 425) * x + (- (7383 / 10625))"
    unfolding real_neuron_arg_comp by (rule real_lin_eq_intro) simp_all
  have hbd_2_1: "0 \<le> (414 / 425) * x + (- (7383 / 10625))"
    by (rule affine_nonneg_from_lo_pos[where lo = "22 / 25"]) (simp_all add: hlo)
  have hnr_2_1: "holst_relu ((414 / 425) * x + (- (7383 / 10625))) = (414 / 425) * x + (- (7383 / 10625))"
    by (rule holst_relu_nonneg[OF hbd_2_1])
  have h_L2: "pwa6_thm1_11_cascade x = (- (9 / 5)) * x + (1117 / 500)"
    unfolding pwa6_thm1_11_cascade_def pwa6_thm1_11_layer2_def w3_tile_eval_def h_L1
    unfolding harg_2_0 harg_2_1 hnr_2_0 hnr_2_1 real_tile_collect_w2_zero
    by (rule real_lin_eq_intro) simp_all
  show "pwa6_thm1_11_cascade x = pwa6_target x" unfolding h_L2 h_targ ..
qed

theorem holstermann_thm1_12_and_thm1_11_exact_equivalence:
  fixes x :: real
  shows "pwa6_thm1_12_4rail_sum x = pwa6_target x"
    and "pwa6_thm1_11_cascade x = pwa6_target x"
    and "pwa6_thm1_12_4rail_sum x = pwa6_thm1_11_cascade x"
proof -
  have h_both:
    "pwa6_thm1_12_4rail_sum x = pwa6_target x \<and> pwa6_thm1_11_cascade x = pwa6_target x"
  proof (cases "x < 3 / 25")
    case True
    show ?thesis
      by (rule conjI[OF pwa6_interval_0_equiv(1)[OF True] pwa6_interval_0_equiv(2)[OF True]])
  next
    case False
    have hge0: "3 / 25 \<le> x" using False by linarith
    show ?thesis
    proof (cases "x < 3 / 10")
      case True
      show ?thesis
        by (rule conjI[OF pwa6_interval_1_equiv(1)[OF hge0 True] pwa6_interval_1_equiv(2)[OF hge0 True]])
    next
      case False
      have hge1: "3 / 10 \<le> x" using False by linarith
      show ?thesis
      proof (cases "x < 13 / 25")
        case True
        show ?thesis
          by (rule conjI[OF pwa6_interval_2_equiv(1)[OF hge1 True] pwa6_interval_2_equiv(2)[OF hge1 True]])
      next
        case False
        have hge2: "13 / 25 \<le> x" using False by linarith
        show ?thesis
        proof (cases "x < 37 / 50")
          case True
          show ?thesis
            by (rule conjI[OF pwa6_interval_3_equiv(1)[OF hge2 True] pwa6_interval_3_equiv(2)[OF hge2 True]])
        next
          case False
          have hge3: "37 / 50 \<le> x" using False by linarith
          show ?thesis
          proof (cases "x < 22 / 25")
            case True
            show ?thesis
              by (rule conjI[OF pwa6_interval_4_equiv(1)[OF hge3 True] pwa6_interval_4_equiv(2)[OF hge3 True]])
          next
            case False
            have hge4: "22 / 25 \<le> x" using False by linarith
            show ?thesis
              by (rule conjI[OF pwa6_interval_5_equiv(1)[OF hge4] pwa6_interval_5_equiv(2)[OF hge4]])
          qed
        qed
      qed
    qed
  qed
  show h12: "pwa6_thm1_12_4rail_sum x = pwa6_target x" by (rule conjunct1[OF h_both])
  show h11: "pwa6_thm1_11_cascade x = pwa6_target x" by (rule conjunct2[OF h_both])
  show "pwa6_thm1_12_4rail_sum x = pwa6_thm1_11_cascade x" unfolding h12 h11 ..
qed

definition newman_width8_layers_lemma65 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "newman_width8_layers_lemma65 n_deg m_euler = (n_deg - 1) + m_euler + 3"

definition newman_buffered_4rail_cycles :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "newman_buffered_4rail_cycles n_deg m_euler =
     1 + 2 * (n_deg - 1) + 2 * m_euler + 2"

lemma newman_r9_hardware_budget_exact:
  shows "newman_width8_layers_lemma65 3 9 = 14 \<and> newman_buffered_4rail_cycles 3 9 = 25"
    and "newman_width8_layers_lemma65 5 17 = 24 \<and> newman_buffered_4rail_cycles 5 17 = 45"
    and "newman_width8_layers_lemma65 7 25 = 34 \<and> newman_buffered_4rail_cycles 7 25 = 65"
    and "newman_width8_layers_lemma65 9 34 = 45 \<and> newman_buffered_4rail_cycles 9 34 = 87"
    and "8 * newman_width8_layers_lemma65 9 34 = 360"
  unfolding newman_width8_layers_lemma65_def newman_buffered_4rail_cycles_def
  by simp_all

end
