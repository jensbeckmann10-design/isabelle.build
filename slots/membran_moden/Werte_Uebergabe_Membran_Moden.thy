theory Werte_Uebergabe_Membran_Moden
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT MEMBRAN_MODEN): WARMSTRECKGRENZEN-FARKAS-ZERTIFIKAT,
   WURZELFREIE VON-MISES-DOPPELSKALA (50T VS. AKUSTIK & 0.5-MM-PLANCK-FOLIE),
   FOEPPL-VON-KARMAN-MEMBRANVERSTEIFUNG, 2D-BESSEL-EIGENMODEN & 20-UM-ENCODER
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne Eingriff in Session 1).
   ========================================================================= *)

(* --- 1. 4-Punkt-Farkas-Minimax-Zertifikat auf Re(T) [MPa] (hcp-Kobalt) ---
   21 exakte rationale Temperaturstuetzstellen T_k = 20 + 50*k C in [20, 1020] C
   mit normierter Koordinate u_k = (T_k - 520) / 500 in [-1, 1] aus
   berechne_warmstreckgrenze_material("Kobalt-Einkristall (hcp)", T_C):
     c0 = 1685045 / 7259, c1 = - (1503690 / 7259), c2 = 166000 / 7259,
     eps = 88185 / 7259 (~ 12.1484 MPa).
   Aktive 4-Punkt-Farkas-Alternante:
     j=0 | k= 0 | T=  20 C | u=-1   | unter | Re=450      | y0 = 9 / 68
     j=1 | k= 5 | T= 270 C | u=-1/2 | ober  | Re=2475/7   | y1 = 8 / 17
     j=2 | k= 8 | T= 420 C | u=-1/5 | unter | Re=16002/61 | y2 = 25 / 68
     j=3 | k=20 | T=1020 C | u=1    | ober  | Re=60       | y3 = 1 / 34 *)

definition c0_re_kobalt :: real where "c0_re_kobalt = 1685045 / 7259"
definition c1_re_kobalt :: real where "c1_re_kobalt = - (1503690 / 7259)"
definition c2_re_kobalt :: real where "c2_re_kobalt = 166000 / 7259"
definition eps_re_kobalt :: real where "eps_re_kobalt = 88185 / 7259"

definition reg_mm_re_kobalt :: lp_kalib_register where
  "reg_mm_re_kobalt = \<lparr>
     reg_c0  = c0_re_kobalt,
     reg_c1  = c1_re_kobalt,
     reg_c2  = c2_re_kobalt,
     reg_eps = eps_re_kobalt \<rparr>"

definition re_warm_lp_lower :: "lp_kalib_register \<Rightarrow> real \<Rightarrow> real" where
  "re_warm_lp_lower reg u =
     drift_poly (reg_c0 reg) (reg_c1 reg) (reg_c2 reg) u - reg_eps reg"

lemma mm_kobalt_re_primal_42rows:
  shows "450 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- 1) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 450 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- 1)"
    and "(3015 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (9 / 10)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (3015 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (9 / 10))"
    and "(2880 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (4 / 5)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (2880 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (4 / 5))"
    and "(2745 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (7 / 10)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (2745 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (7 / 10))"
    and "(2610 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (3 / 5)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (2610 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (3 / 5))"
    and "(2475 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (1 / 2)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (2475 / 7) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (1 / 2))"
    and "(20052 / 61) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (2 / 5)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (20052 / 61) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (2 / 5))"
    and "(18027 / 61) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (3 / 10)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (18027 / 61) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (3 / 10))"
    and "(16002 / 61) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (1 / 5)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (16002 / 61) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (1 / 5))"
    and "(33687 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (1 / 10)) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (33687 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (- (1 / 10))"
    and "(30987 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt 0 \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (30987 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt 0"
    and "(28287 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (1 / 10) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (28287 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (1 / 10)"
    and "(25587 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (1 / 5) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (25587 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (1 / 5)"
    and "(22887 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (3 / 10) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> (22887 / 139) - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (3 / 10)"
    and "147 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (2 / 5) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 147 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (2 / 5)"
    and "132 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (1 / 2) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 132 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (1 / 2)"
    and "117 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (3 / 5) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 117 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (3 / 5)"
    and "102 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (7 / 10) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 102 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (7 / 10)"
    and "87 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (4 / 5) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 87 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (4 / 5)"
    and "72 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (9 / 10) \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 72 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt (9 / 10)"
    and "60 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt 1 \<le> eps_re_kobalt"
    and "- eps_re_kobalt \<le> 60 - drift_poly c0_re_kobalt c1_re_kobalt c2_re_kobalt 1"
  unfolding drift_poly_def c0_re_kobalt_def c1_re_kobalt_def
            c2_re_kobalt_def eps_re_kobalt_def
  by (simp_all add: power2_eq_square)

lemma mm_kobalt_re_farkas_optimal:
  fixes c0 c1 c2 eps :: real
  assumes h_k0_unter:  "- eps \<le> 450 - drift_poly c0 c1 c2 (- 1)"
    and h_k5_ober:   "(2475 / 7) - drift_poly c0 c1 c2 (- (1 / 2)) \<le> eps"
    and h_k8_unter:  "- eps \<le> (16002 / 61) - drift_poly c0 c1 c2 (- (1 / 5))"
    and h_k20_ober:  "60 - drift_poly c0 c1 c2 1 \<le> eps"
  shows "eps_re_kobalt \<le> eps"
proof -
  let ?y0 = "9 / 68 :: real"
  let ?y1 = "8 / 17 :: real"
  let ?y2 = "25 / 68 :: real"
  let ?y3 = "1 / 34 :: real"

  have f0: "0 \<le> lp_row_slack (- 1) (- (- 1)) (- ((- 1) ^ 2)) (- 450) c0 c1 c2 eps"
    using h_k0_unter unfolding dark_lower_slack_iff[symmetric] .
  have f1: "0 \<le> lp_row_slack 1 (- (1 / 2)) ((- (1 / 2)) ^ 2) (2475 / 7) c0 c1 c2 eps"
    using h_k5_ober unfolding dark_upper_slack_iff[symmetric] .
  have f2: "0 \<le> lp_row_slack (- 1) (- (- (1 / 5))) (- ((- (1 / 5)) ^ 2)) (- (16002 / 61)) c0 c1 c2 eps"
    using h_k8_unter unfolding dark_lower_slack_iff[symmetric] .
  have f3: "0 \<le> lp_row_slack 1 1 (1 ^ 2) 60 c0 c1 c2 eps"
    using h_k20_ober unfolding dark_upper_slack_iff[symmetric] .

  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hy3: "0 \<le> ?y3" by simp

  have hm0: "?y0 * (- 1) + ?y1 * 1 + ?y2 * (- 1) + ?y3 * 1 = 0"
    by simp
  have hm1: "?y0 * (- (- 1)) + ?y1 * (- (1 / 2)) + ?y2 * (- (- (1 / 5))) + ?y3 * 1 = 0"
    by simp
  have hm2:
    "?y0 * (- ((- 1) ^ 2)) + ?y1 * ((- (1 / 2)) ^ 2)
     + ?y2 * (- ((- (1 / 5)) ^ 2)) + ?y3 * (1 ^ 2) = 0"
    by (simp add: power2_eq_square)
  have hnorm: "?y0 + ?y1 + ?y2 + ?y3 = 1"
    by simp

  have dual_bound:
    "?y0 * (- 450) + ?y1 * (2475 / 7)
     + ?y2 * (- (16002 / 61)) + ?y3 * 60 \<le> eps"
    by (rule farkas_4pt_weak_duality[OF hy0 hy1 hy2 hy3 hm0 hm1 hm2 hnorm f0 f1 f2 f3])
  have rhs_eq:
    "?y0 * (- 450) + ?y1 * (2475 / 7)
     + ?y2 * (- (16002 / 61)) + ?y3 * 60 = eps_re_kobalt"
    unfolding eps_re_kobalt_def by simp
  show "eps_re_kobalt \<le> eps"
    using dual_bound unfolding rhs_eq .
qed

lemma re_warm_lp_lower_sound:
  fixes reg :: lp_kalib_register
    and Re_true u :: real
  assumes h_primal_lo:
    "- reg_eps reg \<le> Re_true - drift_poly (reg_c0 reg) (reg_c1 reg) (reg_c2 reg) u"
  shows "re_warm_lp_lower reg u \<le> Re_true"
  unfolding re_warm_lp_lower_def using h_primal_lo by linarith

lemma mm_kobalt_re_50c_guards:
  shows "re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50)) = 258771 / 595"
    and "434 < re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50))"
    and "re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50)) \<le> 3069 / 7"
    and "0 < eps_re_kobalt"
    and "eps_re_kobalt < 13"
  unfolding re_warm_lp_lower_def reg_mm_re_kobalt_def drift_poly_def
            c0_re_kobalt_def c1_re_kobalt_def c2_re_kobalt_def eps_re_kobalt_def
  by (simp_all add: power2_eq_square)

(* --- 2. Wurzelfreie Von-Mises-Invariante & Mechanische Doppelskala --- *)

definition kirchhoff_sigma_b :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "kirchhoff_sigma_b p_mpa R_m d1_m = (3 / 4) * p_mpa * ((R_m / d1_m) ^ 2)"

definition rim_torsion_tau :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "rim_torsion_tau tau_mnm R_m d1_m = tau_mnm / (2 * pi * (R_m ^ 2) * d1_m)"

definition rim_torsion_upper_rat :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "rim_torsion_upper_rat tau_mnm R_m d1_m = tau_mnm / (4 * (R_m ^ 2) * d1_m)"

definition von_mises_sq :: "real \<Rightarrow> real \<Rightarrow> real" where
  "von_mises_sq sig_b tau_t = (sig_b ^ 2) + 3 * (tau_t ^ 2)"

lemma von_mises_torsion_envelope:
  fixes p_mpa tau_mnm R_m d1_m :: real
  assumes htau: "0 \<le> tau_mnm"
    and hR: "0 < R_m"
    and hd1: "0 < d1_m"
  shows "0 \<le> rim_torsion_tau tau_mnm R_m d1_m"
    and "rim_torsion_tau tau_mnm R_m d1_m \<le> rim_torsion_upper_rat tau_mnm R_m d1_m"
    and "(kirchhoff_sigma_b p_mpa R_m d1_m) ^ 2
         \<le> von_mises_sq (kirchhoff_sigma_b p_mpa R_m d1_m)
                         (rim_torsion_tau tau_mnm R_m d1_m)"
    and "von_mises_sq (kirchhoff_sigma_b p_mpa R_m d1_m)
                      (rim_torsion_tau tau_mnm R_m d1_m)
         \<le> von_mises_sq (kirchhoff_sigma_b p_mpa R_m d1_m)
                         (rim_torsion_upper_rat tau_mnm R_m d1_m)"
proof -
  let ?t_pi  = "rim_torsion_tau tau_mnm R_m d1_m"
  let ?t_rat = "rim_torsion_upper_rat tau_mnm R_m d1_m"
  let ?den_pi  = "2 * pi * (R_m ^ 2) * d1_m"
  let ?den_rat = "4 * (R_m ^ 2) * d1_m"

  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have h2pi_pos: "0 < 2 * pi" using hpi_pos by linarith
  have hR_neq: "R_m \<noteq> 0" using hR by linarith
  have hR2_pos: "0 < R_m ^ 2" using hR_neq by simp
  have hR2d_pos: "0 < (R_m ^ 2) * d1_m"
    by (rule mult_pos_pos[OF hR2_pos hd1])
  have hR2d_nn: "0 \<le> (R_m ^ 2) * d1_m"
    using hR2d_pos by linarith

  have hden_pi_grp: "0 < (2 * pi) * ((R_m ^ 2) * d1_m)"
    by (rule mult_pos_pos[OF h2pi_pos hR2d_pos])
  have hden_pi_eq: "(2 * pi) * ((R_m ^ 2) * d1_m) = ?den_pi"
    by (simp add: mult.assoc)
  have hden_pi_pos: "0 < ?den_pi"
    using hden_pi_grp unfolding hden_pi_eq .
  have hden_pi_nn: "0 \<le> ?den_pi"
    using hden_pi_pos by linarith
  have hden_pi_neq: "?den_pi \<noteq> 0"
    using hden_pi_pos by linarith

  show h_tpi_nn: "0 \<le> ?t_pi"
    unfolding rim_torsion_tau_def
    by (rule divide_nonneg_pos[OF htau hden_pi_pos])

  have h4_pos: "(0 :: real) < 4" by simp
  have hden_rat_grp: "0 < 4 * ((R_m ^ 2) * d1_m)"
    by (rule mult_pos_pos[OF h4_pos hR2d_pos])
  have hden_rat_eq: "4 * ((R_m ^ 2) * d1_m) = ?den_rat"
    by (simp add: mult.assoc)
  have hden_rat_pos: "0 < ?den_rat"
    using hden_rat_grp unfolding hden_rat_eq .
  have hden_rat_neq: "?den_rat \<noteq> 0"
    using hden_rat_pos by linarith

  have h_trat_nn: "0 \<le> ?t_rat"
    unfolding rim_torsion_upper_rat_def
    by (rule divide_nonneg_pos[OF htau hden_rat_pos])

  have h4_le_2pi: "(4 :: real) \<le> 2 * pi"
    using pi_ge_two by linarith
  have hden_le_grp: "4 * ((R_m ^ 2) * d1_m) \<le> (2 * pi) * ((R_m ^ 2) * d1_m)"
    by (rule mult_right_mono[OF h4_le_2pi hR2d_nn])
  have hden_le: "?den_rat \<le> ?den_pi"
    using hden_le_grp unfolding hden_rat_eq hden_pi_eq .

  have h_mul_den: "?t_rat * ?den_rat \<le> ?t_rat * ?den_pi"
    by (rule mult_left_mono[OF hden_le h_trat_nn])
  have h_cancel_rat: "?t_rat * ?den_rat = tau_mnm"
  proof -
    have "?t_rat * ?den_rat = (tau_mnm * ?den_rat) / ?den_rat"
      unfolding rim_torsion_upper_rat_def by (rule times_divide_eq_left)
    also have "... = tau_mnm"
      by (rule nonzero_mult_div_cancel_right[OF hden_rat_neq])
    finally show ?thesis .
  qed
  have h_tau_le: "tau_mnm \<le> ?t_rat * ?den_pi"
    using h_mul_den unfolding h_cancel_rat .
  have h_div_pi: "tau_mnm / ?den_pi \<le> (?t_rat * ?den_pi) / ?den_pi"
    by (rule divide_right_mono[OF h_tau_le hden_pi_nn])
  have h_cancel_pi: "(?t_rat * ?den_pi) / ?den_pi = ?t_rat"
    by (rule nonzero_mult_div_cancel_right[OF hden_pi_neq])

  show h_pi_le_rat: "?t_pi \<le> ?t_rat"
    unfolding rim_torsion_tau_def using h_div_pi unfolding h_cancel_pi .

  have h3t2_nn: "0 \<le> 3 * (?t_pi ^ 2)" by simp
  show "(kirchhoff_sigma_b p_mpa R_m d1_m) ^ 2
        \<le> von_mises_sq (kirchhoff_sigma_b p_mpa R_m d1_m) ?t_pi"
    unfolding von_mises_sq_def using h3t2_nn by linarith

  have h_sq_mul: "?t_pi * ?t_pi \<le> ?t_rat * ?t_rat"
    by (rule mult_mono[OF h_pi_le_rat h_pi_le_rat h_trat_nn h_tpi_nn])
  have h_sq_le: "?t_pi ^ 2 \<le> ?t_rat ^ 2"
    using h_sq_mul unfolding power2_eq_square[symmetric] .
  show "von_mises_sq (kirchhoff_sigma_b p_mpa R_m d1_m) ?t_pi
        \<le> von_mises_sq (kirchhoff_sigma_b p_mpa R_m d1_m) ?t_rat"
    unfolding von_mises_sq_def using h_sq_le by linarith
qed

lemma mm_kobalt_50c_dual_scale_guards:
  shows "(3069 / 7) ^ 2
         < von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (1 / 10))
                        (rim_torsion_tau (17 / 1000000) (3 / 20) (1 / 10))"
    and "von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (3 / 25))
                      (rim_torsion_tau (17 / 1000000) (3 / 20) (3 / 25))
         < (re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50))) ^ 2"
    and "von_mises_sq (kirchhoff_sigma_b (3 / 1000000) (3 / 20) (1 / 2000))
                      (rim_torsion_tau (17 / 200000000) (3 / 20) (1 / 2000))
         < 1"
proof -
  have htau1: "(0 :: real) \<le> 17 / 1000000" by simp
  have htau_f: "(0 :: real) \<le> 17 / 200000000" by simp
  have hR: "(0 :: real) < 3 / 20" by simp
  have hd10: "(0 :: real) < 1 / 10" by simp
  have hd12: "(0 :: real) < 3 / 25" by simp
  have hdf: "(0 :: real) < 1 / 2000" by simp

  have h_over_b:
    "((3069 / 7 :: real) ^ 2) < (kirchhoff_sigma_b (6963 / 20) (3 / 20) (1 / 10)) ^ 2"
    unfolding kirchhoff_sigma_b_def by (simp add: power2_eq_square)
  have h_vm_ge_b:
    "(kirchhoff_sigma_b (6963 / 20) (3 / 20) (1 / 10)) ^ 2
     \<le> von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (1 / 10))
                     (rim_torsion_tau (17 / 1000000) (3 / 20) (1 / 10))"
    by (rule von_mises_torsion_envelope(3)[OF htau1 hR hd10])
  show "(3069 / 7) ^ 2
        < von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (1 / 10))
                       (rim_torsion_tau (17 / 1000000) (3 / 20) (1 / 10))"
    by (rule less_le_trans[OF h_over_b h_vm_ge_b])

  have h_vm12_le:
    "von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (3 / 25))
                  (rim_torsion_tau (17 / 1000000) (3 / 20) (3 / 25))
     \<le> von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (3 / 25))
                     (rim_torsion_upper_rat (17 / 1000000) (3 / 20) (3 / 25))"
    by (rule von_mises_torsion_envelope(4)[OF htau1 hR hd12])
  have h_vm12_rat:
    "von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (3 / 25))
                  (rim_torsion_upper_rat (17 / 1000000) (3 / 20) (3 / 25))
     < (re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50))) ^ 2"
    unfolding von_mises_sq_def kirchhoff_sigma_b_def rim_torsion_upper_rat_def
              mm_kobalt_re_50c_guards(1)
    by (simp add: power2_eq_square)
  show "von_mises_sq (kirchhoff_sigma_b (6963 / 20) (3 / 20) (3 / 25))
                     (rim_torsion_tau (17 / 1000000) (3 / 20) (3 / 25))
        < (re_warm_lp_lower reg_mm_re_kobalt (- (47 / 50))) ^ 2"
    by (rule le_less_trans[OF h_vm12_le h_vm12_rat])

  have h_vmf_le:
    "von_mises_sq (kirchhoff_sigma_b (3 / 1000000) (3 / 20) (1 / 2000))
                  (rim_torsion_tau (17 / 200000000) (3 / 20) (1 / 2000))
     \<le> von_mises_sq (kirchhoff_sigma_b (3 / 1000000) (3 / 20) (1 / 2000))
                     (rim_torsion_upper_rat (17 / 200000000) (3 / 20) (1 / 2000))"
    by (rule von_mises_torsion_envelope(4)[OF htau_f hR hdf])
  have h_vmf_rat:
    "von_mises_sq (kirchhoff_sigma_b (3 / 1000000) (3 / 20) (1 / 2000))
                  (rim_torsion_upper_rat (17 / 200000000) (3 / 20) (1 / 2000))
     < 1"
    unfolding von_mises_sq_def kirchhoff_sigma_b_def rim_torsion_upper_rat_def
    by (simp add: power2_eq_square)
  show "von_mises_sq (kirchhoff_sigma_b (3 / 1000000) (3 / 20) (1 / 2000))
                     (rim_torsion_tau (17 / 200000000) (3 / 20) (1 / 2000))
        < 1"
    by (rule le_less_trans[OF h_vmf_le h_vmf_rat])
qed

(* --- 3. Foeppl-von-Karman Platte-zu-Membran-Zugversteifung (Kubisch) --- *)

lemma real_pow3_4_6_expand:
  fixes u :: real
  shows "u ^ 3 = u * (u * u)"
    and "u ^ 4 = (u * u) * (u * u)"
    and "u ^ 6 = (u * u) * ((u * u) * (u * u))"
proof -
  have n3: "(3 :: nat) = Suc 2" by simp
  show p3: "u ^ 3 = u * (u * u)"
    unfolding n3 by (simp add: power2_eq_square)
  have p4_eq: "(u ^ 2) ^ 2 = u ^ 4"
    unfolding power_mult[symmetric] by simp
  show "u ^ 4 = (u * u) * (u * u)"
    unfolding p4_eq[symmetric] power2_eq_square ..
  have p6_eq: "(u ^ 2) ^ 3 = u ^ 6"
    unfolding power_mult[symmetric] by simp
  show "u ^ 6 = (u * u) * ((u * u) * (u * u))"
    unfolding p6_eq[symmetric] p3 power2_eq_square ..
qed

definition kirchhoff_plate_stress_cu :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "kirchhoff_plate_stress_cu p_mpa R_m d1_m = (kirchhoff_sigma_b p_mpa R_m d1_m) ^ 3"

definition fvk_membrane_stress_cu :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "fvk_membrane_stress_cu E_mpa p_mpa R_m d1_m =
     (E_mpa * (p_mpa ^ 2) * (R_m ^ 2)) / (4 * (d1_m ^ 2))"

lemma fvk_membrane_caps_kirchhoff_singularity:
  fixes E_mpa p_mpa R_m d1_m :: real
  assumes hE: "0 < E_mpa"
    and hp: "0 < p_mpa"
    and hR: "0 < R_m"
    and hd1: "0 < d1_m"
    and h_thin: "16 * E_mpa * (d1_m ^ 4) < 27 * p_mpa * (R_m ^ 4)"
  shows "0 < fvk_membrane_stress_cu E_mpa p_mpa R_m d1_m"
    and "fvk_membrane_stress_cu E_mpa p_mpa R_m d1_m
         < kirchhoff_plate_stress_cu p_mpa R_m d1_m"
proof -
  have hp_neq: "p_mpa \<noteq> 0" using hp by linarith
  have hR_neq: "R_m \<noteq> 0" using hR by linarith
  have hd1_neq: "d1_m \<noteq> 0" using hd1 by linarith
  have hp2_pos: "0 < p_mpa ^ 2" using hp_neq by simp
  have hR2_pos: "0 < R_m ^ 2" using hR_neq by simp
  have hd2_pos: "0 < d1_m ^ 2" using hd1_neq by simp

  have hEp2_pos: "0 < E_mpa * (p_mpa ^ 2)"
    by (rule mult_pos_pos[OF hE hp2_pos])
  have hnum_pos: "0 < E_mpa * (p_mpa ^ 2) * (R_m ^ 2)"
    by (rule mult_pos_pos[OF hEp2_pos hR2_pos])
  have h4_pos: "(0 :: real) < 4" by simp
  have hden_pos: "0 < 4 * (d1_m ^ 2)"
    by (rule mult_pos_pos[OF h4_pos hd2_pos])
  show "0 < fvk_membrane_stress_cu E_mpa p_mpa R_m d1_m"
    unfolding fvk_membrane_stress_cu_def
    by (rule divide_pos_pos[OF hnum_pos hden_pos])

  have hp2R2_pos: "0 < (p_mpa ^ 2) * (R_m ^ 2)"
    by (rule mult_pos_pos[OF hp2_pos hR2_pos])
  have h_num_lt:
    "(16 * E_mpa * (d1_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2))
     < (27 * p_mpa * (R_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2))"
    by (rule mult_strict_right_mono[OF h_thin hp2R2_pos])
  have hd4_pos: "0 < (d1_m ^ 2) * (d1_m ^ 2)"
    by (rule mult_pos_pos[OF hd2_pos hd2_pos])
  have hd6_pos: "0 < (d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2))"
    by (rule mult_pos_pos[OF hd2_pos hd4_pos])
  have h64_pos: "(0 :: real) < 64" by simp
  have hden64_pos: "0 < 64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2)))"
    by (rule mult_pos_pos[OF h64_pos hd6_pos])

  have h_div_lt:
    "((16 * E_mpa * (d1_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2)))
     / (64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2))))
     < ((27 * p_mpa * (R_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2)))
       / (64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2))))"
    by (rule divide_strict_right_mono[OF h_num_lt hden64_pos])

  have h16d4_neq: "16 * ((d1_m ^ 2) * (d1_m ^ 2)) \<noteq> 0"
    using hd4_pos by linarith
  have lhs_id:
    "((16 * E_mpa * (d1_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2)))
     / (64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2))))
     = fvk_membrane_stress_cu E_mpa p_mpa R_m d1_m"
  proof -
    have n_eq:
      "(16 * E_mpa * (d1_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2))
       = (E_mpa * (p_mpa ^ 2) * (R_m ^ 2)) * (16 * ((d1_m ^ 2) * (d1_m ^ 2)))"
      unfolding real_pow3_4_6_expand power2_eq_square by (simp add: algebra_simps)
    have d_eq:
      "64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2)))
       = (4 * (d1_m ^ 2)) * (16 * ((d1_m ^ 2) * (d1_m ^ 2)))"
      by (simp add: algebra_simps)
    show ?thesis
      unfolding fvk_membrane_stress_cu_def n_eq d_eq
      using h16d4_neq by simp
  qed

  have rhs_id:
    "((27 * p_mpa * (R_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2)))
     / (64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2))))
     = kirchhoff_plate_stress_cu p_mpa R_m d1_m"
  proof -
    have base_frac:
      "kirchhoff_sigma_b p_mpa R_m d1_m
       = (3 * p_mpa * (R_m ^ 2)) / (4 * (d1_m ^ 2))"
      unfolding kirchhoff_sigma_b_def power_divide by simp
    have num_cu:
      "(3 * p_mpa * (R_m ^ 2)) ^ 3
       = (27 * p_mpa * (R_m ^ 4)) * ((p_mpa ^ 2) * (R_m ^ 2))"
      unfolding real_pow3_4_6_expand power2_eq_square by (simp add: algebra_simps)
    have den_cu:
      "(4 * (d1_m ^ 2)) ^ 3
       = 64 * ((d1_m ^ 2) * ((d1_m ^ 2) * (d1_m ^ 2)))"
      unfolding real_pow3_4_6_expand power2_eq_square by (simp add: algebra_simps)
    show ?thesis
      unfolding kirchhoff_plate_stress_cu_def base_frac power_divide num_cu den_cu ..
  qed

  show "fvk_membrane_stress_cu E_mpa p_mpa R_m d1_m
        < kirchhoff_plate_stress_cu p_mpa R_m d1_m"
    using h_div_lt unfolding lhs_id rhs_id .
qed

(* --- 4. 2D-Bessel-Chladni-Eigenmoden (m = |ell|, n) & HHT-Resonanzluecke --- *)

definition bessel_mode_freq_hz :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "bessel_mode_freq_hz alpha_mn v_sound R_m = (alpha_mn * v_sound) / (2 * pi * R_m)"

definition hht_ref_freq_hz :: "real \<Rightarrow> real" where
  "hht_ref_freq_hz omega_hht = omega_hht / (2 * pi)"

lemma bessel_mode_monotonic_and_resonance_gap:
  fixes alpha_1 alpha_2 v_sound R_m omega_hht M_gap :: real
  assumes ha1: "0 < alpha_1"
    and ha12: "alpha_1 < alpha_2"
    and hvs: "0 < v_sound"
    and hR: "0 < R_m"
    and hom: "0 < omega_hht"
    and h_gap: "M_gap * (R_m * omega_hht) < alpha_1 * v_sound"
  shows "0 < bessel_mode_freq_hz alpha_1 v_sound R_m"
    and "bessel_mode_freq_hz alpha_1 v_sound R_m
         < bessel_mode_freq_hz alpha_2 v_sound R_m"
    and "0 < hht_ref_freq_hz omega_hht"
    and "(bessel_mode_freq_hz alpha_1 v_sound R_m) / (hht_ref_freq_hz omega_hht)
         = (alpha_1 * v_sound) / (R_m * omega_hht)"
    and "M_gap < (bessel_mode_freq_hz alpha_1 v_sound R_m) / (hht_ref_freq_hz omega_hht)"
proof -
  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have hpi_neq: "pi \<noteq> 0" using hpi_pos by linarith
  have h2pi_pos: "0 < 2 * pi" using hpi_pos by linarith
  have h2pi_neq: "(2 :: real) * pi \<noteq> 0" using hpi_neq by simp
  have hden_grp: "0 < (2 * pi) * R_m"
    by (rule mult_pos_pos[OF h2pi_pos hR])
  have hden_eq: "(2 * pi) * R_m = 2 * pi * R_m"
    by (simp add: mult.assoc)
  have hden_pos: "0 < 2 * pi * R_m"
    using hden_grp unfolding hden_eq .

  have hnum1_pos: "0 < alpha_1 * v_sound"
    by (rule mult_pos_pos[OF ha1 hvs])
  show "0 < bessel_mode_freq_hz alpha_1 v_sound R_m"
    unfolding bessel_mode_freq_hz_def
    by (rule divide_pos_pos[OF hnum1_pos hden_pos])

  have hnum_lt: "alpha_1 * v_sound < alpha_2 * v_sound"
    by (rule mult_strict_right_mono[OF ha12 hvs])
  show "bessel_mode_freq_hz alpha_1 v_sound R_m
        < bessel_mode_freq_hz alpha_2 v_sound R_m"
    unfolding bessel_mode_freq_hz_def
    by (rule divide_strict_right_mono[OF hnum_lt hden_pos])

  show "0 < hht_ref_freq_hz omega_hht"
    unfolding hht_ref_freq_hz_def
    by (rule divide_pos_pos[OF hom h2pi_pos])

  have hR_neq: "R_m \<noteq> 0" using hR by linarith
  have hom_neq: "omega_hht \<noteq> 0" using hom by linarith
  show ratio_id:
    "(bessel_mode_freq_hz alpha_1 v_sound R_m) / (hht_ref_freq_hz omega_hht)
     = (alpha_1 * v_sound) / (R_m * omega_hht)"
    unfolding bessel_mode_freq_hz_def hht_ref_freq_hz_def
    using hpi_neq h2pi_neq hR_neq hom_neq by (simp add: field_simps)

  have hRom_pos: "0 < R_m * omega_hht"
    by (rule mult_pos_pos[OF hR hom])
  have hRom_neq: "R_m * omega_hht \<noteq> 0"
    using hRom_pos by linarith
  have h_div_gap:
    "(M_gap * (R_m * omega_hht)) / (R_m * omega_hht)
     < (alpha_1 * v_sound) / (R_m * omega_hht)"
    by (rule divide_strict_right_mono[OF h_gap hRom_pos])
  have h_cancel_M:
    "(M_gap * (R_m * omega_hht)) / (R_m * omega_hht) = M_gap"
    by (rule nonzero_mult_div_cancel_right[OF hRom_neq])
  show "M_gap < (bessel_mode_freq_hz alpha_1 v_sound R_m) / (hht_ref_freq_hz omega_hht)"
    using h_div_gap unfolding h_cancel_M ratio_id[symmetric] .
qed

(* --- 5. Rueckkopplung auf 20-um-Heydemann-Encoder & Kapitza-Teiler --- *)

definition membrane_disp_phase :: "real \<Rightarrow> real" where
  "membrane_disp_phase delta_d_um = (pi / 10) * delta_d_um"

lemma membrane_encoder_and_kapitza_bridge:
  fixes d1_eff d1_base active_zone delta_d_um delta_d_ref eps_um :: real
  assumes hd_eff: "0 < d1_eff"
    and hd_lt: "d1_eff < d1_base"
    and hz: "0 < active_zone"
    and herr: "abs (delta_d_um - delta_d_ref) \<le> eps_um"
  shows "encoder_pos_um (membrane_disp_phase delta_d_um) = delta_d_um"
    and "membrane_disp_phase 20 = 2 * pi"
    and "abs (membrane_disp_phase delta_d_um - membrane_disp_phase delta_d_ref)
         \<le> (pi / 10) * eps_um"
    and "kapitza_divider d1_base active_zone < kapitza_divider d1_eff active_zone"
proof -
  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have hpi_neq: "pi \<noteq> 0" using hpi_pos by linarith
  show "encoder_pos_um (membrane_disp_phase delta_d_um) = delta_d_um"
    unfolding encoder_pos_um_def membrane_disp_phase_def
    using hpi_neq by simp
  show "membrane_disp_phase 20 = 2 * pi"
    unfolding membrane_disp_phase_def by simp

  have h10_pos: "(0 :: real) < 10" by simp
  have hscale_pos: "0 < pi / 10"
    by (rule divide_pos_pos[OF hpi_pos h10_pos])
  have hscale_nn: "0 \<le> pi / 10"
    using hscale_pos by linarith
  have diff_eq:
    "membrane_disp_phase delta_d_um - membrane_disp_phase delta_d_ref
     = (pi / 10) * (delta_d_um - delta_d_ref)"
    unfolding membrane_disp_phase_def by (simp only: right_diff_distrib)
  have abs_eq:
    "abs (membrane_disp_phase delta_d_um - membrane_disp_phase delta_d_ref)
     = (pi / 10) * abs (delta_d_um - delta_d_ref)"
    unfolding diff_eq abs_mult using hscale_nn by simp
  show "abs (membrane_disp_phase delta_d_um - membrane_disp_phase delta_d_ref)
        \<le> (pi / 10) * eps_um"
    unfolding abs_eq by (rule mult_left_mono[OF herr hscale_nn])
  show "kapitza_divider d1_base active_zone < kapitza_divider d1_eff active_zone"
    by (rule erosion_amplifies_kapitza_divider[OF hd_eff hd_lt hz])
qed

(* --- 6. Gekuerztes rationales Uebergabe-Register fuer Kobalt-50C --- *)

record membran_moden_register =
  mm_lp_re_warm   :: lp_kalib_register
  mm_u_temp_50c   :: real
  mm_R_disk_m     :: real
  mm_d1_std_m     :: real
  mm_d1_safe_m    :: real
  mm_d1_foil_m    :: real
  mm_p_50T_mpa    :: real
  mm_p_phys_mpa   :: real
  mm_tau_std_mnm  :: real
  mm_tau_foil_mnm :: real
  mm_E_young_mpa  :: real
  mm_v_sound_ms   :: real
  mm_alpha_01     :: real
  mm_alpha_11     :: real
  mm_alpha_21     :: real
  mm_omega_hht    :: real

definition reg_membran_kobalt_50c :: membran_moden_register where
  "reg_membran_kobalt_50c = \<lparr>
     mm_lp_re_warm   = reg_mm_re_kobalt,
     mm_u_temp_50c   = - (47 / 50),
     mm_R_disk_m     = 3 / 20,
     mm_d1_std_m     = 1 / 10,
     mm_d1_safe_m    = 3 / 25,
     mm_d1_foil_m    = 1 / 2000,
     mm_p_50T_mpa    = 6963 / 20,
     mm_p_phys_mpa   = 3 / 1000000,
     mm_tau_std_mnm  = 17 / 1000000,
     mm_tau_foil_mnm = 17 / 200000000,
     mm_E_young_mpa  = 209000,
     mm_v_sound_ms   = 4720,
     mm_alpha_01     = 12 / 5,
     mm_alpha_11     = 19 / 5,
     mm_alpha_21     = 51 / 10,
     mm_omega_hht    = 12 \<rparr>"

end
