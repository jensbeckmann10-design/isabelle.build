theory Werte_Uebergabe_Fidelity_Gate
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT FIDELITY_GATE): ROHKANAL- VS. BOXCAR-9-SIGNALTREUE,
   RANDSCHICHT-TREIBERKETTE, 5F-QUANTENBARRIEREN, LANDAUER-DREIPFAD-PORT,
   5G-SCBA-ORAKEL & 4-PUNKT-FARKAS-ZERTIFIKAT AUF E_CPASS_RAW (KOBALT-50C)
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne Eingriff in Session 1).
   ========================================================================= *)

(* --- 1. 4-Punkt-Farkas-Minimax-Zertifikat auf e_cpass_raw [uV/m] ---
   21 Scheitel-Stuetzstellen tau in [3.50, 6.50] s (u = tau - 5 in [-3/2, 3/2],
   du = 3/20 s) des leckfreien ISHE-Rohkanals e_cpass_raw aus Spintronic.py:
     c0 = 3569 / 560, c1 = 2959 / 4200, c2 = - (811 / 1260),
     eps = 1299 / 14000 (~ 0.092786 uV/m).
   Aktive 4-Punkt-Farkas-Alternante:
     j=0 | k= 0 | u=- (3 / 2) | ober  | y_dat=3961 / 1000 | y0 = 3 / 14
     j=1 | k= 4 | u=- (9 / 10) | unter | y_dat=41 / 8    | y1 = 3 / 8
     j=2 | k=14 | u=3 / 5  | ober  | y_dat=6657 / 1000 | y2 = 2 / 7
     j=3 | k=20 | u=3 / 2  | unter | y_dat=5889 / 1000 | y3 = 1 / 8 *)

definition c0_fg_kobalt_50c :: real where "c0_fg_kobalt_50c = 3569 / 560"
definition c1_fg_kobalt_50c :: real where "c1_fg_kobalt_50c = 2959 / 4200"
definition c2_fg_kobalt_50c :: real where "c2_fg_kobalt_50c = - (811 / 1260)"
definition eps_fg_kobalt_50c :: real where "eps_fg_kobalt_50c = 1299 / 14000"

definition reg_fg_lp_kobalt_50c :: lp_kalib_register where
  "reg_fg_lp_kobalt_50c = \<lparr>
     reg_c0  = c0_fg_kobalt_50c,
     reg_c1  = c1_fg_kobalt_50c,
     reg_c2  = c2_fg_kobalt_50c,
     reg_eps = eps_fg_kobalt_50c \<rparr>"

lemma fg_kobalt_50c_ecpass_primal_42rows:
  shows "(3961 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 2) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (3961 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 2)"
      and "(1069 / 250) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 27 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (1069 / 250) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 27 / 20)"
      and "(2279 / 500) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 6 / 5) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (2279 / 500) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 6 / 5)"
      and "(4859 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 21 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (4859 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 21 / 20)"
      and "(41 / 8) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 9 / 10) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (41 / 8) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 9 / 10)"
      and "(5399 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 4) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (5399 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 4)"
      and "(5637 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 5) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (5637 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 5)"
      and "(734 / 125) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 9 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (734 / 125) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 9 / 20)"
      and "(6069 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 10) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6069 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 10)"
      and "(1563 / 250) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (1563 / 250) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (- 3 / 20)"
      and "(6397 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c 0 \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6397 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c 0"
      and "(1303 / 200) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (1303 / 200) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 20)"
      and "(6599 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 10) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6599 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 10)"
      and "(6643 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (9 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6643 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (9 / 20)"
      and "(6657 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 5) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6657 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 5)"
      and "(6619 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 4) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6619 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 4)"
      and "(6559 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (9 / 10) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6559 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (9 / 10)"
      and "(6437 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (21 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (6437 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (21 / 20)"
      and "(3151 / 500) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (6 / 5) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (3151 / 500) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (6 / 5)"
      and "(762 / 125) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (27 / 20) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (762 / 125) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (27 / 20)"
      and "(5889 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 2) \<le> eps_fg_kobalt_50c"
    and "- eps_fg_kobalt_50c \<le> (5889 / 1000) - drift_poly c0_fg_kobalt_50c c1_fg_kobalt_50c c2_fg_kobalt_50c (3 / 2)"
  unfolding drift_poly_def c0_fg_kobalt_50c_def c1_fg_kobalt_50c_def
            c2_fg_kobalt_50c_def eps_fg_kobalt_50c_def
  by (simp_all add: power2_eq_square)

lemma fg_kobalt_50c_ecpass_farkas_optimal:
  fixes c0 c1 c2 eps :: real
  assumes h_k0_ober: "(3961 / 1000) - drift_poly c0 c1 c2 (- 3 / 2) \<le> eps"
      and h_k4_unter: "- eps \<le> (41 / 8) - drift_poly c0 c1 c2 (- 9 / 10)"
      and h_k14_ober: "(6657 / 1000) - drift_poly c0 c1 c2 (3 / 5) \<le> eps"
      and h_k20_unter: "- eps \<le> (5889 / 1000) - drift_poly c0 c1 c2 (3 / 2)"
  shows "eps_fg_kobalt_50c \<le> eps"
proof -
  let ?y0 = "3 / 14 :: real"
  let ?y1 = "3 / 8 :: real"
  let ?y2 = "2 / 7 :: real"
  let ?y3 = "1 / 8 :: real"

  have f0: "0 \<le> lp_row_slack 1 (- 3 / 2) ((- 3 / 2) ^ 2) (3961 / 1000) c0 c1 c2 eps"
    using h_k0_ober unfolding dark_upper_slack_iff[symmetric] .
  have f1: "0 \<le> lp_row_slack (- 1) (- (- 9 / 10)) (- ((- 9 / 10) ^ 2)) (- (41 / 8)) c0 c1 c2 eps"
    using h_k4_unter unfolding dark_lower_slack_iff[symmetric] .
  have f2: "0 \<le> lp_row_slack 1 (3 / 5) ((3 / 5) ^ 2) (6657 / 1000) c0 c1 c2 eps"
    using h_k14_ober unfolding dark_upper_slack_iff[symmetric] .
  have f3: "0 \<le> lp_row_slack (- 1) (- (3 / 2)) (- ((3 / 2) ^ 2)) (- (5889 / 1000)) c0 c1 c2 eps"
    using h_k20_unter unfolding dark_lower_slack_iff[symmetric] .

  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hy3: "0 \<le> ?y3" by simp

  have hm0: "?y0 * 1 + ?y1 * (- 1) + ?y2 * 1 + ?y3 * (- 1) = 0"
    by simp
  have hm1: "?y0 * (- 3 / 2) + ?y1 * (- (- 9 / 10)) + ?y2 * (3 / 5) + ?y3 * (- (3 / 2)) = 0"
    by simp
  have hm2:
    "?y0 * ((- 3 / 2) ^ 2) + ?y1 * (- ((- 9 / 10) ^ 2))
     + ?y2 * ((3 / 5) ^ 2) + ?y3 * (- ((3 / 2) ^ 2)) = 0"
    by (simp add: power2_eq_square)
  have hnorm: "?y0 + ?y1 + ?y2 + ?y3 = 1"
    by simp

  have dual_bound:
    "?y0 * (3961 / 1000) + ?y1 * (- (41 / 8))
     + ?y2 * (6657 / 1000) + ?y3 * (- (5889 / 1000)) \<le> eps"
    by (rule farkas_4pt_weak_duality[OF hy0 hy1 hy2 hy3 hm0 hm1 hm2 hnorm f0 f1 f2 f3])
  have rhs_eq:
    "?y0 * (3961 / 1000) + ?y1 * (- (41 / 8))
     + ?y2 * (6657 / 1000) + ?y3 * (- (5889 / 1000)) = eps_fg_kobalt_50c"
    unfolding eps_fg_kobalt_50c_def by simp
  show "eps_fg_kobalt_50c \<le> eps"
    using dual_bound unfolding rhs_eq .
qed

lemma fg_kobalt_50c_scheitel_bounds:
  shows "6 < c0_fg_kobalt_50c"
    and "c2_fg_kobalt_50c < 0"
    and "0 < eps_fg_kobalt_50c"
    and "eps_fg_kobalt_50c < 1 / 10"
  unfolding c0_fg_kobalt_50c_def c2_fg_kobalt_50c_def eps_fg_kobalt_50c_def
  by simp_all

(* --- 2. Rohkanal- vs. Boxcar-9-Signaltreue (envelope_smooth in Spintronic.py) --- *)

definition raw_onset_step :: "nat \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real" where
  "raw_onset_step N0 A i = (if N0 \<le> i then A else 0)"

definition boxcar9_centered :: "(nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "boxcar9_centered s i =
     (s (i - 4) + s (i - 3) + s (i - 2) + s (i - 1) + s i
      + s (i + 1) + s (i + 2) + s (i + 3) + s (i + 4)) / 9"

lemma boxcar9_fidelity_and_precursor_leak:
  fixes N0 i :: nat
    and A :: real
  shows "i + 4 < N0 \<Longrightarrow> raw_onset_step N0 A i = 0"
    and "i + 4 < N0 \<Longrightarrow> boxcar9_centered (raw_onset_step N0 A) i = 0"
    and "4 \<le> N0 \<Longrightarrow> raw_onset_step N0 A (N0 - 4) = 0"
    and "4 \<le> N0 \<Longrightarrow> boxcar9_centered (raw_onset_step N0 A) (N0 - 4) = A / 9"
    and "\<lbrakk>4 \<le> N0; 0 < A\<rbrakk> \<Longrightarrow> 0 < boxcar9_centered (raw_onset_step N0 A) (N0 - 4)"
    and "N0 + 4 \<le> i \<Longrightarrow> boxcar9_centered (raw_onset_step N0 A) i = raw_onset_step N0 A i"
proof -
  show "i + 4 < N0 \<Longrightarrow> raw_onset_step N0 A i = 0"
  proof -
    assume h_pre: "i + 4 < N0"
    have h_not: "\<not> (N0 \<le> i)" using h_pre by linarith
    show "raw_onset_step N0 A i = 0"
      unfolding raw_onset_step_def by (rule if_not_P[OF h_not])
  qed

  show "i + 4 < N0 \<Longrightarrow> boxcar9_centered (raw_onset_step N0 A) i = 0"
  proof -
    assume h_pre: "i + 4 < N0"
    have c0: "\<not> (N0 \<le> i - 4)" using h_pre by linarith
    have c1: "\<not> (N0 \<le> i - 3)" using h_pre by linarith
    have c2: "\<not> (N0 \<le> i - 2)" using h_pre by linarith
    have c3: "\<not> (N0 \<le> i - 1)" using h_pre by linarith
    have c4: "\<not> (N0 \<le> i)" using h_pre by linarith
    have c5: "\<not> (N0 \<le> i + 1)" using h_pre by linarith
    have c6: "\<not> (N0 \<le> i + 2)" using h_pre by linarith
    have c7: "\<not> (N0 \<le> i + 3)" using h_pre by linarith
    have c8: "\<not> (N0 \<le> i + 4)" using h_pre by linarith
    have r0: "raw_onset_step N0 A (i - 4) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c0])
    have r1: "raw_onset_step N0 A (i - 3) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c1])
    have r2: "raw_onset_step N0 A (i - 2) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c2])
    have r3: "raw_onset_step N0 A (i - 1) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c3])
    have r4: "raw_onset_step N0 A i = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c4])
    have r5: "raw_onset_step N0 A (i + 1) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c5])
    have r6: "raw_onset_step N0 A (i + 2) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c6])
    have r7: "raw_onset_step N0 A (i + 3) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c7])
    have r8: "raw_onset_step N0 A (i + 4) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF c8])
    show "boxcar9_centered (raw_onset_step N0 A) i = 0"
      unfolding boxcar9_centered_def r0 r1 r2 r3 r4 r5 r6 r7 r8 by simp
  qed

  show "4 \<le> N0 \<Longrightarrow> raw_onset_step N0 A (N0 - 4) = 0"
  proof -
    assume hN0: "4 \<le> N0"
    have d4: "\<not> (N0 \<le> N0 - 4)" using hN0 by linarith
    show "raw_onset_step N0 A (N0 - 4) = 0"
      unfolding raw_onset_step_def by (rule if_not_P[OF d4])
  qed

  show h_leak_val: "4 \<le> N0 \<Longrightarrow> boxcar9_centered (raw_onset_step N0 A) (N0 - 4) = A / 9"
  proof -
    assume hN0: "4 \<le> N0"
    have d0: "\<not> (N0 \<le> (N0 - 4) - 4)" using hN0 by linarith
    have d1: "\<not> (N0 \<le> (N0 - 4) - 3)" using hN0 by linarith
    have d2: "\<not> (N0 \<le> (N0 - 4) - 2)" using hN0 by linarith
    have d3: "\<not> (N0 \<le> (N0 - 4) - 1)" using hN0 by linarith
    have d4: "\<not> (N0 \<le> N0 - 4)" using hN0 by linarith
    have d5: "\<not> (N0 \<le> (N0 - 4) + 1)" using hN0 by linarith
    have d6: "\<not> (N0 \<le> (N0 - 4) + 2)" using hN0 by linarith
    have d7: "\<not> (N0 \<le> (N0 - 4) + 3)" using hN0 by linarith
    have d8: "N0 \<le> (N0 - 4) + 4" using hN0 by linarith
    have r0: "raw_onset_step N0 A ((N0 - 4) - 4) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d0])
    have r1: "raw_onset_step N0 A ((N0 - 4) - 3) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d1])
    have r2: "raw_onset_step N0 A ((N0 - 4) - 2) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d2])
    have r3: "raw_onset_step N0 A ((N0 - 4) - 1) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d3])
    have r4: "raw_onset_step N0 A (N0 - 4) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d4])
    have r5: "raw_onset_step N0 A ((N0 - 4) + 1) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d5])
    have r6: "raw_onset_step N0 A ((N0 - 4) + 2) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d6])
    have r7: "raw_onset_step N0 A ((N0 - 4) + 3) = 0" unfolding raw_onset_step_def by (rule if_not_P[OF d7])
    have r8: "raw_onset_step N0 A ((N0 - 4) + 4) = A" unfolding raw_onset_step_def by (rule if_P[OF d8])
    show "boxcar9_centered (raw_onset_step N0 A) (N0 - 4) = A / 9"
      unfolding boxcar9_centered_def r0 r1 r2 r3 r4 r5 r6 r7 r8 by simp
  qed

  show "\<lbrakk>4 \<le> N0; 0 < A\<rbrakk> \<Longrightarrow> 0 < boxcar9_centered (raw_onset_step N0 A) (N0 - 4)"
  proof -
    assume hN0: "4 \<le> N0" and hA: "0 < A"
    have h_eq: "boxcar9_centered (raw_onset_step N0 A) (N0 - 4) = A / 9"
      by (rule h_leak_val[OF hN0])
    show "0 < boxcar9_centered (raw_onset_step N0 A) (N0 - 4)"
      unfolding h_eq using hA by simp
  qed

  show "N0 + 4 \<le> i \<Longrightarrow> boxcar9_centered (raw_onset_step N0 A) i = raw_onset_step N0 A i"
  proof -
    assume h_plat: "N0 + 4 \<le> i"
    have e0: "N0 \<le> i - 4" using h_plat by linarith
    have e1: "N0 \<le> i - 3" using h_plat by linarith
    have e2: "N0 \<le> i - 2" using h_plat by linarith
    have e3: "N0 \<le> i - 1" using h_plat by linarith
    have e4: "N0 \<le> i" using h_plat by linarith
    have e5: "N0 \<le> i + 1" using h_plat by linarith
    have e6: "N0 \<le> i + 2" using h_plat by linarith
    have e7: "N0 \<le> i + 3" using h_plat by linarith
    have e8: "N0 \<le> i + 4" using h_plat by linarith
    have s0: "raw_onset_step N0 A (i - 4) = A" unfolding raw_onset_step_def by (rule if_P[OF e0])
    have s1: "raw_onset_step N0 A (i - 3) = A" unfolding raw_onset_step_def by (rule if_P[OF e1])
    have s2: "raw_onset_step N0 A (i - 2) = A" unfolding raw_onset_step_def by (rule if_P[OF e2])
    have s3: "raw_onset_step N0 A (i - 1) = A" unfolding raw_onset_step_def by (rule if_P[OF e3])
    have s4: "raw_onset_step N0 A i = A" unfolding raw_onset_step_def by (rule if_P[OF e4])
    have s5: "raw_onset_step N0 A (i + 1) = A" unfolding raw_onset_step_def by (rule if_P[OF e5])
    have s6: "raw_onset_step N0 A (i + 2) = A" unfolding raw_onset_step_def by (rule if_P[OF e6])
    have s7: "raw_onset_step N0 A (i + 3) = A" unfolding raw_onset_step_def by (rule if_P[OF e7])
    have s8: "raw_onset_step N0 A (i + 4) = A" unfolding raw_onset_step_def by (rule if_P[OF e8])
    have h_sum9: "A + A + A + A + A + A + A + A + A = 9 * A"
      by linarith
    have h_div9: "(9 * A) / 9 = A"
      by simp
    show "boxcar9_centered (raw_onset_step N0 A) i = raw_onset_step N0 A i"
      unfolding boxcar9_centered_def s0 s1 s2 s3 s4 s5 s6 s7 s8 h_sum9 h_div9 ..
  qed
qed

(* --- 3. Plasma-Randschicht-Treiberkette (T_e -> phi_sheath, ion_flux, d_sheath) --- *)

definition bohm_sheath_potential :: "real \<Rightarrow> real \<Rightarrow> real" where
  "bohm_sheath_potential T_e_eV ln_mass_ratio = (1 / 2) * T_e_eV * ln_mass_ratio"

definition bohm_ion_flux :: "real \<Rightarrow> real \<Rightarrow> real" where
  "bohm_ion_flux n_e v_bohm = (61 / 100) * n_e * v_bohm"

lemma sheath_driver_chain_well_posed:
  fixes T_e_eV ln_mass_ratio n_e v_bohm d_sheath0 B_tot omega_rot :: real
  assumes hTe: "0 < T_e_eV"
    and hln: "0 < ln_mass_ratio"
    and hne: "0 < n_e"
    and hvb: "0 < v_bohm"
    and hd0: "0 < d_sheath0"
  shows "0 < bohm_sheath_potential T_e_eV ln_mass_ratio"
    and "0 < bohm_ion_flux n_e v_bohm"
    and "0 < pinched_sheath_thickness d_sheath0 B_tot omega_rot"
    and "B_tot \<noteq> 0 \<or> omega_rot \<noteq> 0
         \<Longrightarrow> pinched_sheath_thickness d_sheath0 B_tot omega_rot < d_sheath0"
proof -
  have h_half: "(0 :: real) < 1 / 2" by simp
  have hp1: "0 < (1 / 2) * T_e_eV"
    by (rule mult_pos_pos[OF h_half hTe])
  show "0 < bohm_sheath_potential T_e_eV ln_mass_ratio"
    unfolding bohm_sheath_potential_def
    by (rule mult_pos_pos[OF hp1 hln])

  have h61: "(0 :: real) < 61 / 100" by simp
  have hf1: "0 < (61 / 100) * n_e"
    by (rule mult_pos_pos[OF h61 hne])
  show "0 < bohm_ion_flux n_e v_bohm"
    unfolding bohm_ion_flux_def
    by (rule mult_pos_pos[OF hf1 hvb])

  let ?p = "hartmann_pinch_factor B_tot omega_rot"
  have hB2: "0 \<le> (8 * B_tot) ^ 2" by simp
  have hW2: "0 \<le> (omega_rot / 300) ^ 2" by simp
  have hrad_pos: "0 < 1 + (8 * B_tot) ^ 2 + (omega_rot / 300) ^ 2"
    using hB2 hW2 by linarith
  have hp_pos: "0 < ?p"
    unfolding hartmann_pinch_factor_def using hrad_pos by simp
  show "0 < pinched_sheath_thickness d_sheath0 B_tot omega_rot"
    unfolding pinched_sheath_thickness_def
    by (rule divide_pos_pos[OF hd0 hp_pos])

  show "B_tot \<noteq> 0 \<or> omega_rot \<noteq> 0
        \<Longrightarrow> pinched_sheath_thickness d_sheath0 B_tot omega_rot < d_sheath0"
  proof -
    assume hact: "B_tot \<noteq> 0 \<or> omega_rot \<noteq> 0"
    have hp_gt1: "1 < ?p"
      by (rule hartmann_pinch_gt_one[OF hact])
    have h_mul: "d_sheath0 * 1 < d_sheath0 * ?p"
      by (rule mult_strict_left_mono[OF hp_gt1 hd0])
    show "pinched_sheath_thickness d_sheath0 B_tot omega_rot < d_sheath0"
      unfolding pinched_sheath_thickness_def
      using hp_pos h_mul by (simp add: field_simps)
  qed
qed

(* --- 4. Abschnitt 5F & Landauer-Dreipfad-Quantenport-Aequivalenz --- *)

definition port_J_L_py :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_J_L_py e_ch A_chan I_V = (e_ch * (I_V / (2 * pi))) / A_chan"

definition port_j_spin_rate :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_j_spin_rate e_ch hbar A_chan I_V =
     e_ch * (((e_ch * I_V) / (2 * pi * hbar)) / A_chan)"

definition port_j_spin_py :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_j_spin_py e_ch hbar A_chan I_V =
     ((port_J_L_py e_ch A_chan I_V) / hbar) * e_ch"

definition port_j_spin_landauer :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "port_j_spin_landauer e_ch hbar A_chan I_V =
     ((e_ch ^ 2) / (2 * pi * hbar)) * (I_V / A_chan)"

lemma landauer_three_path_port_equivalence:
  fixes e_ch hbar A_chan I_V :: real
  assumes he: "0 < e_ch"
    and hhb: "0 < hbar"
    and hA: "0 < A_chan"
  shows "port_j_spin_rate e_ch hbar A_chan I_V = port_j_spin_py e_ch hbar A_chan I_V"
    and "port_j_spin_py e_ch hbar A_chan I_V = port_j_spin_landauer e_ch hbar A_chan I_V"
    and "\<lbrakk>hbar \<noteq> 1; I_V \<noteq> 0\<rbrakk>
         \<Longrightarrow> (((port_J_L_py e_ch A_chan I_V) / hbar) / hbar) * e_ch
             \<noteq> port_j_spin_py e_ch hbar A_chan I_V"
proof -
  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have hpi_neq: "pi \<noteq> 0" using hpi_pos by linarith
  have he_neq: "e_ch \<noteq> 0" using he by linarith
  have hhb_neq: "hbar \<noteq> 0" using hhb by linarith
  have hA_neq: "A_chan \<noteq> 0" using hA by linarith
  have h2pi_neq: "(2 :: real) * pi \<noteq> 0" using hpi_neq by simp
  have h2pihb_neq: "2 * pi * hbar \<noteq> 0" using h2pi_neq hhb_neq by simp

  show "port_j_spin_rate e_ch hbar A_chan I_V = port_j_spin_py e_ch hbar A_chan I_V"
    unfolding port_j_spin_rate_def port_j_spin_py_def port_J_L_py_def
    using hpi_neq h2pi_neq hhb_neq h2pihb_neq hA_neq by (simp add: field_simps)

  show "port_j_spin_py e_ch hbar A_chan I_V = port_j_spin_landauer e_ch hbar A_chan I_V"
    unfolding port_j_spin_py_def port_J_L_py_def port_j_spin_landauer_def
    using hpi_neq h2pi_neq hhb_neq h2pihb_neq hA_neq by (simp add: power2_eq_square field_simps)

  show "\<lbrakk>hbar \<noteq> 1; I_V \<noteq> 0\<rbrakk>
        \<Longrightarrow> (((port_J_L_py e_ch A_chan I_V) / hbar) / hbar) * e_ch
            \<noteq> port_j_spin_py e_ch hbar A_chan I_V"
  proof
    assume hhb_ne1: "hbar \<noteq> 1" and hIV: "I_V \<noteq> 0"
      and h_eq: "(((port_J_L_py e_ch A_chan I_V) / hbar) / hbar) * e_ch
                 = port_j_spin_py e_ch hbar A_chan I_V"
    define X where "X = ((port_J_L_py e_ch A_chan I_V) / hbar) * e_ch"
    have hIV_div_neq: "I_V / (2 * pi) \<noteq> 0" using hIV h2pi_neq by simp
    have hnum_neq: "e_ch * (I_V / (2 * pi)) \<noteq> 0" using he_neq hIV_div_neq by simp
    have hJ_neq: "port_J_L_py e_ch A_chan I_V \<noteq> 0"
      unfolding port_J_L_py_def using hnum_neq hA_neq by simp
    have hX_neq: "X \<noteq> 0"
      unfolding X_def using hJ_neq hhb_neq he_neq by simp
    have h_lhs_X: "(((port_J_L_py e_ch A_chan I_V) / hbar) / hbar) * e_ch = X / hbar"
      unfolding X_def by simp
    have h_rhs_X: "port_j_spin_py e_ch hbar A_chan I_V = X"
      unfolding port_j_spin_py_def X_def ..
    have hX_div: "X / hbar = X"
      using h_eq unfolding h_lhs_X h_rhs_X .
    have "X = (X / hbar) * hbar"
      using hhb_neq by simp
    also have "... = X * hbar"
      unfolding hX_div ..
    finally have h_mul_eq: "X = X * hbar" .
    have h_hb1: "hbar = 1"
      using h_mul_eq hX_neq by simp
    show False
      using hhb_ne1 h_hb1 by simp
  qed
qed

lemma fg_kobalt_50c_5F_barrier_guards:
  shows "wkb_tunnel_prob (7 / 2) 2 + wkb_bilayer_isolation (7 / 2) 2 = 1"
    and "0 < wkb_bilayer_isolation (7 / 2) 2"
    and "wkb_bilayer_isolation (7 / 2) 2 < wkb_bilayer_isolation (7 / 2) 500"
    and "wkb_bilayer_isolation (7 / 2) 500 < 1"
    and "0 < fuchs_sondheimer_G_sq 16000000 22 2"
    and "fuchs_sondheimer_G_sq 16000000 22 2 < fuchs_sondheimer_G_sq 16000000 22 10"
    and "0 < tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 10)"
    and "tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 10)
         < tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 2)"
    and "tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 2) < 1"
proof -
  have hk: "(0 :: real) < 7 / 2" by simp
  have hd1: "(0 :: real) < 2" by simp
  have hd_lt: "(2 :: real) < 500" by simp
  have hs0: "(0 :: real) < 16000000" by simp
  have hlm: "(0 :: real) < 22" by simp
  have hf1: "(0 :: real) < 2" by simp
  have hf_lt: "(2 :: real) < 10" by simp
  have hal: "(0 :: real) < 1 / 137" by simp
  have hg0: "(0 :: real) < 1937 / 25000000" by simp

  show "wkb_tunnel_prob (7 / 2) 2 + wkb_bilayer_isolation (7 / 2) 2 = 1"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(1)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "0 < wkb_bilayer_isolation (7 / 2) 2"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(5)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "wkb_bilayer_isolation (7 / 2) 2 < wkb_bilayer_isolation (7 / 2) 500"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(6)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "wkb_bilayer_isolation (7 / 2) 500 < 1"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(7)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "0 < fuchs_sondheimer_G_sq 16000000 22 2"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(8)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "fuchs_sondheimer_G_sq 16000000 22 2 < fuchs_sondheimer_G_sq 16000000 22 10"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(9)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "0 < tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 10)"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(10)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 10)
        < tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 2)"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(11)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
  show "tinkham_G0_trans (1 / 137) (1937 / 25000000) (fuchs_sondheimer_G_sq 16000000 22 2) < 1"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(12)[OF
          hk hd1 hd_lt hs0 hlm hf1 hf_lt hal hg0])
qed

(* --- 5. Abschnitt 5G: Kobalt-50C SCBA-Port-Orakel & 201-Punkte-Shift-Adjungiertheit --- *)

lemma fg_kobalt_50c_ph_raw_bound:
  "abs (- (1061 / 25000 :: real)) \<le> pi / 2"
proof -
  have h_abs: "abs (- (1061 / 25000 :: real)) = 1061 / 25000" by simp
  show ?thesis
    unfolding h_abs using pi_ge_two by linarith
qed

lemma fg_kobalt_50c_temp_bounds:
  fixes t_l t_r :: real
  assumes hl0: "0 < t_l" and hl1: "t_l < 35363 / 20"
    and hr0: "0 < t_r" and hr1: "t_r < 35363 / 20"
  shows "abs (t_r - t_l) \<le> 35363 / 20"
    and "abs (t_r - t_l) / (35363 / 10) < 1"
proof -
  show "abs (t_r - t_l) \<le> 35363 / 20"
    using hl0 hl1 hr0 hr1 by linarith
  have habs_lt: "abs (t_r - t_l) < 35363 / 10"
    using hl0 hl1 hr0 hr1 by linarith
  have hden_pos: "(0 :: real) < 35363 / 10"
    by simp
  have hdiv_lt: "abs (t_r - t_l) / (35363 / 10) < (35363 / 10) / (35363 / 10)"
    by (rule divide_strict_right_mono[OF habs_lt hden_pos])
  show "abs (t_r - t_l) / (35363 / 10) < 1"
    using hdiv_lt by simp
qed

interpretation fg_kobalt_50c_scba_oracle: cpass_port_oracle
  where T_melt      = "35363 / 20"
    and J_max       = "35363 / 20"
    and eps_cons    = "1 / 1000000"
    and J_s_scba    = "\<lambda>t_l t_r. t_r - t_l"
    and J_ph_scba   = "\<lambda>t_l t_r. t_r - t_l"
    and xi_scba     = "\<lambda>t_l t_r. t_r - t_l"
    and xi_w_scba   = "\<lambda>t_l t_r. abs (t_r - t_l) / (35363 / 10)"
    and Im_Sig_up   = "\<lambda>t_l t_r. - (1 / 2)"
    and Im_Sig_dn   = "\<lambda>t_l t_r. - (1 / 2)"
    and ph_skew_raw = "\<lambda>t_l t_r. - (1061 / 25000)"
  by (unfold_locales,
      simp_all add: fg_kobalt_50c_ph_raw_bound fg_kobalt_50c_ph_raw_bound[simplified]
                    fg_kobalt_50c_temp_bounds fg_kobalt_50c_temp_bounds[simplified])

lemma fg_scba_201pt_shift_adjoint:
  fixes k :: nat
    and w :: "'a :: comm_ring_1"
    and f g :: "nat \<Rightarrow> 'a"
  shows "(\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
         = (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j)"
    and "(\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
         - (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j) = 0"
proof -
  show h_eq:
    "(\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
     = (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j)"
    by (rule grid_shift_weighted_adjoint)
  show "(\<Sum>i < 201. f i * (grid_shift_minus 201 k g i * w))
        - (\<Sum>j < 201. (grid_shift_plus 201 k f j * w) * g j) = 0"
    unfolding h_eq by simp
qed

(* --- 6. Gekuerztes rationales Uebergabe-Register fuer Vertex_Slot_Fidelity_Gate --- *)

record fidelity_gate_register =
  fg_lp_ecpass    :: lp_kalib_register
  fg_N0_onset     :: nat
  fg_i_front      :: nat
  fg_amp_raw_uVm  :: real
  fg_Te_peak_eV   :: real
  fg_ln_mass_ir   :: real
  fg_ne_peak      :: real
  fg_v_bohm       :: real
  fg_d_sheath0    :: real
  fg_B_pinch_T    :: real
  fg_T_L_K        :: real
  fg_T_R_K        :: real
  fg_T_0_diode_K  :: real
  fg_dT_diode_K   :: real
  fg_diam_m       :: real

definition reg_fidelity_kobalt_50c :: fidelity_gate_register where
  "reg_fidelity_kobalt_50c = \<lparr>
     fg_lp_ecpass    = reg_fg_lp_kobalt_50c,
     fg_N0_onset     = 82,
     fg_i_front      = 46,
     fg_amp_raw_uVm  = 13 / 2,
     fg_Te_peak_eV   = 9 / 10,
     fg_ln_mass_ir   = 1093 / 100,
     fg_ne_peak      = 4897000000000000000,
     fg_v_bohm       = 674,
     fg_d_sheath0    = 1 / 2000,
     fg_B_pinch_T    = 50,
     fg_T_L_K        = 6463 / 20,
     fg_T_R_K        = 8863 / 20,
     fg_T_0_diode_K  = 383,
     fg_dT_diode_K   = 120,
     fg_diam_m       = 3 / 10 \<rparr>"

end
