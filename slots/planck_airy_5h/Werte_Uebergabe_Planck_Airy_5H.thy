theory Werte_Uebergabe_Planck_Airy_5H
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (BAUSTEIN 5H / SUBSLOT PLANCK_AIRY_5H):
   AMPLITUDENABHAENGIGE E/B-WINKELKOPPLUNG, AIRY-SCHEIBENBEUGUNG ETA_AIRY,
   TE/TM-TINKHAM-AUFSPALTUNG, SCHELKUNOFF-IMPEDANZPORT Z_W,
   50-T-BOXCAR-9-PLATEAUWAECHTER & 4-PT-FARKAS-AMPLITUDENKENNLINIE
   Dockt direkt an die Struktur-Isomorphismen aus Spintronic_Sammeltheorie.thy
   an (kapitza_divider, erosion_amplifies_kapitza_divider, two_fluid_normal,
   helix_g_rr, convex_interface_mix, convex_interface_bounds, tinkham_G0_trans,
   wkb_bilayer_isolation, planck_wkb_tinkham_bilayer_monotonicity,
   farkas_4pt_weak_duality) ohne Eingriff in Session 1.
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- Kreuzproduktbasierte Quotienten-Hilfsregeln (rein algebraisch) --- *)

lemma div_eq_div_from_cross_5h:
  fixes a b c d :: real
  assumes hb: "b \<noteq> 0"
    and hd: "d \<noteq> 0"
    and hcross: "a * d = c * b"
  shows "a / b = c / d"
proof -
  have "(a / b) * d = (a * d) / b"
    by (rule times_divide_eq_left)
  also have "... = (c * b) / b"
    by (rule arg_cong[where f = "\<lambda>x. x / b", OF hcross])
  also have "... = c"
    by (rule nonzero_mult_div_cancel_right[OF hb])
  finally have s1: "(a / b) * d = c" .
  have "a / b = ((a / b) * d) / d"
    by (rule nonzero_mult_div_cancel_right[OF hd, symmetric])
  also have "... = c / d"
    by (rule arg_cong[where f = "\<lambda>x. x / d", OF s1])
  finally show "a / b = c / d" .
qed

lemma div_lt_div_from_cross_5h:
  fixes a b c d :: real
  assumes hb: "0 < b"
    and hd: "0 < d"
    and hcross: "a * d < c * b"
  shows "a / b < c / d"
proof -
  have hb_neq: "b \<noteq> 0" using hb by linarith
  have hd_neq: "d \<noteq> 0" using hd by linarith
  have s1: "(a * d) / b < (c * b) / b"
    by (rule divide_strict_right_mono[OF hcross hb])
  have eq_l1: "(a / b) * d = (a * d) / b"
    by (rule times_divide_eq_left)
  have eq_r1: "(c * b) / b = c"
    by (rule nonzero_mult_div_cancel_right[OF hb_neq])
  have s2: "(a / b) * d < c"
    using s1 unfolding eq_l1[symmetric] eq_r1 .
  have s3: "((a / b) * d) / d < c / d"
    by (rule divide_strict_right_mono[OF s2 hd])
  have eq_l2: "((a / b) * d) / d = a / b"
    by (rule nonzero_mult_div_cancel_right[OF hd_neq])
  show "a / b < c / d"
    using s3 unfolding eq_l2 .
qed

lemma div_le_div_from_cross_5h:
  fixes a b c d :: real
  assumes hb: "0 < b"
    and hd: "0 < d"
    and hcross: "a * d \<le> c * b"
  shows "a / b \<le> c / d"
proof -
  have hb_nn: "0 \<le> b" using hb by linarith
  have hd_nn: "0 \<le> d" using hd by linarith
  have hb_neq: "b \<noteq> 0" using hb by linarith
  have hd_neq: "d \<noteq> 0" using hd by linarith
  have s1: "(a * d) / b \<le> (c * b) / b"
    by (rule divide_right_mono[OF hcross hb_nn])
  have eq_l1: "(a / b) * d = (a * d) / b"
    by (rule times_divide_eq_left)
  have eq_r1: "(c * b) / b = c"
    by (rule nonzero_mult_div_cancel_right[OF hb_neq])
  have s2: "(a / b) * d \<le> c"
    using s1 unfolding eq_l1[symmetric] eq_r1 .
  have s3: "((a / b) * d) / d \<le> c / d"
    by (rule divide_right_mono[OF s2 hd_nn])
  have eq_l2: "((a / b) * d) / d = a / b"
    by (rule nonzero_mult_div_cancel_right[OF hd_neq])
  show "a / b \<le> c / d"
    using s3 unfolding eq_l2 .
qed

(* --- 1. E/B-Feldteiler xi_EB^2 als Kapitza- & Zweifluessigkeits-Isomorphismus --- *)

definition eb_xi_sq :: "real \<Rightarrow> real \<Rightarrow> real" where
  "eb_xi_sq B_w0 B_ext = kapitza_divider (B_ext ^ 2) (B_w0 ^ 2)"

lemma eb_field_partition_kapitza_isomorphism:
  fixes B_w1 B_w2 B_ext1 B_ext2 :: real
  assumes hw1: "0 < B_w1"
    and hw_lt: "B_w1 < B_w2"
    and he1: "0 < B_ext1"
    and he_lt: "B_ext1 < B_ext2"
  shows "two_fluid_normal (eb_xi_sq B_w1 B_ext1) = kapitza_divider (B_w1 ^ 2) (B_ext1 ^ 2)"
    and "eb_xi_sq B_w1 B_ext1 + two_fluid_normal (eb_xi_sq B_w1 B_ext1) = 1"
    and "eb_xi_sq B_w1 0 = 1 \<and> two_fluid_normal (eb_xi_sq B_w1 0) = 0"
    and "0 < eb_xi_sq B_w1 B_ext1 \<and> eb_xi_sq B_w1 B_ext1 < 1"
    and "eb_xi_sq B_w1 B_ext1 < eb_xi_sq B_w2 B_ext1"
    and "two_fluid_normal (eb_xi_sq B_w1 B_ext1) < two_fluid_normal (eb_xi_sq B_w1 B_ext2)"
proof -
  show "eb_xi_sq B_w1 B_ext1 + two_fluid_normal (eb_xi_sq B_w1 B_ext1) = 1"
    unfolding two_fluid_normal_def by simp

  have hw1_sq_pos: "0 < B_w1 ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF hw1 hw1])
  have he1_sq_pos: "0 < B_ext1 ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF he1 he1])
  have hD_pos: "0 < B_ext1 ^ 2 + B_w1 ^ 2"
    using he1_sq_pos hw1_sq_pos by linarith
  have hD_neq: "B_ext1 ^ 2 + B_w1 ^ 2 \<noteq> 0"
    using hD_pos by linarith
  have hD_comm: "B_w1 ^ 2 + B_ext1 ^ 2 = B_ext1 ^ 2 + B_w1 ^ 2"
    by (rule add.commute)

  have h_kap_sum:
    "eb_xi_sq B_w1 B_ext1 + kapitza_divider (B_w1 ^ 2) (B_ext1 ^ 2) = 1"
  proof -
    have "eb_xi_sq B_w1 B_ext1 + kapitza_divider (B_w1 ^ 2) (B_ext1 ^ 2)
          = (B_w1 ^ 2) / (B_ext1 ^ 2 + B_w1 ^ 2) + (B_ext1 ^ 2) / (B_ext1 ^ 2 + B_w1 ^ 2)"
      unfolding eb_xi_sq_def kapitza_divider_def hD_comm ..
    also have "... = (B_w1 ^ 2 + B_ext1 ^ 2) / (B_ext1 ^ 2 + B_w1 ^ 2)"
      by (rule add_divide_distrib[symmetric])
    also have "... = (B_ext1 ^ 2 + B_w1 ^ 2) / (B_ext1 ^ 2 + B_w1 ^ 2)"
      unfolding hD_comm ..
    also have "... = 1"
      by (rule divide_self[OF hD_neq])
    finally show ?thesis .
  qed

  show "two_fluid_normal (eb_xi_sq B_w1 B_ext1) = kapitza_divider (B_w1 ^ 2) (B_ext1 ^ 2)"
    unfolding two_fluid_normal_def using h_kap_sum by linarith

  have hw1_sq_neq: "B_w1 ^ 2 \<noteq> 0" using hw1_sq_pos by linarith
  have h_xi_0: "eb_xi_sq B_w1 0 = 1"
    unfolding eb_xi_sq_def kapitza_divider_def
    using hw1_sq_neq by simp
  have h_tf_0: "two_fluid_normal (eb_xi_sq B_w1 0) = 0"
    unfolding two_fluid_normal_def h_xi_0 by simp
  show "eb_xi_sq B_w1 0 = 1 \<and> two_fluid_normal (eb_xi_sq B_w1 0) = 0"
    by (rule conjI[OF h_xi_0 h_tf_0])

  have hxi_pos: "0 < eb_xi_sq B_w1 B_ext1"
    unfolding eb_xi_sq_def kapitza_divider_def
    by (rule divide_pos_pos[OF hw1_sq_pos hD_pos])
  have hD_comm2: "0 < B_w1 ^ 2 + B_ext1 ^ 2"
    using hw1_sq_pos he1_sq_pos by linarith
  have hkap_ext_pos: "0 < kapitza_divider (B_w1 ^ 2) (B_ext1 ^ 2)"
    unfolding kapitza_divider_def
    by (rule divide_pos_pos[OF he1_sq_pos hD_comm2])
  have hxi_lt1: "eb_xi_sq B_w1 B_ext1 < 1"
    using h_kap_sum hkap_ext_pos by linarith
  show "0 < eb_xi_sq B_w1 B_ext1 \<and> eb_xi_sq B_w1 B_ext1 < 1"
    by (rule conjI[OF hxi_pos hxi_lt1])

  have hw2_pos: "0 < B_w2" using hw1 hw_lt by linarith
  have hw1_nn: "0 \<le> B_w1" using hw1 by linarith
  have hw_sq_lt_raw: "B_w1 * B_w1 < B_w2 * B_w2"
    by (rule mult_strict_mono[OF hw_lt hw_lt hw2_pos hw1_nn])
  have hw_sq_lt: "B_w1 ^ 2 < B_w2 ^ 2"
    using hw_sq_lt_raw unfolding power2_eq_square[symmetric] .
  have hw2_sq_pos: "0 < B_w2 ^ 2" using hw1_sq_pos hw_sq_lt by linarith
  have hD2_pos: "0 < B_ext1 ^ 2 + B_w2 ^ 2" using he1_sq_pos hw2_sq_pos by linarith
  have h_w_mul: "(B_w1 ^ 2) * (B_ext1 ^ 2) < (B_w2 ^ 2) * (B_ext1 ^ 2)"
    by (rule mult_strict_right_mono[OF hw_sq_lt he1_sq_pos])
  have h_w_cross:
    "(B_w1 ^ 2) * (B_ext1 ^ 2 + B_w2 ^ 2) < (B_w2 ^ 2) * (B_ext1 ^ 2 + B_w1 ^ 2)"
    using h_w_mul by (simp add: algebra_simps)
  show "eb_xi_sq B_w1 B_ext1 < eb_xi_sq B_w2 B_ext1"
    unfolding eb_xi_sq_def kapitza_divider_def
    by (rule div_lt_div_from_cross_5h[OF hD_pos hD2_pos h_w_cross])

  have he2_pos: "0 < B_ext2" using he1 he_lt by linarith
  have he1_nn: "0 \<le> B_ext1" using he1 by linarith
  have he_sq_lt_raw: "B_ext1 * B_ext1 < B_ext2 * B_ext2"
    by (rule mult_strict_mono[OF he_lt he_lt he2_pos he1_nn])
  have he_sq_lt: "B_ext1 ^ 2 < B_ext2 ^ 2"
    using he_sq_lt_raw unfolding power2_eq_square[symmetric] .
  have h_xi_drop: "eb_xi_sq B_w1 B_ext2 < eb_xi_sq B_w1 B_ext1"
    unfolding eb_xi_sq_def
    by (rule erosion_amplifies_kapitza_divider[OF he1_sq_pos he_sq_lt hw1_sq_pos])
  show "two_fluid_normal (eb_xi_sq B_w1 B_ext1) < two_fluid_normal (eb_xi_sq B_w1 B_ext2)"
    unfolding two_fluid_normal_def using h_xi_drop by linarith
qed

(* --- 2. Effektiver Brechungsindex n_eff(E, B) >= 1 & Snellius-Selbstkollimation --- *)

definition n_eff_5h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "n_eff_5h a_E B_w0 B_ext =
     sqrt (1 + a_E ^ 2 + kapitza_divider (B_w0 ^ 2) (B_ext ^ 2))"

definition sin_theta_eff_5h :: "real \<Rightarrow> real \<Rightarrow> real" where
  "sin_theta_eff_5h sin_th0 n_eff = sin_th0 / n_eff"

definition cos_theta_eff_5h :: "real \<Rightarrow> real \<Rightarrow> real" where
  "cos_theta_eff_5h sin_th0 n_eff = sqrt (1 - (sin_theta_eff_5h sin_th0 n_eff) ^ 2)"

lemma snell_eb_refraction_and_collimation:
  fixes a_E B_w0 B_ext sin_th0 :: real
  assumes hw0: "0 < B_w0"
    and hth_lo: "0 < sin_th0"
    and hth_hi: "sin_th0 < 1"
  shows "(n_eff_5h a_E B_w0 0) ^ 2 = helix_g_rr a_E 1"
    and "n_eff_5h 0 B_w0 0 = 1 \<and> sin_theta_eff_5h sin_th0 (n_eff_5h 0 B_w0 0) = sin_th0"
    and "1 \<le> n_eff_5h a_E B_w0 B_ext"
    and "a_E \<noteq> 0 \<or> B_ext \<noteq> 0 \<Longrightarrow> 1 < n_eff_5h a_E B_w0 B_ext"
    and "a_E \<noteq> 0 \<or> B_ext \<noteq> 0
         \<Longrightarrow> 0 < sin_theta_eff_5h sin_th0 (n_eff_5h a_E B_w0 B_ext)
             \<and> sin_theta_eff_5h sin_th0 (n_eff_5h a_E B_w0 B_ext) < sin_th0"
    and "0 < cos_theta_eff_5h sin_th0 (n_eff_5h a_E B_w0 B_ext)
         \<and> cos_theta_eff_5h sin_th0 (n_eff_5h a_E B_w0 B_ext) < 1"
    and "(sin_theta_eff_5h sin_th0 (n_eff_5h a_E B_w0 B_ext)) ^ 2
         + (cos_theta_eff_5h sin_th0 (n_eff_5h a_E B_w0 B_ext)) ^ 2 = 1"
proof -
  let ?kap = "kapitza_divider (B_w0 ^ 2) (B_ext ^ 2)"
  let ?R = "1 + a_E ^ 2 + ?kap"
  let ?n = "n_eff_5h a_E B_w0 B_ext"
  let ?s = "sin_theta_eff_5h sin_th0 ?n"
  let ?c = "cos_theta_eff_5h sin_th0 ?n"

  have h1_pos: "(0 :: real) < 1" by simp
  have h1_nn: "(0 :: real) \<le> 1" by simp
  have ha2_nn: "0 \<le> a_E ^ 2" by simp
  have hw2_pos: "0 < B_w0 ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF hw0 hw0])
  have he2_nn: "0 \<le> B_ext ^ 2" by simp
  have hden_pos: "0 < B_w0 ^ 2 + B_ext ^ 2" using hw2_pos he2_nn by linarith
  have hkap_nn: "0 \<le> ?kap"
    unfolding kapitza_divider_def by (rule divide_nonneg_pos[OF he2_nn hden_pos])
  have hR_ge1: "1 \<le> ?R" using ha2_nn hkap_nn by linarith
  have hR_nn: "0 \<le> ?R" using hR_ge1 by linarith

  have h_kap0: "kapitza_divider (B_w0 ^ 2) (0 ^ 2) = 0"
    unfolding kapitza_divider_def by simp
  have hR0_nn: "0 \<le> 1 + a_E ^ 2" using ha2_nn by linarith
  have h_arg0: "1 + a_E ^ 2 + kapitza_divider (B_w0 ^ 2) (0 ^ 2) = 1 + a_E ^ 2"
    unfolding h_kap0 by simp
  have h_sq0: "(sqrt (1 + a_E ^ 2)) ^ 2 = 1 + a_E ^ 2"
    using hR0_nn by simp
  have h_grr1: "helix_g_rr a_E 1 = 1 + a_E ^ 2"
    unfolding helix_g_rr_def by simp
  show "(n_eff_5h a_E B_w0 0) ^ 2 = helix_g_rr a_E 1"
    unfolding n_eff_5h_def h_arg0 h_sq0 h_grr1 ..

  have hn_00: "n_eff_5h 0 B_w0 0 = 1"
    unfolding n_eff_5h_def h_kap0 by simp
  have hs_00: "sin_theta_eff_5h sin_th0 (n_eff_5h 0 B_w0 0) = sin_th0"
    unfolding hn_00 sin_theta_eff_5h_def by simp
  show "n_eff_5h 0 B_w0 0 = 1 \<and> sin_theta_eff_5h sin_th0 (n_eff_5h 0 B_w0 0) = sin_th0"
    by (rule conjI[OF hn_00 hs_00])

  have hn_nn: "0 \<le> ?n"
    unfolding n_eff_5h_def using hR_nn by simp
  have hn_sq: "?n * ?n = ?R"
    unfolding n_eff_5h_def using hR_nn by simp

  show hn_ge1: "1 \<le> ?n"
  proof (rule ccontr)
    assume "\<not> 1 \<le> ?n"
    then have hn_lt1: "?n < 1" by linarith
    have "?n * ?n < 1 * 1"
      by (rule mult_strict_mono[OF hn_lt1 hn_lt1 h1_pos hn_nn])
    then show False
      unfolding hn_sq using hR_ge1 by linarith
  qed
  have hn_pos: "0 < ?n" using hn_ge1 by linarith

  show h_act_gt1: "a_E \<noteq> 0 \<or> B_ext \<noteq> 0 \<Longrightarrow> 1 < ?n"
  proof -
    assume hact: "a_E \<noteq> 0 \<or> B_ext \<noteq> 0"
    have hR_gt1: "1 < ?R"
    proof (rule disjE[OF hact])
      assume "a_E \<noteq> 0"
      then have "0 < a_E ^ 2" by simp
      then show "1 < ?R" using hkap_nn by linarith
    next
      assume "B_ext \<noteq> 0"
      then have he2_pos: "0 < B_ext ^ 2" by simp
      have "0 < ?kap"
        unfolding kapitza_divider_def by (rule divide_pos_pos[OF he2_pos hden_pos])
      then show "1 < ?R" using ha2_nn by linarith
    qed
    show "1 < ?n"
    proof (rule ccontr)
      assume "\<not> 1 < ?n"
      then have hn_le1: "?n \<le> 1" by linarith
      have "?n * ?n \<le> 1 * 1"
        by (rule mult_mono[OF hn_le1 hn_le1 h1_nn hn_nn])
      then show False
        unfolding hn_sq using hR_gt1 by linarith
    qed
  qed

  have hs_pos: "0 < ?s"
    unfolding sin_theta_eff_5h_def by (rule divide_pos_pos[OF hth_lo hn_pos])
  have hs_nn: "0 \<le> ?s" using hs_pos by linarith

  show "a_E \<noteq> 0 \<or> B_ext \<noteq> 0 \<Longrightarrow> 0 < ?s \<and> ?s < sin_th0"
  proof -
    assume hact: "a_E \<noteq> 0 \<or> B_ext \<noteq> 0"
    have hn_gt1: "1 < ?n" by (rule h_act_gt1[OF hact])
    have h_cross: "sin_th0 * 1 < sin_th0 * ?n"
      by (rule mult_strict_left_mono[OF hn_gt1 hth_lo])
    have hs_lt_raw: "sin_th0 / ?n < sin_th0 / 1"
      by (rule div_lt_div_from_cross_5h[OF hn_pos h1_pos h_cross])
    have hs_lt: "?s < sin_th0"
      unfolding sin_theta_eff_5h_def using hs_lt_raw by simp
    show "0 < ?s \<and> ?s < sin_th0"
      by (rule conjI[OF hs_pos hs_lt])
  qed

  have hs_cross1: "sin_th0 * 1 < 1 * ?n"
    using hth_hi hn_ge1 by linarith
  have hs_lt1_raw: "sin_th0 / ?n < 1 / 1"
    by (rule div_lt_div_from_cross_5h[OF hn_pos h1_pos hs_cross1])
  have hs_lt1: "?s < 1"
    unfolding sin_theta_eff_5h_def using hs_lt1_raw by simp

  have hs2_pos: "0 < ?s ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF hs_pos hs_pos])
  have hs2_lt1_raw: "?s * ?s < 1 * 1"
    by (rule mult_strict_mono[OF hs_lt1 hs_lt1 h1_pos hs_nn])
  have hs2_lt1: "?s ^ 2 < 1"
    using hs2_lt1_raw unfolding power2_eq_square[symmetric] by simp

  have h_om_s2_pos: "0 < 1 - ?s ^ 2" using hs2_lt1 by linarith
  have h_om_s2_nn: "0 \<le> 1 - ?s ^ 2" using h_om_s2_pos by linarith
  have h_om_s2_lt1: "1 - ?s ^ 2 < 1" using hs2_pos by linarith

  have hc_pos: "0 < ?c"
    unfolding cos_theta_eff_5h_def using h_om_s2_pos by simp
  have hc_nn: "0 \<le> ?c" using hc_pos by linarith
  have hc_sq_mul: "?c * ?c = 1 - ?s ^ 2"
    unfolding cos_theta_eff_5h_def using h_om_s2_nn by simp
  have hc2_eq: "?c ^ 2 = ?c * ?c"
    by (rule power2_eq_square)
  have hc_sq: "?c ^ 2 = 1 - ?s ^ 2"
    unfolding hc2_eq by (rule hc_sq_mul)

  have hc_lt1: "?c < 1"
  proof (rule ccontr)
    assume "\<not> ?c < 1"
    then have hc_ge1: "1 \<le> ?c" by linarith
    have "1 * 1 \<le> ?c * ?c"
      by (rule mult_mono[OF hc_ge1 hc_ge1 hc_nn h1_nn])
    then show False
      unfolding hc_sq_mul using h_om_s2_lt1 by linarith
  qed

  show "0 < ?c \<and> ?c < 1"
    by (rule conjI[OF hc_pos hc_lt1])
  show "?s ^ 2 + ?c ^ 2 = 1"
    unfolding hc_sq by linarith
qed

(* --- 3. Schraege Tinkham-TE/TM-Spreizung am Sensorfilm (Panel 2) --- *)

lemma inv_one_plus_sq_strict_antimono_5h:
  fixes x y :: real
  assumes hx: "0 < x"
    and hxy: "x < y"
  shows "0 < 1 / ((1 + y) ^ 2)"
    and "1 / ((1 + y) ^ 2) < 1 / ((1 + x) ^ 2)"
    and "1 / ((1 + x) ^ 2) < 1"
proof -
  have h1_pos: "(0 :: real) < 1" by simp
  have h1_nn: "(0 :: real) \<le> 1" by simp
  have h1x_pos: "0 < 1 + x" using hx by linarith
  have h1x_nn: "0 \<le> 1 + x" using h1x_pos by linarith
  have h1y_pos: "0 < 1 + y" using hx hxy by linarith
  have h1xy: "1 + x < 1 + y" using hxy by linarith

  have h1x_sq_pos: "0 < (1 + x) ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF h1x_pos h1x_pos])
  have h1y_sq_pos: "0 < (1 + y) ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF h1y_pos h1y_pos])

  show "0 < 1 / ((1 + y) ^ 2)"
    by (rule divide_pos_pos[OF h1_pos h1y_sq_pos])

  have h_sq_lt_raw: "(1 + x) * (1 + x) < (1 + y) * (1 + y)"
    by (rule mult_strict_mono[OF h1xy h1xy h1y_pos h1x_nn])
  have h_sq_lt: "1 * ((1 + x) ^ 2) < 1 * ((1 + y) ^ 2)"
    using h_sq_lt_raw unfolding power2_eq_square[symmetric] by linarith
  show "1 / ((1 + y) ^ 2) < 1 / ((1 + x) ^ 2)"
    by (rule div_lt_div_from_cross_5h[OF h1y_sq_pos h1x_sq_pos h_sq_lt])

  have h1_lt_1x: "1 < 1 + x" using hx by linarith
  have h_gt1_raw: "1 * 1 < (1 + x) * (1 + x)"
    by (rule mult_strict_mono[OF h1_lt_1x h1_lt_1x h1x_pos h1_nn])
  have h_gt1_cross: "1 * 1 < 1 * ((1 + x) ^ 2)"
    using h_gt1_raw unfolding power2_eq_square[symmetric] by linarith
  have h_lt1_div: "1 / ((1 + x) ^ 2) < 1 / 1"
    by (rule div_lt_div_from_cross_5h[OF h1x_sq_pos h1_pos h_gt1_cross])
  show "1 / ((1 + x) ^ 2) < 1"
    using h_lt1_div by simp
qed

definition tinkham_TE_5h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "tinkham_TE_5h alpha_qed G_0 G_sq cos_th =
     tinkham_G0_trans alpha_qed G_0 (G_sq / cos_th)"

definition tinkham_TM_5h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "tinkham_TM_5h alpha_qed G_0 G_sq cos_th =
     tinkham_G0_trans alpha_qed G_0 (G_sq * cos_th)"

definition tinkham_chiral45_5h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "tinkham_chiral45_5h alpha_qed G_0 G_sq cos_th =
     convex_interface_mix (1 / 2)
       (tinkham_TE_5h alpha_qed G_0 G_sq cos_th)
       (tinkham_TM_5h alpha_qed G_0 G_sq cos_th)"

lemma tinkham_te_tm_oblique_splitting_5h:
  fixes alpha_qed G_0 G_sq cos_th :: real
  assumes hal: "0 < alpha_qed"
    and hg0: "0 < G_0"
    and hgsq: "0 < G_sq"
    and hcos_lo: "0 < cos_th"
    and hcos_hi: "cos_th < 1"
  shows "tinkham_TE_5h alpha_qed G_0 G_sq 1 = tinkham_G0_trans alpha_qed G_0 G_sq"
    and "tinkham_TM_5h alpha_qed G_0 G_sq 1 = tinkham_G0_trans alpha_qed G_0 G_sq"
    and "tinkham_chiral45_5h alpha_qed G_0 G_sq 1 = tinkham_G0_trans alpha_qed G_0 G_sq"
    and "0 < tinkham_TE_5h alpha_qed G_0 G_sq cos_th"
    and "tinkham_TE_5h alpha_qed G_0 G_sq cos_th < tinkham_G0_trans alpha_qed G_0 G_sq"
    and "tinkham_G0_trans alpha_qed G_0 G_sq < tinkham_TM_5h alpha_qed G_0 G_sq cos_th"
    and "tinkham_TM_5h alpha_qed G_0 G_sq cos_th < 1"
    and "tinkham_TE_5h alpha_qed G_0 G_sq cos_th
         \<le> tinkham_chiral45_5h alpha_qed G_0 G_sq cos_th"
    and "tinkham_chiral45_5h alpha_qed G_0 G_sq cos_th
         \<le> tinkham_TM_5h alpha_qed G_0 G_sq cos_th"
proof -
  let ?T0 = "tinkham_G0_trans alpha_qed G_0 G_sq"
  let ?TTE = "tinkham_TE_5h alpha_qed G_0 G_sq cos_th"
  let ?TTM = "tinkham_TM_5h alpha_qed G_0 G_sq cos_th"
  let ?u_tm = "(2 * alpha_qed * (G_sq * cos_th)) / G_0"
  let ?u_0  = "(2 * alpha_qed * G_sq) / G_0"
  let ?u_te = "(2 * alpha_qed * (G_sq / cos_th)) / G_0"

  have hcov0: "(0 :: real) \<le> 1 / 2" by simp
  have hcov1: "(1 / 2 :: real) \<le> 1" by simp

  show h_te1: "tinkham_TE_5h alpha_qed G_0 G_sq 1 = ?T0"
    unfolding tinkham_TE_5h_def by simp
  show h_tm1: "tinkham_TM_5h alpha_qed G_0 G_sq 1 = ?T0"
    unfolding tinkham_TM_5h_def by simp

  have h_t0_le: "?T0 \<le> ?T0" by simp
  have h_ch1_lo: "?T0 \<le> convex_interface_mix (1 / 2) ?T0 ?T0"
    by (rule convex_interface_bounds(1)[OF hcov0 hcov1 h_t0_le])
  have h_ch1_hi: "convex_interface_mix (1 / 2) ?T0 ?T0 \<le> ?T0"
    by (rule convex_interface_bounds(2)[OF hcov0 hcov1 h_t0_le])
  show "tinkham_chiral45_5h alpha_qed G_0 G_sq 1 = ?T0"
    unfolding tinkham_chiral45_5h_def h_te1 h_tm1
    using h_ch1_lo h_ch1_hi by linarith

  have tk_norm:
    "\<And>g. tinkham_G0_trans alpha_qed G_0 g
         = 1 / ((1 + (2 * alpha_qed * g) / G_0) ^ 2)"
    unfolding tinkham_G0_trans_def
    by (simp add: times_divide_eq_right times_divide_eq_left algebra_simps)

  have h1_pos: "(0 :: real) < 1" by simp
  have h2_pos: "(0 :: real) < 2" by simp
  have h2al_pos: "0 < 2 * alpha_qed"
    by (rule mult_pos_pos[OF h2_pos hal])

  have h_gtm_pos: "0 < G_sq * cos_th"
    by (rule mult_pos_pos[OF hgsq hcos_lo])
  have h_gtm_lt: "G_sq * cos_th < G_sq * 1"
    by (rule mult_strict_left_mono[OF hcos_hi hgsq])
  have h_gtm_lt_g0: "G_sq * cos_th < G_sq"
    using h_gtm_lt by simp

  have h_gte_gt_raw: "G_sq / 1 < G_sq / cos_th"
    by (rule div_lt_div_from_cross_5h[OF h1_pos hcos_lo h_gtm_lt])
  have h_g0_lt_gte: "G_sq < G_sq / cos_th"
    using h_gte_gt_raw by simp

  have h_num_tm_pos: "0 < 2 * alpha_qed * (G_sq * cos_th)"
    by (rule mult_pos_pos[OF h2al_pos h_gtm_pos])
  have h_utm_pos: "0 < ?u_tm"
    by (rule divide_pos_pos[OF h_num_tm_pos hg0])

  have h_num_tm_0: "2 * alpha_qed * (G_sq * cos_th) < 2 * alpha_qed * G_sq"
    by (rule mult_strict_left_mono[OF h_gtm_lt_g0 h2al_pos])
  have h_utm_u0: "?u_tm < ?u_0"
    by (rule divide_strict_right_mono[OF h_num_tm_0 hg0])
  have h_u0_pos: "0 < ?u_0"
    using h_utm_pos h_utm_u0 by linarith

  have h_num_0_te: "2 * alpha_qed * G_sq < 2 * alpha_qed * (G_sq / cos_th)"
    by (rule mult_strict_left_mono[OF h_g0_lt_gte h2al_pos])
  have h_u0_ute: "?u_0 < ?u_te"
    by (rule divide_strict_right_mono[OF h_num_0_te hg0])

  show "0 < ?TTE"
    unfolding tinkham_TE_5h_def tk_norm
    by (rule inv_one_plus_sq_strict_antimono_5h(1)[OF h_u0_pos h_u0_ute])
  show h_te_lt_0: "?TTE < ?T0"
    unfolding tinkham_TE_5h_def tk_norm
    by (rule inv_one_plus_sq_strict_antimono_5h(2)[OF h_u0_pos h_u0_ute])
  show h_0_lt_tm: "?T0 < ?TTM"
    unfolding tinkham_TM_5h_def tk_norm
    by (rule inv_one_plus_sq_strict_antimono_5h(2)[OF h_utm_pos h_utm_u0])
  show "?TTM < 1"
    unfolding tinkham_TM_5h_def tk_norm
    by (rule inv_one_plus_sq_strict_antimono_5h(3)[OF h_utm_pos h_utm_u0])

  have h_te_le_tm: "?TTE \<le> ?TTM"
    using h_te_lt_0 h_0_lt_tm by linarith
  show "?TTE \<le> tinkham_chiral45_5h alpha_qed G_0 G_sq cos_th"
    unfolding tinkham_chiral45_5h_def
    by (rule convex_interface_bounds(1)[OF hcov0 hcov1 h_te_le_tm])
  show "tinkham_chiral45_5h alpha_qed G_0 G_sq cos_th \<le> ?TTM"
    unfolding tinkham_chiral45_5h_def
    by (rule convex_interface_bounds(2)[OF hcov0 hcov1 h_te_le_tm])
qed

(* --- 4. Schelkunoff-Wellenimpedanz Z_w(E/B, eta_airy) & 50-T-Schranke (Panel 1) --- *)

definition z_eb_disk_5h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "z_eb_disk_5h mu_0 E_abs B_disk = mu_0 * (E_abs / B_disk)"

definition z_wave_TE_5h :: "real \<Rightarrow> real \<Rightarrow> real" where
  "z_wave_TE_5h Z_base cos_th = Z_base / cos_th"

definition z_wave_TM_5h :: "real \<Rightarrow> real \<Rightarrow> real" where
  "z_wave_TM_5h Z_base cos_th = Z_base * cos_th"

lemma schelkunoff_eb_impedance_bounds_5h:
  fixes mu_0 c_light E_abs eta_airy B_disk cos_th :: real
  assumes hmu: "0 < mu_0"
    and hc: "0 < c_light"
    and hE: "0 < E_abs"
    and heta_lo: "0 < eta_airy"
    and heta_hi: "eta_airy < 1"
    and hB: "0 < B_disk"
    and hB_lowZ: "mu_0 * E_abs < B_disk"
    and hcos_lo: "0 < cos_th"
    and hcos_hi: "cos_th < 1"
  defines "Z_0 \<equiv> mu_0 * c_light"
  shows "(z_wave_TE_5h Z_0 cos_th) * (z_wave_TM_5h Z_0 cos_th) = Z_0 ^ 2"
    and "0 < z_wave_TM_5h Z_0 cos_th \<and> z_wave_TM_5h Z_0 cos_th < Z_0"
    and "Z_0 < z_wave_TE_5h Z_0 cos_th"
    and "z_eb_disk_5h mu_0 E_abs (E_abs / c_light) = Z_0"
    and "z_eb_disk_5h mu_0 E_abs ((E_abs / c_light) * eta_airy) = Z_0 / eta_airy"
    and "Z_0 < z_eb_disk_5h mu_0 E_abs ((E_abs / c_light) * eta_airy)"
    and "0 < z_eb_disk_5h mu_0 E_abs B_disk \<and> z_eb_disk_5h mu_0 E_abs B_disk < 1"
proof -
  have h1_pos: "(0 :: real) < 1" by simp
  have h1_neq: "(1 :: real) \<noteq> 0" by simp
  have hZ0_pos: "0 < Z_0"
    unfolding Z_0_def by (rule mult_pos_pos[OF hmu hc])
  have hcos_neq: "cos_th \<noteq> 0" using hcos_lo by linarith
  have hc_neq: "c_light \<noteq> 0" using hc by linarith
  have heta_neq: "eta_airy \<noteq> 0" using heta_lo by linarith

  have h_te_mul_cos: "(Z_0 / cos_th) * cos_th = Z_0"
  proof -
    have "(Z_0 / cos_th) * cos_th = (Z_0 * cos_th) / cos_th"
      by (rule times_divide_eq_left)
    also have "... = Z_0"
      by (rule nonzero_mult_div_cancel_right[OF hcos_neq])
    finally show ?thesis .
  qed

  show "(z_wave_TE_5h Z_0 cos_th) * (z_wave_TM_5h Z_0 cos_th) = Z_0 ^ 2"
  proof -
    have "(z_wave_TE_5h Z_0 cos_th) * (z_wave_TM_5h Z_0 cos_th)
          = ((Z_0 / cos_th) * cos_th) * Z_0"
      unfolding z_wave_TE_5h_def z_wave_TM_5h_def by (simp add: algebra_simps)
    also have "... = Z_0 * Z_0"
      unfolding h_te_mul_cos ..
    also have "... = Z_0 ^ 2"
      unfolding power2_eq_square ..
    finally show ?thesis .
  qed

  have h_tm_pos: "0 < z_wave_TM_5h Z_0 cos_th"
    unfolding z_wave_TM_5h_def by (rule mult_pos_pos[OF hZ0_pos hcos_lo])
  have h_tm_lt_raw: "Z_0 * cos_th < Z_0 * 1"
    by (rule mult_strict_left_mono[OF hcos_hi hZ0_pos])
  have h_tm_lt: "z_wave_TM_5h Z_0 cos_th < Z_0"
    unfolding z_wave_TM_5h_def using h_tm_lt_raw by simp
  show "0 < z_wave_TM_5h Z_0 cos_th \<and> z_wave_TM_5h Z_0 cos_th < Z_0"
    by (rule conjI[OF h_tm_pos h_tm_lt])

  have h_te_gt_raw: "Z_0 / 1 < Z_0 / cos_th"
    by (rule div_lt_div_from_cross_5h[OF h1_pos hcos_lo h_tm_lt_raw])
  show "Z_0 < z_wave_TE_5h Z_0 cos_th"
    unfolding z_wave_TE_5h_def using h_te_gt_raw by simp

  have hBw_pos: "0 < E_abs / c_light"
    by (rule divide_pos_pos[OF hE hc])
  have hBw_neq: "E_abs / c_light \<noteq> 0" using hBw_pos by linarith
  have h_ec_id: "(E_abs / c_light) * c_light = E_abs"
  proof -
    have "(E_abs / c_light) * c_light = (E_abs * c_light) / c_light"
      by (rule times_divide_eq_left)
    also have "... = E_abs"
      by (rule nonzero_mult_div_cancel_right[OF hc_neq])
    finally show ?thesis .
  qed

  have h_z0_cross: "(mu_0 * E_abs) * 1 = Z_0 * (E_abs / c_light)"
  proof -
    have "Z_0 * (E_abs / c_light) = mu_0 * ((E_abs / c_light) * c_light)"
      unfolding Z_0_def by (simp add: algebra_simps)
    also have "... = (mu_0 * E_abs) * 1"
      unfolding h_ec_id by simp
    finally show ?thesis by (rule sym)
  qed
  have zeb_norm: "\<And>B. z_eb_disk_5h mu_0 E_abs B = (mu_0 * E_abs) / B"
    unfolding z_eb_disk_5h_def by (rule times_divide_eq_right)

  have h_z0_div: "(mu_0 * E_abs) / (E_abs / c_light) = Z_0 / 1"
    by (rule div_eq_div_from_cross_5h[OF hBw_neq h1_neq h_z0_cross])
  show "z_eb_disk_5h mu_0 E_abs (E_abs / c_light) = Z_0"
    unfolding zeb_norm using h_z0_div by simp

  have hBw_eta_pos: "0 < (E_abs / c_light) * eta_airy"
    by (rule mult_pos_pos[OF hBw_pos heta_lo])
  have hBw_eta_neq: "(E_abs / c_light) * eta_airy \<noteq> 0"
    using hBw_eta_pos by linarith
  have h_airy_cross:
    "(mu_0 * E_abs) * eta_airy = Z_0 * ((E_abs / c_light) * eta_airy)"
  proof -
    have "Z_0 * ((E_abs / c_light) * eta_airy) = (Z_0 * (E_abs / c_light)) * eta_airy"
      by (simp add: mult.assoc)
    also have "... = ((mu_0 * E_abs) * 1) * eta_airy"
      unfolding h_z0_cross[symmetric] ..
    also have "... = (mu_0 * E_abs) * eta_airy"
      by simp
    finally show ?thesis by (rule sym)
  qed
  have h_airy_div:
    "(mu_0 * E_abs) / ((E_abs / c_light) * eta_airy) = Z_0 / eta_airy"
    by (rule div_eq_div_from_cross_5h[OF hBw_eta_neq heta_neq h_airy_cross])
  show h_zeb_airy:
    "z_eb_disk_5h mu_0 E_abs ((E_abs / c_light) * eta_airy) = Z_0 / eta_airy"
    unfolding zeb_norm by (rule h_airy_div)

  have h_z0_eta_lt: "Z_0 * eta_airy < Z_0 * 1"
    by (rule mult_strict_left_mono[OF heta_hi hZ0_pos])
  have h_z0_div_lt: "Z_0 / 1 < Z_0 / eta_airy"
    by (rule div_lt_div_from_cross_5h[OF h1_pos heta_lo h_z0_eta_lt])
  show "Z_0 < z_eb_disk_5h mu_0 E_abs ((E_abs / c_light) * eta_airy)"
    unfolding h_zeb_airy using h_z0_div_lt by simp

  have hmuE_pos: "0 < mu_0 * E_abs"
    by (rule mult_pos_pos[OF hmu hE])
  have h_zeb_pos: "0 < z_eb_disk_5h mu_0 E_abs B_disk"
    unfolding zeb_norm by (rule divide_pos_pos[OF hmuE_pos hB])
  have h_low_cross: "(mu_0 * E_abs) * 1 < 1 * B_disk"
    using hB_lowZ by linarith
  have h_low_div: "(mu_0 * E_abs) / B_disk < 1 / 1"
    by (rule div_lt_div_from_cross_5h[OF hB h1_pos h_low_cross])
  have h_zeb_lt1: "z_eb_disk_5h mu_0 E_abs B_disk < 1"
    unfolding zeb_norm using h_low_div by simp
  show "0 < z_eb_disk_5h mu_0 E_abs B_disk \<and> z_eb_disk_5h mu_0 E_abs B_disk < 1"
    by (rule conjI[OF h_zeb_pos h_zeb_lt1])
qed

(* --- 5. WKB-Airy-Aperturausbeute (Panel 3) & 50-T-Boxcar-9-Plateauwaechter --- *)

definition wkb_airy_yield_5h :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "wkb_airy_yield_5h kappa d_ci eta_airy =
     wkb_bilayer_isolation kappa d_ci * eta_airy"

lemma wkb_airy_aperture_yield_5h:
  fixes kappa d_ci1 d_ci2 eta_starr eta_5h :: real
  assumes hk: "0 < kappa"
    and hd1: "0 < d_ci1"
    and hd_lt: "d_ci1 < d_ci2"
    and he_pos: "0 < eta_starr"
    and he_lt: "eta_starr < eta_5h"
    and he_le1: "eta_5h \<le> 1"
  shows "0 < wkb_airy_yield_5h kappa d_ci1 eta_starr"
    and "wkb_airy_yield_5h kappa d_ci1 eta_starr
         < wkb_airy_yield_5h kappa d_ci1 eta_5h"
    and "wkb_airy_yield_5h kappa d_ci1 eta_5h
         < wkb_airy_yield_5h kappa d_ci2 eta_5h"
    and "wkb_airy_yield_5h kappa d_ci2 eta_5h < 1"
proof -
  let ?iso1 = "wkb_bilayer_isolation kappa d_ci1"
  let ?iso2 = "wkb_bilayer_isolation kappa d_ci2"
  have hdum1: "(0 :: real) < 1" by simp
  have hdum12: "(1 :: real) < 2" by simp

  have h_iso1_pos: "0 < ?iso1"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(5)[OF
          hk hd1 hd_lt hdum1 hdum1 hdum1 hdum12 hdum1 hdum1])
  have h_iso_lt: "?iso1 < ?iso2"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(6)[OF
          hk hd1 hd_lt hdum1 hdum1 hdum1 hdum12 hdum1 hdum1])
  have h_iso2_lt1: "?iso2 < 1"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(7)[OF
          hk hd1 hd_lt hdum1 hdum1 hdum1 hdum12 hdum1 hdum1])

  have he5_pos: "0 < eta_5h" using he_pos he_lt by linarith
  have h_iso2_nn: "0 \<le> ?iso2" using h_iso1_pos h_iso_lt by linarith

  show "0 < wkb_airy_yield_5h kappa d_ci1 eta_starr"
    unfolding wkb_airy_yield_5h_def
    by (rule mult_pos_pos[OF h_iso1_pos he_pos])
  show "wkb_airy_yield_5h kappa d_ci1 eta_starr
        < wkb_airy_yield_5h kappa d_ci1 eta_5h"
    unfolding wkb_airy_yield_5h_def
    by (rule mult_strict_left_mono[OF he_lt h_iso1_pos])
  show "wkb_airy_yield_5h kappa d_ci1 eta_5h
        < wkb_airy_yield_5h kappa d_ci2 eta_5h"
    unfolding wkb_airy_yield_5h_def
    by (rule mult_strict_right_mono[OF h_iso_lt he5_pos])

  have h_le_iso2: "?iso2 * eta_5h \<le> ?iso2 * 1"
    by (rule mult_left_mono[OF he_le1 h_iso2_nn])
  show "wkb_airy_yield_5h kappa d_ci2 eta_5h < 1"
    unfolding wkb_airy_yield_5h_def using h_le_iso2 h_iso2_lt1 by linarith
qed

definition hat_pulse_5h :: "nat \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real" where
  "hat_pulse_5h N1 N2 B_cap i = (if N1 \<le> i \<and> i \<le> N2 then B_cap else 0)"

definition boxcar9_5h :: "(nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "boxcar9_5h s i =
     (s (i - 4) + s (i - 3) + s (i - 2) + s (i - 1) + s i
      + s (i + 1) + s (i + 2) + s (i + 3) + s (i + 4)) / 9"

definition masked_boxcar9_5h :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "masked_boxcar9_5h N1 N2 s i =
     (if N1 \<le> i \<and> i \<le> N2 then boxcar9_5h s i else 0)"

lemma boxcar9_50t_plateau_and_dark_leak_5h:
  fixes N1 N2 i :: nat
    and B_cap :: real
  assumes h4: "4 \<le> N1"
    and hspan: "N1 + 8 \<le> N2"
    and hB: "0 < B_cap"
  shows "hat_pulse_5h N1 N2 B_cap (N1 - 4) = 0"
    and "boxcar9_5h (hat_pulse_5h N1 N2 B_cap) (N1 - 4) = B_cap / 9"
    and "0 < boxcar9_5h (hat_pulse_5h N1 N2 B_cap) (N1 - 4)"
    and "masked_boxcar9_5h N1 N2 (hat_pulse_5h N1 N2 B_cap) (N1 - 4) = 0"
    and "\<lbrakk>N1 + 4 \<le> i; i + 4 \<le> N2\<rbrakk>
         \<Longrightarrow> boxcar9_5h (hat_pulse_5h N1 N2 B_cap) i = B_cap"
    and "boxcar9_5h (hat_pulse_5h N1 N2 B_cap) (N2 + 4) = B_cap / 9"
    and "masked_boxcar9_5h N1 N2 (hat_pulse_5h N1 N2 B_cap) (N2 + 4) = 0"
proof -
  let ?h = "hat_pulse_5h N1 N2 B_cap"

  have pre_c4: "\<not> (N1 \<le> N1 - 4 \<and> N1 - 4 \<le> N2)" using h4 by linarith
  show "?h (N1 - 4) = 0"
    unfolding hat_pulse_5h_def by (rule if_not_P[OF pre_c4])
  show "masked_boxcar9_5h N1 N2 ?h (N1 - 4) = 0"
    unfolding masked_boxcar9_5h_def by (rule if_not_P[OF pre_c4])

  have a0: "\<not> (N1 \<le> (N1 - 4) - 4 \<and> (N1 - 4) - 4 \<le> N2)" using h4 by linarith
  have a1: "\<not> (N1 \<le> (N1 - 4) - 3 \<and> (N1 - 4) - 3 \<le> N2)" using h4 by linarith
  have a2: "\<not> (N1 \<le> (N1 - 4) - 2 \<and> (N1 - 4) - 2 \<le> N2)" using h4 by linarith
  have a3: "\<not> (N1 \<le> (N1 - 4) - 1 \<and> (N1 - 4) - 1 \<le> N2)" using h4 by linarith
  have a5: "\<not> (N1 \<le> (N1 - 4) + 1 \<and> (N1 - 4) + 1 \<le> N2)" using h4 by linarith
  have a6: "\<not> (N1 \<le> (N1 - 4) + 2 \<and> (N1 - 4) + 2 \<le> N2)" using h4 by linarith
  have a7: "\<not> (N1 \<le> (N1 - 4) + 3 \<and> (N1 - 4) + 3 \<le> N2)" using h4 by linarith
  have a8: "N1 \<le> (N1 - 4) + 4 \<and> (N1 - 4) + 4 \<le> N2" using h4 hspan by linarith

  have r0: "?h ((N1 - 4) - 4) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a0])
  have r1: "?h ((N1 - 4) - 3) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a1])
  have r2: "?h ((N1 - 4) - 2) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a2])
  have r3: "?h ((N1 - 4) - 1) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a3])
  have r4: "?h (N1 - 4) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF pre_c4])
  have r5: "?h ((N1 - 4) + 1) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a5])
  have r6: "?h ((N1 - 4) + 2) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a6])
  have r7: "?h ((N1 - 4) + 3) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF a7])
  have r8: "?h ((N1 - 4) + 4) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF a8])

  show h_pre_leak: "boxcar9_5h ?h (N1 - 4) = B_cap / 9"
    unfolding boxcar9_5h_def r0 r1 r2 r3 r4 r5 r6 r7 r8 by simp
  show "0 < boxcar9_5h ?h (N1 - 4)"
    unfolding h_pre_leak using hB by simp

  show "\<lbrakk>N1 + 4 \<le> i; i + 4 \<le> N2\<rbrakk> \<Longrightarrow> boxcar9_5h ?h i = B_cap"
  proof -
    assume hi1: "N1 + 4 \<le> i" and hi2: "i + 4 \<le> N2"
    have p0: "N1 \<le> i - 4 \<and> i - 4 \<le> N2" using hi1 hi2 by linarith
    have p1: "N1 \<le> i - 3 \<and> i - 3 \<le> N2" using hi1 hi2 by linarith
    have p2: "N1 \<le> i - 2 \<and> i - 2 \<le> N2" using hi1 hi2 by linarith
    have p3: "N1 \<le> i - 1 \<and> i - 1 \<le> N2" using hi1 hi2 by linarith
    have p4: "N1 \<le> i \<and> i \<le> N2" using hi1 hi2 by linarith
    have p5: "N1 \<le> i + 1 \<and> i + 1 \<le> N2" using hi1 hi2 by linarith
    have p6: "N1 \<le> i + 2 \<and> i + 2 \<le> N2" using hi1 hi2 by linarith
    have p7: "N1 \<le> i + 3 \<and> i + 3 \<le> N2" using hi1 hi2 by linarith
    have p8: "N1 \<le> i + 4 \<and> i + 4 \<le> N2" using hi1 hi2 by linarith
    have s0: "?h (i - 4) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p0])
    have s1: "?h (i - 3) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p1])
    have s2: "?h (i - 2) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p2])
    have s3: "?h (i - 1) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p3])
    have s4: "?h i = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p4])
    have s5: "?h (i + 1) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p5])
    have s6: "?h (i + 2) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p6])
    have s7: "?h (i + 3) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p7])
    have s8: "?h (i + 4) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF p8])
    have h_sum9:
      "B_cap + B_cap + B_cap + B_cap + B_cap + B_cap + B_cap + B_cap + B_cap = 9 * B_cap"
      by linarith
    show "boxcar9_5h ?h i = B_cap"
      unfolding boxcar9_5h_def s0 s1 s2 s3 s4 s5 s6 s7 s8 h_sum9 by simp
  qed

  have q0: "N1 \<le> (N2 + 4) - 4 \<and> (N2 + 4) - 4 \<le> N2" using hspan by linarith
  have q1: "\<not> (N1 \<le> (N2 + 4) - 3 \<and> (N2 + 4) - 3 \<le> N2)" by linarith
  have q2: "\<not> (N1 \<le> (N2 + 4) - 2 \<and> (N2 + 4) - 2 \<le> N2)" by linarith
  have q3: "\<not> (N1 \<le> (N2 + 4) - 1 \<and> (N2 + 4) - 1 \<le> N2)" by linarith
  have q4: "\<not> (N1 \<le> N2 + 4 \<and> N2 + 4 \<le> N2)" by linarith
  have q5: "\<not> (N1 \<le> (N2 + 4) + 1 \<and> (N2 + 4) + 1 \<le> N2)" by linarith
  have q6: "\<not> (N1 \<le> (N2 + 4) + 2 \<and> (N2 + 4) + 2 \<le> N2)" by linarith
  have q7: "\<not> (N1 \<le> (N2 + 4) + 3 \<and> (N2 + 4) + 3 \<le> N2)" by linarith
  have q8: "\<not> (N1 \<le> (N2 + 4) + 4 \<and> (N2 + 4) + 4 \<le> N2)" by linarith

  have t0: "?h ((N2 + 4) - 4) = B_cap" unfolding hat_pulse_5h_def by (rule if_P[OF q0])
  have t1: "?h ((N2 + 4) - 3) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q1])
  have t2: "?h ((N2 + 4) - 2) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q2])
  have t3: "?h ((N2 + 4) - 1) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q3])
  have t4: "?h (N2 + 4) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q4])
  have t5: "?h ((N2 + 4) + 1) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q5])
  have t6: "?h ((N2 + 4) + 2) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q6])
  have t7: "?h ((N2 + 4) + 3) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q7])
  have t8: "?h ((N2 + 4) + 4) = 0" unfolding hat_pulse_5h_def by (rule if_not_P[OF q8])

  show "boxcar9_5h ?h (N2 + 4) = B_cap / 9"
    unfolding boxcar9_5h_def t0 t1 t2 t3 t4 t5 t6 t7 t8 by simp
  show "masked_boxcar9_5h N1 N2 ?h (N2 + 4) = 0"
    unfolding masked_boxcar9_5h_def by (rule if_not_P[OF q4])
qed

(* --- 6. 4-Punkt-Farkas-Minimax-Zertifikat auf eta_airy(E0) [%] (Panel 8) ---
   21 Amplitudenstuetzstellen E0_k = 10 + 10*k in [10, 210] (u_k = (E0_k - 110)/100
   in [-1, 1]) bei theta_0 = 45 deg, B_ext = 50 mT aus Planck.py:
     c0 = 1877609 / 140250, c1 = - (7379 / 37400), c2 = - (3953 / 2244),
     eps = 6833 / 37400 (~ 0.1827 %).
   Aktive 4-Punkt-Farkas-Alternante:
     j=0 | k= 0 | E0= 10 | u=-1    | ober  | y=6003/500   | y0 = 1 / 17
     j=1 | k= 9 | E0=100 | u=-1/10 | unter | y=13207/1000 | y1 = 5 / 22
     j=2 | k=17 | E0=180 | u=7/10  | ober  | y=12569/1000 | y2 = 15 / 34
     j=3 | k=20 | E0=210 | u=1     | unter | y=5623/500   | y3 = 3 / 11 *)

definition c0_airy_5h :: real where "c0_airy_5h = 1877609 / 140250"
definition c1_airy_5h :: real where "c1_airy_5h = - (7379 / 37400)"
definition c2_airy_5h :: real where "c2_airy_5h = - (3953 / 2244)"
definition eps_airy_5h :: real where "eps_airy_5h = 6833 / 37400"

definition reg_lp_airy_5h :: lp_kalib_register where
  "reg_lp_airy_5h = \<lparr>
     reg_c0  = c0_airy_5h,
     reg_c1  = c1_airy_5h,
     reg_c2  = c2_airy_5h,
     reg_eps = eps_airy_5h \<rparr>"

lemma airy_5h_primal_42rows:
  shows "(6003 / 500) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- 1) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (6003 / 500) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- 1)"
    and "(243 / 20) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (9 / 10)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (243 / 20) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (9 / 10))"
    and "(2471 / 200) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (4 / 5)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (2471 / 200) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (4 / 5))"
    and "(629 / 50) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (7 / 10)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (629 / 50) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (7 / 10))"
    and "(3197 / 250) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (3 / 5)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (3197 / 250) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (3 / 5))"
    and "(3239 / 250) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (1 / 2)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (3239 / 250) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (1 / 2))"
    and "(3269 / 250) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (2 / 5)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (3269 / 250) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (2 / 5))"
    and "(263 / 20) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (3 / 10)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (263 / 20) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (3 / 10))"
    and "(13189 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (1 / 5)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (13189 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (1 / 5))"
    and "(13207 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (1 / 10)) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (13207 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (- (1 / 10))"
    and "(13213 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h 0 \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (13213 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h 0"
    and "(13209 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (1 / 10) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (13209 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (1 / 10)"
    and "(2639 / 200) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (1 / 5) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (2639 / 200) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (1 / 5)"
    and "(13161 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (3 / 10) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (13161 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (3 / 10)"
    and "(13097 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (2 / 5) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (13097 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (2 / 5)"
    and "(12987 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (1 / 2) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (12987 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (1 / 2)"
    and "(1602 / 125) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (3 / 5) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (1602 / 125) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (3 / 5)"
    and "(12569 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (7 / 10) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (12569 / 1000) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (7 / 10)"
    and "(1529 / 125) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (4 / 5) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (1529 / 125) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (4 / 5)"
    and "(5897 / 500) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (9 / 10) \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (5897 / 500) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h (9 / 10)"
    and "(5623 / 500) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h 1 \<le> eps_airy_5h"
    and "- eps_airy_5h \<le> (5623 / 500) - drift_poly c0_airy_5h c1_airy_5h c2_airy_5h 1"
  unfolding drift_poly_def c0_airy_5h_def c1_airy_5h_def
            c2_airy_5h_def eps_airy_5h_def
  by (simp_all add: power2_eq_square)

lemma airy_5h_farkas_optimal:
  fixes c0 c1 c2 eps :: real
  assumes h_k0_ober:   "(6003 / 500) - drift_poly c0 c1 c2 (- 1) \<le> eps"
    and h_k9_unter:  "- eps \<le> (13207 / 1000) - drift_poly c0 c1 c2 (- (1 / 10))"
    and h_k17_ober:  "(12569 / 1000) - drift_poly c0 c1 c2 (7 / 10) \<le> eps"
    and h_k20_unter: "- eps \<le> (5623 / 500) - drift_poly c0 c1 c2 1"
  shows "eps_airy_5h \<le> eps"
proof -
  let ?y0 = "1 / 17 :: real"
  let ?y1 = "5 / 22 :: real"
  let ?y2 = "15 / 34 :: real"
  let ?y3 = "3 / 11 :: real"

  have f0: "0 \<le> lp_row_slack 1 (- 1) ((- 1) ^ 2) (6003 / 500) c0 c1 c2 eps"
    using h_k0_ober unfolding dark_upper_slack_iff[symmetric] .
  have f1: "0 \<le> lp_row_slack (- 1) (- (- (1 / 10))) (- ((- (1 / 10)) ^ 2)) (- (13207 / 1000)) c0 c1 c2 eps"
    using h_k9_unter unfolding dark_lower_slack_iff[symmetric] .
  have f2: "0 \<le> lp_row_slack 1 (7 / 10) ((7 / 10) ^ 2) (12569 / 1000) c0 c1 c2 eps"
    using h_k17_ober unfolding dark_upper_slack_iff[symmetric] .
  have f3: "0 \<le> lp_row_slack (- 1) (- 1) (- (1 ^ 2)) (- (5623 / 500)) c0 c1 c2 eps"
    using h_k20_unter unfolding dark_lower_slack_iff[symmetric] .

  have hy0: "0 \<le> ?y0" by simp
  have hy1: "0 \<le> ?y1" by simp
  have hy2: "0 \<le> ?y2" by simp
  have hy3: "0 \<le> ?y3" by simp

  have hm0: "?y0 * 1 + ?y1 * (- 1) + ?y2 * 1 + ?y3 * (- 1) = 0"
    by simp
  have hm1: "?y0 * (- 1) + ?y1 * (- (- (1 / 10))) + ?y2 * (7 / 10) + ?y3 * (- 1) = 0"
    by simp
  have hm2:
    "?y0 * ((- 1) ^ 2) + ?y1 * (- ((- (1 / 10)) ^ 2))
     + ?y2 * ((7 / 10) ^ 2) + ?y3 * (- (1 ^ 2)) = 0"
    by (simp add: power2_eq_square)
  have hnorm: "?y0 + ?y1 + ?y2 + ?y3 = 1"
    by simp

  have dual_bound:
    "?y0 * (6003 / 500) + ?y1 * (- (13207 / 1000))
     + ?y2 * (12569 / 1000) + ?y3 * (- (5623 / 500)) \<le> eps"
    by (rule farkas_4pt_weak_duality[OF hy0 hy1 hy2 hy3 hm0 hm1 hm2 hnorm f0 f1 f2 f3])
  have rhs_eq:
    "?y0 * (6003 / 500) + ?y1 * (- (13207 / 1000))
     + ?y2 * (12569 / 1000) + ?y3 * (- (5623 / 500)) = eps_airy_5h"
    unfolding eps_airy_5h_def by simp
  show "eps_airy_5h \<le> eps"
    using dual_bound unfolding rhs_eq .
qed

lemma airy_5h_scheitel_bounds:
  shows "13 < c0_airy_5h"
    and "c2_airy_5h < 0"
    and "0 < eps_airy_5h"
    and "eps_airy_5h < 1 / 5"
  unfolding c0_airy_5h_def c2_airy_5h_def eps_airy_5h_def
  by simp_all

(* --- 7. Gekuerztes rationales Uebergabe-Register fuer Vertex_Slot_Planck_Airy_5H --- *)

record planck_airy_5h_register =
  p5h_lp_airy      :: lp_kalib_register
  p5h_a_E_ref      :: real
  p5h_B_w0_T       :: real
  p5h_B_ext_mT_T   :: real
  p5h_B_ext_cap_T  :: real
  p5h_sin_th45_rat :: real
  p5h_cos_eff_rat  :: real
  p5h_mu_0_rat     :: real
  p5h_c_light_rat  :: real
  p5h_E_ref_Vm     :: real
  p5h_eta_starr    :: real
  p5h_eta_50mT     :: real
  p5h_N1_front     :: nat
  p5h_N2_end       :: nat
  p5h_i_mid        :: nat

definition reg_planck_airy_5h_kobalt :: planck_airy_5h_register where
  "reg_planck_airy_5h_kobalt = \<lparr>
     p5h_lp_airy      = reg_lp_airy_5h,
     p5h_a_E_ref      = 9 / 40,
     p5h_B_w0_T       = 3 / 125,
     p5h_B_ext_mT_T   = 1 / 20,
     p5h_B_ext_cap_T  = 50,
     p5h_sin_th45_rat = 707 / 1000,
     p5h_cos_eff_rat  = 17 / 20,
     p5h_mu_0_rat     = 6283 / 5000000000,
     p5h_c_light_rat  = 299792458,
     p5h_E_ref_Vm     = 7220000,
     p5h_eta_starr    = 159 / 5000,
     p5h_eta_50mT     = 1279 / 10000,
     p5h_N1_front     = 47,
     p5h_N2_end       = 1047,
     p5h_i_mid        = 547 \<rparr>"

end
