theory Beth_Qudit_Tomographie_Bridge
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Chiral_Magneto_Suite.Spintronic_Sammeltheorie
    Werte_Uebergabe_Grasp_Dualpol
begin

(* =========================================================================
   FORMALE 2D-GITTER-TOMOGRAPHIE- & BETH-/QUDIT-BRUECKE (SESSION TOOLBAR_TESTS)
   Verbindet Spinmodul.py, Spintronic.py und Beth_Qudit_Tomographie_Gate.py
   ohne Eingriff in das gecachte Basis-Image Chiral_Magneto_Suite.
   Reines 7-Bit-ASCII ohne linarith+ und ohne simp-Bruchumformung.

   BAUSTEIN 1 VON 5:
     1.1 Quadrat-Monotonie & OAM-Betrags-Injektivitaet auf helix_g_phiphi & -c1
     1.2 Bessel-Zentrumsknoten auf Kreis 3 (J_0(0) = 1 vs. J_|ell|(0) = 0)
     1.3 Axicon-Kegelwinkel-Synchronisation (ermittle_effektiven_kegelwinkel_deg)
     1.4 Scheiben-Apertur-Cutoff (|ell| <= 5 voll im Querschnitt vs. |ell| >= 6)
   ========================================================================= *)

(* --- 1.1 Nichtnegative Quadrat-Monotonie & OAM-Betrags-Injektivitaet --- *)

lemma real_div_eq_iff_pos:
  fixes a b c :: real
  assumes hc: "0 < c"
  shows "(a / c = b / c) \<longleftrightarrow> (a = b)"
proof
  assume h_eq: "a / c = b / c"
  have hc_neq: "c \<noteq> 0"
    using hc by linarith
  have c1: "(a / c) * c = a"
    unfolding times_divide_eq_left
    by (rule nonzero_mult_div_cancel_right[OF hc_neq])
  have c2: "(b / c) * c = b"
    unfolding times_divide_eq_left
    by (rule nonzero_mult_div_cancel_right[OF hc_neq])
  have "a = (a / c) * c"
    using c1 by (rule sym)
  also have "... = (b / c) * c"
    unfolding h_eq ..
  also have "... = b"
    by (rule c2)
  finally show "a = b" .
next
  assume "a = b"
  then show "a / c = b / c"
    by simp
qed

lemma nonneg_sq_strict_mono_and_inj:
  fixes x y :: real
  assumes hx: "0 \<le> x"
    and hy: "0 \<le> y"
  shows "(x < y) \<longleftrightarrow> (x ^ 2 < y ^ 2)"
    and "(x = y) \<longleftrightarrow> (x ^ 2 = y ^ 2)"
proof -
  have fwd_strict: "\<And>u v :: real. \<lbrakk>0 \<le> u; u < v\<rbrakk> \<Longrightarrow> u ^ 2 < v ^ 2"
  proof -
    fix u v :: real
    assume hu: "0 \<le> u" and huv: "u < v"
    have hv_pos: "0 < v"
      using hu huv by linarith
    show "u ^ 2 < v ^ 2"
    proof (cases "u = 0")
      case True
      have hv2: "0 < v * v"
        by (rule mult_pos_pos[OF hv_pos hv_pos])
      show ?thesis
        unfolding True power2_eq_square using hv2 by simp
    next
      case False
      have hu_pos: "0 < u"
        using hu False by linarith
      have m1: "u * u < u * v"
        by (rule mult_strict_left_mono[OF huv hu_pos])
      have m2_raw: "v * u < v * v"
        by (rule mult_strict_left_mono[OF huv hv_pos])
      have m2: "u * v < v * v"
        using m2_raw unfolding mult.commute[of v u] .
      show ?thesis
        unfolding power2_eq_square by (rule less_trans[OF m1 m2])
    qed
  qed

  have bwd_strict: "x ^ 2 < y ^ 2 \<Longrightarrow> x < y"
  proof -
    assume hsq: "x ^ 2 < y ^ 2"
    show "x < y"
    proof (rule ccontr)
      assume "\<not> (x < y)"
      then have h_cases: "x = y \<or> y < x"
        by linarith
      show False
      proof (rule disjE[OF h_cases])
        assume "x = y"
        then show False using hsq by simp
      next
        assume hyx: "y < x"
        have "y ^ 2 < x ^ 2"
          by (rule fwd_strict[OF hy hyx])
        then show False using hsq by linarith
      qed
    qed
  qed

  show "(x < y) \<longleftrightarrow> (x ^ 2 < y ^ 2)"
  proof
    assume hxy: "x < y"
    show "x ^ 2 < y ^ 2"
      by (rule fwd_strict[OF hx hxy])
  next
    assume hsq: "x ^ 2 < y ^ 2"
    show "x < y"
      by (rule bwd_strict[OF hsq])
  qed

  show "(x = y) \<longleftrightarrow> (x ^ 2 = y ^ 2)"
  proof
    assume "x = y"
    then show "x ^ 2 = y ^ 2" by simp
  next
    assume hsq_eq: "x ^ 2 = y ^ 2"
    show "x = y"
    proof (rule ccontr)
      assume "x \<noteq> y"
      then have h_cases: "x < y \<or> y < x"
        by linarith
      show False
      proof (rule disjE[OF h_cases])
        assume hxy: "x < y"
        have "x ^ 2 < y ^ 2"
          by (rule fwd_strict[OF hx hxy])
        then show False using hsq_eq by linarith
      next
        assume hyx: "y < x"
        have "y ^ 2 < x ^ 2"
          by (rule fwd_strict[OF hy hyx])
        then show False using hsq_eq by linarith
      qed
    qed
  qed
qed

lemma helix_g_phiphi_even_and_abs:
  fixes beta_phi ell z_m r_rms :: real
  shows "helix_g_phiphi beta_phi (- ell) z_m r_rms
         = helix_g_phiphi beta_phi ell z_m r_rms"
    and "helix_g_phiphi beta_phi (abs ell) z_m r_rms
         = helix_g_phiphi beta_phi ell z_m r_rms"
proof -
  have h_neg_sq:
    "(((- ell) * z_m) / r_rms) ^ 2 = ((ell * z_m) / r_rms) ^ 2"
    by (simp add: power2_eq_square)
  show h_neg:
    "helix_g_phiphi beta_phi (- ell) z_m r_rms
     = helix_g_phiphi beta_phi ell z_m r_rms"
    unfolding helix_g_phiphi_def h_neg_sq ..
  show "helix_g_phiphi beta_phi (abs ell) z_m r_rms
        = helix_g_phiphi beta_phi ell z_m r_rms"
  proof (cases "0 \<le> ell")
    case True
    have h_abs: "abs ell = ell"
      using True by linarith
    show ?thesis
      unfolding h_abs ..
  next
    case False
    have h_abs: "abs ell = - ell"
      using False by linarith
    show ?thesis
      unfolding h_abs by (rule h_neg)
  qed
qed

lemma helix_term_abs_factor:
  fixes ell z_m r_rms :: real
  assumes hr: "0 < r_rms"
  shows "((ell * z_m) / r_rms) ^ 2 = (abs ell * (abs z_m / r_rms)) ^ 2"
proof -
  have hr_abs: "abs r_rms = r_rms"
    using hr by linarith
  have h_abs_sq: "\<And>u :: real. (abs u) ^ 2 = u ^ 2"
  proof -
    fix u :: real
    show "(abs u) ^ 2 = u ^ 2"
      by (cases "0 \<le> u") (simp_all add: power2_eq_square)
  qed
  have h_inner: "abs ((ell * z_m) / r_rms) = abs ell * (abs z_m / r_rms)"
  proof -
    have "abs ((ell * z_m) / r_rms) = abs (ell * z_m) / abs r_rms"
      unfolding abs_divide ..
    also have "... = (abs ell * abs z_m) / r_rms"
      unfolding abs_mult hr_abs ..
    also have "... = abs ell * (abs z_m / r_rms)"
      by (rule times_divide_eq_right[symmetric])
    finally show ?thesis .
  qed
  have "((ell * z_m) / r_rms) ^ 2 = (abs ((ell * z_m) / r_rms)) ^ 2"
    by (rule h_abs_sq[symmetric])
  also have "... = (abs ell * (abs z_m / r_rms)) ^ 2"
    unfolding h_inner ..
  finally show ?thesis .
qed

theorem helix_g_phiphi_abs_ell_strict_mono_and_inj:
  fixes beta_phi ell1 ell2 z_m r_rms :: real
  assumes hz: "z_m \<noteq> 0"
    and hr: "0 < r_rms"
  shows "(abs ell1 < abs ell2)
         \<longleftrightarrow> (helix_g_phiphi beta_phi ell1 z_m r_rms
              < helix_g_phiphi beta_phi ell2 z_m r_rms)"
    and "(abs ell1 = abs ell2)
         \<longleftrightarrow> (helix_g_phiphi beta_phi ell1 z_m r_rms
              = helix_g_phiphi beta_phi ell2 z_m r_rms)"
proof -
  let ?s = "abs z_m / r_rms"
  have hz_pos: "0 < abs z_m"
    using hz by linarith
  have hs_pos: "0 < ?s"
    by (rule divide_pos_pos[OF hz_pos hr])
  have hs_nn: "0 \<le> ?s"
    using hs_pos by linarith
  have hs_neq: "?s \<noteq> 0"
    using hs_pos by linarith

  have he1_nn: "0 \<le> abs ell1" by simp
  have he2_nn: "0 \<le> abs ell2" by simp
  have hx1_nn: "0 \<le> abs ell1 * ?s"
    by (rule mult_nonneg_nonneg[OF he1_nn hs_nn])
  have hx2_nn: "0 \<le> abs ell2 * ?s"
    by (rule mult_nonneg_nonneg[OF he2_nn hs_nn])

  have hf1: "((ell1 * z_m) / r_rms) ^ 2 = (abs ell1 * ?s) ^ 2"
    by (rule helix_term_abs_factor[OF hr])
  have hf2: "((ell2 * z_m) / r_rms) ^ 2 = (abs ell2 * ?s) ^ 2"
    by (rule helix_term_abs_factor[OF hr])

  have h_sq_lt_iff:
    "(abs ell1 * ?s < abs ell2 * ?s) \<longleftrightarrow> ((abs ell1 * ?s) ^ 2 < (abs ell2 * ?s) ^ 2)"
    by (rule nonneg_sq_strict_mono_and_inj(1)[OF hx1_nn hx2_nn])
  have h_sq_eq_iff:
    "(abs ell1 * ?s = abs ell2 * ?s) \<longleftrightarrow> ((abs ell1 * ?s) ^ 2 = (abs ell2 * ?s) ^ 2)"
    by (rule nonneg_sq_strict_mono_and_inj(2)[OF hx1_nn hx2_nn])

  have h_scale_lt_iff: "(abs ell1 < abs ell2) \<longleftrightarrow> (abs ell1 * ?s < abs ell2 * ?s)"
  proof
    assume hlt: "abs ell1 < abs ell2"
    have "?s * abs ell1 < ?s * abs ell2"
      by (rule mult_strict_left_mono[OF hlt hs_pos])
    then show "abs ell1 * ?s < abs ell2 * ?s"
      unfolding mult.commute[of ?s "abs ell1"] mult.commute[of ?s "abs ell2"] .
  next
    assume h_mul_lt: "abs ell1 * ?s < abs ell2 * ?s"
    show "abs ell1 < abs ell2"
    proof (rule ccontr)
      assume "\<not> (abs ell1 < abs ell2)"
      then have hge: "abs ell2 \<le> abs ell1" by linarith
      have "abs ell2 * ?s \<le> abs ell1 * ?s"
        by (rule mult_right_mono[OF hge hs_nn])
      then show False using h_mul_lt by linarith
    qed
  qed

  have h_scale_eq_iff: "(abs ell1 = abs ell2) \<longleftrightarrow> (abs ell1 * ?s = abs ell2 * ?s)"
    using hs_neq by simp

  have h_g_lt_iff:
    "(helix_g_phiphi beta_phi ell1 z_m r_rms < helix_g_phiphi beta_phi ell2 z_m r_rms)
     \<longleftrightarrow> ((abs ell1 * ?s) ^ 2 < (abs ell2 * ?s) ^ 2)"
    unfolding helix_g_phiphi_def hf1 hf2 by linarith

  have h_g_eq_iff:
    "(helix_g_phiphi beta_phi ell1 z_m r_rms = helix_g_phiphi beta_phi ell2 z_m r_rms)
     \<longleftrightarrow> ((abs ell1 * ?s) ^ 2 = (abs ell2 * ?s) ^ 2)"
    unfolding helix_g_phiphi_def hf1 hf2 by linarith

  show "(abs ell1 < abs ell2)
        \<longleftrightarrow> (helix_g_phiphi beta_phi ell1 z_m r_rms
             < helix_g_phiphi beta_phi ell2 z_m r_rms)"
    unfolding h_g_lt_iff h_sq_lt_iff[symmetric] by (rule h_scale_lt_iff)

  show "(abs ell1 = abs ell2)
        \<longleftrightarrow> (helix_g_phiphi beta_phi ell1 z_m r_rms
             = helix_g_phiphi beta_phi ell2 z_m r_rms)"
    unfolding h_g_eq_iff h_sq_eq_iff[symmetric] by (rule h_scale_eq_iff)
qed

definition heyd_neg_c1_from_metric :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "heyd_neg_c1_from_metric g_phi g_rr cpass_mod =
     (((1 / 2) * sqrt g_phi + cpass_mod) / ((1 / 2) * sqrt g_rr)) ^ 2"

lemma heydemann_neg_c1_oam_metric_bridge:
  fixes g_phi1 g_phi2 g_rr mod0 mod1 mod2 :: real
  assumes hg1: "0 \<le> g_phi1"
    and hgrr: "0 < g_rr"
  shows "heyd_neg_c1_from_metric g_phi1 g_rr 0 = g_phi1 / g_rr"
    and "\<lbrakk>g_phi1 < g_phi2; 0 \<le> mod1; mod1 \<le> mod2\<rbrakk>
         \<Longrightarrow> heyd_neg_c1_from_metric g_phi1 g_rr mod1
             < heyd_neg_c1_from_metric g_phi2 g_rr mod2"
    and "\<lbrakk>0 \<le> g_phi2; 0 \<le> mod0\<rbrakk>
         \<Longrightarrow> (heyd_neg_c1_from_metric g_phi1 g_rr mod0
              = heyd_neg_c1_from_metric g_phi2 g_rr mod0)
             \<longleftrightarrow> (g_phi1 = g_phi2)"
proof -
  have hgrr_nn: "0 \<le> g_rr" using hgrr by linarith
  have hsrr_pos: "0 < sqrt g_rr" using hgrr by simp
  have hsrr_neq: "sqrt g_rr \<noteq> 0" using hsrr_pos by linarith
  have h_sq1: "(sqrt g_phi1) ^ 2 = g_phi1" using hg1 by simp
  have h_sqrr: "(sqrt g_rr) ^ 2 = g_rr" using hgrr_nn by simp

  have h_quot0:
    "((1 / 2) * sqrt g_phi1 + 0) / ((1 / 2) * sqrt g_rr) = sqrt g_phi1 / sqrt g_rr"
    using hsrr_neq by (simp add: field_simps)
  show "heyd_neg_c1_from_metric g_phi1 g_rr 0 = g_phi1 / g_rr"
    unfolding heyd_neg_c1_from_metric_def h_quot0 power_divide h_sq1 h_sqrr ..

  show "\<lbrakk>g_phi1 < g_phi2; 0 \<le> mod1; mod1 \<le> mod2\<rbrakk>
        \<Longrightarrow> heyd_neg_c1_from_metric g_phi1 g_rr mod1
            < heyd_neg_c1_from_metric g_phi2 g_rr mod2"
  proof -
    assume h_glt: "g_phi1 < g_phi2"
      and hm1_nn: "0 \<le> mod1"
      and hm_le: "mod1 \<le> mod2"
    have hg2_nn: "0 \<le> g_phi2" using hg1 h_glt by linarith
    have hs1_nn: "0 \<le> sqrt g_phi1" using hg1 by simp
    have hs2_nn: "0 \<le> sqrt g_phi2" using hg2_nn by simp
    have h_sq2: "(sqrt g_phi2) ^ 2 = g_phi2" using hg2_nn by simp
    have h_sq_lt: "(sqrt g_phi1) ^ 2 < (sqrt g_phi2) ^ 2"
      unfolding h_sq1 h_sq2 by (rule h_glt)
    have hs_lt: "sqrt g_phi1 < sqrt g_phi2"
      using nonneg_sq_strict_mono_and_inj(1)[OF hs1_nn hs2_nn] h_sq_lt by blast
    have ha1_nn: "0 \<le> (1 / 2) * sqrt g_phi1 + mod1"
      using hs1_nn hm1_nn by linarith
    have ha_lt: "(1 / 2) * sqrt g_phi1 + mod1 < (1 / 2) * sqrt g_phi2 + mod2"
      using hs_lt hm_le by linarith
    have hb_pos: "0 < (1 / 2) * sqrt g_rr"
      using hsrr_pos by linarith
    have hq1_nn: "0 \<le> ((1 / 2) * sqrt g_phi1 + mod1) / ((1 / 2) * sqrt g_rr)"
      by (rule divide_nonneg_pos[OF ha1_nn hb_pos])
    have hq_lt:
      "((1 / 2) * sqrt g_phi1 + mod1) / ((1 / 2) * sqrt g_rr)
       < ((1 / 2) * sqrt g_phi2 + mod2) / ((1 / 2) * sqrt g_rr)"
      by (rule divide_strict_right_mono[OF ha_lt hb_pos])
    have hq2_nn: "0 \<le> ((1 / 2) * sqrt g_phi2 + mod2) / ((1 / 2) * sqrt g_rr)"
      using hq1_nn hq_lt by linarith
    show "heyd_neg_c1_from_metric g_phi1 g_rr mod1
          < heyd_neg_c1_from_metric g_phi2 g_rr mod2"
      unfolding heyd_neg_c1_from_metric_def
      using nonneg_sq_strict_mono_and_inj(1)[OF hq1_nn hq2_nn] hq_lt by blast
  qed

  show "\<lbrakk>0 \<le> g_phi2; 0 \<le> mod0\<rbrakk>
        \<Longrightarrow> (heyd_neg_c1_from_metric g_phi1 g_rr mod0
             = heyd_neg_c1_from_metric g_phi2 g_rr mod0)
            \<longleftrightarrow> (g_phi1 = g_phi2)"
  proof -
    assume hg2: "0 \<le> g_phi2" and hm0: "0 \<le> mod0"
    have hs1_nn: "0 \<le> sqrt g_phi1" using hg1 by simp
    have hs2_nn: "0 \<le> sqrt g_phi2" using hg2 by simp
    have h_sq2: "(sqrt g_phi2) ^ 2 = g_phi2" using hg2 by simp
    have hb_pos: "0 < (1 / 2) * sqrt g_rr" using hsrr_pos by linarith
    have ha1_nn: "0 \<le> (1 / 2) * sqrt g_phi1 + mod0" using hs1_nn hm0 by linarith
    have ha2_nn: "0 \<le> (1 / 2) * sqrt g_phi2 + mod0" using hs2_nn hm0 by linarith
    have hq1_nn: "0 \<le> ((1 / 2) * sqrt g_phi1 + mod0) / ((1 / 2) * sqrt g_rr)"
      by (rule divide_nonneg_pos[OF ha1_nn hb_pos])
    have hq2_nn: "0 \<le> ((1 / 2) * sqrt g_phi2 + mod0) / ((1 / 2) * sqrt g_rr)"
      by (rule divide_nonneg_pos[OF ha2_nn hb_pos])

    have h_q_sq_iff:
      "(((1 / 2) * sqrt g_phi1 + mod0) / ((1 / 2) * sqrt g_rr)
        = ((1 / 2) * sqrt g_phi2 + mod0) / ((1 / 2) * sqrt g_rr))
       \<longleftrightarrow> (heyd_neg_c1_from_metric g_phi1 g_rr mod0
            = heyd_neg_c1_from_metric g_phi2 g_rr mod0)"
      unfolding heyd_neg_c1_from_metric_def
      by (rule nonneg_sq_strict_mono_and_inj(2)[OF hq1_nn hq2_nn])
    have h_div_eq_iff:
      "(((1 / 2) * sqrt g_phi1 + mod0) / ((1 / 2) * sqrt g_rr)
        = ((1 / 2) * sqrt g_phi2 + mod0) / ((1 / 2) * sqrt g_rr))
       \<longleftrightarrow> ((1 / 2) * sqrt g_phi1 + mod0 = (1 / 2) * sqrt g_phi2 + mod0)"
      by (rule real_div_eq_iff_pos[OF hb_pos])
    have h_lin_eq_iff:
      "((1 / 2) * sqrt g_phi1 + mod0 = (1 / 2) * sqrt g_phi2 + mod0)
       \<longleftrightarrow> (sqrt g_phi1 = sqrt g_phi2)"
      by linarith
    have h_sqrt_sq_iff:
      "(sqrt g_phi1 = sqrt g_phi2) \<longleftrightarrow> ((sqrt g_phi1) ^ 2 = (sqrt g_phi2) ^ 2)"
      by (rule nonneg_sq_strict_mono_and_inj(2)[OF hs1_nn hs2_nn])
    have h_sqrt_eq_iff:
      "(sqrt g_phi1 = sqrt g_phi2) \<longleftrightarrow> (g_phi1 = g_phi2)"
      using h_sqrt_sq_iff h_sq1 h_sq2 by simp
    show "(heyd_neg_c1_from_metric g_phi1 g_rr mod0
           = heyd_neg_c1_from_metric g_phi2 g_rr mod0)
          \<longleftrightarrow> (g_phi1 = g_phi2)"
      using h_q_sq_iff h_div_eq_iff h_lin_eq_iff h_sqrt_eq_iff by blast
  qed
qed

(* --- 1.2 Bessel-Zentrumsknoten auf Kreis 3 (r = 0: J_0(0) = 1 vs. J_|ell|(0) = 0) --- *)

definition bessel_origin_amp :: "int \<Rightarrow> real" where
  "bessel_origin_amp ell = (if ell = 0 then 1 else 0)"

definition center_plasma_ne :: "real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real" where
  "center_plasma_ne ne_boden delta_ne_ign ell =
     ne_boden + delta_ne_ign * bessel_origin_amp ell"

lemma bessel_center_node_dichotomy:
  fixes ne_boden delta_ne_ign :: real
    and ell :: int
  assumes h_ign: "0 < delta_ne_ign"
  shows "bessel_origin_amp (- ell) = bessel_origin_amp ell"
    and "(ell = 0) \<longleftrightarrow> (ne_boden < center_plasma_ne ne_boden delta_ne_ign ell)"
    and "(ell \<noteq> 0) \<longleftrightarrow> (center_plasma_ne ne_boden delta_ne_ign ell = ne_boden)"
proof -
  show "bessel_origin_amp (- ell) = bessel_origin_amp ell"
    unfolding bessel_origin_amp_def by simp
  show "(ell = 0) \<longleftrightarrow> (ne_boden < center_plasma_ne ne_boden delta_ne_ign ell)"
    unfolding center_plasma_ne_def bessel_origin_amp_def
    using h_ign by simp
  show "(ell \<noteq> 0) \<longleftrightarrow> (center_plasma_ne ne_boden delta_ne_ign ell = ne_boden)"
    unfolding center_plasma_ne_def bessel_origin_amp_def
    using h_ign by simp
qed

(* --- 1.3 Axicon-Kegelwinkel-Guard (ermittle_effektiven_kegelwinkel_deg) --- *)

definition effective_cone_deg :: "real \<Rightarrow> int \<Rightarrow> real" where
  "effective_cone_deg theta_deg ell =
     (if 0 < abs theta_deg then abs theta_deg
      else if ell = 0 then 0 else 45)"

lemma effective_cone_deg_noncollapse:
  fixes theta_deg :: real
    and ell :: int
  shows "0 \<le> effective_cone_deg theta_deg ell"
    and "ell \<noteq> 0 \<Longrightarrow> 0 < effective_cone_deg theta_deg ell"
    and "effective_cone_deg 0 0 = 0"
    and "ell \<noteq> 0 \<Longrightarrow> effective_cone_deg 0 ell = 45"
proof -
  show "0 \<le> effective_cone_deg theta_deg ell"
    unfolding effective_cone_deg_def by simp
  show "ell \<noteq> 0 \<Longrightarrow> 0 < effective_cone_deg theta_deg ell"
    unfolding effective_cone_deg_def by simp
  show "effective_cone_deg 0 0 = 0"
    unfolding effective_cone_deg_def by simp
  show "ell \<noteq> 0 \<Longrightarrow> effective_cone_deg 0 ell = 45"
    unfolding effective_cone_deg_def by simp
qed

(* --- 1.4 Endlicher Scheibenquerschnitt & Qudit-Apertur-Cutoff (|ell| <= 5 vs. >= 6) --- *)

definition vortex_peak_radius :: "int \<Rightarrow> real \<Rightarrow> real" where
  "vortex_peak_radius ell k_trans =
     (if ell = 0 then 0 else (real_of_int (abs ell) + 4 / 5) / k_trans)"

definition vortex_disk_overlap :: "real \<Rightarrow> real \<Rightarrow> real" where
  "vortex_disk_overlap r_peak r_disk =
     (if r_disk < r_peak
      then exp (- (((r_peak - r_disk) ^ 2) / (2 * ((1 / 4) * r_disk) ^ 2)))
      else 1)"

lemma vortex_peak_radius_props:
  fixes ell ell1 ell2 :: int
    and k_trans :: real
  assumes hk: "0 < k_trans"
  shows "vortex_peak_radius (- ell) k_trans = vortex_peak_radius ell k_trans"
    and "0 \<le> vortex_peak_radius ell k_trans"
    and "abs ell1 < abs ell2
         \<Longrightarrow> vortex_peak_radius ell1 k_trans < vortex_peak_radius ell2 k_trans"
proof -
  show "vortex_peak_radius (- ell) k_trans = vortex_peak_radius ell k_trans"
    unfolding vortex_peak_radius_def by simp

  show "0 \<le> vortex_peak_radius ell k_trans"
  proof (cases "ell = 0")
    case True
    have h_if0: "vortex_peak_radius ell k_trans = 0"
      unfolding vortex_peak_radius_def by (rule if_P[OF True])
    show ?thesis
      unfolding h_if0 by simp
  next
    case False
    have h_abs_nn: "(0 :: int) \<le> abs ell" by simp
    have h_real_nn: "(0 :: real) \<le> real_of_int (abs ell)"
      using h_abs_nn by simp
    have h_num_pos: "0 < real_of_int (abs ell) + 4 / 5"
      using h_real_nn by linarith
    have h_div_pos: "0 < (real_of_int (abs ell) + 4 / 5) / k_trans"
      by (rule divide_pos_pos[OF h_num_pos hk])
    have h_if: "vortex_peak_radius ell k_trans = (real_of_int (abs ell) + 4 / 5) / k_trans"
      unfolding vortex_peak_radius_def by (rule if_not_P[OF False])
    show ?thesis
      unfolding h_if using h_div_pos by linarith
  qed

  show "abs ell1 < abs ell2
        \<Longrightarrow> vortex_peak_radius ell1 k_trans < vortex_peak_radius ell2 k_trans"
  proof -
    assume h_lt: "abs ell1 < abs ell2"
    have h_e2_nz: "ell2 \<noteq> 0"
      using h_lt by linarith
    show "vortex_peak_radius ell1 k_trans < vortex_peak_radius ell2 k_trans"
    proof (cases "ell1 = 0")
      case True
      have h_abs2_pos: "(0 :: int) < abs ell2"
        using h_e2_nz by simp
      have h_real2_pos: "(0 :: real) < real_of_int (abs ell2)"
        using h_abs2_pos by simp
      have h_num2_pos: "0 < real_of_int (abs ell2) + 4 / 5"
        using h_real2_pos by linarith
      have h_div2_pos: "0 < (real_of_int (abs ell2) + 4 / 5) / k_trans"
        by (rule divide_pos_pos[OF h_num2_pos hk])
      have h_if1: "vortex_peak_radius ell1 k_trans = 0"
        unfolding vortex_peak_radius_def by (rule if_P[OF True])
      have h_if2:
        "vortex_peak_radius ell2 k_trans = (real_of_int (abs ell2) + 4 / 5) / k_trans"
        unfolding vortex_peak_radius_def by (rule if_not_P[OF h_e2_nz])
      show ?thesis
        unfolding h_if1 h_if2 by (rule h_div2_pos)
    next
      case False
      have h_int_lt: "real_of_int (abs ell1) < real_of_int (abs ell2)"
        unfolding of_int_less_iff by (rule h_lt)
      have h_num_lt:
        "real_of_int (abs ell1) + 4 / 5 < real_of_int (abs ell2) + 4 / 5"
        using h_int_lt by linarith
      have h_div_lt:
        "(real_of_int (abs ell1) + 4 / 5) / k_trans
         < (real_of_int (abs ell2) + 4 / 5) / k_trans"
        by (rule divide_strict_right_mono[OF h_num_lt hk])
      have h_if1:
        "vortex_peak_radius ell1 k_trans = (real_of_int (abs ell1) + 4 / 5) / k_trans"
        unfolding vortex_peak_radius_def by (rule if_not_P[OF False])
      have h_if2:
        "vortex_peak_radius ell2 k_trans = (real_of_int (abs ell2) + 4 / 5) / k_trans"
        unfolding vortex_peak_radius_def by (rule if_not_P[OF h_e2_nz])
      show ?thesis
        unfolding h_if1 h_if2 by (rule h_div_lt)
    qed
  qed
qed

lemma vortex_disk_overlap_bounds_and_antimono:
  fixes r_peak r_peak1 r_peak2 r_disk :: real
  assumes hR: "0 < r_disk"
  shows "r_peak \<le> r_disk \<Longrightarrow> vortex_disk_overlap r_peak r_disk = 1"
    and "r_disk < r_peak
         \<Longrightarrow> 0 < vortex_disk_overlap r_peak r_disk
             \<and> vortex_disk_overlap r_peak r_disk < 1"
    and "\<lbrakk>r_disk < r_peak1; r_peak1 < r_peak2\<rbrakk>
         \<Longrightarrow> vortex_disk_overlap r_peak2 r_disk < vortex_disk_overlap r_peak1 r_disk"
proof -
  let ?den = "2 * ((1 / 4) * r_disk) ^ 2"
  have h_qR_pos: "0 < (1 / 4) * r_disk"
    using hR by linarith
  have h_qR_sq_pos: "0 < ((1 / 4) * r_disk) ^ 2"
    using h_qR_pos by simp
  have h_den_pos: "0 < ?den"
    using h_qR_sq_pos by linarith

  show "r_peak \<le> r_disk \<Longrightarrow> vortex_disk_overlap r_peak r_disk = 1"
  proof -
    assume h_le: "r_peak \<le> r_disk"
    have h_not_gt: "\<not> (r_disk < r_peak)"
      using h_le by linarith
    show "vortex_disk_overlap r_peak r_disk = 1"
      unfolding vortex_disk_overlap_def by (rule if_not_P[OF h_not_gt])
  qed

  show "r_disk < r_peak
        \<Longrightarrow> 0 < vortex_disk_overlap r_peak r_disk
            \<and> vortex_disk_overlap r_peak r_disk < 1"
  proof -
    assume h_gt: "r_disk < r_peak"
    have h_diff_pos: "0 < r_peak - r_disk"
      using h_gt by linarith
    have h_sq_pos: "0 < (r_peak - r_disk) ^ 2"
      using h_diff_pos by simp
    have h_arg_pos: "0 < ((r_peak - r_disk) ^ 2) / ?den"
      by (rule divide_pos_pos[OF h_sq_pos h_den_pos])
    have h_if:
      "vortex_disk_overlap r_peak r_disk
       = exp (- (((r_peak - r_disk) ^ 2) / ?den))"
      unfolding vortex_disk_overlap_def by (rule if_P[OF h_gt])
    have h_pos: "0 < exp (- (((r_peak - r_disk) ^ 2) / ?den))"
      by simp
    have h_lt1: "exp (- (((r_peak - r_disk) ^ 2) / ?den)) < 1"
      using h_arg_pos by simp
    show "0 < vortex_disk_overlap r_peak r_disk
          \<and> vortex_disk_overlap r_peak r_disk < 1"
      unfolding h_if by (rule conjI[OF h_pos h_lt1])
  qed

  show "\<lbrakk>r_disk < r_peak1; r_peak1 < r_peak2\<rbrakk>
        \<Longrightarrow> vortex_disk_overlap r_peak2 r_disk < vortex_disk_overlap r_peak1 r_disk"
  proof -
    assume h_gt1: "r_disk < r_peak1" and h_12: "r_peak1 < r_peak2"
    have h_gt2: "r_disk < r_peak2"
      using h_gt1 h_12 by linarith
    have hd1_pos: "0 < r_peak1 - r_disk"
      using h_gt1 by linarith
    have hd1_nn: "0 \<le> r_peak1 - r_disk"
      using hd1_pos by linarith
    have hd2_nn: "0 \<le> r_peak2 - r_disk"
      using h_gt2 by linarith
    have hd_lt: "r_peak1 - r_disk < r_peak2 - r_disk"
      using h_12 by linarith
    have hsq_lt: "(r_peak1 - r_disk) ^ 2 < (r_peak2 - r_disk) ^ 2"
      using nonneg_sq_strict_mono_and_inj(1)[OF hd1_nn hd2_nn] hd_lt by blast
    have hsq1_pos: "0 < (r_peak1 - r_disk) ^ 2"
      using hd1_pos by simp
    have harg1_pos: "0 < ((r_peak1 - r_disk) ^ 2) / ?den"
      by (rule divide_pos_pos[OF hsq1_pos h_den_pos])
    have harg_lt:
      "((r_peak1 - r_disk) ^ 2) / ?den < ((r_peak2 - r_disk) ^ 2) / ?den"
      by (rule divide_strict_right_mono[OF hsq_lt h_den_pos])
    have h_if1:
      "vortex_disk_overlap r_peak1 r_disk
       = exp (- (((r_peak1 - r_disk) ^ 2) / ?den))"
      unfolding vortex_disk_overlap_def by (rule if_P[OF h_gt1])
    have h_if2:
      "vortex_disk_overlap r_peak2 r_disk
       = exp (- (((r_peak2 - r_disk) ^ 2) / ?den))"
      unfolding vortex_disk_overlap_def by (rule if_P[OF h_gt2])
    show "vortex_disk_overlap r_peak2 r_disk < vortex_disk_overlap r_peak1 r_disk"
      unfolding h_if1 h_if2
      by (rule exp_neg_strict_antimono_and_bounds(2)[OF harg1_pos harg_lt])
  qed
qed

definition k_trans_kobalt_45_rat :: real where
  "k_trans_kobalt_45_rat = 27768 / 625"

theorem kobalt_50c_qudit_aperture_window:
  fixes k_trans :: real
    and ell ell1 ell2 :: int
  assumes hk_lo: "40 \<le> k_trans"
    and hk_hi: "k_trans \<le> 45"
  shows "abs ell \<le> 5 \<Longrightarrow> vortex_peak_radius ell k_trans < 3 / 20"
    and "abs ell \<le> 5 \<Longrightarrow> vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20) = 1"
    and "6 \<le> abs ell \<Longrightarrow> 3 / 20 < vortex_peak_radius ell k_trans"
    and "6 \<le> abs ell
         \<Longrightarrow> 0 < vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20)
             \<and> vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20) < 1"
    and "\<lbrakk>6 \<le> abs ell1; abs ell1 < abs ell2\<rbrakk>
         \<Longrightarrow> vortex_disk_overlap (vortex_peak_radius ell2 k_trans) (3 / 20)
             < vortex_disk_overlap (vortex_peak_radius ell1 k_trans) (3 / 20)"
proof -
  have hk_pos: "0 < k_trans" using hk_lo by linarith
  have hk_neq: "k_trans \<noteq> 0" using hk_pos by linarith
  have hR_pos: "(0 :: real) < 3 / 20" by simp

  show h_in_disk: "abs ell \<le> 5 \<Longrightarrow> vortex_peak_radius ell k_trans < 3 / 20"
  proof -
    assume h_le5: "abs ell \<le> 5"
    show "vortex_peak_radius ell k_trans < 3 / 20"
    proof (cases "ell = 0")
      case True
      have h_if0: "vortex_peak_radius ell k_trans = 0"
        unfolding vortex_peak_radius_def by (rule if_P[OF True])
      show ?thesis
        unfolding h_if0 by simp
    next
      case False
      have h_int_le: "real_of_int (abs ell) \<le> real_of_int 5"
        unfolding of_int_le_iff by (rule h_le5)
      have h_real_le5: "real_of_int (abs ell) \<le> 5"
        using h_int_le by simp
      have h_num_le: "real_of_int (abs ell) + 4 / 5 \<le> 29 / 5"
        using h_real_le5 by linarith
      have h_29_lt: "(29 / 5 :: real) < (3 / 20) * 40"
        by simp
      have h_40_le: "(3 / 20 :: real) * 40 \<le> (3 / 20) * k_trans"
        using hk_lo by linarith
      have h_num_lt_prod: "real_of_int (abs ell) + 4 / 5 < (3 / 20) * k_trans"
        using h_num_le h_29_lt h_40_le by linarith
      have "vortex_peak_radius ell k_trans = (real_of_int (abs ell) + 4 / 5) / k_trans"
        unfolding vortex_peak_radius_def by (rule if_not_P[OF False])
      also have "... < ((3 / 20) * k_trans) / k_trans"
        by (rule divide_strict_right_mono[OF h_num_lt_prod hk_pos])
      also have "... = 3 / 20"
        by (rule nonzero_mult_div_cancel_right[OF hk_neq])
      finally show ?thesis .
    qed
  qed

  show "abs ell \<le> 5 \<Longrightarrow> vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20) = 1"
  proof -
    assume h_le5: "abs ell \<le> 5"
    have h_lt: "vortex_peak_radius ell k_trans < 3 / 20"
      by (rule h_in_disk[OF h_le5])
    have h_le: "vortex_peak_radius ell k_trans \<le> 3 / 20"
      using h_lt by linarith
    show "vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20) = 1"
      by (rule vortex_disk_overlap_bounds_and_antimono(1)[OF hR_pos h_le])
  qed

  show h_out_disk: "\<And>m :: int. 6 \<le> abs m \<Longrightarrow> 3 / 20 < vortex_peak_radius m k_trans"
  proof -
    fix m :: int
    assume h_ge6: "6 \<le> abs m"
    have h_nz: "m \<noteq> 0"
      using h_ge6 by linarith
    have h_int_ge: "real_of_int 6 \<le> real_of_int (abs m)"
      unfolding of_int_le_iff by (rule h_ge6)
    have h_real_ge6: "(6 :: real) \<le> real_of_int (abs m)"
      using h_int_ge by simp
    have h_prod_le: "(3 / 20) * k_trans \<le> (3 / 20 :: real) * 45"
      using hk_hi by linarith
    have h_45_lt: "(3 / 20 :: real) * 45 < 34 / 5"
      by simp
    have h_34_le: "(34 / 5 :: real) \<le> real_of_int (abs m) + 4 / 5"
      using h_real_ge6 by linarith
    have h_prod_lt_num: "(3 / 20) * k_trans < real_of_int (abs m) + 4 / 5"
      using h_prod_le h_45_lt h_34_le by linarith
    have h_cancel_sym: "3 / 20 = ((3 / 20) * k_trans) / k_trans"
    proof -
      have "((3 / 20) * k_trans) / k_trans = 3 / 20"
        by (rule nonzero_mult_div_cancel_right[OF hk_neq])
      then show ?thesis by (rule sym)
    qed
    have h_if_sym: "(real_of_int (abs m) + 4 / 5) / k_trans = vortex_peak_radius m k_trans"
    proof -
      have "vortex_peak_radius m k_trans = (real_of_int (abs m) + 4 / 5) / k_trans"
        unfolding vortex_peak_radius_def by (rule if_not_P[OF h_nz])
      then show ?thesis by (rule sym)
    qed
    have "3 / 20 = ((3 / 20) * k_trans) / k_trans"
      by (rule h_cancel_sym)
    also have "... < (real_of_int (abs m) + 4 / 5) / k_trans"
      by (rule divide_strict_right_mono[OF h_prod_lt_num hk_pos])
    also have "... = vortex_peak_radius m k_trans"
      by (rule h_if_sym)
    finally show "3 / 20 < vortex_peak_radius m k_trans" .
  qed

  show "6 \<le> abs ell
        \<Longrightarrow> 0 < vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20)
            \<and> vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20) < 1"
  proof -
    assume h_ge6: "6 \<le> abs ell"
    have h_gt: "3 / 20 < vortex_peak_radius ell k_trans"
      by (rule h_out_disk[OF h_ge6])
    show "0 < vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20)
          \<and> vortex_disk_overlap (vortex_peak_radius ell k_trans) (3 / 20) < 1"
      by (rule vortex_disk_overlap_bounds_and_antimono(2)[OF hR_pos h_gt])
  qed

  show "\<lbrakk>6 \<le> abs ell1; abs ell1 < abs ell2\<rbrakk>
        \<Longrightarrow> vortex_disk_overlap (vortex_peak_radius ell2 k_trans) (3 / 20)
            < vortex_disk_overlap (vortex_peak_radius ell1 k_trans) (3 / 20)"
  proof -
    assume h_ge6: "6 \<le> abs ell1" and h_lt: "abs ell1 < abs ell2"
    have h_r1_gt: "3 / 20 < vortex_peak_radius ell1 k_trans"
      by (rule h_out_disk[OF h_ge6])
    have h_r12_lt: "vortex_peak_radius ell1 k_trans < vortex_peak_radius ell2 k_trans"
      by (rule vortex_peak_radius_props(3)[OF hk_pos h_lt])
    show "vortex_disk_overlap (vortex_peak_radius ell2 k_trans) (3 / 20)
          < vortex_disk_overlap (vortex_peak_radius ell1 k_trans) (3 / 20)"
      by (rule vortex_disk_overlap_bounds_and_antimono(3)[OF hR_pos h_r1_gt h_r12_lt])
  qed
qed

corollary kobalt_50c_qudit_cutoff_5_vs_6_eval:
  shows "40 \<le> k_trans_kobalt_45_rat \<and> k_trans_kobalt_45_rat \<le> 45"
    and "vortex_disk_overlap (vortex_peak_radius 5 k_trans_kobalt_45_rat) (3 / 20) = 1"
    and "vortex_disk_overlap (vortex_peak_radius (- 5) k_trans_kobalt_45_rat) (3 / 20) = 1"
    and "vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20) < 1"
    and "vortex_disk_overlap (vortex_peak_radius 7 k_trans_kobalt_45_rat) (3 / 20)
         < vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20)"
proof -
  have hk_lo: "40 \<le> k_trans_kobalt_45_rat"
    unfolding k_trans_kobalt_45_rat_def by simp
  have hk_hi: "k_trans_kobalt_45_rat \<le> 45"
    unfolding k_trans_kobalt_45_rat_def by simp
  show "40 \<le> k_trans_kobalt_45_rat \<and> k_trans_kobalt_45_rat \<le> 45"
    by (rule conjI[OF hk_lo hk_hi])

  have h5: "abs (5 :: int) \<le> 5" by simp
  have hm5: "abs (- 5 :: int) \<le> 5" by simp
  have h6: "6 \<le> abs (6 :: int)" by simp
  have h67: "abs (6 :: int) < abs (7 :: int)" by simp

  show "vortex_disk_overlap (vortex_peak_radius 5 k_trans_kobalt_45_rat) (3 / 20) = 1"
    by (rule kobalt_50c_qudit_aperture_window(2)[OF hk_lo hk_hi h5])
  show "vortex_disk_overlap (vortex_peak_radius (- 5) k_trans_kobalt_45_rat) (3 / 20) = 1"
    by (rule kobalt_50c_qudit_aperture_window(2)[OF hk_lo hk_hi hm5])
  have h6_bounds:
    "0 < vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20)
     \<and> vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20) < 1"
    by (rule kobalt_50c_qudit_aperture_window(4)[OF hk_lo hk_hi h6])
  show "vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20) < 1"
    by (rule conjunct2[OF h6_bounds])
  show "vortex_disk_overlap (vortex_peak_radius 7 k_trans_kobalt_45_rat) (3 / 20)
        < vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20)"
    by (rule kobalt_50c_qudit_aperture_window(5)[OF hk_lo hk_hi h6 h67])
qed

(* =========================================================================
   BAUSTEIN 2 VON 5:
     2.1 Endliche Ring-Spiegelalgebra ring_mirror N w = (N - w) mod N
     2.2 Paritaetszerlegung (ring_even_part / ring_odd_part), Summen-Nullgesetz
         & exakte L2-Orthogonalitaet ohne Kanal-Uebersprechen
     2.3 Norm-Positivitaet aus Einzelknoten-Zeugen, antipodale Vorzeichentrennung
         & Spezialisierung auf das 32-Punkte-Winkelgitter aus Spintronic.py
   ========================================================================= *)

(* --- 2.1 Ring-Spiegelindex, Involution, Fixpunkte & Summeninvarianz --- *)

definition ring_mirror :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ring_mirror N w = (N - w) mod N"

lemma ring_mirror_zero:
  fixes N :: nat
  shows "ring_mirror N 0 = 0"
  unfolding ring_mirror_def by simp

lemma ring_mirror_if_eval:
  fixes N w :: nat
  assumes hw: "w < N"
  shows "ring_mirror N w = (if w = 0 then 0 else N - w)"
proof (cases "w = 0")
  case True
  show ?thesis
    unfolding ring_mirror_def True by simp
next
  case False
  have h_diff_lt: "N - w < N"
    using hw False by linarith
  have h_mod: "(N - w) mod N = N - w"
    by (rule mod_less[OF h_diff_lt])
  have h_if: "(if w = 0 then 0 else N - w) = N - w"
    by (rule if_not_P[OF False])
  show ?thesis
    unfolding ring_mirror_def h_mod h_if ..
qed

lemma ring_mirror_lt:
  fixes N w :: nat
  assumes hw: "w < N"
  shows "ring_mirror N w < N"
proof (cases "w = 0")
  case True
  have hN: "0 < N"
    using hw by linarith
  show ?thesis
    unfolding True ring_mirror_zero by (rule hN)
next
  case False
  have h_eq: "ring_mirror N w = (if w = 0 then 0 else N - w)"
    by (rule ring_mirror_if_eval[OF hw])
  have h_if: "(if w = 0 then 0 else N - w) = N - w"
    by (rule if_not_P[OF False])
  show ?thesis
    unfolding h_eq h_if using hw False by linarith
qed

lemma ring_mirror_involutive:
  fixes N w :: nat
  assumes hw: "w < N"
  shows "ring_mirror N (ring_mirror N w) = w"
proof (cases "w = 0")
  case True
  show ?thesis
    unfolding True ring_mirror_zero ..
next
  case False
  have h1_raw: "ring_mirror N w = (if w = 0 then 0 else N - w)"
    by (rule ring_mirror_if_eval[OF hw])
  have h1_if: "(if w = 0 then 0 else N - w) = N - w"
    by (rule if_not_P[OF False])
  have h1: "ring_mirror N w = N - w"
    unfolding h1_raw h1_if ..
  have h_sub_lt: "N - w < N"
    using hw False by linarith
  have h_sub_nz: "N - w \<noteq> 0"
    using hw by linarith
  have h2_raw: "ring_mirror N (N - w) = (if N - w = 0 then 0 else N - (N - w))"
    by (rule ring_mirror_if_eval[OF h_sub_lt])
  have h2_if: "(if N - w = 0 then 0 else N - (N - w)) = N - (N - w)"
    by (rule if_not_P[OF h_sub_nz])
  have h_sub_sub: "N - (N - w) = w"
    using hw by linarith
  show ?thesis
    unfolding h1 h2_raw h2_if by (rule h_sub_sub)
qed

lemma ring_mirror_fixed_points:
  fixes N w :: nat
  assumes hw: "w < N"
  shows "(ring_mirror N w = w) \<longleftrightarrow> (w = 0 \<or> 2 * w = N)"
proof (cases "w = 0")
  case True
  show ?thesis
    unfolding True ring_mirror_zero by simp
next
  case False
  have h1_raw: "ring_mirror N w = (if w = 0 then 0 else N - w)"
    by (rule ring_mirror_if_eval[OF hw])
  have h1_if: "(if w = 0 then 0 else N - w) = N - w"
    by (rule if_not_P[OF False])
  have h1: "ring_mirror N w = N - w"
    unfolding h1_raw h1_if ..
  show ?thesis
  proof
    assume "ring_mirror N w = w"
    then have "N - w = w"
      unfolding h1 .
    then have "2 * w = N"
      using hw by linarith
    then show "w = 0 \<or> 2 * w = N"
      by (rule disjI2)
  next
    assume h_disj: "w = 0 \<or> 2 * w = N"
    have "2 * w = N"
      using h_disj False by simp
    then have "N - w = w"
      by linarith
    then show "ring_mirror N w = w"
      unfolding h1 .
  qed
qed

lemma involutive_on_imp_bij_betw:
  fixes f :: "'a \<Rightarrow> 'a"
    and A :: "'a set"
  assumes h_closed: "\<And>x. x \<in> A \<Longrightarrow> f x \<in> A"
    and h_inv: "\<And>x. x \<in> A \<Longrightarrow> f (f x) = x"
  shows "bij_betw f A A"
proof -
  have h_inj: "inj_on f A"
  proof (rule inj_onI)
    fix x y :: 'a
    assume hx: "x \<in> A" and hy: "y \<in> A" and h_eq: "f x = f y"
    have "x = f (f x)"
      using h_inv[OF hx] by (rule sym)
    also have "... = f (f y)"
      unfolding h_eq ..
    also have "... = y"
      by (rule h_inv[OF hy])
    finally show "x = y" .
  qed
  have h_img: "f ` A = A"
  proof (rule set_eqI)
    fix y :: 'a
    show "(y \<in> f ` A) \<longleftrightarrow> (y \<in> A)"
    proof
      assume "y \<in> f ` A"
      then obtain x where hx: "x \<in> A" and hy_eq: "y = f x"
        by blast
      show "y \<in> A"
        unfolding hy_eq by (rule h_closed[OF hx])
    next
      assume hy: "y \<in> A"
      have hfy: "f y \<in> A"
        by (rule h_closed[OF hy])
      have hy_eq: "y = f (f y)"
        using h_inv[OF hy] by (rule sym)
      show "y \<in> f ` A"
        using hfy hy_eq by blast
    qed
  qed
  show ?thesis
    unfolding bij_betw_def by (rule conjI[OF h_inj h_img])
qed

lemma ring_mirror_bij_betw:
  fixes N :: nat
  shows "bij_betw (ring_mirror N) {..<N} {..<N}"
proof (rule involutive_on_imp_bij_betw)
  fix w :: nat
  assume "w \<in> {..<N}"
  then have hw: "w < N" by simp
  have "ring_mirror N w < N"
    by (rule ring_mirror_lt[OF hw])
  then show "ring_mirror N w \<in> {..<N}" by simp
next
  fix w :: nat
  assume "w \<in> {..<N}"
  then have hw: "w < N" by simp
  show "ring_mirror N (ring_mirror N w) = w"
    by (rule ring_mirror_involutive[OF hw])
qed

lemma ring_mirror_sum_invariance:
  fixes N :: nat
    and g :: "nat \<Rightarrow> 'a :: comm_monoid_add"
  shows "(\<Sum>w < N. g (ring_mirror N w)) = (\<Sum>w < N. g w)"
  by (rule sum.reindex_bij_betw[OF ring_mirror_bij_betw])

(* --- 2.2 Spiegel-Paritaetszerlegung, Summen-Nullgesetz & L2-Orthogonalitaet --- *)

lemma real_half_identities:
  fixes a b :: real
  shows "(1 / 2) * (a + b) + (1 / 2) * (a - b) = a"
    and "(1 / 2) * (a + a) = a"
    and "(1 / 2) * (b - a) = - ((1 / 2) * (a - b))"
    and "(1 / 2) * (a - (- a)) = a"
proof -
  have h_two_a: "a + a = 2 * a"
    by linarith
  have h_div2: "(2 * a) / 2 = a"
    by simp
  have h_half_mul: "\<And>x :: real. (1 / 2) * x = x / 2"
    by simp

  show h_aa: "(1 / 2) * (a + a) = a"
    unfolding h_half_mul h_two_a by (rule h_div2)

  have h_pm_sum: "(a + b) + (a - b) = 2 * a"
    by linarith
  have "(1 / 2) * (a + b) + (1 / 2) * (a - b) = (a + b) / 2 + (a - b) / 2"
    unfolding h_half_mul ..
  also have "... = ((a + b) + (a - b)) / 2"
    by (rule add_divide_distrib[symmetric])
  also have "... = (2 * a) / 2"
    unfolding h_pm_sum ..
  also have "... = a"
    by (rule h_div2)
  finally show "(1 / 2) * (a + b) + (1 / 2) * (a - b) = a" .

  have h_ba: "b - a = - (a - b)"
    by linarith
  show "(1 / 2) * (b - a) = - ((1 / 2) * (a - b))"
    unfolding h_ba by (rule mult_minus_right)

  have h_ama: "a - (- a) = a + a"
    by simp
  show "(1 / 2) * (a - (- a)) = a"
    unfolding h_ama by (rule h_aa)
qed

definition ring_even_part :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "ring_even_part N f w = (1 / 2) * (f w + f (ring_mirror N w))"

definition ring_odd_part :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "ring_odd_part N f w = (1 / 2) * (f w - f (ring_mirror N w))"

definition ring_inner_prod :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "ring_inner_prod N f g = (\<Sum>w < N. f w * g w)"

definition ring_norm_sq :: "nat \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "ring_norm_sq N f = ring_inner_prod N f f"

lemma ring_even_odd_pointwise_props:
  fixes N w :: nat
    and f :: "nat \<Rightarrow> real"
  shows "ring_even_part N f w + ring_odd_part N f w = f w"
    and "w < N \<Longrightarrow> ring_even_part N f (ring_mirror N w) = ring_even_part N f w"
    and "w < N \<Longrightarrow> ring_odd_part N f (ring_mirror N w) = - ring_odd_part N f w"
    and "ring_mirror N w = w \<Longrightarrow> ring_odd_part N f w = 0"
proof -
  show "ring_even_part N f w + ring_odd_part N f w = f w"
    unfolding ring_even_part_def ring_odd_part_def
    by (rule real_half_identities(1))

  show "w < N \<Longrightarrow> ring_even_part N f (ring_mirror N w) = ring_even_part N f w"
  proof -
    assume hw: "w < N"
    have h_inv: "ring_mirror N (ring_mirror N w) = w"
      by (rule ring_mirror_involutive[OF hw])
    show "ring_even_part N f (ring_mirror N w) = ring_even_part N f w"
      unfolding ring_even_part_def h_inv add.commute[of "f (ring_mirror N w)" "f w"] ..
  qed

  show "w < N \<Longrightarrow> ring_odd_part N f (ring_mirror N w) = - ring_odd_part N f w"
  proof -
    assume hw: "w < N"
    have h_inv: "ring_mirror N (ring_mirror N w) = w"
      by (rule ring_mirror_involutive[OF hw])
    show "ring_odd_part N f (ring_mirror N w) = - ring_odd_part N f w"
      unfolding ring_odd_part_def h_inv
      by (rule real_half_identities(3))
  qed

  show "ring_mirror N w = w \<Longrightarrow> ring_odd_part N f w = 0"
  proof -
    assume h_fix: "ring_mirror N w = w"
    show "ring_odd_part N f w = 0"
      unfolding ring_odd_part_def h_fix by simp
  qed
qed

lemma ring_even_odd_projection_idempotent:
  fixes N w :: nat
    and u v :: "nat \<Rightarrow> real"
  shows "u (ring_mirror N w) = u w \<Longrightarrow> ring_even_part N u w = u w \<and> ring_odd_part N u w = 0"
    and "v (ring_mirror N w) = - v w \<Longrightarrow> ring_even_part N v w = 0 \<and> ring_odd_part N v w = v w"
proof -
  show "u (ring_mirror N w) = u w \<Longrightarrow> ring_even_part N u w = u w \<and> ring_odd_part N u w = 0"
  proof -
    assume hu: "u (ring_mirror N w) = u w"
    have h1: "ring_even_part N u w = u w"
      unfolding ring_even_part_def hu by (rule real_half_identities(2))
    have h2: "ring_odd_part N u w = 0"
      unfolding ring_odd_part_def hu by simp
    show "ring_even_part N u w = u w \<and> ring_odd_part N u w = 0"
      by (rule conjI[OF h1 h2])
  qed

  show "v (ring_mirror N w) = - v w \<Longrightarrow> ring_even_part N v w = 0 \<and> ring_odd_part N v w = v w"
  proof -
    assume hv: "v (ring_mirror N w) = - v w"
    have h1: "ring_even_part N v w = 0"
      unfolding ring_even_part_def hv by simp
    have h2: "ring_odd_part N v w = v w"
      unfolding ring_odd_part_def hv by (rule real_half_identities(4))
    show "ring_even_part N v w = 0 \<and> ring_odd_part N v w = v w"
      by (rule conjI[OF h1 h2])
  qed
qed

theorem ring_odd_part_sum_zero:
  fixes N :: nat
    and f :: "nat \<Rightarrow> real"
  shows "(\<Sum>w < N. ring_odd_part N f w) = 0"
    and "(\<Sum>w < N. ring_even_part N f w) = (\<Sum>w < N. f w)"
proof -
  have h_mir_eq: "(\<Sum>w < N. f (ring_mirror N w)) = (\<Sum>w < N. f w)"
    by (rule ring_mirror_sum_invariance[where N = N and g = f])

  have h_odd_sum:
    "(\<Sum>w < N. ring_odd_part N f w)
     = (1 / 2) * ((\<Sum>w < N. f w) - (\<Sum>w < N. f (ring_mirror N w)))"
  proof -
    have "(\<Sum>w < N. ring_odd_part N f w)
          = (\<Sum>w < N. (1 / 2) * (f w - f (ring_mirror N w)))"
      unfolding ring_odd_part_def ..
    also have "... = (1 / 2) * (\<Sum>w < N. f w - f (ring_mirror N w))"
      by (rule sum_distrib_left[symmetric])
    also have "... = (1 / 2) * ((\<Sum>w < N. f w) - (\<Sum>w < N. f (ring_mirror N w)))"
      unfolding sum_subtractf ..
    finally show ?thesis .
  qed
  show h_odd0: "(\<Sum>w < N. ring_odd_part N f w) = 0"
    unfolding h_odd_sum h_mir_eq by simp

  have h_decomp_sum:
    "(\<Sum>w < N. f w) = (\<Sum>w < N. ring_even_part N f w + ring_odd_part N f w)"
  proof (rule sum.cong[OF refl])
    fix w :: nat
    have "ring_even_part N f w + ring_odd_part N f w = f w"
      by (rule ring_even_odd_pointwise_props(1)[where N = N and f = f and w = w])
    then show "f w = ring_even_part N f w + ring_odd_part N f w"
      by (rule sym)
  qed
  have "(\<Sum>w < N. f w)
        = (\<Sum>w < N. ring_even_part N f w) + (\<Sum>w < N. ring_odd_part N f w)"
    unfolding h_decomp_sum by (rule sum.distrib)
  also have "... = (\<Sum>w < N. ring_even_part N f w)"
    unfolding h_odd0 by simp
  finally show "(\<Sum>w < N. ring_even_part N f w) = (\<Sum>w < N. f w)"
    by (rule sym)
qed

lemma ring_inner_prod_commute:
  fixes N :: nat
    and u v :: "nat \<Rightarrow> real"
  shows "ring_inner_prod N u v = ring_inner_prod N v u"
  unfolding ring_inner_prod_def
proof (rule sum.cong[OF refl])
  fix w :: nat
  show "u w * v w = v w * u w"
    by (rule mult.commute)
qed

lemma ring_mirror_even_odd_orthogonal:
  fixes N :: nat
    and u v :: "nat \<Rightarrow> real"
  assumes h_even: "\<And>w. w < N \<Longrightarrow> u (ring_mirror N w) = u w"
    and h_odd:  "\<And>w. w < N \<Longrightarrow> v (ring_mirror N w) = - v w"
  shows "ring_inner_prod N u v = 0"
proof -
  have h_reidx:
    "(\<Sum>w < N. u (ring_mirror N w) * v (ring_mirror N w)) = (\<Sum>w < N. u w * v w)"
    by (rule ring_mirror_sum_invariance[where N = N and g = "\<lambda>w. u w * v w"])
  have "(\<Sum>w < N. u w * v w) + (\<Sum>w < N. u w * v w)
        = (\<Sum>w < N. u w * v w) + (\<Sum>w < N. u (ring_mirror N w) * v (ring_mirror N w))"
    unfolding h_reidx ..
  also have "... = (\<Sum>w < N. u w * v w + u (ring_mirror N w) * v (ring_mirror N w))"
    by (rule sum.distrib[symmetric])
  also have "... = (\<Sum>w < N. 0)"
  proof (rule sum.cong[OF refl])
    fix w :: nat
    assume "w \<in> {..<N}"
    then have hw: "w < N" by simp
    have hu: "u (ring_mirror N w) = u w"
      by (rule h_even[OF hw])
    have hv: "v (ring_mirror N w) = - v w"
      by (rule h_odd[OF hw])
    show "u w * v w + u (ring_mirror N w) * v (ring_mirror N w) = 0"
      unfolding hu hv by simp
  qed
  also have "... = 0"
    by simp
  finally have h_two_S: "(\<Sum>w < N. u w * v w) + (\<Sum>w < N. u w * v w) = 0" .
  show ?thesis
    unfolding ring_inner_prod_def using h_two_S by linarith
qed

theorem ring_even_odd_inner_prod_split:
  fixes N :: nat
    and f g :: "nat \<Rightarrow> real"
  shows "ring_inner_prod N (ring_even_part N f) (ring_odd_part N g) = 0"
    and "ring_inner_prod N (ring_odd_part N f) (ring_even_part N g) = 0"
    and "ring_inner_prod N f g
         = ring_inner_prod N (ring_even_part N f) (ring_even_part N g)
           + ring_inner_prod N (ring_odd_part N f) (ring_odd_part N g)"
proof -
  show h_orth1: "ring_inner_prod N (ring_even_part N f) (ring_odd_part N g) = 0"
  proof (rule ring_mirror_even_odd_orthogonal)
    fix w :: nat
    assume hw: "w < N"
    show "ring_even_part N f (ring_mirror N w) = ring_even_part N f w"
      by (rule ring_even_odd_pointwise_props(2)[OF hw])
  next
    fix w :: nat
    assume hw: "w < N"
    show "ring_odd_part N g (ring_mirror N w) = - ring_odd_part N g w"
      by (rule ring_even_odd_pointwise_props(3)[OF hw])
  qed

  have h_orth2_rev: "ring_inner_prod N (ring_even_part N g) (ring_odd_part N f) = 0"
  proof (rule ring_mirror_even_odd_orthogonal)
    fix w :: nat
    assume hw: "w < N"
    show "ring_even_part N g (ring_mirror N w) = ring_even_part N g w"
      by (rule ring_even_odd_pointwise_props(2)[OF hw])
  next
    fix w :: nat
    assume hw: "w < N"
    show "ring_odd_part N f (ring_mirror N w) = - ring_odd_part N f w"
      by (rule ring_even_odd_pointwise_props(3)[OF hw])
  qed
  show h_orth2: "ring_inner_prod N (ring_odd_part N f) (ring_even_part N g) = 0"
    unfolding ring_inner_prod_commute[where N = N and u = "ring_odd_part N f" and v = "ring_even_part N g"]
    by (rule h_orth2_rev)

  have h_fg_expand:
    "(\<Sum>w < N. f w * g w)
     = (\<Sum>w < N. (ring_even_part N f w * ring_even_part N g w
                  + ring_odd_part N f w * ring_odd_part N g w)
                + (ring_even_part N f w * ring_odd_part N g w
                  + ring_odd_part N f w * ring_even_part N g w))"
  proof (rule sum.cong[OF refl])
    fix w :: nat
    have hf: "f w = ring_even_part N f w + ring_odd_part N f w"
      using ring_even_odd_pointwise_props(1)[where N = N and f = f and w = w] by (rule sym)
    have hg: "g w = ring_even_part N g w + ring_odd_part N g w"
      using ring_even_odd_pointwise_props(1)[where N = N and f = g and w = w] by (rule sym)
    have "f w * g w
          = (ring_even_part N f w + ring_odd_part N f w)
            * (ring_even_part N g w + ring_odd_part N g w)"
      unfolding hf hg ..
    also have "... = (ring_even_part N f w * ring_even_part N g w
                      + ring_odd_part N f w * ring_odd_part N g w)
                     + (ring_even_part N f w * ring_odd_part N g w
                      + ring_odd_part N f w * ring_even_part N g w)"
      by (simp only: distrib_left distrib_right add.assoc add.commute add.left_commute)
    finally show "f w * g w
          = (ring_even_part N f w * ring_even_part N g w
             + ring_odd_part N f w * ring_odd_part N g w)
            + (ring_even_part N f w * ring_odd_part N g w
             + ring_odd_part N f w * ring_even_part N g w)" .
  qed

  have "ring_inner_prod N f g
        = (\<Sum>w < N. (ring_even_part N f w * ring_even_part N g w
                     + ring_odd_part N f w * ring_odd_part N g w)
                   + (ring_even_part N f w * ring_odd_part N g w
                     + ring_odd_part N f w * ring_even_part N g w))"
    unfolding ring_inner_prod_def by (rule h_fg_expand)
  also have "... = (\<Sum>w < N. ring_even_part N f w * ring_even_part N g w
                      + ring_odd_part N f w * ring_odd_part N g w)
                   + (\<Sum>w < N. ring_even_part N f w * ring_odd_part N g w
                      + ring_odd_part N f w * ring_even_part N g w)"
    by (rule sum.distrib)
  also have "... = ((\<Sum>w < N. ring_even_part N f w * ring_even_part N g w)
                    + (\<Sum>w < N. ring_odd_part N f w * ring_odd_part N g w))
                   + ((\<Sum>w < N. ring_even_part N f w * ring_odd_part N g w)
                    + (\<Sum>w < N. ring_odd_part N f w * ring_even_part N g w))"
    unfolding sum.distrib ..
  also have "... = (ring_inner_prod N (ring_even_part N f) (ring_even_part N g)
                    + ring_inner_prod N (ring_odd_part N f) (ring_odd_part N g))
                   + (ring_inner_prod N (ring_even_part N f) (ring_odd_part N g)
                    + ring_inner_prod N (ring_odd_part N f) (ring_even_part N g))"
    unfolding ring_inner_prod_def ..
  also have "... = ring_inner_prod N (ring_even_part N f) (ring_even_part N g)
                   + ring_inner_prod N (ring_odd_part N f) (ring_odd_part N g)"
    unfolding h_orth1 h_orth2 by simp
  finally show "ring_inner_prod N f g
                = ring_inner_prod N (ring_even_part N f) (ring_even_part N g)
                  + ring_inner_prod N (ring_odd_part N f) (ring_odd_part N g)" .
qed

corollary ring_pythagoras_norm_sq:
  fixes N :: nat
    and f :: "nat \<Rightarrow> real"
  shows "ring_norm_sq N f
         = ring_norm_sq N (ring_even_part N f) + ring_norm_sq N (ring_odd_part N f)"
  unfolding ring_norm_sq_def
  by (rule ring_even_odd_inner_prod_split(3))

(* --- 2.3 Norm-Positivitaet, Vorzeichen-Korrelator & 32-Punkte-Ring-Zertifikat --- *)

lemma real_prod_self_nonneg_and_pos:
  fixes a :: real
  shows "0 \<le> a * a"
    and "a \<noteq> 0 \<Longrightarrow> 0 < a * a"
proof -
  show "0 \<le> a * a"
  proof (cases "0 \<le> a")
    case True
    show ?thesis by (rule mult_nonneg_nonneg[OF True True])
  next
    case False
    have h_neg: "0 \<le> - a" using False by linarith
    have "0 \<le> (- a) * (- a)" by (rule mult_nonneg_nonneg[OF h_neg h_neg])
    then show ?thesis by simp
  qed

  show "a \<noteq> 0 \<Longrightarrow> 0 < a * a"
  proof -
    assume h_nz: "a \<noteq> 0"
    show "0 < a * a"
    proof (cases "0 < a")
      case True
      show ?thesis by (rule mult_pos_pos[OF True True])
    next
      case False
      have h_neg_pos: "0 < - a" using h_nz False by linarith
      have "0 < (- a) * (- a)" by (rule mult_pos_pos[OF h_neg_pos h_neg_pos])
      then show ?thesis by simp
    qed
  qed
qed

lemma ring_norm_sq_nonneg_and_witness_pos:
  fixes N wk :: nat
    and f :: "nat \<Rightarrow> real"
  shows "0 \<le> ring_norm_sq N f"
    and "\<lbrakk>wk < N; f wk \<noteq> 0\<rbrakk> \<Longrightarrow> 0 < ring_norm_sq N f"
proof -
  show "0 \<le> ring_norm_sq N f"
    unfolding ring_norm_sq_def ring_inner_prod_def
  proof (rule sum_nonneg)
    fix w :: nat
    show "0 \<le> f w * f w"
      by (rule real_prod_self_nonneg_and_pos(1))
  qed

  show "\<lbrakk>wk < N; f wk \<noteq> 0\<rbrakk> \<Longrightarrow> 0 < ring_norm_sq N f"
  proof -
    assume hwk: "wk < N" and h_nz: "f wk \<noteq> 0"
    have h_fin: "finite {..<N}" by simp
    have h_in: "wk \<in> {..<N}" using hwk by simp
    have h_split:
      "(\<Sum>w < N. f w * f w) = f wk * f wk + (\<Sum>w \<in> {..<N} - {wk}. f w * f w)"
      by (rule sum.remove[OF h_fin h_in])
    have h_wk_pos: "0 < f wk * f wk"
      by (rule real_prod_self_nonneg_and_pos(2)[OF h_nz])
    have h_rest_nn: "0 \<le> (\<Sum>w \<in> {..<N} - {wk}. f w * f w)"
    proof (rule sum_nonneg)
      fix w :: nat
      show "0 \<le> f w * f w"
        by (rule real_prod_self_nonneg_and_pos(1))
    qed
    show "0 < ring_norm_sq N f"
      unfolding ring_norm_sq_def ring_inner_prod_def h_split
      using h_wk_pos h_rest_nn by linarith
  qed
qed

lemma ring_inner_prod_scale_left:
  fixes N :: nat
    and c :: real
    and f g :: "nat \<Rightarrow> real"
  shows "ring_inner_prod N (\<lambda>w. c * f w) g = c * ring_inner_prod N f g"
proof -
  have "ring_inner_prod N (\<lambda>w. c * f w) g = (\<Sum>w < N. c * (f w * g w))"
  proof (unfold ring_inner_prod_def, rule sum.cong[OF refl])
    fix w :: nat
    show "(c * f w) * g w = c * (f w * g w)"
      by (simp only: mult.assoc)
  qed
  also have "... = c * (\<Sum>w < N. f w * g w)"
    by (rule sum_distrib_left[symmetric])
  also have "... = c * ring_inner_prod N f g"
    unfolding ring_inner_prod_def ..
  finally show ?thesis .
qed

lemma ring_antipodal_inner_prod_sign:
  fixes N wk :: nat
    and ref :: "nat \<Rightarrow> real"
    and c_pos c_neg :: real
  assumes hwk: "wk < N"
    and h_nz: "ref wk \<noteq> 0"
    and hc_pos: "0 < c_pos"
    and hc_neg: "0 < c_neg"
  shows "ring_inner_prod N (\<lambda>w. c_pos * ref w) ref = c_pos * ring_norm_sq N ref"
    and "ring_inner_prod N (\<lambda>w. (- c_neg) * ref w) ref = (- c_neg) * ring_norm_sq N ref"
    and "0 < ring_inner_prod N (\<lambda>w. c_pos * ref w) ref"
    and "ring_inner_prod N (\<lambda>w. (- c_neg) * ref w) ref < 0"
proof -
  show h_eq_p: "ring_inner_prod N (\<lambda>w. c_pos * ref w) ref = c_pos * ring_norm_sq N ref"
    unfolding ring_norm_sq_def
    by (rule ring_inner_prod_scale_left[where N = N and c = c_pos and f = ref and g = ref])
  show h_eq_m: "ring_inner_prod N (\<lambda>w. (- c_neg) * ref w) ref = (- c_neg) * ring_norm_sq N ref"
    unfolding ring_norm_sq_def
    by (rule ring_inner_prod_scale_left[where N = N and c = "- c_neg" and f = ref and g = ref])

  have h_norm_pos: "0 < ring_norm_sq N ref"
    by (rule ring_norm_sq_nonneg_and_witness_pos(2)[where N = N and wk = wk and f = ref, OF hwk h_nz])
  show "0 < ring_inner_prod N (\<lambda>w. c_pos * ref w) ref"
    unfolding h_eq_p by (rule mult_pos_pos[OF hc_pos h_norm_pos])
  have h_mneg: "- c_neg < 0"
    using hc_neg by linarith
  show "ring_inner_prod N (\<lambda>w. (- c_neg) * ref w) ref < 0"
    unfolding h_eq_m by (rule mult_neg_pos[OF h_mneg h_norm_pos])
qed

corollary spintronic_32pt_ring_mirror_cert:
  fixes f g :: "nat \<Rightarrow> real"
  shows "ring_mirror 32 0 = 0 \<and> ring_mirror 32 16 = 16"
    and "ring_mirror 32 4 = 28 \<and> ring_mirror 32 8 = 24"
    and "ring_odd_part 32 f 0 = 0 \<and> ring_odd_part 32 f 16 = 0"
    and "(\<Sum>w < 32. ring_odd_part 32 f w) = 0"
    and "ring_inner_prod 32 (ring_even_part 32 f) (ring_odd_part 32 g) = 0"
    and "ring_norm_sq 32 f
         = ring_norm_sq 32 (ring_even_part 32 f) + ring_norm_sq 32 (ring_odd_part 32 f)"
proof -
  have hm0: "ring_mirror 32 0 = 0"
    unfolding ring_mirror_def by simp
  have hm16: "ring_mirror 32 16 = 16"
    unfolding ring_mirror_def by simp
  show "ring_mirror 32 0 = 0 \<and> ring_mirror 32 16 = 16"
    by (rule conjI[OF hm0 hm16])

  have hm4: "ring_mirror 32 4 = 28"
    unfolding ring_mirror_def by simp
  have hm8: "ring_mirror 32 8 = 24"
    unfolding ring_mirror_def by simp
  show "ring_mirror 32 4 = 28 \<and> ring_mirror 32 8 = 24"
    by (rule conjI[OF hm4 hm8])

  have ho0: "ring_odd_part 32 f 0 = 0"
    by (rule ring_even_odd_pointwise_props(4)[where N = 32 and f = f and w = 0, OF hm0])
  have ho16: "ring_odd_part 32 f 16 = 0"
    by (rule ring_even_odd_pointwise_props(4)[where N = 32 and f = f and w = 16, OF hm16])
  show "ring_odd_part 32 f 0 = 0 \<and> ring_odd_part 32 f 16 = 0"
    by (rule conjI[OF ho0 ho16])

  show "(\<Sum>w < 32. ring_odd_part 32 f w) = 0"
    by (rule ring_odd_part_sum_zero(1)[where N = 32 and f = f])
  show "ring_inner_prod 32 (ring_even_part 32 f) (ring_odd_part 32 g) = 0"
    by (rule ring_even_odd_inner_prod_split(1)[where N = 32 and f = f and g = g])
  show "ring_norm_sq 32 f
        = ring_norm_sq 32 (ring_even_part 32 f) + ring_norm_sq 32 (ring_odd_part 32 f)"
    by (rule ring_pythagoras_norm_sq[where N = 32 and f = f])
qed

(* =========================================================================
   BAUSTEIN 3 VON 5:
     3.1 Diskrete Winkelgitter-Trigonometrie ring_phi & zeitunabhaengiges
         Zwei-Knoten-Nichtverschwindungslemma (0 < 2 * k_tr_r < pi)
     3.2 Raeumliche update_schild-Paritaet aus Spintronic.py (ell_bessel_sgn,
         Ungerade Moden auf J_even / 1D-Summe vs. Gerade Moden auf 2D-J_odd)
     3.3 Strikte 32-Punkte-Normpositivitaet & antipodale Vorzeichentrennung
         fuer alle OAM-Ordnungen 1 <= m <= 15 + Kobalt-50C-Ringzertifikat
   ========================================================================= *)

(* --- 3.1 Gitter-Kongruenz, Winkelspiegelung & Zwei-Knoten-Trigonometrie --- *)

lemma ring_inner_prod_cong_left:
  fixes N :: nat
    and u ua v :: "nat \<Rightarrow> real"
  assumes h_eq: "\<And>w. w < N \<Longrightarrow> u w = ua w"
  shows "ring_inner_prod N u v = ring_inner_prod N ua v"
  unfolding ring_inner_prod_def
proof (rule sum.cong[OF refl])
  fix w :: nat
  assume "w \<in> {..<N}"
  then have hw: "w < N" by simp
  have hu: "u w = ua w"
    by (rule h_eq[OF hw])
  show "u w * v w = ua w * v w"
    unfolding hu ..
qed

lemma ring_negated_on_grid_inner_prod:
  fixes N :: nat
    and u ref :: "nat \<Rightarrow> real"
  assumes h_neg: "\<And>w. w < N \<Longrightarrow> u w = - ref w"
  shows "ring_inner_prod N u ref = - ring_norm_sq N ref"
proof -
  have h_cong:
    "ring_inner_prod N u ref = ring_inner_prod N (\<lambda>w. (- 1) * ref w) ref"
  proof (rule ring_inner_prod_cong_left)
    fix w :: nat
    assume hw: "w < N"
    have hu: "u w = - ref w"
      by (rule h_neg[OF hw])
    show "u w = (- 1) * ref w"
      unfolding hu by simp
  qed
  have h_sc:
    "ring_inner_prod N (\<lambda>w. (- 1) * ref w) ref = (- 1) * ring_inner_prod N ref ref"
    by (rule ring_inner_prod_scale_left[where N = N and c = "- 1" and f = ref and g = ref])
  show ?thesis
    unfolding h_cong h_sc ring_norm_sq_def by simp
qed

lemma ring_same_on_grid_inner_prod:
  fixes N :: nat
    and u ref :: "nat \<Rightarrow> real"
  assumes h_id: "\<And>w. w < N \<Longrightarrow> u w = ref w"
  shows "ring_inner_prod N u ref = ring_norm_sq N ref"
proof -
  have h_cong: "ring_inner_prod N u ref = ring_inner_prod N ref ref"
    by (rule ring_inner_prod_cong_left[OF h_id])
  show ?thesis
    unfolding h_cong ring_norm_sq_def ..
qed

lemma ring_norm_sq_pos_from_two_candidates:
  fixes N wa wb :: nat
    and f :: "nat \<Rightarrow> real"
  assumes hwa: "wa < N"
    and hwb: "wb < N"
    and h_or: "f wa \<noteq> 0 \<or> f wb \<noteq> 0"
  shows "0 < ring_norm_sq N f"
proof (rule disjE[OF h_or])
  assume h_fa: "f wa \<noteq> 0"
  show "0 < ring_norm_sq N f"
    by (rule ring_norm_sq_nonneg_and_witness_pos(2)[where N = N and wk = wa and f = f, OF hwa h_fa])
next
  assume h_fb: "f wb \<noteq> 0"
  show "0 < ring_norm_sq N f"
    by (rule ring_norm_sq_nonneg_and_witness_pos(2)[where N = N and wk = wb and f = f, OF hwb h_fb])
qed

lemma ring_scaled_mirror_even_odd_and_sum:
  fixes N w :: nat
    and s :: real
    and f :: "nat \<Rightarrow> real"
  shows "(\<Sum>u < N. s * f (ring_mirror N u)) = s * (\<Sum>u < N. f u)"
    and "w < N \<Longrightarrow> ring_even_part N (\<lambda>u. s * f (ring_mirror N u)) w = s * ring_even_part N f w"
    and "w < N \<Longrightarrow> ring_odd_part N (\<lambda>u. s * f (ring_mirror N u)) w = (- s) * ring_odd_part N f w"
proof -
  have h_mir_sum: "(\<Sum>u < N. f (ring_mirror N u)) = (\<Sum>u < N. f u)"
    by (rule ring_mirror_sum_invariance[where N = N and g = f])
  have "(\<Sum>u < N. s * f (ring_mirror N u)) = s * (\<Sum>u < N. f (ring_mirror N u))"
    by (rule sum_distrib_left[symmetric])
  also have "... = s * (\<Sum>u < N. f u)"
    unfolding h_mir_sum ..
  finally show "(\<Sum>u < N. s * f (ring_mirror N u)) = s * (\<Sum>u < N. f u)" .

  show "w < N \<Longrightarrow> ring_even_part N (\<lambda>u. s * f (ring_mirror N u)) w = s * ring_even_part N f w"
  proof -
    assume hw: "w < N"
    have h_inv: "ring_mirror N (ring_mirror N w) = w"
      by (rule ring_mirror_involutive[OF hw])
    have h_fac:
      "s * f (ring_mirror N w) + s * f w = s * (f w + f (ring_mirror N w))"
    proof -
      have "s * f (ring_mirror N w) + s * f w = s * (f (ring_mirror N w) + f w)"
        by (rule distrib_left[symmetric])
      also have "... = s * (f w + f (ring_mirror N w))"
        unfolding add.commute[of "f (ring_mirror N w)" "f w"] ..
      finally show ?thesis .
    qed
    have "ring_even_part N (\<lambda>u. s * f (ring_mirror N u)) w
          = (1 / 2) * (s * f (ring_mirror N w) + s * f w)"
      unfolding ring_even_part_def h_inv ..
    also have "... = (1 / 2) * (s * (f w + f (ring_mirror N w)))"
      unfolding h_fac ..
    also have "... = s * ((1 / 2) * (f w + f (ring_mirror N w)))"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = s * ring_even_part N f w"
      unfolding ring_even_part_def ..
    finally show "ring_even_part N (\<lambda>u. s * f (ring_mirror N u)) w = s * ring_even_part N f w" .
  qed

  show "w < N \<Longrightarrow> ring_odd_part N (\<lambda>u. s * f (ring_mirror N u)) w = (- s) * ring_odd_part N f w"
  proof -
    assume hw: "w < N"
    have h_inv: "ring_mirror N (ring_mirror N w) = w"
      by (rule ring_mirror_involutive[OF hw])
    have h_fac:
      "s * f (ring_mirror N w) - s * f w = s * (f (ring_mirror N w) - f w)"
      by (rule right_diff_distrib[symmetric])
    have h_swap:
      "(1 / 2) * (f (ring_mirror N w) - f w) = - ((1 / 2) * (f w - f (ring_mirror N w)))"
      by (rule real_half_identities(3))
    have "ring_odd_part N (\<lambda>u. s * f (ring_mirror N u)) w
          = (1 / 2) * (s * f (ring_mirror N w) - s * f w)"
      unfolding ring_odd_part_def h_inv ..
    also have "... = (1 / 2) * (s * (f (ring_mirror N w) - f w))"
      unfolding h_fac ..
    also have "... = s * ((1 / 2) * (f (ring_mirror N w) - f w))"
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = s * (- ring_odd_part N f w)"
      unfolding ring_odd_part_def[symmetric] h_swap ..
    also have "... = (- s) * ring_odd_part N f w"
      by simp
    finally show "ring_odd_part N (\<lambda>u. s * f (ring_mirror N u)) w = (- s) * ring_odd_part N f w" .
  qed
qed

definition ring_phi :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "ring_phi N w = (2 * pi * real w) / real N"

lemma ring_phi_mirror_eval:
  fixes N w :: nat
  shows "ring_phi N 0 = 0"
    and "\<lbrakk>0 < w; w < N\<rbrakk> \<Longrightarrow> ring_phi N (ring_mirror N w) = 2 * pi - ring_phi N w"
proof -
  show "ring_phi N 0 = 0"
    unfolding ring_phi_def by simp

  show "\<lbrakk>0 < w; w < N\<rbrakk> \<Longrightarrow> ring_phi N (ring_mirror N w) = 2 * pi - ring_phi N w"
  proof -
    assume hw_pos: "0 < w" and hw_lt: "w < N"
    have hN_pos: "0 < N"
      using hw_lt by linarith
    have hrN_pos: "(0 :: real) < real N"
      using hN_pos by simp
    have hrN_neq: "real N \<noteq> (0 :: real)"
      using hrN_pos by linarith
    have hw_nz: "w \<noteq> 0"
      using hw_pos by linarith

    have hmir_raw: "ring_mirror N w = (if w = 0 then 0 else N - w)"
      by (rule ring_mirror_if_eval[OF hw_lt])
    have hmir_if: "(if w = 0 then 0 else N - w) = N - w"
      by (rule if_not_P[OF hw_nz])
    have hmir: "ring_mirror N w = N - w"
      unfolding hmir_raw hmir_if ..

    have h_nat_sum: "(N - w) + w = N"
      using hw_lt by linarith
    have "real ((N - w) + w) = real N"
      unfolding h_nat_sum ..
    then have "real (N - w) + real w = real N"
      by simp
    then have h_real_diff: "real (N - w) = real N - real w"
      by linarith

    have h_canc: "((2 * pi) * real N) / real N = 2 * pi"
      by (rule nonzero_mult_div_cancel_right[OF hrN_neq])

    have "ring_phi N (ring_mirror N w) = (2 * pi * (real N - real w)) / real N"
      unfolding hmir ring_phi_def h_real_diff ..
    also have "... = (2 * pi * real N - 2 * pi * real w) / real N"
      unfolding right_diff_distrib ..
    also have "... = (2 * pi * real N) / real N - (2 * pi * real w) / real N"
      by (rule diff_divide_distrib)
    also have "... = 2 * pi - ring_phi N w"
      unfolding h_canc ring_phi_def ..
    finally show "ring_phi N (ring_mirror N w) = 2 * pi - ring_phi N w" .
  qed
qed

lemma sin_cos_two_pi_basic:
  shows "sin (2 * pi) = 0"
    and "cos (2 * pi) = 1"
proof -
  have h2pi: "2 * pi = pi + pi"
    by linarith
  have hs_pi: "sin pi = 0" by simp
  have hc_pi: "cos pi = - 1" by simp

  have "sin (2 * pi) = sin (pi + pi)"
    unfolding h2pi ..
  also have "... = sin pi * cos pi + cos pi * sin pi"
    by (rule sin_add)
  also have "... = 0"
    unfolding hs_pi hc_pi by simp
  finally show "sin (2 * pi) = 0" .

  have "cos (2 * pi) = cos (pi + pi)"
    unfolding h2pi ..
  also have "... = cos pi * cos pi - sin pi * sin pi"
    by (rule cos_add)
  also have "... = 1"
    unfolding hs_pi hc_pi by simp
  finally show "cos (2 * pi) = 1" .
qed

lemma cos_sin_two_pi_nat_eval:
  fixes m :: nat
  shows "cos (real m * (2 * pi)) = 1 \<and> sin (real m * (2 * pi)) = 0"
proof (induct m)
  case 0
  show ?case by simp
next
  case (Suc m)
  have hc_m: "cos (real m * (2 * pi)) = 1"
    by (rule conjunct1[OF Suc])
  have hs_m: "sin (real m * (2 * pi)) = 0"
    by (rule conjunct2[OF Suc])
  have hs_2pi: "sin (2 * pi) = 0"
    by (rule sin_cos_two_pi_basic(1))
  have hc_2pi: "cos (2 * pi) = 1"
    by (rule sin_cos_two_pi_basic(2))
  have h_arg: "real (Suc m) * (2 * pi) = real m * (2 * pi) + 2 * pi"
    by (simp add: algebra_simps)

  have hc_suc: "cos (real (Suc m) * (2 * pi)) = 1"
  proof -
    have "cos (real (Suc m) * (2 * pi)) = cos (real m * (2 * pi) + 2 * pi)"
      unfolding h_arg ..
    also have "... = cos (real m * (2 * pi)) * cos (2 * pi)
                     - sin (real m * (2 * pi)) * sin (2 * pi)"
      by (rule cos_add)
    also have "... = 1"
      unfolding hc_m hs_m hc_2pi hs_2pi by simp
    finally show ?thesis .
  qed

  have hs_suc: "sin (real (Suc m) * (2 * pi)) = 0"
  proof -
    have "sin (real (Suc m) * (2 * pi)) = sin (real m * (2 * pi) + 2 * pi)"
      unfolding h_arg ..
    also have "... = sin (real m * (2 * pi)) * cos (2 * pi)
                     + cos (real m * (2 * pi)) * sin (2 * pi)"
      by (rule sin_add)
    also have "... = 0"
      unfolding hc_m hs_m hc_2pi hs_2pi by simp
    finally show ?thesis .
  qed

  show ?case
    by (rule conjI[OF hc_suc hs_suc])
qed

lemma cos_sin_nat_two_pi_mirror:
  fixes m :: nat
    and x :: real
  shows "cos (real m * (2 * pi - x)) = cos (real m * x)"
    and "sin (real m * (2 * pi - x)) = - sin (real m * x)"
    and "cos (2 * pi - x) = cos x"
proof -
  have h_both: "cos (real m * (2 * pi)) = 1 \<and> sin (real m * (2 * pi)) = 0"
    by (rule cos_sin_two_pi_nat_eval)
  have hc_m: "cos (real m * (2 * pi)) = 1"
    by (rule conjunct1[OF h_both])
  have hs_m: "sin (real m * (2 * pi)) = 0"
    by (rule conjunct2[OF h_both])
  have h_arg: "real m * (2 * pi - x) = real m * (2 * pi) - real m * x"
    by (rule right_diff_distrib)

  show "cos (real m * (2 * pi - x)) = cos (real m * x)"
  proof -
    have "cos (real m * (2 * pi - x)) = cos (real m * (2 * pi) - real m * x)"
      unfolding h_arg ..
    also have "... = cos (real m * (2 * pi)) * cos (real m * x)
                     + sin (real m * (2 * pi)) * sin (real m * x)"
      by (rule cos_diff)
    also have "... = cos (real m * x)"
      unfolding hc_m hs_m by simp
    finally show ?thesis .
  qed

  show "sin (real m * (2 * pi - x)) = - sin (real m * x)"
  proof -
    have "sin (real m * (2 * pi - x)) = sin (real m * (2 * pi) - real m * x)"
      unfolding h_arg ..
    also have "... = sin (real m * (2 * pi)) * cos (real m * x)
                     - cos (real m * (2 * pi)) * sin (real m * x)"
      by (rule sin_diff)
    also have "... = - sin (real m * x)"
      unfolding hc_m hs_m by simp
    finally show ?thesis .
  qed

  have hs_2pi: "sin (2 * pi) = 0"
    by (rule sin_cos_two_pi_basic(1))
  have hc_2pi: "cos (2 * pi) = 1"
    by (rule sin_cos_two_pi_basic(2))
  have "cos (2 * pi - x) = cos (2 * pi) * cos x + sin (2 * pi) * sin x"
    by (rule cos_diff)
  also have "... = cos x"
    unfolding hc_2pi hs_2pi by simp
  finally show "cos (2 * pi - x) = cos x" .
qed

lemma cos_sin_pi_nat_eval:
  fixes m :: nat
  shows "cos (real m * pi) = (- 1) ^ m \<and> sin (real m * pi) = 0"
    and "cos (real m * pi) \<noteq> 0"
proof -
  show h_main: "cos (real m * pi) = (- 1) ^ m \<and> sin (real m * pi) = 0"
  proof (induct m)
    case 0
    show ?case by simp
  next
    case (Suc m)
    have hc_m: "cos (real m * pi) = (- 1) ^ m"
      by (rule conjunct1[OF Suc])
    have hs_m: "sin (real m * pi) = 0"
      by (rule conjunct2[OF Suc])
    have hs_pi: "sin pi = 0" by simp
    have hc_pi: "cos pi = - 1" by simp
    have h_arg: "real (Suc m) * pi = real m * pi + pi"
      by (simp add: algebra_simps)

    have hc_suc: "cos (real (Suc m) * pi) = (- 1) ^ (Suc m)"
    proof -
      have "cos (real (Suc m) * pi) = cos (real m * pi + pi)"
        unfolding h_arg ..
      also have "... = cos (real m * pi) * cos pi - sin (real m * pi) * sin pi"
        by (rule cos_add)
      also have "... = (- 1) ^ (Suc m)"
        unfolding hc_m hs_m hc_pi hs_pi by simp
      finally show ?thesis .
    qed

    have hs_suc: "sin (real (Suc m) * pi) = 0"
    proof -
      have "sin (real (Suc m) * pi) = sin (real m * pi + pi)"
        unfolding h_arg ..
      also have "... = sin (real m * pi) * cos pi + cos (real m * pi) * sin pi"
        by (rule sin_add)
      also have "... = 0"
        unfolding hc_m hs_m hc_pi hs_pi by simp
      finally show ?thesis .
    qed

    show ?case
      by (rule conjI[OF hc_suc hs_suc])
  qed

  have hc_eq: "cos (real m * pi) = (- 1) ^ m"
    by (rule conjunct1[OF h_main])
  show "cos (real m * pi) \<noteq> 0"
    unfolding hc_eq by simp
qed

lemma cos_pi_minus_and_sin_nat_pi_minus:
  fixes m :: nat
    and x :: real
  shows "cos (pi - x) = - cos x"
    and "sin (real m * (pi - x)) = - (((- 1) ^ m) * sin (real m * x))"
proof -
  have hs_pi: "sin pi = 0" by simp
  have hc_pi: "cos pi = - 1" by simp
  have "cos (pi - x) = cos pi * cos x + sin pi * sin x"
    by (rule cos_diff)
  also have "... = - cos x"
    unfolding hc_pi hs_pi by simp
  finally show "cos (pi - x) = - cos x" .

  have h_both: "cos (real m * pi) = (- 1) ^ m \<and> sin (real m * pi) = 0"
    by (rule cos_sin_pi_nat_eval(1))
  have hc_m: "cos (real m * pi) = (- 1) ^ m"
    by (rule conjunct1[OF h_both])
  have hs_m: "sin (real m * pi) = 0"
    by (rule conjunct2[OF h_both])
  have h_arg: "real m * (pi - x) = real m * pi - real m * x"
    by (rule right_diff_distrib)

  have "sin (real m * (pi - x)) = sin (real m * pi - real m * x)"
    unfolding h_arg ..
  also have "... = sin (real m * pi) * cos (real m * x)
                   - cos (real m * pi) * sin (real m * x)"
    by (rule sin_diff)
  also have "... = - (((- 1) ^ m) * sin (real m * x))"
    unfolding hc_m hs_m by simp
  finally show "sin (real m * (pi - x)) = - (((- 1) ^ m) * sin (real m * x))" .
qed

lemma ring_phi_mirror_trig_sym:
  fixes N w m :: nat
  assumes hw: "w < N"
  shows "cos (ring_phi N (ring_mirror N w)) = cos (ring_phi N w)"
    and "cos (real m * ring_phi N (ring_mirror N w)) = cos (real m * ring_phi N w)"
    and "sin (real m * ring_phi N (ring_mirror N w)) = - sin (real m * ring_phi N w)"
proof -
  show "cos (ring_phi N (ring_mirror N w)) = cos (ring_phi N w)"
  proof (cases "w = 0")
    case True
    show ?thesis
      unfolding True ring_mirror_zero ..
  next
    case False
    have hw_pos: "0 < w" using False by linarith
    have h_mir: "ring_phi N (ring_mirror N w) = 2 * pi - ring_phi N w"
      by (rule ring_phi_mirror_eval(2)[OF hw_pos hw])
    show ?thesis
      unfolding h_mir by (rule cos_sin_nat_two_pi_mirror(3))
  qed

  show "cos (real m * ring_phi N (ring_mirror N w)) = cos (real m * ring_phi N w)"
  proof (cases "w = 0")
    case True
    show ?thesis
      unfolding True ring_mirror_zero ..
  next
    case False
    have hw_pos: "0 < w" using False by linarith
    have h_mir: "ring_phi N (ring_mirror N w) = 2 * pi - ring_phi N w"
      by (rule ring_phi_mirror_eval(2)[OF hw_pos hw])
    show ?thesis
      unfolding h_mir by (rule cos_sin_nat_two_pi_mirror(1))
  qed

  show "sin (real m * ring_phi N (ring_mirror N w)) = - sin (real m * ring_phi N w)"
  proof (cases "w = 0")
    case True
    have h_p0: "ring_phi N 0 = 0"
      by (rule ring_phi_mirror_eval(1))
    show ?thesis
      unfolding True ring_mirror_zero h_p0 by simp
  next
    case False
    have hw_pos: "0 < w" using False by linarith
    have h_mir: "ring_phi N (ring_mirror N w) = 2 * pi - ring_phi N w"
      by (rule ring_phi_mirror_eval(2)[OF hw_pos hw])
    show ?thesis
      unfolding h_mir by (rule cos_sin_nat_two_pi_mirror(2))
  qed
qed

lemma sin_or_cos_pair_nonvanishing:
  fixes u v :: real
  assumes h_gt: "0 < u - v"
    and h_lt: "u - v < pi"
  shows "sin u \<noteq> 0 \<or> sin v \<noteq> 0"
    and "cos u \<noteq> 0 \<or> cos v \<noteq> 0"
proof -
  have h_sin_pos: "0 < sin (u - v)"
    by (rule sin_gt_zero[OF h_gt h_lt])
  have h_sin_neq: "sin (u - v) \<noteq> 0"
    using h_sin_pos by linarith
  have h_exp: "sin (u - v) = sin u * cos v - cos u * sin v"
    by (rule sin_diff)

  show "sin u \<noteq> 0 \<or> sin v \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> (sin u \<noteq> 0 \<or> sin v \<noteq> 0)"
    then have hu: "sin u = 0" and hv: "sin v = 0"
      by simp_all
    have "sin (u - v) = 0"
      unfolding h_exp hu hv by simp
    then show False
      using h_sin_neq by simp
  qed

  show "cos u \<noteq> 0 \<or> cos v \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> (cos u \<noteq> 0 \<or> cos v \<noteq> 0)"
    then have hu: "cos u = 0" and hv: "cos v = 0"
      by simp_all
    have "sin (u - v) = 0"
      unfolding h_exp hu hv by simp
    then show False
      using h_sin_neq by simp
  qed
qed

lemma cos_pi_over_16_bounds:
  shows "0 < cos (pi / 16)"
    and "cos (pi / 16) \<le> 1"
proof -
  have h_pi_pos: "0 < pi"
    by (rule pi_gt_zero)
  have h_num7: "8 * pi - pi = 7 * pi"
    by linarith
  have "pi / 2 - pi / 16 = (8 * pi) / 16 - pi / 16"
    by simp
  also have "... = (8 * pi - pi) / 16"
    by (rule diff_divide_distrib[symmetric])
  also have "... = (7 * pi) / 16"
    unfolding h_num7 ..
  finally have h_arg_eq: "pi / 2 - pi / 16 = (7 * pi) / 16" .

  have h7_pos: "0 < 7 * pi"
    using h_pi_pos by linarith
  have h16_pos: "(0 :: real) < 16"
    by simp
  have h_gt: "0 < (7 * pi) / 16"
    by (rule divide_pos_pos[OF h7_pos h16_pos])

  have h7_lt: "7 * pi < 16 * pi"
    using h_pi_pos by linarith
  have h_div_lt: "(7 * pi) / 16 < (16 * pi) / 16"
    by (rule divide_strict_right_mono[OF h7_lt h16_pos])
  have h_16_eq: "(16 * pi) / 16 = pi"
    by simp
  have h_lt_pi: "(7 * pi) / 16 < pi"
    using h_div_lt unfolding h_16_eq .

  have h_sin7_pos: "0 < sin ((7 * pi) / 16)"
    by (rule sin_gt_zero[OF h_gt h_lt_pi])
  have h_spi2: "sin (pi / 2) = 1"
    by simp
  have h_cpi2: "cos (pi / 2) = 0"
    by simp
  have "sin ((7 * pi) / 16) = sin (pi / 2 - pi / 16)"
    unfolding h_arg_eq ..
  also have "... = sin (pi / 2) * cos (pi / 16) - cos (pi / 2) * sin (pi / 16)"
    by (rule sin_diff)
  also have "... = cos (pi / 16)"
    unfolding h_spi2 h_cpi2 by simp
  finally have h_sin_eq_cos: "sin ((7 * pi) / 16) = cos (pi / 16)" .

  show "0 < cos (pi / 16)"
    using h_sin7_pos unfolding h_sin_eq_cos .
  show "cos (pi / 16) \<le> 1"
    by simp
qed

(* --- 3.2 Raeumliche update_schild-Paritaet (Ungerade vs. Gerade OAM-Moden) --- *)

definition ell_bessel_sgn :: "int \<Rightarrow> real" where
  "ell_bessel_sgn ell = (if ell < 0 \<and> odd (abs ell) then - 1 else 1)"

definition spp_parity_sgn :: "bool \<Rightarrow> int \<Rightarrow> real" where
  "spp_parity_sgn hat_spp ell = (if hat_spp then ell_bessel_sgn ell else 1)"

definition spintronic_phi_eff :: "nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> real" where
  "spintronic_phi_eff N ell w =
     (if ell < 0 then ring_phi N (ring_mirror N w) else ring_phi N w)"

definition spintronic_spatial_phase :: "real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real" where
  "spintronic_spatial_phase k_tr_r ell phi_e =
     k_tr_r * cos phi_e + real_of_int (abs ell) * phi_e"

definition spintronic_jf_ring ::
  "nat \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> real"
where
  "spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r ell w =
     A_rad * spp_parity_sgn hat_spp ell
     * cos (om_tau + spintronic_spatial_phase k_tr_r ell (spintronic_phi_eff N ell w))"

lemma spp_parity_sgn_cases:
  fixes hat_spp :: bool
    and m :: nat
  shows "spp_parity_sgn hat_spp (int m) = 1"
    and "\<lbrakk>0 < m; hat_spp; odd m\<rbrakk> \<Longrightarrow> spp_parity_sgn hat_spp (- int m) = - 1"
    and "even m \<or> \<not> hat_spp \<Longrightarrow> spp_parity_sgn hat_spp (- int m) = 1"
proof -
  show "spp_parity_sgn hat_spp (int m) = 1"
    unfolding spp_parity_sgn_def ell_bessel_sgn_def by simp

  show "\<lbrakk>0 < m; hat_spp; odd m\<rbrakk> \<Longrightarrow> spp_parity_sgn hat_spp (- int m) = - 1"
  proof -
    assume hm: "0 < m" and h_spp: "hat_spp" and h_odd: "odd m"
    have h_neg: "- int m < 0"
      using hm by simp
    have h_abs: "abs (- int m) = int m"
      by simp
    have h_odd_int: "odd (int m)"
      using h_odd by simp
    show "spp_parity_sgn hat_spp (- int m) = - 1"
      unfolding spp_parity_sgn_def ell_bessel_sgn_def
      using h_spp h_neg h_abs h_odd_int by simp
  qed

  show "even m \<or> \<not> hat_spp \<Longrightarrow> spp_parity_sgn hat_spp (- int m) = 1"
  proof -
    assume h_disj: "even m \<or> \<not> hat_spp"
    show "spp_parity_sgn hat_spp (- int m) = 1"
    proof (cases hat_spp)
      case False
      show ?thesis
        unfolding spp_parity_sgn_def using False by simp
    next
      case True
      have h_ev: "even m"
        using h_disj True by simp
      have h_ev_abs: "even (abs (- int m))"
        using h_ev by simp
      show ?thesis
        unfolding spp_parity_sgn_def ell_bessel_sgn_def
        using True h_ev_abs by simp
    qed
  qed
qed

lemma spintronic_jf_ring_neg_oam_mirror_id:
  fixes N w m :: nat
    and hat_spp :: bool
    and A_rad om_tau k_tr_r :: real
  assumes hm: "0 < m"
  shows "spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (- int m) w
         = spp_parity_sgn hat_spp (- int m)
           * spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m) (ring_mirror N w)"
proof -
  have h_neg: "- int m < 0"
    using hm by simp
  have h_nneg: "\<not> (int m < 0)"
    by simp
  have h_phi_m: "spintronic_phi_eff N (- int m) w = ring_phi N (ring_mirror N w)"
    unfolding spintronic_phi_eff_def by (rule if_P[OF h_neg])
  have h_phi_p: "spintronic_phi_eff N (int m) (ring_mirror N w) = ring_phi N (ring_mirror N w)"
    unfolding spintronic_phi_eff_def by (rule if_not_P[OF h_nneg])
  have h_ph_eq:
    "spintronic_spatial_phase k_tr_r (- int m) (ring_phi N (ring_mirror N w))
     = spintronic_spatial_phase k_tr_r (int m) (ring_phi N (ring_mirror N w))"
    unfolding spintronic_spatial_phase_def by simp
  have h_sgn_p: "spp_parity_sgn hat_spp (int m) = 1"
    by (rule spp_parity_sgn_cases(1))
  show ?thesis
    unfolding spintronic_jf_ring_def h_phi_m h_phi_p h_ph_eq h_sgn_p
    by (simp add: mult.assoc mult.commute mult.left_commute)
qed

lemma spintronic_jf_ring_pos_even_odd_closed_form:
  fixes N w m :: nat
    and hat_spp :: bool
    and A_rad om_tau k_tr_r :: real
  assumes hw: "w < N"
  shows "ring_even_part N (spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m)) w
         = A_rad * cos (om_tau + k_tr_r * cos (ring_phi N w)) * cos (real m * ring_phi N w)"
    and "ring_odd_part N (spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m)) w
         = - (A_rad * sin (om_tau + k_tr_r * cos (ring_phi N w)) * sin (real m * ring_phi N w))"
proof -
  let ?ev = "A_rad * cos (om_tau + k_tr_r * cos (ring_phi N w)) * cos (real m * ring_phi N w)"
  let ?od = "- (A_rad * sin (om_tau + k_tr_r * cos (ring_phi N w)) * sin (real m * ring_phi N w))"

  have h_expand:
    "\<And>u. spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m) u
          = A_rad * cos (om_tau + k_tr_r * cos (ring_phi N u)) * cos (real m * ring_phi N u)
            - A_rad * sin (om_tau + k_tr_r * cos (ring_phi N u)) * sin (real m * ring_phi N u)"
  proof -
    fix u :: nat
    have h_nneg: "\<not> (int m < 0)"
      by simp
    have h_phi: "spintronic_phi_eff N (int m) u = ring_phi N u"
      unfolding spintronic_phi_eff_def by (rule if_not_P[OF h_nneg])
    have h_sgn: "spp_parity_sgn hat_spp (int m) = 1"
      by (rule spp_parity_sgn_cases(1))
    have h_abs: "real_of_int (abs (int m)) = real m"
      by simp
    have h_arg:
      "om_tau + spintronic_spatial_phase k_tr_r (int m) (ring_phi N u)
       = (om_tau + k_tr_r * cos (ring_phi N u)) + real m * ring_phi N u"
      unfolding spintronic_spatial_phase_def h_abs by linarith
    have h_cos:
      "cos ((om_tau + k_tr_r * cos (ring_phi N u)) + real m * ring_phi N u)
       = cos (om_tau + k_tr_r * cos (ring_phi N u)) * cos (real m * ring_phi N u)
         - sin (om_tau + k_tr_r * cos (ring_phi N u)) * sin (real m * ring_phi N u)"
      by (rule cos_add)
    show "spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m) u
          = A_rad * cos (om_tau + k_tr_r * cos (ring_phi N u)) * cos (real m * ring_phi N u)
            - A_rad * sin (om_tau + k_tr_r * cos (ring_phi N u)) * sin (real m * ring_phi N u)"
      unfolding spintronic_jf_ring_def h_phi h_sgn h_arg h_cos
      by (simp add: right_diff_distrib mult.assoc)
  qed

  have h_c_phi: "cos (ring_phi N (ring_mirror N w)) = cos (ring_phi N w)"
    by (rule ring_phi_mirror_trig_sym(1)[OF hw])
  have h_cm_phi: "cos (real m * ring_phi N (ring_mirror N w)) = cos (real m * ring_phi N w)"
    by (rule ring_phi_mirror_trig_sym(2)[OF hw])
  have h_sm_phi: "sin (real m * ring_phi N (ring_mirror N w)) = - sin (real m * ring_phi N w)"
    by (rule ring_phi_mirror_trig_sym(3)[OF hw])

  have hf_w:
    "spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m) w = ?ev + ?od"
    unfolding h_expand[of w] by linarith
  have hf_mir:
    "spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m) (ring_mirror N w) = ?ev - ?od"
    unfolding h_expand[of "ring_mirror N w"] h_c_phi h_cm_phi h_sm_phi
    by simp

  have h_sum_ev: "(?ev + ?od) + (?ev - ?od) = ?ev + ?ev"
    by linarith
  have h_dif_od: "(?ev + ?od) - (?ev - ?od) = ?od + ?od"
    by linarith

  show "ring_even_part N (spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m)) w = ?ev"
    unfolding ring_even_part_def hf_w hf_mir h_sum_ev
    by (rule real_half_identities(2))
  show "ring_odd_part N (spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m)) w = ?od"
    unfolding ring_odd_part_def hf_w hf_mir h_dif_od
    by (rule real_half_identities(2))
qed

theorem spintronic_oam_parity_channel_dichotomy:
  fixes N w m :: nat
    and hat_spp :: bool
    and A_rad om_tau k_tr_r :: real
  assumes hm: "0 < m"
  defines "jf_pos \<equiv> spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (int m)"
    and "jf_neg \<equiv> spintronic_jf_ring N hat_spp A_rad om_tau k_tr_r (- int m)"
  shows "(\<Sum>u < N. jf_neg (ring_mirror N u)) = (\<Sum>u < N. jf_neg u)"
    and "\<lbrakk>hat_spp; odd m\<rbrakk> \<Longrightarrow> (\<Sum>u < N. jf_neg u) = - (\<Sum>u < N. jf_pos u)"
    and "\<lbrakk>hat_spp; odd m; w < N\<rbrakk> \<Longrightarrow> ring_even_part N jf_neg w = - ring_even_part N jf_pos w"
    and "\<lbrakk>hat_spp; odd m; w < N\<rbrakk> \<Longrightarrow> ring_odd_part N jf_neg w = ring_odd_part N jf_pos w"
    and "even m \<or> \<not> hat_spp \<Longrightarrow> (\<Sum>u < N. jf_neg u) = (\<Sum>u < N. jf_pos u)"
    and "\<lbrakk>even m \<or> \<not> hat_spp; w < N\<rbrakk> \<Longrightarrow> ring_even_part N jf_neg w = ring_even_part N jf_pos w"
    and "\<lbrakk>even m \<or> \<not> hat_spp; w < N\<rbrakk> \<Longrightarrow> ring_odd_part N jf_neg w = - ring_odd_part N jf_pos w"
proof -
  let ?s = "spp_parity_sgn hat_spp (- int m)"

  show "(\<Sum>u < N. jf_neg (ring_mirror N u)) = (\<Sum>u < N. jf_neg u)"
    by (rule ring_mirror_sum_invariance[where N = N and g = jf_neg])

  have h_fn_eq: "jf_neg = (\<lambda>u. ?s * jf_pos (ring_mirror N u))"
  proof (rule ext)
    fix u :: nat
    show "jf_neg u = ?s * jf_pos (ring_mirror N u)"
      unfolding jf_neg_def jf_pos_def
      by (rule spintronic_jf_ring_neg_oam_mirror_id[OF hm])
  qed

  have h_sum_gen: "(\<Sum>u < N. jf_neg u) = ?s * (\<Sum>u < N. jf_pos u)"
    unfolding h_fn_eq
    by (rule ring_scaled_mirror_even_odd_and_sum(1)[where N = N and s = ?s and f = jf_pos])

  show "\<lbrakk>hat_spp; odd m\<rbrakk> \<Longrightarrow> (\<Sum>u < N. jf_neg u) = - (\<Sum>u < N. jf_pos u)"
  proof -
    assume h_spp: "hat_spp" and h_odd: "odd m"
    have hs_m1: "?s = - 1"
      by (rule spp_parity_sgn_cases(2)[OF hm h_spp h_odd])
    show "(\<Sum>u < N. jf_neg u) = - (\<Sum>u < N. jf_pos u)"
      unfolding h_sum_gen hs_m1 by simp
  qed

  show "\<lbrakk>hat_spp; odd m; w < N\<rbrakk> \<Longrightarrow> ring_even_part N jf_neg w = - ring_even_part N jf_pos w"
  proof -
    assume h_spp: "hat_spp" and h_odd: "odd m" and hw: "w < N"
    have hs_m1: "?s = - 1"
      by (rule spp_parity_sgn_cases(2)[OF hm h_spp h_odd])
    have h_ev: "ring_even_part N jf_neg w = ?s * ring_even_part N jf_pos w"
      unfolding h_fn_eq
      by (rule ring_scaled_mirror_even_odd_and_sum(2)[where N = N and w = w and s = ?s and f = jf_pos, OF hw])
    show "ring_even_part N jf_neg w = - ring_even_part N jf_pos w"
      unfolding h_ev hs_m1 by simp
  qed

  show "\<lbrakk>hat_spp; odd m; w < N\<rbrakk> \<Longrightarrow> ring_odd_part N jf_neg w = ring_odd_part N jf_pos w"
  proof -
    assume h_spp: "hat_spp" and h_odd: "odd m" and hw: "w < N"
    have hs_m1: "?s = - 1"
      by (rule spp_parity_sgn_cases(2)[OF hm h_spp h_odd])
    have h_od: "ring_odd_part N jf_neg w = (- ?s) * ring_odd_part N jf_pos w"
      unfolding h_fn_eq
      by (rule ring_scaled_mirror_even_odd_and_sum(3)[where N = N and w = w and s = ?s and f = jf_pos, OF hw])
    show "ring_odd_part N jf_neg w = ring_odd_part N jf_pos w"
      unfolding h_od hs_m1 by simp
  qed

  show "even m \<or> \<not> hat_spp \<Longrightarrow> (\<Sum>u < N. jf_neg u) = (\<Sum>u < N. jf_pos u)"
  proof -
    assume h_ev_or: "even m \<or> \<not> hat_spp"
    have hs_p1: "?s = 1"
      by (rule spp_parity_sgn_cases(3)[OF h_ev_or])
    show "(\<Sum>u < N. jf_neg u) = (\<Sum>u < N. jf_pos u)"
      unfolding h_sum_gen hs_p1 by simp
  qed

  show "\<lbrakk>even m \<or> \<not> hat_spp; w < N\<rbrakk> \<Longrightarrow> ring_even_part N jf_neg w = ring_even_part N jf_pos w"
  proof -
    assume h_ev_or: "even m \<or> \<not> hat_spp" and hw: "w < N"
    have hs_p1: "?s = 1"
      by (rule spp_parity_sgn_cases(3)[OF h_ev_or])
    have h_ev: "ring_even_part N jf_neg w = ?s * ring_even_part N jf_pos w"
      unfolding h_fn_eq
      by (rule ring_scaled_mirror_even_odd_and_sum(2)[where N = N and w = w and s = ?s and f = jf_pos, OF hw])
    show "ring_even_part N jf_neg w = ring_even_part N jf_pos w"
      unfolding h_ev hs_p1 by simp
  qed

  show "\<lbrakk>even m \<or> \<not> hat_spp; w < N\<rbrakk> \<Longrightarrow> ring_odd_part N jf_neg w = - ring_odd_part N jf_pos w"
  proof -
    assume h_ev_or: "even m \<or> \<not> hat_spp" and hw: "w < N"
    have hs_p1: "?s = 1"
      by (rule spp_parity_sgn_cases(3)[OF h_ev_or])
    have h_od: "ring_odd_part N jf_neg w = (- ?s) * ring_odd_part N jf_pos w"
      unfolding h_fn_eq
      by (rule ring_scaled_mirror_even_odd_and_sum(3)[where N = N and w = w and s = ?s and f = jf_pos, OF hw])
    show "ring_odd_part N jf_neg w = - ring_odd_part N jf_pos w"
      unfolding h_od hs_p1 by simp
  qed
qed

(* --- 3.3 32-Punkte-Normpositivitaet & antipodale Vorzeichentrennung --- *)

theorem spintronic_32pt_even_odd_norms_positive:
  fixes hat_spp :: bool
    and A_rad om_tau k_tr_r :: real
    and m :: nat
  assumes hA: "A_rad \<noteq> 0"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_lo: "1 \<le> m"
    and hm_hi: "m \<le> 15"
  shows "0 < ring_norm_sq 32
               (ring_even_part 32 (spintronic_jf_ring 32 hat_spp A_rad om_tau k_tr_r (int m)))"
    and "0 < ring_norm_sq 32
               (ring_odd_part 32 (spintronic_jf_ring 32 hat_spp A_rad om_tau k_tr_r (int m)))"
proof -
  let ?jf_p = "spintronic_jf_ring 32 hat_spp A_rad om_tau k_tr_r (int m)"
  let ?ref_ev = "ring_even_part 32 ?jf_p"
  let ?ref_od = "ring_odd_part 32 ?jf_p"

  have h_pi_pos: "0 < pi"
    by (rule pi_gt_zero)

  (* 1. Gerade Komponente J_even auf dem Knotenpaar (wa = 0, wb = 16) *)
  have hw_z: "(0 :: nat) < 32" by simp
  have hw_h: "(16 :: nat) < 32" by simp
  have hphi_z: "ring_phi 32 0 = 0"
    unfolding ring_phi_def by simp
  have hphi_h: "ring_phi 32 16 = pi"
    unfolding ring_phi_def by simp

  have hev_z:
    "?ref_ev 0 = A_rad * cos (om_tau + k_tr_r) * 1"
  proof -
    have "cos (ring_phi 32 0) = 1"
      unfolding hphi_z by simp
    moreover have "cos (real m * ring_phi 32 0) = 1"
      unfolding hphi_z by simp
    ultimately show ?thesis
      using spintronic_jf_ring_pos_even_odd_closed_form(1)[where N = 32 and w = 0 and m = m
              and hat_spp = hat_spp and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r, OF hw_z]
      by simp
  qed

  have hev_h:
    "?ref_ev 16 = A_rad * cos (om_tau - k_tr_r) * cos (real m * pi)"
  proof -
    have hc_pi: "cos pi = - 1"
      by simp
    have h_arg_h: "om_tau + k_tr_r * (- 1) = om_tau - k_tr_r"
      by linarith
    have "?ref_ev 16
          = A_rad * cos (om_tau + k_tr_r * cos (ring_phi 32 16)) * cos (real m * ring_phi 32 16)"
      by (rule spintronic_jf_ring_pos_even_odd_closed_form(1)[where N = 32 and w = 16 and m = m
            and hat_spp = hat_spp and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r, OF hw_h])
    also have "... = A_rad * cos (om_tau + k_tr_r * cos pi) * cos (real m * pi)"
      unfolding hphi_h ..
    also have "... = A_rad * cos (om_tau + k_tr_r * (- 1)) * cos (real m * pi)"
      unfolding hc_pi ..
    also have "... = A_rad * cos (om_tau - k_tr_r) * cos (real m * pi)"
      unfolding h_arg_h ..
    finally show ?thesis .
  qed

  have h_diff_ev_gt: "0 < (om_tau + k_tr_r) - (om_tau - k_tr_r)"
    using hk_gt by linarith
  have h_diff_ev_lt: "(om_tau + k_tr_r) - (om_tau - k_tr_r) < pi"
    using hk_lt by linarith
  have h_cos_pair:
    "cos (om_tau + k_tr_r) \<noteq> 0 \<or> cos (om_tau - k_tr_r) \<noteq> 0"
    by (rule sin_or_cos_pair_nonvanishing(2)[OF h_diff_ev_gt h_diff_ev_lt])
  have h_cmpi_nz: "cos (real m * pi) \<noteq> 0"
    by (rule cos_sin_pi_nat_eval(2))

  have h_ev_or: "?ref_ev 0 \<noteq> 0 \<or> ?ref_ev 16 \<noteq> 0"
  proof (rule disjE[OF h_cos_pair])
    assume hc_z: "cos (om_tau + k_tr_r) \<noteq> 0"
    have "?ref_ev 0 \<noteq> 0"
      unfolding hev_z using hA hc_z by simp
    then show ?thesis by (rule disjI1)
  next
    assume hc_h: "cos (om_tau - k_tr_r) \<noteq> 0"
    have "?ref_ev 16 \<noteq> 0"
      unfolding hev_h using hA hc_h h_cmpi_nz by simp
    then show ?thesis by (rule disjI2)
  qed

  show "0 < ring_norm_sq 32 ?ref_ev"
    by (rule ring_norm_sq_pos_from_two_candidates[where N = 32 and wa = 0 and wb = 16 and f = ?ref_ev,
          OF hw_z hw_h h_ev_or])

  (* 2. Ungerade Komponente J_odd auf dem Knotenpaar (wa = 1, wb = 15) *)
  have hw_a: "(1 :: nat) < 32" by simp
  have hw_b: "(15 :: nat) < 32" by simp
  have hphi_a: "ring_phi 32 1 = pi / 16"
    unfolding ring_phi_def by simp
  have hphi_b: "ring_phi 32 15 = pi - pi / 16"
  proof -
    have h_num15: "30 * pi = 32 * pi - 2 * pi"
      by linarith
    have "ring_phi 32 15 = (30 * pi) / 32"
      unfolding ring_phi_def by simp
    also have "... = (32 * pi - 2 * pi) / 32"
      unfolding h_num15 ..
    also have "... = (32 * pi) / 32 - (2 * pi) / 32"
      by (rule diff_divide_distrib)
    also have "... = pi - pi / 16"
      by simp
    finally show ?thesis .
  qed

  have hm_pos: "0 < m"
    using hm_lo by linarith
  have hrm_pos_raw: "real (0 :: nat) < real m"
    unfolding of_nat_less_iff by (rule hm_pos)
  have hrm_pos: "(0 :: real) < real m"
    using hrm_pos_raw by simp
  have hrm_le15_raw: "real m \<le> real (15 :: nat)"
    unfolding of_nat_le_iff by (rule hm_hi)
  have hrm_le15: "real m \<le> (15 :: real)"
    using hrm_le15_raw by simp
  have hrm_lt16: "real m < (16 :: real)"
    using hrm_le15 by linarith
  have h16_pos: "(0 :: real) < 16"
    by simp

  have h_mp_eq: "real m * (pi / 16) = (real m * pi) / 16"
    by (rule times_divide_eq_right)
  have h_mp_num_pos: "0 < real m * pi"
    by (rule mult_pos_pos[OF hrm_pos h_pi_pos])
  have h_mp_gt: "0 < real m * (pi / 16)"
    unfolding h_mp_eq by (rule divide_pos_pos[OF h_mp_num_pos h16_pos])
  have h_mp_num_lt: "real m * pi < 16 * pi"
    by (rule mult_strict_right_mono[OF hrm_lt16 h_pi_pos])
  have h_mp_div_lt: "(real m * pi) / 16 < (16 * pi) / 16"
    by (rule divide_strict_right_mono[OF h_mp_num_lt h16_pos])
  have h_16pi_eq: "(16 * pi) / 16 = pi"
    by simp
  have h_mp_lt: "real m * (pi / 16) < pi"
    using h_mp_div_lt unfolding h_mp_eq[symmetric] h_16pi_eq .

  have h_sin_ma_pos: "0 < sin (real m * (pi / 16))"
    by (rule sin_gt_zero[OF h_mp_gt h_mp_lt])
  have h_sin_ma_raw_nz: "sin (real m * (pi / 16)) \<noteq> 0"
    using h_sin_ma_pos by linarith
  have h_sin_ma_nz: "sin (real m * ring_phi 32 1) \<noteq> 0"
    unfolding hphi_a by (rule h_sin_ma_raw_nz)

  have h_sin_mb_eq:
    "sin (real m * ring_phi 32 15) = - (((- 1) ^ m) * sin (real m * (pi / 16)))"
    unfolding hphi_b by (rule cos_pi_minus_and_sin_nat_pi_minus(2))
  have h_pow_nz: "(- 1 :: real) ^ m \<noteq> 0"
    by simp
  have h_sin_mb_nz: "sin (real m * ring_phi 32 15) \<noteq> 0"
    unfolding h_sin_mb_eq using h_pow_nz h_sin_ma_raw_nz by simp

  have hc_p16_pos: "0 < cos (pi / 16)"
    by (rule cos_pi_over_16_bounds(1))
  have hc_p16_le1: "cos (pi / 16) \<le> 1"
    by (rule cos_pi_over_16_bounds(2))
  have hc_b_eq: "cos (ring_phi 32 15) = - cos (pi / 16)"
    unfolding hphi_b by (rule cos_pi_minus_and_sin_nat_pi_minus(1))

  let ?ua = "om_tau + k_tr_r * cos (ring_phi 32 1)"
  let ?ub = "om_tau + k_tr_r * cos (ring_phi 32 15)"
  have h_neg_mul: "k_tr_r * (- cos (pi / 16)) = - (k_tr_r * cos (pi / 16))"
    by (rule mult_minus_right)
  have h_two_mul: "(2 * k_tr_r) * cos (pi / 16) = 2 * (k_tr_r * cos (pi / 16))"
    by (simp only: mult.assoc)
  have h_uab_eq: "?ua - ?ub = (2 * k_tr_r) * cos (pi / 16)"
    unfolding hphi_a hc_b_eq h_neg_mul h_two_mul by linarith
  have h2k_pos: "0 < 2 * k_tr_r"
    using hk_gt by linarith
  have h2k_nn: "0 \<le> 2 * k_tr_r"
    using hk_gt by linarith
  have h_uab_gt: "0 < ?ua - ?ub"
    unfolding h_uab_eq by (rule mult_pos_pos[OF h2k_pos hc_p16_pos])
  have h_uab_le_raw: "(2 * k_tr_r) * cos (pi / 16) \<le> (2 * k_tr_r) * 1"
    by (rule mult_left_mono[OF hc_p16_le1 h2k_nn])
  have h_uab_le_2k: "(2 * k_tr_r) * cos (pi / 16) \<le> 2 * k_tr_r"
    using h_uab_le_raw unfolding mult_1_right .
  have h_uab_lt: "?ua - ?ub < pi"
    unfolding h_uab_eq by (rule le_less_trans[OF h_uab_le_2k hk_lt])

  have h_sin_pair: "sin ?ua \<noteq> 0 \<or> sin ?ub \<noteq> 0"
    by (rule sin_or_cos_pair_nonvanishing(1)[OF h_uab_gt h_uab_lt])

  have hod_a: "?ref_od 1 = - (A_rad * sin ?ua * sin (real m * ring_phi 32 1))"
    by (rule spintronic_jf_ring_pos_even_odd_closed_form(2)[where N = 32 and w = 1 and m = m
          and hat_spp = hat_spp and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r, OF hw_a])
  have hod_b: "?ref_od 15 = - (A_rad * sin ?ub * sin (real m * ring_phi 32 15))"
    by (rule spintronic_jf_ring_pos_even_odd_closed_form(2)[where N = 32 and w = 15 and m = m
          and hat_spp = hat_spp and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r, OF hw_b])

  have h_od_or: "?ref_od 1 \<noteq> 0 \<or> ?ref_od 15 \<noteq> 0"
  proof (rule disjE[OF h_sin_pair])
    assume hs_a: "sin ?ua \<noteq> 0"
    have "?ref_od 1 \<noteq> 0"
      unfolding hod_a using hA hs_a h_sin_ma_nz by simp
    then show ?thesis by (rule disjI1)
  next
    assume hs_b: "sin ?ub \<noteq> 0"
    have "?ref_od 15 \<noteq> 0"
      unfolding hod_b using hA hs_b h_sin_mb_nz by simp
    then show ?thesis by (rule disjI2)
  qed

  show "0 < ring_norm_sq 32 ?ref_od"
    by (rule ring_norm_sq_pos_from_two_candidates[where N = 32 and wa = 1 and wb = 15 and f = ?ref_od,
          OF hw_a hw_b h_od_or])
qed

theorem spintronic_32pt_oam_sign_correlator_separation:
  fixes hat_spp :: bool
    and A_rad om_tau k_tr_r :: real
    and m :: nat
  assumes hA: "A_rad \<noteq> 0"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_lo: "1 \<le> m"
    and hm_hi: "m \<le> 15"
  defines "jf_pos \<equiv> spintronic_jf_ring 32 hat_spp A_rad om_tau k_tr_r (int m)"
    and "jf_neg \<equiv> spintronic_jf_ring 32 hat_spp A_rad om_tau k_tr_r (- int m)"
  shows "0 < ring_inner_prod 32 (ring_even_part 32 jf_pos) (ring_even_part 32 jf_pos)"
    and "0 < ring_inner_prod 32 (ring_odd_part 32 jf_pos) (ring_odd_part 32 jf_pos)"
    and "\<lbrakk>hat_spp; odd m\<rbrakk>
         \<Longrightarrow> ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos) < 0"
    and "even m \<or> \<not> hat_spp
         \<Longrightarrow> ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos) < 0"
    and "\<not> (ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos)
             = ring_inner_prod 32 (ring_even_part 32 jf_pos) (ring_even_part 32 jf_pos)
           \<and> ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos)
             = ring_inner_prod 32 (ring_odd_part 32 jf_pos) (ring_odd_part 32 jf_pos))"
proof -
  have hm_pos: "0 < m"
    using hm_lo by linarith
  have h_norm_ev: "0 < ring_norm_sq 32 (ring_even_part 32 jf_pos)"
    unfolding jf_pos_def
    by (rule spintronic_32pt_even_odd_norms_positive(1)[OF hA hk_gt hk_lt hm_lo hm_hi])
  have h_norm_od: "0 < ring_norm_sq 32 (ring_odd_part 32 jf_pos)"
    unfolding jf_pos_def
    by (rule spintronic_32pt_even_odd_norms_positive(2)[OF hA hk_gt hk_lt hm_lo hm_hi])

  show h_pos_ev:
    "0 < ring_inner_prod 32 (ring_even_part 32 jf_pos) (ring_even_part 32 jf_pos)"
    using h_norm_ev unfolding ring_norm_sq_def .
  show h_pos_od:
    "0 < ring_inner_prod 32 (ring_odd_part 32 jf_pos) (ring_odd_part 32 jf_pos)"
    using h_norm_od unfolding ring_norm_sq_def .

  show h_neg_ev_branch:
    "\<lbrakk>hat_spp; odd m\<rbrakk>
     \<Longrightarrow> ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos) < 0"
  proof -
    assume h_spp: "hat_spp" and h_odd: "odd m"
    have h_flip_ev:
      "ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos)
       = - ring_norm_sq 32 (ring_even_part 32 jf_pos)"
    proof (rule ring_negated_on_grid_inner_prod)
      fix w :: nat
      assume hw: "w < 32"
      show "ring_even_part 32 jf_neg w = - ring_even_part 32 jf_pos w"
        unfolding jf_neg_def jf_pos_def
        by (rule spintronic_oam_parity_channel_dichotomy(3)[where N = 32 and w = w and m = m
              and hat_spp = hat_spp and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r,
              OF hm_pos h_spp h_odd hw])
    qed
    show "ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos) < 0"
      unfolding h_flip_ev using h_norm_ev by linarith
  qed

  show h_neg_od_branch:
    "even m \<or> \<not> hat_spp
     \<Longrightarrow> ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos) < 0"
  proof -
    assume h_ev_or: "even m \<or> \<not> hat_spp"
    have h_flip_od:
      "ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos)
       = - ring_norm_sq 32 (ring_odd_part 32 jf_pos)"
    proof (rule ring_negated_on_grid_inner_prod)
      fix w :: nat
      assume hw: "w < 32"
      show "ring_odd_part 32 jf_neg w = - ring_odd_part 32 jf_pos w"
        unfolding jf_neg_def jf_pos_def
        by (rule spintronic_oam_parity_channel_dichotomy(7)[where N = 32 and w = w and m = m
              and hat_spp = hat_spp and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r,
              OF hm_pos h_ev_or hw])
    qed
    show "ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos) < 0"
      unfolding h_flip_od using h_norm_od by linarith
  qed

  show "\<not> (ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos)
            = ring_inner_prod 32 (ring_even_part 32 jf_pos) (ring_even_part 32 jf_pos)
          \<and> ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos)
            = ring_inner_prod 32 (ring_odd_part 32 jf_pos) (ring_odd_part 32 jf_pos))"
  proof (rule notI)
    assume h_both_eq:
      "ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos)
       = ring_inner_prod 32 (ring_even_part 32 jf_pos) (ring_even_part 32 jf_pos)
       \<and> ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos)
       = ring_inner_prod 32 (ring_odd_part 32 jf_pos) (ring_odd_part 32 jf_pos)"
    have h_eq_ev:
      "ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos)
       = ring_inner_prod 32 (ring_even_part 32 jf_pos) (ring_even_part 32 jf_pos)"
      by (rule conjunct1[OF h_both_eq])
    have h_eq_od:
      "ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos)
       = ring_inner_prod 32 (ring_odd_part 32 jf_pos) (ring_odd_part 32 jf_pos)"
      by (rule conjunct2[OF h_both_eq])

    show False
    proof (cases "hat_spp \<and> odd m")
      case True
      have h_spp: "hat_spp" by (rule conjunct1[OF True])
      have h_odd: "odd m" by (rule conjunct2[OF True])
      have "ring_inner_prod 32 (ring_even_part 32 jf_neg) (ring_even_part 32 jf_pos) < 0"
        by (rule h_neg_ev_branch[OF h_spp h_odd])
      then show False
        using h_eq_ev h_pos_ev by linarith
    next
      case False
      have h_ev_or: "even m \<or> \<not> hat_spp"
        using False by blast
      have "ring_inner_prod 32 (ring_odd_part 32 jf_neg) (ring_odd_part 32 jf_pos) < 0"
        by (rule h_neg_od_branch[OF h_ev_or])
      then show False
        using h_eq_od h_pos_od by linarith
    qed
  qed
qed

definition r_ring_first_kobalt_m :: real where
  "r_ring_first_kobalt_m = 3 / 380"

corollary kobalt_50c_ring_step_oam_sign_cert:
  fixes A_rad om_tau :: real
  assumes hA: "A_rad \<noteq> 0"
  defines "k_tr_r \<equiv> k_trans_kobalt_45_rat * r_ring_first_kobalt_m"
  shows "0 < k_tr_r \<and> 2 * k_tr_r < pi"
    and "(\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 1) u)
         = - (\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r 1 u)"
    and "(\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 2) u)
         = (\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r 2 u)"
    and "ring_inner_prod 32
           (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 2)))
           (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r 2)) < 0"
    and "ring_inner_prod 32
           (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 4)))
           (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r 4)) < 0"
proof -
  have hk_gt: "0 < k_tr_r"
    unfolding k_tr_r_def k_trans_kobalt_45_rat_def r_ring_first_kobalt_m_def by simp
  have h2k_lt2: "2 * k_tr_r < 2"
    unfolding k_tr_r_def k_trans_kobalt_45_rat_def r_ring_first_kobalt_m_def by simp
  have hk_lt: "2 * k_tr_r < pi"
    using h2k_lt2 pi_ge_two by linarith
  show "0 < k_tr_r \<and> 2 * k_tr_r < pi"
    by (rule conjI[OF hk_gt hk_lt])

  have h_spp: "True" by simp
  have h_int_one: "int (1 :: nat) = 1" by simp
  have h_int_two: "int (2 :: nat) = 2" by simp
  have h_int_four: "int (4 :: nat) = 4" by simp

  have h1_pos: "(0 :: nat) < 1" by simp
  have h1_odd: "odd (1 :: nat)" by simp
  have h_sum1:
    "(\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- int 1) u)
     = - (\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (int 1) u)"
    by (rule spintronic_oam_parity_channel_dichotomy(2)[where N = 32 and m = 1
          and hat_spp = True and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r,
          OF h1_pos h_spp h1_odd])
  show "(\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 1) u)
        = - (\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r 1 u)"
    using h_sum1 unfolding h_int_one .

  have h2_pos: "(0 :: nat) < 2" by simp
  have h2_ev: "even (2 :: nat) \<or> \<not> True" by simp
  have h_sum2:
    "(\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- int 2) u)
     = (\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (int 2) u)"
    by (rule spintronic_oam_parity_channel_dichotomy(5)[where N = 32 and m = 2
          and hat_spp = True and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r,
          OF h2_pos h2_ev])
  show "(\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 2) u)
        = (\<Sum>u < 32. spintronic_jf_ring 32 True A_rad om_tau k_tr_r 2 u)"
    using h_sum2 unfolding h_int_two .

  have h2_lo: "(1 :: nat) \<le> 2" by simp
  have h2_hi: "(2 :: nat) \<le> 15" by simp
  have h_ip2:
    "ring_inner_prod 32
       (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- int 2)))
       (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (int 2))) < 0"
    by (rule spintronic_32pt_oam_sign_correlator_separation(4)[where hat_spp = True
          and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r and m = 2,
          OF hA hk_gt hk_lt h2_lo h2_hi h2_ev])
  show "ring_inner_prod 32
          (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 2)))
          (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r 2)) < 0"
    using h_ip2 unfolding h_int_two .

  have h4_lo: "(1 :: nat) \<le> 4" by simp
  have h4_hi: "(4 :: nat) \<le> 15" by simp
  have h4_ev: "even (4 :: nat) \<or> \<not> True" by simp
  have h_ip4:
    "ring_inner_prod 32
       (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- int 4)))
       (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (int 4))) < 0"
    by (rule spintronic_32pt_oam_sign_correlator_separation(4)[where hat_spp = True
          and A_rad = A_rad and om_tau = om_tau and k_tr_r = k_tr_r and m = 4,
          OF hA hk_gt hk_lt h4_lo h4_hi h4_ev])
  show "ring_inner_prod 32
          (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r (- 4)))
          (ring_odd_part 32 (spintronic_jf_ring 32 True A_rad om_tau k_tr_r 4)) < 0"
    using h_ip4 unfolding h_int_four .
qed

(* =========================================================================
   BAUSTEIN 4 VON 5:
     4.1 Spin-Bahn-Port-Monotonie, CPT-Helizitaetsspiegelung, Beth-Nullpunkte
         (j_z = 0) & 3-stufige B_phonon-Quantisierung (0 / 25 / 50 T)
     4.2 Elliptische Poincare-Stokes-Kugel, CPT-gespiegelte 3-Anker-Bank,
         stoerungsrobuster Diskret-Dekoder & stetige s3-Inversion auf [-1, 1]
     4.3 Konstruktiver blinder 4-Kanal-Dekoder (nur auf m >= 0 kalibriert),
         exakte 33-Zustands- & s3-Rekonstruktion + globale 4-Kanal-Injektivitaet
   ========================================================================= *)

(* --- 4.1 Spin-Bahn-Port-Monotonie, CPT-Paritaet & Beth-Singulett-Entartung --- *)

definition qudit_real_sgn :: "real \<Rightarrow> real" where
  "qudit_real_sgn x = (if 0 < x then 1 else if x < 0 then - 1 else 0)"

lemma qudit_real_sgn_props:
  fixes x :: real
  shows "qudit_real_sgn 0 = 0"
    and "0 < x \<Longrightarrow> qudit_real_sgn x = 1"
    and "x < 0 \<Longrightarrow> qudit_real_sgn x = - 1"
    and "qudit_real_sgn (- x) = - qudit_real_sgn x"
    and "(qudit_real_sgn x = 0) \<longleftrightarrow> (x = 0)"
    and "qudit_real_sgn x * abs x = x"
proof -
  show "qudit_real_sgn 0 = 0"
    unfolding qudit_real_sgn_def by simp

  have h_pos: "\<And>u :: real. 0 < u \<Longrightarrow> qudit_real_sgn u = 1"
  proof -
    fix u :: real
    assume hu: "0 < u"
    show "qudit_real_sgn u = 1"
      unfolding qudit_real_sgn_def by (rule if_P[OF hu])
  qed

  have h_neg: "\<And>u :: real. u < 0 \<Longrightarrow> qudit_real_sgn u = - 1"
  proof -
    fix u :: real
    assume hu: "u < 0"
    have h_not_pos: "\<not> (0 < u)"
      using hu by linarith
    have "qudit_real_sgn u = (if u < 0 then - 1 else 0)"
      unfolding qudit_real_sgn_def by (rule if_not_P[OF h_not_pos])
    also have "... = - 1"
      by (rule if_P[OF hu])
    finally show "qudit_real_sgn u = - 1" .
  qed

  show "0 < x \<Longrightarrow> qudit_real_sgn x = 1"
    by (rule h_pos)
  show "x < 0 \<Longrightarrow> qudit_real_sgn x = - 1"
    by (rule h_neg)

  show "qudit_real_sgn (- x) = - qudit_real_sgn x"
  proof (cases "0 < x")
    case True
    have h_mx: "- x < 0" using True by linarith
    have s_p: "qudit_real_sgn x = 1" by (rule h_pos[OF True])
    have s_m: "qudit_real_sgn (- x) = - 1" by (rule h_neg[OF h_mx])
    show ?thesis unfolding s_p s_m by simp
  next
    case False
    have h_npos: "\<not> (0 < x)" by (rule False)
    show ?thesis
    proof (cases "x < 0")
      case True
      have h_mx: "0 < - x" using True by linarith
      have s_m: "qudit_real_sgn x = - 1" by (rule h_neg[OF True])
      have s_p: "qudit_real_sgn (- x) = 1" by (rule h_pos[OF h_mx])
      show ?thesis unfolding s_m s_p by simp
    next
      case False
      have hx_z: "x = 0" using h_npos False by linarith
      show ?thesis unfolding hx_z qudit_real_sgn_def by simp
    qed
  qed

  show "(qudit_real_sgn x = 0) \<longleftrightarrow> (x = 0)"
  proof
    assume hs_z: "qudit_real_sgn x = 0"
    show "x = 0"
    proof (rule ccontr)
      assume "x \<noteq> 0"
      then have h_split: "0 < x \<or> x < 0" by linarith
      show False
      proof (rule disjE[OF h_split])
        assume hx_p: "0 < x"
        have "qudit_real_sgn x = 1" by (rule h_pos[OF hx_p])
        then show False using hs_z by simp
      next
        assume hx_n: "x < 0"
        have "qudit_real_sgn x = - 1" by (rule h_neg[OF hx_n])
        then show False using hs_z by simp
      qed
    qed
  next
    assume "x = 0"
    then show "qudit_real_sgn x = 0"
      unfolding qudit_real_sgn_def by simp
  qed

  show "qudit_real_sgn x * abs x = x"
  proof (cases "0 < x")
    case True
    have s_p: "qudit_real_sgn x = 1" by (rule h_pos[OF True])
    have a_p: "abs x = x" using True by linarith
    show ?thesis unfolding s_p a_p by simp
  next
    case False
    have h_npos: "\<not> (0 < x)" by (rule False)
    show ?thesis
    proof (cases "x < 0")
      case True
      have s_m: "qudit_real_sgn x = - 1" by (rule h_neg[OF True])
      have a_m: "abs x = - x" using True by linarith
      show ?thesis unfolding s_m a_m by simp
    next
      case False
      have hx_z: "x = 0" using h_npos False by linarith
      show ?thesis unfolding hx_z by simp
    qed
  qed
qed

definition qudit_jz_total :: "int \<Rightarrow> real \<Rightarrow> real" where
  "qudit_jz_total ell sam = real_of_int ell + sam"

lemma qudit_jz_cpt_and_beth_zeros:
  fixes ell :: int
    and sam :: real
    and sam_i :: int
  shows "qudit_jz_total (- ell) (- sam) = - qudit_jz_total ell sam"
    and "qudit_jz_total 1 (- 1) = 0 \<and> qudit_jz_total (- 1) 1 = 0 \<and> qudit_jz_total 0 0 = 0"
    and "sam_i \<in> {- 1, 0, 1}
         \<Longrightarrow> (qudit_jz_total ell (real_of_int sam_i) = 0)
             \<longleftrightarrow> ((ell = 1 \<and> sam_i = - 1) \<or> (ell = 0 \<and> sam_i = 0) \<or> (ell = - 1 \<and> sam_i = 1))"
proof -
  show "qudit_jz_total (- ell) (- sam) = - qudit_jz_total ell sam"
    unfolding qudit_jz_total_def by simp

  show "qudit_jz_total 1 (- 1) = 0 \<and> qudit_jz_total (- 1) 1 = 0 \<and> qudit_jz_total 0 0 = 0"
    unfolding qudit_jz_total_def by simp

  show "sam_i \<in> {- 1, 0, 1}
        \<Longrightarrow> (qudit_jz_total ell (real_of_int sam_i) = 0)
            \<longleftrightarrow> ((ell = 1 \<and> sam_i = - 1) \<or> (ell = 0 \<and> sam_i = 0) \<or> (ell = - 1 \<and> sam_i = 1))"
  proof -
    assume h_in: "sam_i \<in> {- 1, 0, 1}"
    have h_cases: "sam_i = - 1 \<or> (sam_i = 0 \<or> sam_i = 1)"
      using h_in by simp
    have h_cast: "qudit_jz_total ell (real_of_int sam_i) = real_of_int (ell + sam_i)"
      unfolding qudit_jz_total_def by simp
    have h_zero_cast: "(0 :: real) = real_of_int 0"
      by simp
    have h_z_iff: "(real_of_int (ell + sam_i) = 0) \<longleftrightarrow> (ell + sam_i = 0)"
      unfolding h_zero_cast
      unfolding of_int_eq_iff ..
    have h_int_iff:
      "(ell + sam_i = 0)
       \<longleftrightarrow> ((ell = 1 \<and> sam_i = - 1) \<or> (ell = 0 \<and> sam_i = 0) \<or> (ell = - 1 \<and> sam_i = 1))"
    proof
      assume h_sum0: "ell + sam_i = 0"
      show "(ell = 1 \<and> sam_i = - 1) \<or> (ell = 0 \<and> sam_i = 0) \<or> (ell = - 1 \<and> sam_i = 1)"
      proof (rule disjE[OF h_cases])
        assume hs_m: "sam_i = - 1"
        have "ell = 1" using h_sum0 hs_m by linarith
        then show ?thesis using hs_m by simp
      next
        assume hs_01: "sam_i = 0 \<or> sam_i = 1"
        show ?thesis
        proof (rule disjE[OF hs_01])
          assume hs_z: "sam_i = 0"
          have "ell = 0" using h_sum0 hs_z by linarith
          then show ?thesis using hs_z by simp
        next
          assume hs_p: "sam_i = 1"
          have "ell = - 1" using h_sum0 hs_p by linarith
          then show ?thesis using hs_p by simp
        qed
      qed
    next
      assume "(ell = 1 \<and> sam_i = - 1) \<or> (ell = 0 \<and> sam_i = 0) \<or> (ell = - 1 \<and> sam_i = 1)"
      then show "ell + sam_i = 0"
        by linarith
    qed
    show "(qudit_jz_total ell (real_of_int sam_i) = 0)
          \<longleftrightarrow> ((ell = 1 \<and> sam_i = - 1) \<or> (ell = 0 \<and> sam_i = 0) \<or> (ell = - 1 \<and> sam_i = 1))"
      unfolding h_cast
      unfolding h_z_iff
      by (rule h_int_iff)
  qed
qed

definition qudit_b_phonon_cap :: "real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real" where
  "qudit_b_phonon_cap pol_abs overlap ell sam =
     50 * min 1 (pol_abs * ((1 / 2) * abs (qudit_jz_total ell sam)) * overlap)"

lemma qudit_b_phonon_three_tier_quantization:
  fixes ell :: int
    and sam :: real
  shows "qudit_jz_total ell sam = 0 \<Longrightarrow> qudit_b_phonon_cap 1 1 ell sam = 0"
    and "abs (qudit_jz_total ell sam) = 1 \<Longrightarrow> qudit_b_phonon_cap 1 1 ell sam = 25"
    and "2 \<le> abs (qudit_jz_total ell sam) \<Longrightarrow> qudit_b_phonon_cap 1 1 ell sam = 50"
    and "qudit_b_phonon_cap 1 1 1 (- 1) = 0 \<and> qudit_b_phonon_cap 1 1 (- 1) 1 = 0"
    and "qudit_b_phonon_cap 1 1 0 1 = 25 \<and> qudit_b_phonon_cap 1 1 1 0 = 25"
    and "qudit_b_phonon_cap 1 1 1 1 = 50 \<and> qudit_b_phonon_cap 1 1 (- 1) (- 1) = 50"
proof -
  show "qudit_jz_total ell sam = 0 \<Longrightarrow> qudit_b_phonon_cap 1 1 ell sam = 0"
  proof -
    assume hz: "qudit_jz_total ell sam = 0"
    show "qudit_b_phonon_cap 1 1 ell sam = 0"
      unfolding qudit_b_phonon_cap_def hz by (simp add: min_def)
  qed

  show "abs (qudit_jz_total ell sam) = 1 \<Longrightarrow> qudit_b_phonon_cap 1 1 ell sam = 25"
  proof -
    assume h1: "abs (qudit_jz_total ell sam) = 1"
    show "qudit_b_phonon_cap 1 1 ell sam = 25"
      unfolding qudit_b_phonon_cap_def h1 by (simp add: min_def)
  qed

  show "2 \<le> abs (qudit_jz_total ell sam) \<Longrightarrow> qudit_b_phonon_cap 1 1 ell sam = 50"
  proof -
    assume h2: "2 \<le> abs (qudit_jz_total ell sam)"
    have h_half_nn: "(0 :: real) \<le> 1 / 2" by simp
    have h_mul:
      "(1 / 2 :: real) * 2 \<le> (1 / 2) * abs (qudit_jz_total ell sam)"
      by (rule mult_left_mono[OF h2 h_half_nn])
    have h_lhs_one: "(1 / 2 :: real) * 2 = 1"
      by simp
    have h_ge1_core: "1 \<le> (1 / 2) * abs (qudit_jz_total ell sam)"
      using h_mul unfolding h_lhs_one .
    have h_arg_id:
      "1 * ((1 / 2) * abs (qudit_jz_total ell sam)) * 1
       = (1 / 2) * abs (qudit_jz_total ell sam)"
      by simp
    have h_min1: "min 1 ((1 / 2) * abs (qudit_jz_total ell sam)) = 1"
      unfolding min_def by (rule if_P[OF h_ge1_core])
    show "qudit_b_phonon_cap 1 1 ell sam = 50"
      unfolding qudit_b_phonon_cap_def h_arg_id h_min1 by simp
  qed

  show "qudit_b_phonon_cap 1 1 1 (- 1) = 0 \<and> qudit_b_phonon_cap 1 1 (- 1) 1 = 0"
    unfolding qudit_b_phonon_cap_def qudit_jz_total_def by (simp add: min_def)
  show "qudit_b_phonon_cap 1 1 0 1 = 25 \<and> qudit_b_phonon_cap 1 1 1 0 = 25"
    unfolding qudit_b_phonon_cap_def qudit_jz_total_def by (simp add: min_def)
  show "qudit_b_phonon_cap 1 1 1 1 = 50 \<and> qudit_b_phonon_cap 1 1 (- 1) (- 1) = 50"
    unfolding qudit_b_phonon_cap_def qudit_jz_total_def by (simp add: min_def)
qed

definition valid_qudit_G_mag :: "(nat \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> bool" where
  "valid_qudit_G_mag G_mag \<longleftrightarrow>
     (\<forall>m. G_mag m 0 = 0)
     \<and> (\<forall>m x. 0 < x \<longrightarrow> 0 < G_mag m x)
     \<and> (\<forall>m x y. 0 \<le> x \<and> x < y \<longrightarrow> G_mag m x < G_mag m y)"

lemma valid_qudit_G_magD:
  fixes G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and m :: nat
    and x y :: real
  assumes hG: "valid_qudit_G_mag G_mag"
  shows "G_mag m 0 = 0"
    and "0 < x \<Longrightarrow> 0 < G_mag m x"
    and "\<lbrakk>0 \<le> x; x < y\<rbrakk> \<Longrightarrow> G_mag m x < G_mag m y"
proof -
  show "G_mag m 0 = 0"
    using hG unfolding valid_qudit_G_mag_def by blast
  show "0 < x \<Longrightarrow> 0 < G_mag m x"
    using hG unfolding valid_qudit_G_mag_def by blast
  show "\<lbrakk>0 \<le> x; x < y\<rbrakk> \<Longrightarrow> G_mag m x < G_mag m y"
    using hG unfolding valid_qudit_G_mag_def by blast
qed

lemma signed_mag_odd_and_strict_mono:
  fixes G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and m :: nat
    and xa xb :: real
  assumes hG: "valid_qudit_G_mag G_mag"
  shows "qudit_real_sgn (- xa) * G_mag m (abs (- xa))
         = - (qudit_real_sgn xa * G_mag m (abs xa))"
    and "(qudit_real_sgn xa * G_mag m (abs xa) = 0) \<longleftrightarrow> (xa = 0)"
    and "xa < xb
         \<Longrightarrow> qudit_real_sgn xa * G_mag m (abs xa)
             < qudit_real_sgn xb * G_mag m (abs xb)"
proof -
  have h_sgn_neg: "qudit_real_sgn (- xa) = - qudit_real_sgn xa"
    by (rule qudit_real_sgn_props(4))
  have h_abs_neg: "abs (- xa) = abs xa"
    by simp
  show "qudit_real_sgn (- xa) * G_mag m (abs (- xa))
        = - (qudit_real_sgn xa * G_mag m (abs xa))"
    unfolding h_sgn_neg h_abs_neg by simp

  show "(qudit_real_sgn xa * G_mag m (abs xa) = 0) \<longleftrightarrow> (xa = 0)"
  proof
    assume h_prod0: "qudit_real_sgn xa * G_mag m (abs xa) = 0"
    show "xa = 0"
    proof (rule ccontr)
      assume h_nz: "xa \<noteq> 0"
      have h_abs_pos: "0 < abs xa" using h_nz by linarith
      have h_g_pos: "0 < G_mag m (abs xa)"
        by (rule valid_qudit_G_magD(2)[OF hG h_abs_pos])
      have h_g_nz: "G_mag m (abs xa) \<noteq> 0" using h_g_pos by linarith
      have h_sgn_nz: "qudit_real_sgn xa \<noteq> 0"
        using qudit_real_sgn_props(5)[where x = xa] h_nz by blast
      have "qudit_real_sgn xa * G_mag m (abs xa) \<noteq> 0"
        using h_sgn_nz h_g_nz by simp
      then show False using h_prod0 by simp
    qed
  next
    assume hxa_z: "xa = 0"
    show "qudit_real_sgn xa * G_mag m (abs xa) = 0"
      unfolding hxa_z
      unfolding qudit_real_sgn_props(1)
      by simp
  qed

  show "xa < xb
        \<Longrightarrow> qudit_real_sgn xa * G_mag m (abs xa)
            < qudit_real_sgn xb * G_mag m (abs xb)"
  proof -
    assume h_lt: "xa < xb"
    show "qudit_real_sgn xa * G_mag m (abs xa)
          < qudit_real_sgn xb * G_mag m (abs xb)"
    proof (cases "0 < xa")
      case True
      have hxb_pos: "0 < xb" using True h_lt by linarith
      have hxa_nn: "0 \<le> xa" using True by linarith
      have sa: "qudit_real_sgn xa = 1" by (rule qudit_real_sgn_props(2)[OF True])
      have sb: "qudit_real_sgn xb = 1" by (rule qudit_real_sgn_props(2)[OF hxb_pos])
      have aa: "abs xa = xa" using True by linarith
      have ab: "abs xb = xb" using hxb_pos by linarith
      have hg_lt: "G_mag m xa < G_mag m xb"
        by (rule valid_qudit_G_magD(3)[OF hG hxa_nn h_lt])
      show ?thesis unfolding sa sb aa ab using hg_lt by simp
    next
      case False
      have h_npa: "\<not> (0 < xa)" by (rule False)
      show ?thesis
      proof (cases "xa = 0")
        case True
        have hxb_pos: "0 < xb" using True h_lt by linarith
        have sb: "qudit_real_sgn xb = 1" by (rule qudit_real_sgn_props(2)[OF hxb_pos])
        have ab: "abs xb = xb" using hxb_pos by linarith
        have hg_b: "0 < G_mag m xb"
          by (rule valid_qudit_G_magD(2)[OF hG hxb_pos])
        show ?thesis
          unfolding True qudit_real_sgn_props(1) sb ab using hg_b by simp
      next
        case False
        have hxa_neg: "xa < 0"
          using h_npa False by linarith
        have h_mxa_pos: "0 < - xa" using hxa_neg by linarith
        have sa: "qudit_real_sgn xa = - 1" by (rule qudit_real_sgn_props(3)[OF hxa_neg])
        have aa: "abs xa = - xa" using hxa_neg by linarith
        have hga_pos: "0 < G_mag m (- xa)"
          by (rule valid_qudit_G_magD(2)[OF hG h_mxa_pos])

        show ?thesis
        proof (cases "0 < xb")
          case True
          have sb: "qudit_real_sgn xb = 1" by (rule qudit_real_sgn_props(2)[OF True])
          have ab: "abs xb = xb" using True by linarith
          have hgb_pos: "0 < G_mag m xb"
            by (rule valid_qudit_G_magD(2)[OF hG True])
          show ?thesis
            unfolding sa sb aa ab using hga_pos hgb_pos by linarith
        next
          case False
          have h_npb: "\<not> (0 < xb)" by (rule False)
          show ?thesis
          proof (cases "xb = 0")
            case True
            show ?thesis
              unfolding sa aa True qudit_real_sgn_props(1) using hga_pos by simp
          next
            case False
            have hxb_neg: "xb < 0"
              using h_npb False by linarith
            have sb: "qudit_real_sgn xb = - 1" by (rule qudit_real_sgn_props(3)[OF hxb_neg])
            have ab: "abs xb = - xb" using hxb_neg by linarith
            have hmxb_nn: "0 \<le> - xb" using hxb_neg by linarith
            have hm_lt: "- xb < - xa" using h_lt by linarith
            have hg_m_lt: "G_mag m (- xb) < G_mag m (- xa)"
              by (rule valid_qudit_G_magD(3)[OF hG hmxb_nn hm_lt])
            show ?thesis
              unfolding sa sb aa ab using hg_m_lt by linarith
          qed
        qed
      qed
    qed
  qed
qed

definition qudit_u_cpass_gen ::
  "(nat \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real"
where
  "qudit_u_cpass_gen G_mag pol_sgn ell sam =
     pol_sgn * (qudit_real_sgn (qudit_jz_total ell sam)
                * G_mag (nat (abs ell)) (abs (qudit_jz_total ell sam)))"

theorem qudit_u_cpass_gen_cpt_and_sam_monotonicity:
  fixes G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and pol_sgn sam sam_a sam_b :: real
    and ell :: int
  assumes h_pol: "0 < pol_sgn"
    and hG: "valid_qudit_G_mag G_mag"
  shows "qudit_u_cpass_gen G_mag pol_sgn (- ell) (- sam)
         = - qudit_u_cpass_gen G_mag pol_sgn ell sam"
    and "(qudit_u_cpass_gen G_mag pol_sgn ell sam = 0)
         \<longleftrightarrow> (qudit_jz_total ell sam = 0)"
    and "sam_a < sam_b
         \<Longrightarrow> qudit_u_cpass_gen G_mag pol_sgn ell sam_a
             < qudit_u_cpass_gen G_mag pol_sgn ell sam_b"
    and "(qudit_u_cpass_gen G_mag pol_sgn ell sam_a
          = qudit_u_cpass_gen G_mag pol_sgn ell sam_b)
         \<longleftrightarrow> (sam_a = sam_b)"
proof -
  define m where "m = nat (abs ell)"
  have hm_neg: "nat (abs (- ell)) = m"
    unfolding m_def by simp
  have hjz_neg: "qudit_jz_total (- ell) (- sam) = - qudit_jz_total ell sam"
    by (rule qudit_jz_cpt_and_beth_zeros(1))
  have h_odd_core:
    "qudit_real_sgn (- qudit_jz_total ell sam) * G_mag m (abs (- qudit_jz_total ell sam))
     = - (qudit_real_sgn (qudit_jz_total ell sam) * G_mag m (abs (qudit_jz_total ell sam)))"
    by (rule signed_mag_odd_and_strict_mono(1)[OF hG])
  show "qudit_u_cpass_gen G_mag pol_sgn (- ell) (- sam)
        = - qudit_u_cpass_gen G_mag pol_sgn ell sam"
    unfolding qudit_u_cpass_gen_def m_def[symmetric] hm_neg hjz_neg h_odd_core
    by simp

  have h_pol_nz: "pol_sgn \<noteq> 0"
    using h_pol by linarith
  have h_zero_core:
    "(qudit_real_sgn (qudit_jz_total ell sam) * G_mag m (abs (qudit_jz_total ell sam)) = 0)
     \<longleftrightarrow> (qudit_jz_total ell sam = 0)"
    by (rule signed_mag_odd_and_strict_mono(2)[OF hG])
  show "(qudit_u_cpass_gen G_mag pol_sgn ell sam = 0) \<longleftrightarrow> (qudit_jz_total ell sam = 0)"
    unfolding qudit_u_cpass_gen_def m_def[symmetric]
    using h_pol_nz h_zero_core by simp

  have h_fwd_strict:
    "\<And>sa sb :: real. sa < sb
      \<Longrightarrow> qudit_u_cpass_gen G_mag pol_sgn ell sa < qudit_u_cpass_gen G_mag pol_sgn ell sb"
  proof -
    fix sa sb :: real
    assume h_lt: "sa < sb"
    have hjz_lt: "qudit_jz_total ell sa < qudit_jz_total ell sb"
      unfolding qudit_jz_total_def using h_lt by linarith
    have h_core_lt:
      "qudit_real_sgn (qudit_jz_total ell sa) * G_mag m (abs (qudit_jz_total ell sa))
       < qudit_real_sgn (qudit_jz_total ell sb) * G_mag m (abs (qudit_jz_total ell sb))"
      by (rule signed_mag_odd_and_strict_mono(3)[OF hG hjz_lt])
    show "qudit_u_cpass_gen G_mag pol_sgn ell sa < qudit_u_cpass_gen G_mag pol_sgn ell sb"
      unfolding qudit_u_cpass_gen_def m_def[symmetric]
      by (rule mult_strict_left_mono[OF h_core_lt h_pol])
  qed

  show "sam_a < sam_b
        \<Longrightarrow> qudit_u_cpass_gen G_mag pol_sgn ell sam_a
            < qudit_u_cpass_gen G_mag pol_sgn ell sam_b"
    by (rule h_fwd_strict)

  show "(qudit_u_cpass_gen G_mag pol_sgn ell sam_a
         = qudit_u_cpass_gen G_mag pol_sgn ell sam_b)
        \<longleftrightarrow> (sam_a = sam_b)"
  proof
    assume h_eq_u:
      "qudit_u_cpass_gen G_mag pol_sgn ell sam_a
       = qudit_u_cpass_gen G_mag pol_sgn ell sam_b"
    show "sam_a = sam_b"
    proof (rule ccontr)
      assume "sam_a \<noteq> sam_b"
      then have h_split: "sam_a < sam_b \<or> sam_b < sam_a"
        by linarith
      show False
      proof (rule disjE[OF h_split])
        assume hab: "sam_a < sam_b"
        have "qudit_u_cpass_gen G_mag pol_sgn ell sam_a
              < qudit_u_cpass_gen G_mag pol_sgn ell sam_b"
          by (rule h_fwd_strict[OF hab])
        then show False using h_eq_u by linarith
      next
        assume hba: "sam_b < sam_a"
        have "qudit_u_cpass_gen G_mag pol_sgn ell sam_b
              < qudit_u_cpass_gen G_mag pol_sgn ell sam_a"
          by (rule h_fwd_strict[OF hba])
        then show False using h_eq_u by linarith
      qed
    qed
  next
    assume "sam_a = sam_b"
    then show "qudit_u_cpass_gen G_mag pol_sgn ell sam_a
               = qudit_u_cpass_gen G_mag pol_sgn ell sam_b"
      by simp
  qed
qed

lemma vortex_disk_overlap_always_pos:
  fixes r_peak r_disk :: real
  assumes hR: "0 < r_disk"
  shows "0 < vortex_disk_overlap r_peak r_disk"
proof (cases "r_peak \<le> r_disk")
  case True
  have h_ov_one: "vortex_disk_overlap r_peak r_disk = 1"
    by (rule vortex_disk_overlap_bounds_and_antimono(1)[OF hR True])
  show ?thesis
    unfolding h_ov_one by simp
next
  case False
  have h_gt: "r_disk < r_peak"
    using False by linarith
  have h_bds:
    "0 < vortex_disk_overlap r_peak r_disk \<and> vortex_disk_overlap r_peak r_disk < 1"
    by (rule vortex_disk_overlap_bounds_and_antimono(2)[OF hR h_gt])
  show ?thesis
    by (rule conjunct1[OF h_bds])
qed

definition qudit_G_mag_linear ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real"
where
  "qudit_G_mag_linear K_port k_trans r_disk m abs_jz =
     (K_port * vortex_disk_overlap (vortex_peak_radius (int m) k_trans) r_disk) * abs_jz"

lemma qudit_G_mag_linear_valid_and_eval:
  fixes K_port k_trans r_disk pol_sgn sam :: real
    and ell :: int
  assumes hK: "0 < K_port"
    and hR: "0 < r_disk"
  shows "valid_qudit_G_mag (qudit_G_mag_linear K_port k_trans r_disk)"
    and "qudit_u_cpass_gen (qudit_G_mag_linear K_port k_trans r_disk) pol_sgn ell sam
         = (pol_sgn * K_port
            * vortex_disk_overlap (vortex_peak_radius (int (nat (abs ell))) k_trans) r_disk)
           * qudit_jz_total ell sam"
proof -
  have h_zero: "\<forall>m. qudit_G_mag_linear K_port k_trans r_disk m 0 = 0"
    unfolding qudit_G_mag_linear_def by simp

  have h_pos: "\<forall>m x. 0 < x \<longrightarrow> 0 < qudit_G_mag_linear K_port k_trans r_disk m x"
  proof (intro allI impI)
    fix m :: nat and x :: real
    assume hx: "0 < x"
    have h_ov: "0 < vortex_disk_overlap (vortex_peak_radius (int m) k_trans) r_disk"
      by (rule vortex_disk_overlap_always_pos[OF hR])
    have h_sl: "0 < K_port * vortex_disk_overlap (vortex_peak_radius (int m) k_trans) r_disk"
      by (rule mult_pos_pos[OF hK h_ov])
    show "0 < qudit_G_mag_linear K_port k_trans r_disk m x"
      unfolding qudit_G_mag_linear_def by (rule mult_pos_pos[OF h_sl hx])
  qed

  have h_mono:
    "\<forall>m x y. 0 \<le> x \<and> x < y
      \<longrightarrow> qudit_G_mag_linear K_port k_trans r_disk m x
          < qudit_G_mag_linear K_port k_trans r_disk m y"
  proof (intro allI impI)
    fix m :: nat and x y :: real
    assume h_xy: "0 \<le> x \<and> x < y"
    have hxy: "x < y" by (rule conjunct2[OF h_xy])
    have h_ov: "0 < vortex_disk_overlap (vortex_peak_radius (int m) k_trans) r_disk"
      by (rule vortex_disk_overlap_always_pos[OF hR])
    have h_sl: "0 < K_port * vortex_disk_overlap (vortex_peak_radius (int m) k_trans) r_disk"
      by (rule mult_pos_pos[OF hK h_ov])
    show "qudit_G_mag_linear K_port k_trans r_disk m x
          < qudit_G_mag_linear K_port k_trans r_disk m y"
      unfolding qudit_G_mag_linear_def
      by (rule mult_strict_left_mono[OF hxy h_sl])
  qed

  show "valid_qudit_G_mag (qudit_G_mag_linear K_port k_trans r_disk)"
    unfolding valid_qudit_G_mag_def
    using h_zero h_pos h_mono by blast

  let ?ov_e = "vortex_disk_overlap (vortex_peak_radius (int (nat (abs ell))) k_trans) r_disk"
  let ?jz = "qudit_jz_total ell sam"
  have h_sgn_abs: "qudit_real_sgn ?jz * abs ?jz = ?jz"
    by (rule qudit_real_sgn_props(6))
  have "qudit_u_cpass_gen (qudit_G_mag_linear K_port k_trans r_disk) pol_sgn ell sam
        = (pol_sgn * K_port * ?ov_e) * (qudit_real_sgn ?jz * abs ?jz)"
    unfolding qudit_u_cpass_gen_def qudit_G_mag_linear_def
    by (simp only: mult.assoc mult.commute mult.left_commute)
  also have "... = (pol_sgn * K_port * ?ov_e) * ?jz"
    unfolding h_sgn_abs ..
  finally show "qudit_u_cpass_gen (qudit_G_mag_linear K_port k_trans r_disk) pol_sgn ell sam
                = (pol_sgn * K_port * ?ov_e) * ?jz" .
qed

(* --- 4.2 Poincare-Stokes-Kugel & CPT-gespiegelte 3-Anker-SAM-Dekodierung --- *)

definition poincare_s_one :: "real \<Rightarrow> real \<Rightarrow> real" where
  "poincare_s_one theta_pol s_three =
     sqrt (max 0 (1 - s_three ^ 2)) * cos (2 * theta_pol)"

definition poincare_s_two :: "real \<Rightarrow> real \<Rightarrow> real" where
  "poincare_s_two theta_pol s_three =
     sqrt (max 0 (1 - s_three ^ 2)) * sin (2 * theta_pol)"

definition poincare_norm_sq :: "real \<Rightarrow> real \<Rightarrow> real" where
  "poincare_norm_sq theta_pol s_three =
     (poincare_s_one theta_pol s_three) ^ 2
     + (poincare_s_two theta_pol s_three) ^ 2
     + s_three ^ 2"

lemma poincare_stokes_sphere_and_equator_guard:
  fixes theta_pol s_three :: real
  shows "abs s_three \<le> 1 \<Longrightarrow> poincare_norm_sq theta_pol s_three = 1"
    and "abs s_three < 1 \<Longrightarrow> 0 < poincare_s_two (pi / 4) s_three"
    and "poincare_s_one (pi / 4) s_three = 0"
proof -
  show "abs s_three \<le> 1 \<Longrightarrow> poincare_norm_sq theta_pol s_three = 1"
  proof -
    assume hs_le: "abs s_three \<le> 1"
    have h_1ms_nn: "0 \<le> 1 - s_three" using hs_le by linarith
    have h_1ps_nn: "0 \<le> 1 + s_three" using hs_le by linarith
    have h_prod_nn: "0 \<le> (1 - s_three) * (1 + s_three)"
      by (rule mult_nonneg_nonneg[OF h_1ms_nn h_1ps_nn])
    have h_diff_sq: "(1 - s_three) * (1 + s_three) = 1 - s_three ^ 2"
      by (simp add: power2_eq_square algebra_simps)
    have h_rad_nn: "0 \<le> 1 - s_three ^ 2"
      using h_prod_nn unfolding h_diff_sq .
    have h_max_eq: "max 0 (1 - s_three ^ 2) = 1 - s_three ^ 2"
      using h_rad_nn by (simp add: max_def)
    have h_sqrt_sq: "(sqrt (1 - s_three ^ 2)) ^ 2 = 1 - s_three ^ 2"
      using h_rad_nn by simp

    let ?a = "sqrt (1 - s_three ^ 2)"
    let ?ang = "2 * theta_pol"
    have h_pa: "(?a * cos ?ang) ^ 2 = (?a ^ 2) * ((cos ?ang) ^ 2)"
      by (rule power_mult_distrib)
    have h_pb: "(?a * sin ?ang) ^ 2 = (?a ^ 2) * ((sin ?ang) ^ 2)"
      by (rule power_mult_distrib)
    have h_trig: "(cos ?ang) ^ 2 + (sin ?ang) ^ 2 = 1"
      by simp
    have "poincare_norm_sq theta_pol s_three
          = ((?a ^ 2) * ((cos ?ang) ^ 2) + (?a ^ 2) * ((sin ?ang) ^ 2)) + s_three ^ 2"
      unfolding poincare_norm_sq_def poincare_s_one_def poincare_s_two_def h_max_eq
      unfolding h_pa h_pb ..
    also have "... = (?a ^ 2) * ((cos ?ang) ^ 2 + (sin ?ang) ^ 2) + s_three ^ 2"
      unfolding distrib_left[symmetric] ..
    also have "... = (1 - s_three ^ 2) * 1 + s_three ^ 2"
      unfolding h_sqrt_sq h_trig ..
    also have "... = (1 - s_three ^ 2) + s_three ^ 2"
      unfolding mult_1_right ..
    also have "... = 1"
      by simp
    finally show "poincare_norm_sq theta_pol s_three = 1" .
  qed

  have h_ang45: "2 * (pi / 4) = pi / 2"
  proof -
    have "2 * (pi / 4) = (2 * pi) / 4"
      by (rule times_divide_eq_right)
    also have "... = pi / 2"
      by simp
    finally show ?thesis .
  qed
  have h_sin90: "sin (pi / 2) = 1" by simp
  have h_cos90: "cos (pi / 2) = 0" by simp

  show "poincare_s_one (pi / 4) s_three = 0"
    unfolding poincare_s_one_def h_ang45 h_cos90 by simp

  show "abs s_three < 1 \<Longrightarrow> 0 < poincare_s_two (pi / 4) s_three"
  proof -
    assume hs_lt: "abs s_three < 1"
    have h_1ms_pos: "0 < 1 - s_three" using hs_lt by linarith
    have h_1ps_pos: "0 < 1 + s_three" using hs_lt by linarith
    have h_prod_pos: "0 < (1 - s_three) * (1 + s_three)"
      by (rule mult_pos_pos[OF h_1ms_pos h_1ps_pos])
    have h_diff_sq: "(1 - s_three) * (1 + s_three) = 1 - s_three ^ 2"
      by (simp add: power2_eq_square algebra_simps)
    have h_rad_pos: "0 < 1 - s_three ^ 2"
      using h_prod_pos unfolding h_diff_sq .
    have h_rad_nn: "0 \<le> 1 - s_three ^ 2"
      using h_rad_pos by linarith
    have h_max_eq: "max 0 (1 - s_three ^ 2) = 1 - s_three ^ 2"
      using h_rad_nn by (simp add: max_def)
    have h_sqrt_pos: "0 < sqrt (1 - s_three ^ 2)"
      using h_rad_pos by simp
    show "0 < poincare_s_two (pi / 4) s_three"
      unfolding poincare_s_two_def h_max_eq h_ang45 h_sin90
      using h_sqrt_pos by simp
  qed
qed

definition tomo_decode_sam_disc :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> int" where
  "tomo_decode_sam_disc ym yz yp e_val =
     (if abs (e_val - ym) \<le> abs (e_val - yz) \<and> abs (e_val - ym) \<le> abs (e_val - yp)
      then - 1
      else if abs (e_val - yz) \<le> abs (e_val - yp)
           then 0
           else 1)"

lemma tomo_decode_sam_disc_robust_and_exact:
  fixes ym yz yp err :: real
  assumes h_mz: "ym < yz"
    and h_zp: "yz < yp"
    and h_err_lo: "2 * abs err < yz - ym"
    and h_err_hi: "2 * abs err < yp - yz"
  shows "tomo_decode_sam_disc ym yz yp (ym + err) = - 1"
    and "tomo_decode_sam_disc ym yz yp (yz + err) = 0"
    and "tomo_decode_sam_disc ym yz yp (yp + err) = 1"
    and "tomo_decode_sam_disc ym yz yp ym = - 1"
    and "tomo_decode_sam_disc ym yz yp yz = 0"
    and "tomo_decode_sam_disc ym yz yp yp = 1"
proof -
  have c_m:
    "abs ((ym + err) - ym) \<le> abs ((ym + err) - yz)
     \<and> abs ((ym + err) - ym) \<le> abs ((ym + err) - yp)"
    using h_mz h_zp h_err_lo h_err_hi by linarith
  show "tomo_decode_sam_disc ym yz yp (ym + err) = - 1"
    unfolding tomo_decode_sam_disc_def by (rule if_P[OF c_m])

  have c_z_not_m:
    "\<not> (abs ((yz + err) - ym) \<le> abs ((yz + err) - yz)
        \<and> abs ((yz + err) - ym) \<le> abs ((yz + err) - yp))"
    using h_mz h_zp h_err_lo h_err_hi by linarith
  have c_z_le_p:
    "abs ((yz + err) - yz) \<le> abs ((yz + err) - yp)"
    using h_mz h_zp h_err_lo h_err_hi by linarith
  have "tomo_decode_sam_disc ym yz yp (yz + err)
        = (if abs ((yz + err) - yz) \<le> abs ((yz + err) - yp) then 0 else 1)"
    unfolding tomo_decode_sam_disc_def by (rule if_not_P[OF c_z_not_m])
  also have "... = 0"
    by (rule if_P[OF c_z_le_p])
  finally show "tomo_decode_sam_disc ym yz yp (yz + err) = 0" .

  have c_p_not_m:
    "\<not> (abs ((yp + err) - ym) \<le> abs ((yp + err) - yz)
        \<and> abs ((yp + err) - ym) \<le> abs ((yp + err) - yp))"
    using h_mz h_zp h_err_lo h_err_hi by linarith
  have c_p_not_z:
    "\<not> (abs ((yp + err) - yz) \<le> abs ((yp + err) - yp))"
    using h_mz h_zp h_err_lo h_err_hi by linarith
  have "tomo_decode_sam_disc ym yz yp (yp + err)
        = (if abs ((yp + err) - yz) \<le> abs ((yp + err) - yp) then 0 else 1)"
    unfolding tomo_decode_sam_disc_def by (rule if_not_P[OF c_p_not_m])
  also have "... = 1"
    by (rule if_not_P[OF c_p_not_z])
  finally show "tomo_decode_sam_disc ym yz yp (yp + err) = 1" .

  have c_exact_m: "abs (ym - ym) \<le> abs (ym - yz) \<and> abs (ym - ym) \<le> abs (ym - yp)"
    using h_mz h_zp by linarith
  show "tomo_decode_sam_disc ym yz yp ym = - 1"
    unfolding tomo_decode_sam_disc_def by (rule if_P[OF c_exact_m])

  have c_exact_za: "\<not> (abs (yz - ym) \<le> abs (yz - yz) \<and> abs (yz - ym) \<le> abs (yz - yp))"
    using h_mz h_zp by linarith
  have c_exact_zb: "abs (yz - yz) \<le> abs (yz - yp)"
    using h_mz h_zp by linarith
  have "tomo_decode_sam_disc ym yz yp yz
        = (if abs (yz - yz) \<le> abs (yz - yp) then 0 else 1)"
    unfolding tomo_decode_sam_disc_def by (rule if_not_P[OF c_exact_za])
  also have "... = 0"
    by (rule if_P[OF c_exact_zb])
  finally show "tomo_decode_sam_disc ym yz yp yz = 0" .

  have c_exact_pa: "\<not> (abs (yp - ym) \<le> abs (yp - yz) \<and> abs (yp - ym) \<le> abs (yp - yp))"
    using h_mz h_zp by linarith
  have c_exact_pb: "\<not> (abs (yp - yz) \<le> abs (yp - yp))"
    using h_mz h_zp by linarith
  have "tomo_decode_sam_disc ym yz yp yp
        = (if abs (yp - yz) \<le> abs (yp - yp) then 0 else 1)"
    unfolding tomo_decode_sam_disc_def by (rule if_not_P[OF c_exact_pa])
  also have "... = 1"
    by (rule if_not_P[OF c_exact_pb])
  finally show "tomo_decode_sam_disc ym yz yp yp = 1" .
qed

definition tomo_forward_sam_cont :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "tomo_forward_sam_cont ym yz yp s_three =
     (if s_three \<le> 0 then yz + s_three * (yz - ym) else yz + s_three * (yp - yz))"

definition tomo_decode_sam_cont :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "tomo_decode_sam_cont ym yz yp e_val =
     (if e_val \<le> yz then - 1 + (e_val - ym) / (yz - ym) else (e_val - yz) / (yp - yz))"

lemma tomo_decode_sam_cont_exact_and_mono:
  fixes ym yz yp s_three e_a e_b :: real
  assumes h_mz: "ym < yz"
    and h_zp: "yz < yp"
  shows "tomo_decode_sam_cont ym yz yp ym = - 1"
    and "tomo_decode_sam_cont ym yz yp yz = 0"
    and "tomo_decode_sam_cont ym yz yp yp = 1"
    and "tomo_decode_sam_cont ym yz yp (tomo_forward_sam_cont ym yz yp s_three) = s_three"
    and "e_a < e_b \<Longrightarrow> tomo_decode_sam_cont ym yz yp e_a < tomo_decode_sam_cont ym yz yp e_b"
proof -
  have hd_lo_pos: "0 < yz - ym" using h_mz by linarith
  have hd_lo_nn: "0 \<le> yz - ym" using hd_lo_pos by linarith
  have hd_lo_neq: "yz - ym \<noteq> 0" using hd_lo_pos by linarith
  have hd_hi_pos: "0 < yp - yz" using h_zp by linarith
  have hd_hi_neq: "yp - yz \<noteq> 0" using hd_hi_pos by linarith

  have h_ym_le: "ym \<le> yz" using h_mz by linarith
  have h_ym_diff: "ym - ym = 0" by simp
  have "tomo_decode_sam_cont ym yz yp ym = - 1 + (ym - ym) / (yz - ym)"
    unfolding tomo_decode_sam_cont_def by (rule if_P[OF h_ym_le])
  also have "... = - 1 + 0 / (yz - ym)"
    unfolding h_ym_diff ..
  also have "... = - 1"
    by simp
  finally show "tomo_decode_sam_cont ym yz yp ym = - 1" .

  have h_yz_le: "yz \<le> yz" by simp
  have h_self_lo: "(yz - ym) / (yz - ym) = 1"
    by (rule divide_self[OF hd_lo_neq])
  have "tomo_decode_sam_cont ym yz yp yz = - 1 + (yz - ym) / (yz - ym)"
    unfolding tomo_decode_sam_cont_def by (rule if_P[OF h_yz_le])
  also have "... = - 1 + 1"
    unfolding h_self_lo ..
  also have "... = 0"
    by simp
  finally show "tomo_decode_sam_cont ym yz yp yz = 0" .

  have h_yp_nle: "\<not> (yp \<le> yz)" using h_zp by linarith
  have h_self_hi: "(yp - yz) / (yp - yz) = 1"
    by (rule divide_self[OF hd_hi_neq])
  have "tomo_decode_sam_cont ym yz yp yp = (yp - yz) / (yp - yz)"
    unfolding tomo_decode_sam_cont_def by (rule if_not_P[OF h_yp_nle])
  also have "... = 1"
    by (rule h_self_hi)
  finally show "tomo_decode_sam_cont ym yz yp yp = 1" .

  show "tomo_decode_sam_cont ym yz yp (tomo_forward_sam_cont ym yz yp s_three) = s_three"
  proof (cases "s_three \<le> 0")
    case True
    have h_fwd: "tomo_forward_sam_cont ym yz yp s_three = yz + s_three * (yz - ym)"
      unfolding tomo_forward_sam_cont_def by (rule if_P[OF True])
    have h_ms_nn: "0 \<le> - s_three" using True by linarith
    have h_prod_nn: "0 \<le> (- s_three) * (yz - ym)"
      by (rule mult_nonneg_nonneg[OF h_ms_nn hd_lo_nn])
    have h_prod_le0: "s_three * (yz - ym) \<le> 0"
      using h_prod_nn unfolding mult_minus_left by linarith
    have h_e_le: "yz + s_three * (yz - ym) \<le> yz"
      using h_prod_le0 by linarith
    have h_dist: "(1 + s_three) * (yz - ym) = 1 * (yz - ym) + s_three * (yz - ym)"
      by (rule distrib_right)
    have h_num: "(yz + s_three * (yz - ym)) - ym = (1 + s_three) * (yz - ym)"
      using h_dist unfolding mult_1_left by linarith
    have h_canc: "((1 + s_three) * (yz - ym)) / (yz - ym) = 1 + s_three"
      by (rule nonzero_mult_div_cancel_right[OF hd_lo_neq])
    have "tomo_decode_sam_cont ym yz yp (tomo_forward_sam_cont ym yz yp s_three)
          = tomo_decode_sam_cont ym yz yp (yz + s_three * (yz - ym))"
      unfolding h_fwd ..
    also have "... = - 1 + ((yz + s_three * (yz - ym)) - ym) / (yz - ym)"
      unfolding tomo_decode_sam_cont_def by (rule if_P[OF h_e_le])
    also have "... = - 1 + ((1 + s_three) * (yz - ym)) / (yz - ym)"
      unfolding h_num ..
    also have "... = - 1 + (1 + s_three)"
      unfolding h_canc ..
    also have "... = s_three"
      by linarith
    finally show ?thesis .
  next
    case False
    have hs_pos: "0 < s_three" using False by linarith
    have h_fwd: "tomo_forward_sam_cont ym yz yp s_three = yz + s_three * (yp - yz)"
      unfolding tomo_forward_sam_cont_def by (rule if_not_P[OF False])
    have h_prod_pos: "0 < s_three * (yp - yz)"
      by (rule mult_pos_pos[OF hs_pos hd_hi_pos])
    have h_e_nle: "\<not> (yz + s_three * (yp - yz) \<le> yz)"
      using h_prod_pos by linarith
    have h_num: "(yz + s_three * (yp - yz)) - yz = s_three * (yp - yz)"
      by linarith
    have h_canc: "(s_three * (yp - yz)) / (yp - yz) = s_three"
      by (rule nonzero_mult_div_cancel_right[OF hd_hi_neq])
    have "tomo_decode_sam_cont ym yz yp (tomo_forward_sam_cont ym yz yp s_three)
          = tomo_decode_sam_cont ym yz yp (yz + s_three * (yp - yz))"
      unfolding h_fwd ..
    also have "... = ((yz + s_three * (yp - yz)) - yz) / (yp - yz)"
      unfolding tomo_decode_sam_cont_def by (rule if_not_P[OF h_e_nle])
    also have "... = (s_three * (yp - yz)) / (yp - yz)"
      unfolding h_num ..
    also have "... = s_three"
      by (rule h_canc)
    finally show ?thesis .
  qed

  show "e_a < e_b \<Longrightarrow> tomo_decode_sam_cont ym yz yp e_a < tomo_decode_sam_cont ym yz yp e_b"
  proof -
    assume h_lt: "e_a < e_b"
    show "tomo_decode_sam_cont ym yz yp e_a < tomo_decode_sam_cont ym yz yp e_b"
    proof (cases "e_b \<le> yz")
      case True
      have ha_le: "e_a \<le> yz" using h_lt True by linarith
      have h_da: "tomo_decode_sam_cont ym yz yp e_a = - 1 + (e_a - ym) / (yz - ym)"
        unfolding tomo_decode_sam_cont_def by (rule if_P[OF ha_le])
      have h_db: "tomo_decode_sam_cont ym yz yp e_b = - 1 + (e_b - ym) / (yz - ym)"
        unfolding tomo_decode_sam_cont_def by (rule if_P[OF True])
      have h_num_lt: "e_a - ym < e_b - ym" using h_lt by linarith
      have h_div_lt: "(e_a - ym) / (yz - ym) < (e_b - ym) / (yz - ym)"
        by (rule divide_strict_right_mono[OF h_num_lt hd_lo_pos])
      show ?thesis
        unfolding h_da h_db using h_div_lt by linarith
    next
      case False
      have hb_gt: "yz < e_b" using False by linarith
      have h_db: "tomo_decode_sam_cont ym yz yp e_b = (e_b - yz) / (yp - yz)"
        unfolding tomo_decode_sam_cont_def by (rule if_not_P[OF False])
      show ?thesis
      proof (cases "e_a \<le> yz")
        case True
        have h_da: "tomo_decode_sam_cont ym yz yp e_a = - 1 + (e_a - ym) / (yz - ym)"
          unfolding tomo_decode_sam_cont_def by (rule if_P[OF True])
        have h_num_le: "e_a - ym \<le> yz - ym" using True by linarith
        have h_div_le: "(e_a - ym) / (yz - ym) \<le> (yz - ym) / (yz - ym)"
          by (rule divide_right_mono[OF h_num_le hd_lo_nn])
        have h_da_le0: "tomo_decode_sam_cont ym yz yp e_a \<le> 0"
          using h_div_le unfolding h_da h_self_lo by linarith
        have h_eb_pos: "0 < e_b - yz" using hb_gt by linarith
        have h_db_pos: "0 < tomo_decode_sam_cont ym yz yp e_b"
          unfolding h_db by (rule divide_pos_pos[OF h_eb_pos hd_hi_pos])
        show ?thesis
          using h_da_le0 h_db_pos by linarith
      next
        case False
        have h_da: "tomo_decode_sam_cont ym yz yp e_a = (e_a - yz) / (yp - yz)"
          unfolding tomo_decode_sam_cont_def by (rule if_not_P[OF False])
        have h_num_lt: "e_a - yz < e_b - yz" using h_lt by linarith
        have h_div_lt: "(e_a - yz) / (yp - yz) < (e_b - yz) / (yp - yz)"
          by (rule divide_strict_right_mono[OF h_num_lt hd_hi_pos])
        show ?thesis
          unfolding h_da h_db by (rule h_div_lt)
      qed
    qed
  qed
qed

definition tomo_anchor_neg :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> int \<Rightarrow> real" where
  "tomo_anchor_neg ub_neg ub_pos ell_hat =
     (if 0 \<le> ell_hat then ub_neg (nat (abs ell_hat)) else - ub_pos (nat (abs ell_hat)))"

definition tomo_anchor_zero :: "(nat \<Rightarrow> real) \<Rightarrow> int \<Rightarrow> real" where
  "tomo_anchor_zero ub_zero ell_hat =
     (if 0 \<le> ell_hat then ub_zero (nat (abs ell_hat)) else - ub_zero (nat (abs ell_hat)))"

definition tomo_anchor_pos :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> int \<Rightarrow> real" where
  "tomo_anchor_pos ub_neg ub_pos ell_hat =
     (if 0 \<le> ell_hat then ub_pos (nat (abs ell_hat)) else - ub_neg (nat (abs ell_hat)))"

lemma tomo_cpt_anchors_match_true_port:
  fixes G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and pol_sgn :: real
    and ell :: int
  assumes h_pol: "0 < pol_sgn"
    and hG: "valid_qudit_G_mag G_mag"
  defines "ub_neg \<equiv> (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1))"
    and "ub_zero \<equiv> (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 0)"
    and "ub_pos \<equiv> (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 1)"
  shows "tomo_anchor_neg ub_neg ub_pos ell = qudit_u_cpass_gen G_mag pol_sgn ell (- 1)"
    and "tomo_anchor_zero ub_zero ell = qudit_u_cpass_gen G_mag pol_sgn ell 0"
    and "tomo_anchor_pos ub_neg ub_pos ell = qudit_u_cpass_gen G_mag pol_sgn ell 1"
    and "tomo_anchor_neg ub_neg ub_pos ell < tomo_anchor_zero ub_zero ell"
    and "tomo_anchor_zero ub_zero ell < tomo_anchor_pos ub_neg ub_pos ell"
proof -
  define m where "m = nat (abs ell)"

  show h_an: "tomo_anchor_neg ub_neg ub_pos ell = qudit_u_cpass_gen G_mag pol_sgn ell (- 1)"
  proof (cases "0 \<le> ell")
    case True
    have h_ell_eq: "int m = ell"
      unfolding m_def using True by simp
    have "tomo_anchor_neg ub_neg ub_pos ell = ub_neg m"
      unfolding tomo_anchor_neg_def m_def[symmetric] by (rule if_P[OF True])
    also have "... = qudit_u_cpass_gen G_mag pol_sgn ell (- 1)"
      unfolding ub_neg_def h_ell_eq ..
    finally show ?thesis .
  next
    case False
    have h_ell_eq: "- int m = ell"
      unfolding m_def using False by linarith
    have h_cpt_raw:
      "qudit_u_cpass_gen G_mag pol_sgn (- int m) (- (1 :: real))
       = - qudit_u_cpass_gen G_mag pol_sgn (int m) 1"
      by (rule qudit_u_cpass_gen_cpt_and_sam_monotonicity(1)[where G_mag = G_mag
            and pol_sgn = pol_sgn and ell = "int m" and sam = 1, OF h_pol hG])
    have "tomo_anchor_neg ub_neg ub_pos ell = - ub_pos m"
      unfolding tomo_anchor_neg_def m_def[symmetric] by (rule if_not_P[OF False])
    also have "... = - qudit_u_cpass_gen G_mag pol_sgn (int m) 1"
      unfolding ub_pos_def ..
    also have "... = qudit_u_cpass_gen G_mag pol_sgn (- int m) (- 1)"
      using h_cpt_raw by (rule sym)
    also have "... = qudit_u_cpass_gen G_mag pol_sgn ell (- 1)"
      unfolding h_ell_eq ..
    finally show ?thesis .
  qed

  show h_az: "tomo_anchor_zero ub_zero ell = qudit_u_cpass_gen G_mag pol_sgn ell 0"
  proof (cases "0 \<le> ell")
    case True
    have h_ell_eq: "int m = ell"
      unfolding m_def using True by simp
    have "tomo_anchor_zero ub_zero ell = ub_zero m"
      unfolding tomo_anchor_zero_def m_def[symmetric] by (rule if_P[OF True])
    also have "... = qudit_u_cpass_gen G_mag pol_sgn ell 0"
      unfolding ub_zero_def h_ell_eq ..
    finally show ?thesis .
  next
    case False
    have h_ell_eq: "- int m = ell"
      unfolding m_def using False by linarith
    have h_cpt_z:
      "qudit_u_cpass_gen G_mag pol_sgn (- int m) (- (0 :: real))
       = - qudit_u_cpass_gen G_mag pol_sgn (int m) 0"
      by (rule qudit_u_cpass_gen_cpt_and_sam_monotonicity(1)[where G_mag = G_mag
            and pol_sgn = pol_sgn and ell = "int m" and sam = 0, OF h_pol hG])
    have h_mz_zero: "- (0 :: real) = 0" by simp
    have h_cpt_zero:
      "- qudit_u_cpass_gen G_mag pol_sgn (int m) 0
       = qudit_u_cpass_gen G_mag pol_sgn (- int m) 0"
      using h_cpt_z unfolding h_mz_zero by (rule sym)
    have "tomo_anchor_zero ub_zero ell = - ub_zero m"
      unfolding tomo_anchor_zero_def m_def[symmetric] by (rule if_not_P[OF False])
    also have "... = - qudit_u_cpass_gen G_mag pol_sgn (int m) 0"
      unfolding ub_zero_def ..
    also have "... = qudit_u_cpass_gen G_mag pol_sgn (- int m) 0"
      by (rule h_cpt_zero)
    also have "... = qudit_u_cpass_gen G_mag pol_sgn ell 0"
      unfolding h_ell_eq ..
    finally show ?thesis .
  qed

  show h_ap: "tomo_anchor_pos ub_neg ub_pos ell = qudit_u_cpass_gen G_mag pol_sgn ell 1"
  proof (cases "0 \<le> ell")
    case True
    have h_ell_eq: "int m = ell"
      unfolding m_def using True by simp
    have "tomo_anchor_pos ub_neg ub_pos ell = ub_pos m"
      unfolding tomo_anchor_pos_def m_def[symmetric] by (rule if_P[OF True])
    also have "... = qudit_u_cpass_gen G_mag pol_sgn ell 1"
      unfolding ub_pos_def h_ell_eq ..
    finally show ?thesis .
  next
    case False
    have h_ell_eq: "- int m = ell"
      unfolding m_def using False by linarith
    have h_cpt_p:
      "qudit_u_cpass_gen G_mag pol_sgn (- int m) (- (- (1 :: real)))
       = - qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1)"
      by (rule qudit_u_cpass_gen_cpt_and_sam_monotonicity(1)[where G_mag = G_mag
            and pol_sgn = pol_sgn and ell = "int m" and sam = "- 1", OF h_pol hG])
    have h_mm_one: "- (- (1 :: real)) = 1" by simp
    have h_cpt_one:
      "- qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1)
       = qudit_u_cpass_gen G_mag pol_sgn (- int m) 1"
      using h_cpt_p unfolding h_mm_one by (rule sym)
    have "tomo_anchor_pos ub_neg ub_pos ell = - ub_neg m"
      unfolding tomo_anchor_pos_def m_def[symmetric] by (rule if_not_P[OF False])
    also have "... = - qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1)"
      unfolding ub_neg_def ..
    also have "... = qudit_u_cpass_gen G_mag pol_sgn (- int m) 1"
      by (rule h_cpt_one)
    also have "... = qudit_u_cpass_gen G_mag pol_sgn ell 1"
      unfolding h_ell_eq ..
    finally show ?thesis .
  qed

  have hm_lt_z: "(- 1 :: real) < 0" by simp
  have hz_lt_p: "(0 :: real) < 1" by simp
  show "tomo_anchor_neg ub_neg ub_pos ell < tomo_anchor_zero ub_zero ell"
    unfolding h_an h_az
    by (rule qudit_u_cpass_gen_cpt_and_sam_monotonicity(3)[OF h_pol hG hm_lt_z])
  show "tomo_anchor_zero ub_zero ell < tomo_anchor_pos ub_neg ub_pos ell"
    unfolding h_az h_ap
    by (rule qudit_u_cpass_gen_cpt_and_sam_monotonicity(3)[OF h_pol hG hz_lt_p])
qed

(* --- 4.3 Blinder 4-Kanal-Qudit-Dekoder & Globale 33-Zustands-Injektivitaet --- *)

lemma int_abs_eq_nat_cases:
  fixes e :: int
    and m :: nat
  assumes h_abs: "abs e = int m"
  shows "e = int m \<or> e = - int m"
proof (cases "0 \<le> e")
  case True
  have "abs e = e" using True by linarith
  then have "e = int m" using h_abs by simp
  then show ?thesis by (rule disjI1)
next
  case False
  have "abs e = - e" using False by linarith
  then have "- e = int m" using h_abs by simp
  then have "e = - int m" by linarith
  then show ?thesis by (rule disjI2)
qed

lemma int_nonzero_bounded_to_nat_window:
  fixes e :: int
    and m_max :: nat
  assumes h_nz: "e \<noteq> 0"
    and h_hi: "abs e \<le> int m_max"
  defines "m \<equiv> nat (abs e)"
  shows "abs e = int m"
    and "1 \<le> m"
    and "m \<le> m_max"
proof -
  have h_abs_pos: "0 < abs e"
    using h_nz by linarith
  show h_eq: "abs e = int m"
    unfolding m_def by simp
  have "0 < int m"
    unfolding h_eq[symmetric] by (rule h_abs_pos)
  then have hm_pos: "0 < m"
    by simp
  show "1 \<le> m"
    using hm_pos by linarith
  have "int m \<le> int m_max"
    unfolding h_eq[symmetric] by (rule h_hi)
  then show "m \<le> m_max"
    by simp
qed

fun tomo_match_abs_ell :: "(nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> nat" where
  "tomo_match_abs_ell g_bank g_obs 0 = 0"
| "tomo_match_abs_ell g_bank g_obs (Suc m) =
     (if g_obs = g_bank (Suc m) then Suc m else tomo_match_abs_ell g_bank g_obs m)"

lemma tomo_match_abs_ell_exact:
  fixes g_bank :: "nat \<Rightarrow> real"
    and m_true m_max :: nat
  assumes h_le: "m_true \<le> m_max"
    and h_inj: "\<And>ma mb. \<lbrakk>ma \<le> m_max; mb \<le> m_max; g_bank ma = g_bank mb\<rbrakk> \<Longrightarrow> ma = mb"
  shows "tomo_match_abs_ell g_bank (g_bank m_true) m_max = m_true"
  using h_le h_inj
proof (induct m_max)
  case 0
  then have "m_true = 0" by linarith
  then show ?case by simp
next
  case (Suc m_max)
  show ?case
  proof (cases "m_true = Suc m_max")
    case True
    then show ?thesis by simp
  next
    case False
    have h_true_le: "m_true \<le> m_max"
      using Suc.prems(1) False by linarith
    have h_suc_le: "Suc m_max \<le> Suc m_max"
      by simp
    have h_neq_g: "g_bank m_true \<noteq> g_bank (Suc m_max)"
    proof (rule notI)
      assume h_eq_g: "g_bank m_true = g_bank (Suc m_max)"
      have "m_true = Suc m_max"
        by (rule Suc.prems(2)[OF Suc.prems(1) h_suc_le h_eq_g])
      then show False
        using False by simp
    qed
    have h_ih: "tomo_match_abs_ell g_bank (g_bank m_true) m_max = m_true"
    proof (rule Suc.hyps[OF h_true_le])
      fix ma mb :: nat
      assume hma: "ma \<le> m_max" and hmb: "mb \<le> m_max" and hg: "g_bank ma = g_bank mb"
      have hma_s: "ma \<le> Suc m_max" using hma by linarith
      have hmb_s: "mb \<le> Suc m_max" using hmb by linarith
      show "ma = mb"
        by (rule Suc.prems(2)[OF hma_s hmb_s hg])
    qed
    show ?thesis
      using h_neq_g h_ih by simp
  qed
qed

lemma helix_g_phiphi_nat_bank_inj:
  fixes beta_phi z_m r_rms :: real
    and ma mb :: nat
  assumes hz: "z_m \<noteq> 0"
    and hr: "0 < r_rms"
    and h_eq: "helix_g_phiphi beta_phi (real ma) z_m r_rms
               = helix_g_phiphi beta_phi (real mb) z_m r_rms"
  shows "ma = mb"
proof -
  have h_iff:
    "(abs (real ma) = abs (real mb))
     \<longleftrightarrow> (helix_g_phiphi beta_phi (real ma) z_m r_rms
          = helix_g_phiphi beta_phi (real mb) z_m r_rms)"
    by (rule helix_g_phiphi_abs_ell_strict_mono_and_inj(2)[OF hz hr])
  have h_abs_eq: "abs (real ma) = abs (real mb)"
    using h_iff h_eq by blast
  have h_real_eq: "real ma = real mb"
    using h_abs_eq by simp
  show "ma = mb"
    using h_real_eq by simp
qed

record qudit_obs_vierkanal =
  qobs_g_phiphi :: real
  qobs_ne_zero  :: real
  qobs_jf_ring  :: "nat \<Rightarrow> real"
  qobs_u_cpass  :: real

definition tomo_observe_qudit ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> bool \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> (nat \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real
   \<Rightarrow> int \<Rightarrow> real \<Rightarrow> qudit_obs_vierkanal"
where
  "tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
     hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell sam =
     \<lparr> qobs_g_phiphi = helix_g_phiphi beta_phi (real_of_int ell) z_m r_rms,
       qobs_ne_zero  = center_plasma_ne ne_boden delta_ne_ign ell,
       qobs_jf_ring  = spintronic_jf_ring 32 hat_spp
                         (A_rad_prof (nat (abs ell))) om_tau k_tr_r ell,
       qobs_u_cpass  = qudit_u_cpass_gen G_mag pol_sgn ell sam \<rparr>"

definition tomo_decode_oam_blind ::
  "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> bool \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> qudit_obs_vierkanal \<Rightarrow> int"
where
  "tomo_decode_oam_blind m_max beta_phi z_m r_rms
     hat_spp A_rad_prof om_tau k_tr_r obs =
     (let g_bank  = (\<lambda>m. helix_g_phiphi beta_phi (real m) z_m r_rms);
          jf_bank = (\<lambda>m. spintronic_jf_ring 32 hat_spp (A_rad_prof m) om_tau k_tr_r (int m));
          m_hat   = tomo_match_abs_ell g_bank (qobs_g_phiphi obs) m_max
      in if m_hat = 0 then 0
         else if hat_spp \<and> odd m_hat
              then (if 0 \<le> ring_inner_prod 32
                             (ring_even_part 32 (qobs_jf_ring obs))
                             (ring_even_part 32 (jf_bank m_hat))
                    then int m_hat else - int m_hat)
              else (if 0 \<le> ring_inner_prod 32
                             (ring_odd_part 32 (qobs_jf_ring obs))
                             (ring_odd_part 32 (jf_bank m_hat))
                    then int m_hat else - int m_hat))"

definition tomo_decode_sam_disc_blind ::
  "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> bool \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> (nat \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real
   \<Rightarrow> qudit_obs_vierkanal \<Rightarrow> int"
where
  "tomo_decode_sam_disc_blind m_max beta_phi z_m r_rms
     hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs =
     (let ell_hat = tomo_decode_oam_blind m_max beta_phi z_m r_rms
                      hat_spp A_rad_prof om_tau k_tr_r obs;
          ub_neg  = (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1));
          ub_zero = (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 0);
          ub_pos  = (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 1);
          ym      = tomo_anchor_neg ub_neg ub_pos ell_hat;
          yz      = tomo_anchor_zero ub_zero ell_hat;
          yp      = tomo_anchor_pos ub_neg ub_pos ell_hat
      in tomo_decode_sam_disc ym yz yp (qobs_u_cpass obs))"

definition tomo_decode_sam_cont_blind ::
  "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> bool \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real
   \<Rightarrow> (nat \<Rightarrow> real \<Rightarrow> real) \<Rightarrow> real
   \<Rightarrow> qudit_obs_vierkanal \<Rightarrow> real"
where
  "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
     hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs =
     (let ell_hat = tomo_decode_oam_blind m_max beta_phi z_m r_rms
                      hat_spp A_rad_prof om_tau k_tr_r obs;
          ub_neg  = (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1));
          ub_zero = (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 0);
          ub_pos  = (\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 1);
          ym      = tomo_anchor_neg ub_neg ub_pos ell_hat;
          yz      = tomo_anchor_zero ub_zero ell_hat;
          yp      = tomo_anchor_pos ub_neg ub_pos ell_hat
      in tomo_decode_sam_cont ym yz yp (qobs_u_cpass obs))"

theorem tomo_decode_oam_blind_exact:
  fixes m_max :: nat
    and beta_phi z_m r_rms ne_boden delta_ne_ign :: real
    and hat_spp :: bool
    and A_rad_prof :: "nat \<Rightarrow> real"
    and om_tau k_tr_r pol_sgn sam :: real
    and G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and ell :: int
  assumes hz: "z_m \<noteq> 0"
    and hr: "0 < r_rms"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_max15: "m_max \<le> 15"
    and hA_prof: "\<And>m. \<lbrakk>1 \<le> m; m \<le> m_max\<rbrakk> \<Longrightarrow> A_rad_prof m \<noteq> 0"
    and h_ell_bd: "abs ell \<le> int m_max"
  shows "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r
           (tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
              hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell sam)
         = ell"
proof -
  let ?obs = "tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
                hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell sam"
  let ?g_bank = "\<lambda>m. helix_g_phiphi beta_phi (real m) z_m r_rms"
  let ?jf_bank = "\<lambda>m. spintronic_jf_ring 32 hat_spp (A_rad_prof m) om_tau k_tr_r (int m)"
  define m where "m = nat (abs ell)"

  have h_sel_g:
    "qobs_g_phiphi ?obs = helix_g_phiphi beta_phi (real_of_int ell) z_m r_rms"
    unfolding tomo_observe_qudit_def by simp
  have h_sel_jf:
    "qobs_jf_ring ?obs = spintronic_jf_ring 32 hat_spp (A_rad_prof m) om_tau k_tr_r ell"
    unfolding tomo_observe_qudit_def m_def[symmetric] by simp

  have h_int_m: "int m = abs ell"
    unfolding m_def by simp
  have h_abs_int_m: "abs ell = int m"
    using h_int_m by (rule sym)
  have h_real_m: "real m = abs (real_of_int ell)"
  proof -
    have "real m = real_of_int (int m)" by simp
    also have "... = real_of_int (abs ell)" unfolding h_int_m ..
    also have "... = abs (real_of_int ell)" by simp
    finally show ?thesis .
  qed
  have h_g_eq_bank: "qobs_g_phiphi ?obs = ?g_bank m"
    unfolding h_sel_g h_real_m
    using helix_g_phiphi_even_and_abs(2)[where beta_phi = beta_phi
            and ell = "real_of_int ell" and z_m = z_m and r_rms = r_rms]
    by (rule sym)

  have hm_le_max: "m \<le> m_max"
  proof -
    have "int m \<le> int m_max"
      unfolding h_int_m by (rule h_ell_bd)
    then show ?thesis by simp
  qed

  have hm_match: "tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max = m"
    unfolding h_g_eq_bank
  proof (rule tomo_match_abs_ell_exact[OF hm_le_max])
    fix ma mb :: nat
    assume "ma \<le> m_max" and "mb \<le> m_max" and hg_ab: "?g_bank ma = ?g_bank mb"
    show "ma = mb"
      by (rule helix_g_phiphi_nat_bank_inj[OF hz hr hg_ab])
  qed

  have h_dec_step:
    "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
     = (if m = 0 then 0
        else if hat_spp \<and> odd m
             then (if 0 \<le> ring_inner_prod 32
                            (ring_even_part 32 (qobs_jf_ring ?obs))
                            (ring_even_part 32 (?jf_bank m))
                   then int m else - int m)
             else (if 0 \<le> ring_inner_prod 32
                            (ring_odd_part 32 (qobs_jf_ring ?obs))
                            (ring_odd_part 32 (?jf_bank m))
                   then int m else - int m))"
  proof -
    have "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
          = (let g_bank  = ?g_bank;
                 jf_bank = ?jf_bank;
                 m_hat   = tomo_match_abs_ell g_bank (qobs_g_phiphi ?obs) m_max
             in if m_hat = 0 then 0
                else if hat_spp \<and> odd m_hat
                     then (if 0 \<le> ring_inner_prod 32
                                    (ring_even_part 32 (qobs_jf_ring ?obs))
                                    (ring_even_part 32 (jf_bank m_hat))
                           then int m_hat else - int m_hat)
                     else (if 0 \<le> ring_inner_prod 32
                                    (ring_odd_part 32 (qobs_jf_ring ?obs))
                                    (ring_odd_part 32 (jf_bank m_hat))
                           then int m_hat else - int m_hat))"
      unfolding tomo_decode_oam_blind_def ..
    also have "... =
        (if tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max = 0 then 0
         else if hat_spp \<and> odd (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max)
              then (if 0 \<le> ring_inner_prod 32
                             (ring_even_part 32 (qobs_jf_ring ?obs))
                             (ring_even_part 32 (?jf_bank (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max)))
                    then int (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max)
                    else - int (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max))
              else (if 0 \<le> ring_inner_prod 32
                             (ring_odd_part 32 (qobs_jf_ring ?obs))
                             (ring_odd_part 32 (?jf_bank (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max)))
                    then int (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max)
                    else - int (tomo_match_abs_ell ?g_bank (qobs_g_phiphi ?obs) m_max)))"
      unfolding Let_def ..
    also have "... =
        (if m = 0 then 0
         else if hat_spp \<and> odd m
              then (if 0 \<le> ring_inner_prod 32
                             (ring_even_part 32 (qobs_jf_ring ?obs))
                             (ring_even_part 32 (?jf_bank m))
                    then int m else - int m)
              else (if 0 \<le> ring_inner_prod 32
                             (ring_odd_part 32 (qobs_jf_ring ?obs))
                             (ring_odd_part 32 (?jf_bank m))
                    then int m else - int m))"
      unfolding hm_match ..
    finally show ?thesis .
  qed

  show ?thesis
  proof (cases "ell = 0")
    case True
    have hm_zero: "m = 0"
      unfolding m_def True by simp
    have h_eval_z:
      "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs = 0"
      unfolding h_dec_step
      by (rule if_P[OF hm_zero])
    have h_sym_z: "0 = ell"
      using True by (rule sym)
    show ?thesis
      by (rule trans[OF h_eval_z h_sym_z])
  next
    case False
    have hm_lo: "1 \<le> m"
      unfolding m_def
      by (rule int_nonzero_bounded_to_nat_window(2)[OF False h_ell_bd])
    have hm_hi15: "m \<le> 15"
      using hm_le_max hm_max15 by linarith
    have hm_nz: "m \<noteq> 0"
      using hm_lo by linarith
    have hA_nz: "A_rad_prof m \<noteq> 0"
      by (rule hA_prof[OF hm_lo hm_le_max])
    have h_ell_pm: "ell = int m \<or> ell = - int m"
      by (rule int_abs_eq_nat_cases[OF h_abs_int_m])

    have h_dec_nz:
      "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
       = (if hat_spp \<and> odd m
          then (if 0 \<le> ring_inner_prod 32
                         (ring_even_part 32 (qobs_jf_ring ?obs))
                         (ring_even_part 32 (?jf_bank m))
                then int m else - int m)
          else (if 0 \<le> ring_inner_prod 32
                         (ring_odd_part 32 (qobs_jf_ring ?obs))
                         (ring_odd_part 32 (?jf_bank m))
                then int m else - int m))"
      unfolding h_dec_step by (rule if_not_P[OF hm_nz])

    have h_pos_ev:
      "0 < ring_inner_prod 32 (ring_even_part 32 (?jf_bank m)) (ring_even_part 32 (?jf_bank m))"
      by (rule spintronic_32pt_oam_sign_correlator_separation(1)[where hat_spp = hat_spp
            and A_rad = "A_rad_prof m" and om_tau = om_tau and k_tr_r = k_tr_r and m = m,
            OF hA_nz hk_gt hk_lt hm_lo hm_hi15])
    have h_pos_od:
      "0 < ring_inner_prod 32 (ring_odd_part 32 (?jf_bank m)) (ring_odd_part 32 (?jf_bank m))"
      by (rule spintronic_32pt_oam_sign_correlator_separation(2)[where hat_spp = hat_spp
            and A_rad = "A_rad_prof m" and om_tau = om_tau and k_tr_r = k_tr_r and m = m,
            OF hA_nz hk_gt hk_lt hm_lo hm_hi15])

    show ?thesis
    proof (rule disjE[OF h_ell_pm])
      assume h_ep: "ell = int m"
      have h_sym_ep: "int m = ell"
        using h_ep by (rule sym)
      have h_jf_eq: "qobs_jf_ring ?obs = ?jf_bank m"
        unfolding h_sel_jf
        unfolding h_ep ..
      have h_nn_ev:
        "0 \<le> ring_inner_prod 32 (ring_even_part 32 (?jf_bank m)) (ring_even_part 32 (?jf_bank m))"
        using h_pos_ev by linarith
      have h_nn_od:
        "0 \<le> ring_inner_prod 32 (ring_odd_part 32 (?jf_bank m)) (ring_odd_part 32 (?jf_bank m))"
        using h_pos_od by linarith
      have h_eval_p:
        "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
         = int m"
      proof (cases "hat_spp \<and> odd m")
        case True
        have "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
              = (if 0 \<le> ring_inner_prod 32
                           (ring_even_part 32 (?jf_bank m))
                           (ring_even_part 32 (?jf_bank m))
                 then int m else - int m)"
          unfolding h_dec_nz
          unfolding h_jf_eq
          by (rule if_P[OF True])
        also have "... = int m"
          by (rule if_P[OF h_nn_ev])
        finally show ?thesis .
      next
        case False
        have "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
              = (if 0 \<le> ring_inner_prod 32
                           (ring_odd_part 32 (?jf_bank m))
                           (ring_odd_part 32 (?jf_bank m))
                 then int m else - int m)"
          unfolding h_dec_nz
          unfolding h_jf_eq
          by (rule if_not_P[OF False])
        also have "... = int m"
          by (rule if_P[OF h_nn_od])
        finally show ?thesis .
      qed
      show ?thesis
        by (rule trans[OF h_eval_p h_sym_ep])
    next
      assume h_em: "ell = - int m"
      have h_sym_em: "- int m = ell"
        using h_em by (rule sym)
      let ?jf_neg = "spintronic_jf_ring 32 hat_spp (A_rad_prof m) om_tau k_tr_r (- int m)"
      have h_jf_eq: "qobs_jf_ring ?obs = ?jf_neg"
        unfolding h_sel_jf
        unfolding h_em ..
      show ?thesis
      proof (cases "hat_spp \<and> odd m")
        case True
        have h_spp: "hat_spp" by (rule conjunct1[OF True])
        have h_odd: "odd m" by (rule conjunct2[OF True])
        have h_neg_ev:
          "ring_inner_prod 32 (ring_even_part 32 ?jf_neg) (ring_even_part 32 (?jf_bank m)) < 0"
          by (rule spintronic_32pt_oam_sign_correlator_separation(3)[where hat_spp = hat_spp
                and A_rad = "A_rad_prof m" and om_tau = om_tau and k_tr_r = k_tr_r and m = m,
                OF hA_nz hk_gt hk_lt hm_lo hm_hi15 h_spp h_odd])
        have h_not_nn_ev:
          "\<not> (0 \<le> ring_inner_prod 32 (ring_even_part 32 ?jf_neg) (ring_even_part 32 (?jf_bank m)))"
          using h_neg_ev by linarith
        have h_eval_m:
          "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
           = - int m"
        proof -
          have "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
                = (if 0 \<le> ring_inner_prod 32
                             (ring_even_part 32 ?jf_neg)
                             (ring_even_part 32 (?jf_bank m))
                   then int m else - int m)"
            unfolding h_dec_nz
            unfolding h_jf_eq
            by (rule if_P[OF True])
          also have "... = - int m"
            by (rule if_not_P[OF h_not_nn_ev])
          finally show ?thesis .
        qed
        show ?thesis
          by (rule trans[OF h_eval_m h_sym_em])
      next
        case False
        have h_ev_or: "even m \<or> \<not> hat_spp"
          using False by blast
        have h_neg_od:
          "ring_inner_prod 32 (ring_odd_part 32 ?jf_neg) (ring_odd_part 32 (?jf_bank m)) < 0"
          by (rule spintronic_32pt_oam_sign_correlator_separation(4)[where hat_spp = hat_spp
                and A_rad = "A_rad_prof m" and om_tau = om_tau and k_tr_r = k_tr_r and m = m,
                OF hA_nz hk_gt hk_lt hm_lo hm_hi15 h_ev_or])
        have h_not_nn_od:
          "\<not> (0 \<le> ring_inner_prod 32 (ring_odd_part 32 ?jf_neg) (ring_odd_part 32 (?jf_bank m)))"
          using h_neg_od by linarith
        have h_eval_m:
          "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
           = - int m"
        proof -
          have "tomo_decode_oam_blind m_max beta_phi z_m r_rms hat_spp A_rad_prof om_tau k_tr_r ?obs
                = (if 0 \<le> ring_inner_prod 32
                             (ring_odd_part 32 ?jf_neg)
                             (ring_odd_part 32 (?jf_bank m))
                   then int m else - int m)"
            unfolding h_dec_nz
            unfolding h_jf_eq
            by (rule if_not_P[OF False])
          also have "... = - int m"
            by (rule if_not_P[OF h_not_nn_od])
          finally show ?thesis .
        qed
        show ?thesis
          by (rule trans[OF h_eval_m h_sym_em])
      qed
    qed
  qed
qed

theorem tomo_blind_qudit_discrete_exact_recovery:
  fixes m_max :: nat
    and beta_phi z_m r_rms ne_boden delta_ne_ign :: real
    and hat_spp :: bool
    and A_rad_prof :: "nat \<Rightarrow> real"
    and om_tau k_tr_r pol_sgn :: real
    and G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and ell sam_i :: int
  assumes hz: "z_m \<noteq> 0"
    and hr: "0 < r_rms"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_max15: "m_max \<le> 15"
    and hA_prof: "\<And>m. \<lbrakk>1 \<le> m; m \<le> m_max\<rbrakk> \<Longrightarrow> A_rad_prof m \<noteq> 0"
    and h_pol: "0 < pol_sgn"
    and hG: "valid_qudit_G_mag G_mag"
    and h_ell_bd: "abs ell \<le> int m_max"
    and h_sam_in: "sam_i \<in> {- 1, 0, 1}"
  defines "obs \<equiv> tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
                   hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell (real_of_int sam_i)"
  shows "tomo_decode_oam_blind m_max beta_phi z_m r_rms
           hat_spp A_rad_prof om_tau k_tr_r obs = ell"
    and "tomo_decode_sam_disc_blind m_max beta_phi z_m r_rms
           hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs = sam_i"
    and "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
           hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs = real_of_int sam_i"
proof -
  show h_oam:
    "tomo_decode_oam_blind m_max beta_phi z_m r_rms
       hat_spp A_rad_prof om_tau k_tr_r obs = ell"
    unfolding obs_def
    by (rule tomo_decode_oam_blind_exact[OF
          hz hr hk_gt hk_lt hm_max15 hA_prof h_ell_bd])

  let ?ub_neg = "\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) (- 1)"
  let ?ub_zero = "\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 0"
  let ?ub_pos = "\<lambda>m. qudit_u_cpass_gen G_mag pol_sgn (int m) 1"
  let ?ym = "tomo_anchor_neg ?ub_neg ?ub_pos ell"
  let ?yz = "tomo_anchor_zero ?ub_zero ell"
  let ?yp = "tomo_anchor_pos ?ub_neg ?ub_pos ell"

  have h_an: "?ym = qudit_u_cpass_gen G_mag pol_sgn ell (- 1)"
    by (rule tomo_cpt_anchors_match_true_port(1)[OF h_pol hG])
  have h_az: "?yz = qudit_u_cpass_gen G_mag pol_sgn ell 0"
    by (rule tomo_cpt_anchors_match_true_port(2)[OF h_pol hG])
  have h_ap: "?yp = qudit_u_cpass_gen G_mag pol_sgn ell 1"
    by (rule tomo_cpt_anchors_match_true_port(3)[OF h_pol hG])
  have h_mz: "?ym < ?yz"
    by (rule tomo_cpt_anchors_match_true_port(4)[OF h_pol hG])
  have h_zp: "?yz < ?yp"
    by (rule tomo_cpt_anchors_match_true_port(5)[OF h_pol hG])

  have h_sel_u:
    "qobs_u_cpass obs = qudit_u_cpass_gen G_mag pol_sgn ell (real_of_int sam_i)"
    unfolding obs_def tomo_observe_qudit_def by simp
  have h_err0_lo: "2 * abs (0 :: real) < ?yz - ?ym"
    using h_mz by simp
  have h_err0_hi: "2 * abs (0 :: real) < ?yp - ?yz"
    using h_zp by simp

  have h_disc_unfold:
    "tomo_decode_sam_disc_blind m_max beta_phi z_m r_rms
       hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs
     = tomo_decode_sam_disc ?ym ?yz ?yp
         (qudit_u_cpass_gen G_mag pol_sgn ell (real_of_int sam_i))"
  proof -
    have "tomo_decode_sam_disc_blind m_max beta_phi z_m r_rms
            hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs
          = tomo_decode_sam_disc
              (tomo_anchor_neg ?ub_neg ?ub_pos
                 (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r obs))
              (tomo_anchor_zero ?ub_zero
                 (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r obs))
              (tomo_anchor_pos ?ub_neg ?ub_pos
                 (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r obs))
              (qobs_u_cpass obs)"
      unfolding tomo_decode_sam_disc_blind_def Let_def ..
    also have "... = tomo_decode_sam_disc ?ym ?yz ?yp
                       (qudit_u_cpass_gen G_mag pol_sgn ell (real_of_int sam_i))"
      unfolding h_oam
      unfolding h_sel_u ..
    finally show ?thesis .
  qed

  have h_cont_unfold:
    "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
       hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs
     = tomo_decode_sam_cont ?ym ?yz ?yp
         (qudit_u_cpass_gen G_mag pol_sgn ell (real_of_int sam_i))"
  proof -
    have "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
            hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs
          = tomo_decode_sam_cont
              (tomo_anchor_neg ?ub_neg ?ub_pos
                 (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r obs))
              (tomo_anchor_zero ?ub_zero
                 (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r obs))
              (tomo_anchor_pos ?ub_neg ?ub_pos
                 (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r obs))
              (qobs_u_cpass obs)"
      unfolding tomo_decode_sam_cont_blind_def Let_def ..
    also have "... = tomo_decode_sam_cont ?ym ?yz ?yp
                       (qudit_u_cpass_gen G_mag pol_sgn ell (real_of_int sam_i))"
      unfolding h_oam
      unfolding h_sel_u ..
    finally show ?thesis .
  qed

  have h_sam_cases: "sam_i = - 1 \<or> (sam_i = 0 \<or> sam_i = 1)"
    using h_sam_in by simp

  show "tomo_decode_sam_disc_blind m_max beta_phi z_m r_rms
          hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs = sam_i"
  proof (rule disjE[OF h_sam_cases])
    assume hs_m: "sam_i = - 1"
    have hr_m: "real_of_int (- 1 :: int) = - 1" by simp
    show ?thesis
      unfolding h_disc_unfold hs_m hr_m h_an[symmetric]
      by (rule tomo_decode_sam_disc_robust_and_exact(4)[OF h_mz h_zp h_err0_lo h_err0_hi])
  next
    assume hs_01: "sam_i = 0 \<or> sam_i = 1"
    show ?thesis
    proof (rule disjE[OF hs_01])
      assume hs_z: "sam_i = 0"
      have hr_z: "real_of_int (0 :: int) = 0" by simp
      show ?thesis
        unfolding h_disc_unfold hs_z hr_z h_az[symmetric]
        by (rule tomo_decode_sam_disc_robust_and_exact(5)[OF h_mz h_zp h_err0_lo h_err0_hi])
    next
      assume hs_p: "sam_i = 1"
      have hr_p: "real_of_int (1 :: int) = 1" by simp
      show ?thesis
        unfolding h_disc_unfold hs_p hr_p h_ap[symmetric]
        by (rule tomo_decode_sam_disc_robust_and_exact(6)[OF h_mz h_zp h_err0_lo h_err0_hi])
    qed
  qed

  show "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
          hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn obs = real_of_int sam_i"
  proof (rule disjE[OF h_sam_cases])
    assume hs_m: "sam_i = - 1"
    have hr_m: "real_of_int (- 1 :: int) = - 1" by simp
    show ?thesis
      unfolding h_cont_unfold hs_m hr_m h_an[symmetric]
      by (rule tomo_decode_sam_cont_exact_and_mono(1)[OF h_mz h_zp])
  next
    assume hs_01: "sam_i = 0 \<or> sam_i = 1"
    show ?thesis
    proof (rule disjE[OF hs_01])
      assume hs_z: "sam_i = 0"
      have hr_z: "real_of_int (0 :: int) = 0" by simp
      show ?thesis
        unfolding h_cont_unfold hs_z hr_z h_az[symmetric]
        by (rule tomo_decode_sam_cont_exact_and_mono(2)[OF h_mz h_zp])
    next
      assume hs_p: "sam_i = 1"
      have hr_p: "real_of_int (1 :: int) = 1" by simp
      show ?thesis
        unfolding h_cont_unfold hs_p hr_p h_ap[symmetric]
        by (rule tomo_decode_sam_cont_exact_and_mono(3)[OF h_mz h_zp])
    qed
  qed
qed

theorem tomo_blind_qudit_continuous_s3_linear_exact:
  fixes m_max :: nat
    and beta_phi z_m r_rms ne_boden delta_ne_ign :: real
    and hat_spp :: bool
    and A_rad_prof :: "nat \<Rightarrow> real"
    and om_tau k_tr_r K_port k_trans r_disk pol_sgn s_three :: real
    and ell :: int
  assumes hz: "z_m \<noteq> 0"
    and hr: "0 < r_rms"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_max15: "m_max \<le> 15"
    and hA_prof: "\<And>m. \<lbrakk>1 \<le> m; m \<le> m_max\<rbrakk> \<Longrightarrow> A_rad_prof m \<noteq> 0"
    and h_pol: "0 < pol_sgn"
    and hK: "0 < K_port"
    and hR: "0 < r_disk"
    and h_ell_bd: "abs ell \<le> int m_max"
  defines "G_lin \<equiv> qudit_G_mag_linear K_port k_trans r_disk"
    and "obs \<equiv> tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
                 hat_spp A_rad_prof om_tau k_tr_r
                 (qudit_G_mag_linear K_port k_trans r_disk) pol_sgn ell s_three"
  shows "tomo_decode_oam_blind m_max beta_phi z_m r_rms
           hat_spp A_rad_prof om_tau k_tr_r obs = ell"
    and "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
           hat_spp A_rad_prof om_tau k_tr_r G_lin pol_sgn obs = s_three"
proof -
  have hG: "valid_qudit_G_mag G_lin"
    unfolding G_lin_def
    by (rule qudit_G_mag_linear_valid_and_eval(1)[OF hK hR])

  show h_oam:
    "tomo_decode_oam_blind m_max beta_phi z_m r_rms
       hat_spp A_rad_prof om_tau k_tr_r obs = ell"
    unfolding obs_def
    by (rule tomo_decode_oam_blind_exact[OF
          hz hr hk_gt hk_lt hm_max15 hA_prof h_ell_bd])

  let ?ub_neg = "\<lambda>m. qudit_u_cpass_gen G_lin pol_sgn (int m) (- 1)"
  let ?ub_zero = "\<lambda>m. qudit_u_cpass_gen G_lin pol_sgn (int m) 0"
  let ?ub_pos = "\<lambda>m. qudit_u_cpass_gen G_lin pol_sgn (int m) 1"
  let ?ym = "tomo_anchor_neg ?ub_neg ?ub_pos ell"
  let ?yz = "tomo_anchor_zero ?ub_zero ell"
  let ?yp = "tomo_anchor_pos ?ub_neg ?ub_pos ell"
  define slope where
    "slope = pol_sgn * K_port
             * vortex_disk_overlap (vortex_peak_radius (int (nat (abs ell))) k_trans) r_disk"

  have h_lin_eval:
    "\<And>u :: real. qudit_u_cpass_gen G_lin pol_sgn ell u = slope * (real_of_int ell + u)"
  proof -
    fix u :: real
    show "qudit_u_cpass_gen G_lin pol_sgn ell u = slope * (real_of_int ell + u)"
      unfolding G_lin_def slope_def qudit_jz_total_def[symmetric]
      by (rule qudit_G_mag_linear_valid_and_eval(2)[OF hK hR])
  qed

  have h_an: "?ym = slope * (real_of_int ell + (- 1))"
    using tomo_cpt_anchors_match_true_port(1)[OF h_pol hG, of ell]
    unfolding h_lin_eval .
  have h_az: "?yz = slope * (real_of_int ell + 0)"
    using tomo_cpt_anchors_match_true_port(2)[OF h_pol hG, of ell]
    unfolding h_lin_eval .
  have h_ap: "?yp = slope * (real_of_int ell + 1)"
    using tomo_cpt_anchors_match_true_port(3)[OF h_pol hG, of ell]
    unfolding h_lin_eval .
  have h_mz: "?ym < ?yz"
    by (rule tomo_cpt_anchors_match_true_port(4)[OF h_pol hG])
  have h_zp: "?yz < ?yp"
    by (rule tomo_cpt_anchors_match_true_port(5)[OF h_pol hG])

  have h_diff_lo: "?yz - ?ym = slope"
  proof -
    have "?yz - ?ym = slope * ((real_of_int ell + 0) - (real_of_int ell + (- 1)))"
      unfolding h_az h_an by (rule right_diff_distrib[symmetric])
    also have "... = slope * 1"
      by simp
    also have "... = slope"
      by simp
    finally show ?thesis .
  qed

  have h_diff_hi: "?yp - ?yz = slope"
  proof -
    have "?yp - ?yz = slope * ((real_of_int ell + 1) - (real_of_int ell + 0))"
      unfolding h_ap h_az by (rule right_diff_distrib[symmetric])
    also have "... = slope * 1"
      by simp
    also have "... = slope"
      by simp
    finally show ?thesis .
  qed

  have h_fwd_eq:
    "tomo_forward_sam_cont ?ym ?yz ?yp s_three = slope * (real_of_int ell + s_three)"
  proof -
    have h_yz_s: "?yz = slope * real_of_int ell"
      unfolding h_az by simp
    have h_comb: "slope * real_of_int ell + s_three * slope = slope * (real_of_int ell + s_three)"
    proof -
      have "slope * real_of_int ell + s_three * slope
            = slope * real_of_int ell + slope * s_three"
        unfolding mult.commute[of s_three slope] ..
      also have "... = slope * (real_of_int ell + s_three)"
        by (rule distrib_left[symmetric])
      finally show ?thesis .
    qed
    show ?thesis
    proof (cases "s_three \<le> 0")
      case True
      have "tomo_forward_sam_cont ?ym ?yz ?yp s_three = ?yz + s_three * (?yz - ?ym)"
        unfolding tomo_forward_sam_cont_def by (rule if_P[OF True])
      also have "... = ?yz + s_three * slope"
        unfolding h_diff_lo ..
      also have "... = slope * real_of_int ell + s_three * slope"
        unfolding h_yz_s ..
      also have "... = slope * (real_of_int ell + s_three)"
        by (rule h_comb)
      finally show ?thesis .
    next
      case False
      have "tomo_forward_sam_cont ?ym ?yz ?yp s_three = ?yz + s_three * (?yp - ?yz)"
        unfolding tomo_forward_sam_cont_def by (rule if_not_P[OF False])
      also have "... = ?yz + s_three * slope"
        unfolding h_diff_hi ..
      also have "... = slope * real_of_int ell + s_three * slope"
        unfolding h_yz_s ..
      also have "... = slope * (real_of_int ell + s_three)"
        by (rule h_comb)
      finally show ?thesis .
    qed
  qed

  have h_sel_u: "qobs_u_cpass obs = tomo_forward_sam_cont ?ym ?yz ?yp s_three"
  proof -
    have "qobs_u_cpass obs = qudit_u_cpass_gen G_lin pol_sgn ell s_three"
      unfolding obs_def G_lin_def tomo_observe_qudit_def by simp
    also have "... = slope * (real_of_int ell + s_three)"
      by (rule h_lin_eval)
    also have "... = tomo_forward_sam_cont ?ym ?yz ?yp s_three"
      using h_fwd_eq by (rule sym)
    finally show ?thesis .
  qed

  have "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
          hat_spp A_rad_prof om_tau k_tr_r G_lin pol_sgn obs
        = tomo_decode_sam_cont
            (tomo_anchor_neg ?ub_neg ?ub_pos
               (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                  hat_spp A_rad_prof om_tau k_tr_r obs))
            (tomo_anchor_zero ?ub_zero
               (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                  hat_spp A_rad_prof om_tau k_tr_r obs))
            (tomo_anchor_pos ?ub_neg ?ub_pos
               (tomo_decode_oam_blind m_max beta_phi z_m r_rms
                  hat_spp A_rad_prof om_tau k_tr_r obs))
            (qobs_u_cpass obs)"
    unfolding tomo_decode_sam_cont_blind_def Let_def ..
  also have "... = tomo_decode_sam_cont ?ym ?yz ?yp
                     (tomo_forward_sam_cont ?ym ?yz ?yp s_three)"
    unfolding h_oam
    unfolding h_sel_u ..
  also have "... = s_three"
    by (rule tomo_decode_sam_cont_exact_and_mono(4)[OF h_mz h_zp])
  finally show "tomo_decode_sam_cont_blind m_max beta_phi z_m r_rms
                  hat_spp A_rad_prof om_tau k_tr_r G_lin pol_sgn obs = s_three" .
qed

theorem tomo_global_4channel_qudit_injectivity:
  fixes m_max :: nat
    and beta_phi z_m r_rms ne_boden delta_ne_ign :: real
    and hat_spp :: bool
    and A_rad_prof :: "nat \<Rightarrow> real"
    and om_tau k_tr_r pol_sgn :: real
    and G_mag :: "nat \<Rightarrow> real \<Rightarrow> real"
    and ell_a ell_b :: int
    and sam_a sam_b :: real
  assumes hz: "z_m \<noteq> 0"
    and hr: "0 < r_rms"
    and hk_gt: "0 < k_tr_r"
    and hk_lt: "2 * k_tr_r < pi"
    and hm_max15: "m_max \<le> 15"
    and hA_prof: "\<And>m. \<lbrakk>1 \<le> m; m \<le> m_max\<rbrakk> \<Longrightarrow> A_rad_prof m \<noteq> 0"
    and h_pol: "0 < pol_sgn"
    and hG: "valid_qudit_G_mag G_mag"
    and h_ella_bd: "abs ell_a \<le> int m_max"
    and h_ellb_bd: "abs ell_b \<le> int m_max"
  shows "(tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
            hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_a sam_a
          = tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
            hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_b sam_b)
         \<longleftrightarrow> (ell_a = ell_b \<and> sam_a = sam_b)"
proof
  assume h_obs_eq:
    "tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
       hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_a sam_a
     = tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
       hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_b sam_b"
  let ?obs_a = "tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
                  hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_a sam_a"
  let ?obs_b = "tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
                  hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_b sam_b"

  have h_dec_a:
    "tomo_decode_oam_blind m_max beta_phi z_m r_rms
       hat_spp A_rad_prof om_tau k_tr_r ?obs_a = ell_a"
    by (rule tomo_decode_oam_blind_exact[OF
          hz hr hk_gt hk_lt hm_max15 hA_prof h_ella_bd])
  have h_dec_b:
    "tomo_decode_oam_blind m_max beta_phi z_m r_rms
       hat_spp A_rad_prof om_tau k_tr_r ?obs_b = ell_b"
    by (rule tomo_decode_oam_blind_exact[OF
          hz hr hk_gt hk_lt hm_max15 hA_prof h_ellb_bd])
  have h_ell_eq: "ell_a = ell_b"
  proof -
    have "ell_a = tomo_decode_oam_blind m_max beta_phi z_m r_rms
                    hat_spp A_rad_prof om_tau k_tr_r ?obs_a"
      using h_dec_a by (rule sym)
    also have "... = tomo_decode_oam_blind m_max beta_phi z_m r_rms
                       hat_spp A_rad_prof om_tau k_tr_r ?obs_b"
      unfolding h_obs_eq ..
    also have "... = ell_b"
      by (rule h_dec_b)
    finally show ?thesis .
  qed

  have h_u_eq_raw: "qobs_u_cpass ?obs_a = qobs_u_cpass ?obs_b"
    unfolding h_obs_eq ..
  have h_ua: "qobs_u_cpass ?obs_a = qudit_u_cpass_gen G_mag pol_sgn ell_a sam_a"
    unfolding tomo_observe_qudit_def by simp
  have h_ub: "qobs_u_cpass ?obs_b = qudit_u_cpass_gen G_mag pol_sgn ell_a sam_b"
    unfolding tomo_observe_qudit_def h_ell_eq[symmetric] by simp
  have h_u_same_ell:
    "qudit_u_cpass_gen G_mag pol_sgn ell_a sam_a
     = qudit_u_cpass_gen G_mag pol_sgn ell_a sam_b"
    using h_u_eq_raw unfolding h_ua h_ub .
  have h_sam_iff:
    "(qudit_u_cpass_gen G_mag pol_sgn ell_a sam_a
      = qudit_u_cpass_gen G_mag pol_sgn ell_a sam_b)
     \<longleftrightarrow> (sam_a = sam_b)"
    by (rule qudit_u_cpass_gen_cpt_and_sam_monotonicity(4)[OF h_pol hG])
  have h_sam_eq: "sam_a = sam_b"
    using h_sam_iff h_u_same_ell by blast

  show "ell_a = ell_b \<and> sam_a = sam_b"
    by (rule conjI[OF h_ell_eq h_sam_eq])
next
  assume h_pair: "ell_a = ell_b \<and> sam_a = sam_b"
  have he: "ell_a = ell_b" by (rule conjunct1[OF h_pair])
  have hs: "sam_a = sam_b" by (rule conjunct2[OF h_pair])
  show "tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
          hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_a sam_a
        = tomo_observe_qudit beta_phi z_m r_rms ne_boden delta_ne_ign
          hat_spp A_rad_prof om_tau k_tr_r G_mag pol_sgn ell_b sam_b"
    unfolding he hs ..
qed

definition kobalt_50c_qudit_G_lin :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "kobalt_50c_qudit_G_lin =
     qudit_G_mag_linear (314 / 100) k_trans_kobalt_45_rat (3 / 20)"

definition kobalt_50c_qudit_obs :: "int \<Rightarrow> real \<Rightarrow> qudit_obs_vierkanal" where
  "kobalt_50c_qudit_obs ell sam =
     tomo_observe_qudit 0 (7 / 100) (3 / 20) 10000 1000000
       True (\<lambda>m. 1) 0 (k_trans_kobalt_45_rat * r_ring_first_kobalt_m)
       kobalt_50c_qudit_G_lin 1 ell sam"

definition kobalt_50c_decode_oam :: "qudit_obs_vierkanal \<Rightarrow> int" where
  "kobalt_50c_decode_oam obs =
     tomo_decode_oam_blind 5 0 (7 / 100) (3 / 20)
       True (\<lambda>m. 1) 0 (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) obs"

definition kobalt_50c_decode_sam_disc :: "qudit_obs_vierkanal \<Rightarrow> int" where
  "kobalt_50c_decode_sam_disc obs =
     tomo_decode_sam_disc_blind 5 0 (7 / 100) (3 / 20)
       True (\<lambda>m. 1) 0 (k_trans_kobalt_45_rat * r_ring_first_kobalt_m)
       kobalt_50c_qudit_G_lin 1 obs"

definition kobalt_50c_decode_sam_cont :: "qudit_obs_vierkanal \<Rightarrow> real" where
  "kobalt_50c_decode_sam_cont obs =
     tomo_decode_sam_cont_blind 5 0 (7 / 100) (3 / 20)
       True (\<lambda>m. 1) 0 (k_trans_kobalt_45_rat * r_ring_first_kobalt_m)
       kobalt_50c_qudit_G_lin 1 obs"

corollary kobalt_50c_qudit_33_states_and_beth_cert:
  fixes ell ell_a ell_b sam_i :: int
    and sam_a sam_b s_three :: real
  shows "\<lbrakk>abs ell \<le> 5; sam_i \<in> {- 1, 0, 1}\<rbrakk>
         \<Longrightarrow> kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = ell
             \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = sam_i"
    and "\<lbrakk>abs ell_a \<le> 5; abs ell_b \<le> 5\<rbrakk>
         \<Longrightarrow> (kobalt_50c_qudit_obs ell_a sam_a = kobalt_50c_qudit_obs ell_b sam_b)
             \<longleftrightarrow> (ell_a = ell_b \<and> sam_a = sam_b)"
    and "qobs_u_cpass (kobalt_50c_qudit_obs 1 (- 1)) = 0
         \<and> qobs_u_cpass (kobalt_50c_qudit_obs (- 1) 1) = 0
         \<and> qobs_u_cpass (kobalt_50c_qudit_obs 0 0) = 0"
    and "kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs (- 1) 1
         \<and> kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs 0 0
         \<and> kobalt_50c_qudit_obs (- 1) 1 \<noteq> kobalt_50c_qudit_obs 0 0"
    and "abs ell \<le> 5
         \<Longrightarrow> kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell s_three) = ell
             \<and> kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs ell s_three) = s_three"
    and "poincare_norm_sq (pi / 4) (1 / 2) = 1 \<and> 0 < poincare_s_two (pi / 4) (1 / 2)
         \<and> poincare_norm_sq (pi / 4) (- (1 / 2)) = 1 \<and> 0 < poincare_s_two (pi / 4) (- (1 / 2))"
proof -
  have hz: "(7 / 100 :: real) \<noteq> 0" by simp
  have hr: "(0 :: real) < 3 / 20" by simp
  have hk_gt: "0 < k_trans_kobalt_45_rat * r_ring_first_kobalt_m"
    unfolding k_trans_kobalt_45_rat_def r_ring_first_kobalt_m_def by simp
  have h2k_lt2: "2 * (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) < 2"
    unfolding k_trans_kobalt_45_rat_def r_ring_first_kobalt_m_def by simp
  have hk_lt: "2 * (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) < pi"
    using h2k_lt2 pi_ge_two by linarith
  have hm5: "(5 :: nat) \<le> 15" by simp
  have hA_one: "\<And>m :: nat. \<lbrakk>1 \<le> m; m \<le> 5\<rbrakk> \<Longrightarrow> (1 :: real) \<noteq> 0" by simp
  have h_pol: "(0 :: real) < 1" by simp
  have hK: "(0 :: real) < 314 / 100" by simp
  have hG: "valid_qudit_G_mag kobalt_50c_qudit_G_lin"
    unfolding kobalt_50c_qudit_G_lin_def
    by (rule qudit_G_mag_linear_valid_and_eval(1)[OF hK hr])

  show "\<lbrakk>abs ell \<le> 5; sam_i \<in> {- 1, 0, 1}\<rbrakk>
        \<Longrightarrow> kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = ell
            \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = sam_i"
  proof -
    assume h_eb_raw: "abs ell \<le> 5" and h_si: "sam_i \<in> {- 1, 0, 1}"
    have h_eb: "abs ell \<le> int (5 :: nat)" using h_eb_raw by simp
    have r_oam:
      "kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = ell"
      unfolding kobalt_50c_decode_oam_def kobalt_50c_qudit_obs_def
      by (rule tomo_blind_qudit_discrete_exact_recovery(1)[OF
            hz hr hk_gt hk_lt hm5 hA_one h_pol hG h_eb h_si])
    have r_sam:
      "kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = sam_i"
      unfolding kobalt_50c_decode_sam_disc_def kobalt_50c_qudit_obs_def
      by (rule tomo_blind_qudit_discrete_exact_recovery(2)[OF
            hz hr hk_gt hk_lt hm5 hA_one h_pol hG h_eb h_si])
    show "kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = ell
          \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = sam_i"
      by (rule conjI[OF r_oam r_sam])
  qed

  have h_inj_5:
    "\<And>ea eb :: int. \<And>sa sb :: real.
       \<lbrakk>abs ea \<le> 5; abs eb \<le> 5\<rbrakk>
       \<Longrightarrow> (kobalt_50c_qudit_obs ea sa = kobalt_50c_qudit_obs eb sb)
           \<longleftrightarrow> (ea = eb \<and> sa = sb)"
  proof -
    fix ea eb :: int and sa sb :: real
    assume hea_raw: "abs ea \<le> 5" and heb_raw: "abs eb \<le> 5"
    have hea: "abs ea \<le> int (5 :: nat)" using hea_raw by simp
    have heb: "abs eb \<le> int (5 :: nat)" using heb_raw by simp
    show "(kobalt_50c_qudit_obs ea sa = kobalt_50c_qudit_obs eb sb)
          \<longleftrightarrow> (ea = eb \<and> sa = sb)"
      unfolding kobalt_50c_qudit_obs_def
      by (rule tomo_global_4channel_qudit_injectivity[OF
            hz hr hk_gt hk_lt hm5 hA_one h_pol hG hea heb])
  qed

  show "\<lbrakk>abs ell_a \<le> 5; abs ell_b \<le> 5\<rbrakk>
        \<Longrightarrow> (kobalt_50c_qudit_obs ell_a sam_a = kobalt_50c_qudit_obs ell_b sam_b)
            \<longleftrightarrow> (ell_a = ell_b \<and> sam_a = sam_b)"
    by (rule h_inj_5)

  have u_b1: "qobs_u_cpass (kobalt_50c_qudit_obs 1 (- 1)) = 0"
    unfolding kobalt_50c_qudit_obs_def tomo_observe_qudit_def
              qudit_u_cpass_gen_def qudit_jz_total_def qudit_real_sgn_def by simp
  have u_b2: "qobs_u_cpass (kobalt_50c_qudit_obs (- 1) 1) = 0"
    unfolding kobalt_50c_qudit_obs_def tomo_observe_qudit_def
              qudit_u_cpass_gen_def qudit_jz_total_def qudit_real_sgn_def by simp
  have u_b0: "qobs_u_cpass (kobalt_50c_qudit_obs 0 0) = 0"
    unfolding kobalt_50c_qudit_obs_def tomo_observe_qudit_def
              qudit_u_cpass_gen_def qudit_jz_total_def qudit_real_sgn_def by simp
  show "qobs_u_cpass (kobalt_50c_qudit_obs 1 (- 1)) = 0
        \<and> qobs_u_cpass (kobalt_50c_qudit_obs (- 1) 1) = 0
        \<and> qobs_u_cpass (kobalt_50c_qudit_obs 0 0) = 0"
    using u_b1 u_b2 u_b0 by simp

  have b_p1: "abs (1 :: int) \<le> 5" by simp
  have b_m1: "abs (- 1 :: int) \<le> 5" by simp
  have b_z0: "abs (0 :: int) \<le> 5" by simp
  have neq_pm: "kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs (- 1) 1"
    using h_inj_5[OF b_p1 b_m1, of "- 1" 1] by simp
  have neq_pz: "kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs 0 0"
    using h_inj_5[OF b_p1 b_z0, of "- 1" 0] by simp
  have neq_mz: "kobalt_50c_qudit_obs (- 1) 1 \<noteq> kobalt_50c_qudit_obs 0 0"
    using h_inj_5[OF b_m1 b_z0, of 1 0] by simp
  show "kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs (- 1) 1
        \<and> kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs 0 0
        \<and> kobalt_50c_qudit_obs (- 1) 1 \<noteq> kobalt_50c_qudit_obs 0 0"
    using neq_pm neq_pz neq_mz by simp

  show "abs ell \<le> 5
        \<Longrightarrow> kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell s_three) = ell
            \<and> kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs ell s_three) = s_three"
  proof -
    assume h_eb_raw: "abs ell \<le> 5"
    have h_eb: "abs ell \<le> int (5 :: nat)" using h_eb_raw by simp
    have c_oam:
      "kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell s_three) = ell"
      unfolding kobalt_50c_decode_oam_def kobalt_50c_qudit_obs_def kobalt_50c_qudit_G_lin_def
      by (rule tomo_blind_qudit_continuous_s3_linear_exact(1)[OF
            hz hr hk_gt hk_lt hm5 hA_one h_pol hK hr h_eb])
    have c_sam:
      "kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs ell s_three) = s_three"
      unfolding kobalt_50c_decode_sam_cont_def kobalt_50c_qudit_obs_def kobalt_50c_qudit_G_lin_def
      by (rule tomo_blind_qudit_continuous_s3_linear_exact(2)[OF
            hz hr hk_gt hk_lt hm5 hA_one h_pol hK hr h_eb])
    show "kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell s_three) = ell
          \<and> kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs ell s_three) = s_three"
      by (rule conjI[OF c_oam c_sam])
  qed

  have hp_le: "abs (1 / 2 :: real) \<le> 1" by simp
  have hp_lt: "abs (1 / 2 :: real) < 1" by simp
  have hm_le: "abs (- (1 / 2 :: real)) \<le> 1" by simp
  have hm_lt: "abs (- (1 / 2 :: real)) < 1" by simp
  have pn_p: "poincare_norm_sq (pi / 4) (1 / 2) = 1"
    by (rule poincare_stokes_sphere_and_equator_guard(1)[OF hp_le])
  have ps_p: "0 < poincare_s_two (pi / 4) (1 / 2)"
    by (rule poincare_stokes_sphere_and_equator_guard(2)[OF hp_lt])
  have pn_m: "poincare_norm_sq (pi / 4) (- (1 / 2)) = 1"
    by (rule poincare_stokes_sphere_and_equator_guard(1)[OF hm_le])
  have ps_m: "0 < poincare_s_two (pi / 4) (- (1 / 2))"
    by (rule poincare_stokes_sphere_and_equator_guard(2)[OF hm_lt])
  show "poincare_norm_sq (pi / 4) (1 / 2) = 1 \<and> 0 < poincare_s_two (pi / 4) (1 / 2)
        \<and> poincare_norm_sq (pi / 4) (- (1 / 2)) = 1 \<and> 0 < poincare_s_two (pi / 4) (- (1 / 2))"
    using pn_p ps_p pn_m ps_m by simp
qed

(* =========================================================================
   BAUSTEIN 5 VON 5:
     5.1 Explizite 4x4-Dichtematrix- & Spuralgebra auf H_OAM({+1,-1}) (x) H_SAM({+1,-1})
         inkl. Kronecker-Produkt-Identitaet pauli_x (x) pauli_x = bell_W_so
     5.2 Positive Semidefinitheit (SOS), Normierung Tr(rho) = 1 & Reinheit
         Tr(rho^2) = 1 (4 Bell-Zustaende) vs. 1/2 (2 klassische Gemische)
     5.3 Erwartungswerte, Varianzen & paarweise 6-Wege-Trennung ueber
         (Var_rho(U_cpass), <W_SO>) trotz <U_cpass> = 0 auf allen 6 Zustaenden
     5.4 Annahmenfreier Schicht-3-Endpunkt (OUTPUT_CERT & theorem execute_task)
   ========================================================================= *)

(* --- 5.1 4x4-Spuralgebra, SOS-Faktorisierung & Kronecker-Zeuge W_SO --- *)

type_synonym mat4_real = "nat \<Rightarrow> nat \<Rightarrow> real"

definition sum4_idx :: "(nat \<Rightarrow> real) \<Rightarrow> real" where
  "sum4_idx f = f 0 + f 1 + f 2 + f 3"

definition vec4_at :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real" where
  "vec4_at v_pp v_pm v_mp v_mm i =
     (if i = 0 then v_pp
      else if i = 1 then v_pm
      else if i = 2 then v_mp
      else if i = 3 then v_mm
      else 0)"

definition mat4_mul :: "mat4_real \<Rightarrow> mat4_real \<Rightarrow> mat4_real" where
  "mat4_mul A B r c = sum4_idx (\<lambda>k. A r k * B k c)"

definition mat4_trace :: "mat4_real \<Rightarrow> real" where
  "mat4_trace A = sum4_idx (\<lambda>i. A i i)"

definition mat4_expect :: "mat4_real \<Rightarrow> mat4_real \<Rightarrow> real" where
  "mat4_expect rho Op = mat4_trace (mat4_mul rho Op)"

definition mat4_purity :: "mat4_real \<Rightarrow> real" where
  "mat4_purity rho = mat4_trace (mat4_mul rho rho)"

definition mat4_variance :: "mat4_real \<Rightarrow> mat4_real \<Rightarrow> real" where
  "mat4_variance rho Op =
     mat4_expect rho (mat4_mul Op Op) - (mat4_expect rho Op) ^ 2"

definition mat4_quad_form :: "mat4_real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "mat4_quad_form M x = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. M r c * (x r * x c)))"

definition mat4_diag :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real" where
  "mat4_diag d_pp d_pm d_mp d_mm r c =
     (if r = c then vec4_at d_pp d_pm d_mp d_mm r else 0)"

definition mat4_ket_proj :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real" where
  "mat4_ket_proj v_pp v_pm v_mp v_mm r c =
     vec4_at v_pp v_pm v_mp v_mm r * vec4_at v_pp v_pm v_mp v_mm c"

definition mat4_half_outer :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real" where
  "mat4_half_outer v_pp v_pm v_mp v_mm r c =
     (1 / 2) * (vec4_at v_pp v_pm v_mp v_mm r * vec4_at v_pp v_pm v_mp v_mm c)"

definition pauli_x_two :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "pauli_x_two i j = (if (i = 0 \<and> j = 1) \<or> (i = 1 \<and> j = 0) then 1 else 0)"

definition kron_two_by_two ::
  "(nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> real) \<Rightarrow> mat4_real"
where
  "kron_two_by_two A B r c =
     (if r < 4 \<and> c < 4
      then A (r div 2) (c div 2) * B (r mod 2) (c mod 2)
      else 0)"

definition bell_W_so :: mat4_real where
  "bell_W_so r c =
     (if (r = 0 \<and> c = 3) \<or> (r = 1 \<and> c = 2) \<or> (r = 2 \<and> c = 1) \<or> (r = 3 \<and> c = 0)
      then 1 else 0)"

lemma nat_lt_four_cases:
  fixes n :: nat
  assumes hn: "n < 4"
  shows "n = 0 \<or> n = 1 \<or> n = 2 \<or> n = 3"
  using hn by linarith

lemma kron_pauli_x_eq_bell_W_so:
  "kron_two_by_two pauli_x_two pauli_x_two = bell_W_so"
proof (rule ext, rule ext)
  fix r c :: nat
  show "kron_two_by_two pauli_x_two pauli_x_two r c = bell_W_so r c"
  proof (cases "r < 4 \<and> c < 4")
    case True
    have hr_lt: "r < 4" by (rule conjunct1[OF True])
    have hc_lt: "c < 4" by (rule conjunct2[OF True])
    have hr_c: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3"
      by (rule nat_lt_four_cases[OF hr_lt])
    have hc_c: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3"
      by (rule nat_lt_four_cases[OF hc_lt])
    show ?thesis
      using hr_c hc_c
      unfolding kron_two_by_two_def pauli_x_two_def bell_W_so_def
      by auto
  next
    case False
    have h_lhs: "kron_two_by_two pauli_x_two pauli_x_two r c = 0"
      unfolding kron_two_by_two_def by (rule if_not_P[OF False])
    have h_not_w:
      "\<not> ((r = 0 \<and> c = 3) \<or> (r = 1 \<and> c = 2) \<or> (r = 2 \<and> c = 1) \<or> (r = 3 \<and> c = 0))"
      using False by linarith
    have h_rhs: "bell_W_so r c = 0"
      unfolding bell_W_so_def by (rule if_not_P[OF h_not_w])
    show ?thesis
      unfolding h_lhs h_rhs ..
  qed
qed

lemma vec4_at_scale:
  fixes s v_pp v_pm v_mp v_mm :: real
    and i :: nat
  shows "vec4_at (s * v_pp) (s * v_pm) (s * v_mp) (s * v_mm) i
         = s * vec4_at v_pp v_pm v_mp v_mm i"
proof (cases "i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3")
  case True
  then show ?thesis
    unfolding vec4_at_def by auto
next
  case False
  then show ?thesis
    unfolding vec4_at_def by simp
qed

lemma mat4_ket_proj_inv_sqrt2_eq_half_outer:
  fixes v_pp v_pm v_mp v_mm :: real
  defines "s \<equiv> 1 / sqrt (2 :: real)"
  shows "mat4_ket_proj (s * v_pp) (s * v_pm) (s * v_mp) (s * v_mm)
         = mat4_half_outer v_pp v_pm v_mp v_mm"
proof (rule ext, rule ext)
  fix r c :: nat
  have h_sq2: "(sqrt (2 :: real)) ^ 2 = 2"
    by simp
  have "s * s = s ^ 2"
    by (rule power2_eq_square[symmetric])
  also have "... = (1 ^ 2) / ((sqrt (2 :: real)) ^ 2)"
    unfolding s_def by (rule power_divide)
  also have "... = 1 / 2"
    unfolding h_sq2 by simp
  finally have hs_sq: "s * s = 1 / 2" .

  have hr_sc:
    "vec4_at (s * v_pp) (s * v_pm) (s * v_mp) (s * v_mm) r
     = s * vec4_at v_pp v_pm v_mp v_mm r"
    by (rule vec4_at_scale)
  have hc_sc:
    "vec4_at (s * v_pp) (s * v_pm) (s * v_mp) (s * v_mm) c
     = s * vec4_at v_pp v_pm v_mp v_mm c"
    by (rule vec4_at_scale)

  have "mat4_ket_proj (s * v_pp) (s * v_pm) (s * v_mp) (s * v_mm) r c
        = (s * vec4_at v_pp v_pm v_mp v_mm r) * (s * vec4_at v_pp v_pm v_mp v_mm c)"
    unfolding mat4_ket_proj_def hr_sc hc_sc ..
  also have "... = (s * s) * (vec4_at v_pp v_pm v_mp v_mm r * vec4_at v_pp v_pm v_mp v_mm c)"
    by (simp only: mult.assoc mult.commute mult.left_commute)
  also have "... = mat4_half_outer v_pp v_pm v_mp v_mm r c"
    unfolding hs_sq mat4_half_outer_def ..
  finally show "mat4_ket_proj (s * v_pp) (s * v_pm) (s * v_mp) (s * v_mm) r c
                = mat4_half_outer v_pp v_pm v_mp v_mm r c" .
qed

lemma sum4_idx_distrib_left:
  fixes c :: real
    and f :: "nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>i. c * f i) = c * sum4_idx f"
  unfolding sum4_idx_def
  by (simp only: distrib_left)

lemma sum4_idx_outer_sq:
  fixes g :: "nat \<Rightarrow> real"
  shows "sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. g r * g c)) = (sum4_idx g) ^ 2"
proof -
  have "(sum4_idx g) ^ 2 = sum4_idx g * sum4_idx g"
    by (rule power2_eq_square)
  also have "... = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. g r * g c))"
    unfolding sum4_idx_def
    unfolding distrib_right
    unfolding distrib_left ..
  finally show ?thesis
    by (rule sym)
qed

lemma mat4_half_outer_quad_form_sos_nonneg:
  fixes v_pp v_pm v_mp v_mm :: real
    and x :: "nat \<Rightarrow> real"
  shows "mat4_quad_form (mat4_half_outer v_pp v_pm v_mp v_mm) x
         = (1 / 2) * ((sum4_idx (\<lambda>i. vec4_at v_pp v_pm v_mp v_mm i * x i)) ^ 2)"
    and "0 \<le> mat4_quad_form (mat4_half_outer v_pp v_pm v_mp v_mm) x"
proof -
  let ?g = "\<lambda>i. vec4_at v_pp v_pm v_mp v_mm i * x i"
  have h_rearrange:
    "\<And>r c :: nat.
       mat4_half_outer v_pp v_pm v_mp v_mm r c * (x r * x c)
       = (1 / 2) * (?g r * ?g c)"
  proof -
    fix r c :: nat
    show "mat4_half_outer v_pp v_pm v_mp v_mm r c * (x r * x c)
          = (1 / 2) * (?g r * ?g c)"
      unfolding mat4_half_outer_def
      by (simp only: mult.assoc mult.commute mult.left_commute)
  qed

  have "mat4_quad_form (mat4_half_outer v_pp v_pm v_mp v_mm) x
        = sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. (1 / 2) * (?g r * ?g c)))"
    unfolding mat4_quad_form_def h_rearrange ..
  also have "... = sum4_idx (\<lambda>r. (1 / 2) * sum4_idx (\<lambda>c. ?g r * ?g c))"
    unfolding sum4_idx_distrib_left ..
  also have "... = (1 / 2) * sum4_idx (\<lambda>r. sum4_idx (\<lambda>c. ?g r * ?g c))"
    by (rule sum4_idx_distrib_left)
  also have "... = (1 / 2) * ((sum4_idx ?g) ^ 2)"
    unfolding sum4_idx_outer_sq ..
  finally show h_sos:
    "mat4_quad_form (mat4_half_outer v_pp v_pm v_mp v_mm) x
     = (1 / 2) * ((sum4_idx ?g) ^ 2)" .

  have h_half_nn: "(0 :: real) \<le> 1 / 2" by simp
  have h_sq_nn: "0 \<le> (sum4_idx ?g) ^ 2" by simp
  show "0 \<le> mat4_quad_form (mat4_half_outer v_pp v_pm v_mp v_mm) x"
    unfolding h_sos by (rule mult_nonneg_nonneg[OF h_half_nn h_sq_nn])
qed

lemma mat4_quad_form_diag_eval_and_nonneg:
  fixes d_pp d_pm d_mp d_mm :: real
    and x :: "nat \<Rightarrow> real"
  shows "mat4_quad_form (mat4_diag d_pp d_pm d_mp d_mm) x
         = d_pp * (x 0 ^ 2) + d_pm * (x 1 ^ 2) + d_mp * (x 2 ^ 2) + d_mm * (x 3 ^ 2)"
    and "\<lbrakk>0 \<le> d_pp; 0 \<le> d_pm; 0 \<le> d_mp; 0 \<le> d_mm\<rbrakk>
         \<Longrightarrow> 0 \<le> mat4_quad_form (mat4_diag d_pp d_pm d_mp d_mm) x"
proof -
  show h_eval:
    "mat4_quad_form (mat4_diag d_pp d_pm d_mp d_mm) x
     = d_pp * (x 0 ^ 2) + d_pm * (x 1 ^ 2) + d_mp * (x 2 ^ 2) + d_mm * (x 3 ^ 2)"
    unfolding mat4_quad_form_def mat4_diag_def vec4_at_def sum4_idx_def
    by (simp add: power2_eq_square)

  show "\<lbrakk>0 \<le> d_pp; 0 \<le> d_pm; 0 \<le> d_mp; 0 \<le> d_mm\<rbrakk>
        \<Longrightarrow> 0 \<le> mat4_quad_form (mat4_diag d_pp d_pm d_mp d_mm) x"
  proof -
    assume h_pp: "0 \<le> d_pp" and h_pm: "0 \<le> d_pm"
      and h_mp: "0 \<le> d_mp" and h_mm: "0 \<le> d_mm"
    have s_pp: "0 \<le> x 0 ^ 2" by simp
    have s_pm: "0 \<le> x 1 ^ 2" by simp
    have s_mp: "0 \<le> x 2 ^ 2" by simp
    have s_mm: "0 \<le> x 3 ^ 2" by simp
    have t_pp: "0 \<le> d_pp * (x 0 ^ 2)" by (rule mult_nonneg_nonneg[OF h_pp s_pp])
    have t_pm: "0 \<le> d_pm * (x 1 ^ 2)" by (rule mult_nonneg_nonneg[OF h_pm s_pm])
    have t_mp: "0 \<le> d_mp * (x 2 ^ 2)" by (rule mult_nonneg_nonneg[OF h_mp s_mp])
    have t_mm: "0 \<le> d_mm * (x 3 ^ 2)" by (rule mult_nonneg_nonneg[OF h_mm s_mm])
    show "0 \<le> mat4_quad_form (mat4_diag d_pp d_pm d_mp d_mm) x"
      unfolding h_eval using t_pp t_pm t_mp t_mm by linarith
  qed
qed

(* --- 5.2 Die 4 Spin-Bahn-Bell-Zustaende & 2 klassischen Vergleichsgemische --- *)

definition rho_psi_plus_beth :: mat4_real where
  "rho_psi_plus_beth = mat4_half_outer 0 1 1 0"

definition rho_psi_minus_beth :: mat4_real where
  "rho_psi_minus_beth = mat4_half_outer 0 1 (- 1) 0"

definition rho_phi_plus_hel :: mat4_real where
  "rho_phi_plus_hel = mat4_half_outer 1 0 0 1"

definition rho_phi_minus_hel :: mat4_real where
  "rho_phi_minus_hel = mat4_half_outer 1 0 0 (- 1)"

definition rho_mix_beth :: mat4_real where
  "rho_mix_beth = mat4_diag 0 (1 / 2) (1 / 2) 0"

definition rho_mix_hel :: mat4_real where
  "rho_mix_hel = mat4_diag (1 / 2) 0 0 (1 / 2)"

definition bell_U_op :: "real \<Rightarrow> mat4_real" where
  "bell_U_op u_hel = mat4_diag u_hel 0 0 (- u_hel)"

definition bell_JF_op :: "real \<Rightarrow> mat4_real" where
  "bell_JF_op jf_amp = mat4_diag jf_amp jf_amp (- jf_amp) (- jf_amp)"

theorem bell_density_matrices_valid_and_purity_split:
  fixes x :: "nat \<Rightarrow> real"
  shows "mat4_trace rho_psi_plus_beth = 1 \<and> mat4_trace rho_psi_minus_beth = 1
         \<and> mat4_trace rho_phi_plus_hel = 1 \<and> mat4_trace rho_phi_minus_hel = 1
         \<and> mat4_trace rho_mix_beth = 1 \<and> mat4_trace rho_mix_hel = 1"
    and "mat4_purity rho_psi_plus_beth = 1 \<and> mat4_purity rho_psi_minus_beth = 1
         \<and> mat4_purity rho_phi_plus_hel = 1 \<and> mat4_purity rho_phi_minus_hel = 1
         \<and> mat4_purity rho_mix_beth = 1 / 2 \<and> mat4_purity rho_mix_hel = 1 / 2"
    and "0 \<le> mat4_quad_form rho_psi_plus_beth x
         \<and> 0 \<le> mat4_quad_form rho_psi_minus_beth x
         \<and> 0 \<le> mat4_quad_form rho_phi_plus_hel x
         \<and> 0 \<le> mat4_quad_form rho_phi_minus_hel x
         \<and> 0 \<le> mat4_quad_form rho_mix_beth x
         \<and> 0 \<le> mat4_quad_form rho_mix_hel x"
    and "mat4_ket_proj 0 (1 / sqrt 2) (1 / sqrt 2) 0 = rho_psi_plus_beth
         \<and> mat4_ket_proj (1 / sqrt 2) 0 0 (1 / sqrt 2) = rho_phi_plus_hel"
proof -
  show "mat4_trace rho_psi_plus_beth = 1 \<and> mat4_trace rho_psi_minus_beth = 1
        \<and> mat4_trace rho_phi_plus_hel = 1 \<and> mat4_trace rho_phi_minus_hel = 1
        \<and> mat4_trace rho_mix_beth = 1 \<and> mat4_trace rho_mix_hel = 1"
    unfolding rho_psi_plus_beth_def rho_psi_minus_beth_def
              rho_phi_plus_hel_def rho_phi_minus_hel_def
              rho_mix_beth_def rho_mix_hel_def
              mat4_half_outer_def mat4_diag_def mat4_trace_def sum4_idx_def vec4_at_def
    by simp

  show "mat4_purity rho_psi_plus_beth = 1 \<and> mat4_purity rho_psi_minus_beth = 1
        \<and> mat4_purity rho_phi_plus_hel = 1 \<and> mat4_purity rho_phi_minus_hel = 1
        \<and> mat4_purity rho_mix_beth = 1 / 2 \<and> mat4_purity rho_mix_hel = 1 / 2"
    unfolding rho_psi_plus_beth_def rho_psi_minus_beth_def
              rho_phi_plus_hel_def rho_phi_minus_hel_def
              rho_mix_beth_def rho_mix_hel_def
              mat4_half_outer_def mat4_diag_def mat4_purity_def
              mat4_trace_def mat4_mul_def sum4_idx_def vec4_at_def
    by simp

  have q_pp: "0 \<le> mat4_quad_form rho_psi_plus_beth x"
    unfolding rho_psi_plus_beth_def
    by (rule mat4_half_outer_quad_form_sos_nonneg(2))
  have q_pm: "0 \<le> mat4_quad_form rho_psi_minus_beth x"
    unfolding rho_psi_minus_beth_def
    by (rule mat4_half_outer_quad_form_sos_nonneg(2))
  have q_hp: "0 \<le> mat4_quad_form rho_phi_plus_hel x"
    unfolding rho_phi_plus_hel_def
    by (rule mat4_half_outer_quad_form_sos_nonneg(2))
  have q_hm: "0 \<le> mat4_quad_form rho_phi_minus_hel x"
    unfolding rho_phi_minus_hel_def
    by (rule mat4_half_outer_quad_form_sos_nonneg(2))
  have h_z: "(0 :: real) \<le> 0" by simp
  have h_h: "(0 :: real) \<le> 1 / 2" by simp
  have q_mb: "0 \<le> mat4_quad_form rho_mix_beth x"
    unfolding rho_mix_beth_def
    by (rule mat4_quad_form_diag_eval_and_nonneg(2)[OF h_z h_h h_h h_z])
  have q_mh: "0 \<le> mat4_quad_form rho_mix_hel x"
    unfolding rho_mix_hel_def
    by (rule mat4_quad_form_diag_eval_and_nonneg(2)[OF h_h h_z h_z h_h])
  show "0 \<le> mat4_quad_form rho_psi_plus_beth x
        \<and> 0 \<le> mat4_quad_form rho_psi_minus_beth x
        \<and> 0 \<le> mat4_quad_form rho_phi_plus_hel x
        \<and> 0 \<le> mat4_quad_form rho_phi_minus_hel x
        \<and> 0 \<le> mat4_quad_form rho_mix_beth x
        \<and> 0 \<le> mat4_quad_form rho_mix_hel x"
    using q_pp q_pm q_hp q_hm q_mb q_mh by simp

  have k_psi:
    "mat4_ket_proj ((1 / sqrt 2) * 0) ((1 / sqrt 2) * 1)
       ((1 / sqrt 2) * 1) ((1 / sqrt 2) * 0) = rho_psi_plus_beth"
    unfolding rho_psi_plus_beth_def
    by (rule mat4_ket_proj_inv_sqrt2_eq_half_outer)
  have k_phi:
    "mat4_ket_proj ((1 / sqrt 2) * 1) ((1 / sqrt 2) * 0)
       ((1 / sqrt 2) * 0) ((1 / sqrt 2) * 1) = rho_phi_plus_hel"
    unfolding rho_phi_plus_hel_def
    by (rule mat4_ket_proj_inv_sqrt2_eq_half_outer)
  have k_psi_s: "mat4_ket_proj 0 (1 / sqrt 2) (1 / sqrt 2) 0 = rho_psi_plus_beth"
    using k_psi by simp
  have k_phi_s: "mat4_ket_proj (1 / sqrt 2) 0 0 (1 / sqrt 2) = rho_phi_plus_hel"
    using k_phi by simp
  show "mat4_ket_proj 0 (1 / sqrt 2) (1 / sqrt 2) 0 = rho_psi_plus_beth
        \<and> mat4_ket_proj (1 / sqrt 2) 0 0 (1 / sqrt 2) = rho_phi_plus_hel"
    by (rule conjI[OF k_psi_s k_phi_s])
qed

(* --- 5.3 Spur-Erwartungswerte Tr(rho*O), Varianzen & 6-Wege-Trennung --- *)

lemma mat4_expect_diag_and_W_so_eval:
  fixes rho :: mat4_real
    and d_pp d_pm d_mp d_mm :: real
  shows "mat4_expect rho (mat4_diag d_pp d_pm d_mp d_mm)
         = rho 0 0 * d_pp + rho 1 1 * d_pm + rho 2 2 * d_mp + rho 3 3 * d_mm"
    and "mat4_expect rho
           (mat4_mul (mat4_diag d_pp d_pm d_mp d_mm) (mat4_diag d_pp d_pm d_mp d_mm))
         = rho 0 0 * (d_pp ^ 2) + rho 1 1 * (d_pm ^ 2)
           + rho 2 2 * (d_mp ^ 2) + rho 3 3 * (d_mm ^ 2)"
    and "mat4_expect rho bell_W_so = rho 0 3 + rho 1 2 + rho 2 1 + rho 3 0"
proof -
  show "mat4_expect rho (mat4_diag d_pp d_pm d_mp d_mm)
        = rho 0 0 * d_pp + rho 1 1 * d_pm + rho 2 2 * d_mp + rho 3 3 * d_mm"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def mat4_diag_def vec4_at_def sum4_idx_def
    by simp

  show "mat4_expect rho
          (mat4_mul (mat4_diag d_pp d_pm d_mp d_mm) (mat4_diag d_pp d_pm d_mp d_mm))
        = rho 0 0 * (d_pp ^ 2) + rho 1 1 * (d_pm ^ 2)
          + rho 2 2 * (d_mp ^ 2) + rho 3 3 * (d_mm ^ 2)"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def mat4_diag_def vec4_at_def sum4_idx_def
    by (simp add: power2_eq_square)

  show "mat4_expect rho bell_W_so = rho 0 3 + rho 1 2 + rho 2 1 + rho 3 0"
    unfolding mat4_expect_def mat4_trace_def mat4_mul_def bell_W_so_def sum4_idx_def
    by simp
qed

lemma bell_subspace_U_and_JF_moments:
  fixes rho :: mat4_real
    and u_hel jf_amp :: real
  shows "\<lbrakk>rho 0 0 = 0; rho 3 3 = 0\<rbrakk>
         \<Longrightarrow> mat4_expect rho (bell_U_op u_hel) = 0
             \<and> mat4_variance rho (bell_U_op u_hel) = 0"
    and "\<lbrakk>rho 0 0 = 1 / 2; rho 3 3 = 1 / 2\<rbrakk>
         \<Longrightarrow> mat4_expect rho (bell_U_op u_hel) = 0
             \<and> mat4_variance rho (bell_U_op u_hel) = u_hel ^ 2"
    and "\<lbrakk>rho 0 0 + rho 1 1 = 1 / 2; rho 2 2 + rho 3 3 = 1 / 2\<rbrakk>
         \<Longrightarrow> mat4_expect rho (bell_JF_op jf_amp) = 0
             \<and> mat4_variance rho (bell_JF_op jf_amp) = jf_amp ^ 2"
proof -
  show "\<lbrakk>rho 0 0 = 0; rho 3 3 = 0\<rbrakk>
        \<Longrightarrow> mat4_expect rho (bell_U_op u_hel) = 0
            \<and> mat4_variance rho (bell_U_op u_hel) = 0"
  proof -
    assume h_a: "rho 0 0 = 0" and h_d: "rho 3 3 = 0"
    have h_exp: "mat4_expect rho (bell_U_op u_hel) = 0"
      unfolding bell_U_op_def mat4_expect_diag_and_W_so_eval(1) h_a h_d by simp
    have h_sq: "mat4_expect rho (mat4_mul (bell_U_op u_hel) (bell_U_op u_hel)) = 0"
      unfolding bell_U_op_def mat4_expect_diag_and_W_so_eval(2) h_a h_d by simp
    have h_var: "mat4_variance rho (bell_U_op u_hel) = 0"
      unfolding mat4_variance_def h_sq h_exp by simp
    show "mat4_expect rho (bell_U_op u_hel) = 0
          \<and> mat4_variance rho (bell_U_op u_hel) = 0"
      by (rule conjI[OF h_exp h_var])
  qed

  have h_half_cancel: "\<And>v :: real. (1 / 2) * v + (1 / 2) * (- v) = 0"
  proof -
    fix v :: real
    have "(1 / 2) * v + (1 / 2) * (- v) = (1 / 2) * (v + (- v))"
      by (rule distrib_left[symmetric])
    also have "... = 0"
      by simp
    finally show "(1 / 2) * v + (1 / 2) * (- v) = 0" .
  qed

  have h_half_double: "\<And>v :: real. (1 / 2) * v + (1 / 2) * v = v"
  proof -
    fix v :: real
    have "(1 / 2) * v + (1 / 2) * v = (1 / 2) * (v + v)"
      by (rule distrib_left[symmetric])
    also have "... = v"
      by (rule real_half_identities(2))
    finally show "(1 / 2) * v + (1 / 2) * v = v" .
  qed

  show "\<lbrakk>rho 0 0 = 1 / 2; rho 3 3 = 1 / 2\<rbrakk>
        \<Longrightarrow> mat4_expect rho (bell_U_op u_hel) = 0
            \<and> mat4_variance rho (bell_U_op u_hel) = u_hel ^ 2"
  proof -
    assume h_a: "rho 0 0 = 1 / 2" and h_d: "rho 3 3 = 1 / 2"
    have "mat4_expect rho (bell_U_op u_hel)
          = (1 / 2) * u_hel + rho 1 1 * 0 + rho 2 2 * 0 + (1 / 2) * (- u_hel)"
      unfolding bell_U_op_def mat4_expect_diag_and_W_so_eval(1) h_a h_d ..
    also have "... = (1 / 2) * u_hel + (1 / 2) * (- u_hel)"
      by simp
    also have "... = 0"
      by (rule h_half_cancel)
    finally have h_exp: "mat4_expect rho (bell_U_op u_hel) = 0" .

    have h_neg_sq: "(- u_hel) ^ 2 = u_hel ^ 2"
      by (simp add: power2_eq_square)
    have "mat4_expect rho (mat4_mul (bell_U_op u_hel) (bell_U_op u_hel))
          = (1 / 2) * (u_hel ^ 2) + rho 1 1 * (0 ^ 2)
            + rho 2 2 * (0 ^ 2) + (1 / 2) * ((- u_hel) ^ 2)"
      unfolding bell_U_op_def mat4_expect_diag_and_W_so_eval(2) h_a h_d ..
    also have "... = (1 / 2) * (u_hel ^ 2) + (1 / 2) * (u_hel ^ 2)"
      unfolding h_neg_sq by simp
    also have "... = u_hel ^ 2"
      by (rule h_half_double)
    finally have h_sq:
      "mat4_expect rho (mat4_mul (bell_U_op u_hel) (bell_U_op u_hel)) = u_hel ^ 2" .

    have h_var: "mat4_variance rho (bell_U_op u_hel) = u_hel ^ 2"
      unfolding mat4_variance_def h_sq h_exp by simp
    show "mat4_expect rho (bell_U_op u_hel) = 0
          \<and> mat4_variance rho (bell_U_op u_hel) = u_hel ^ 2"
      by (rule conjI[OF h_exp h_var])
  qed

  show "\<lbrakk>rho 0 0 + rho 1 1 = 1 / 2; rho 2 2 + rho 3 3 = 1 / 2\<rbrakk>
        \<Longrightarrow> mat4_expect rho (bell_JF_op jf_amp) = 0
            \<and> mat4_variance rho (bell_JF_op jf_amp) = jf_amp ^ 2"
  proof -
    assume h_hi: "rho 0 0 + rho 1 1 = 1 / 2"
      and h_lo: "rho 2 2 + rho 3 3 = 1 / 2"
    have h_grp_e:
      "rho 0 0 * jf_amp + rho 1 1 * jf_amp
       + rho 2 2 * (- jf_amp) + rho 3 3 * (- jf_amp)
       = (rho 0 0 + rho 1 1) * jf_amp + (rho 2 2 + rho 3 3) * (- jf_amp)"
      by (simp only: distrib_right add.assoc)
    have "mat4_expect rho (bell_JF_op jf_amp)
          = (1 / 2) * jf_amp + (1 / 2) * (- jf_amp)"
      unfolding bell_JF_op_def mat4_expect_diag_and_W_so_eval(1)
      unfolding h_grp_e h_hi h_lo ..
    also have "... = 0"
      by (rule h_half_cancel)
    finally have h_exp: "mat4_expect rho (bell_JF_op jf_amp) = 0" .

    have h_neg_jf_sq: "(- jf_amp) ^ 2 = jf_amp ^ 2"
      by (simp add: power2_eq_square)
    have h_grp_sq:
      "rho 0 0 * (jf_amp ^ 2) + rho 1 1 * (jf_amp ^ 2)
       + rho 2 2 * (jf_amp ^ 2) + rho 3 3 * (jf_amp ^ 2)
       = (rho 0 0 + rho 1 1) * (jf_amp ^ 2) + (rho 2 2 + rho 3 3) * (jf_amp ^ 2)"
      by (simp only: distrib_right add.assoc)
    have "mat4_expect rho (mat4_mul (bell_JF_op jf_amp) (bell_JF_op jf_amp))
          = (1 / 2) * (jf_amp ^ 2) + (1 / 2) * (jf_amp ^ 2)"
      unfolding bell_JF_op_def mat4_expect_diag_and_W_so_eval(2)
      unfolding h_neg_jf_sq
      unfolding h_grp_sq h_hi h_lo ..
    also have "... = jf_amp ^ 2"
      by (rule h_half_double)
    finally have h_sq:
      "mat4_expect rho (mat4_mul (bell_JF_op jf_amp) (bell_JF_op jf_amp)) = jf_amp ^ 2" .

    have h_var: "mat4_variance rho (bell_JF_op jf_amp) = jf_amp ^ 2"
      unfolding mat4_variance_def h_sq h_exp by simp
    show "mat4_expect rho (bell_JF_op jf_amp) = 0
          \<and> mat4_variance rho (bell_JF_op jf_amp) = jf_amp ^ 2"
      by (rule conjI[OF h_exp h_var])
  qed
qed

definition bell_tomo_signature :: "real \<Rightarrow> mat4_real \<Rightarrow> real \<times> real" where
  "bell_tomo_signature u_hel rho =
     (mat4_variance rho (bell_U_op u_hel), mat4_expect rho bell_W_so)"

theorem bell_four_states_and_mixtures_complete_separation:
  fixes u_hel jf_amp :: real
  shows "mat4_expect rho_psi_plus_beth (bell_U_op u_hel) = 0
         \<and> mat4_expect rho_psi_minus_beth (bell_U_op u_hel) = 0
         \<and> mat4_expect rho_phi_plus_hel (bell_U_op u_hel) = 0
         \<and> mat4_expect rho_phi_minus_hel (bell_U_op u_hel) = 0
         \<and> mat4_expect rho_mix_beth (bell_U_op u_hel) = 0
         \<and> mat4_expect rho_mix_hel (bell_U_op u_hel) = 0"
    and "bell_tomo_signature u_hel rho_psi_plus_beth = (0, 1)"
    and "bell_tomo_signature u_hel rho_psi_minus_beth = (0, - 1)"
    and "bell_tomo_signature u_hel rho_mix_beth = (0, 0)"
    and "bell_tomo_signature u_hel rho_phi_plus_hel = (u_hel ^ 2, 1)"
    and "bell_tomo_signature u_hel rho_phi_minus_hel = (u_hel ^ 2, - 1)"
    and "bell_tomo_signature u_hel rho_mix_hel = (u_hel ^ 2, 0)"
    and "mat4_variance rho_psi_plus_beth (bell_JF_op jf_amp) = jf_amp ^ 2
         \<and> mat4_variance rho_psi_minus_beth (bell_JF_op jf_amp) = jf_amp ^ 2"
    and "u_hel \<noteq> 0
         \<Longrightarrow> distinct
               [bell_tomo_signature u_hel rho_psi_plus_beth,
                bell_tomo_signature u_hel rho_psi_minus_beth,
                bell_tomo_signature u_hel rho_mix_beth,
                bell_tomo_signature u_hel rho_phi_plus_hel,
                bell_tomo_signature u_hel rho_phi_minus_hel,
                bell_tomo_signature u_hel rho_mix_hel]"
proof -
  have pp_a: "rho_psi_plus_beth 0 0 = 0"
    unfolding rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def by simp
  have pp_d: "rho_psi_plus_beth 3 3 = 0"
    unfolding rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def by simp
  have pm_a: "rho_psi_minus_beth 0 0 = 0"
    unfolding rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def by simp
  have pm_d: "rho_psi_minus_beth 3 3 = 0"
    unfolding rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def by simp
  have mb_a: "rho_mix_beth 0 0 = 0"
    unfolding rho_mix_beth_def mat4_diag_def vec4_at_def by simp
  have mb_d: "rho_mix_beth 3 3 = 0"
    unfolding rho_mix_beth_def mat4_diag_def vec4_at_def by simp

  have hp_a: "rho_phi_plus_hel 0 0 = 1 / 2"
    unfolding rho_phi_plus_hel_def mat4_half_outer_def vec4_at_def by simp
  have hp_d: "rho_phi_plus_hel 3 3 = 1 / 2"
    unfolding rho_phi_plus_hel_def mat4_half_outer_def vec4_at_def by simp
  have hm_a: "rho_phi_minus_hel 0 0 = 1 / 2"
    unfolding rho_phi_minus_hel_def mat4_half_outer_def vec4_at_def by simp
  have hm_d: "rho_phi_minus_hel 3 3 = 1 / 2"
    unfolding rho_phi_minus_hel_def mat4_half_outer_def vec4_at_def by simp
  have mh_a: "rho_mix_hel 0 0 = 1 / 2"
    unfolding rho_mix_hel_def mat4_diag_def vec4_at_def by simp
  have mh_d: "rho_mix_hel 3 3 = 1 / 2"
    unfolding rho_mix_hel_def mat4_diag_def vec4_at_def by simp

  have m_pp:
    "mat4_expect rho_psi_plus_beth (bell_U_op u_hel) = 0
     \<and> mat4_variance rho_psi_plus_beth (bell_U_op u_hel) = 0"
    by (rule bell_subspace_U_and_JF_moments(1)[where rho = rho_psi_plus_beth and u_hel = u_hel,
          OF pp_a pp_d])
  have m_pm:
    "mat4_expect rho_psi_minus_beth (bell_U_op u_hel) = 0
     \<and> mat4_variance rho_psi_minus_beth (bell_U_op u_hel) = 0"
    by (rule bell_subspace_U_and_JF_moments(1)[where rho = rho_psi_minus_beth and u_hel = u_hel,
          OF pm_a pm_d])
  have m_mb:
    "mat4_expect rho_mix_beth (bell_U_op u_hel) = 0
     \<and> mat4_variance rho_mix_beth (bell_U_op u_hel) = 0"
    by (rule bell_subspace_U_and_JF_moments(1)[where rho = rho_mix_beth and u_hel = u_hel,
          OF mb_a mb_d])

  have m_hp:
    "mat4_expect rho_phi_plus_hel (bell_U_op u_hel) = 0
     \<and> mat4_variance rho_phi_plus_hel (bell_U_op u_hel) = u_hel ^ 2"
    by (rule bell_subspace_U_and_JF_moments(2)[where rho = rho_phi_plus_hel and u_hel = u_hel,
          OF hp_a hp_d])
  have m_hm:
    "mat4_expect rho_phi_minus_hel (bell_U_op u_hel) = 0
     \<and> mat4_variance rho_phi_minus_hel (bell_U_op u_hel) = u_hel ^ 2"
    by (rule bell_subspace_U_and_JF_moments(2)[where rho = rho_phi_minus_hel and u_hel = u_hel,
          OF hm_a hm_d])
  have m_mh:
    "mat4_expect rho_mix_hel (bell_U_op u_hel) = 0
     \<and> mat4_variance rho_mix_hel (bell_U_op u_hel) = u_hel ^ 2"
    by (rule bell_subspace_U_and_JF_moments(2)[where rho = rho_mix_hel and u_hel = u_hel,
          OF mh_a mh_d])

  show "mat4_expect rho_psi_plus_beth (bell_U_op u_hel) = 0
        \<and> mat4_expect rho_psi_minus_beth (bell_U_op u_hel) = 0
        \<and> mat4_expect rho_phi_plus_hel (bell_U_op u_hel) = 0
        \<and> mat4_expect rho_phi_minus_hel (bell_U_op u_hel) = 0
        \<and> mat4_expect rho_mix_beth (bell_U_op u_hel) = 0
        \<and> mat4_expect rho_mix_hel (bell_U_op u_hel) = 0"
    using m_pp m_pm m_hp m_hm m_mb m_mh by simp

  have v_pp: "mat4_variance rho_psi_plus_beth (bell_U_op u_hel) = 0"
    by (rule conjunct2[OF m_pp])
  have v_pm: "mat4_variance rho_psi_minus_beth (bell_U_op u_hel) = 0"
    by (rule conjunct2[OF m_pm])
  have v_mb: "mat4_variance rho_mix_beth (bell_U_op u_hel) = 0"
    by (rule conjunct2[OF m_mb])
  have v_hp: "mat4_variance rho_phi_plus_hel (bell_U_op u_hel) = u_hel ^ 2"
    by (rule conjunct2[OF m_hp])
  have v_hm: "mat4_variance rho_phi_minus_hel (bell_U_op u_hel) = u_hel ^ 2"
    by (rule conjunct2[OF m_hm])
  have v_mh: "mat4_variance rho_mix_hel (bell_U_op u_hel) = u_hel ^ 2"
    by (rule conjunct2[OF m_mh])

  have w_pp: "mat4_expect rho_psi_plus_beth bell_W_so = 1"
    unfolding mat4_expect_diag_and_W_so_eval(3)
    unfolding rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def by simp
  have w_pm: "mat4_expect rho_psi_minus_beth bell_W_so = - 1"
    unfolding mat4_expect_diag_and_W_so_eval(3)
    unfolding rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def by simp
  have w_mb: "mat4_expect rho_mix_beth bell_W_so = 0"
    unfolding mat4_expect_diag_and_W_so_eval(3)
    unfolding rho_mix_beth_def mat4_diag_def vec4_at_def by simp
  have w_hp: "mat4_expect rho_phi_plus_hel bell_W_so = 1"
    unfolding mat4_expect_diag_and_W_so_eval(3)
    unfolding rho_phi_plus_hel_def mat4_half_outer_def vec4_at_def by simp
  have w_hm: "mat4_expect rho_phi_minus_hel bell_W_so = - 1"
    unfolding mat4_expect_diag_and_W_so_eval(3)
    unfolding rho_phi_minus_hel_def mat4_half_outer_def vec4_at_def by simp
  have w_mh: "mat4_expect rho_mix_hel bell_W_so = 0"
    unfolding mat4_expect_diag_and_W_so_eval(3)
    unfolding rho_mix_hel_def mat4_diag_def vec4_at_def by simp

  show s_pp: "bell_tomo_signature u_hel rho_psi_plus_beth = (0, 1)"
    unfolding bell_tomo_signature_def
    unfolding v_pp w_pp ..
  show s_pm: "bell_tomo_signature u_hel rho_psi_minus_beth = (0, - 1)"
    unfolding bell_tomo_signature_def
    unfolding v_pm w_pm ..
  show s_mb: "bell_tomo_signature u_hel rho_mix_beth = (0, 0)"
    unfolding bell_tomo_signature_def
    unfolding v_mb w_mb ..
  show s_hp: "bell_tomo_signature u_hel rho_phi_plus_hel = (u_hel ^ 2, 1)"
    unfolding bell_tomo_signature_def
    unfolding v_hp w_hp ..
  show s_hm: "bell_tomo_signature u_hel rho_phi_minus_hel = (u_hel ^ 2, - 1)"
    unfolding bell_tomo_signature_def
    unfolding v_hm w_hm ..
  show s_mh: "bell_tomo_signature u_hel rho_mix_hel = (u_hel ^ 2, 0)"
    unfolding bell_tomo_signature_def
    unfolding v_mh w_mh ..

  have jf_pp_hi: "rho_psi_plus_beth 0 0 + rho_psi_plus_beth 1 1 = 1 / 2"
    unfolding rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def by simp
  have jf_pp_lo: "rho_psi_plus_beth 2 2 + rho_psi_plus_beth 3 3 = 1 / 2"
    unfolding rho_psi_plus_beth_def mat4_half_outer_def vec4_at_def by simp
  have jf_pm_hi: "rho_psi_minus_beth 0 0 + rho_psi_minus_beth 1 1 = 1 / 2"
    unfolding rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def by simp
  have jf_pm_lo: "rho_psi_minus_beth 2 2 + rho_psi_minus_beth 3 3 = 1 / 2"
    unfolding rho_psi_minus_beth_def mat4_half_outer_def vec4_at_def by simp
  have vjf_pp:
    "mat4_expect rho_psi_plus_beth (bell_JF_op jf_amp) = 0
     \<and> mat4_variance rho_psi_plus_beth (bell_JF_op jf_amp) = jf_amp ^ 2"
    by (rule bell_subspace_U_and_JF_moments(3)[where rho = rho_psi_plus_beth and jf_amp = jf_amp,
          OF jf_pp_hi jf_pp_lo])
  have vjf_pm:
    "mat4_expect rho_psi_minus_beth (bell_JF_op jf_amp) = 0
     \<and> mat4_variance rho_psi_minus_beth (bell_JF_op jf_amp) = jf_amp ^ 2"
    by (rule bell_subspace_U_and_JF_moments(3)[where rho = rho_psi_minus_beth and jf_amp = jf_amp,
          OF jf_pm_hi jf_pm_lo])
  show "mat4_variance rho_psi_plus_beth (bell_JF_op jf_amp) = jf_amp ^ 2
        \<and> mat4_variance rho_psi_minus_beth (bell_JF_op jf_amp) = jf_amp ^ 2"
    by (rule conjI[OF conjunct2[OF vjf_pp] conjunct2[OF vjf_pm]])

  show "u_hel \<noteq> 0
        \<Longrightarrow> distinct
              [bell_tomo_signature u_hel rho_psi_plus_beth,
               bell_tomo_signature u_hel rho_psi_minus_beth,
               bell_tomo_signature u_hel rho_mix_beth,
               bell_tomo_signature u_hel rho_phi_plus_hel,
               bell_tomo_signature u_hel rho_phi_minus_hel,
               bell_tomo_signature u_hel rho_mix_hel]"
  proof -
    assume hu_nz: "u_hel \<noteq> 0"
    have hu_sq_pos: "0 < u_hel * u_hel"
      by (rule real_prod_self_nonneg_and_pos(2)[OF hu_nz])
    have hu_sq_nz: "u_hel ^ 2 \<noteq> 0"
      unfolding power2_eq_square using hu_sq_pos by linarith
    have hz_neq_sq: "0 \<noteq> u_hel ^ 2"
      using hu_sq_nz by (rule not_sym)
    show "distinct
            [bell_tomo_signature u_hel rho_psi_plus_beth,
             bell_tomo_signature u_hel rho_psi_minus_beth,
             bell_tomo_signature u_hel rho_mix_beth,
             bell_tomo_signature u_hel rho_phi_plus_hel,
             bell_tomo_signature u_hel rho_phi_minus_hel,
             bell_tomo_signature u_hel rho_mix_hel]"
      unfolding s_pp s_pm s_mb s_hp s_hm s_mh
      using hu_sq_nz hz_neq_sq by simp
  qed
qed

(* --- 5.4 Annahmenfreier Schicht-3-Endpunkt fuer Session Toolbar_Tests --- *)

record beth_qudit_tomographie_ausgabe =
  out_cone_axicon_m2   :: real
  out_overlap_ell5     :: real
  out_overlap_ell6     :: real
  out_b_ph_beth        :: real
  out_b_ph_single      :: real
  out_b_ph_parallel    :: real
  out_dec_oam_m2       :: int
  out_dec_sam_m2       :: int
  out_dec_s3_ellip     :: real
  out_purity_bell      :: real
  out_purity_mix       :: real
  out_var_u_beth       :: real
  out_var_u_hel        :: real
  out_witness_psi_p    :: real
  out_witness_psi_m    :: real
  out_witness_mix      :: real

definition u_hel_kobalt_50c_uV :: real where
  "u_hel_kobalt_50c_uV = 157 / 25"

definition TOOL_ID :: string where
  "TOOL_ID = ''beth_qudit_2d_tomographie_bridge_kobalt_50c''"

definition OUTPUT_CERT :: beth_qudit_tomographie_ausgabe where
  "OUTPUT_CERT = \<lparr>
     out_cone_axicon_m2 = effective_cone_deg 0 (- 2),
     out_overlap_ell5   = vortex_disk_overlap (vortex_peak_radius 5 k_trans_kobalt_45_rat) (3 / 20),
     out_overlap_ell6   = vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20),
     out_b_ph_beth      = qudit_b_phonon_cap 1 1 1 (- 1),
     out_b_ph_single    = qudit_b_phonon_cap 1 1 0 1,
     out_b_ph_parallel  = qudit_b_phonon_cap 1 1 1 1,
     out_dec_oam_m2     = kobalt_50c_decode_oam (kobalt_50c_qudit_obs (- 2) (- 1)),
     out_dec_sam_m2     = kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs (- 2) (- 1)),
     out_dec_s3_ellip   = kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs (- 2) (1 / 2)),
     out_purity_bell    = mat4_purity rho_psi_plus_beth,
     out_purity_mix     = mat4_purity rho_mix_beth,
     out_var_u_beth     = mat4_variance rho_psi_plus_beth (bell_U_op u_hel_kobalt_50c_uV),
     out_var_u_hel      = mat4_variance rho_phi_plus_hel (bell_U_op u_hel_kobalt_50c_uV),
     out_witness_psi_p  = mat4_expect rho_psi_plus_beth bell_W_so,
     out_witness_psi_m  = mat4_expect rho_psi_minus_beth bell_W_so,
     out_witness_mix    = mat4_expect rho_mix_beth bell_W_so \<rparr>"

theorem execute_task:
  shows "out_cone_axicon_m2 OUTPUT_CERT = 45"
    and "out_overlap_ell5 OUTPUT_CERT = 1 \<and> out_overlap_ell6 OUTPUT_CERT < 1"
    and "out_b_ph_beth OUTPUT_CERT = 0
         \<and> out_b_ph_single OUTPUT_CERT = 25
         \<and> out_b_ph_parallel OUTPUT_CERT = 50"
    and "out_dec_oam_m2 OUTPUT_CERT = - 2 \<and> out_dec_sam_m2 OUTPUT_CERT = - 1"
    and "out_dec_s3_ellip OUTPUT_CERT = 1 / 2"
    and "out_purity_bell OUTPUT_CERT = 1 \<and> out_purity_mix OUTPUT_CERT = 1 / 2"
    and "out_var_u_beth OUTPUT_CERT = 0 \<and> 25 < out_var_u_hel OUTPUT_CERT"
    and "out_witness_psi_p OUTPUT_CERT = 1
         \<and> out_witness_psi_m OUTPUT_CERT = - 1
         \<and> out_witness_mix OUTPUT_CERT = 0"
    and "kron_two_by_two pauli_x_two pauli_x_two = bell_W_so"
    and "\<And>f g.
           (\<Sum>w < 32. ring_odd_part 32 f w) = 0
           \<and> ring_inner_prod 32 (ring_even_part 32 f) (ring_odd_part 32 g) = 0"
    and "ring_inner_prod 32
           (ring_odd_part 32
              (spintronic_jf_ring 32 True 1 0
                 (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) (- 2)))
           (ring_odd_part 32
              (spintronic_jf_ring 32 True 1 0
                 (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) 2)) < 0"
    and "\<And>ell sam_i.
           \<lbrakk>abs ell \<le> 5; sam_i \<in> {- 1, 0, 1}\<rbrakk>
           \<Longrightarrow> kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = ell
               \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = sam_i"
    and "qobs_u_cpass (kobalt_50c_qudit_obs 1 (- 1)) = 0
         \<and> qobs_u_cpass (kobalt_50c_qudit_obs (- 1) 1) = 0
         \<and> kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs (- 1) 1"
    and "distinct
           [bell_tomo_signature u_hel_kobalt_50c_uV rho_psi_plus_beth,
            bell_tomo_signature u_hel_kobalt_50c_uV rho_psi_minus_beth,
            bell_tomo_signature u_hel_kobalt_50c_uV rho_mix_beth,
            bell_tomo_signature u_hel_kobalt_50c_uV rho_phi_plus_hel,
            bell_tomo_signature u_hel_kobalt_50c_uV rho_phi_minus_hel,
            bell_tomo_signature u_hel_kobalt_50c_uV rho_mix_hel]"
proof -
  have sel_cone: "out_cone_axicon_m2 OUTPUT_CERT = effective_cone_deg 0 (- 2)"
    unfolding OUTPUT_CERT_def by simp
  have sel_ov5:
    "out_overlap_ell5 OUTPUT_CERT
     = vortex_disk_overlap (vortex_peak_radius 5 k_trans_kobalt_45_rat) (3 / 20)"
    unfolding OUTPUT_CERT_def by simp
  have sel_ov6:
    "out_overlap_ell6 OUTPUT_CERT
     = vortex_disk_overlap (vortex_peak_radius 6 k_trans_kobalt_45_rat) (3 / 20)"
    unfolding OUTPUT_CERT_def by simp
  have sel_b0: "out_b_ph_beth OUTPUT_CERT = qudit_b_phonon_cap 1 1 1 (- 1)"
    unfolding OUTPUT_CERT_def by simp
  have sel_b25: "out_b_ph_single OUTPUT_CERT = qudit_b_phonon_cap 1 1 0 1"
    unfolding OUTPUT_CERT_def by simp
  have sel_b50: "out_b_ph_parallel OUTPUT_CERT = qudit_b_phonon_cap 1 1 1 1"
    unfolding OUTPUT_CERT_def by simp
  have sel_doam:
    "out_dec_oam_m2 OUTPUT_CERT = kobalt_50c_decode_oam (kobalt_50c_qudit_obs (- 2) (- 1))"
    unfolding OUTPUT_CERT_def by simp
  have sel_dsam:
    "out_dec_sam_m2 OUTPUT_CERT = kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs (- 2) (- 1))"
    unfolding OUTPUT_CERT_def by simp
  have sel_ds3:
    "out_dec_s3_ellip OUTPUT_CERT = kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs (- 2) (1 / 2))"
    unfolding OUTPUT_CERT_def by simp
  have sel_pbell: "out_purity_bell OUTPUT_CERT = mat4_purity rho_psi_plus_beth"
    unfolding OUTPUT_CERT_def by simp
  have sel_pmix: "out_purity_mix OUTPUT_CERT = mat4_purity rho_mix_beth"
    unfolding OUTPUT_CERT_def by simp
  have sel_vb:
    "out_var_u_beth OUTPUT_CERT
     = mat4_variance rho_psi_plus_beth (bell_U_op u_hel_kobalt_50c_uV)"
    unfolding OUTPUT_CERT_def by simp
  have sel_vh:
    "out_var_u_hel OUTPUT_CERT
     = mat4_variance rho_phi_plus_hel (bell_U_op u_hel_kobalt_50c_uV)"
    unfolding OUTPUT_CERT_def by simp
  have sel_wp: "out_witness_psi_p OUTPUT_CERT = mat4_expect rho_psi_plus_beth bell_W_so"
    unfolding OUTPUT_CERT_def by simp
  have sel_wm: "out_witness_psi_m OUTPUT_CERT = mat4_expect rho_psi_minus_beth bell_W_so"
    unfolding OUTPUT_CERT_def by simp
  have sel_w0: "out_witness_mix OUTPUT_CERT = mat4_expect rho_mix_beth bell_W_so"
    unfolding OUTPUT_CERT_def by simp

  show "out_cone_axicon_m2 OUTPUT_CERT = 45"
    unfolding sel_cone effective_cone_deg_def by simp

  have h_ov5: "out_overlap_ell5 OUTPUT_CERT = 1"
    unfolding sel_ov5
    by (rule kobalt_50c_qudit_cutoff_5_vs_6_eval(2))
  have h_ov6: "out_overlap_ell6 OUTPUT_CERT < 1"
    unfolding sel_ov6
    by (rule kobalt_50c_qudit_cutoff_5_vs_6_eval(4))
  show "out_overlap_ell5 OUTPUT_CERT = 1 \<and> out_overlap_ell6 OUTPUT_CERT < 1"
    by (rule conjI[OF h_ov5 h_ov6])

  show "out_b_ph_beth OUTPUT_CERT = 0
        \<and> out_b_ph_single OUTPUT_CERT = 25
        \<and> out_b_ph_parallel OUTPUT_CERT = 50"
    unfolding sel_b0 sel_b25 sel_b50
    using qudit_b_phonon_three_tier_quantization(4,5,6) by simp

  have h_m2_bd: "abs (- 2 :: int) \<le> 5" by simp
  have h_m1_in: "(- 1 :: int) \<in> {- 1, 0, 1}" by simp
  have h_m1_cast: "real_of_int (- 1 :: int) = - 1" by simp
  have h_dec_pair_raw:
    "kobalt_50c_decode_oam (kobalt_50c_qudit_obs (- 2) (real_of_int (- 1 :: int))) = - 2
     \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs (- 2) (real_of_int (- 1 :: int))) = - 1"
    by (rule kobalt_50c_qudit_33_states_and_beth_cert(1)[where ell = "- 2" and sam_i = "- 1",
          OF h_m2_bd h_m1_in])
  have h_dec_pair:
    "kobalt_50c_decode_oam (kobalt_50c_qudit_obs (- 2) (- 1)) = - 2
     \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs (- 2) (- 1)) = - 1"
    using h_dec_pair_raw unfolding h_m1_cast .
  show "out_dec_oam_m2 OUTPUT_CERT = - 2 \<and> out_dec_sam_m2 OUTPUT_CERT = - 1"
    unfolding sel_doam sel_dsam by (rule h_dec_pair)

  have h_cont_pair:
    "kobalt_50c_decode_oam (kobalt_50c_qudit_obs (- 2) (1 / 2)) = - 2
     \<and> kobalt_50c_decode_sam_cont (kobalt_50c_qudit_obs (- 2) (1 / 2)) = 1 / 2"
    by (rule kobalt_50c_qudit_33_states_and_beth_cert(5)[where ell = "- 2" and s_three = "1 / 2",
          OF h_m2_bd])
  show "out_dec_s3_ellip OUTPUT_CERT = 1 / 2"
    unfolding sel_ds3 by (rule conjunct2[OF h_cont_pair])

  show "out_purity_bell OUTPUT_CERT = 1 \<and> out_purity_mix OUTPUT_CERT = 1 / 2"
    unfolding sel_pbell sel_pmix
    using bell_density_matrices_valid_and_purity_split(2) by simp

  have h_sig_pp:
    "bell_tomo_signature u_hel_kobalt_50c_uV rho_psi_plus_beth = (0, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(2))
  have h_sig_pm:
    "bell_tomo_signature u_hel_kobalt_50c_uV rho_psi_minus_beth = (0, - 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(3))
  have h_sig_mb:
    "bell_tomo_signature u_hel_kobalt_50c_uV rho_mix_beth = (0, 0)"
    by (rule bell_four_states_and_mixtures_complete_separation(4))
  have h_sig_hp:
    "bell_tomo_signature u_hel_kobalt_50c_uV rho_phi_plus_hel
     = (u_hel_kobalt_50c_uV ^ 2, 1)"
    by (rule bell_four_states_and_mixtures_complete_separation(5))

  have h_vb: "mat4_variance rho_psi_plus_beth (bell_U_op u_hel_kobalt_50c_uV) = 0"
    using h_sig_pp by (simp add: bell_tomo_signature_def)
  have h_vh_eq:
    "mat4_variance rho_phi_plus_hel (bell_U_op u_hel_kobalt_50c_uV)
     = u_hel_kobalt_50c_uV ^ 2"
    using h_sig_hp by (simp add: bell_tomo_signature_def)
  have h_vh_gt25: "25 < mat4_variance rho_phi_plus_hel (bell_U_op u_hel_kobalt_50c_uV)"
    unfolding h_vh_eq
    unfolding u_hel_kobalt_50c_uV_def
    by (simp add: power2_eq_square)
  show "out_var_u_beth OUTPUT_CERT = 0 \<and> 25 < out_var_u_hel OUTPUT_CERT"
    unfolding sel_vb sel_vh by (rule conjI[OF h_vb h_vh_gt25])

  have h_wp: "mat4_expect rho_psi_plus_beth bell_W_so = 1"
    using h_sig_pp by (simp add: bell_tomo_signature_def)
  have h_wm: "mat4_expect rho_psi_minus_beth bell_W_so = - 1"
    using h_sig_pm by (simp add: bell_tomo_signature_def)
  have h_w0: "mat4_expect rho_mix_beth bell_W_so = 0"
    using h_sig_mb by (simp add: bell_tomo_signature_def)
  show "out_witness_psi_p OUTPUT_CERT = 1
        \<and> out_witness_psi_m OUTPUT_CERT = - 1
        \<and> out_witness_mix OUTPUT_CERT = 0"
    unfolding sel_wp sel_wm sel_w0 using h_wp h_wm h_w0 by simp

  show "kron_two_by_two pauli_x_two pauli_x_two = bell_W_so"
    by (rule kron_pauli_x_eq_bell_W_so)

  show "\<And>f g.
          (\<Sum>w < 32. ring_odd_part 32 f w) = 0
          \<and> ring_inner_prod 32 (ring_even_part 32 f) (ring_odd_part 32 g) = 0"
  proof -
    fix f g :: "nat \<Rightarrow> real"
    have h_s0: "(\<Sum>w < 32. ring_odd_part 32 f w) = 0"
      by (rule ring_odd_part_sum_zero(1)[where N = 32 and f = f])
    have h_ort: "ring_inner_prod 32 (ring_even_part 32 f) (ring_odd_part 32 g) = 0"
      by (rule ring_even_odd_inner_prod_split(1)[where N = 32 and f = f and g = g])
    show "(\<Sum>w < 32. ring_odd_part 32 f w) = 0
          \<and> ring_inner_prod 32 (ring_even_part 32 f) (ring_odd_part 32 g) = 0"
      by (rule conjI[OF h_s0 h_ort])
  qed

  have hA1: "(1 :: real) \<noteq> 0" by simp
  show "ring_inner_prod 32
          (ring_odd_part 32
             (spintronic_jf_ring 32 True 1 0
                (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) (- 2)))
          (ring_odd_part 32
             (spintronic_jf_ring 32 True 1 0
                (k_trans_kobalt_45_rat * r_ring_first_kobalt_m) 2)) < 0"
    by (rule kobalt_50c_ring_step_oam_sign_cert(4)[where A_rad = 1 and om_tau = 0, OF hA1])

  show "\<And>ell sam_i.
          \<lbrakk>abs ell \<le> 5; sam_i \<in> {- 1, 0, 1}\<rbrakk>
          \<Longrightarrow> kobalt_50c_decode_oam (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = ell
              \<and> kobalt_50c_decode_sam_disc (kobalt_50c_qudit_obs ell (real_of_int sam_i)) = sam_i"
    by (rule kobalt_50c_qudit_33_states_and_beth_cert(1))

  have h_u_b1: "qobs_u_cpass (kobalt_50c_qudit_obs 1 (- 1)) = 0"
    by (rule conjunct1[OF kobalt_50c_qudit_33_states_and_beth_cert(3)])
  have h_u_b2: "qobs_u_cpass (kobalt_50c_qudit_obs (- 1) 1) = 0"
    by (rule conjunct1[OF conjunct2[OF kobalt_50c_qudit_33_states_and_beth_cert(3)]])
  have h_obs_neq: "kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs (- 1) 1"
    by (rule conjunct1[OF kobalt_50c_qudit_33_states_and_beth_cert(4)])
  show "qobs_u_cpass (kobalt_50c_qudit_obs 1 (- 1)) = 0
        \<and> qobs_u_cpass (kobalt_50c_qudit_obs (- 1) 1) = 0
        \<and> kobalt_50c_qudit_obs 1 (- 1) \<noteq> kobalt_50c_qudit_obs (- 1) 1"
    by (rule conjI[OF h_u_b1 conjI[OF h_u_b2 h_obs_neq]])

  have hu_kob_nz: "u_hel_kobalt_50c_uV \<noteq> 0"
    unfolding u_hel_kobalt_50c_uV_def by simp
  show "distinct
          [bell_tomo_signature u_hel_kobalt_50c_uV rho_psi_plus_beth,
           bell_tomo_signature u_hel_kobalt_50c_uV rho_psi_minus_beth,
           bell_tomo_signature u_hel_kobalt_50c_uV rho_mix_beth,
           bell_tomo_signature u_hel_kobalt_50c_uV rho_phi_plus_hel,
           bell_tomo_signature u_hel_kobalt_50c_uV rho_phi_minus_hel,
           bell_tomo_signature u_hel_kobalt_50c_uV rho_mix_hel]"
    by (rule bell_four_states_and_mixtures_complete_separation(9)[where u_hel = u_hel_kobalt_50c_uV,
          OF hu_kob_nz])
qed

end
