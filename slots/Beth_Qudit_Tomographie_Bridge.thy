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

end
