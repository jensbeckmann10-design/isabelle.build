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

end
