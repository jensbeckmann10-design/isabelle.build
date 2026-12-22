theory Co_Ir_Four_Rail_Lockin_Bus_Bridge
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    OES_Boltzmann_Driftfrei_Bridge
    Beth_Qudit_Tomographie_Bridge
begin

(* =========================================================================
   THEORIE 1 VON 3 (BAUSTEIN 1 & 2): EINZELSTREIFEN-PHYSIK, HYSTERESE-WAECHTER,
   AC-4-SCHIENEN-LOCK-IN-BUS (det = -8) & STOKES/ANTI-STOKES-OES-EICHUNG
   Formale Isabelle/HOL-Bruecke zu co_ir_strip_node.py (Schritte 1 & 2 von 4).
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests.
   ========================================================================= *)

(* --- 1. Baustein 1A: Z-Cut-(0001)-Enantiomere, Stapelfolge & Hall-Klemmen --- *)

definition strip_chiral_drive :: "real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real" where
  "strip_chiral_drive q_chi s2th ell sam =
     q_chi * s2th * ((1 / 2) * qudit_jz_total ell sam)"

definition strip_stack_spin_factor :: "bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "strip_stack_spin_factor direct_co_on_quartz d_ir lam_ir =
     (if direct_co_on_quartz then 1 else exp (- (d_ir / lam_ir)))"

definition strip_chiral_voltage ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th ell sam gamma_env =
     K_ishe * m_z * gamma_env
     * strip_stack_spin_factor direct_co d_ir lam_ir
     * strip_chiral_drive q_chi s2th ell sam"

theorem zcut_enantiomer_mirror_and_stack_guard:
  fixes K_ishe m_z q_chi d_ir lam_ir s2th sam gamma_env :: real
    and direct_co :: bool
    and ell :: int
  shows "strip_chiral_voltage K_ishe m_z (- 1) direct_co d_ir lam_ir s2th ell sam gamma_env
         = - strip_chiral_voltage K_ishe m_z 1 direct_co d_ir lam_ir s2th ell sam gamma_env"
    and "strip_chiral_voltage K_ishe m_z 0 direct_co d_ir lam_ir s2th ell sam gamma_env = 0"
    and "strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir (- s2th) ell sam gamma_env
         = - strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th ell sam gamma_env"
    and "strip_chiral_voltage K_ishe (- m_z) q_chi direct_co d_ir lam_ir s2th ell sam gamma_env
         = - strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th ell sam gamma_env"
    and "strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th 1 (- 1) gamma_env = 0
         \<and> strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th (- 1) 1 gamma_env = 0"
    and "\<lbrakk>0 < d_ir; 0 < lam_ir\<rbrakk>
         \<Longrightarrow> 0 < strip_stack_spin_factor False d_ir lam_ir
             \<and> strip_stack_spin_factor False d_ir lam_ir < strip_stack_spin_factor True d_ir lam_ir"
proof -
  show "strip_chiral_voltage K_ishe m_z (- 1) direct_co d_ir lam_ir s2th ell sam gamma_env
        = - strip_chiral_voltage K_ishe m_z 1 direct_co d_ir lam_ir s2th ell sam gamma_env"
    unfolding strip_chiral_voltage_def strip_chiral_drive_def by simp
  show "strip_chiral_voltage K_ishe m_z 0 direct_co d_ir lam_ir s2th ell sam gamma_env = 0"
    unfolding strip_chiral_voltage_def strip_chiral_drive_def by simp
  show "strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir (- s2th) ell sam gamma_env
        = - strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th ell sam gamma_env"
    unfolding strip_chiral_voltage_def strip_chiral_drive_def by simp
  show "strip_chiral_voltage K_ishe (- m_z) q_chi direct_co d_ir lam_ir s2th ell sam gamma_env
        = - strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th ell sam gamma_env"
    unfolding strip_chiral_voltage_def by simp
  show "strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th 1 (- 1) gamma_env = 0
        \<and> strip_chiral_voltage K_ishe m_z q_chi direct_co d_ir lam_ir s2th (- 1) 1 gamma_env = 0"
    unfolding strip_chiral_voltage_def strip_chiral_drive_def qudit_jz_total_def by simp
  show "\<lbrakk>0 < d_ir; 0 < lam_ir\<rbrakk>
        \<Longrightarrow> 0 < strip_stack_spin_factor False d_ir lam_ir
            \<and> strip_stack_spin_factor False d_ir lam_ir < strip_stack_spin_factor True d_ir lam_ir"
  proof -
    assume hd: "0 < d_ir" and hl: "0 < lam_ir"
    have hq: "0 < d_ir / lam_ir"
      by (rule divide_pos_pos[OF hd hl])
    have h_pos: "0 < exp (- (d_ir / lam_ir))"
      by simp
    have h_lt1: "exp (- (d_ir / lam_ir)) < 1"
      using hq by simp
    show "0 < strip_stack_spin_factor False d_ir lam_ir
          \<and> strip_stack_spin_factor False d_ir lam_ir < strip_stack_spin_factor True d_ir lam_ir"
      unfolding strip_stack_spin_factor_def using h_pos h_lt1 by simp
  qed
qed

definition strip_ir_share :: "real \<Rightarrow> real \<Rightarrow> real" where
  "strip_ir_share g_co g_ir = g_ir / (g_co + g_ir)"

definition strip_co_ane_share :: "real \<Rightarrow> real \<Rightarrow> real" where
  "strip_co_ane_share g_co g_ir = 1 - strip_ir_share g_co g_ir"

definition strip_r_long :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "strip_r_long L w g_sh = L / (w * g_sh)"

definition strip_r_trans :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "strip_r_trans L w ear_sq g_sh = ((w / L) * strip_r_long L w g_sh) + (2 * ear_sq) / g_sh"

lemma strip_hall_impedance_and_ir_ane_shunt:
  fixes g_co g_ir L w ear_sq :: real
  assumes hg_co: "0 < g_co"
    and hg_ir: "0 < g_ir"
    and hL: "0 < L"
    and hw: "0 < w"
    and hear: "0 \<le> ear_sq"
  shows "0 < strip_ir_share g_co g_ir \<and> strip_ir_share g_co g_ir < 1"
    and "strip_co_ane_share g_co g_ir = g_co / (g_co + g_ir)"
    and "strip_r_trans L w ear_sq (g_co + g_ir) = (1 + 2 * ear_sq) / (g_co + g_ir)"
    and "0 < strip_r_long L w (g_co + g_ir) \<and> 0 < strip_r_trans L w ear_sq (g_co + g_ir)"
proof -
  let ?g = "g_co + g_ir"
  have hg_pos: "0 < ?g" using hg_co hg_ir by linarith
  have hg_neq: "?g \<noteq> 0" using hg_pos by linarith
  have hL_neq: "L \<noteq> 0" using hL by linarith
  have hw_neq: "w \<noteq> 0" using hw by linarith

  have h_ir_pos: "0 < g_ir / ?g"
    by (rule divide_pos_pos[OF hg_ir hg_pos])
  have h_ir_lt_g: "g_ir < ?g"
    using hg_co by linarith
  have h_div_lt: "g_ir / ?g < ?g / ?g"
    by (rule divide_strict_right_mono[OF h_ir_lt_g hg_pos])
  have h_self_g: "?g / ?g = 1"
    by (rule divide_self[OF hg_neq])
  show "0 < strip_ir_share g_co g_ir \<and> strip_ir_share g_co g_ir < 1"
    unfolding strip_ir_share_def using h_ir_pos h_div_lt h_self_g by linarith

  have "1 - g_ir / ?g = ?g / ?g - g_ir / ?g"
    unfolding h_self_g ..
  also have "... = (?g - g_ir) / ?g"
    by (rule diff_divide_distrib[symmetric])
  also have "... = g_co / ?g"
    by simp
  finally show "strip_co_ane_share g_co g_ir = g_co / ?g"
    unfolding strip_co_ane_share_def strip_ir_share_def .

  have hwg_pos: "0 < w * ?g"
    by (rule mult_pos_pos[OF hw hg_pos])
  have hwg_neq: "w * ?g \<noteq> 0"
    using hwg_pos by linarith
  show h_rtr_eq: "strip_r_trans L w ear_sq ?g = (1 + 2 * ear_sq) / ?g"
    unfolding strip_r_trans_def strip_r_long_def
    using hL_neq hw_neq hg_neq hwg_neq by (simp add: field_simps)

  have h_rlong_pos: "0 < strip_r_long L w ?g"
    unfolding strip_r_long_def by (rule divide_pos_pos[OF hL hwg_pos])
  have h_num_pos: "0 < 1 + 2 * ear_sq"
    using hear by linarith
  have h_rtr_pos: "0 < strip_r_trans L w ear_sq ?g"
    unfolding h_rtr_eq by (rule divide_pos_pos[OF h_num_pos hg_pos])
  show "0 < strip_r_long L w ?g \<and> 0 < strip_r_trans L w ear_sq ?g"
    by (rule conjI[OF h_rlong_pos h_rtr_pos])
qed

definition hall_ear_plus :: "real \<Rightarrow> real \<Rightarrow> real" where
  "hall_ear_plus v_cm v_diff = v_cm + (1 / 2) * v_diff"

definition hall_ear_minus :: "real \<Rightarrow> real \<Rightarrow> real" where
  "hall_ear_minus v_cm v_diff = v_cm - (1 / 2) * v_diff"

definition galvanic_bridge_leak_current ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "galvanic_bridge_leak_current v_cm1 v_d1 v_cm2 v_d2 r_tr1 r_tr2 =
     abs (hall_ear_plus v_cm1 v_d1 - hall_ear_minus v_cm2 v_d2) / (r_tr1 + r_tr2)"

lemma hall_ears_differential_and_galvanic_clash:
  fixes v_cm v_diff v_cm1 v_cm2 r_tr1 r_tr2 :: real
  assumes hr1: "0 < r_tr1"
    and hr2: "0 < r_tr2"
    and h_clash: "v_cm1 \<noteq> v_cm2"
  shows "hall_ear_plus v_cm v_diff - hall_ear_minus v_cm v_diff = v_diff"
    and "(1 / 2) * (hall_ear_plus v_cm v_diff + hall_ear_minus v_cm v_diff) = v_cm"
    and "0 < galvanic_bridge_leak_current v_cm1 0 v_cm2 0 r_tr1 r_tr2"
proof -
  show "hall_ear_plus v_cm v_diff - hall_ear_minus v_cm v_diff = v_diff"
    unfolding hall_ear_plus_def hall_ear_minus_def by linarith
  have h_sum_ears: "hall_ear_plus v_cm v_diff + hall_ear_minus v_cm v_diff = v_cm + v_cm"
    unfolding hall_ear_plus_def hall_ear_minus_def by linarith
  show "(1 / 2) * (hall_ear_plus v_cm v_diff + hall_ear_minus v_cm v_diff) = v_cm"
    unfolding h_sum_ears by (rule real_half_identities(2))
  have h_abs_pos: "0 < abs (hall_ear_plus v_cm1 0 - hall_ear_minus v_cm2 0)"
    unfolding hall_ear_plus_def hall_ear_minus_def using h_clash by linarith
  have h_rsum_pos: "0 < r_tr1 + r_tr2"
    using hr1 hr2 by linarith
  show "0 < galvanic_bridge_leak_current v_cm1 0 v_cm2 0 r_tr1 r_tr2"
    unfolding galvanic_bridge_leak_current_def
    by (rule divide_pos_pos[OF h_abs_pos h_rsum_pos])
qed

(* --- 2. Baustein 1B: Drei Hysteresewaechter & automatisches Bank-Derating --- *)

definition strip_k_eff :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "strip_k_eff ku ks_tot e_demag d_co = (ku + ks_tot / d_co) - e_demag"

definition strip_d_srt :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "strip_d_srt ku ks_tot e_demag = ks_tot / (e_demag - ku)"

theorem strip_pma_single_domain_iff_below_d_srt:
  fixes ku ks_tot e_demag d_co :: real
  assumes hks: "0 < ks_tot"
    and h_dem: "ku < e_demag"
    and hd: "0 < d_co"
  shows "(0 < strip_k_eff ku ks_tot e_demag d_co) \<longleftrightarrow> (d_co < strip_d_srt ku ks_tot e_demag)"
    and "(strip_k_eff ku ks_tot e_demag d_co \<le> 0) \<longleftrightarrow> (strip_d_srt ku ks_tot e_demag \<le> d_co)"
proof -
  let ?ed = "e_demag - ku"
  have hed_pos: "0 < ?ed" using h_dem by linarith
  have hed_neq: "?ed \<noteq> 0" using hed_pos by linarith
  have hd_neq: "d_co \<noteq> 0" using hd by linarith

  have "d_co * (ks_tot / d_co) = (ks_tot / d_co) * d_co"
    by (rule mult.commute)
  also have "... = (ks_tot * d_co) / d_co"
    by (rule times_divide_eq_left)
  also have "... = ks_tot"
    by (rule nonzero_mult_div_cancel_right[OF hd_neq])
  finally have h_canc_d: "d_co * (ks_tot / d_co) = ks_tot" .

  have "?ed * (ks_tot / ?ed) = (ks_tot / ?ed) * ?ed"
    by (rule mult.commute)
  also have "... = (ks_tot * ?ed) / ?ed"
    by (rule times_divide_eq_left)
  also have "... = ks_tot"
    by (rule nonzero_mult_div_cancel_right[OF hed_neq])
  finally have h_canc_ed: "?ed * (ks_tot / ?ed) = ks_tot" .

  have h_iff_pos:
    "(0 < strip_k_eff ku ks_tot e_demag d_co) \<longleftrightarrow> (d_co < strip_d_srt ku ks_tot e_demag)"
  proof
    assume "0 < strip_k_eff ku ks_tot e_demag d_co"
    then have h1: "?ed < ks_tot / d_co"
      unfolding strip_k_eff_def by linarith
    have "d_co * ?ed < d_co * (ks_tot / d_co)"
      by (rule mult_strict_left_mono[OF h1 hd])
    then have h_prod: "d_co * ?ed < ks_tot"
      unfolding h_canc_d .
    have "(d_co * ?ed) / ?ed < ks_tot / ?ed"
      by (rule divide_strict_right_mono[OF h_prod hed_pos])
    moreover have "(d_co * ?ed) / ?ed = d_co"
      by (rule nonzero_mult_div_cancel_right[OF hed_neq])
    ultimately show "d_co < strip_d_srt ku ks_tot e_demag"
      unfolding strip_d_srt_def by simp
  next
    assume "d_co < strip_d_srt ku ks_tot e_demag"
    then have h2: "d_co < ks_tot / ?ed"
      unfolding strip_d_srt_def .
    have "?ed * d_co < ?ed * (ks_tot / ?ed)"
      by (rule mult_strict_left_mono[OF h2 hed_pos])
    then have h_prod2: "?ed * d_co < ks_tot"
      unfolding h_canc_ed .
    have "(?ed * d_co) / d_co < ks_tot / d_co"
      by (rule divide_strict_right_mono[OF h_prod2 hd])
    moreover have "(?ed * d_co) / d_co = ?ed"
      by (rule nonzero_mult_div_cancel_right[OF hd_neq])
    ultimately have "?ed < ks_tot / d_co"
      by simp
    then show "0 < strip_k_eff ku ks_tot e_demag d_co"
      unfolding strip_k_eff_def by linarith
  qed
  show "(0 < strip_k_eff ku ks_tot e_demag d_co) \<longleftrightarrow> (d_co < strip_d_srt ku ks_tot e_demag)"
    by (rule h_iff_pos)
  show "(strip_k_eff ku ks_tot e_demag d_co \<le> 0) \<longleftrightarrow> (strip_d_srt ku ks_tot e_demag \<le> d_co)"
    using h_iff_pos by linarith
qed

definition bank4_safe_max :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "bank4_safe_max i0 i1 i2 i3 = min (min i0 i1) (min i2 i3)"

definition bus_auto_derate_i_dc :: "real \<Rightarrow> real \<Rightarrow> real" where
  "bus_auto_derate_i_dc i_req i_bank_safe =
     (if 0 < i_bank_safe then min i_req ((19 / 20) * i_bank_safe) else i_req)"

lemma real_min_le_bounds:
  fixes a b :: real
  shows "min a b \<le> a"
    and "min a b \<le> b"
proof -
  show "min a b \<le> a"
  proof (cases "a \<le> b")
    case True
    then show ?thesis unfolding min_def by simp
  next
    case False
    have hba: "b \<le> a" using False by linarith
    show ?thesis unfolding min_def using False hba by simp
  qed
  show "min a b \<le> b"
  proof (cases "a \<le> b")
    case True
    then show ?thesis unfolding min_def by simp
  next
    case False
    then show ?thesis unfolding min_def by simp
  qed
qed

lemma bus_auto_derate_guarantees_all_four_strips_safe:
  fixes i_req i0 i1 i2 i3 :: real
  assumes h0: "0 < i0" and h1: "0 < i1" and h2: "0 < i2" and h3: "0 < i3"
  defines "i_b \<equiv> bank4_safe_max i0 i1 i2 i3"
    and "i_act \<equiv> bus_auto_derate_i_dc i_req (bank4_safe_max i0 i1 i2 i3)"
  shows "0 < i_b"
    and "i_act \<le> i_req"
    and "i_act < i0 \<and> i_act < i1 \<and> i_act < i2 \<and> i_act < i3"
proof -
  show hb_pos: "0 < i_b"
    unfolding i_b_def bank4_safe_max_def using h0 h1 h2 h3 by simp
  have h_act_b: "i_act = bus_auto_derate_i_dc i_req i_b"
    unfolding i_act_def i_b_def ..
  have h_if: "i_act = min i_req ((19 / 20) * i_b)"
    unfolding h_act_b bus_auto_derate_i_dc_def by (rule if_P[OF hb_pos])
  show "i_act \<le> i_req"
    unfolding h_if by (rule real_min_le_bounds(1))

  have hb_01: "i_b \<le> min i0 i1"
    unfolding i_b_def bank4_safe_max_def by (rule real_min_le_bounds(1))
  have hb_23: "i_b \<le> min i2 i3"
    unfolding i_b_def bank4_safe_max_def by (rule real_min_le_bounds(2))
  have hm_0: "min i0 i1 \<le> i0" by (rule real_min_le_bounds(1))
  have hm_1: "min i0 i1 \<le> i1" by (rule real_min_le_bounds(2))
  have hm_2: "min i2 i3 \<le> i2" by (rule real_min_le_bounds(1))
  have hm_3: "min i2 i3 \<le> i3" by (rule real_min_le_bounds(2))
  have h_le_all: "i_b \<le> i0 \<and> i_b \<le> i1 \<and> i_b \<le> i2 \<and> i_b \<le> i3"
    using hb_01 hb_23 hm_0 hm_1 hm_2 hm_3 by linarith

  have h_19_20_lt: "(19 / 20) * i_b < i_b"
    using hb_pos by linarith
  have h_act_le_19: "i_act \<le> (19 / 20) * i_b"
    unfolding h_if by (rule real_min_le_bounds(2))
  have h_19_20: "i_act < i_b"
    using h_act_le_19 h_19_20_lt by linarith
  show "i_act < i0 \<and> i_act < i1 \<and> i_act < i2 \<and> i_act < i3"
    using h_19_20 h_le_all by linarith
qed

definition rc_carryover :: "real \<Rightarrow> real \<Rightarrow> real" where
  "rc_carryover t_wait tau_th = exp (- (t_wait / tau_th))"

lemma rc_carryover_strict_decay_and_bounds:
  fixes t_wait1 t_wait2 tau_th :: real
  assumes htau: "0 < tau_th"
    and hw1: "0 < t_wait1"
    and hw12: "t_wait1 < t_wait2"
  shows "0 < rc_carryover t_wait1 tau_th"
    and "rc_carryover t_wait1 tau_th < 1"
    and "rc_carryover t_wait2 tau_th < rc_carryover t_wait1 tau_th"
proof -
  show "0 < rc_carryover t_wait1 tau_th"
    unfolding rc_carryover_def by simp
  have hq1: "0 < t_wait1 / tau_th"
    by (rule divide_pos_pos[OF hw1 htau])
  show "rc_carryover t_wait1 tau_th < 1"
    unfolding rc_carryover_def using hq1 by simp
  have hq12: "t_wait1 / tau_th < t_wait2 / tau_th"
    by (rule divide_strict_right_mono[OF hw12 htau])
  have h_neg: "- (t_wait2 / tau_th) < - (t_wait1 / tau_th)"
    using hq12 by linarith
  show "rc_carryover t_wait2 tau_th < rc_carryover t_wait1 tau_th"
    unfolding rc_carryover_def using h_neg by simp
qed

(* --- 3. Baustein 2A: AC-Dualpol-Lock-in & Rang-4-Matrix M_4RAILS_TOMO --- *)

definition ac_coupled_ear_out ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "ac_coupled_ear_out g_ac g_cm v_ep v_em v_seeb =
     (let v_ep_s = v_ep + (1 / 2) * v_seeb;
          v_em_s = v_em - (1 / 2) * v_seeb
      in g_ac * (v_ep_s - v_em_s) + g_cm * ((1 / 2) * (v_ep_s + v_em_s)))"

definition lockin_dualpol_3phase ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "lockin_dualpol_3phase carry g_trim ac_beth ac_45 ac_135 =
     (let v_b   = (1 - carry) * ac_beth;
          v_45  = (1 - carry) * ac_45 + carry * v_b;
          v_135 = (1 - carry) * ac_135 + carry * v_45
      in (1 / 2) * (v_45 - v_135) * g_trim)"

theorem ac_dualpol_exact_common_mode_and_seebeck_cancellation:
  fixes g_ac g_cm g_trim v_cm v_achir v_seeb v_chir u_hel_ref u_strip_k scale_k gamma_env :: real
  assumes hg_ac: "0 < g_ac"
    and hu_k: "0 < u_strip_k"
  defines "ac_b \<equiv> ac_coupled_ear_out g_ac g_cm
                     (hall_ear_plus v_cm v_achir) (hall_ear_minus v_cm v_achir) v_seeb"
    and "ac_45 \<equiv> ac_coupled_ear_out g_ac g_cm
                    (hall_ear_plus v_cm (v_achir + v_chir)) (hall_ear_minus v_cm (v_achir + v_chir)) v_seeb"
    and "ac_135 \<equiv> ac_coupled_ear_out g_ac g_cm
                     (hall_ear_plus v_cm (v_achir - v_chir)) (hall_ear_minus v_cm (v_achir - v_chir)) v_seeb"
  shows "lockin_dualpol_3phase 0 g_trim ac_b ac_45 ac_135 = (g_ac * g_trim) * v_chir"
    and "lockin_dualpol_3phase 0 (u_hel_ref / (g_ac * u_strip_k))
           ac_b
           (ac_coupled_ear_out g_ac g_cm
              (hall_ear_plus v_cm (v_achir + gamma_env * scale_k * u_strip_k))
              (hall_ear_minus v_cm (v_achir + gamma_env * scale_k * u_strip_k)) v_seeb)
           (ac_coupled_ear_out g_ac g_cm
              (hall_ear_plus v_cm (v_achir - gamma_env * scale_k * u_strip_k))
              (hall_ear_minus v_cm (v_achir - gamma_env * scale_k * u_strip_k)) v_seeb)
         = (gamma_env * scale_k) * u_hel_ref"
proof -
  have h_gen:
    "\<And>gt vc.
       lockin_dualpol_3phase 0 gt
         (ac_coupled_ear_out g_ac g_cm (hall_ear_plus v_cm v_achir) (hall_ear_minus v_cm v_achir) v_seeb)
         (ac_coupled_ear_out g_ac g_cm (hall_ear_plus v_cm (v_achir + vc)) (hall_ear_minus v_cm (v_achir + vc)) v_seeb)
         (ac_coupled_ear_out g_ac g_cm (hall_ear_plus v_cm (v_achir - vc)) (hall_ear_minus v_cm (v_achir - vc)) v_seeb)
       = (g_ac * gt) * vc"
    unfolding lockin_dualpol_3phase_def ac_coupled_ear_out_def
              hall_ear_plus_def hall_ear_minus_def Let_def
    by (simp add: algebra_simps)

  show "lockin_dualpol_3phase 0 g_trim ac_b ac_45 ac_135 = (g_ac * g_trim) * v_chir"
    unfolding ac_b_def ac_45_def ac_135_def by (rule h_gen)

  let ?au = "g_ac * u_strip_k"
  have hau_pos: "0 < ?au"
    by (rule mult_pos_pos[OF hg_ac hu_k])
  have hau_neq: "?au \<noteq> 0"
    using hau_pos by linarith
  have "(u_hel_ref / ?au) * ?au = (u_hel_ref * ?au) / ?au"
    by (rule times_divide_eq_left)
  also have "... = u_hel_ref"
    by (rule nonzero_mult_div_cancel_right[OF hau_neq])
  finally have h_au_canc: "(u_hel_ref / ?au) * ?au = u_hel_ref" .

  have "(g_ac * (u_hel_ref / ?au)) * (gamma_env * scale_k * u_strip_k)
        = ((u_hel_ref / ?au) * ?au) * (gamma_env * scale_k)"
    by (simp only: mult.assoc mult.commute mult.left_commute)
  also have "... = u_hel_ref * (gamma_env * scale_k)"
    unfolding h_au_canc ..
  also have "... = (gamma_env * scale_k) * u_hel_ref"
    by (rule mult.commute)
  finally have h_trim_canc:
    "(g_ac * (u_hel_ref / ?au)) * (gamma_env * scale_k * u_strip_k)
     = (gamma_env * scale_k) * u_hel_ref" .

  show "lockin_dualpol_3phase 0 (u_hel_ref / ?au)
          ac_b
          (ac_coupled_ear_out g_ac g_cm
             (hall_ear_plus v_cm (v_achir + gamma_env * scale_k * u_strip_k))
             (hall_ear_minus v_cm (v_achir + gamma_env * scale_k * u_strip_k)) v_seeb)
          (ac_coupled_ear_out g_ac g_cm
             (hall_ear_plus v_cm (v_achir - gamma_env * scale_k * u_strip_k))
             (hall_ear_minus v_cm (v_achir - gamma_env * scale_k * u_strip_k)) v_seeb)
        = (gamma_env * scale_k) * u_hel_ref"
    unfolding ac_b_def h_gen by (rule h_trim_canc)
qed

definition mat4_id :: mat4_real where
  "mat4_id r c = (if r < 4 \<and> c < 4 \<and> r = c then 1 else 0)"

definition mat4_vec_mul :: "mat4_real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "mat4_vec_mul A v r = sum4_idx (\<lambda>k. A r k * v k)"

definition mat4_rows ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> mat4_real"
where
  "mat4_rows
     a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 r c =
     (if r = 0 then vec4_at a00 a01 a02 a03 c
      else if r = 1 then vec4_at a10 a11 a12 a13 c
      else if r = 2 then vec4_at a20 a21 a22 a23 c
      else if r = 3 then vec4_at a30 a31 a32 a33 c
      else 0)"

definition det3_explicit ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "det3_explicit b00 b01 b02 b10 b11 b12 b20 b21 b22 =
     b00 * (b11 * b22 - b12 * b21)
     - b01 * (b10 * b22 - b12 * b20)
     + b02 * (b10 * b21 - b11 * b20)"

definition det4_laplace :: "mat4_real \<Rightarrow> real" where
  "det4_laplace A =
     A 0 0 * det3_explicit (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)
     - A 0 1 * det3_explicit (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3)
     + A 0 2 * det3_explicit (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3)
     - A 0 3 * det3_explicit (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)"

definition M_4rails_tomo :: mat4_real where
  "M_4rails_tomo =
     mat4_rows
       1    0    0 (- 1)
       0    1 (- 1)   0
       1 (- 1) (- 1)  1
       1    1    1    1"

definition inv_M_4rails_tomo :: mat4_real where
  "inv_M_4rails_tomo =
     mat4_rows
          (1 / 2)        0     (1 / 4) (1 / 4)
               0   (1 / 2) (- (1 / 4)) (1 / 4)
               0 (- (1 / 2)) (- (1 / 4)) (1 / 4)
       (- (1 / 2))       0     (1 / 4) (1 / 4)"

lemma mat4_rows_outside_zero:
  assumes "\<not> (r < 4) \<or> \<not> (c < 4)"
  shows "mat4_rows a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 r c = 0"
proof (rule disjE[OF assms])
  assume "\<not> (r < 4)"
  then have "r \<noteq> 0 \<and> r \<noteq> 1 \<and> r \<noteq> 2 \<and> r \<noteq> 3" by linarith
  then show ?thesis unfolding mat4_rows_def by simp
next
  assume "\<not> (c < 4)"
  then have "c \<noteq> 0 \<and> c \<noteq> 1 \<and> c \<noteq> 2 \<and> c \<noteq> 3" by linarith
  then show ?thesis unfolding mat4_rows_def vec4_at_def by simp
qed

lemma mat4_vec_mul_assoc:
  fixes A B :: mat4_real and v :: "nat \<Rightarrow> real"
  shows "mat4_vec_mul A (mat4_vec_mul B v) = mat4_vec_mul (mat4_mul A B) v"
  by (rule ext) (simp add: mat4_vec_mul_def mat4_mul_def sum4_idx_def algebra_simps)

theorem M_4rails_tomo_rank4_det_and_exact_inverse:
  fixes p :: "nat \<Rightarrow> real"
  shows "det4_laplace M_4rails_tomo = - 8"
    and "mat4_mul M_4rails_tomo inv_M_4rails_tomo = mat4_id"
    and "mat4_mul inv_M_4rails_tomo M_4rails_tomo = mat4_id"
    and "(\<And>i. \<not> (i < 4) \<Longrightarrow> p i = 0)
         \<Longrightarrow> mat4_vec_mul inv_M_4rails_tomo (mat4_vec_mul M_4rails_tomo p) = p"
    and "mat4_vec_mul inv_M_4rails_tomo
           (mat4_vec_mul M_4rails_tomo (vec4_at (31 / 50) (11 / 100) (19 / 100) (2 / 25)))
         = vec4_at (31 / 50) (11 / 100) (19 / 100) (2 / 25)"
proof -
  show "det4_laplace M_4rails_tomo = - 8"
    unfolding det4_laplace_def det3_explicit_def M_4rails_tomo_def mat4_rows_def vec4_at_def
    by simp

  show h_right: "mat4_mul M_4rails_tomo inv_M_4rails_tomo = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mat4_mul M_4rails_tomo inv_M_4rails_tomo r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: M_4rails_tomo_def inv_M_4rails_tomo_def mat4_rows_def
                          mat4_id_def mat4_mul_def sum4_idx_def vec4_at_def)
    next
      case False
      have h_disj: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have h_not_cond: "\<not> (r < 4 \<and> c < 4 \<and> r = c)" using False by blast
      have h_id0: "mat4_id r c = 0"
        unfolding mat4_id_def by (rule if_not_P[OF h_not_cond])
      have h_mul0: "mat4_mul M_4rails_tomo inv_M_4rails_tomo r c = 0"
      proof (rule disjE[OF h_disj])
        assume hr_out: "\<not> (r < 4)"
        have h_r0: "\<And>k. M_4rails_tomo r k = 0"
          unfolding M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI1[OF hr_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h_r0 by simp
      next
        assume hc_out: "\<not> (c < 4)"
        have h_c0: "\<And>k. inv_M_4rails_tomo k c = 0"
          unfolding inv_M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI2[OF hc_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h_c0 by simp
      qed
      show ?thesis unfolding h_mul0 h_id0 ..
    qed
  qed

  show h_left: "mat4_mul inv_M_4rails_tomo M_4rails_tomo = mat4_id"
  proof (rule ext, rule ext)
    fix r c :: nat
    show "mat4_mul inv_M_4rails_tomo M_4rails_tomo r c = mat4_id r c"
    proof (cases "r < 4 \<and> c < 4")
      case True
      have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
      have hc: "c = 0 \<or> c = 1 \<or> c = 2 \<or> c = 3" using True by linarith
      show ?thesis
        using hr hc
        by (elim disjE)
           (simp_all add: M_4rails_tomo_def inv_M_4rails_tomo_def mat4_rows_def
                          mat4_id_def mat4_mul_def sum4_idx_def vec4_at_def)
    next
      case False
      have h_disj: "\<not> (r < 4) \<or> \<not> (c < 4)" using False by blast
      have h_not_cond: "\<not> (r < 4 \<and> c < 4 \<and> r = c)" using False by blast
      have h_id0: "mat4_id r c = 0"
        unfolding mat4_id_def by (rule if_not_P[OF h_not_cond])
      have h_mul0: "mat4_mul inv_M_4rails_tomo M_4rails_tomo r c = 0"
      proof (rule disjE[OF h_disj])
        assume hr_out: "\<not> (r < 4)"
        have h_r0: "\<And>k. inv_M_4rails_tomo r k = 0"
          unfolding inv_M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI1[OF hr_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h_r0 by simp
      next
        assume hc_out: "\<not> (c < 4)"
        have h_c0: "\<And>k. M_4rails_tomo k c = 0"
          unfolding M_4rails_tomo_def by (rule mat4_rows_outside_zero[OF disjI2[OF hc_out]])
        show ?thesis unfolding mat4_mul_def sum4_idx_def h_c0 by simp
      qed
      show ?thesis unfolding h_mul0 h_id0 ..
    qed
  qed

  have h_vec_inv:
    "\<And>v. (\<And>i. \<not> (i < 4) \<Longrightarrow> v i = 0)
      \<Longrightarrow> mat4_vec_mul inv_M_4rails_tomo (mat4_vec_mul M_4rails_tomo v) = v"
  proof -
    fix v :: "nat \<Rightarrow> real"
    assume hv_out: "\<And>i. \<not> (i < 4) \<Longrightarrow> v i = 0"
    have "mat4_vec_mul inv_M_4rails_tomo (mat4_vec_mul M_4rails_tomo v)
          = mat4_vec_mul mat4_id v"
      unfolding mat4_vec_mul_assoc h_left ..
    also have "... = v"
    proof (rule ext)
      fix r :: nat
      show "mat4_vec_mul mat4_id v r = v r"
      proof (cases "r < 4")
        case True
        have hr: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using True by linarith
        show ?thesis
          using hr by (elim disjE) (simp_all add: mat4_vec_mul_def mat4_id_def sum4_idx_def)
      next
        case False
        have h_id_r0: "\<And>k. mat4_id r k = 0"
        proof -
          fix k :: nat
          have h_nc: "\<not> (r < 4 \<and> k < 4 \<and> r = k)" using False by blast
          show "mat4_id r k = 0"
            unfolding mat4_id_def by (rule if_not_P[OF h_nc])
        qed
        have h_lhs: "mat4_vec_mul mat4_id v r = 0"
          unfolding mat4_vec_mul_def sum4_idx_def h_id_r0 by simp
        have h_rhs: "v r = 0"
          by (rule hv_out[OF False])
        show ?thesis unfolding h_lhs h_rhs ..
      qed
    qed
    finally show "mat4_vec_mul inv_M_4rails_tomo (mat4_vec_mul M_4rails_tomo v) = v" .
  qed

  show "(\<And>i. \<not> (i < 4) \<Longrightarrow> p i = 0)
        \<Longrightarrow> mat4_vec_mul inv_M_4rails_tomo (mat4_vec_mul M_4rails_tomo p) = p"
    by (rule h_vec_inv)

  have h_step2_out: "\<And>i. \<not> (i < 4) \<Longrightarrow> vec4_at (31 / 50) (11 / 100) (19 / 100) (2 / 25) i = 0"
  proof -
    fix i :: nat
    assume "\<not> (i < 4)"
    then have "i \<noteq> 0 \<and> i \<noteq> 1 \<and> i \<noteq> 2 \<and> i \<noteq> 3" by linarith
    then show "vec4_at (31 / 50) (11 / 100) (19 / 100) (2 / 25) i = 0"
      unfolding vec4_at_def by simp
  qed
  show "mat4_vec_mul inv_M_4rails_tomo
          (mat4_vec_mul M_4rails_tomo (vec4_at (31 / 50) (11 / 100) (19 / 100) (2 / 25)))
        = vec4_at (31 / 50) (11 / 100) (19 / 100) (2 / 25)"
    by (rule h_vec_inv[OF h_step2_out])
qed

(* --- 4. Baustein 2B: Quarz-Spot-Stokes/Anti-Stokes & Schiene-4-Normierung --- *)

definition quartz_raman_mode_mev :: real where
  "quartz_raman_mode_mev = 5753 / 100"

definition phonon_bose_occ :: "real \<Rightarrow> real \<Rightarrow> real" where
  "phonon_bose_occ dE_mev kb_t_mev = 1 / (exp (dE_mev / kb_t_mev) - 1)"

theorem quartz_spot_stokes_antistokes_driftfree_recovery:
  fixes dE_mev kb_mev_K t_spot_K g_drift k_as k_s :: real
  assumes hdE: "0 < dE_mev"
    and hkb: "0 < kb_mev_K"
    and hT: "0 < t_spot_K"
    and hg: "0 < g_drift"
    and hkas: "0 < k_as"
    and hks: "0 < k_s"
  defines "kb_t \<equiv> kb_mev_K * t_spot_K"
    and "n_b \<equiv> phonon_bose_occ dE_mev (kb_mev_K * t_spot_K)"
    and "raw_as \<equiv> g_drift * k_as * phonon_bose_occ dE_mev (kb_mev_K * t_spot_K)"
    and "raw_s \<equiv> g_drift * k_s * (phonon_bose_occ dE_mev (kb_mev_K * t_spot_K) + 1)"
  shows "0 < n_b"
    and "n_b + 1 = exp (dE_mev / kb_t) * n_b"
    and "oes_boltzmann_Te dE_mev
           (pass1_i_red_true (1 / raw_as) k_as raw_as k_as)
           (pass1_i_red_true (1 / raw_as) k_as raw_s k_s) / kb_mev_K
         = t_spot_K"
proof -
  have hkbt_pos: "0 < kb_t"
    unfolding kb_t_def by (rule mult_pos_pos[OF hkb hT])
  have hkbt_neq: "kb_t \<noteq> 0" using hkbt_pos by linarith
  have hkb_neq: "kb_mev_K \<noteq> 0" using hkb by linarith

  let ?x = "dE_mev / kb_t"
  have hx_pos: "0 < ?x"
    by (rule divide_pos_pos[OF hdE hkbt_pos])
  have hx_neq: "?x \<noteq> 0" using hx_pos by linarith
  have hexp_gt1: "1 < exp ?x"
    using hx_pos by simp
  have h_den_pos: "0 < exp ?x - 1"
    using hexp_gt1 by linarith
  have h_den_neq: "exp ?x - 1 \<noteq> 0"
    using h_den_pos by linarith
  have h1_pos: "(0 :: real) < 1" by simp

  show hn_pos: "0 < n_b"
    unfolding n_b_def kb_t_def[symmetric] phonon_bose_occ_def
    by (rule divide_pos_pos[OF h1_pos h_den_pos])

  have "n_b * (exp ?x - 1) = (1 / (exp ?x - 1)) * (exp ?x - 1)"
    unfolding n_b_def kb_t_def[symmetric] phonon_bose_occ_def ..
  also have "... = (1 * (exp ?x - 1)) / (exp ?x - 1)"
    by (rule times_divide_eq_left)
  also have "... = 1"
    by (rule nonzero_mult_div_cancel_right[OF h_den_neq])
  finally have h_nb_mul: "n_b * (exp ?x - 1) = 1" .

  have "n_b * (exp ?x - 1) = exp ?x * n_b - n_b"
    by (simp add: right_diff_distrib mult.commute)
  then show h_bose_id: "n_b + 1 = exp ?x * n_b"
    using h_nb_mul by linarith

  have hkas_neq: "k_as \<noteq> 0" using hkas by linarith
  have hks_neq: "k_s \<noteq> 0" using hks by linarith
  have hgn_pos: "0 < g_drift * n_b"
    by (rule mult_pos_pos[OF hg hn_pos])
  have hgn_neq: "g_drift * n_b \<noteq> 0"
    using hgn_pos by linarith

  have h_ras_div: "raw_as / k_as = g_drift * n_b"
  proof -
    have "raw_as / k_as = ((g_drift * n_b) * k_as) / k_as"
      unfolding raw_as_def n_b_def[symmetric]
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = g_drift * n_b"
      by (rule nonzero_mult_div_cancel_right[OF hkas_neq])
    finally show ?thesis .
  qed
  have h_rs_div: "raw_s / k_s = exp ?x * (g_drift * n_b)"
  proof -
    have "raw_s / k_s = ((g_drift * (n_b + 1)) * k_s) / k_s"
      unfolding raw_s_def n_b_def[symmetric]
      by (simp only: mult.assoc mult.commute mult.left_commute)
    also have "... = g_drift * (n_b + 1)"
      by (rule nonzero_mult_div_cancel_right[OF hks_neq])
    also have "... = exp ?x * (g_drift * n_b)"
      unfolding h_bose_id by (simp only: mult.assoc mult.commute mult.left_commute)
    finally show ?thesis .
  qed

  have hq1_pos: "0 < raw_as / k_as"
    unfolding h_ras_div by (rule hgn_pos)
  have h_ratio: "(raw_s / k_s) / (raw_as / k_as) = exp ((dE_mev - 0) / kb_t)"
  proof -
    have "(raw_s / k_s) / (raw_as / k_as) = (exp ?x * (g_drift * n_b)) / (g_drift * n_b)"
      unfolding h_rs_div h_ras_div ..
    also have "... = exp ?x"
      by (rule nonzero_mult_div_cancel_right[OF hgn_neq])
    also have "... = exp ((dE_mev - 0) / kb_t)"
      by simp
    finally show ?thesis .
  qed

  have h_ias: "pass1_i_red_true (1 / raw_as) k_as raw_as k_as = 1"
    by (rule millikan_calibrated_peak_recovery(2)[OF h1_pos hq1_pos hkas hks h_ratio])
  have h_is_raw: "pass1_i_red_true (1 / raw_as) k_as raw_s k_s = 1 * exp ((dE_mev - 0) / kb_t)"
    by (rule millikan_calibrated_peak_recovery(3)[OF h1_pos hq1_pos hkas hks h_ratio])
  have h_is: "pass1_i_red_true (1 / raw_as) k_as raw_s k_s = exp ?x"
    using h_is_raw by simp

  have "?x * kb_t = (dE_mev * kb_t) / kb_t"
    by (rule times_divide_eq_left)
  also have "... = dE_mev"
    by (rule nonzero_mult_div_cancel_right[OF hkbt_neq])
  finally have h_x_kbt: "?x * kb_t = dE_mev" .

  have "(kb_t * ?x) / ?x = kb_t"
    by (rule nonzero_mult_div_cancel_right[OF hx_neq])
  then have h_dE_div_x: "dE_mev / ?x = kb_t"
    unfolding mult.commute[of kb_t ?x] h_x_kbt .

  have h_exp_div1: "exp ?x / 1 = exp ?x" by simp
  have h_ln_exp_x: "ln (exp ?x) = ?x" by simp
  have h_oes_kbt:
    "oes_boltzmann_Te dE_mev
       (pass1_i_red_true (1 / raw_as) k_as raw_as k_as)
       (pass1_i_red_true (1 / raw_as) k_as raw_s k_s) = kb_t"
    unfolding h_ias h_is oes_boltzmann_Te_def h_exp_div1 h_ln_exp_x
    by (rule h_dE_div_x)

  have "kb_t / kb_mev_K = (t_spot_K * kb_mev_K) / kb_mev_K"
    unfolding kb_t_def mult.commute[of kb_mev_K t_spot_K] ..
  also have "... = t_spot_K"
    by (rule nonzero_mult_div_cancel_right[OF hkb_neq])
  finally have h_kbt_div: "kb_t / kb_mev_K = t_spot_K" .

  show "oes_boltzmann_Te dE_mev
          (pass1_i_red_true (1 / raw_as) k_as raw_as k_as)
          (pass1_i_red_true (1 / raw_as) k_as raw_s k_s) / kb_mev_K
        = t_spot_K"
    unfolding h_oes_kbt by (rule h_kbt_div)
qed

definition rail4_collapse_safe :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "rail4_collapse_safe guard_ratio u_hel_ref s4_raw =
     (guard_ratio * u_hel_ref \<le> abs s4_raw)"

definition millikan_g_cal_guarded :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "millikan_g_cal_guarded guard_min i1_target raw_1 =
     (if abs raw_1 < guard_min then 0 else i1_target / raw_1)"

theorem four_rail_simultaneous_sum_and_diff_driftfree_normalization:
  fixes guard_min u_hel_ref gamma_env spec_w s1_ideal s2_ideal s3_ideal :: real
  assumes hu_pos: "0 < u_hel_ref"
    and hgam_pos: "0 < gamma_env"
    and hspec_pos: "0 < spec_w"
    and hguard_ok: "guard_min \<le> gamma_env * spec_w * u_hel_ref"
  defines "s1_raw \<equiv> (gamma_env * spec_w * u_hel_ref) * s1_ideal"
    and "s2_raw \<equiv> (gamma_env * spec_w * u_hel_ref) * s2_ideal"
    and "s3_raw \<equiv> (gamma_env * spec_w * u_hel_ref) * s3_ideal"
    and "s4_raw \<equiv> (gamma_env * spec_w * u_hel_ref) * 1"
    and "g_cal \<equiv> millikan_g_cal_guarded guard_min u_hel_ref
                    (abs ((gamma_env * spec_w * u_hel_ref) * 1))"
  shows "0 < g_cal"
    and "pass1_i_red_true g_cal 1 s1_raw 1 / u_hel_ref = s1_ideal"
    and "pass1_i_red_true g_cal 1 s2_raw 1 / u_hel_ref = s2_ideal"
    and "pass1_i_red_true g_cal 1 s3_raw 1 / u_hel_ref = s3_ideal"
    and "pass1_i_red_true g_cal 1 (abs s4_raw) 1 / u_hel_ref = 1"
    and "(pass1_i_red_true g_cal 1 s1_raw 1 / u_hel_ref)
         + (pass1_i_red_true g_cal 1 s2_raw 1 / u_hel_ref) = s1_ideal + s2_ideal"
    and "(pass1_i_red_true g_cal 1 s1_raw 1 / u_hel_ref)
         - (pass1_i_red_true g_cal 1 s2_raw 1 / u_hel_ref) = s1_ideal - s2_ideal"
proof -
  let ?G = "gamma_env * spec_w * u_hel_ref"
  have hgs_pos: "0 < gamma_env * spec_w"
    by (rule mult_pos_pos[OF hgam_pos hspec_pos])
  have hG_pos: "0 < ?G"
    by (rule mult_pos_pos[OF hgs_pos hu_pos])
  have hG_neq: "?G \<noteq> 0" using hG_pos by linarith
  have hu_neq: "u_hel_ref \<noteq> 0" using hu_pos by linarith
  have hG_abs: "abs ?G = ?G" using hG_pos by linarith

  have hg_s4: "g_cal = millikan_g_cal_guarded guard_min u_hel_ref (abs s4_raw)"
    unfolding g_cal_def s4_raw_def ..
  have hs4_abs: "abs s4_raw = ?G"
    unfolding s4_raw_def using hG_pos by linarith
  have h_not_lt: "\<not> (?G < guard_min)"
    using hguard_ok by linarith
  have hg_eq: "g_cal = u_hel_ref / ?G"
    unfolding hg_s4 hs4_abs millikan_g_cal_guarded_def hG_abs
    by (rule if_not_P[OF h_not_lt])

  show "0 < g_cal"
    unfolding hg_eq by (rule divide_pos_pos[OF hu_pos hG_pos])

  have h_norm_any: "\<And>x :: real. pass1_i_red_true g_cal 1 (?G * x) 1 / u_hel_ref = x"
  proof -
    fix x :: real
    have "(u_hel_ref / ?G) * ?G = (u_hel_ref * ?G) / ?G"
      by (rule times_divide_eq_left)
    also have "... = u_hel_ref"
      by (rule nonzero_mult_div_cancel_right[OF hG_neq])
    finally have h_gG: "(u_hel_ref / ?G) * ?G = u_hel_ref" .

    have "pass1_i_red_true g_cal 1 (?G * x) 1 = ((u_hel_ref / ?G) * ?G) * x"
      unfolding pass1_i_red_true_def hg_eq by (simp add: mult.assoc)
    also have "... = x * u_hel_ref"
      unfolding h_gG by (rule mult.commute)
    finally have h_p1: "pass1_i_red_true g_cal 1 (?G * x) 1 = x * u_hel_ref" .
    show "pass1_i_red_true g_cal 1 (?G * x) 1 / u_hel_ref = x"
      unfolding h_p1 by (rule nonzero_mult_div_cancel_right[OF hu_neq])
  qed

  show h1: "pass1_i_red_true g_cal 1 s1_raw 1 / u_hel_ref = s1_ideal"
    unfolding s1_raw_def by (rule h_norm_any)
  show h2: "pass1_i_red_true g_cal 1 s2_raw 1 / u_hel_ref = s2_ideal"
    unfolding s2_raw_def by (rule h_norm_any)
  show h3: "pass1_i_red_true g_cal 1 s3_raw 1 / u_hel_ref = s3_ideal"
    unfolding s3_raw_def by (rule h_norm_any)
  have hs4_one: "abs s4_raw = ?G * 1"
    unfolding hs4_abs by simp
  show "pass1_i_red_true g_cal 1 (abs s4_raw) 1 / u_hel_ref = 1"
    unfolding hs4_one by (rule h_norm_any)
  show "(pass1_i_red_true g_cal 1 s1_raw 1 / u_hel_ref)
        + (pass1_i_red_true g_cal 1 s2_raw 1 / u_hel_ref) = s1_ideal + s2_ideal"
    unfolding h1 h2 ..
  show "(pass1_i_red_true g_cal 1 s1_raw 1 / u_hel_ref)
        - (pass1_i_red_true g_cal 1 s2_raw 1 / u_hel_ref) = s1_ideal - s2_ideal"
    unfolding h1 h2 ..
qed

lemma multidomain_1p5nm_labyrinth_collapse_blocked:
  fixes u_hel_ref :: real
  assumes hu_pos: "0 < u_hel_ref"
  shows "\<not> rail4_collapse_safe (3 / 20) u_hel_ref ((3 / 100) * u_hel_ref)"
    and "millikan_g_cal_guarded ((3 / 20) * u_hel_ref) u_hel_ref ((3 / 100) * u_hel_ref) = 0"
proof -
  have h_rat: "(3 / 100 :: real) < 3 / 20" by simp
  have h_lt: "(3 / 100) * u_hel_ref < (3 / 20) * u_hel_ref"
    by (rule mult_strict_right_mono[OF h_rat hu_pos])
  have h_pos: "0 < (3 / 100) * u_hel_ref"
    using hu_pos by linarith
  have h_abs: "abs ((3 / 100) * u_hel_ref) = (3 / 100) * u_hel_ref"
    using h_pos by linarith
  show "\<not> rail4_collapse_safe (3 / 20) u_hel_ref ((3 / 100) * u_hel_ref)"
    unfolding rail4_collapse_safe_def h_abs using h_lt by linarith
  have h_cond: "abs ((3 / 100) * u_hel_ref) < (3 / 20) * u_hel_ref"
    unfolding h_abs by (rule h_lt)
  show "millikan_g_cal_guarded ((3 / 20) * u_hel_ref) u_hel_ref ((3 / 100) * u_hel_ref) = 0"
    unfolding millikan_g_cal_guarded_def by (rule if_P[OF h_cond])
qed

end
