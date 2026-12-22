theory Werte_Uebergabe_Talbot_Sheath
  imports Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   SCHICHT 2 (SUBSLOT TALBOT_SHEATH): MAGNETO-SHEATH, TALBOT-SKALENBRUECKE,
   50T/100T-FELDENVELOPE, AKUSTIK-GESCHWINDIGKEIT & DYSON-POLSCHUTZ
   Reines 7-Bit-ASCII fuer Session Toolbar_Tests (ohne Eingriff in Session 1).
   ========================================================================= *)

(* --- 1. Elementare Quadrat- und Wurzel-Hilfssaetze in Complex_Main --- *)

lemma abs_le_sq_mono_ts:
  fixes x m :: real
  assumes hm: "abs x \<le> m"
  shows "x ^ 2 \<le> m ^ 2"
proof -
  have hx_nn: "0 \<le> abs x" by simp
  have hm_nn: "0 \<le> m" using hx_nn hm by linarith
  have h_mul: "abs x * abs x \<le> m * m"
    by (rule mult_mono[OF hm hm hm_nn hx_nn])
  have h_abs_sq: "(abs x) ^ 2 = x ^ 2"
    by (cases "0 \<le> x") (simp_all add: power2_eq_square)
  show ?thesis
    using h_mul unfolding power2_eq_square[symmetric] h_abs_sq .
qed

lemma strict_sq_mono_nonneg_ts:
  fixes u v :: real
  assumes hu: "0 \<le> u"
    and huv: "u < v"
  shows "u ^ 2 < v ^ 2"
proof -
  have huv_le: "u \<le> v" using huv by linarith
  have hv_pos: "0 < v" using hu huv by linarith
  have s1: "u * u \<le> v * u"
    by (rule mult_right_mono[OF huv_le hu])
  have s2: "v * u < v * v"
    by (rule mult_strict_left_mono[OF huv hv_pos])
  have s_lt: "u * u < v * v"
    by (rule le_less_trans[OF s1 s2])
  show ?thesis
    using s_lt unfolding power2_eq_square[symmetric] .
qed

lemma sqrt_le_of_sq_le_ts:
  fixes x m :: real
  assumes hx: "0 \<le> x"
    and hm: "0 \<le> m"
    and hsq: "x \<le> m ^ 2"
  shows "sqrt x \<le> m"
proof (rule ccontr)
  assume "\<not> sqrt x \<le> m"
  hence h_lt: "m < sqrt x" by linarith
  have h_lt_sq: "m ^ 2 < (sqrt x) ^ 2"
    by (rule strict_sq_mono_nonneg_ts[OF hm h_lt])
  have h_eq_sq: "(sqrt x) ^ 2 = x"
    using hx by simp
  show False
    using h_lt_sq h_eq_sq hsq by linarith
qed

lemma le_sqrt_of_sq_le_ts:
  fixes a y :: real
  assumes ha: "0 \<le> a"
    and hsq: "a ^ 2 \<le> y"
  shows "a \<le> sqrt y"
proof (rule ccontr)
  assume "\<not> a \<le> sqrt y"
  hence h_lt: "sqrt y < a" by linarith
  have ha2_nn: "0 \<le> a ^ 2" by simp
  have hy_nn: "0 \<le> y" using ha2_nn hsq by linarith
  have hsy_nn: "0 \<le> sqrt y" using hy_nn by simp
  have h_lt_sq: "(sqrt y) ^ 2 < a ^ 2"
    by (rule strict_sq_mono_nonneg_ts[OF hsy_nn h_lt])
  have h_eq_sq: "(sqrt y) ^ 2 = y"
    using hy_nn by simp
  show False
    using h_lt_sq h_eq_sq hsq by linarith
qed

lemma sqrt_mono_ts:
  fixes x y :: real
  assumes hx: "0 \<le> x"
    and hxy: "x \<le> y"
  shows "sqrt x \<le> sqrt y"
proof -
  have hsx_nn: "0 \<le> sqrt x" using hx by simp
  have hsx_sq: "(sqrt x) ^ 2 = x" using hx by simp
  have hsq_le: "(sqrt x) ^ 2 \<le> y" unfolding hsx_sq by (rule hxy)
  show ?thesis
    by (rule le_sqrt_of_sq_le_ts[OF hsx_nn hsq_le])
qed

(* --- 2. Duale Phonon-Skala (50-T-Klemmung & Akustik-Impedanzpfad) --- *)

definition b_phonon_clamped :: "real \<Rightarrow> real" where
  "b_phonon_clamped B_raw = min 50 (max 0 B_raw)"

definition acoustic_particle_vel :: "real \<Rightarrow> real \<Rightarrow> real" where
  "acoustic_particle_vel p_drive Z_sub = p_drive / Z_sub"

definition phonon_B_raw :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc theta =
     pref_ion * (gamma_m * rho_s * abs v_osc * l_ph) * abs (sin (2 * theta))"

lemma b_phonon_clamped_props:
  fixes B_raw B1 B2 :: real
  shows "0 \<le> b_phonon_clamped B_raw"
    and "b_phonon_clamped B_raw \<le> 50"
    and "\<lbrakk>0 \<le> B_raw; B_raw \<le> 50\<rbrakk> \<Longrightarrow> b_phonon_clamped B_raw = B_raw"
    and "B1 \<le> B2 \<Longrightarrow> b_phonon_clamped B1 \<le> b_phonon_clamped B2"
proof -
  show "0 \<le> b_phonon_clamped B_raw"
    by (cases "0 \<le> B_raw"; cases "B_raw \<le> 50")
       (simp_all add: b_phonon_clamped_def min_def max_def)
  show "b_phonon_clamped B_raw \<le> 50"
    by (cases "0 \<le> B_raw"; cases "B_raw \<le> 50")
       (simp_all add: b_phonon_clamped_def min_def max_def)
  show "\<lbrakk>0 \<le> B_raw; B_raw \<le> 50\<rbrakk> \<Longrightarrow> b_phonon_clamped B_raw = B_raw"
  proof -
    assume h0: "0 \<le> B_raw" and h50: "B_raw \<le> 50"
    show "b_phonon_clamped B_raw = B_raw"
      using h0 h50 by (simp add: b_phonon_clamped_def min_def max_def)
  qed
  show "B1 \<le> B2 \<Longrightarrow> b_phonon_clamped B1 \<le> b_phonon_clamped B2"
  proof -
    assume h12: "B1 \<le> B2"
    show "b_phonon_clamped B1 \<le> b_phonon_clamped B2"
      using h12
      by (cases "0 \<le> B1"; cases "B1 \<le> 50"; cases "0 \<le> B2"; cases "B2 \<le> 50")
         (simp_all add: b_phonon_clamped_def min_def max_def, (linarith+)?)
  qed
qed

lemma phonon_B_raw_sym_and_nonneg:
  fixes pref_ion gamma_m rho_s l_ph v_osc theta :: real
  assumes hp: "0 \<le> pref_ion"
    and hg: "0 \<le> gamma_m"
    and hr: "0 \<le> rho_s"
    and hl: "0 \<le> l_ph"
  shows "0 \<le> phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc theta"
    and "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc 0 = 0"
    and "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc (pi / 2) = 0"
    and "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc (pi / 2 - theta)
         = phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc theta"
proof -
  have hv: "0 \<le> abs v_osc" by simp
  have hs: "0 \<le> abs (sin (2 * theta))" by simp
  have m1: "0 \<le> gamma_m * rho_s" by (rule mult_nonneg_nonneg[OF hg hr])
  have m2: "0 \<le> (gamma_m * rho_s) * abs v_osc" by (rule mult_nonneg_nonneg[OF m1 hv])
  have m3: "0 \<le> ((gamma_m * rho_s) * abs v_osc) * l_ph" by (rule mult_nonneg_nonneg[OF m2 hl])
  have m4: "0 \<le> pref_ion * (((gamma_m * rho_s) * abs v_osc) * l_ph)"
    by (rule mult_nonneg_nonneg[OF hp m3])
  show "0 \<le> phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc theta"
    unfolding phonon_B_raw_def
    by (rule mult_nonneg_nonneg[OF m4 hs])
  show "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc 0 = 0"
    unfolding phonon_B_raw_def by simp
  show "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc (pi / 2) = 0"
    unfolding phonon_B_raw_def by simp
  show "phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc (pi / 2 - theta)
        = phonon_B_raw pref_ion gamma_m rho_s l_ph v_osc theta"
    unfolding phonon_B_raw_def alpha_eff_polarisation_sym ..
qed

lemma abs_sin_two_pi_quarter:
  "abs (sin (2 * ((pi :: real) / 4))) = 1"
proof -
  have h_ang: "2 * ((pi :: real) / 4) = pi / 2"
    by (simp add: field_simps)
  show ?thesis
    unfolding h_ang by simp
qed

(* --- 3. Pythagoreische Gesamtfeld-Einhuellende (Plasma + Biermann + Phonon) --- *)

definition b_total_mag :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "b_total_mag b_trans b_phi b_ph = sqrt (b_trans ^ 2 + b_phi ^ 2 + b_ph ^ 2)"

lemma b_total_mag_envelope:
  fixes b_trans b_phi b_ph M_tr M_phi M_ph M_tot :: real
  assumes h_tr: "abs b_trans \<le> M_tr"
    and h_phi: "abs b_phi \<le> M_phi"
    and h_ph: "abs b_ph \<le> M_ph"
    and h_tot_nn: "0 \<le> M_tot"
    and h_pyth: "M_tr ^ 2 + M_phi ^ 2 + M_ph ^ 2 \<le> M_tot ^ 2"
  shows "0 \<le> b_total_mag b_trans b_phi b_ph"
    and "abs b_ph \<le> b_total_mag b_trans b_phi b_ph"
    and "abs b_trans \<le> b_total_mag b_trans b_phi b_ph"
    and "b_total_mag b_trans b_phi b_ph \<le> M_tot"
proof -
  let ?S = "b_trans ^ 2 + b_phi ^ 2 + b_ph ^ 2"
  have h_tr2_nn: "0 \<le> b_trans ^ 2" by simp
  have h_phi2_nn: "0 \<le> b_phi ^ 2" by simp
  have h_ph2_nn: "0 \<le> b_ph ^ 2" by simp
  have h_sum_nn: "0 \<le> ?S"
    using h_tr2_nn h_phi2_nn h_ph2_nn by linarith
  show "0 \<le> b_total_mag b_trans b_phi b_ph"
    unfolding b_total_mag_def using h_sum_nn by simp

  have habs_ph_nn: "0 \<le> abs b_ph" by simp
  have habs_ph_sq: "(abs b_ph) ^ 2 = b_ph ^ 2"
    by (cases "0 \<le> b_ph") (simp_all add: power2_eq_square)
  have h_ph_le_S: "(abs b_ph) ^ 2 \<le> ?S"
    unfolding habs_ph_sq using h_tr2_nn h_phi2_nn by linarith
  show "abs b_ph \<le> b_total_mag b_trans b_phi b_ph"
    unfolding b_total_mag_def
    by (rule le_sqrt_of_sq_le_ts[OF habs_ph_nn h_ph_le_S])

  have habs_tr_nn: "0 \<le> abs b_trans" by simp
  have habs_tr_sq: "(abs b_trans) ^ 2 = b_trans ^ 2"
    by (cases "0 \<le> b_trans") (simp_all add: power2_eq_square)
  have h_tr_le_S: "(abs b_trans) ^ 2 \<le> ?S"
    unfolding habs_tr_sq using h_phi2_nn h_ph2_nn by linarith
  show "abs b_trans \<le> b_total_mag b_trans b_phi b_ph"
    unfolding b_total_mag_def
    by (rule le_sqrt_of_sq_le_ts[OF habs_tr_nn h_tr_le_S])

  have sq_tr: "b_trans ^ 2 \<le> M_tr ^ 2"
    by (rule abs_le_sq_mono_ts[OF h_tr])
  have sq_phi: "b_phi ^ 2 \<le> M_phi ^ 2"
    by (rule abs_le_sq_mono_ts[OF h_phi])
  have sq_ph: "b_ph ^ 2 \<le> M_ph ^ 2"
    by (rule abs_le_sq_mono_ts[OF h_ph])
  have sq_sum: "?S \<le> M_tot ^ 2"
    using sq_tr sq_phi sq_ph h_pyth by linarith
  show "b_total_mag b_trans b_phi b_ph \<le> M_tot"
    unfolding b_total_mag_def
    by (rule sqrt_le_of_sq_le_ts[OF h_sum_nn h_tot_nn sq_sum])
qed

(* --- 4. Hartmann-Pinch, Talbot-Skalenverhaeltnis & Magnetischer Spiegel --- *)

definition talbot_length :: "real \<Rightarrow> real \<Rightarrow> real" where
  "talbot_length pitch lambda_w = (2 * (pitch ^ 2)) / lambda_w"

definition talbot_sheath_ratio :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "talbot_sheath_ratio L_opt d_sheath0 B_tot omega_rot =
     L_opt / pinched_sheath_thickness d_sheath0 B_tot omega_rot"

definition mag_mirror_ion_eV :: "real \<Rightarrow> real \<Rightarrow> real" where
  "mag_mirror_ion_eV E_ion0 B_tot = max 0 (E_ion0 - 3 * B_tot)"

lemma talbot_sheath_gradient_isomorphism:
  fixes L_opt d_sheath0 B_tot omega_rot :: real
  shows "talbot_sheath_ratio L_opt d_sheath0 B_tot omega_rot
         = sheath_temp_gradient L_opt d_sheath0 B_tot omega_rot"
  unfolding talbot_sheath_ratio_def sheath_temp_gradient_def ..

lemma hartmann_pinch_mono_and_bounds:
  fixes L_opt d_sheath0 B_lo B_tot B_hi omega_rot p_floor :: real
  assumes hL: "0 < L_opt"
    and hd0: "0 < d_sheath0"
    and hBlo_nn: "0 \<le> B_lo"
    and hB_lo: "B_lo \<le> abs B_tot"
    and hB_hi: "abs B_tot \<le> B_hi"
    and hp_nn: "0 \<le> p_floor"
    and hp_sq: "p_floor ^ 2 \<le> 1 + (8 * B_lo) ^ 2"
  shows "p_floor \<le> hartmann_pinch_factor B_lo omega_rot"
    and "hartmann_pinch_factor B_lo omega_rot \<le> hartmann_pinch_factor B_tot omega_rot"
    and "hartmann_pinch_factor B_tot omega_rot \<le> hartmann_pinch_factor B_hi omega_rot"
    and "0 < pinched_sheath_thickness d_sheath0 B_tot omega_rot"
    and "pinched_sheath_thickness d_sheath0 B_hi omega_rot
         \<le> pinched_sheath_thickness d_sheath0 B_tot omega_rot"
    and "pinched_sheath_thickness d_sheath0 B_tot omega_rot
         \<le> pinched_sheath_thickness d_sheath0 B_lo omega_rot"
    and "(L_opt / d_sheath0) * p_floor
         \<le> talbot_sheath_ratio L_opt d_sheath0 B_tot omega_rot"
proof -
  let ?p_lo  = "hartmann_pinch_factor B_lo omega_rot"
  let ?p_tot = "hartmann_pinch_factor B_tot omega_rot"
  let ?p_hi  = "hartmann_pinch_factor B_hi omega_rot"
  let ?w_sq  = "(omega_rot / 300) ^ 2"

  have hw_nn: "0 \<le> ?w_sq" by simp
  have h8_sq: "\<And>u :: real. (8 * u) ^ 2 = 64 * (u ^ 2)"
    by (simp add: power2_eq_square)

  have habs_lo: "abs B_lo \<le> abs B_tot"
    using hBlo_nn hB_lo by linarith
  have hsq_lo_abs: "B_lo ^ 2 \<le> (abs B_tot) ^ 2"
    by (rule abs_le_sq_mono_ts[OF habs_lo])
  have habs_tot_sq: "(abs B_tot) ^ 2 = B_tot ^ 2"
    by (cases "0 \<le> B_tot") (simp_all add: power2_eq_square)
  have hsq_lo: "B_lo ^ 2 \<le> B_tot ^ 2"
    using hsq_lo_abs unfolding habs_tot_sq .
  have h64_lo: "(8 * B_lo) ^ 2 \<le> (8 * B_tot) ^ 2"
    unfolding h8_sq using hsq_lo by linarith

  have hsq_hi: "B_tot ^ 2 \<le> B_hi ^ 2"
    by (rule abs_le_sq_mono_ts[OF hB_hi])
  have h64_hi: "(8 * B_tot) ^ 2 \<le> (8 * B_hi) ^ 2"
    unfolding h8_sq using hsq_hi by linarith

  have h8lo_nn: "0 \<le> (8 * B_lo) ^ 2" by simp
  have hrad_lo_nn: "0 \<le> 1 + (8 * B_lo) ^ 2 + ?w_sq"
    using h8lo_nn hw_nn by linarith
  have hp_rad: "p_floor ^ 2 \<le> 1 + (8 * B_lo) ^ 2 + ?w_sq"
    using hp_sq hw_nn by linarith
  show hp_le_lo: "p_floor \<le> ?p_lo"
    unfolding hartmann_pinch_factor_def
    by (rule le_sqrt_of_sq_le_ts[OF hp_nn hp_rad])

  have hrad_lo_tot: "1 + (8 * B_lo) ^ 2 + ?w_sq \<le> 1 + (8 * B_tot) ^ 2 + ?w_sq"
    using h64_lo by linarith
  show h_lo_le_tot: "?p_lo \<le> ?p_tot"
    unfolding hartmann_pinch_factor_def
    by (rule sqrt_mono_ts[OF hrad_lo_nn hrad_lo_tot])

  have hrad_tot_nn: "0 \<le> 1 + (8 * B_tot) ^ 2 + ?w_sq"
    using hrad_lo_nn hrad_lo_tot by linarith
  have hrad_tot_hi: "1 + (8 * B_tot) ^ 2 + ?w_sq \<le> 1 + (8 * B_hi) ^ 2 + ?w_sq"
    using h64_hi by linarith
  show h_tot_le_hi: "?p_tot \<le> ?p_hi"
    unfolding hartmann_pinch_factor_def
    by (rule sqrt_mono_ts[OF hrad_tot_nn hrad_tot_hi])

  have h1_nn: "(0 :: real) \<le> 1" by simp
  have h1_sq_rad: "(1 :: real) ^ 2 \<le> 1 + (8 * B_lo) ^ 2 + ?w_sq"
    using h8lo_nn hw_nn by simp
  have h1_le_plo: "1 \<le> ?p_lo"
    unfolding hartmann_pinch_factor_def
    by (rule le_sqrt_of_sq_le_ts[OF h1_nn h1_sq_rad])
  have hp_lo_pos: "0 < ?p_lo"
    using h1_le_plo by linarith
  have hp_tot_pos: "0 < ?p_tot"
    using hp_lo_pos h_lo_le_tot by linarith
  have hp_hi_pos: "0 < ?p_hi"
    using hp_tot_pos h_tot_le_hi by linarith

  show "0 < pinched_sheath_thickness d_sheath0 B_tot omega_rot"
    unfolding pinched_sheath_thickness_def
    by (rule divide_pos_pos[OF hd0 hp_tot_pos])

  have hd0_nn: "0 \<le> d_sheath0"
    using hd0 by linarith
  have h_inv_le: "\<And>a b :: real. 0 < a \<Longrightarrow> 0 < b \<Longrightarrow> a \<le> b \<Longrightarrow> 1 / b \<le> 1 / a"
    by (simp add: field_simps)

  have h_inv_hi_tot: "1 / ?p_hi \<le> 1 / ?p_tot"
    by (rule h_inv_le[OF hp_tot_pos hp_hi_pos h_tot_le_hi])
  have h_mul_hi_tot: "d_sheath0 * (1 / ?p_hi) \<le> d_sheath0 * (1 / ?p_tot)"
    by (rule mult_left_mono[OF h_inv_hi_tot hd0_nn])
  show "pinched_sheath_thickness d_sheath0 B_hi omega_rot
        \<le> pinched_sheath_thickness d_sheath0 B_tot omega_rot"
    unfolding pinched_sheath_thickness_def
    using h_mul_hi_tot by simp

  have h_inv_tot_lo: "1 / ?p_tot \<le> 1 / ?p_lo"
    by (rule h_inv_le[OF hp_lo_pos hp_tot_pos h_lo_le_tot])
  have h_mul_tot_lo: "d_sheath0 * (1 / ?p_tot) \<le> d_sheath0 * (1 / ?p_lo)"
    by (rule mult_left_mono[OF h_inv_tot_lo hd0_nn])
  show "pinched_sheath_thickness d_sheath0 B_tot omega_rot
        \<le> pinched_sheath_thickness d_sheath0 B_lo omega_rot"
    unfolding pinched_sheath_thickness_def
    using h_mul_tot_lo by simp

  have hp_le_tot: "p_floor \<le> ?p_tot"
    using hp_le_lo h_lo_le_tot by linarith
  have h_base_pos: "0 < L_opt / d_sheath0"
    by (rule divide_pos_pos[OF hL hd0])
  have h_base_nn: "0 \<le> L_opt / d_sheath0"
    using h_base_pos by linarith
  have h_rat_eq:
    "talbot_sheath_ratio L_opt d_sheath0 B_tot omega_rot = (L_opt / d_sheath0) * ?p_tot"
    unfolding talbot_sheath_ratio_def pinched_sheath_thickness_def
    using hd0 hp_tot_pos by (simp add: field_simps)
  have h_scale_le: "(L_opt / d_sheath0) * p_floor \<le> (L_opt / d_sheath0) * ?p_tot"
    by (rule mult_left_mono[OF hp_le_tot h_base_nn])
  show "(L_opt / d_sheath0) * p_floor
        \<le> talbot_sheath_ratio L_opt d_sheath0 B_tot omega_rot"
    unfolding h_rat_eq by (rule h_scale_le)
qed

lemma mag_mirror_sputter_guard:
  fixes E_ion0 B_tot :: real
  shows "0 \<le> mag_mirror_ion_eV E_ion0 B_tot"
    and "0 \<le> B_tot \<Longrightarrow> mag_mirror_ion_eV E_ion0 B_tot \<le> max 0 E_ion0"
    and "E_ion0 \<le> 20 + 3 * B_tot \<Longrightarrow> mag_mirror_ion_eV E_ion0 B_tot \<le> 20"
proof -
  show "0 \<le> mag_mirror_ion_eV E_ion0 B_tot"
    by (cases "0 \<le> E_ion0 - 3 * B_tot") (simp_all add: mag_mirror_ion_eV_def max_def)
  show "0 \<le> B_tot \<Longrightarrow> mag_mirror_ion_eV E_ion0 B_tot \<le> max 0 E_ion0"
  proof -
    assume hB: "0 \<le> B_tot"
    show "mag_mirror_ion_eV E_ion0 B_tot \<le> max 0 E_ion0"
      using hB
      by (cases "0 \<le> E_ion0 - 3 * B_tot"; cases "0 \<le> E_ion0")
         (simp_all add: mag_mirror_ion_eV_def max_def, (linarith+)?)
  qed
  show "E_ion0 \<le> 20 + 3 * B_tot \<Longrightarrow> mag_mirror_ion_eV E_ion0 B_tot \<le> 20"
  proof -
    assume h_sh: "E_ion0 \<le> 20 + 3 * B_tot"
    show "mag_mirror_ion_eV E_ion0 B_tot \<le> 20"
      using h_sh
      by (cases "0 \<le> E_ion0 - 3 * B_tot")
         (simp_all add: mag_mirror_ion_eV_def max_def, (linarith+)?)
  qed
qed

(* --- 5. Zeeman-Band-Guard & Vollachsen-Dyson-Polfreiheit bis B_max --- *)

definition zeeman_from_B :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "zeeman_from_B mu_B B_int B_tot = mu_B * (B_tot + B_int)"

lemma zeeman_envelope_dyson_pole_free:
  fixes E t_hop ed_shift ed_max mu_B B_int B_tot B_max :: real
    and re_part re_lt re_gt W omega mu kT_L kT_R :: real
  assumes ht: "0 < t_hop"
    and hed: "abs ed_shift \<le> ed_max"
    and hmuB: "0 \<le> mu_B"
    and hBint: "0 \<le> B_int"
    and hB0: "0 \<le> B_tot"
    and hBmax: "B_tot \<le> B_max"
    and h_margin: "ed_max + (1 / 2) * (mu_B * (B_max + B_int)) < t_hop"
  defines "dZ \<equiv> zeeman_from_B mu_B B_int B_tot"
    and "Sig_ph_r \<equiv> kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R"
  shows "abs (ed_shift - (1 / 2) * dZ) < t_hop"
    and "0 < (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift dZ)
                      (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2"
proof -
  have hB_sum_nn: "0 \<le> B_tot + B_int"
    using hB0 hBint by linarith
  have hB_sum_le: "B_tot + B_int \<le> B_max + B_int"
    using hBmax by linarith
  have hdZ_nn: "0 \<le> dZ"
    unfolding dZ_def zeeman_from_B_def
    by (rule mult_nonneg_nonneg[OF hmuB hB_sum_nn])
  have hdZ_le: "dZ \<le> mu_B * (B_max + B_int)"
    unfolding dZ_def zeeman_from_B_def
    by (rule mult_left_mono[OF hB_sum_le hmuB])
  have h_half_nn: "(0 :: real) \<le> 1 / 2" by simp
  have h_hdZ_nn: "0 \<le> (1 / 2) * dZ"
    by (rule mult_nonneg_nonneg[OF h_half_nn hdZ_nn])
  have h_hdZ_le: "(1 / 2) * dZ \<le> (1 / 2) * (mu_B * (B_max + B_int))"
    by (rule mult_left_mono[OF hdZ_le h_half_nn])
  show h_nob: "abs (ed_shift - (1 / 2) * dZ) < t_hop"
    using hed h_hdZ_nn h_hdZ_le h_margin by linarith
  show "0 < (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift dZ)
                     (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2"
    unfolding Sig_ph_r_def
    by (rule cpass_dyson_full_axis_abs_G_sq_positive[OF ht h_nob])
qed

(* --- 6. Gekuerztes rationales Uebergabe-Register inkl. phonon_B_raw --- *)

record talbot_sheath_register =
  ts_pitch_m    :: real
  ts_lambda_m   :: real
  ts_d_sheath0  :: real
  ts_b_probe    :: real
  ts_b_ph_ceil  :: real
  ts_b_pl_ceil  :: real
  ts_b_phi_ceil :: real
  ts_b_tot_ceil :: real
  ts_ed_max_mev :: real
  ts_mu_B_mev   :: real
  ts_b_int_t    :: real
  ts_t_hop_mev  :: real
  ts_p_drive_pa :: real
  ts_Z_sub      :: real
  ts_pref_ph    :: real
  ts_gamma_m    :: real
  ts_rho_s      :: real
  ts_vf_eddy    :: real

definition reg_talbot_kobalt_50c :: talbot_sheath_register where
  "reg_talbot_kobalt_50c = \<lparr>
     ts_pitch_m    = 3 / 10,
     ts_lambda_m   = 1 / 10,
     ts_d_sheath0  = 1 / 2000,
     ts_b_probe    = 1 / 2,
     ts_b_ph_ceil  = 50,
     ts_b_pl_ceil  = 100,
     ts_b_phi_ceil = 1,
     ts_b_tot_ceil = 112,
     ts_ed_max_mev = 350,
     ts_mu_B_mev   = 289419 / 5000000,
     ts_b_int_t    = 7 / 1000,
     ts_t_hop_mev  = 23023 / 25,
     ts_p_drive_pa = 1000,
     ts_Z_sub      = 42008000,
     ts_pref_ph    = 20188 / 88077,
     ts_gamma_m    = 3 / 20,
     ts_rho_s      = 8900,
     ts_vf_eddy    = 8517 / 20 \<rparr>"

definition b_ph_raw_eddy_kobalt_50c :: real where
  "b_ph_raw_eddy_kobalt_50c =
     phonon_B_raw (ts_pref_ph reg_talbot_kobalt_50c)
       (ts_gamma_m reg_talbot_kobalt_50c)
       (ts_rho_s reg_talbot_kobalt_50c)
       (ts_lambda_m reg_talbot_kobalt_50c)
       (ts_vf_eddy reg_talbot_kobalt_50c) (pi / 4)"

definition b_ph_raw_akust_kobalt_50c :: real where
  "b_ph_raw_akust_kobalt_50c =
     phonon_B_raw (ts_pref_ph reg_talbot_kobalt_50c)
       (ts_gamma_m reg_talbot_kobalt_50c)
       (ts_rho_s reg_talbot_kobalt_50c)
       (ts_lambda_m reg_talbot_kobalt_50c)
       (acoustic_particle_vel (ts_p_drive_pa reg_talbot_kobalt_50c)
          (ts_Z_sub reg_talbot_kobalt_50c)) (pi / 4)"

lemma talbot_kobalt_50c_phonon_raw_guards:
  shows "13000 < b_ph_raw_eddy_kobalt_50c"
    and "b_phonon_clamped b_ph_raw_eddy_kobalt_50c = 50"
    and "0 < b_ph_raw_akust_kobalt_50c"
    and "b_ph_raw_akust_kobalt_50c < 1 / 1000"
    and "b_phonon_clamped b_ph_raw_akust_kobalt_50c = b_ph_raw_akust_kobalt_50c"
proof -
  show h_eddy_gt: "13000 < b_ph_raw_eddy_kobalt_50c"
    unfolding b_ph_raw_eddy_kobalt_50c_def reg_talbot_kobalt_50c_def
              phonon_B_raw_def abs_sin_two_pi_quarter
    by simp
  show "b_phonon_clamped b_ph_raw_eddy_kobalt_50c = 50"
    unfolding b_phonon_clamped_def
    using h_eddy_gt by (simp add: min_def max_def)
  show h_ak_pos: "0 < b_ph_raw_akust_kobalt_50c"
    unfolding b_ph_raw_akust_kobalt_50c_def reg_talbot_kobalt_50c_def
              acoustic_particle_vel_def phonon_B_raw_def abs_sin_two_pi_quarter
    by simp
  show h_ak_lt: "b_ph_raw_akust_kobalt_50c < 1 / 1000"
    unfolding b_ph_raw_akust_kobalt_50c_def reg_talbot_kobalt_50c_def
              acoustic_particle_vel_def phonon_B_raw_def abs_sin_two_pi_quarter
    by simp
  have h_ak_nn: "0 \<le> b_ph_raw_akust_kobalt_50c"
    using h_ak_pos by linarith
  have h_ak_le50: "b_ph_raw_akust_kobalt_50c \<le> 50"
    using h_ak_lt by linarith
  show "b_phonon_clamped b_ph_raw_akust_kobalt_50c = b_ph_raw_akust_kobalt_50c"
    by (rule b_phonon_clamped_props(3)[OF h_ak_nn h_ak_le50])
qed

end
