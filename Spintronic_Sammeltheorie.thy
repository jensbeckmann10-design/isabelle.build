theory Spintronic_Sammeltheorie
  imports
    Optik_Drift_LP_Cert
    Encoder_Helix_LP_Cert
    Chiral_Magneto_CPASS
begin

text \<open>
  VERIFIKATIONS-VERTRAG & MODUL-ZUORDNUNG (BASIS-FREEZE):
  1. Formal in Complex_Main bewiesen (1. Born & Port-Ebene):
     - 4-Punkt-Farkas-Dualitaet (Optik_Drift_LP_Cert / Baustein 4A)
     - Pauli-Bose-Kausalitaet Im(Sigma^r) < 0 ohne Clipping & Dyson-Positivitaet 0 < |G^r|^2 (Baustein 2B)
     - Kadanoff-Baym-Stromerhaltung J_ph = J_s, KMS-Gleichgewicht & Kapitza-Schmelzschutz (Baustein 1-3)
     - Black-Phosphorus Kryo-Phononenzweig kappa_ph_bp, Gorter-Casimir & Langevin-Port U_cpass (Block 4-5D)
  2. Bewusst an das numerische Python-Orakel (Spinmodul.py / Spintronic.py) delegiert:
     - Nichtlineare 40-Schritt-SCBA-Mehrphonon-Iteration (mix = 0.4, fixed_point_diff, scba_clip_res)
     - 401/201-Punkte-Gitterfaltung (_faltung_shift) & Trapez-Quadratur (conservation_res)
     - Wide-Band-Annahme Re(Sigma_R^r) = 0 sowie 1D-auf-3D-Kanalflaeche (geom_faktor * d_atomic^2)
  3. Vorgemerkte Ausbaustufen nach gruenem Basis-Freeze:
     - Bayes-PDV-Zeitbereichsanalyse (Block 5A / berechne_hht_analyse)
     - 3D-Vortex-Hologramm-Superposition + Ponderomotivkraft in Zone 1 (Kreis 3)
     - Vier-Magnonen-Streuung in lambda_sd_eff gekoppelt an K_eff / m_z_projektion
  4. Koeffizientenfreier Culcer-Tensor-Rahmen & Quanten-Barrieren-Erweiterung (5E & 5F):
     - Kein Einbau unkalibrierter Volumentensoren (beta_1..6, P_1..6); exakte Zwei-Kanal-Projektion
       auf Damping-like SMR-Halbachse (-c1) und Field-like Selbstenergie-Streuphase (c2) in 5E,
       abgesichert durch das vorgeschaltete Python-CI-Gate (Tensor_Rahmen_Check.py)
     - Strikte Monotonie der WKB-Substratisolation ueber d_ci (mit hbar) und der Fuchs-Sondheimer-
       bzw. Tinkham-Quantenleitwert-Schirmung (G_0 = 2*e^2/h) ueber d_film in Abschnitt 5F
\<close>

(* 1. Regel-Register (named_theorems) fuer kompakte Beweise *)
named_theorems lp_cert_defs    "Generierte rationale LP-Zertifikatswerte"
named_theorems enc_cert_defs   "Generierte rationale Heydemann-Encoder-LP-Zertifikatswerte"
named_theorems spintronic_defs "Physikalische Kerndefinitionen (NEGF, Hartmann, Kapitza)"

lemmas [lp_cert_defs]  = c0_opt_def c1_opt_def c2_opt_def eps_opt_def
lemmas [enc_cert_defs] = c0_enc_def c1_enc_def c2_enc_def c3_enc_def c4_enc_def eps_enc_def

declare c0_enc_def[enc_cert_defs] c1_enc_def[enc_cert_defs]
        c2_enc_def[enc_cert_defs] c3_enc_def[enc_cert_defs]
        c4_enc_def[enc_cert_defs] eps_enc_def[enc_cert_defs]

declare kb_sigma_retarded_def kb_J_eff_def kb_J_s_spec_def kb_J_ph_spec_def
        fermi_dirac_def bose_einstein_def cpass_collision_kernel_def
        hartmann_pinch_factor_def magneto_chiral_weight_def
        kapitza_active_zone_def kapitza_divider_def kapitza_T_R_def [spintronic_defs]

(* 2. Daten-Register (record) analog zu LPAbgleichResult in Python *)
record lp_kalib_register =
  reg_c0  :: real
  reg_c1  :: real
  reg_c2  :: real
  reg_eps :: real

definition aktives_lp_register :: lp_kalib_register where
  "aktives_lp_register = \<lparr>
     reg_c0  = c0_opt,
     reg_c1  = c1_opt,
     reg_c2  = c2_opt,
     reg_eps = eps_opt \<rparr>"

(* 3. Gemeinsamer Brueckensatz ueber beide importierten Theorien *)
lemma sammel_zertifikat_bruecke:
  shows "reg_eps aktives_lp_register = kobalt_iridium_puls.eps_star"
    and "kobalt_iridium_puls.J_ph_forward = kobalt_iridium_puls.J_s_forward"
    and "0 < kobalt_iridium_puls.J_s_forward"
proof -
  show "reg_eps aktives_lp_register = kobalt_iridium_puls.eps_star"
    unfolding aktives_lp_register_def lp_cert_defs kobalt_iridium_puls.eps_star_def
    by simp
  show "kobalt_iridium_puls.J_ph_forward = kobalt_iridium_puls.J_s_forward"
    by (rule kobalt_iridium_puls.certified_spin_phonon_conservation)
  show "0 < kobalt_iridium_puls.J_s_forward"
    by (rule kobalt_iridium_puls.certified_positive_cpass_current)
qed

(* =========================================================================
   4. VORGEMERKTE STRUKTUR-ISOMORPHISMEN AUS SPINTRONIC.PY
   Einmal bewiesene Grundmuster fuer mehrere physikalische Teilmodule
   ========================================================================= *)

named_theorems spintronic_isomorphisms "Strukturelle Isomorphismen und Dualitaeten"

(* Isomorphismus 1: Valet-Fert Spin-Diffusion <-> London-Meissner Verdraengung *)
definition helmholtz_trans :: "real \<Rightarrow> real" where
  "helmholtz_trans x = (if x = 0 then 1 else tanh x / x)"

definition helmholtz_screen :: "real \<Rightarrow> real" where
  "helmholtz_screen x = 1 - helmholtz_trans x"

lemma helmholtz_slab_partition [spintronic_isomorphisms]:
  fixes x :: real
  shows "helmholtz_trans x + helmholtz_screen x = 1"
  unfolding helmholtz_screen_def by simp

(* Isomorphismus 2: Harmonische Fluss-Addition (Sherman-Gas & Spitzer-Ballistik) *)
definition harmonic_pair :: "real \<Rightarrow> real \<Rightarrow> real" where
  "harmonic_pair a b = (a * b) / (a + b)"

lemma harmonic_pair_duality [spintronic_isomorphisms]:
  fixes a b :: real
  assumes ha: "0 < a" and hb: "0 < b"
  shows "harmonic_pair a b = harmonic_pair b a"
    and "0 < harmonic_pair a b"
    and "harmonic_pair a b < a"
proof -
  have hab_pos: "0 < a + b" using ha hb by linarith
  have hprod_pos: "0 < a * b" by (rule mult_pos_pos[OF ha hb])
  have ha2_pos: "0 < a * a" by (rule mult_pos_pos[OF ha ha])
  show "harmonic_pair a b = harmonic_pair b a"
    unfolding harmonic_pair_def by (simp add: algebra_simps)
  show "0 < harmonic_pair a b"
    unfolding harmonic_pair_def by (rule divide_pos_pos[OF hprod_pos hab_pos])
  show "harmonic_pair a b < a"
    unfolding harmonic_pair_def using hab_pos ha2_pos by (simp add: field_simps)
qed

(* Isomorphismus 3: Zylinder-Helix Euler-Skalarprodukt <-> Phasenverschiebung *)
lemma euler_helix_scalar_isomorphism [spintronic_isomorphisms]:
  fixes theta psi :: real
  shows "cos theta * cos psi + sin theta * sin psi = cos (psi - theta)"
  unfolding cos_diff by (simp add: algebra_simps)

lemma helmholtz_trans_pos:
  fixes x :: real
  assumes hx: "0 \<le> x"
  shows "0 < helmholtz_trans x"
proof (cases "x = 0")
  case True
  thus ?thesis unfolding helmholtz_trans_def by simp
next
  case False
  have hx_pos: "0 < x" using hx False by linarith
  have ht_pos: "0 < tanh x"
    by (rule tanh_strict_bounds_pos(1)[OF hx_pos])
  have hq_pos: "0 < tanh x / x"
    by (rule divide_pos_pos[OF ht_pos hx_pos])
  thus ?thesis unfolding helmholtz_trans_def using False by simp
qed

(* Isomorphismus 4: Zweifluessigkeits-Partition & London-ISHE-Screening (Spinmodul_2.py, Z. 394) *)
definition two_fluid_normal :: "real \<Rightarrow> real" where
  "two_fluid_normal psi_sq = 1 - psi_sq"

definition london_screening :: "real \<Rightarrow> real" where
  "london_screening psi_sq = max (1 / 100) (two_fluid_normal psi_sq)"

lemma two_fluid_partition [spintronic_isomorphisms]:
  fixes psi_sq :: real
  shows "psi_sq + two_fluid_normal psi_sq = 1"
    and "1 / 100 \<le> london_screening psi_sq"
    and "0 < london_screening psi_sq"
  unfolding two_fluid_normal_def london_screening_def by simp_all

(* Isomorphismus 5: Black-Phosphorus Kryo-Phononenzweig (Schritt 3: diffusiv + d1-ballistisch)
   & gegenlaeufige Erosions-Verstaerkung bei abnehmender Schichtdicke d1 *)
definition kappa_ph_bp :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "kappa_ph_bp T T_c k_diff h_ball d1 = ((T / T_c) ^ 3) * (k_diff + h_ball * d1)"

lemma kappa_ph_bp_pos:
  fixes T T_c k_diff h_ball d1 :: real
  assumes hT: "0 < T" and hTc: "0 < T_c"
    and hk: "0 < k_diff" and hh: "0 \<le> h_ball" and hd1: "0 < d1"
  shows "0 < kappa_ph_bp T T_c k_diff h_ball d1"
proof -
  have h_rat: "0 < T / T_c" by (rule divide_pos_pos[OF hT hTc])
  have h_cub: "0 < (T / T_c) ^ 3" using h_rat by simp
  have hd1_nn: "0 \<le> d1" using hd1 by linarith
  have h_hd: "0 \<le> h_ball * d1" by (rule mult_nonneg_nonneg[OF hh hd1_nn])
  have h_sum: "0 < k_diff + h_ball * d1" using hk h_hd by linarith
  show ?thesis
    unfolding kappa_ph_bp_def by (rule mult_pos_pos[OF h_cub h_sum])
qed

lemma bp_thermal_resistance_harmonic [spintronic_isomorphisms]:
  fixes d1 k_diff h_ball :: real
  assumes hd1: "0 < d1" and hk: "0 < k_diff" and hh: "0 < h_ball"
  shows "d1 / (k_diff + h_ball * d1) = harmonic_pair (d1 / k_diff) (1 / h_ball)"
    and "d1 / (k_diff + h_ball * d1)
         = (1 / h_ball) * (1 - kapitza_divider d1 (k_diff / h_ball))"
proof -
  have hk_neq: "k_diff \<noteq> 0" using hk by linarith
  have hh_neq: "h_ball \<noteq> 0" using hh by linarith
  have h_kh_neq: "k_diff * h_ball \<noteq> 0" using hk_neq hh_neq by simp
  have h_hd_pos: "0 < h_ball * d1" by (rule mult_pos_pos[OF hh hd1])
  have h_den_pos: "0 < k_diff + h_ball * d1" using hk h_hd_pos by linarith
  have h_den_neq: "k_diff + h_ball * d1 \<noteq> 0" using h_den_pos by linarith

  have num_eq: "(d1 / k_diff) * (1 / h_ball) = d1 / (k_diff * h_ball)"
    by simp
  have den_eq: "d1 / k_diff + 1 / h_ball = (k_diff + h_ball * d1) / (k_diff * h_ball)"
    using hk_neq hh_neq by (simp add: field_simps)
  show "d1 / (k_diff + h_ball * d1) = harmonic_pair (d1 / k_diff) (1 / h_ball)"
    unfolding harmonic_pair_def num_eq den_eq
    using h_kh_neq h_den_neq by (simp add: field_simps)

  have kap_den_eq: "d1 + k_diff / h_ball = (k_diff + h_ball * d1) / h_ball"
    using hh_neq by (simp add: field_simps)
  have kap_eq: "kapitza_divider d1 (k_diff / h_ball) = k_diff / (k_diff + h_ball * d1)"
    unfolding kapitza_divider_def kap_den_eq
    using hh_neq h_den_neq by (simp add: field_simps)
  show "d1 / (k_diff + h_ball * d1)
        = (1 / h_ball) * (1 - kapitza_divider d1 (k_diff / h_ball))"
    unfolding kap_eq
    using hh_neq h_den_neq by (simp add: field_simps)
qed

lemma erosion_amplifies_kapitza_divider [spintronic_isomorphisms]:
  fixes d1_erod d1_0 active_zone :: real
  assumes hd_erod: "0 < d1_erod"
    and hd_lt: "d1_erod < d1_0"
    and hz: "0 < active_zone"
  shows "kapitza_divider d1_0 active_zone < kapitza_divider d1_erod active_zone"
proof -
  have h_den1: "0 < d1_erod + active_zone" using hd_erod hz by linarith
  have h_den0: "0 < d1_0 + active_zone" using h_den1 hd_lt by linarith
  have h_den_lt: "d1_erod + active_zone < d1_0 + active_zone" using hd_lt by linarith
  have h_mul: "active_zone * (d1_erod + active_zone) < active_zone * (d1_0 + active_zone)"
    by (rule mult_strict_left_mono[OF h_den_lt hz])
  show ?thesis
    unfolding kapitza_divider_def
    using h_den0 h_den1 h_mul by (simp add: field_simps)
qed

(* Isomorphismus 6: Konvexe Grenzflaechen-Mischung fuer theta_sh_eff (Spinmodul_2.py, Z. 390) *)
definition convex_interface_mix :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "convex_interface_mix cov x_sub x_ir = (1 - cov) * x_sub + cov * x_ir"

lemma convex_interface_bounds [spintronic_isomorphisms]:
  fixes cov x_sub x_ir :: real
  assumes hcov0: "0 \<le> cov" and hcov1: "cov \<le> 1" and hle: "x_sub \<le> x_ir"
  shows "x_sub \<le> convex_interface_mix cov x_sub x_ir"
    and "convex_interface_mix cov x_sub x_ir \<le> x_ir"
proof -
  have h_diff: "0 \<le> x_ir - x_sub" using hle by linarith
  have h1mc: "0 \<le> 1 - cov" using hcov1 by linarith
  have p_lo: "0 \<le> cov * (x_ir - x_sub)" by (rule mult_nonneg_nonneg[OF hcov0 h_diff])
  have p_hi: "0 \<le> (1 - cov) * (x_ir - x_sub)" by (rule mult_nonneg_nonneg[OF h1mc h_diff])
  have id_lo: "convex_interface_mix cov x_sub x_ir = x_sub + cov * (x_ir - x_sub)"
    unfolding convex_interface_mix_def by (simp add: algebra_simps)
  have id_hi: "convex_interface_mix cov x_sub x_ir = x_ir - (1 - cov) * (x_ir - x_sub)"
    unfolding convex_interface_mix_def by (simp add: algebra_simps)
  show "x_sub \<le> convex_interface_mix cov x_sub x_ir" unfolding id_lo using p_lo by linarith
  show "convex_interface_mix cov x_sub x_ir \<le> x_ir" unfolding id_hi using p_hi by linarith
qed

(* Isomorphismus 7: Relativistische Doppler-Gruppe k(beta) * k(-beta) = 1 *)
definition doppler_fac :: "real \<Rightarrow> real" where
  "doppler_fac beta = sqrt ((1 + beta) / (1 - beta))"

lemma doppler_group_inversion [spintronic_isomorphisms]:
  fixes beta :: real
  assumes hb_gt: "- 1 < beta" and hb_lt: "beta < 1"
  shows "doppler_fac (- beta) = sqrt ((1 - beta) / (1 + beta))"
    and "doppler_fac beta * doppler_fac (- beta) = 1"
proof -
  have hp_pos: "0 < 1 + beta" using hb_gt by linarith
  have hm_pos: "0 < 1 - beta" using hb_lt by linarith
  have hden_pos: "0 < (1 - beta) * (1 + beta)"
    by (rule mult_pos_pos[OF hm_pos hp_pos])
  have hden_neq: "(1 - beta) * (1 + beta) \<noteq> 0"
    using hden_pos by linarith
  have num_comm: "(1 + beta) * (1 - beta) = (1 - beta) * (1 + beta)"
    by (rule mult.commute)
  show d_neg: "doppler_fac (- beta) = sqrt ((1 - beta) / (1 + beta))"
    unfolding doppler_fac_def by simp
  have prod_one: "((1 + beta) / (1 - beta)) * ((1 - beta) / (1 + beta)) = 1"
    unfolding times_divide_times_eq num_comm
    by (rule divide_self[OF hden_neq])
  show "doppler_fac beta * doppler_fac (- beta) = 1"
    unfolding d_neg unfolding doppler_fac_def
    unfolding real_sqrt_mult[symmetric] prod_one by simp
qed

(* =========================================================================
   5A. FLIEGENDE PLATTE: RELATIVISTISCHE DOPPLER-EULER-HELIX & SKIN-SKALIERUNG
   Vereint Weltlinien-Retardierung, Frequenz-Rotverschiebung, Helix-Pitch
   und relativistische Skin-Tiefen-Aufweitung aus Spintronic.py.
   ========================================================================= *)

(* Fundamentale Identitaet entlang der Platten-Weltlinie s(t) = beta * c * t:
   1 - beta = D(-beta) * sqrt(1 - beta^2) (Doppler-Rotverschiebung * Zeitdilatation) *)
lemma doppler_lorentz_worldline_id [spintronic_isomorphisms]:
  fixes beta :: real
  assumes hb_gt: "- 1 < beta" and hb_lt: "beta < 1"
  shows "doppler_fac (- beta) * sqrt (1 - beta ^ 2) = 1 - beta"
proof -
  have h1m_pos: "0 < 1 - beta" using hb_lt by linarith
  have h1p_neq: "1 + beta \<noteq> 0" using hb_gt by linarith
  have d_neg: "doppler_fac (- beta) = sqrt ((1 - beta) / (1 + beta))"
    by (rule doppler_group_inversion(1)[OF hb_gt hb_lt])
  have sq_split: "1 - beta ^ 2 = (1 - beta) * (1 + beta)"
    by (simp add: power2_eq_square algebra_simps)
  have prod_eq: "((1 - beta) / (1 + beta)) * (1 - beta ^ 2) = (1 - beta) ^ 2"
    unfolding sq_split using h1p_neq by (simp add: power2_eq_square field_simps)
  have sqrt_step:
    "sqrt ((1 - beta) / (1 + beta)) * sqrt (1 - beta ^ 2) = sqrt ((1 - beta) ^ 2)"
    unfolding real_sqrt_mult[symmetric] prod_eq ..
  show ?thesis
    unfolding d_neg sqrt_step using h1m_pos by simp
qed

lemma doppler_retarded_phase_invariance:
  fixes omega0 beta t :: real
  assumes hb_gt: "- 1 < beta" and hb_lt: "beta < 1"
  shows "omega0 * t - omega0 * (beta * t)
         = (omega0 * doppler_fac (- beta)) * (sqrt (1 - beta ^ 2) * t)"
proof -
  have wl_id: "1 - beta = doppler_fac (- beta) * sqrt (1 - beta ^ 2)"
    using doppler_lorentz_worldline_id[OF hb_gt hb_lt] by simp
  have lhs_fac: "omega0 * t - omega0 * (beta * t) = omega0 * (1 - beta) * t"
    by (simp add: algebra_simps)
  show ?thesis
    unfolding lhs_fac wl_id by (simp add: mult.assoc)
qed

(* Euler-Helix der wegfliegenden Platte (ZylinderHelixMaterialKlasse) *)
definition euler_helix_doppler ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "euler_helix_doppler theta omega0 c_eff d1 tau beta =
     (let omega_d = omega0 * doppler_fac (- beta);
          pitch_d = (omega_d / c_eff) * d1
      in cos theta * cos (omega_d * tau + pitch_d)
       + sin theta * sin (omega_d * tau + pitch_d))"

lemma euler_helix_doppler_collapse [spintronic_isomorphisms]:
  fixes theta omega0 c_eff d1 tau beta :: real
  shows "euler_helix_doppler theta omega0 c_eff d1 tau beta
         = cos (doppler_fac (- beta) * (omega0 * tau + (omega0 / c_eff) * d1) - theta)"
proof -
  have phase_homog:
    "(omega0 * doppler_fac (- beta)) * tau + ((omega0 * doppler_fac (- beta)) / c_eff) * d1
     = doppler_fac (- beta) * (omega0 * tau + (omega0 / c_eff) * d1)"
    by (simp add: distrib_left mult.assoc mult.commute mult.left_commute)
  show ?thesis
    unfolding euler_helix_doppler_def Let_def euler_helix_scalar_isomorphism phase_homog ..
qed

(* Relativistische Skin-Tiefen-Aufweitung: delta_skin(beta) = delta_0 * sqrt(D(+beta)) *)
lemma doppler_skin_depth_scaling [spintronic_isomorphisms]:
  fixes omega0 mu_sig beta :: real
  assumes hom: "0 < omega0"
    and hms: "0 < mu_sig"
    and hb_gt: "- 1 < beta"
    and hb_lt: "beta < 1"
  shows "sqrt (2 / ((omega0 * doppler_fac (- beta)) * mu_sig))
         = sqrt (2 / (omega0 * mu_sig)) * sqrt (doppler_fac beta)"
proof -
  have h1m: "0 < 1 - beta" using hb_lt by linarith
  have h1p: "0 < 1 + beta" using hb_gt by linarith
  have h_rat_pos: "0 < (1 - beta) / (1 + beta)"
    by (rule divide_pos_pos[OF h1m h1p])
  have hd_pos: "0 < doppler_fac (- beta)"
    unfolding doppler_group_inversion(1)[OF hb_gt hb_lt] using h_rat_pos by simp
  have hd_neq: "doppler_fac (- beta) \<noteq> 0" using hd_pos by linarith
  have hom_neq: "omega0 \<noteq> 0" using hom by linarith
  have hms_neq: "mu_sig \<noteq> 0" using hms by linarith

  have inv_d: "1 / doppler_fac (- beta) = doppler_fac beta"
    using doppler_group_inversion(2)[OF hb_gt hb_lt] hd_neq by (simp add: divide_simps)
  have frac_split:
    "2 / ((omega0 * doppler_fac (- beta)) * mu_sig)
     = (2 / (omega0 * mu_sig)) * (1 / doppler_fac (- beta))"
    using hom_neq hms_neq hd_neq by (simp add: field_simps)
  show ?thesis
    unfolding frac_split inv_d real_sqrt_mult ..
qed

(* =========================================================================
   5B. KOMPLEXER DYSON-BRUCH <-> REELLE BREIT-WIGNER-LORENTZKURVE & SPIN-DIODE
   Schliesst die komplexe Bruch-Luecke fuer Spinmodul.py (Gl. 6, 12, 15) ohne
   komplexe Nenner-Explosion und liefert 0 < abs_G_sq fuer Baustein 1-4.
   ========================================================================= *)

definition dyson_G_retarded ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex"
where
  "dyson_G_retarded E H_dot Re_SigL Gamma_L Re_SigPh Im_SigPh =
     1 / Complex (E - H_dot - Re_SigL - Re_SigPh) ((Gamma_L / 2) - Im_SigPh)"

lemma cmod_inv_complex_sq:
  fixes a b :: real
  shows "(cmod (1 / Complex a b)) ^ 2 = 1 / (a ^ 2 + b ^ 2)"
proof -
  have h_nn: "0 \<le> a ^ 2 + b ^ 2" by simp
  have h_cmod_sq: "(cmod (Complex a b)) ^ 2 = a ^ 2 + b ^ 2"
    unfolding cmod_def using h_nn by simp
  have h_div: "cmod (1 / Complex a b) = 1 / cmod (Complex a b)"
    unfolding norm_divide by simp
  show ?thesis
    unfolding h_div power_divide h_cmod_sq by simp
qed

(* Liefert formal 0 < abs_G_sq fuer Baustein 1-4 aus der kausalen Dyson-Gleichung *)
lemma dyson_retarded_lorentzian [spintronic_isomorphisms]:
  fixes E H_dot Re_SigL Gamma_L Re_SigPh Im_SigPh :: real
  assumes hGamL: "0 < Gamma_L"
    and hImPh: "Im_SigPh \<le> 0"
  shows "Complex (E - H_dot - Re_SigL - Re_SigPh) ((Gamma_L / 2) - Im_SigPh) \<noteq> 0"
    and "(cmod (dyson_G_retarded E H_dot Re_SigL Gamma_L Re_SigPh Im_SigPh)) ^ 2
         = 1 / ((E - H_dot - Re_SigL - Re_SigPh) ^ 2 + ((Gamma_L / 2) - Im_SigPh) ^ 2)"
    and "0 < (cmod (dyson_G_retarded E H_dot Re_SigL Gamma_L Re_SigPh Im_SigPh)) ^ 2"
proof -
  let ?dE = "E - H_dot - Re_SigL - Re_SigPh"
  let ?gam = "(Gamma_L / 2) - Im_SigPh"
  have hgam_pos: "0 < ?gam" using hGamL hImPh by linarith
  have hgam_sq: "0 < ?gam ^ 2" using hgam_pos by simp
  have hdE_nn: "0 \<le> ?dE ^ 2" by simp
  have hden_pos: "0 < ?dE ^ 2 + ?gam ^ 2" using hdE_nn hgam_sq by linarith

  show "Complex ?dE ?gam \<noteq> 0"
    using hgam_pos by (simp add: complex_eq_iff)
  show eq_lor: "(cmod (dyson_G_retarded E H_dot Re_SigL Gamma_L Re_SigPh Im_SigPh)) ^ 2
                = 1 / (?dE ^ 2 + ?gam ^ 2)"
    unfolding dyson_G_retarded_def by (rule cmod_inv_complex_sq)
  show "0 < (cmod (dyson_G_retarded E H_dot Re_SigL Gamma_L Re_SigPh Im_SigPh)) ^ 2"
    unfolding eq_lor using hden_pos by simp
qed

lemma real_lorentz_ratio_cancel:
  fixes Dp Dm Jeff_p Jeff_m Gamma_L :: real
  assumes "Dp \<noteq> 0" and "Dm \<noteq> 0" and "Gamma_L \<noteq> 0" and "Jeff_m \<noteq> 0"
  shows "((1 / Dp) * Jeff_p * Gamma_L) / ((1 / Dm) * Jeff_m * Gamma_L)
         = (Dm / Dp) * (Jeff_p / Jeff_m)"
  using assms by (simp add: field_simps)

(* Exakte Faktorisierung des thermischen Spin-Dioden-Verhaeltnisses eta(Delta_T) nach Gl. (15) *)
theorem thermal_spin_diode_factorization:
  fixes E H_dot Re_SigL Gamma_L :: real
    and Re_Sig_p Im_Sig_p Jeff_p :: real
    and Re_Sig_m Im_Sig_m Jeff_m :: real
  assumes hGamL: "0 < Gamma_L"
    and hIm_p: "Im_Sig_p \<le> 0"
    and hIm_m: "Im_Sig_m \<le> 0"
    and hJeff_m: "Jeff_m \<noteq> 0"
  defines "Gp \<equiv> dyson_G_retarded E H_dot Re_SigL Gamma_L Re_Sig_p Im_Sig_p"
    and "Gm \<equiv> dyson_G_retarded E H_dot Re_SigL Gamma_L Re_Sig_m Im_Sig_m"
    and "dE_p \<equiv> E - H_dot - Re_SigL - Re_Sig_p"
    and "dE_m \<equiv> E - H_dot - Re_SigL - Re_Sig_m"
    and "gam_p \<equiv> (Gamma_L / 2) - Im_Sig_p"
    and "gam_m \<equiv> (Gamma_L / 2) - Im_Sig_m"
  shows "abs ((((cmod Gp) ^ 2) * Jeff_p * Gamma_L) / (((cmod Gm) ^ 2) * Jeff_m * Gamma_L))
         = ((dE_m ^ 2 + gam_m ^ 2) / (dE_p ^ 2 + gam_p ^ 2)) * (abs Jeff_p / abs Jeff_m)"
proof -
  have hgp_pos: "0 < gam_p" unfolding gam_p_def using hGamL hIm_p by linarith
  have hgm_pos: "0 < gam_m" unfolding gam_m_def using hGamL hIm_m by linarith
  have hgp_sq: "0 < gam_p ^ 2" using hgp_pos by simp
  have hgm_sq: "0 < gam_m ^ 2" using hgm_pos by simp
  have hdEp_nn: "0 \<le> dE_p ^ 2" by simp
  have hdEm_nn: "0 \<le> dE_m ^ 2" by simp
  have hDp_pos: "0 < dE_p ^ 2 + gam_p ^ 2" using hdEp_nn hgp_sq by linarith
  have hDm_pos: "0 < dE_m ^ 2 + gam_m ^ 2" using hdEm_nn hgm_sq by linarith
  have hDp_neq: "dE_p ^ 2 + gam_p ^ 2 \<noteq> 0" using hDp_pos by linarith
  have hDm_neq: "dE_m ^ 2 + gam_m ^ 2 \<noteq> 0" using hDm_pos by linarith
  have hGam_neq: "Gamma_L \<noteq> 0" using hGamL by linarith

  have Gp_sq: "(cmod Gp) ^ 2 = 1 / (dE_p ^ 2 + gam_p ^ 2)"
    unfolding Gp_def dyson_G_retarded_def dE_p_def gam_p_def
    by (rule cmod_inv_complex_sq)
  have Gm_sq: "(cmod Gm) ^ 2 = 1 / (dE_m ^ 2 + gam_m ^ 2)"
    unfolding Gm_def dyson_G_retarded_def dE_m_def gam_m_def
    by (rule cmod_inv_complex_sq)

  have ratio_eq:
    "(((cmod Gp) ^ 2) * Jeff_p * Gamma_L) / (((cmod Gm) ^ 2) * Jeff_m * Gamma_L)
     = ((dE_m ^ 2 + gam_m ^ 2) / (dE_p ^ 2 + gam_p ^ 2)) * (Jeff_p / Jeff_m)"
    unfolding Gp_sq Gm_sq
    by (rule real_lorentz_ratio_cancel[OF hDp_neq hDm_neq hGam_neq hJeff_m])

  have abs_Dp: "abs (dE_p ^ 2 + gam_p ^ 2) = dE_p ^ 2 + gam_p ^ 2"
    using hDp_pos by linarith
  have abs_Dm: "abs (dE_m ^ 2 + gam_m ^ 2) = dE_m ^ 2 + gam_m ^ 2"
    using hDm_pos by linarith

  show ?thesis
    unfolding ratio_eq abs_mult abs_divide abs_Dm abs_Dp by simp
qed

(* =========================================================================
   5C. BORN-LANGEVIN-HELIX-METRIK (RADIAL / TANGENTIAL / AXIAL) & ABERRATION
   Formales Fundament fuer ZylinderHelixMaterialKlasse in Spintronic.py.
   ========================================================================= *)

definition helix_g_rr :: "real \<Rightarrow> real \<Rightarrow> real" where
  "helix_g_rr k_r z_m = 1 + (k_r * z_m) ^ 2"

definition helix_g_phiphi :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "helix_g_phiphi beta_phi ell z_m r_rms =
     1 / (1 - beta_phi ^ 2) + ((ell * z_m) / r_rms) ^ 2"

definition helix_g_zz :: "real \<Rightarrow> real" where
  "helix_g_zz beta_z = 1 / (1 - beta_z ^ 2)"

definition aberr_cos :: "real \<Rightarrow> real \<Rightarrow> real" where
  "aberr_cos theta beta_z = (cos theta - beta_z) / (1 - beta_z * cos theta)"

definition aberr_sin :: "real \<Rightarrow> real \<Rightarrow> real" where
  "aberr_sin theta beta_z =
     (sin theta * sqrt (1 - beta_z ^ 2)) / (1 - beta_z * cos theta)"

lemma subluminal_sq_lt_one:
  fixes beta :: real
  assumes hb_gt: "- 1 < beta" and hb_lt: "beta < 1"
  shows "beta ^ 2 < 1"
proof -
  have h1m: "0 < 1 - beta" using hb_lt by linarith
  have h1p: "0 < 1 + beta" using hb_gt by linarith
  have hprod: "0 < (1 - beta) * (1 + beta)"
    by (rule mult_pos_pos[OF h1m h1p])
  show ?thesis
    using hprod by (simp add: power2_eq_square algebra_simps)
qed

(* 1. Riemannsche Positiv-Definitheit & metrische Dehnung >= 1 *)
lemma born_langevin_helix_metric_well_posed [spintronic_isomorphisms]:
  fixes k_r z_m beta_phi ell r_rms beta_z :: real
  assumes hp_gt: "- 1 < beta_phi" and hp_lt: "beta_phi < 1"
    and hz_gt: "- 1 < beta_z" and hz_lt: "beta_z < 1"
  shows "1 \<le> helix_g_rr k_r z_m"
    and "1 \<le> helix_g_phiphi beta_phi ell z_m r_rms"
    and "1 \<le> helix_g_zz beta_z"
    and "0 < helix_g_rr k_r z_m * helix_g_phiphi beta_phi ell z_m r_rms * helix_g_zz beta_z"
proof -
  have h_kr_nn: "0 \<le> (k_r * z_m) ^ 2" by simp
  show h_grr: "1 \<le> helix_g_rr k_r z_m"
    unfolding helix_g_rr_def using h_kr_nn by linarith

  have hbp2_lt1: "beta_phi ^ 2 < 1"
    by (rule subluminal_sq_lt_one[OF hp_gt hp_lt])
  have hbp2_nn: "0 \<le> beta_phi ^ 2" by simp
  have h_den_phi_pos: "0 < 1 - beta_phi ^ 2" using hbp2_lt1 by linarith
  have h_inv_phi_ge1: "1 \<le> 1 / (1 - beta_phi ^ 2)"
    using h_den_phi_pos hbp2_nn by (simp add: field_simps)
  have h_tors_nn: "0 \<le> ((ell * z_m) / r_rms) ^ 2" by simp
  show h_gphi: "1 \<le> helix_g_phiphi beta_phi ell z_m r_rms"
    unfolding helix_g_phiphi_def using h_inv_phi_ge1 h_tors_nn by linarith

  have hbz2_lt1: "beta_z ^ 2 < 1"
    by (rule subluminal_sq_lt_one[OF hz_gt hz_lt])
  have hbz2_nn: "0 \<le> beta_z ^ 2" by simp
  have h_den_z_pos: "0 < 1 - beta_z ^ 2" using hbz2_lt1 by linarith
  show h_gzz: "1 \<le> helix_g_zz beta_z"
    unfolding helix_g_zz_def using h_den_z_pos hbz2_nn by (simp add: field_simps)

  have p_rr: "0 < helix_g_rr k_r z_m" using h_grr by linarith
  have p_phi: "0 < helix_g_phiphi beta_phi ell z_m r_rms" using h_gphi by linarith
  have p_zz: "0 < helix_g_zz beta_z" using h_gzz by linarith
  have p_12: "0 < helix_g_rr k_r z_m * helix_g_phiphi beta_phi ell z_m r_rms"
    by (rule mult_pos_pos[OF p_rr p_phi])
  show "0 < helix_g_rr k_r z_m * helix_g_phiphi beta_phi ell z_m r_rms * helix_g_zz beta_z"
    by (rule mult_pos_pos[OF p_12 p_zz])
qed

(* 2. Exakte Einheitskreis-Invarianz der relativistischen Winkel-Aberration
      und Lorentz-Invarianz der radialen Bessel-Wellenzahl k_trans *)
lemma einstein_aberration_and_radial_invariance [spintronic_isomorphisms]:
  fixes k0 theta beta_z :: real
  assumes hz_gt: "- 1 < beta_z" and hz_lt: "beta_z < 1"
  shows "0 < 1 - beta_z * cos theta"
    and "(aberr_cos theta beta_z) ^ 2 + (aberr_sin theta beta_z) ^ 2 = 1"
    and "(k0 * ((1 / sqrt (1 - beta_z ^ 2)) * (1 - beta_z * cos theta)))
         * aberr_sin theta beta_z = k0 * sin theta"
proof -
  let ?c = "cos theta"
  let ?s = "sin theta"
  let ?D = "1 - beta_z * ?c"
  let ?S = "sqrt (1 - beta_z ^ 2)"

  have hbz2_lt1: "beta_z ^ 2 < 1"
    by (rule subluminal_sq_lt_one[OF hz_gt hz_lt])
  have hbz2_nn: "0 \<le> beta_z ^ 2" by simp
  have h_unit: "?c ^ 2 + ?s ^ 2 = 1" by simp
  have hs2_nn: "0 \<le> ?s ^ 2" by simp
  have hc2_le1: "?c ^ 2 \<le> 1" using h_unit hs2_nn by linarith
  have h_prod_le: "beta_z ^ 2 * ?c ^ 2 \<le> beta_z ^ 2 * 1"
    by (rule mult_left_mono[OF hc2_le1 hbz2_nn])
  have hbc_sq_lt1: "(beta_z * ?c) ^ 2 < 1"
    using h_prod_le hbz2_lt1 by (simp add: power_mult_distrib, (linarith+)?)
  have h_prod_pos: "0 < (1 - beta_z * ?c) * (1 + beta_z * ?c)"
    using hbc_sq_lt1 by (simp add: power2_eq_square algebra_simps, (linarith+)?)
  have h_sum_pos: "0 < (1 - beta_z * ?c) + (1 + beta_z * ?c)"
    by simp

  show hD_pos: "0 < ?D"
  proof (rule ccontr)
    assume "\<not> 0 < ?D"
    hence hD_le: "?D \<le> 0" by linarith
    have hD2_pos: "0 < 1 + beta_z * ?c" using h_sum_pos hD_le by linarith
    have "?D * (1 + beta_z * ?c) \<le> 0 * (1 + beta_z * ?c)"
      using hD_le hD2_pos by (intro mult_right_mono) linarith+
    thus False using h_prod_pos by (simp, (linarith+)?)
  qed
  have hD_neq: "?D \<noteq> 0" using hD_pos by linarith

  have h1mbz_pos: "0 < 1 - beta_z ^ 2" using hbz2_lt1 by linarith
  have h1mbz_nn: "0 \<le> 1 - beta_z ^ 2" using h1mbz_pos by linarith
  have h_sqrt_sq: "?S ^ 2 = 1 - beta_z ^ 2"
    using h1mbz_nn by simp
  have hs2_sub: "?s ^ 2 = 1 - ?c ^ 2" using h_unit by linarith

  have num_id: "(?c - beta_z) ^ 2 + (?s * ?S) ^ 2 = ?D ^ 2"
  proof -
    have "(?c - beta_z) ^ 2 + (?s * ?S) ^ 2
          = (?c - beta_z) ^ 2 + (1 - ?c ^ 2) * (1 - beta_z ^ 2)"
      unfolding power_mult_distrib h_sqrt_sq hs2_sub ..
    also have "... = ?D ^ 2"
      by (simp add: power2_eq_square algebra_simps)
    finally show ?thesis .
  qed

  show "(aberr_cos theta beta_z) ^ 2 + (aberr_sin theta beta_z) ^ 2 = 1"
    unfolding aberr_cos_def aberr_sin_def power_divide
    unfolding add_divide_distrib[symmetric] num_id
    using hD_neq by simp

  have h_sqrt_pos: "0 < ?S"
    using h1mbz_pos by simp
  have h_den_prod_pos: "0 < ?S * ?D"
    by (rule mult_pos_pos[OF h_sqrt_pos hD_pos])
  have h_den_prod_neq: "?S * ?D \<noteq> 0"
    using h_den_prod_pos by linarith
  have h_num_rearr: "(k0 * ?D) * (?s * ?S) = (k0 * ?s) * (?S * ?D)"
    by (simp only: mult.assoc mult.commute mult.left_commute)

  show "(k0 * ((1 / ?S) * ?D)) * aberr_sin theta beta_z = k0 * ?s"
  proof -
    have "(k0 * ((1 / ?S) * ?D)) * ((?s * ?S) / ?D)
          = ((k0 * ?D) * (?s * ?S)) / (?S * ?D)"
      by (simp only: times_divide_eq_left times_divide_eq_right
                     divide_divide_eq_left mult_1_left)
    also have "... = ((k0 * ?s) * (?S * ?D)) / (?S * ?D)"
      unfolding h_num_rearr ..
    also have "... = k0 * ?s"
      by (rule nonzero_mult_div_cancel_right[OF h_den_prod_neq])
    finally show ?thesis
      unfolding aberr_sin_def .
  qed
qed

(* =========================================================================
   5D. KRYO-SUPRALEITER-MODUS (T < Tc), PORT-BRUECKE ZU U_CPASS & INTERPRETER
   Verbindet Schritt 3 (Black-Phosphorus kappa_ph_bp), Gorter-Casimir-Kondensat,
   Meissner-Rueckseitenschutz und Ehrenfest-Langevin-Randspannung (C.1).
   ========================================================================= *)

definition gorter_casimir_psi_sq :: "real \<Rightarrow> real \<Rightarrow> real" where
  "gorter_casimir_psi_sq T T_c = (if T < T_c then 1 - (T / T_c) ^ 4 else 0)"

lemma gorter_casimir_sub_Tc_bounds:
  fixes T T_c :: real
  assumes hT: "0 < T" and hlt: "T < T_c"
  shows "0 < gorter_casimir_psi_sq T T_c"
    and "gorter_casimir_psi_sq T T_c < 1"
    and "two_fluid_normal (gorter_casimir_psi_sq T T_c) = (T / T_c) ^ 4"
proof -
  have hTc: "0 < T_c" using hT hlt by linarith
  have h_rat_pos: "0 < T / T_c" by (rule divide_pos_pos[OF hT hTc])
  have h_rat_lt1: "T / T_c < 1" using hTc hlt by (simp add: field_simps)
  have hr_gt: "- 1 < T / T_c" using h_rat_pos by linarith
  have hr2_lt1: "(T / T_c) ^ 2 < 1"
    by (rule subluminal_sq_lt_one[OF hr_gt h_rat_lt1])
  have hT_neq: "T \<noteq> 0" using hT by linarith
  have hTc_neq: "T_c \<noteq> 0" using hTc by linarith
  have hr2_pos: "0 < (T / T_c) ^ 2" using hT_neq hTc_neq by simp
  have hr2_gt: "- 1 < (T / T_c) ^ 2" using hr2_pos by linarith
  have hr4_step: "((T / T_c) ^ 2) ^ 2 < 1"
    by (rule subluminal_sq_lt_one[OF hr2_gt hr2_lt1])
 have hr4_eq: "((T / T_c) ^ 2) ^ 2 = (T / T_c) ^ 4"
    unfolding power_mult[symmetric] by simp
  have h_pow_lt1: "(T / T_c) ^ 4 < 1"
    using hr4_step unfolding hr4_eq .
  have h_pow_pos: "0 < (T / T_c) ^ 4" using hT_neq hTc_neq by simp

  show "0 < gorter_casimir_psi_sq T T_c"
    unfolding gorter_casimir_psi_sq_def using hlt h_pow_lt1 by simp
  show "gorter_casimir_psi_sq T T_c < 1"
    unfolding gorter_casimir_psi_sq_def using hlt h_pow_pos by simp
  show "two_fluid_normal (gorter_casimir_psi_sq T T_c) = (T / T_c) ^ 4"
    unfolding two_fluid_normal_def gorter_casimir_psi_sq_def using hlt by simp
qed

(* Zustandsfreie Port-Bruecke: J_s_forward -> J_L -> E_cpass -> U_cpass (Spinmodul_2.py & C.1) *)
definition cpass_port_E_field ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "cpass_port_E_field J_s_pos A_chan hbar_e_scale cov theta_sh_sub theta_sh_ir sigma_qp x_sd psi_sq =
     (let J_L = J_s_pos / A_chan;
          j_spin = J_L * hbar_e_scale;
          theta_sh_eff = convex_interface_mix cov theta_sh_sub theta_sh_ir;
          eta_spin = helmholtz_trans x_sd;
          screen = london_screening psi_sq
      in (theta_sh_eff / max 1000 sigma_qp) * j_spin * eta_spin * screen)"

definition cpass_port_U_rim :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "cpass_port_U_rim E_cpass diam beta_phi =
     E_cpass * ((pi * diam) * sqrt (helix_g_phiphi beta_phi 0 0 1))"

lemma cpass_port_U_rim_positive [spintronic_isomorphisms]:
  fixes J_s_pos A_chan hbar_e_scale cov theta_sh_sub theta_sh_ir sigma_qp x_sd psi_sq :: real
    and diam beta_phi :: real
  assumes hJs: "0 < J_s_pos"
    and hA: "0 < A_chan"
    and hscale: "0 < hbar_e_scale"
    and hcov0: "0 \<le> cov" and hcov1: "cov \<le> 1"
    and hth_sub: "0 < theta_sh_sub" and hth_le: "theta_sh_sub \<le> theta_sh_ir"
    and hxsd: "0 \<le> x_sd"
    and hdiam: "0 < diam"
    and hbp_gt: "- 1 < beta_phi" and hbp_lt: "beta_phi < 1"
  defines "E_out \<equiv> cpass_port_E_field J_s_pos A_chan hbar_e_scale cov theta_sh_sub theta_sh_ir sigma_qp x_sd psi_sq"
  shows "0 < E_out"
    and "0 < cpass_port_U_rim E_out diam beta_phi"
    and "E_out * (pi * diam) \<le> cpass_port_U_rim E_out diam beta_phi"
proof -
  have hJL: "0 < J_s_pos / A_chan"
    by (rule divide_pos_pos[OF hJs hA])
  have hjs: "0 < (J_s_pos / A_chan) * hbar_e_scale"
    by (rule mult_pos_pos[OF hJL hscale])
  have hth_ge: "theta_sh_sub \<le> convex_interface_mix cov theta_sh_sub theta_sh_ir"
    by (rule convex_interface_bounds(1)[OF hcov0 hcov1 hth_le])
  have hth_eff: "0 < convex_interface_mix cov theta_sh_sub theta_sh_ir"
    using hth_sub hth_ge by linarith
  have hsig_pos: "0 < max 1000 sigma_qp"
    by linarith
  have hsh_div: "0 < convex_interface_mix cov theta_sh_sub theta_sh_ir / max 1000 sigma_qp"
    by (rule divide_pos_pos[OF hth_eff hsig_pos])
  have heta: "0 < helmholtz_trans x_sd"
    by (rule helmholtz_trans_pos[OF hxsd])
  have hscr: "0 < london_screening psi_sq"
    by (rule two_fluid_partition(3))

  have p1: "0 < (convex_interface_mix cov theta_sh_sub theta_sh_ir / max 1000 sigma_qp)
                * ((J_s_pos / A_chan) * hbar_e_scale)"
    by (rule mult_pos_pos[OF hsh_div hjs])
  have p2: "0 < ((convex_interface_mix cov theta_sh_sub theta_sh_ir / max 1000 sigma_qp)
                * ((J_s_pos / A_chan) * hbar_e_scale)) * helmholtz_trans x_sd"
    by (rule mult_pos_pos[OF p1 heta])
  show hE_pos: "0 < E_out"
    unfolding E_out_def cpass_port_E_field_def Let_def
    using mult_pos_pos[OF p2 hscr] by (simp add: mult.assoc)

  have hpi_d: "0 < pi * diam"
    by (rule mult_pos_pos[OF pi_gt_zero hdiam])
  have hg_ge1: "1 \<le> helix_g_phiphi beta_phi 0 0 1"
    by (rule born_langevin_helix_metric_well_posed(2)[OF hbp_gt hbp_lt hbp_gt hbp_lt])
  have hg_pos: "0 < helix_g_phiphi beta_phi 0 0 1"
    using hg_ge1 by linarith
  have hg_nn: "0 \<le> helix_g_phiphi beta_phi 0 0 1"
    using hg_ge1 by linarith
  have hsqrt_pos: "0 < sqrt (helix_g_phiphi beta_phi 0 0 1)"
    using hg_pos by simp
  have hsqrt_nn: "0 \<le> sqrt (helix_g_phiphi beta_phi 0 0 1)"
    using hg_nn by simp
  have hsqrt_sq: "(sqrt (helix_g_phiphi beta_phi 0 0 1)) ^ 2 = helix_g_phiphi beta_phi 0 0 1"
    using hg_nn by simp
  have hsqrt_ge1: "1 \<le> sqrt (helix_g_phiphi beta_phi 0 0 1)"
  proof (rule ccontr)
    assume "\<not> 1 \<le> sqrt (helix_g_phiphi beta_phi 0 0 1)"
    hence h_lt1: "sqrt (helix_g_phiphi beta_phi 0 0 1) < 1" by linarith
    have h_gt_m1: "- 1 < sqrt (helix_g_phiphi beta_phi 0 0 1)" using hsqrt_nn by linarith
    have "(sqrt (helix_g_phiphi beta_phi 0 0 1)) ^ 2 < 1"
      by (rule subluminal_sq_lt_one[OF h_gt_m1 h_lt1])
    thus False using hsqrt_sq hg_ge1 by linarith
  qed
  have humf_pos: "0 < (pi * diam) * sqrt (helix_g_phiphi beta_phi 0 0 1)"
    by (rule mult_pos_pos[OF hpi_d hsqrt_pos])

  show "0 < cpass_port_U_rim E_out diam beta_phi"
    unfolding cpass_port_U_rim_def
    by (rule mult_pos_pos[OF hE_pos humf_pos])

  have hE_pi_pos: "0 < E_out * (pi * diam)"
    by (rule mult_pos_pos[OF hE_pos hpi_d])
  have hE_pi_nn: "0 \<le> E_out * (pi * diam)"
    using hE_pi_pos by linarith
  have h_stretch:
    "(E_out * (pi * diam)) * 1 \<le> (E_out * (pi * diam)) * sqrt (helix_g_phiphi beta_phi 0 0 1)"
    by (rule mult_left_mono[OF hsqrt_ge1 hE_pi_nn])
  show "E_out * (pi * diam) \<le> cpass_port_U_rim E_out diam beta_phi"
    unfolding cpass_port_U_rim_def
    using h_stretch by (simp add: mult.assoc)
qed

(* Erweitert das Locale um die Meissner-Rueckseitengarantie T_back_ax < T_c *)
context chiral_magneto_cpass_experiment
begin

lemma certified_T_back_le_center: "T_back_ax \<le> T_center"
  unfolding T_back_ax_def q_f_def
  by (rule axial_sheath_creates_macro_gradient(3)[OF
        hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])

lemma certified_meissner_back_sub_Tc:
  assumes hTc: "T_center < T_c"
  shows "T_back_ax < T_c"
  using certified_T_back_le_center hTc by linarith

end

lemma kryo_iridium_oes_sheath_hot:
  "(80 :: real) < 11604 * ((3 / 2) / ln ((17 / 2) / 2))"
proof -
  have h80: "(80 :: real) < 350" by simp
  show ?thesis
    by (rule less_trans[OF h80 kobalt_iridium_oes_sheath_hot])
qed

interpretation kryo_supraleiter_puls: chiral_magneto_cpass_experiment
  where y0 = "7 / 64" and y1 = "175 / 352" and y2 = "25 / 64" and y3 = "1 / 352"
    and a0_0 = "- 1" and a1_0 = "0" and a2_0 = "0" and rhs0 = "- 593 / 50"
    and a0_1 = "1" and a1_1 = "3 / 2" and a2_1 = "9 / 4" and rhs1 = "53 / 4"
    and a0_2 = "- 1" and a1_2 = "- 2" and a2_2 = "- 4" and rhs2 = "- 66713 / 5000"
    and a0_3 = "1" and a1_3 = "25 / 2" and a2_3 = "625 / 4" and rhs3 = "1589 / 100"
    and c0 = "153387 / 12800" and c1 = "16497 / 20000"
    and c2 = "- 1671 / 40000" and eps = "1579 / 12800"
    and delta_E = "3 / 2" and I1_lp = "12 / 5" and I2_lp = "8"
    and I1_min = "2" and I2_max = "17 / 2"
    and T_amb = "77" and T_center = "80" and T_melt = "25763 / 20"
    and h_sheath = "95" and k_eV_K = "11604"
    and k_solid = "kappa_ph_bp 80 92 4 25 (1 / 25)" and diff_fac = "1 / 2"
    and d1 = "1 / 25" and ell_k0 = "75 / 1000000000" and lambda_sd = "50 / 1000000000"
    and Z_ir = "22560 * 4650" and Z_sub = "6300 * 5000" and cov = "1 / 2"
    and t_hop = "261" and ed_shift = "- 90" and zeeman = "0"
    and W_base = "2" and theta = "pi / 4" and p_gas = "2"
    and re_part = "0" and re_lt = "0" and re_gt = "0"
    and kB = "86173 / 1000000" and omega = "42" and E = "18" and mu = "15"
  by (unfold_locales,
      simp_all add: lp_row_slack_def kappa_ph_bp_def power_divide
                    kryo_iridium_oes_sheath_hot[simplified]
                    tilt_45deg_bounds)

definition kryo_E_cpass_out :: real where
  "kryo_E_cpass_out = cpass_port_E_field
     kryo_supraleiter_puls.J_s_forward
     ((382 / 1000000000000) ^ 2)
     (1519267 * 1000000)
     (1 / 2) (1 / 100) (3 / 25)
     500000
     ((1 / 25) / (2 * (50 / 1000000000)))
     (gorter_casimir_psi_sq kryo_supraleiter_puls.T_back_ax 92)"

definition kryo_U_cpass_out :: real where
  "kryo_U_cpass_out = cpass_port_U_rim kryo_E_cpass_out (3 / 10) (1 / 100)"

corollary kryo_supraleiter_puls_zertifikat:
  shows "reg_eps aktives_lp_register = kryo_supraleiter_puls.eps_star"
    and "kappa_ph_bp 80 92 4 25 (1 / 25) = 40000 / 12167"
    and "kryo_supraleiter_puls.T_back_ax < 92"
    and "0 < gorter_casimir_psi_sq kryo_supraleiter_puls.T_back_ax 92"
    and "kryo_supraleiter_puls.T_back_ax < kryo_supraleiter_puls.T_R_eff"
    and "kryo_supraleiter_puls.T_R_eff < 25763 / 20"
    and "kryo_supraleiter_puls.J_ph_forward = kryo_supraleiter_puls.J_s_forward"
    and "0 < kryo_supraleiter_puls.J_s_forward"
    and "0 < kryo_E_cpass_out"
    and "0 < kryo_U_cpass_out"
    and "kryo_E_cpass_out * (pi * (3 / 10)) \<le> kryo_U_cpass_out"
proof -
  show "reg_eps aktives_lp_register = kryo_supraleiter_puls.eps_star"
    unfolding aktives_lp_register_def lp_cert_defs kryo_supraleiter_puls.eps_star_def
    by simp
  show "kappa_ph_bp 80 92 4 25 (1 / 25) = 40000 / 12167"
    unfolding kappa_ph_bp_def by (simp add: power_divide)

  have hTc_center: "(80 :: real) < 92" by simp
  show h_sub_Tc: "kryo_supraleiter_puls.T_back_ax < 92"
    by (rule kryo_supraleiter_puls.certified_meissner_back_sub_Tc[OF hTc_center])
  have hTb_pos: "0 < kryo_supraleiter_puls.T_back_ax"
    by (rule kryo_supraleiter_puls.certified_T_back_pos)
  show "0 < gorter_casimir_psi_sq kryo_supraleiter_puls.T_back_ax 92"
    by (rule gorter_casimir_sub_Tc_bounds(1)[OF hTb_pos h_sub_Tc])

  show "kryo_supraleiter_puls.T_back_ax < kryo_supraleiter_puls.T_R_eff"
    by (rule kryo_supraleiter_puls.certified_kapitza_gradient)
  show "kryo_supraleiter_puls.T_R_eff < 25763 / 20"
    by (rule kryo_supraleiter_puls.certified_lattice_melt_safety)
  show "kryo_supraleiter_puls.J_ph_forward = kryo_supraleiter_puls.J_s_forward"
    by (rule kryo_supraleiter_puls.certified_spin_phonon_conservation)
  show hJs_pos: "0 < kryo_supraleiter_puls.J_s_forward"
    by (rule kryo_supraleiter_puls.certified_positive_cpass_current)

  have hA: "(0 :: real) < (382 / 1000000000000) ^ 2" by simp
  have hsc: "(0 :: real) < 1519267 * 1000000" by simp
  have hc0: "(0 :: real) \<le> 1 / 2" by simp
  have hc1: "(1 / 2 :: real) \<le> 1" by simp
  have hts: "(0 :: real) < 1 / 100" by simp
  have htl: "(1 / 100 :: real) \<le> 3 / 25" by simp
  have hxs: "(0 :: real) \<le> (1 / 25) / (2 * (50 / 1000000000))" by simp
  have hdm: "(0 :: real) < 3 / 10" by simp
  have hb1: "(- 1 :: real) < 1 / 100" by simp
  have hb2: "(1 / 100 :: real) < 1" by simp

  show "0 < kryo_E_cpass_out"
    unfolding kryo_E_cpass_out_def
    by (rule cpass_port_U_rim_positive(1)[OF hJs_pos hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  show "0 < kryo_U_cpass_out"
    unfolding kryo_U_cpass_out_def kryo_E_cpass_out_def
    by (rule cpass_port_U_rim_positive(2)[OF hJs_pos hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
  show "kryo_E_cpass_out * (pi * (3 / 10)) \<le> kryo_U_cpass_out"
    unfolding kryo_U_cpass_out_def kryo_E_cpass_out_def
    by (rule cpass_port_U_rim_positive(3)[OF hJs_pos hA hsc hc0 hc1 hts htl hxs hdm hb1 hb2])
qed

(* =========================================================================
   5E. ENCODER-KALIBRIERREGISTER & HEYDEMANN-CPASS-HELIX-BRUECKENSATZ
   Verbindet Encoder_Helix_LP_Cert.thy formal mit Born-Langevin-Metrik (5C)
   und dem CPASS-NEGF-Port (Chiral_Magneto_CPASS.thy / Elektronspin.pdf).
   ========================================================================= *)

record enc_kalib_register =
  reg_enc_c0  :: real
  reg_enc_c1  :: real
  reg_enc_c2  :: real
  reg_enc_c3  :: real
  reg_enc_c4  :: real
  reg_enc_eps :: real

definition aktives_enc_register :: enc_kalib_register where
  "aktives_enc_register = \<lparr>
     reg_enc_c0  = c0_enc,
     reg_enc_c1  = c1_enc,
     reg_enc_c2  = c2_enc,
     reg_enc_c3  = c3_enc,
     reg_enc_c4  = c4_enc,
     reg_enc_eps = eps_enc \<rparr>"

(* 1. Kausaler NEGF-Streuphasenkegel (-pi/2 < delta < pi/2 & KMS-Ruhepunkt xi_w = 0) *)
lemma cpass_spin_phase_kausalkegel:
  fixes ph_raw xi_w sgn :: real
  assumes h_raw: "abs ph_raw \<le> pi / 2"
    and hw0: "0 \<le> xi_w"
    and hw1: "xi_w < 1"
    and hsgn: "abs sgn \<le> 1"
  defines "delta \<equiv> ph_raw * xi_w * sgn"
  shows "- (pi / 2) < delta"
    and "delta < pi / 2"
    and "xi_w = 0 \<longrightarrow> delta = 0"
proof -
  have hpi_pos: "0 < pi" by (rule pi_gt_zero)
  have h2_pos: "(0 :: real) < 2" by simp
  have hpi2_pos: "0 < pi / 2"
    by (rule divide_pos_pos[OF hpi_pos h2_pos])
  have habs_w: "abs xi_w = xi_w"
    using hw0 by linarith
  have habs_d: "abs delta = (abs ph_raw * xi_w) * abs sgn"
    unfolding delta_def abs_mult habs_w ..
  have habs_raw_nn: "0 \<le> abs ph_raw" by simp
  have hprod_nn: "0 \<le> abs ph_raw * xi_w"
    by (rule mult_nonneg_nonneg[OF habs_raw_nn hw0])
  have step1_raw: "(abs ph_raw * xi_w) * abs sgn \<le> (abs ph_raw * xi_w) * 1"
    by (rule mult_left_mono[OF hsgn hprod_nn])
  have step1: "(abs ph_raw * xi_w) * abs sgn \<le> abs ph_raw * xi_w"
    using step1_raw unfolding mult_1_right .
  have step2: "abs ph_raw * xi_w \<le> (pi / 2) * xi_w"
    by (rule mult_right_mono[OF h_raw hw0])
  have step12: "(abs ph_raw * xi_w) * abs sgn \<le> (pi / 2) * xi_w"
    by (rule order_trans[OF step1 step2])
  have step3_raw: "(pi / 2) * xi_w < (pi / 2) * 1"
    by (rule mult_strict_left_mono[OF hw1 hpi2_pos])
  have step3: "(pi / 2) * xi_w < pi / 2"
    using step3_raw unfolding mult_1_right .
  have habs_lt: "abs delta < pi / 2"
    unfolding habs_d by (rule le_less_trans[OF step12 step3])
  show "- (pi / 2) < delta"
    using habs_lt unfolding abs_less_iff by simp
  show "delta < pi / 2"
    using habs_lt unfolding abs_less_iff by simp
  show "xi_w = 0 \<longrightarrow> delta = 0"
    unfolding delta_def by simp
qed

(* 2. Metrik- & SMR-Halbachsen (0 < b < a) inkl. Dunkelfenster-Referenzkreis *)
lemma cpass_smr_halbachsen_und_dunkelfenster:
  fixes sqrt_g_rr sqrt_g_phi cpass_mod :: real
  assumes h_rr_ge1: "1 \<le> sqrt_g_rr"
    and h_phi_gt_rr: "sqrt_g_rr < sqrt_g_phi"
    and h_mod_bound: "- ((1 / 2) * (sqrt_g_phi - sqrt_g_rr)) < cpass_mod"
  defines "b \<equiv> (1 / 2) * sqrt_g_rr"
    and "a \<equiv> (1 / 2) * sqrt_g_phi + cpass_mod"
  shows "0 < b"
    and "b < a"
    and "- (((1 / 2) / (1 / 2)) ^ 2 :: real) = - 1"
    and "2 * ((1 / 2) / (1 / 2)) * sin (0 :: real) = 0"
proof -
  have h_rr_pos: "0 < sqrt_g_rr"
    using h_rr_ge1 by linarith
  have h_half_pos: "(0 :: real) < 1 / 2"
    by simp
  show "0 < b"
    unfolding b_def by (rule mult_pos_pos[OF h_half_pos h_rr_pos])
  have h_diff_exp:
    "(1 / 2) * (sqrt_g_phi - sqrt_g_rr) = (1 / 2) * sqrt_g_phi - (1 / 2) * sqrt_g_rr"
    by (rule right_diff_distrib)
  have h_mod_unfold: "- ((1 / 2) * sqrt_g_phi - (1 / 2) * sqrt_g_rr) < cpass_mod"
    using h_mod_bound unfolding h_diff_exp .
  show "b < a"
    unfolding a_def b_def using h_mod_unfold by linarith
  show "- (((1 / 2) / (1 / 2)) ^ 2 :: real) = - 1"
    by simp
  show "2 * ((1 / 2) / (1 / 2)) * sin (0 :: real) = 0"
    by simp
qed

(* 3. Hauptsatz: Exakte algebraische Heydemann-Inversion (Diskriminante, sin^2 delta, u0, v0) *)
theorem cpass_helix_heydemann_bridge [spintronic_isomorphisms]:
  fixes u0 v0 a b delta :: real
  assumes hb: "0 < b"
    and hab: "b < a"
    and hdelta_gt: "- (pi / 2) < delta"
    and hdelta_lt: "delta < pi / 2"
  defines "c1 \<equiv> - ((a / b) ^ 2)"
    and "c2 \<equiv> 2 * (a / b) * sin delta"
    and "c3 \<equiv> 2 * u0 - (2 * (a / b) * sin delta) * v0"
    and "c4 \<equiv> - (2 * (- ((a / b) ^ 2)) * v0) - (2 * (a / b) * sin delta) * u0"
  shows "4 * (- c1) - c2 ^ 2 = 4 * ((a / b) ^ 2) * ((cos delta) ^ 2)"
    and "0 < 4 * (- c1) - c2 ^ 2"
    and "1 < - c1"
    and "(c2 ^ 2) / (4 * (- c1)) = (sin delta) ^ 2"
    and "(c2 < 0 \<longleftrightarrow> delta < 0) \<and> (c2 = 0 \<longleftrightarrow> delta = 0) \<and> (0 < c2 \<longleftrightarrow> 0 < delta)"
    and "(4 * (- c1) - c2 ^ 2) * u0 = - (2 * c1 * c3) + c2 * c4"
    and "(4 * (- c1) - c2 ^ 2) * v0 = c2 * c3 + 2 * c4"
    and "u0 = (- (2 * c1 * c3) + c2 * c4) / (4 * (- c1) - c2 ^ 2)"
    and "v0 = (c2 * c3 + 2 * c4) / (4 * (- c1) - c2 ^ 2)"
proof -
  let ?r = "a / b"
  let ?s = "sin delta"
  let ?c = "cos delta"
  let ?D = "4 * (- c1) - c2 ^ 2"

  have ha_pos: "0 < a"
    using hb hab by linarith
  have hr_pos: "0 < ?r"
    by (rule divide_pos_pos[OF ha_pos hb])
  have hr_gt1: "1 < ?r"
    using hb hab by (simp add: field_simps)
  have step_r1: "?r * 1 < ?r * ?r"
    by (rule mult_strict_left_mono[OF hr_gt1 hr_pos])
  have step_r2: "?r < ?r ^ 2"
    using step_r1 unfolding mult_1_right power2_eq_square[symmetric] .
  have hr_sq_gt1: "1 < ?r ^ 2"
    by (rule less_trans[OF hr_gt1 step_r2])
  have neg_c1_eq: "- c1 = ?r ^ 2"
    unfolding c1_def by simp
  show "1 < - c1"
    unfolding neg_c1_eq by (rule hr_sq_gt1)

  have h_pi_split: "(pi :: real) = pi / 2 + pi / 2"
    by (simp add: field_simps)
  have hy_gt: "0 < pi / 2 - delta"
    using hdelta_lt by linarith
  have hy_lt: "pi / 2 - delta < pi"
    using hdelta_gt h_pi_split by linarith
  have h_sin_y: "0 < sin (pi / 2 - delta)"
    by (rule sin_gt_zero[OF hy_gt hy_lt])
  have h_sin_eq_cos: "sin (pi / 2 - delta) = ?c"
    unfolding sin_diff by simp
  have hcos_pos: "0 < ?c"
    using h_sin_y unfolding h_sin_eq_cos .

  have h_two_sq: "(2 :: real) ^ 2 = 4"
    by (simp add: power2_eq_square)
  have hc2_sq: "c2 ^ 2 = 4 * (?r ^ 2) * (?s ^ 2)"
    unfolding c2_def power_mult_distrib h_two_sq ..
  have h_pyth: "1 - ?s ^ 2 = ?c ^ 2"
  proof -
    have "?c ^ 2 + ?s ^ 2 = 1" by simp
    then show ?thesis by linarith
  qed

  show h_disc_eq: "?D = 4 * (?r ^ 2) * (?c ^ 2)"
  proof -
    have "?D = (4 * (?r ^ 2)) * 1 - (4 * (?r ^ 2)) * (?s ^ 2)"
      unfolding neg_c1_eq hc2_sq mult_1_right ..
    also have "... = (4 * (?r ^ 2)) * (1 - ?s ^ 2)"
      by (simp only: right_diff_distrib)
    also have "... = 4 * (?r ^ 2) * (?c ^ 2)"
      unfolding h_pyth ..
    finally show ?thesis .
  qed

  have hr_sq_pos: "0 < ?r ^ 2"
    using hr_sq_gt1 by linarith
  have hc_sq_pos: "0 < ?c ^ 2"
    unfolding power2_eq_square by (rule mult_pos_pos[OF hcos_pos hcos_pos])
  have h4_pos: "(0 :: real) < 4"
    by simp
  have h4r_pos: "0 < 4 * (?r ^ 2)"
    by (rule mult_pos_pos[OF h4_pos hr_sq_pos])
  have h_disc_rhs_pos: "0 < 4 * (?r ^ 2) * (?c ^ 2)"
    by (rule mult_pos_pos[OF h4r_pos hc_sq_pos])
  show h_disc_gt0: "0 < ?D"
    unfolding h_disc_eq by (rule h_disc_rhs_pos)

  have h4r_neq: "4 * (?r ^ 2) \<noteq> 0"
    using h4r_pos by linarith
  show "(c2 ^ 2) / (4 * (- c1)) = ?s ^ 2"
  proof -
    have comm_eq: "4 * (?r ^ 2) * (?s ^ 2) = (?s ^ 2) * (4 * (?r ^ 2))"
      by (rule mult.commute)
    have "(c2 ^ 2) / (4 * (- c1)) = ((?s ^ 2) * (4 * (?r ^ 2))) / (4 * (?r ^ 2))"
      unfolding hc2_sq neg_c1_eq comm_eq ..
    also have "... = ?s ^ 2"
      by (rule nonzero_mult_div_cancel_right[OF h4r_neq])
    finally show ?thesis .
  qed

  have hpi_pos: "0 < pi"
    by (rule pi_gt_zero)
  have h2_pos: "(0 :: real) < 2"
    by simp
  have hpi2_pos: "0 < pi / 2"
    by (rule divide_pos_pos[OF hpi_pos h2_pos])
  have hpi2_lt_pi: "pi / 2 < pi"
    using hpi2_pos h_pi_split by linarith
  have h2r_pos: "0 < 2 * ?r"
    by (rule mult_pos_pos[OF h2_pos hr_pos])

  have imp_pos: "0 < delta \<longrightarrow> 0 < c2"
  proof
    assume hd0: "0 < delta"
    have hd_pi: "delta < pi"
      by (rule less_trans[OF hdelta_lt hpi2_lt_pi])
    have hs_pos: "0 < ?s"
      by (rule sin_gt_zero[OF hd0 hd_pi])
    show "0 < c2"
      unfolding c2_def by (rule mult_pos_pos[OF h2r_pos hs_pos])
  qed
  have imp_zero: "delta = 0 \<longrightarrow> c2 = 0"
    unfolding c2_def by simp
  have imp_neg: "delta < 0 \<longrightarrow> c2 < 0"
  proof
    assume hd0: "delta < 0"
    have hm_gt: "0 < 0 - delta"
      using hd0 by linarith
    have hm_lt: "0 - delta < pi"
      using hdelta_gt hpi2_lt_pi by linarith
    have hs_m: "0 < sin (0 - delta)"
      by (rule sin_gt_zero[OF hm_gt hm_lt])
    have hs_eq: "sin (0 - delta) = - ?s"
      unfolding sin_diff by simp
    have hs_neg: "?s < 0"
      using hs_m unfolding hs_eq by linarith
    show "c2 < 0"
      unfolding c2_def by (rule mult_pos_neg[OF h2r_pos hs_neg])
  qed
  show "(c2 < 0 \<longleftrightarrow> delta < 0) \<and> (c2 = 0 \<longleftrightarrow> delta = 0) \<and> (0 < c2 \<longleftrightarrow> 0 < delta)"
    using imp_neg imp_zero imp_pos by linarith

  have eq_c3: "c3 = 2 * u0 - c2 * v0"
    unfolding c3_def c2_def ..
  have eq_c4: "c4 = - (2 * c1 * v0) - c2 * u0"
    unfolding c4_def c1_def c2_def ..
  have h4_expand: "\<And>x :: real. 4 * x = (x + x) + (x + x)"
  proof -
    fix x :: real
    have "4 * x = (2 :: real) * (2 * x)" by simp
    also have "... = (x + x) + (x + x)" unfolding mult_2 ..
    finally show "4 * x = (x + x) + (x + x)" .
  qed

  show eq_u0: "?D * u0 = - (2 * c1 * c3) + c2 * c4"
    unfolding eq_c3 eq_c4 power2_eq_square mult_minus_right h4_expand mult_2
    by (simp add: algebra_simps)

  show eq_v0: "?D * v0 = c2 * c3 + 2 * c4"
    unfolding eq_c3 eq_c4 power2_eq_square mult_minus_right h4_expand mult_2
    by (simp add: algebra_simps)

  have hD_neq: "?D \<noteq> 0"
    using h_disc_gt0 by linarith
  show "u0 = (- (2 * c1 * c3) + c2 * c4) / ?D"
  proof -
    have comm_u0: "?D * u0 = u0 * ?D"
      by (rule mult.commute)
    have "(- (2 * c1 * c3) + c2 * c4) / ?D = (u0 * ?D) / ?D"
      unfolding eq_u0[symmetric] comm_u0 ..
    also have "... = u0"
      by (rule nonzero_mult_div_cancel_right[OF hD_neq])
    finally show ?thesis by simp
  qed
  show "v0 = (c2 * c3 + 2 * c4) / ?D"
  proof -
    have comm_v0: "?D * v0 = v0 * ?D"
      by (rule mult.commute)
    have "(c2 * c3 + 2 * c4) / ?D = (v0 * ?D) / ?D"
      unfolding eq_v0[symmetric] comm_v0 ..
    also have "... = v0"
      by (rule nonzero_mult_div_cancel_right[OF hD_neq])
    finally show ?thesis by simp
  qed
qed

(* 4. Memristive Co/Ir-Hystereseschleife (Aufheiz- vs. Abkuehlflanke E_heat < E_cool) *)
lemma cpass_iridium_memristive_hysterese:
  fixes pref J_heat J_cool th_sub th_ir cov_heat cov_cool :: real
  assumes hpref: "0 < pref"
    and hJ_pos: "0 < J_heat"
    and hJ_gain: "J_heat \<le> J_cool"
    and hth_pos: "0 < th_sub"
    and hth_ir: "th_sub < th_ir"
    and hcov_lo: "0 \<le> cov_heat"
    and hcov_inc: "cov_heat < cov_cool"
  defines "th_eff_heat \<equiv> (1 - cov_heat) * th_sub + cov_heat * th_ir"
    and "th_eff_cool \<equiv> (1 - cov_cool) * th_sub + cov_cool * th_ir"
    and "E_heat \<equiv> pref * ((1 - cov_heat) * th_sub + cov_heat * th_ir) * J_heat"
    and "E_cool \<equiv> pref * ((1 - cov_cool) * th_sub + cov_cool * th_ir) * J_cool"
  shows "0 < th_eff_heat"
    and "th_eff_heat < th_eff_cool"
    and "E_heat < E_cool"
proof -
  have eq_Eh: "E_heat = (pref * th_eff_heat) * J_heat"
    unfolding E_heat_def th_eff_heat_def ..
  have eq_Ec: "E_cool = (pref * th_eff_cool) * J_cool"
    unfolding E_cool_def th_eff_cool_def ..

  have hth_diff_pos: "0 < th_ir - th_sub"
    using hth_ir by linarith
  have hth_diff_nn: "0 \<le> th_ir - th_sub"
    using hth_diff_pos by linarith
  have th_h_id: "th_eff_heat = th_sub + cov_heat * (th_ir - th_sub)"
    unfolding th_eff_heat_def by (simp add: algebra_simps, (linarith+)?)
  have hcov_prod_nn: "0 \<le> cov_heat * (th_ir - th_sub)"
    by (rule mult_nonneg_nonneg[OF hcov_lo hth_diff_nn])
  show hth_h_pos: "0 < th_eff_heat"
    unfolding th_h_id using hth_pos hcov_prod_nn by linarith

  have hcov_diff_pos: "0 < cov_cool - cov_heat"
    using hcov_inc by linarith
  have hdelta_th_pos: "0 < (cov_cool - cov_heat) * (th_ir - th_sub)"
    by (rule mult_pos_pos[OF hcov_diff_pos hth_diff_pos])
  have hdelta_th_id:
    "th_eff_cool - th_eff_heat = (cov_cool - cov_heat) * (th_ir - th_sub)"
    unfolding th_eff_cool_def th_eff_heat_def by (simp add: algebra_simps, (linarith+)?)
  have hth_gap: "0 < th_eff_cool - th_eff_heat"
    using hdelta_th_pos unfolding hdelta_th_id[symmetric] .
  show hth_inc: "th_eff_heat < th_eff_cool"
    using hth_gap by linarith

  have hp_gap: "0 < pref * (th_eff_cool - th_eff_heat)"
    by (rule mult_pos_pos[OF hpref hth_gap])
  have hpJ_gap: "0 < (pref * (th_eff_cool - th_eff_heat)) * J_heat"
    by (rule mult_pos_pos[OF hp_gap hJ_pos])
  have hpJ_id:
    "(pref * (th_eff_cool - th_eff_heat)) * J_heat
     = (pref * th_eff_cool) * J_heat - (pref * th_eff_heat) * J_heat"
    by (simp only: right_diff_distrib left_diff_distrib)
  have step_E1: "(pref * th_eff_heat) * J_heat < (pref * th_eff_cool) * J_heat"
    using hpJ_gap unfolding hpJ_id by linarith

  have hth_c_pos: "0 < th_eff_cool"
    using hth_h_pos hth_inc by linarith
  have hpc_pos: "0 < pref * th_eff_cool"
    by (rule mult_pos_pos[OF hpref hth_c_pos])
  have hpc_nn: "0 \<le> pref * th_eff_cool"
    using hpc_pos by linarith
  have step_E2: "(pref * th_eff_cool) * J_heat \<le> (pref * th_eff_cool) * J_cool"
    by (rule mult_left_mono[OF hJ_gain hpc_nn])
  show "E_heat < E_cool"
    unfolding eq_Eh eq_Ec by (rule less_le_trans[OF step_E1 step_E2])
qed

(* 5. Zertifikats-Auswertung ueber aktives_enc_register & Brücke zur Gesamtsuite *)
corollary cpass_encoder_lp_cert_auswertung:
  defines "c1_r \<equiv> reg_enc_c1 aktives_enc_register"
    and "c2_r \<equiv> reg_enc_c2 aktives_enc_register"
    and "c3_r \<equiv> reg_enc_c3 aktives_enc_register"
    and "c4_r \<equiv> reg_enc_c4 aktives_enc_register"
  shows "reg_enc_eps aktives_enc_register = eps_enc"
    and "7 < 4 * (- c1_r) - c2_r ^ 2"
    and "2 / 1000000 < (c2_r ^ 2) / (4 * (- c1_r))"
    and "(c2_r ^ 2) / (4 * (- c1_r)) < 3 / 1000000"
    and "- (24 / 1000) < (- (2 * c1_r * c3_r) + c2_r * c4_r) / (4 * (- c1_r) - c2_r ^ 2)"
    and "(- (2 * c1_r * c3_r) + c2_r * c4_r) / (4 * (- c1_r) - c2_r ^ 2) < - (23 / 1000)"
    and "1 / 1000 < (c2_r * c3_r + 2 * c4_r) / (4 * (- c1_r) - c2_r ^ 2)"
    and "(c2_r * c3_r + 2 * c4_r) / (4 * (- c1_r) - c2_r ^ 2) < 2 / 1000"
  unfolding c1_r_def c2_r_def c3_r_def c4_r_def
            aktives_enc_register_def
            c0_enc_def c1_enc_def c2_enc_def c3_enc_def c4_enc_def eps_enc_def
  by (simp_all add: power2_eq_square)

(* =========================================================================
   5F. QUANTEN-BARRIEREN-MONOTONIE (PLANCK / WKB-ISOLATION & TINKHAM-G0)
   Zertifiziert fuer den Bilayer-Stack (d_ci, d_film) ohne freie Konstanten:
   1. WKB-Tunnelbarriere d_ci: Leckrate P_WKB faellt strikt, elektrische
      Substrat-Isolation eta_iso = 1 - P_WKB waechst strikt in (0, 1).
   2. Fuchs-Sondheimer & Tinkham-Quantenleitwert (G_0 = 2*e^2/h) ueber d_film:
      Flaechenleitwert G_sq waechst strikt, Leck-Transmission T_tinkham faellt
      strikt in (0, 1) unter Wiederverwendung von kapitza_divider_strict_mono.
   ========================================================================= *)

definition wkb_tunnel_prob :: "real \<Rightarrow> real \<Rightarrow> real" where
  "wkb_tunnel_prob kappa d_ci = exp (- ((2 * kappa) * d_ci))"

definition wkb_bilayer_isolation :: "real \<Rightarrow> real \<Rightarrow> real" where
  "wkb_bilayer_isolation kappa d_ci = 1 - wkb_tunnel_prob kappa d_ci"

definition fuchs_sondheimer_G_sq :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "fuchs_sondheimer_G_sq sigma0 l_mfp d_film =
     (sigma0 * d_film) * kapitza_divider ((3 / 8) * l_mfp) d_film"

definition tinkham_G0_trans :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "tinkham_G0_trans alpha_qed G_0 G_sq =
     1 / ((1 + (2 * alpha_qed) * (G_sq / G_0)) ^ 2)"

lemma inv_pos_strict_antimono:
  fixes x y :: real
  assumes hx: "0 < x"
    and hxy: "x < y"
  shows "1 / y < 1 / x"
proof -
  have hy: "0 < y"
    using hx hxy by linarith
  show ?thesis
    using hx hy hxy by (simp add: field_simps)
qed

lemma exp_neg_strict_antimono_and_bounds:
  fixes x y :: real
  assumes hx: "0 < x"
    and hxy: "x < y"
  shows "0 < exp (- y)"
    and "exp (- y) < exp (- x)"
    and "exp (- x) < 1"
proof -
  show "0 < exp (- y)" by simp
  show "exp (- y) < exp (- x)" using hxy by simp
  show "exp (- x) < 1" using hx by simp
qed

lemma inv_sq_strict_antimono_and_bounds:
  fixes u1 u2 :: real
  assumes hu1: "1 < u1"
    and hu_lt: "u1 < u2"
  shows "0 < 1 / (u2 ^ 2)"
    and "1 / (u2 ^ 2) < 1 / (u1 ^ 2)"
    and "1 / (u1 ^ 2) < 1"
proof -
  have hu1_pos: "0 < u1" using hu1 by linarith
  have hu2_pos: "0 < u2" using hu1_pos hu_lt by linarith

  have s1: "u1 * 1 < u1 * u1"
    by (rule mult_strict_left_mono[OF hu1 hu1_pos])
  have s1_sq: "u1 < u1 ^ 2"
    using s1 unfolding mult_1_right power2_eq_square[symmetric] .
  have hD1_gt1: "1 < u1 ^ 2"
    by (rule less_trans[OF hu1 s1_sq])
  have hD1_pos: "0 < u1 ^ 2"
    using hD1_gt1 by linarith

  have m1_raw: "u1 * u1 < u1 * u2"
    by (rule mult_strict_left_mono[OF hu_lt hu1_pos])
  have m2_raw: "u2 * u1 < u2 * u2"
    by (rule mult_strict_left_mono[OF hu_lt hu2_pos])
  have m2: "u1 * u2 < u2 * u2"
    using m2_raw unfolding mult.commute[of u2 u1] .
  have hD_lt: "u1 ^ 2 < u2 ^ 2"
    using less_trans[OF m1_raw m2] unfolding power2_eq_square[symmetric] .
  have hD2_pos: "0 < u2 ^ 2"
    using hD1_pos hD_lt by linarith

  have one_pos: "(0 :: real) < 1" by simp
  show "0 < 1 / (u2 ^ 2)"
    by (rule divide_pos_pos[OF one_pos hD2_pos])
  show "1 / (u2 ^ 2) < 1 / (u1 ^ 2)"
    by (rule inv_pos_strict_antimono[OF hD1_pos hD_lt])
  have inv1_lt: "1 / (u1 ^ 2) < 1 / 1"
    by (rule inv_pos_strict_antimono[OF one_pos hD1_gt1])
  show "1 / (u1 ^ 2) < 1"
    using inv1_lt by simp
qed

theorem planck_wkb_tinkham_bilayer_monotonicity [spintronic_isomorphisms]:
  fixes kappa d_ci1 d_ci2 :: real
    and sigma0 l_mfp d_f1 d_f2 alpha_qed G_0 :: real
  assumes hkappa: "0 < kappa"
    and hd_ci1: "0 < d_ci1"
    and hd_ci_lt: "d_ci1 < d_ci2"
    and hsig0: "0 < sigma0"
    and hlmfp: "0 < l_mfp"
    and hdf1: "0 < d_f1"
    and hdf_lt: "d_f1 < d_f2"
    and halpha: "0 < alpha_qed"
    and hG0: "0 < G_0"
  defines "G_sq_1 \<equiv> fuchs_sondheimer_G_sq sigma0 l_mfp d_f1"
    and "G_sq_2 \<equiv> fuchs_sondheimer_G_sq sigma0 l_mfp d_f2"
  shows "wkb_tunnel_prob kappa d_ci1 + wkb_bilayer_isolation kappa d_ci1 = 1"
    and "0 < wkb_tunnel_prob kappa d_ci2"
    and "wkb_tunnel_prob kappa d_ci2 < wkb_tunnel_prob kappa d_ci1"
    and "wkb_tunnel_prob kappa d_ci1 < 1"
    and "0 < wkb_bilayer_isolation kappa d_ci1"
    and "wkb_bilayer_isolation kappa d_ci1 < wkb_bilayer_isolation kappa d_ci2"
    and "wkb_bilayer_isolation kappa d_ci2 < 1"
    and "0 < G_sq_1"
    and "G_sq_1 < G_sq_2"
    and "0 < tinkham_G0_trans alpha_qed G_0 G_sq_2"
    and "tinkham_G0_trans alpha_qed G_0 G_sq_2 < tinkham_G0_trans alpha_qed G_0 G_sq_1"
    and "tinkham_G0_trans alpha_qed G_0 G_sq_1 < 1"
proof -
  show "wkb_tunnel_prob kappa d_ci1 + wkb_bilayer_isolation kappa d_ci1 = 1"
    unfolding wkb_bilayer_isolation_def by simp

  have h2_pos: "(0 :: real) < 2" by simp
  have h2k_pos: "0 < 2 * kappa"
    by (rule mult_pos_pos[OF h2_pos hkappa])
  have h_arg1_pos: "0 < (2 * kappa) * d_ci1"
    by (rule mult_pos_pos[OF h2k_pos hd_ci1])
  have h_arg_lt: "(2 * kappa) * d_ci1 < (2 * kappa) * d_ci2"
    by (rule mult_strict_left_mono[OF hd_ci_lt h2k_pos])

  show hp2_pos: "0 < wkb_tunnel_prob kappa d_ci2"
    unfolding wkb_tunnel_prob_def
    by (rule exp_neg_strict_antimono_and_bounds(1)[OF h_arg1_pos h_arg_lt])
  show hp_mono: "wkb_tunnel_prob kappa d_ci2 < wkb_tunnel_prob kappa d_ci1"
    unfolding wkb_tunnel_prob_def
    by (rule exp_neg_strict_antimono_and_bounds(2)[OF h_arg1_pos h_arg_lt])
  show hp1_lt1: "wkb_tunnel_prob kappa d_ci1 < 1"
    unfolding wkb_tunnel_prob_def
    by (rule exp_neg_strict_antimono_and_bounds(3)[OF h_arg1_pos h_arg_lt])

  show "0 < wkb_bilayer_isolation kappa d_ci1"
    unfolding wkb_bilayer_isolation_def using hp1_lt1 by linarith
  show "wkb_bilayer_isolation kappa d_ci1 < wkb_bilayer_isolation kappa d_ci2"
    unfolding wkb_bilayer_isolation_def using hp_mono by linarith
  show "wkb_bilayer_isolation kappa d_ci2 < 1"
    unfolding wkb_bilayer_isolation_def using hp2_pos by linarith

  have h38_pos: "(0 :: real) < 3 / 8" by simp
  have ha_mfp: "0 < (3 / 8) * l_mfp"
    by (rule mult_pos_pos[OF h38_pos hlmfp])
  have hden1_pos: "0 < (3 / 8) * l_mfp + d_f1"
    using ha_mfp hdf1 by linarith
  have hkap1_pos: "0 < kapitza_divider ((3 / 8) * l_mfp) d_f1"
    unfolding kapitza_divider_def by (rule divide_pos_pos[OF hdf1 hden1_pos])
  have hkap_lt: "kapitza_divider ((3 / 8) * l_mfp) d_f1 < kapitza_divider ((3 / 8) * l_mfp) d_f2"
    by (rule kapitza_divider_strict_mono[OF ha_mfp hdf1 hdf_lt])

  have hsd1_pos: "0 < sigma0 * d_f1"
    by (rule mult_pos_pos[OF hsig0 hdf1])
  have hsd_lt: "sigma0 * d_f1 < sigma0 * d_f2"
    by (rule mult_strict_left_mono[OF hdf_lt hsig0])
  have hsd2_pos: "0 < sigma0 * d_f2"
    using hsd1_pos hsd_lt by linarith

  show hG1_pos: "0 < G_sq_1"
    unfolding G_sq_1_def fuchs_sondheimer_G_sq_def
    by (rule mult_pos_pos[OF hsd1_pos hkap1_pos])

  let ?k1 = "kapitza_divider ((3 / 8) * l_mfp) d_f1"
  let ?k2 = "kapitza_divider ((3 / 8) * l_mfp) d_f2"
  have g_step1_raw: "?k1 * (sigma0 * d_f1) < ?k1 * (sigma0 * d_f2)"
    by (rule mult_strict_left_mono[OF hsd_lt hkap1_pos])
  have g_step1: "(sigma0 * d_f1) * ?k1 < (sigma0 * d_f2) * ?k1"
    using g_step1_raw
    unfolding mult.commute[of ?k1 "sigma0 * d_f1"] mult.commute[of ?k1 "sigma0 * d_f2"] .
  have g_step2: "(sigma0 * d_f2) * ?k1 < (sigma0 * d_f2) * ?k2"
    by (rule mult_strict_left_mono[OF hkap_lt hsd2_pos])
  show hG_lt: "G_sq_1 < G_sq_2"
    unfolding G_sq_1_def G_sq_2_def fuchs_sondheimer_G_sq_def
    by (rule less_trans[OF g_step1 g_step2])

  have h2a_pos: "0 < 2 * alpha_qed"
    by (rule mult_pos_pos[OF h2_pos halpha])
  have hrat1_pos: "0 < G_sq_1 / G_0"
    by (rule divide_pos_pos[OF hG1_pos hG0])
  have hG_diff: "0 < G_sq_2 - G_sq_1"
    using hG_lt by linarith
  have hdiv_diff: "0 < (G_sq_2 - G_sq_1) / G_0"
    by (rule divide_pos_pos[OF hG_diff hG0])
  have hrat_lt: "G_sq_1 / G_0 < G_sq_2 / G_0"
    using hdiv_diff unfolding diff_divide_distrib by linarith

  have ht1_pos: "0 < (2 * alpha_qed) * (G_sq_1 / G_0)"
    by (rule mult_pos_pos[OF h2a_pos hrat1_pos])
  have ht_lt: "(2 * alpha_qed) * (G_sq_1 / G_0) < (2 * alpha_qed) * (G_sq_2 / G_0)"
    by (rule mult_strict_left_mono[OF hrat_lt h2a_pos])

  let ?u1 = "1 + (2 * alpha_qed) * (G_sq_1 / G_0)"
  let ?u2 = "1 + (2 * alpha_qed) * (G_sq_2 / G_0)"
  have hu1_gt1: "1 < ?u1"
    using ht1_pos by linarith
  have hu_lt: "?u1 < ?u2"
    using ht_lt by linarith

  show "0 < tinkham_G0_trans alpha_qed G_0 G_sq_2"
    unfolding tinkham_G0_trans_def
    by (rule inv_sq_strict_antimono_and_bounds(1)[OF hu1_gt1 hu_lt])
  show "tinkham_G0_trans alpha_qed G_0 G_sq_2 < tinkham_G0_trans alpha_qed G_0 G_sq_1"
    unfolding tinkham_G0_trans_def
    by (rule inv_sq_strict_antimono_and_bounds(2)[OF hu1_gt1 hu_lt])
  show "tinkham_G0_trans alpha_qed G_0 G_sq_1 < 1"
    unfolding tinkham_G0_trans_def
    by (rule inv_sq_strict_antimono_and_bounds(3)[OF hu1_gt1 hu_lt])
qed

(* =========================================================================
   5G. SCBA-PORT-ORAKEL (SCHNITTSTELLEN-LOCALE) & DISKRETE SHIFT-ADJUNGIERTHEIT
   1. Kapselt den konvergierten 40-Schritt-SCBA-Kern (Spinmodul.py) als
      explizites Port-Orakel mit KMS-Gleichgewicht, Vorzeichenkonsistenz,
      Kausalitaet und Schranken (ohne verfruehten Banach/Krawczyk-Zwang).
   2. Beweist auf endlichen Vektoren {..<N} die exakte Index-Adjungiertheit
      der abgeschnittenen Gitter-Shifts (E - k*dE <-> E + k*dE) aus
      _faltung_shift als Fundament fuer spaetere diskrete Fixpunkt-Zertifikate.
   ========================================================================= *)

locale cpass_port_oracle =
  fixes T_melt      :: real
    and J_max       :: real
    and eps_cons    :: real
    and J_s_scba    :: "real \<Rightarrow> real \<Rightarrow> real"
    and J_ph_scba   :: "real \<Rightarrow> real \<Rightarrow> real"
    and xi_scba     :: "real \<Rightarrow> real \<Rightarrow> real"
    and xi_w_scba   :: "real \<Rightarrow> real \<Rightarrow> real"
    and Im_Sig_up   :: "real \<Rightarrow> real \<Rightarrow> real"
    and Im_Sig_dn   :: "real \<Rightarrow> real \<Rightarrow> real"
    and ph_skew_raw :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes hTmelt_pos: "0 < T_melt"
    and hJmax_pos:    "0 < J_max"
    and heps_nn:      "0 \<le> eps_cons"
    (* 1. KMS-Gleichgewicht bei T_L = T_R = T *)
    and kms_J_s:      "\<And>T. \<lbrakk>0 < T; T < T_melt\<rbrakk> \<Longrightarrow> J_s_scba T T = 0"
    and kms_J_ph:     "\<And>T. \<lbrakk>0 < T; T < T_melt\<rbrakk> \<Longrightarrow> J_ph_scba T T = 0"
    and kms_xi:       "\<And>T. \<lbrakk>0 < T; T < T_melt\<rbrakk> \<Longrightarrow> xi_scba T T = 0"
    and kms_xi_w:     "\<And>T. \<lbrakk>0 < T; T < T_melt\<rbrakk> \<Longrightarrow> xi_w_scba T T = 0"
    (* 2. Strikte thermische Vorzeichenkonsistenz (Vorwaertsstrom J_s = -I_s_mev) *)
    and sign_fwd:     "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_R; T_R < T_melt\<rbrakk>
                       \<Longrightarrow> 0 < J_s_scba T_L T_R"
    and sign_rev:     "\<And>T_L T_R. \<lbrakk>0 < T_R; T_R < T_L; T_L < T_melt\<rbrakk>
                       \<Longrightarrow> J_s_scba T_L T_R < 0"
    (* 3. Kausalitaet ohne Klemmung, Erhaltungsresiduum & Beschraenktheit *)
    and scba_causal_up:  "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> Im_Sig_up T_L T_R \<le> 0"
    and scba_causal_dn:  "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> Im_Sig_dn T_L T_R \<le> 0"
    and scba_cons_bound: "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> abs (J_s_scba T_L T_R - J_ph_scba T_L T_R) \<le> eps_cons"
    and scba_J_bound:    "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> abs (J_s_scba T_L T_R) \<le> J_max"
    and scba_ph_cone:    "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> abs (ph_skew_raw T_L T_R) \<le> pi / 2"
    and scba_xi_w_lo:    "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> 0 \<le> xi_w_scba T_L T_R"
    and scba_xi_w_hi:    "\<And>T_L T_R. \<lbrakk>0 < T_L; T_L < T_melt; 0 < T_R; T_R < T_melt\<rbrakk>
                          \<Longrightarrow> xi_w_scba T_L T_R < 1"
begin

definition oracle_scatter_phase :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "oracle_scatter_phase T_L T_R sgn =
     ph_skew_raw T_L T_R * xi_w_scba T_L T_R * sgn"

(* Thermisches Spin-Dioden-Verhaeltnis exakt nach Spinmodul.py Gl. (15) *)
definition oracle_rectification_eta :: "real \<Rightarrow> real \<Rightarrow> real" where
  "oracle_rectification_eta T_0 dT =
     abs (J_s_scba (T_0 + dT / 2) (T_0 - dT / 2))
     / abs (J_s_scba (T_0 - dT / 2) (T_0 + dT / 2))"

lemma oracle_kms_and_dissipation:
  fixes T_L T_R :: real
  assumes hTL_pos: "0 < T_L" and hTL_lt: "T_L < T_melt"
    and hTR_pos: "0 < T_R" and hTR_lt: "T_R < T_melt"
  shows "(J_s_scba T_L T_R = 0) \<longleftrightarrow> (T_L = T_R)"
    and "(0 < J_s_scba T_L T_R) \<longleftrightarrow> (T_L < T_R)"
    and "(J_s_scba T_L T_R < 0) \<longleftrightarrow> (T_R < T_L)"
    and "0 \<le> (T_R - T_L) * J_s_scba T_L T_R"
    and "T_L \<noteq> T_R \<longrightarrow> 0 < (T_R - T_L) * J_s_scba T_L T_R"
    and "abs (J_ph_scba T_L T_R) \<le> J_max + eps_cons"
proof -
  have eq_case: "T_L = T_R \<Longrightarrow> J_s_scba T_L T_R = 0"
    using kms_J_s[OF hTR_pos hTR_lt] by simp
  have lt_case: "T_L < T_R \<Longrightarrow> 0 < J_s_scba T_L T_R"
    by (rule sign_fwd[OF hTL_pos _ hTR_lt])
  have gt_case: "T_R < T_L \<Longrightarrow> J_s_scba T_L T_R < 0"
    by (rule sign_rev[OF hTR_pos _ hTL_lt])

  show "(J_s_scba T_L T_R = 0) \<longleftrightarrow> (T_L = T_R)"
    using eq_case lt_case gt_case by linarith
  show "(0 < J_s_scba T_L T_R) \<longleftrightarrow> (T_L < T_R)"
    using eq_case lt_case gt_case by linarith
  show "(J_s_scba T_L T_R < 0) \<longleftrightarrow> (T_R < T_L)"
    using eq_case lt_case gt_case by linarith

  have h_diss:
    "(T_L = T_R \<and> (T_R - T_L) * J_s_scba T_L T_R = 0)
     \<or> (T_L \<noteq> T_R \<and> 0 < (T_R - T_L) * J_s_scba T_L T_R)"
  proof (cases "T_L = T_R")
    case True
    then show ?thesis by simp
  next
    case False
    then have "T_L < T_R \<or> T_R < T_L" by linarith
    then show ?thesis
    proof
      assume hlt: "T_L < T_R"
      have hd_pos: "0 < T_R - T_L" using hlt by linarith
      have hJ_pos: "0 < J_s_scba T_L T_R" by (rule lt_case[OF hlt])
      have hp: "0 < (T_R - T_L) * J_s_scba T_L T_R"
        by (rule mult_pos_pos[OF hd_pos hJ_pos])
      show ?thesis using False hp by blast
    next
      assume hgt: "T_R < T_L"
      have hd_pos: "0 < T_L - T_R" using hgt by linarith
      have hJ_neg: "J_s_scba T_L T_R < 0" by (rule gt_case[OF hgt])
      have hmJ_pos: "0 < - J_s_scba T_L T_R" using hJ_neg by linarith
      have hp_neg: "0 < (T_L - T_R) * (- J_s_scba T_L T_R)"
        by (rule mult_pos_pos[OF hd_pos hmJ_pos])
      have eq_prod: "(T_L - T_R) * (- J_s_scba T_L T_R) = (T_R - T_L) * J_s_scba T_L T_R"
        by (simp add: algebra_simps)
      have hp: "0 < (T_R - T_L) * J_s_scba T_L T_R"
        using hp_neg unfolding eq_prod .
      show ?thesis using False hp by blast
    qed
  qed

  show "0 \<le> (T_R - T_L) * J_s_scba T_L T_R"
    using h_diss by linarith
  show "T_L \<noteq> T_R \<longrightarrow> 0 < (T_R - T_L) * J_s_scba T_L T_R"
    using h_diss by linarith

  have hJ_b: "abs (J_s_scba T_L T_R) \<le> J_max"
    by (rule scba_J_bound[OF hTL_pos hTL_lt hTR_pos hTR_lt])
  have hC_b: "abs (J_s_scba T_L T_R - J_ph_scba T_L T_R) \<le> eps_cons"
    by (rule scba_cons_bound[OF hTL_pos hTL_lt hTR_pos hTR_lt])
  show "abs (J_ph_scba T_L T_R) \<le> J_max + eps_cons"
    using hJ_b hC_b by linarith
qed

(* Bruecke zu 5B (Dyson-Propagator) und 5E (Heydemann-Streuphasenkegel) *)
lemma oracle_dyson_and_phase_bridge:
  fixes T_L T_R E_probe H_dot Re_SigL Gamma_L Re_Sig_u Re_Sig_d sgn :: real
  assumes hTL_pos: "0 < T_L" and hTL_lt: "T_L < T_melt"
    and hTR_pos: "0 < T_R" and hTR_lt: "T_R < T_melt"
    and hGamL: "0 < Gamma_L"
    and hsgn: "abs sgn \<le> 1"
  shows "0 < (cmod (dyson_G_retarded E_probe H_dot Re_SigL Gamma_L
                      Re_Sig_u (Im_Sig_up T_L T_R))) ^ 2"
    and "0 < (cmod (dyson_G_retarded E_probe H_dot Re_SigL Gamma_L
                      Re_Sig_d (Im_Sig_dn T_L T_R))) ^ 2"
    and "- (pi / 2) < oracle_scatter_phase T_L T_R sgn"
    and "oracle_scatter_phase T_L T_R sgn < pi / 2"
    and "T_L = T_R \<longrightarrow> oracle_scatter_phase T_L T_R sgn = 0"
proof -
  have hIm_u: "Im_Sig_up T_L T_R \<le> 0"
    by (rule scba_causal_up[OF hTL_pos hTL_lt hTR_pos hTR_lt])
  have hIm_d: "Im_Sig_dn T_L T_R \<le> 0"
    by (rule scba_causal_dn[OF hTL_pos hTL_lt hTR_pos hTR_lt])
  show "0 < (cmod (dyson_G_retarded E_probe H_dot Re_SigL Gamma_L
                     Re_Sig_u (Im_Sig_up T_L T_R))) ^ 2"
    by (rule dyson_retarded_lorentzian(3)[OF hGamL hIm_u])
  show "0 < (cmod (dyson_G_retarded E_probe H_dot Re_SigL Gamma_L
                     Re_Sig_d (Im_Sig_dn T_L T_R))) ^ 2"
    by (rule dyson_retarded_lorentzian(3)[OF hGamL hIm_d])

  have h_raw: "abs (ph_skew_raw T_L T_R) \<le> pi / 2"
    by (rule scba_ph_cone[OF hTL_pos hTL_lt hTR_pos hTR_lt])
  have hw0: "0 \<le> xi_w_scba T_L T_R"
    by (rule scba_xi_w_lo[OF hTL_pos hTL_lt hTR_pos hTR_lt])
  have hw1: "xi_w_scba T_L T_R < 1"
    by (rule scba_xi_w_hi[OF hTL_pos hTL_lt hTR_pos hTR_lt])

  show "- (pi / 2) < oracle_scatter_phase T_L T_R sgn"
    unfolding oracle_scatter_phase_def
    by (rule cpass_spin_phase_kausalkegel(1)[OF h_raw hw0 hw1 hsgn])
  show "oracle_scatter_phase T_L T_R sgn < pi / 2"
    unfolding oracle_scatter_phase_def
    by (rule cpass_spin_phase_kausalkegel(2)[OF h_raw hw0 hw1 hsgn])
  show "T_L = T_R \<longrightarrow> oracle_scatter_phase T_L T_R sgn = 0"
  proof
    assume heq: "T_L = T_R"
    have hw_z: "xi_w_scba T_R T_R = 0"
      by (rule kms_xi_w[OF hTR_pos hTR_lt])
    show "oracle_scatter_phase T_L T_R sgn = 0"
      unfolding oracle_scatter_phase_def heq hw_z by simp
  qed
qed

(* Bruecke zu 5D (Port-Randspannung U_cpass & KMS-Nullpunkt) sowie Spin-Diode Gl. (15) *)
lemma oracle_port_rim_and_diode_well_posed:
  fixes T_L T_R T_0 dT :: real
    and A_chan hbar_e_scale cov theta_sh_sub theta_sh_ir sigma_qp x_sd psi_sq :: real
    and diam beta_phi :: real
  assumes hTL_pos: "0 < T_L" and hgrad: "T_L < T_R" and hTR_lt: "T_R < T_melt"
    and hdT_pos: "0 < dT"
    and hTlo_pos: "0 < T_0 - dT / 2"
    and hThi_lt: "T_0 + dT / 2 < T_melt"
    and hA: "0 < A_chan"
    and hscale: "0 < hbar_e_scale"
    and hcov0: "0 \<le> cov" and hcov1: "cov \<le> 1"
    and hth_sub: "0 < theta_sh_sub" and hth_le: "theta_sh_sub \<le> theta_sh_ir"
    and hxsd: "0 \<le> x_sd"
    and hdiam: "0 < diam"
    and hbp_gt: "- 1 < beta_phi" and hbp_lt: "beta_phi < 1"
  defines "E_fwd \<equiv> cpass_port_E_field (J_s_scba T_L T_R) A_chan hbar_e_scale
                      cov theta_sh_sub theta_sh_ir sigma_qp x_sd psi_sq"
    and "E_kms \<equiv> cpass_port_E_field (J_s_scba T_L T_L) A_chan hbar_e_scale
                      cov theta_sh_sub theta_sh_ir sigma_qp x_sd psi_sq"
  shows "0 < E_fwd"
    and "0 < cpass_port_U_rim E_fwd diam beta_phi"
    and "E_fwd * (pi * diam) \<le> cpass_port_U_rim E_fwd diam beta_phi"
    and "E_kms = 0"
    and "cpass_port_U_rim E_kms diam beta_phi = 0"
    and "0 < oracle_rectification_eta T_0 dT"
proof -
  have hJs_pos: "0 < J_s_scba T_L T_R"
    by (rule sign_fwd[OF hTL_pos hgrad hTR_lt])
  show "0 < E_fwd"
    unfolding E_fwd_def
    by (rule cpass_port_U_rim_positive(1)[OF
          hJs_pos hA hscale hcov0 hcov1 hth_sub hth_le hxsd hdiam hbp_gt hbp_lt])
  show "0 < cpass_port_U_rim E_fwd diam beta_phi"
    unfolding E_fwd_def
    by (rule cpass_port_U_rim_positive(2)[OF
          hJs_pos hA hscale hcov0 hcov1 hth_sub hth_le hxsd hdiam hbp_gt hbp_lt])
  show "E_fwd * (pi * diam) \<le> cpass_port_U_rim E_fwd diam beta_phi"
    unfolding E_fwd_def
    by (rule cpass_port_U_rim_positive(3)[OF
          hJs_pos hA hscale hcov0 hcov1 hth_sub hth_le hxsd hdiam hbp_gt hbp_lt])

  have hTL_lt: "T_L < T_melt" using hgrad hTR_lt by linarith
  have hJs_kms: "J_s_scba T_L T_L = 0"
    by (rule kms_J_s[OF hTL_pos hTL_lt])
  show hEkms_z: "E_kms = 0"
    unfolding E_kms_def hJs_kms cpass_port_E_field_def Let_def by simp
  show "cpass_port_U_rim E_kms diam beta_phi = 0"
    unfolding cpass_port_U_rim_def hEkms_z by simp

  have hlo_lt_hi: "T_0 - dT / 2 < T_0 + dT / 2" using hdT_pos by linarith
  have hnum_neg: "J_s_scba (T_0 + dT / 2) (T_0 - dT / 2) < 0"
    by (rule sign_rev[OF hTlo_pos hlo_lt_hi hThi_lt])
  have hden_pos: "0 < J_s_scba (T_0 - dT / 2) (T_0 + dT / 2)"
    by (rule sign_fwd[OF hTlo_pos hlo_lt_hi hThi_lt])
  have hnum_abs_pos: "0 < abs (J_s_scba (T_0 + dT / 2) (T_0 - dT / 2))"
    using hnum_neg by linarith
  have hden_abs_pos: "0 < abs (J_s_scba (T_0 - dT / 2) (T_0 + dT / 2))"
    using hden_pos by linarith
  show "0 < oracle_rectification_eta T_0 dT"
    unfolding oracle_rectification_eta_def
    by (rule divide_pos_pos[OF hnum_abs_pos hden_abs_pos])
qed

end

(* Konsistenz-Nachweis (Non-Vacuity) fuer cpass_port_oracle & Vorlage fuer SymPy-Zertifikate *)
interpretation cpass_linear_ref_oracle: cpass_port_oracle
  where T_melt      = "25763 / 20"
    and J_max       = "25763 / 20"
    and eps_cons    = "0"
    and J_s_scba    = "\<lambda>T_L T_R. T_R - T_L"
    and J_ph_scba   = "\<lambda>T_L T_R. T_R - T_L"
    and xi_scba     = "\<lambda>T_L T_R. T_R - T_L"
    and xi_w_scba   = "\<lambda>T_L T_R. abs (T_R - T_L) / (25763 / 10)"
    and Im_Sig_up   = "\<lambda>T_L T_R. - 1"
    and Im_Sig_dn   = "\<lambda>T_L T_R. - 1"
    and ph_skew_raw = "\<lambda>T_L T_R. pi / 4"
proof (unfold_locales)
  show "(0 :: real) < 25763 / 20" by simp
  show "(0 :: real) < 25763 / 20" by simp
  show "(0 :: real) \<le> 0" by simp
  show "\<And>T :: real. \<lbrakk>0 < T; T < 25763 / 20\<rbrakk> \<Longrightarrow> T - T = 0" by simp
  show "\<And>T :: real. \<lbrakk>0 < T; T < 25763 / 20\<rbrakk> \<Longrightarrow> T - T = 0" by simp
  show "\<And>T :: real. \<lbrakk>0 < T; T < 25763 / 20\<rbrakk> \<Longrightarrow> T - T = 0" by simp
  show "\<And>T :: real. \<lbrakk>0 < T; T < 25763 / 20\<rbrakk> \<Longrightarrow> abs (T - T) / (25763 / 10) = 0" by simp
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < T_R; T_R < 25763 / 20\<rbrakk> \<Longrightarrow> 0 < T_R - T_L"
    by linarith
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_R; T_R < T_L; T_L < 25763 / 20\<rbrakk> \<Longrightarrow> T_R - T_L < 0"
    by linarith
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> (- 1 :: real) \<le> 0" by simp
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> (- 1 :: real) \<le> 0" by simp
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> abs ((T_R - T_L) - (T_R - T_L)) \<le> 0" by simp
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> abs (T_R - T_L) \<le> 25763 / 20" by linarith
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> abs (pi / 4) \<le> pi / 2"
    using pi_gt_zero by linarith
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> 0 \<le> abs (T_R - T_L) / (25763 / 10)" by linarith
  show "\<And>T_L T_R :: real. \<lbrakk>0 < T_L; T_L < 25763 / 20; 0 < T_R; T_R < 25763 / 20\<rbrakk>
        \<Longrightarrow> abs (T_R - T_L) / (25763 / 10) < 1" by linarith
qed

(* -------------------------------------------------------------------------
   Teil 5G.2: Exakte Index-Adjungiertheit der endlichen Gitter-Shifts
   Modelliere result[k:] += g[:-k] * w (sign_shift = -1, E - k*dE) und
   result[:-k] += f[k:] * w (sign_shift = +1, E + k*dE) auf {..<N}.
   ------------------------------------------------------------------------- *)

definition grid_shift_minus ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a :: comm_ring_1) \<Rightarrow> nat \<Rightarrow> 'a"
where
  "grid_shift_minus N k g i = (if k \<le> i \<and> i < N then g (i - k) else 0)"

definition grid_shift_plus ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a :: comm_ring_1) \<Rightarrow> nat \<Rightarrow> 'a"
where
  "grid_shift_plus N k f j = (if j + k < N then f (j + k) else 0)"

lemma sum_lessThan_prefix_zero:
  fixes m r :: nat
    and h :: "nat \<Rightarrow> 'a :: comm_monoid_add"
  shows "(\<Sum>j < m + r. (if j < m then h j else 0)) = (\<Sum>j < m. h j)"
proof (induct r)
  case 0
  have eq_m: "m + 0 = m" by simp
  show ?case
    unfolding eq_m by (intro sum.cong refl) simp
next
  case (Suc r)
  show ?case
    using Suc.hyps by simp
qed

lemma grid_shift_minus_sum_eval:
  fixes k m :: nat
    and f g :: "nat \<Rightarrow> 'a :: comm_ring_1"
  shows "(\<Sum>i < k + m. f i * grid_shift_minus (k + m) k g i)
         = (\<Sum>j < m. f (j + k) * g j)"
proof (induct m)
  case 0
  have eq_k: "k + 0 = k" by simp
  have all_zero:
    "\<And>i. i \<in> {..<k} \<Longrightarrow> f i * grid_shift_minus k k g i = 0"
    unfolding grid_shift_minus_def by simp
  have lhs_z: "(\<Sum>i < k. f i * grid_shift_minus k k g i) = (\<Sum>i < k. 0)"
    by (intro sum.cong refl all_zero)
  show ?case
    unfolding eq_k lhs_z by simp
next
  case (Suc m)
  have eq_suc: "k + Suc m = Suc (k + m)" by simp
  have cong_prev:
    "(\<Sum>i < k + m. f i * grid_shift_minus (Suc (k + m)) k g i)
     = (\<Sum>i < k + m. f i * grid_shift_minus (k + m) k g i)"
  proof (intro sum.cong refl)
    fix i
    assume "i \<in> {..<k + m}"
    then have "i < k + m" by simp
    then show "f i * grid_shift_minus (Suc (k + m)) k g i
             = f i * grid_shift_minus (k + m) k g i"
      unfolding grid_shift_minus_def by simp
  qed
  have last_term:
    "f (k + m) * grid_shift_minus (Suc (k + m)) k g (k + m) = f (m + k) * g m"
    unfolding grid_shift_minus_def by (simp add: add.commute)
  show ?case
    unfolding eq_suc sum.lessThan_Suc cong_prev Suc.hyps last_term by simp
qed

lemma grid_shift_plus_sum_eval:
  fixes k m :: nat
    and f g :: "nat \<Rightarrow> 'a :: comm_ring_1"
  shows "(\<Sum>j < k + m. grid_shift_plus (k + m) k f j * g j)
         = (\<Sum>j < m. f (j + k) * g j)"
proof -
  have eq_km: "k + m = m + k" by (rule add.commute)
  have rew_sum:
    "(\<Sum>j < m + k. grid_shift_plus (m + k) k f j * g j)
     = (\<Sum>j < m + k. (if j < m then f (j + k) * g j else 0))"
  proof (intro sum.cong refl)
    fix j
    assume "j \<in> {..<m + k}"
    show "grid_shift_plus (m + k) k f j * g j
          = (if j < m then f (j + k) * g j else 0)"
    proof (cases "j < m")
      case True
      then show ?thesis unfolding grid_shift_plus_def by simp
    next
      case False
      then show ?thesis unfolding grid_shift_plus_def by simp
    qed
  qed
  show ?thesis
    unfolding eq_km rew_sum
    by (rule sum_lessThan_prefix_zero)
qed

theorem grid_shift_index_adjoint [spintronic_isomorphisms]:
  fixes N k :: nat
    and f g :: "nat \<Rightarrow> 'a :: comm_ring_1"
  shows "(\<Sum>i < N. f i * grid_shift_minus N k g i)
         = (\<Sum>j < N. grid_shift_plus N k f j * g j)"
proof (cases "N \<le> k")
  case True
  have lhs_zero:
    "(\<Sum>i < N. f i * grid_shift_minus N k g i) = (\<Sum>i < N. 0)"
  proof (intro sum.cong refl)
    fix i
    assume "i \<in> {..<N}"
    then have "i < N" by simp
    then have "\<not> (k \<le> i)" using True by linarith
    then show "f i * grid_shift_minus N k g i = 0"
      unfolding grid_shift_minus_def by simp
  qed
  have rhs_zero:
    "(\<Sum>j < N. grid_shift_plus N k f j * g j) = (\<Sum>j < N. 0)"
  proof (intro sum.cong refl)
    fix j
    assume "j \<in> {..<N}"
    have "\<not> (j + k < N)" using True by linarith
    then show "grid_shift_plus N k f j * g j = 0"
      unfolding grid_shift_plus_def by simp
  qed
  show ?thesis
    unfolding lhs_zero rhs_zero by simp
next
  case False
  define m where "m = N - k"
  have eq_N: "N = k + m"
    unfolding m_def using False by linarith
  have lhs_ev:
    "(\<Sum>i < k + m. f i * grid_shift_minus (k + m) k g i)
     = (\<Sum>j < m. f (j + k) * g j)"
    by (rule grid_shift_minus_sum_eval)
  have rhs_ev:
    "(\<Sum>j < k + m. grid_shift_plus (k + m) k f j * g j)
     = (\<Sum>j < m. f (j + k) * g j)"
    by (rule grid_shift_plus_sum_eval)
  show ?thesis
    unfolding eq_N lhs_ev rhs_ev ..
qed

corollary grid_shift_weighted_adjoint [spintronic_isomorphisms]:
  fixes N k :: nat
    and w :: "'a :: comm_ring_1"
    and f g :: "nat \<Rightarrow> 'a"
  shows "(\<Sum>i < N. f i * (grid_shift_minus N k g i * w))
         = (\<Sum>j < N. (grid_shift_plus N k f j * w) * g j)"
proof -
  let ?fw = "\<lambda>i. f i * w"
  have lhs_rearr:
    "(\<Sum>i < N. f i * (grid_shift_minus N k g i * w))
     = (\<Sum>i < N. ?fw i * grid_shift_minus N k g i)"
    by (intro sum.cong refl) (simp add: mult.assoc mult.commute mult.left_commute)
  have adj_step:
    "(\<Sum>i < N. ?fw i * grid_shift_minus N k g i)
     = (\<Sum>j < N. grid_shift_plus N k ?fw j * g j)"
    by (rule grid_shift_index_adjoint)
  have rhs_rearr:
    "(\<Sum>j < N. grid_shift_plus N k ?fw j * g j)
     = (\<Sum>j < N. (grid_shift_plus N k f j * w) * g j)"
  proof (intro sum.cong refl)
    fix j
    assume "j \<in> {..<N}"
    show "grid_shift_plus N k ?fw j * g j
          = (grid_shift_plus N k f j * w) * g j"
    proof (cases "j + k < N")
      case True
      then show ?thesis unfolding grid_shift_plus_def by simp
    next
      case False
      then show ?thesis unfolding grid_shift_plus_def by simp
    qed
  qed
  show ?thesis
    unfolding lhs_rearr adj_step rhs_rearr ..
qed

end
