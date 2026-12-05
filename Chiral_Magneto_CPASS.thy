theory Chiral_Magneto_CPASS
  imports Complex_Main
begin

(* =========================================================================
   BAUSTEIN 1: KADANOFF-BAYM SELBSTENERGIE & SPIN-PHONON-STROMERHALTUNG
   Formale Verifikation des CPASS-NEGF-Kerns (Spinmodul.py, Gl. 12, 13, S38, S47)
   ohne komplexe Nenner ueber exakte Real- und Imaginaerteil-Projektionen.
   ========================================================================= *)

(* Kausale retardierte Phonon-Selbstenergie:
   Nutzt 1 / (2*i) = - i / 2 und vermeidet jede komplexe Bruchdivision. *)
definition kb_sigma_retarded :: "real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex" where
  "kb_sigma_retarded re_part Sigma_lt Sigma_gt =
     Complex re_part (- Re (\<i> * (Sigma_gt - Sigma_lt)) / 2)"

(* Effektive chirale Spektraldichte J_eff(E) nach Gl. (13) *)
definition kb_J_eff :: "real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> real" where
  "kb_J_eff f_L Sigma_lt Sigma_gt =
     Re (complex_of_real f_L * (\<i> * Sigma_gt)
       + complex_of_real (1 - f_L) * (\<i> * Sigma_lt))"

(* Phononischer Klammerterm nach Gl. (S47) *)
definition kb_ph_bracket :: "real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> real" where
  "kb_ph_bracket f_L Sigma_r Sigma_lt =
     Re (complex_of_real (2 * f_L * Im Sigma_r) - \<i> * Sigma_lt)"

(* Spektrale Stromdichten J_s(E) (Gl. S38) und J_ph(E) (Gl. S47) *)
definition kb_J_s_spec :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> real" where
  "kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt =
     abs_G_sq * kb_J_eff f_L Sigma_lt Sigma_gt * Gamma_L"

definition kb_J_ph_spec :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> real" where
  "kb_J_ph_spec abs_G_sq Gamma_L f_L Sigma_r Sigma_lt =
     - abs_G_sq * Gamma_L * kb_ph_bracket f_L Sigma_r Sigma_lt"

(* Kompakte Auswertungs-Hilfsregeln fuer Imaginaer- und Realteile *)
lemma kb_im_retarded_eval:
  "Im (kb_sigma_retarded re_part Sigma_lt Sigma_gt) = (Im Sigma_gt - Im Sigma_lt) / 2"
  unfolding kb_sigma_retarded_def
  by simp

lemma kb_J_eff_eval:
  "kb_J_eff f_L Sigma_lt Sigma_gt = - f_L * Im Sigma_gt - (1 - f_L) * Im Sigma_lt"
  unfolding kb_J_eff_def
  by (simp add: algebra_simps)

lemma kb_ph_bracket_eval:
  "kb_ph_bracket f_L Sigma_r Sigma_lt = 2 * f_L * Im Sigma_r + Im Sigma_lt"
  unfolding kb_ph_bracket_def
  by simp

(* Hauptlemma Baustein 1: Punktweise Kadanoff-Baym-Drehimpulserhaltung J_ph(E) = J_s(E) *)
lemma kadanoff_baym_spin_phonon_conservation:
  fixes abs_G_sq Gamma_L f_L re_part :: real
    and Sigma_lt Sigma_gt :: complex
  shows "kb_J_ph_spec abs_G_sq Gamma_L f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt
         = kb_J_s_spec abs_G_sq Gamma_L f_L Sigma_lt Sigma_gt"
proof -
  have cancel_two:
    "2 * f_L * ((Im Sigma_gt - Im Sigma_lt) / 2) = f_L * (Im Sigma_gt - Im Sigma_lt)"
    by (simp add: mult.assoc)
  have bracket_dual:
    "kb_ph_bracket f_L (kb_sigma_retarded re_part Sigma_lt Sigma_gt) Sigma_lt
     = - kb_J_eff f_L Sigma_lt Sigma_gt"
    unfolding kb_ph_bracket_eval kb_im_retarded_eval kb_J_eff_eval cancel_two
    by (simp add: algebra_simps)
  show ?thesis
    unfolding kb_J_ph_spec_def kb_J_s_spec_def bracket_dual
    by (simp add: algebra_simps)
qed

(* =========================================================================
   BAUSTEIN 2: ALGEBRAISCHE BRUECHE DER QUANTENSTATISTIK & THERMISCHES PUMPEN
   Exakte Faktorisierung von Fermi-Dirac f_L und Bose-Einstein n_R (Spinmodul.py,
   Gl. 4, 10, 13, S35-S38) inkl. Detailgleichgewicht und Vorzeichenbeweis.
   ========================================================================= *)

definition fermi_dirac :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "fermi_dirac E mu kT = 1 / (exp ((E - mu) / kT) + 1)"

definition bose_einstein :: "real \<Rightarrow> real \<Rightarrow> real" where
  "bose_einstein omega kT = 1 / (exp (omega / kT) - 1)"

(* Chiraler CPASS-Stosskern: Phononen-Emission minus Phononen-Absorption *)
definition cpass_collision_kernel :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "cpass_collision_kernel f_E f_Emw n_w =
     f_E * (1 - f_Emw) * (1 + n_w) - (1 - f_E) * f_Emw * n_w"

(*Einzelmoden-Selbstenergien Sigma^< und Sigma^> mit Kopplungsgewicht W >= 0 *)
definition kb_born_sigma_lt :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "kb_born_sigma_lt re_lt W f_Emw n_w = Complex re_lt (W * f_Emw * n_w)"

definition kb_born_sigma_gt :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "kb_born_sigma_gt re_gt W f_Emw n_w = Complex re_gt (- W * (1 - f_Emw) * (1 + n_w))"

(* 1. Reine algebraische Bruchidentitaet (isoliert von exp fuer schnelle Verifikation) *)
lemma cpass_kernel_algebraic_fraction:
  fixes x y z :: real
  assumes hx: "x + 1 \<noteq> 0"
    and hy: "y + 1 \<noteq> 0"
    and hz: "z - 1 \<noteq> 0"
  shows "cpass_collision_kernel (1 / (x + 1)) (1 / (y + 1)) (1 / (z - 1))
         = (y * z - x) / ((x + 1) * (y + 1) * (z - 1))"
proof -
  have comp_x: "1 - 1 / (x + 1) = x / (x + 1)"
    using hx by (simp add: field_simps)
  have comp_y: "1 - 1 / (y + 1) = y / (y + 1)"
    using hy by (simp add: field_simps)
  have comp_z: "1 + 1 / (z - 1) = z / (z - 1)"
    using hz by (simp add: field_simps)
  show ?thesis
    unfolding cpass_collision_kernel_def comp_x comp_y comp_z
    by (simp add: diff_divide_distrib)
qed

(* 2. Exakte Boltzmann-Faktorisierung des gekoppelten Fermi-Bose-Stosskerns *)
lemma cpass_kernel_exact_boltzmann_factor:
  fixes E mu omega kT_L kT_R :: real
  assumes hw: "0 < omega"
    and hkT_R: "0 < kT_R"
  shows "cpass_collision_kernel
           (fermi_dirac E mu kT_L)
           (fermi_dirac (E - omega) mu kT_L)
           (bose_einstein omega kT_R)
         = (exp ((E - omega - mu) / kT_L) * (exp (omega / kT_R) - exp (omega / kT_L)))
           / ((exp ((E - mu) / kT_L) + 1)
              * (exp ((E - omega - mu) / kT_L) + 1)
              * (exp (omega / kT_R) - 1))"
proof -
  let ?x = "exp ((E - mu) / kT_L)"
  let ?y = "exp ((E - omega - mu) / kT_L)"
  let ?zR = "exp (omega / kT_R)"
  let ?zL = "exp (omega / kT_L)"

  have hx_neq: "?x + 1 \<noteq> 0"
    using exp_gt_zero[of "(E - mu) / kT_L"] by linarith
  have hy_neq: "?y + 1 \<noteq> 0"
    using exp_gt_zero[of "(E - omega - mu) / kT_L"] by linarith
  have hw_div_pos: "0 < omega / kT_R"
    using hw hkT_R by simp
  have hzR_gt1: "1 < ?zR"
    using hw_div_pos by simp
  have hzR_neq: "?zR - 1 \<noteq> 0"
    using hzR_gt1 by linarith

  have arg_sum: "(E - omega - mu) / kT_L + omega / kT_L = (E - mu) / kT_L"
  proof -
    have "(E - omega - mu) / kT_L + omega / kT_L = (E - omega - mu + omega) / kT_L"
      by (rule add_divide_distrib[symmetric])
    also have "... = (E - mu) / kT_L"
      by simp
    finally show ?thesis .
  qed
  have y_zL_eq_x: "?y * ?zL = ?x"
    unfolding exp_add[symmetric] arg_sum ..

  have frac_step:
    "cpass_collision_kernel (1 / (?x + 1)) (1 / (?y + 1)) (1 / (?zR - 1))
     = (?y * ?zR - ?x) / ((?x + 1) * (?y + 1) * (?zR - 1))"
    by (rule cpass_kernel_algebraic_fraction[OF hx_neq hy_neq hzR_neq])

  have num_factor: "?y * ?zR - ?x = ?y * (?zR - ?zL)"
    unfolding y_zL_eq_x[symmetric] by (simp add: algebra_simps)

  show ?thesis
    unfolding fermi_dirac_def bose_einstein_def frac_step num_factor ..
qed

(* 3. Zweiter Hauptsatz / Detailgleichgewicht: T_R = T_L erzwingt Null-Spinstrom *)
lemma cpass_detailed_balance_equilibrium:
  fixes E mu omega kT :: real
  assumes hw: "0 < omega"
    and hkT: "0 < kT"
  shows "cpass_collision_kernel
           (fermi_dirac E mu kT)
           (fermi_dirac (E - omega) mu kT)
           (bose_einstein omega kT) = 0"
  unfolding cpass_kernel_exact_boltzmann_factor[OF hw hkT]
  by simp

(* 4. Striktes Vorzeichen unter thermischem Gradienten (0 < kT_L < kT_R) *)
lemma cpass_thermal_spin_pumping_atomic:
  fixes E mu omega kT_L kT_R :: real
  assumes hw: "0 < omega"
    and hkT_L: "0 < kT_L"
    and hkT_lt: "kT_L < kT_R"
  shows "cpass_collision_kernel
           (fermi_dirac E mu kT_L)
           (fermi_dirac (E - omega) mu kT_L)
           (bose_einstein omega kT_R) < 0"
proof -
  have hkT_R: "0 < kT_R"
    using hkT_L hkT_lt by linarith
  have h_arg_lt: "omega / kT_R < omega / kT_L"
    using hw hkT_L hkT_R hkT_lt by (simp add: field_simps)
  have h_exp_lt: "exp (omega / kT_R) < exp (omega / kT_L)"
    using h_arg_lt by simp
  have h_diff_neg: "exp (omega / kT_R) - exp (omega / kT_L) < 0"
    using h_exp_lt by linarith

  have hy_pos: "0 < exp ((E - omega - mu) / kT_L)"
    by simp
  have h_num_neg:
    "exp ((E - omega - mu) / kT_L) * (exp (omega / kT_R) - exp (omega / kT_L)) < 0"
    by (rule mult_pos_neg[OF hy_pos h_diff_neg])

  have hx1_pos: "0 < exp ((E - mu) / kT_L) + 1"
    using exp_gt_zero[of "(E - mu) / kT_L"] by linarith
  have hy1_pos: "0 < exp ((E - omega - mu) / kT_L) + 1"
    using hy_pos by linarith
  have hw_div_pos: "0 < omega / kT_R"
    using hw hkT_R by simp
  have hzR_gt1: "1 < exp (omega / kT_R)"
    using hw_div_pos by simp
  have hz1_pos: "0 < exp (omega / kT_R) - 1"
    using hzR_gt1 by linarith

  have h_den12_pos:
    "0 < (exp ((E - mu) / kT_L) + 1) * (exp ((E - omega - mu) / kT_L) + 1)"
    by (rule mult_pos_pos[OF hx1_pos hy1_pos])
  have h_den_pos:
    "0 < (exp ((E - mu) / kT_L) + 1)
         * (exp ((E - omega - mu) / kT_L) + 1)
         * (exp (omega / kT_R) - 1)"
    by (rule mult_pos_pos[OF h_den12_pos hz1_pos])

  show ?thesis
    unfolding cpass_kernel_exact_boltzmann_factor[OF hw hkT_R]
    by (rule divide_neg_pos[OF h_num_neg h_den_pos])
qed

(* 5. Bruecke zu Baustein 1: Effektive Spektraldichte & positiver Vorwaerts-Spinstrom (- J_s > 0) *)
lemma kb_J_eff_from_born_mode:
  fixes W f_E f_Emw n_w re_lt re_gt :: real
  shows "kb_J_eff f_E
           (kb_born_sigma_lt re_lt W f_Emw n_w)
           (kb_born_sigma_gt re_gt W f_Emw n_w)
         = W * cpass_collision_kernel f_E f_Emw n_w"
  unfolding kb_born_sigma_lt_def kb_born_sigma_gt_def kb_J_eff_eval cpass_collision_kernel_def
  by (simp add: algebra_simps)

lemma cpass_forward_spin_current_positive:
  fixes abs_G_sq Gamma_L W re_lt re_gt :: real
    and kB T_L T_R omega E mu :: real
  assumes hG: "0 < abs_G_sq"
    and hGam: "0 < Gamma_L"
    and hW: "0 < W"
    and hkB: "0 < kB"
    and hTL: "0 < T_L"
    and hgrad: "T_L < T_R"
    and hw: "0 < omega"
  shows "0 < - kb_J_s_spec abs_G_sq Gamma_L
                 (fermi_dirac E mu (kB * T_L))
                 (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R)))
                 (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R)))"
proof -
  have hkT_L: "0 < kB * T_L"
    by (rule mult_pos_pos[OF hkB hTL])
  have hkT_lt: "kB * T_L < kB * T_R"
    using hkB hgrad by simp
  have h_kern_neg:
    "cpass_collision_kernel
       (fermi_dirac E mu (kB * T_L))
       (fermi_dirac (E - omega) mu (kB * T_L))
       (bose_einstein omega (kB * T_R)) < 0"
    by (rule cpass_thermal_spin_pumping_atomic[OF hw hkT_L hkT_lt])
  have h_mkern_pos:
    "0 < - cpass_collision_kernel
             (fermi_dirac E mu (kB * T_L))
             (fermi_dirac (E - omega) mu (kB * T_L))
             (bose_einstein omega (kB * T_R))"
    using h_kern_neg by linarith

  have h1: "0 < abs_G_sq * Gamma_L"
    by (rule mult_pos_pos[OF hG hGam])
  have h2: "0 < (abs_G_sq * Gamma_L) * W"
    by (rule mult_pos_pos[OF h1 hW])
  have h3:
    "0 < ((abs_G_sq * Gamma_L) * W)
         * (- cpass_collision_kernel
                (fermi_dirac E mu (kB * T_L))
                (fermi_dirac (E - omega) mu (kB * T_L))
                (bose_einstein omega (kB * T_R)))"
    by (rule mult_pos_pos[OF h2 h_mkern_pos])

  have eq_js:
    "- kb_J_s_spec abs_G_sq Gamma_L
         (fermi_dirac E mu (kB * T_L))
         (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R)))
         (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R)))
     = ((abs_G_sq * Gamma_L) * W)
       * (- cpass_collision_kernel
              (fermi_dirac E mu (kB * T_L))
              (fermi_dirac (E - omega) mu (kB * T_L))
              (bose_einstein omega (kB * T_R)))"
    unfolding kb_J_s_spec_def kb_J_eff_from_born_mode
    by (simp add: algebra_simps)

  show ?thesis
    unfolding eq_js by (rule h3)
qed

(* =========================================================================
   BAUSTEIN 2B: PAULI-BOSE-KAUSALITAET & DYSON-BEWEIS FUER 0 < abs_G_sq
   Beweist Im(Sigma^r) < 0 und 0 < |G^r(E)|^2 direkt aus Baustein 1 & 2
   sowie 0 < Gamma_L (entspricht Spinmodul.py, Zeilen 213, 288 und 299).
   ========================================================================= *)

definition dyson_G_up_r ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex \<Rightarrow> complex"
where
  "dyson_G_up_r E H_dot Re_SigL Gamma_L Sigma_ph_r =
     1 / Complex (E - H_dot - Re_SigL - Re Sigma_ph_r) ((Gamma_L / 2) - Im Sigma_ph_r)"

(* 1. Pauli-Bose-Kuerzung: Der Nichtlinearitaetsterm f*n hebt sich exakt weg *)
lemma kb_born_retarded_im_eval:
  fixes re_part re_lt re_gt W f_Emw n_w :: real
  shows "Im (kb_sigma_retarded re_part
               (kb_born_sigma_lt re_lt W f_Emw n_w)
               (kb_born_sigma_gt re_gt W f_Emw n_w))
         = - ((W * (1 - f_Emw + n_w)) / 2)"
proof -
  have im_step:
    "Im (kb_sigma_retarded re_part
           (kb_born_sigma_lt re_lt W f_Emw n_w)
           (kb_born_sigma_gt re_gt W f_Emw n_w))
     = (- (W * (1 - f_Emw) * (1 + n_w)) - W * f_Emw * n_w) / 2"
    unfolding kb_im_retarded_eval kb_born_sigma_lt_def kb_born_sigma_gt_def
    by simp
  have num_eq:
    "- (W * (1 - f_Emw) * (1 + n_w)) - W * f_Emw * n_w = - (W * (1 - f_Emw + n_w))"
    by (simp add: algebra_simps)
  show ?thesis
    unfolding im_step num_eq by simp
qed

(* 2. Strikte Kausalitaet Im(Sigma^r) < 0 ohne numerisches Clipping *)
lemma kb_born_retarded_causality_strict:
  fixes re_part re_lt re_gt W E omega mu kT_L kT_R :: real
  assumes hW: "0 < W"
    and hw: "0 < omega"
    and hkT_R: "0 < kT_R"
  shows "Im (kb_sigma_retarded re_part
               (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
               (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))) < 0"
proof -
  let ?y = "exp (((E - omega) - mu) / kT_L)"
  have hy_pos: "0 < ?y" by simp
  have hy1_pos: "0 < ?y + 1" using hy_pos by linarith
  have hy1_neq: "?y + 1 \<noteq> 0" using hy1_pos by linarith
  have h1mf_eq: "1 - fermi_dirac (E - omega) mu kT_L = ?y / (?y + 1)"
    unfolding fermi_dirac_def using hy1_neq by (simp add: field_simps)
  have h1mf_pos: "0 < 1 - fermi_dirac (E - omega) mu kT_L"
    unfolding h1mf_eq by (rule divide_pos_pos[OF hy_pos hy1_pos])

  have hw_div: "0 < omega / kT_R" by (rule divide_pos_pos[OF hw hkT_R])
  have hz_gt1: "1 < exp (omega / kT_R)" using hw_div by simp
  have hz1_pos: "0 < exp (omega / kT_R) - 1" using hz_gt1 by linarith
  have hn_pos: "0 < bose_einstein omega kT_R"
    unfolding bose_einstein_def using hz1_pos by simp

  have hdamp_pos:
    "0 < 1 - fermi_dirac (E - omega) mu kT_L + bose_einstein omega kT_R"
    using h1mf_pos hn_pos by linarith
  have hprod_pos:
    "0 < W * (1 - fermi_dirac (E - omega) mu kT_L + bose_einstein omega kT_R)"
    by (rule mult_pos_pos[OF hW hdamp_pos])

  show ?thesis
    unfolding kb_born_retarded_im_eval using hprod_pos by linarith
qed

(* 3. Polfreie Breit-Wigner-Aufloesung liefert 0 < abs_G_sq fuer Baustein 1-4 *)
lemma cpass_dyson_abs_G_sq_positive:
  fixes E H_dot Re_SigL Gamma_L re_part re_lt re_gt W omega mu kT_L kT_R :: real
  assumes hGamL: "0 < Gamma_L"
    and hW: "0 < W"
    and hw: "0 < omega"
    and hkT_R: "0 < kT_R"
  defines "Sig_ph_r \<equiv> kb_sigma_retarded re_part
             (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
             (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))"
  shows "0 < (cmod (dyson_G_up_r E H_dot Re_SigL Gamma_L Sig_ph_r)) ^ 2"
proof -
  let ?dE = "E - H_dot - Re_SigL - Re Sig_ph_r"
  let ?gam = "(Gamma_L / 2) - Im Sig_ph_r"
  have hIm_neg: "Im Sig_ph_r < 0"
    unfolding Sig_ph_r_def
    by (rule kb_born_retarded_causality_strict[OF hW hw hkT_R])
  have hgam_pos: "0 < ?gam" using hGamL hIm_neg by linarith
  have hgam_sq: "0 < ?gam ^ 2" using hgam_pos by simp
  have hdE_nn: "0 \<le> ?dE ^ 2" by simp
  have hden_pos: "0 < ?dE ^ 2 + ?gam ^ 2" using hdE_nn hgam_sq by linarith
  have hden_nn: "0 \<le> ?dE ^ 2 + ?gam ^ 2" using hden_pos by linarith

  have hcmod_sq: "(cmod (Complex ?dE ?gam)) ^ 2 = ?dE ^ 2 + ?gam ^ 2"
    unfolding cmod_def using hden_nn by simp
  have hdiv: "(cmod (1 / Complex ?dE ?gam)) ^ 2 = 1 / (?dE ^ 2 + ?gam ^ 2)"
    unfolding norm_divide power_divide hcmod_sq by simp

  show ?thesis
    unfolding dyson_G_up_r_def hdiv using hden_pos by simp
qed

(* 4. Analytische 1D-Tight-Binding-Zuleitung im offenen Band (0 < E < 4 * t_hop)
      nach Spinmodul.py (_berechne_linke_zuleitung, Gl. S52) *)
definition H_dot_up :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "H_dot_up t_hop ed_shift zeeman = 2 * t_hop + ed_shift - (1 / 2) * zeeman"

definition Re_Sigma_L_1d :: "real \<Rightarrow> real \<Rightarrow> real" where
  "Re_Sigma_L_1d E t_hop = (E - 2 * t_hop) / 2"

definition Gamma_L_1d :: "real \<Rightarrow> real \<Rightarrow> real" where
  "Gamma_L_1d E t_hop = 2 * t_hop * sqrt (1 - ((E - 2 * t_hop) / (2 * t_hop)) ^ 2)"

lemma tight_binding_offset_cancel:
  fixes E t_hop ed_shift zeeman :: real
  shows "E - H_dot_up t_hop ed_shift zeeman - Re_Sigma_L_1d E t_hop
         = (E - 2 * t_hop) / 2 - ed_shift + (1 / 2) * zeeman"
    and "(2 * t_hop) - H_dot_up t_hop ed_shift zeeman - Re_Sigma_L_1d (2 * t_hop) t_hop
         = - ed_shift + (1 / 2) * zeeman"
  unfolding H_dot_up_def Re_Sigma_L_1d_def
  by (simp_all add: field_simps, (linarith+)?)

lemma tight_binding_Gamma_L_1d_pos:
  fixes E t_hop :: real
  assumes hE_gt: "0 < E"
    and hE_lt: "E < 4 * t_hop"
  shows "0 < Gamma_L_1d E t_hop"
proof -
  let ?x = "(E - 2 * t_hop) / (2 * t_hop)"
  have ht2_pos: "0 < 2 * t_hop"
    using hE_gt hE_lt by linarith
  have ht2_neq: "2 * t_hop \<noteq> 0"
    using ht2_pos by linarith
  have h_up_pos: "0 < 4 * t_hop - E"
    using hE_lt by linarith

  have eq_1mx: "1 - ?x = (4 * t_hop - E) / (2 * t_hop)"
    using ht2_neq by (simp add: field_simps)
  have eq_1px: "1 + ?x = E / (2 * t_hop)"
    using ht2_neq by (simp add: field_simps)

  have h_1mx_pos: "0 < 1 - ?x"
    unfolding eq_1mx by (rule divide_pos_pos[OF h_up_pos ht2_pos])
  have h_1px_pos: "0 < 1 + ?x"
    unfolding eq_1px by (rule divide_pos_pos[OF hE_gt ht2_pos])
  have h_prod_pos: "0 < (1 - ?x) * (1 + ?x)"
    by (rule mult_pos_pos[OF h_1mx_pos h_1px_pos])
  have h_sq_id: "(1 - ?x) * (1 + ?x) = 1 - ?x ^ 2"
    by (simp add: power2_eq_square algebra_simps)
  have h_rad_pos: "0 < 1 - ?x ^ 2"
    unfolding h_sq_id[symmetric] by (rule h_prod_pos)
  have h_sqrt_pos: "0 < sqrt (1 - ?x ^ 2)"
    using h_rad_pos by simp

  show ?thesis
    unfolding Gamma_L_1d_def
    by (rule mult_pos_pos[OF ht2_pos h_sqrt_pos])
qed

lemma cpass_dyson_in_band_abs_G_sq_positive:
  fixes E t_hop ed_shift zeeman re_part re_lt re_gt W omega mu kT_L kT_R :: real
  assumes hE_gt: "0 < E"
    and hE_lt: "E < 4 * t_hop"
    and hW: "0 < W"
    and hw: "0 < omega"
    and hkT_R: "0 < kT_R"
  defines "Sig_ph_r \<equiv> kb_sigma_retarded re_part
             (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
             (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))"
  shows "0 < (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift zeeman)
                      (Re_Sigma_L_1d E t_hop) (Gamma_L_1d E t_hop) Sig_ph_r)) ^ 2"
proof -
  have hGam: "0 < Gamma_L_1d E t_hop"
    by (rule tight_binding_Gamma_L_1d_pos[OF hE_gt hE_lt])
  show ?thesis
    unfolding Sig_ph_r_def
    by (rule cpass_dyson_abs_G_sq_positive[OF hGam hW hw hkT_R])
qed

(* 5. Stueckweise Aussenband-Fortsetzung, Bandkanten-Guard & globale Polfreiheit
      auf ganz R (1:1 zu tight_binding_1d_lead_and_dyson & im_sigma_ph_born) *)

definition in_open_band_1d :: "real \<Rightarrow> real \<Rightarrow> bool" where
  "in_open_band_1d E t_hop \<longleftrightarrow> (0 < E \<and> E < 4 * t_hop)"

definition Re_Sigma_L_1d_full :: "real \<Rightarrow> real \<Rightarrow> real" where
  "Re_Sigma_L_1d_full E t_hop =
     (let x = (E - 2 * t_hop) / (2 * t_hop);
          rad_out = sqrt (max 0 (x ^ 2 - 1))
      in if in_open_band_1d E t_hop
         then (E - 2 * t_hop) / 2
         else (E - 2 * t_hop) / 2 - (if 1 \<le> x then (1 :: real) else - 1) * t_hop * rad_out)"

definition Gamma_L_1d_full :: "real \<Rightarrow> real \<Rightarrow> real" where
  "Gamma_L_1d_full E t_hop =
     (let x = (E - 2 * t_hop) / (2 * t_hop)
      in if in_open_band_1d E t_hop
         then 2 * t_hop * sqrt (max 0 (1 - x ^ 2))
         else 0)"

definition kb_sigma_ph_born_guarded ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex"
where
  "kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R =
     (if in_open_band_1d E t_hop \<and> 0 < W \<and> 0 < omega \<and> 0 < kT_R
      then kb_sigma_retarded re_part
             (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
             (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
      else 0)"

lemma Re_Sigma_L_1d_full_in_band:
  fixes E t_hop :: real
  assumes hE_gt: "0 < E"
    and hE_lt: "E < 4 * t_hop"
  shows "Re_Sigma_L_1d_full E t_hop = Re_Sigma_L_1d E t_hop"
  using hE_gt hE_lt
  unfolding Re_Sigma_L_1d_full_def Re_Sigma_L_1d_def in_open_band_1d_def Let_def
  by simp

lemma Gamma_L_1d_full_in_band:
  fixes E t_hop :: real
  assumes hE_gt: "0 < E"
    and hE_lt: "E < 4 * t_hop"
  shows "Gamma_L_1d_full E t_hop = Gamma_L_1d E t_hop"
proof -
  let ?x = "(E - 2 * t_hop) / (2 * t_hop)"
  have ht2_pos: "0 < 2 * t_hop"
    using hE_gt hE_lt by linarith
  have ht2_neq: "2 * t_hop \<noteq> 0"
    using ht2_pos by linarith
  have h_up_pos: "0 < 4 * t_hop - E"
    using hE_lt by linarith
  have eq_1mx: "1 - ?x = (4 * t_hop - E) / (2 * t_hop)"
    using ht2_neq by (simp add: field_simps)
  have eq_1px: "1 + ?x = E / (2 * t_hop)"
    using ht2_neq by (simp add: field_simps)
  have h_1mx_pos: "0 < 1 - ?x"
    unfolding eq_1mx by (rule divide_pos_pos[OF h_up_pos ht2_pos])
  have h_1px_pos: "0 < 1 + ?x"
    unfolding eq_1px by (rule divide_pos_pos[OF hE_gt ht2_pos])
  have h_prod_pos: "0 < (1 - ?x) * (1 + ?x)"
    by (rule mult_pos_pos[OF h_1mx_pos h_1px_pos])
  have h_sq_id: "(1 - ?x) * (1 + ?x) = 1 - ?x ^ 2"
    by (simp add: power2_eq_square algebra_simps)
  have h_rad_pos: "0 < 1 - ?x ^ 2"
    unfolding h_sq_id[symmetric] by (rule h_prod_pos)
  have h_rad_nn: "0 \<le> 1 - ?x ^ 2"
    using h_rad_pos by linarith
  have h_max_eq: "max 0 (1 - ?x ^ 2) = 1 - ?x ^ 2"
    using h_rad_nn by (simp add: max_def)
  show ?thesis
    unfolding Gamma_L_1d_full_def Gamma_L_1d_def in_open_band_1d_def Let_def h_max_eq
    using hE_gt hE_lt by simp
qed

lemma Gamma_L_1d_full_props:
  fixes E t_hop :: real
  shows "\<not> in_open_band_1d E t_hop \<Longrightarrow> Gamma_L_1d_full E t_hop = 0"
    and "0 \<le> Gamma_L_1d_full E t_hop"
proof -
  show "\<not> in_open_band_1d E t_hop \<Longrightarrow> Gamma_L_1d_full E t_hop = 0"
  proof -
    assume h_out: "\<not> in_open_band_1d E t_hop"
    show "Gamma_L_1d_full E t_hop = 0"
      unfolding Gamma_L_1d_full_def Let_def
      by (rule if_not_P[OF h_out])
  qed
  show "0 \<le> Gamma_L_1d_full E t_hop"
  proof (cases "in_open_band_1d E t_hop")
    case True
    have hE_gt: "0 < E" and hE_lt: "E < 4 * t_hop"
      using True unfolding in_open_band_1d_def by simp_all
    have h_eq: "Gamma_L_1d_full E t_hop = Gamma_L_1d E t_hop"
      by (rule Gamma_L_1d_full_in_band[OF hE_gt hE_lt])
    have h_pos: "0 < Gamma_L_1d E t_hop"
      by (rule tight_binding_Gamma_L_1d_pos[OF hE_gt hE_lt])
    show ?thesis
      unfolding h_eq using h_pos by linarith
  next
    case False
    have h_zero: "Gamma_L_1d_full E t_hop = 0"
      unfolding Gamma_L_1d_full_def Let_def
      by (rule if_not_P[OF False])
    show ?thesis
      unfolding h_zero by simp
  qed
qed

lemma kb_sigma_ph_born_guarded_causality:
  fixes E t_hop re_part re_lt re_gt W omega mu kT_L kT_R :: real
  shows "Im (kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R) \<le> 0"
proof (cases "in_open_band_1d E t_hop \<and> 0 < W \<and> 0 < omega \<and> 0 < kT_R")
  case True
  have hW: "0 < W" and hw: "0 < omega" and hkT_R: "0 < kT_R"
    using True by simp_all
  have h_eq:
    "kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R
     = kb_sigma_retarded re_part
         (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
         (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))"
    unfolding kb_sigma_ph_born_guarded_def by (rule if_P[OF True])
  have h_neg:
    "Im (kb_sigma_retarded re_part
           (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))
           (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu kT_L) (bose_einstein omega kT_R))) < 0"
    by (rule kb_born_retarded_causality_strict[OF hW hw hkT_R])
  show ?thesis
    unfolding h_eq using h_neg by linarith
next
  case False
  have h_eq: "kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R = 0"
    unfolding kb_sigma_ph_born_guarded_def by (rule if_not_P[OF False])
  show ?thesis
    unfolding h_eq by simp
qed

lemma Re_Sigma_L_1d_full_upper_ext:
  fixes E t_hop :: real
  assumes ht: "0 < t_hop"
    and hE_ge: "4 * t_hop \<le> E"
  shows "\<not> in_open_band_1d E t_hop"
    and "0 \<le> ((E - 2 * t_hop) / (2 * t_hop)) ^ 2 - 1"
    and "Re_Sigma_L_1d_full E t_hop
         = (E - 2 * t_hop) / 2 - t_hop * sqrt (((E - 2 * t_hop) / (2 * t_hop)) ^ 2 - 1)"
proof -
  let ?x = "(E - 2 * t_hop) / (2 * t_hop)"
  show h_out: "\<not> in_open_band_1d E t_hop"
    unfolding in_open_band_1d_def using hE_ge by linarith

  have ht2_pos: "0 < 2 * t_hop"
    using ht by linarith
  have ht2_neq: "2 * t_hop \<noteq> 0"
    using ht2_pos by linarith
  have hx_diff_eq: "?x - 1 = (E - 4 * t_hop) / (2 * t_hop)"
    using ht2_neq by (simp add: field_simps)
  have h_num4_nn: "0 \<le> E - 4 * t_hop"
    using hE_ge by linarith
  have hx_m1_nn: "0 \<le> ?x - 1"
    unfolding hx_diff_eq by (rule divide_nonneg_pos[OF h_num4_nn ht2_pos])
  have hx_ge1: "1 \<le> ?x"
    using hx_m1_nn by linarith
  have hx_p1_nn: "0 \<le> ?x + 1"
    using hx_ge1 by linarith
  have h_prod_nn: "0 \<le> (?x - 1) * (?x + 1)"
    by (rule mult_nonneg_nonneg[OF hx_m1_nn hx_p1_nn])
  have h_sq_id: "(?x - 1) * (?x + 1) = ?x ^ 2 - 1"
    by (simp add: power2_eq_square algebra_simps)
  show h_rad_nn: "0 \<le> ?x ^ 2 - 1"
    unfolding h_sq_id[symmetric] by (rule h_prod_nn)

  have h_max_eq: "max 0 (?x ^ 2 - 1) = ?x ^ 2 - 1"
    using h_rad_nn by (simp add: max_def)
  have h_if_x: "(if 1 \<le> ?x then (1 :: real) else - 1) = 1"
    by (rule if_P[OF hx_ge1])

  have "Re_Sigma_L_1d_full E t_hop
        = (if in_open_band_1d E t_hop
           then (E - 2 * t_hop) / 2
           else (E - 2 * t_hop) / 2
                - (if 1 \<le> ?x then (1 :: real) else - 1) * t_hop * sqrt (max 0 (?x ^ 2 - 1)))"
    unfolding Re_Sigma_L_1d_full_def Let_def ..
  also have "... = (E - 2 * t_hop) / 2
                   - (if 1 \<le> ?x then (1 :: real) else - 1) * t_hop * sqrt (max 0 (?x ^ 2 - 1))"
    by (rule if_not_P[OF h_out])
  also have "... = (E - 2 * t_hop) / 2 - 1 * t_hop * sqrt (?x ^ 2 - 1)"
    unfolding h_if_x h_max_eq ..
  also have "... = (E - 2 * t_hop) / 2 - t_hop * sqrt (?x ^ 2 - 1)"
    by simp
  finally show "Re_Sigma_L_1d_full E t_hop = (E - 2 * t_hop) / 2 - t_hop * sqrt (?x ^ 2 - 1)" .
qed

lemma Re_Sigma_L_1d_full_lower_ext:
  fixes E t_hop :: real
  assumes ht: "0 < t_hop"
    and hE_le: "E \<le> 0"
  shows "\<not> in_open_band_1d E t_hop"
    and "0 \<le> ((E - 2 * t_hop) / (2 * t_hop)) ^ 2 - 1"
    and "Re_Sigma_L_1d_full E t_hop
         = (E - 2 * t_hop) / 2 + t_hop * sqrt (((E - 2 * t_hop) / (2 * t_hop)) ^ 2 - 1)"
proof -
  let ?x = "(E - 2 * t_hop) / (2 * t_hop)"
  show h_out: "\<not> in_open_band_1d E t_hop"
    unfolding in_open_band_1d_def using hE_le by linarith

  have ht2_pos: "0 < 2 * t_hop"
    using ht by linarith
  have ht2_neq: "2 * t_hop \<noteq> 0"
    using ht2_pos by linarith
  have hx_split: "?x = E / (2 * t_hop) - (2 * t_hop) / (2 * t_hop)"
    by (rule diff_divide_distrib)
  have hx_self: "(2 * t_hop) / (2 * t_hop) = 1"
    by (rule divide_self[OF ht2_neq])
  have hx_eq: "?x = E / (2 * t_hop) - 1"
    unfolding hx_split hx_self ..

  have h_Ediv_np: "E / (2 * t_hop) \<le> 0"
  proof (cases "E < 0")
    case True
    have "E / (2 * t_hop) < 0"
      by (rule divide_neg_pos[OF True ht2_pos])
    thus ?thesis by linarith
  next
    case False
    hence "E = 0" using hE_le by linarith
    thus ?thesis by simp
  qed

  have hx_le_m1: "?x \<le> - 1"
    using hx_eq h_Ediv_np by linarith
  have hx_le_m1_diff: "0 \<le> - 1 - ?x"
    using hx_le_m1 by linarith
  have hx_not_ge1: "\<not> (1 \<le> ?x)"
    using hx_le_m1 by linarith
  have h_1mx_nn: "0 \<le> 1 - ?x"
    using hx_le_m1 by linarith
  have h_prod_nn: "0 \<le> (- 1 - ?x) * (1 - ?x)"
    by (rule mult_nonneg_nonneg[OF hx_le_m1_diff h_1mx_nn])
  have h_poly_id: "\<And>u :: real. (- 1 - u) * (1 - u) = u ^ 2 - 1"
    by (simp add: power2_eq_square algebra_simps)
  have h_sq_id: "(- 1 - ?x) * (1 - ?x) = ?x ^ 2 - 1"
    by (rule h_poly_id)
  show h_rad_nn: "0 \<le> ?x ^ 2 - 1"
    unfolding h_sq_id[symmetric] by (rule h_prod_nn)

  have h_max_eq: "max 0 (?x ^ 2 - 1) = ?x ^ 2 - 1"
    using h_rad_nn by (simp add: max_def)
  have h_if_x: "(if 1 \<le> ?x then (1 :: real) else - 1) = - 1"
    by (rule if_not_P[OF hx_not_ge1])

  have "Re_Sigma_L_1d_full E t_hop
        = (if in_open_band_1d E t_hop
           then (E - 2 * t_hop) / 2
           else (E - 2 * t_hop) / 2
                - (if 1 \<le> ?x then (1 :: real) else - 1) * t_hop * sqrt (max 0 (?x ^ 2 - 1)))"
    unfolding Re_Sigma_L_1d_full_def Let_def ..
  also have "... = (E - 2 * t_hop) / 2
                   - (if 1 \<le> ?x then (1 :: real) else - 1) * t_hop * sqrt (max 0 (?x ^ 2 - 1))"
    by (rule if_not_P[OF h_out])
  also have "... = (E - 2 * t_hop) / 2 - (- 1) * t_hop * sqrt (?x ^ 2 - 1)"
    unfolding h_if_x h_max_eq ..
  also have "... = (E - 2 * t_hop) / 2 + t_hop * sqrt (?x ^ 2 - 1)"
    by simp
  finally show "Re_Sigma_L_1d_full E t_hop = (E - 2 * t_hop) / 2 + t_hop * sqrt (?x ^ 2 - 1)" .
qed

lemma tight_binding_out_of_band_detuning_gap:
  fixes E t_hop ed_shift zeeman :: real
  assumes ht: "0 < t_hop"
    and h_out: "\<not> in_open_band_1d E t_hop"
    and h_nobound: "abs (ed_shift - (1 / 2) * zeeman) < t_hop"
  defines "dE \<equiv> E - H_dot_up t_hop ed_shift zeeman - Re_Sigma_L_1d_full E t_hop"
    and "gap \<equiv> t_hop - abs (ed_shift - (1 / 2) * zeeman)"
  shows "gap \<le> abs dE"
    and "gap ^ 2 \<le> dE ^ 2"
    and "0 < dE ^ 2"
proof -
  let ?x = "(E - 2 * t_hop) / (2 * t_hop)"
  let ?R = "t_hop * sqrt (?x ^ 2 - 1)"
  let ?half = "(E - 2 * t_hop) / 2"
  let ?ed = "ed_shift - (1 / 2) * zeeman"

  have ht_nn: "0 \<le> t_hop"
    using ht by linarith
  have h_two_pos: "(0 :: real) < 2"
    by simp
  have h_gap_pos: "0 < gap"
    unfolding gap_def using h_nobound by linarith
  have h_gap_nn: "0 \<le> gap"
    using h_gap_pos by linarith

  have h_base_dE: "E - H_dot_up t_hop ed_shift zeeman - ?half = ?half - ?ed"
  proof -
    have "E - H_dot_up t_hop ed_shift zeeman - ?half
          = ?half - ed_shift + (1 / 2) * zeeman"
      using tight_binding_offset_cancel(1)[of E t_hop ed_shift zeeman]
      unfolding Re_Sigma_L_1d_def .
    thus ?thesis by linarith
  qed

  have h_cases: "E \<le> 0 \<or> 4 * t_hop \<le> E"
    using h_out unfolding in_open_band_1d_def by linarith

  show h_abs_ge: "gap \<le> abs dE"
  proof (cases "4 * t_hop \<le> E")
    case True
    have h_rad_nn: "0 \<le> ?x ^ 2 - 1"
      by (rule Re_Sigma_L_1d_full_upper_ext(2)[OF ht True])
    have h_re_hi: "Re_Sigma_L_1d_full E t_hop = ?half - ?R"
      by (rule Re_Sigma_L_1d_full_upper_ext(3)[OF ht True])
    have h_sqrt_nn: "0 \<le> sqrt (?x ^ 2 - 1)"
      using h_rad_nn by simp
    have h_R_nn: "0 \<le> ?R"
      by (rule mult_nonneg_nonneg[OF ht_nn h_sqrt_nn])

    have h_dE_step: "dE = E - H_dot_up t_hop ed_shift zeeman - (?half - ?R)"
      unfolding dE_def h_re_hi ..
    have h_dE_hi: "dE = ?half + ?R - ?ed"
      using h_dE_step h_base_dE by linarith

    have h_diff4_nn: "0 \<le> E - 4 * t_hop"
      using True by linarith
    have h_q_nn: "0 \<le> ((E - 2 * t_hop) - 2 * t_hop) / 2"
    proof -
      have h_eq4: "(E - 2 * t_hop) - 2 * t_hop = E - 4 * t_hop"
        by linarith
      show ?thesis
        unfolding h_eq4 by (rule divide_nonneg_pos[OF h_diff4_nn h_two_pos])
    qed
    have h_q_split: "((E - 2 * t_hop) - 2 * t_hop) / 2 = ?half - (2 * t_hop) / 2"
      by (rule diff_divide_distrib)
    have h_2t_div2: "(2 * t_hop) / 2 = t_hop"
      by simp
    have h_half_ge_t: "t_hop \<le> ?half"
      using h_q_nn unfolding h_q_split h_2t_div2 by linarith

    have h_ed_le_abs: "?ed \<le> abs ?ed"
      by linarith
    have h_dE_le_abs: "dE \<le> abs dE"
      by linarith
    show ?thesis
      unfolding gap_def
      using h_half_ge_t h_R_nn h_ed_le_abs h_dE_hi h_dE_le_abs by linarith
  next
    case False
    hence hE_le: "E \<le> 0"
      using h_cases by linarith
    have h_rad_nn: "0 \<le> ?x ^ 2 - 1"
      by (rule Re_Sigma_L_1d_full_lower_ext(2)[OF ht hE_le])
    have h_re_lo: "Re_Sigma_L_1d_full E t_hop = ?half + ?R"
      by (rule Re_Sigma_L_1d_full_lower_ext(3)[OF ht hE_le])
    have h_sqrt_nn: "0 \<le> sqrt (?x ^ 2 - 1)"
      using h_rad_nn by simp
    have h_R_nn: "0 \<le> ?R"
      by (rule mult_nonneg_nonneg[OF ht_nn h_sqrt_nn])

    have h_dE_step: "dE = E - H_dot_up t_hop ed_shift zeeman - (?half + ?R)"
      unfolding dE_def h_re_lo ..
    have h_dE_lo: "dE = ?half - ?R - ?ed"
      using h_dE_step h_base_dE by linarith

    have h_negE_nn: "0 \<le> - E"
      using hE_le by linarith
    have h_q_nn: "0 \<le> ((- (2 * t_hop)) - (E - 2 * t_hop)) / 2"
    proof -
      have h_eq_mE: "(- (2 * t_hop)) - (E - 2 * t_hop) = - E"
        by linarith
      show ?thesis
        unfolding h_eq_mE by (rule divide_nonneg_pos[OF h_negE_nn h_two_pos])
    qed
    have h_q_split: "((- (2 * t_hop)) - (E - 2 * t_hop)) / 2 = (- (2 * t_hop)) / 2 - ?half"
      by (rule diff_divide_distrib)
    have h_m2t_div2: "(- (2 * t_hop)) / 2 = - t_hop"
      by simp
    have h_half_le_mt: "?half \<le> - t_hop"
      using h_q_nn unfolding h_q_split h_m2t_div2 by linarith

    have h_mabs_le_ed: "- abs ?ed \<le> ?ed"
      by linarith
    have h_mdE_le_abs: "- dE \<le> abs dE"
      by linarith
    show ?thesis
      unfolding gap_def
      using h_half_le_mt h_R_nn h_mabs_le_ed h_dE_lo h_mdE_le_abs by linarith
  qed

  have h_abs_nn: "0 \<le> abs dE"
    by simp
  have h_mul_le: "gap * gap \<le> abs dE * abs dE"
    by (rule mult_mono[OF h_abs_ge h_abs_ge h_abs_nn h_gap_nn])
  have h_sq_abs: "gap ^ 2 \<le> (abs dE) ^ 2"
    unfolding power2_eq_square by (rule h_mul_le)
  have h_abs_sq_id: "(abs dE) ^ 2 = dE ^ 2"
    by (cases "0 \<le> dE") (simp_all add: power2_eq_square)
  show h_sq_ge: "gap ^ 2 \<le> dE ^ 2"
    using h_sq_abs unfolding h_abs_sq_id .

  have h_gap_sq_pos: "0 < gap ^ 2"
    using h_gap_pos by simp
  show "0 < dE ^ 2"
    using h_gap_sq_pos h_sq_ge by linarith
qed

lemma cpass_dyson_out_of_band_bounded:
  fixes E t_hop ed_shift zeeman re_part re_lt re_gt W omega mu kT_L kT_R :: real
  assumes ht: "0 < t_hop"
    and h_out: "\<not> in_open_band_1d E t_hop"
    and h_nobound: "abs (ed_shift - (1 / 2) * zeeman) < t_hop"
  defines "Sig_ph_r \<equiv> kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R"
    and "gap \<equiv> t_hop - abs (ed_shift - (1 / 2) * zeeman)"
  shows "Sig_ph_r = 0"
    and "Gamma_L_1d_full E t_hop = 0"
    and "0 < (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift zeeman)
                      (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2"
    and "(cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift zeeman)
                  (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2
         \<le> 1 / (gap ^ 2)"
proof -
  have h_not_cond: "\<not> (in_open_band_1d E t_hop \<and> 0 < W \<and> 0 < omega \<and> 0 < kT_R)"
    using h_out by simp
  show h_sig0: "Sig_ph_r = 0"
    unfolding Sig_ph_r_def kb_sigma_ph_born_guarded_def
    by (rule if_not_P[OF h_not_cond])
  show h_gam0: "Gamma_L_1d_full E t_hop = 0"
    by (rule Gamma_L_1d_full_props(1)[OF h_out])

  let ?dE_bare = "E - H_dot_up t_hop ed_shift zeeman - Re_Sigma_L_1d_full E t_hop"
  let ?dE_tot = "?dE_bare - Re Sig_ph_r"
  let ?gam_tot = "(Gamma_L_1d_full E t_hop / 2) - Im Sig_ph_r"

  have h_gap_pos: "0 < gap"
    unfolding gap_def using h_nobound by linarith
  have h_gap_sq_pos: "0 < gap ^ 2"
    using h_gap_pos by simp
  have h_gap_sq_le_bare: "gap ^ 2 \<le> ?dE_bare ^ 2"
    unfolding gap_def
    by (rule tight_binding_out_of_band_detuning_gap(2)[OF ht h_out h_nobound])
  have h_dE_bare_sq_pos: "0 < ?dE_bare ^ 2"
    by (rule tight_binding_out_of_band_detuning_gap(3)[OF ht h_out h_nobound])

  have h_dE_eq: "?dE_tot = ?dE_bare"
    unfolding h_sig0 by simp
  have h_gam_eq: "?gam_tot = 0"
    unfolding h_sig0 h_gam0 by simp
  have h_den_eq: "?dE_tot ^ 2 + ?gam_tot ^ 2 = ?dE_bare ^ 2"
    unfolding h_dE_eq h_gam_eq by simp
  have h_den_pos: "0 < ?dE_tot ^ 2 + ?gam_tot ^ 2"
    unfolding h_den_eq by (rule h_dE_bare_sq_pos)
  have h_den_nn: "0 \<le> ?dE_tot ^ 2 + ?gam_tot ^ 2"
    using h_den_pos by linarith
  have h_gap_le_den: "gap ^ 2 \<le> ?dE_tot ^ 2 + ?gam_tot ^ 2"
    unfolding h_den_eq by (rule h_gap_sq_le_bare)

  have hcmod_sq: "(cmod (Complex ?dE_tot ?gam_tot)) ^ 2 = ?dE_tot ^ 2 + ?gam_tot ^ 2"
    unfolding cmod_def using h_den_nn by simp
  have hdiv: "(cmod (1 / Complex ?dE_tot ?gam_tot)) ^ 2 = 1 / (?dE_tot ^ 2 + ?gam_tot ^ 2)"
    unfolding norm_divide power_divide hcmod_sq by simp

  show "0 < (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift zeeman)
                     (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2"
    unfolding dyson_G_up_r_def hdiv using h_den_pos by simp

  have h_inv_le: "\<And>a b :: real. 0 < a \<Longrightarrow> 0 < b \<Longrightarrow> a \<le> b \<Longrightarrow> 1 / b \<le> 1 / a"
    by (simp add: field_simps)
  have h_bound: "1 / (?dE_tot ^ 2 + ?gam_tot ^ 2) \<le> 1 / (gap ^ 2)"
    by (rule h_inv_le[OF h_gap_sq_pos h_den_pos h_gap_le_den])
  show "(cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift zeeman)
                (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2
        \<le> 1 / (gap ^ 2)"
    unfolding dyson_G_up_r_def hdiv by (rule h_bound)
qed

theorem cpass_dyson_full_axis_abs_G_sq_positive:
  fixes E t_hop ed_shift zeeman re_part re_lt re_gt W omega mu kT_L kT_R :: real
  assumes ht: "0 < t_hop"
    and h_nobound: "abs (ed_shift - (1 / 2) * zeeman) < t_hop"
  defines "Sig_ph_r \<equiv> kb_sigma_ph_born_guarded E t_hop re_part re_lt re_gt W omega mu kT_L kT_R"
  shows "0 < (cmod (dyson_G_up_r E (H_dot_up t_hop ed_shift zeeman)
                      (Re_Sigma_L_1d_full E t_hop) (Gamma_L_1d_full E t_hop) Sig_ph_r)) ^ 2"
proof (cases "in_open_band_1d E t_hop")
  case True
  let ?dE = "E - H_dot_up t_hop ed_shift zeeman - Re_Sigma_L_1d_full E t_hop - Re Sig_ph_r"
  let ?gam = "(Gamma_L_1d_full E t_hop / 2) - Im Sig_ph_r"

  have hE_gt: "0 < E" and hE_lt: "E < 4 * t_hop"
    using True unfolding in_open_band_1d_def by simp_all
  have hGam_eq: "Gamma_L_1d_full E t_hop = Gamma_L_1d E t_hop"
    by (rule Gamma_L_1d_full_in_band[OF hE_gt hE_lt])
  have hGam_pos: "0 < Gamma_L_1d_full E t_hop"
    unfolding hGam_eq by (rule tight_binding_Gamma_L_1d_pos[OF hE_gt hE_lt])
  have hIm_np: "Im Sig_ph_r \<le> 0"
    unfolding Sig_ph_r_def by (rule kb_sigma_ph_born_guarded_causality)

  have hgam_pos: "0 < ?gam"
    using hGam_pos hIm_np by linarith
  have hgam_sq: "0 < ?gam ^ 2"
    using hgam_pos by simp
  have hdE_nn: "0 \<le> ?dE ^ 2"
    by simp
  have hden_pos: "0 < ?dE ^ 2 + ?gam ^ 2"
    using hdE_nn hgam_sq by linarith
  have hden_nn: "0 \<le> ?dE ^ 2 + ?gam ^ 2"
    using hden_pos by linarith

  have hcmod_sq: "(cmod (Complex ?dE ?gam)) ^ 2 = ?dE ^ 2 + ?gam ^ 2"
    unfolding cmod_def using hden_nn by simp
  have hdiv: "(cmod (1 / Complex ?dE ?gam)) ^ 2 = 1 / (?dE ^ 2 + ?gam ^ 2)"
    unfolding norm_divide power_divide hcmod_sq by simp

  show ?thesis
    unfolding dyson_G_up_r_def hdiv using hden_pos by simp
next
  case False
  show ?thesis
    unfolding Sig_ph_r_def
    by (rule cpass_dyson_out_of_band_bounded(3)[OF ht False h_nobound])
qed

(* =========================================================================
   BAUSTEIN 3: WINKELABHAENGIGER HARTMANN-PINCH, MAGNETO-VORTEX-DREHFELD
   UND KAPITZA-TEMPERATURTEILER AN DER 5-nm-IRIDIUM-CLUSTERSCHICHT
   Formale Kopplung von Spintronic.py und Spinmodul.py an Baustein 1 & 2.
   ========================================================================= *)

(* --- 3A. Hartmann-Pinch & magnetische Randschicht-Kompression --- *)

definition hartmann_pinch_factor :: "real \<Rightarrow> real \<Rightarrow> real" where
  "hartmann_pinch_factor B_tot omega_rot =
     sqrt (1 + (8 * B_tot) ^ 2 + (omega_rot / 300) ^ 2)"

definition pinched_sheath_thickness :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "pinched_sheath_thickness d_sheath0 B_tot omega_rot =
     d_sheath0 / hartmann_pinch_factor B_tot omega_rot"

definition sheath_temp_gradient :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "sheath_temp_gradient dT_sheath d_sheath0 B_tot omega_rot =
     dT_sheath / pinched_sheath_thickness d_sheath0 B_tot omega_rot"

lemma hartmann_pinch_gt_one:
  fixes B_tot omega_rot :: real
  assumes h_active: "B_tot \<noteq> 0 \<or> omega_rot \<noteq> 0"
  shows "1 < hartmann_pinch_factor B_tot omega_rot"
proof -
  have nonneg_B: "0 \<le> (8 * B_tot) ^ 2" by simp
  have nonneg_W: "0 \<le> (omega_rot / 300) ^ 2" by simp
  have pos_sum: "0 < (8 * B_tot) ^ 2 + (omega_rot / 300) ^ 2"
  proof (cases "B_tot \<noteq> 0")
    case True
    have "0 < (8 * B_tot) ^ 2" using True by simp
    thus ?thesis using nonneg_W by linarith
  next
    case False
    hence "omega_rot \<noteq> 0" using h_active by simp
    hence "0 < (omega_rot / 300) ^ 2" by simp
    thus ?thesis using nonneg_B by linarith
  qed
  have gt1_arg: "1 < 1 + (8 * B_tot) ^ 2 + (omega_rot / 300) ^ 2"
    using pos_sum by linarith
  show ?thesis
    unfolding hartmann_pinch_factor_def using gt1_arg by simp
qed

lemma hartmann_sheath_gradient_amplification:
  fixes dT_sheath d_sheath0 B_tot omega_rot :: real
  assumes hdT: "0 < dT_sheath"
    and hd0: "0 < d_sheath0"
    and hB: "B_tot \<noteq> 0 \<or> omega_rot \<noteq> 0"
  shows "dT_sheath / d_sheath0 < sheath_temp_gradient dT_sheath d_sheath0 B_tot omega_rot"
proof -
  let ?p = "hartmann_pinch_factor B_tot omega_rot"
  have hp_gt1: "1 < ?p"
    by (rule hartmann_pinch_gt_one[OF hB])
  have hp_pos: "0 < ?p"
    using hp_gt1 by linarith
  have h_base_pos: "0 < dT_sheath / d_sheath0"
    by (rule divide_pos_pos[OF hdT hd0])
  have h_grad_eq:
    "sheath_temp_gradient dT_sheath d_sheath0 B_tot omega_rot = (dT_sheath / d_sheath0) * ?p"
    unfolding sheath_temp_gradient_def pinched_sheath_thickness_def
    using hd0 hp_pos by (simp add: field_simps)
  have h_scale: "(dT_sheath / d_sheath0) * 1 < (dT_sheath / d_sheath0) * ?p"
    by (rule mult_strict_left_mono[OF hp_gt1 h_base_pos])
  show ?thesis
    unfolding h_grad_eq using h_scale by simp
qed

(* --- 3B. Gerichtetes B-Feld (Winkel theta) & Iridium-SPP-Nahfeldboost --- *)

definition iridium_spp_boost :: "real \<Rightarrow> real" where
  "iridium_spp_boost p_gas = 1 + (1 / 2) * ln (1 + p_gas)"

definition magneto_chiral_weight :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "magneto_chiral_weight W_base theta p_gas =
     W_base * abs (sin (2 * theta)) * iridium_spp_boost p_gas"

(* Verbindet Lorentz-Scherung (sin theta * cos theta) mit chiraler Projektion sin(2*theta) *)
lemma magneto_vortex_double_angle_identity:
  fixes theta :: real
  shows "sin (2 * theta) = 2 * sin theta * cos theta"
proof -
  have two_th: "2 * theta = theta + theta"
    by simp
  show ?thesis
    unfolding two_th sin_add by (simp add: algebra_simps)
qed

lemma alpha_eff_polarisation_sym:
  fixes theta :: real
  shows "abs (sin (2 * (pi / 2 - theta))) = abs (sin (2 * theta))"
proof -
  have ang_eq: "2 * (pi / 2 - theta) = pi - 2 * theta"
    by (simp add: algebra_simps)
  show ?thesis
    unfolding ang_eq by (simp add: sin_diff)
qed

lemma magneto_chiral_weight_polarisation_sym:
  fixes W_base theta p_gas :: real
  shows "magneto_chiral_weight W_base (pi / 2 - theta) p_gas
         = magneto_chiral_weight W_base theta p_gas"
  unfolding magneto_chiral_weight_def alpha_eff_polarisation_sym ..

(* Ohne Verkippung (theta = 0 oder pi/2) entsteht kein chirales Drehfeld *)
lemma magneto_vortex_zero_without_tilt:
  fixes W_base p_gas :: real
  shows "magneto_chiral_weight W_base 0 p_gas = 0"
    and "magneto_chiral_weight W_base (pi / 2) p_gas = 0"
  unfolding magneto_chiral_weight_def by simp_all

(* Schraeg gerichtetes B-Feld (0 < theta < pi/2) garantiert strikt W_eff > 0 *)
lemma magneto_vortex_weight_positive:
  fixes W_base theta p_gas :: real
  assumes hW: "0 < W_base"
    and hth_gt: "0 < theta"
    and hth_lt: "theta < pi / 2"
    and hp: "0 \<le> p_gas"
  shows "0 < magneto_chiral_weight W_base theta p_gas"
proof -
  have h2th_gt: "0 < 2 * theta"
    using hth_gt by linarith
  have h2th_lt: "2 * theta < pi"
    using hth_lt by linarith
  have h_sin_pos: "0 < sin (2 * theta)"
    by (rule sin_gt_zero[OF h2th_gt h2th_lt])
  have h_abs_pos: "0 < abs (sin (2 * theta))"
    using h_sin_pos by linarith

  have hp1_ge1: "1 \<le> 1 + p_gas"
    using hp by linarith
  have hp1_pos: "0 < 1 + p_gas"
    using hp by linarith
  have h_ln_nonneg: "0 \<le> ln (1 + p_gas)"
    using hp1_pos hp1_ge1 by simp
  have h_spp_pos: "0 < iridium_spp_boost p_gas"
    unfolding iridium_spp_boost_def using h_ln_nonneg by linarith

  have h_w_sin: "0 < W_base * abs (sin (2 * theta))"
    by (rule mult_pos_pos[OF hW h_abs_pos])
  show ?thesis
    unfolding magneto_chiral_weight_def
    by (rule mult_pos_pos[OF h_w_sin h_spp_pos])
qed

(* --- 3C. Kapitza-Spannungsteiler an der 5-nm-Iridium-Clusterschicht --- *)

definition acoustic_mismatch_refl :: "real \<Rightarrow> real \<Rightarrow> real" where
  "acoustic_mismatch_refl Z_ir Z_sub = ((Z_ir - Z_sub) / (Z_ir + Z_sub)) ^ 2"

definition iridium_cluster_kapitza_factor :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "iridium_cluster_kapitza_factor Z_ir Z_sub cov =
     1 + (6 + 18 * acoustic_mismatch_refl Z_ir Z_sub) * ((1 / 4) + (3 / 4) * cov)"

definition kapitza_active_zone :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "kapitza_active_zone ell_k0 lambda_sd Z_ir Z_sub cov =
     ell_k0 * iridium_cluster_kapitza_factor Z_ir Z_sub cov + 2 * lambda_sd"

definition kapitza_divider :: "real \<Rightarrow> real \<Rightarrow> real" where
  "kapitza_divider d1 active_zone = active_zone / (d1 + active_zone)"

definition kapitza_T_R ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "kapitza_T_R T_front T_back d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit =
     T_back + dT_limit * tanh (((T_front - T_back)
       * kapitza_divider d1 (kapitza_active_zone ell_k0 lambda_sd Z_ir Z_sub cov)) / dT_limit)"

lemma iridium_cluster_kapitza_boost:
  fixes Z_ir Z_sub cov :: real
  assumes hcov: "0 \<le> cov"
  shows "5 / 2 \<le> iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    and "1 < iridium_cluster_kapitza_factor Z_ir Z_sub cov"
proof -
  let ?r = "acoustic_mismatch_refl Z_ir Z_sub"
  have hr: "0 \<le> ?r"
    unfolding acoustic_mismatch_refl_def by simp
  have f1: "6 \<le> 6 + 18 * ?r"
    using hr by linarith
  have f2: "1 / 4 \<le> (1 / 4) + (3 / 4) * cov"
    using hcov by linarith
  have f3: "0 \<le> 6 + 18 * ?r"
    using hr by linarith
  have f4: "0 \<le> (1 :: real) / 4"
    by simp
  have prod_ge: "6 * ((1 :: real) / 4) \<le> (6 + 18 * ?r) * ((1 / 4) + (3 / 4) * cov)"
    by (rule mult_mono[OF f1 f2 f3 f4])
  have prod_3_2: "3 / 2 \<le> (6 + 18 * ?r) * ((1 / 4) + (3 / 4) * cov)"
    using prod_ge by simp
  show "5 / 2 \<le> iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    unfolding iridium_cluster_kapitza_factor_def using prod_3_2 by linarith
  thus "1 < iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    by linarith
qed

lemma kapitza_divider_strict_mono:
  fixes d1 z0 z1 :: real
  assumes hd1: "0 < d1"
    and hz0: "0 < z0"
    and hz_lt: "z0 < z1"
  shows "kapitza_divider d1 z0 < kapitza_divider d1 z1"
proof -
  have h_den0: "0 < d1 + z0"
    using hd1 hz0 by linarith
  have h_den1: "0 < d1 + z1"
    using h_den0 hz_lt by linarith
  show ?thesis
    unfolding kapitza_divider_def
    using hd1 hz_lt h_den0 h_den1 by (simp add: field_simps)
qed

lemma iridium_cluster_amplifies_kapitza_divider:
  fixes d1 ell_k0 lambda_sd Z_ir Z_sub cov :: real
  assumes hd1: "0 < d1"
    and hell0: "0 < ell_k0"
    and hlsd: "0 \<le> lambda_sd"
    and hcov: "0 \<le> cov"
  shows "kapitza_divider d1 (ell_k0 + 2 * lambda_sd)
         < kapitza_divider d1 (kapitza_active_zone ell_k0 lambda_sd Z_ir Z_sub cov)"
proof -
  have hz0_pos: "0 < ell_k0 + 2 * lambda_sd"
    using hell0 hlsd by linarith
  have h_fac_gt1: "1 < iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    by (rule iridium_cluster_kapitza_boost(2)[OF hcov])
  have h_ell_lt: "ell_k0 * 1 < ell_k0 * iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    by (rule mult_strict_left_mono[OF h_fac_gt1 hell0])
  have hz_lt: "ell_k0 + 2 * lambda_sd < kapitza_active_zone ell_k0 lambda_sd Z_ir Z_sub cov"
    unfolding kapitza_active_zone_def using h_ell_lt by linarith
  show ?thesis
    by (rule kapitza_divider_strict_mono[OF hd1 hz0_pos hz_lt])
qed

lemma tanh_strict_bounds_pos:
  fixes x :: real
  assumes hx: "0 < x"
  shows "0 < tanh x"
    and "tanh x < 1"
proof -
  have hexp_pos: "0 < exp x" by simp
  have hexp_neg_pos: "0 < exp (- x)" by simp
  have h_lt_exp: "exp (- x) < exp x"
    using hx by simp
  have h_sinh_pos: "0 < sinh x"
    unfolding sinh_def using h_lt_exp by (simp add: field_simps, (linarith+)?)
  have h_cosh_pos: "0 < cosh x"
    unfolding cosh_def using hexp_pos hexp_neg_pos by (simp add: field_simps, (linarith+)?)
  have h_sinh_lt_cosh: "sinh x < cosh x"
    unfolding sinh_def cosh_def using hexp_neg_pos by (simp add: field_simps, (linarith+)?)
  show "0 < tanh x"
    unfolding tanh_def by (rule divide_pos_pos[OF h_sinh_pos h_cosh_pos])
  show "tanh x < 1"
    unfolding tanh_def using h_cosh_pos h_sinh_lt_cosh by (simp add: field_simps)
qed

lemma kapitza_junction_gradient_and_melt_safety:
  fixes T_front T_back T_melt d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit :: real
  assumes hdT_macro: "T_back < T_front"
    and hd1: "0 < d1"
    and hell0: "0 < ell_k0"
    and hlsd: "0 \<le> lambda_sd"
    and hcov: "0 \<le> cov"
    and hlim: "0 < dT_limit"
    and hmelt: "T_back + dT_limit \<le> T_melt"
  shows "T_back < kapitza_T_R T_front T_back d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit"
    and "kapitza_T_R T_front T_back d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit < T_melt"
proof -
  let ?zone = "kapitza_active_zone ell_k0 lambda_sd Z_ir Z_sub cov"
  have h_fac_gt1: "1 < iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    by (rule iridium_cluster_kapitza_boost(2)[OF hcov])
  have h_fac_pos: "0 < iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    using h_fac_gt1 by linarith
  have h_ellk_pos: "0 < ell_k0 * iridium_cluster_kapitza_factor Z_ir Z_sub cov"
    by (rule mult_pos_pos[OF hell0 h_fac_pos])
  have h_zone_pos: "0 < ?zone"
    unfolding kapitza_active_zone_def using h_ellk_pos hlsd by linarith
  have h_den_pos: "0 < d1 + ?zone"
    using hd1 h_zone_pos by linarith
  have h_div_pos: "0 < kapitza_divider d1 ?zone"
    unfolding kapitza_divider_def by (rule divide_pos_pos[OF h_zone_pos h_den_pos])
  have h_diff_pos: "0 < T_front - T_back"
    using hdT_macro by linarith
  have h_raw_pos: "0 < (T_front - T_back) * kapitza_divider d1 ?zone"
    by (rule mult_pos_pos[OF h_diff_pos h_div_pos])

  let ?arg = "((T_front - T_back) * kapitza_divider d1 ?zone) / dT_limit"
  have h_arg_pos: "0 < ?arg"
    by (rule divide_pos_pos[OF h_raw_pos hlim])
  have h_tanh_pos: "0 < tanh ?arg"
    by (rule tanh_strict_bounds_pos(1)[OF h_arg_pos])
  have h_tanh_lt1: "tanh ?arg < 1"
    by (rule tanh_strict_bounds_pos(2)[OF h_arg_pos])

  have h_junc_pos: "0 < dT_limit * tanh ?arg"
    by (rule mult_pos_pos[OF hlim h_tanh_pos])
  have h_junc_lt_lim: "dT_limit * tanh ?arg < dT_limit * 1"
    by (rule mult_strict_left_mono[OF h_tanh_lt1 hlim])

  show "T_back < kapitza_T_R T_front T_back d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit"
    unfolding kapitza_T_R_def using h_junc_pos by linarith
  show "kapitza_T_R T_front T_back d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit < T_melt"
    unfolding kapitza_T_R_def using h_junc_lt_lim hmelt by linarith
qed

(* --- 3D. Gesamtsatz Baustein 1 + 2 + 3: Magneto-GDOES CPASS-Spinstrom --- *)

definition cpass_born_J_s ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T_L T_R omega E mu =
     kb_J_s_spec abs_G_sq Gamma_L
       (fermi_dirac E mu (kB * T_L))
       (kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R)))
       (kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R)))"

definition cpass_born_J_ph ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T_L T_R omega E mu =
     (let sig_lt = kb_born_sigma_lt re_lt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R));
          sig_gt = kb_born_sigma_gt re_gt W (fermi_dirac (E - omega) mu (kB * T_L)) (bose_einstein omega (kB * T_R))
      in kb_J_ph_spec abs_G_sq Gamma_L (fermi_dirac E mu (kB * T_L))
           (kb_sigma_retarded re_part sig_lt sig_gt) sig_lt)"

corollary cpass_born_kms_equilibrium:
  fixes abs_G_sq Gamma_L W re_part re_lt re_gt kB T omega E mu :: real
  assumes hkB: "0 < kB"
    and hT: "0 < T"
    and hw: "0 < omega"
  shows "cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T T omega E mu = 0"
    and "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T T omega E mu = 0"
proof -
  have hkT: "0 < kB * T"
    by (rule mult_pos_pos[OF hkB hT])
  have h_kern_zero:
    "cpass_collision_kernel
       (fermi_dirac E mu (kB * T))
       (fermi_dirac (E - omega) mu (kB * T))
       (bose_einstein omega (kB * T)) = 0"
    by (rule cpass_detailed_balance_equilibrium[OF hw hkT])
  show h_js_zero: "cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T T omega E mu = 0"
    unfolding cpass_born_J_s_def kb_J_s_spec_def kb_J_eff_from_born_mode h_kern_zero
    by simp
  have h_cons:
    "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T T omega E mu
     = cpass_born_J_s abs_G_sq Gamma_L W re_lt re_gt kB T T omega E mu"
    unfolding cpass_born_J_ph_def cpass_born_J_s_def Let_def kadanoff_baym_spin_phonon_conservation ..
  show "cpass_born_J_ph abs_G_sq Gamma_L W re_part re_lt re_gt kB T T omega E mu = 0"
    unfolding h_cons by (rule h_js_zero)
qed

theorem magneto_gdoes_iridium_cpass_master:
  fixes abs_G_sq Gamma_L W_base theta p_gas re_part re_lt re_gt :: real
    and T_front T_back T_melt d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit :: real
    and kB omega E mu :: real
  assumes hG: "0 < abs_G_sq"
    and hGam: "0 < Gamma_L"
    and hW_base: "0 < W_base"
    and hth_gt: "0 < theta"
    and hth_lt: "theta < pi / 2"
    and hp: "0 \<le> p_gas"
    and hkB: "0 < kB"
    and hT_back: "0 < T_back"
    and hdT_macro: "T_back < T_front"
    and hd1: "0 < d1"
    and hell0: "0 < ell_k0"
    and hlsd: "0 \<le> lambda_sd"
    and hcov: "0 \<le> cov"
    and hlim: "0 < dT_limit"
    and hmelt: "T_back + dT_limit \<le> T_melt"
    and hw: "0 < omega"
  defines "W_eff \<equiv> magneto_chiral_weight W_base theta p_gas"
    and "T_R_eff \<equiv> kapitza_T_R T_front T_back d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit"
  shows "T_back < T_R_eff"
    and "T_R_eff < T_melt"
    and "- cpass_born_J_ph abs_G_sq Gamma_L W_eff re_part re_lt re_gt kB T_back T_R_eff omega E mu
         = - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back T_R_eff omega E mu"
    and "0 < - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back T_R_eff omega E mu"
proof -
  have hW_eff: "0 < W_eff"
    unfolding W_eff_def
    by (rule magneto_vortex_weight_positive[OF hW_base hth_gt hth_lt hp])
  show hgrad_eff: "T_back < T_R_eff"
    unfolding T_R_eff_def
    by (rule kapitza_junction_gradient_and_melt_safety(1)[OF hdT_macro hd1 hell0 hlsd hcov hlim hmelt])
  show "T_R_eff < T_melt"
    unfolding T_R_eff_def
    by (rule kapitza_junction_gradient_and_melt_safety(2)[OF hdT_macro hd1 hell0 hlsd hcov hlim hmelt])
  show "- cpass_born_J_ph abs_G_sq Gamma_L W_eff re_part re_lt re_gt kB T_back T_R_eff omega E mu
        = - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back T_R_eff omega E mu"
    unfolding cpass_born_J_ph_def cpass_born_J_s_def Let_def kadanoff_baym_spin_phonon_conservation ..
  show "0 < - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back T_R_eff omega E mu"
    unfolding cpass_born_J_s_def
    by (rule cpass_forward_spin_current_positive[OF hG hGam hW_eff hkB hT_back hgrad_eff hw])
qed

(* =========================================================================
   BAUSTEIN 4: ALLGEMEINE FARKAS-OPTIMALITAET, DUALGEWICHTE (4er & 3er TRAEGER),
   HEBELARM-KLAMMERUNG UND DURCHGEHENDER OES-BOLTZMANN-CPASS-HAUPTSATZ
   Schliesst den Kreis zwischen Optik_Drift_LP_Cert.py, Spintronic.py & Spinmodul.py.
   ========================================================================= *)

(* --- 4A. Kanonische LP-Zeilen, Farkas-Dualitaet & 3er-Stuetzstellenformel --- *)

definition drift_poly :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "drift_poly c0 c1 c2 tau = c0 + tau * c1 + (tau ^ 2) * c2"

definition lp_row_slack ::
  "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
where
  "lp_row_slack a0 a1 a2 rhs c0 c1 c2 eps = a0 * c0 + a1 * c1 + a2 * c2 + eps - rhs"

lemma weight_lp_row_slack:
  fixes y a0 a1 a2 rhs c0 c1 c2 eps :: real
  shows "y * lp_row_slack a0 a1 a2 rhs c0 c1 c2 eps
         = (y * a0) * c0 + (y * a1) * c1 + (y * a2) * c2 + y * eps - y * rhs"
  unfolding lp_row_slack_def
  by (simp add: distrib_left right_diff_distrib mult.assoc)

lemma farkas_4pt_algebraic_identity:
  fixes y0 y1 y2 y3 :: real
    and a0_0 a1_0 a2_0 rhs0 :: real
    and a0_1 a1_1 a2_1 rhs1 :: real
    and a0_2 a1_2 a2_2 rhs2 :: real
    and a0_3 a1_3 a2_3 rhs3 :: real
    and c0 c1 c2 eps :: real
  assumes hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 = 0"
    and hnorm: "y0 + y1 + y2 + y3 = 1"
  shows "y0 * lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps
       + y1 * lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps
       + y2 * lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps
       + y3 * lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps
       = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3)"
proof -
  have h_c0: "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 + (y3 * a0_3) * c0 = 0"
  proof -
    have "(y0 * a0_0) * c0 + (y1 * a0_1) * c0 + (y2 * a0_2) * c0 + (y3 * a0_3) * c0
          = (y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3) * c0"
      by (simp add: distrib_right)
    also have "... = 0 * c0"
      unfolding hm0 ..
    also have "... = 0"
      by simp
    finally show ?thesis .
  qed
  have h_c1: "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 + (y3 * a1_3) * c1 = 0"
  proof -
    have "(y0 * a1_0) * c1 + (y1 * a1_1) * c1 + (y2 * a1_2) * c1 + (y3 * a1_3) * c1
          = (y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3) * c1"
      by (simp add: distrib_right)
    also have "... = 0 * c1"
      unfolding hm1 ..
    also have "... = 0"
      by simp
    finally show ?thesis .
  qed
  have h_c2: "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 + (y3 * a2_3) * c2 = 0"
  proof -
    have "(y0 * a2_0) * c2 + (y1 * a2_1) * c2 + (y2 * a2_2) * c2 + (y3 * a2_3) * c2
          = (y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3) * c2"
      by (simp add: distrib_right)
    also have "... = 0 * c2"
      unfolding hm2 ..
    also have "... = 0"
      by simp
    finally show ?thesis .
  qed
  have h_eps: "y0 * eps + y1 * eps + y2 * eps + y3 * eps = eps"
  proof -
    have "y0 * eps + y1 * eps + y2 * eps + y3 * eps = (y0 + y1 + y2 + y3) * eps"
      by (simp add: distrib_right)
    also have "... = 1 * eps"
      unfolding hnorm ..
    also have "... = eps"
      by simp
    finally show ?thesis .
  qed
  show ?thesis
    unfolding weight_lp_row_slack
    using h_c0 h_c1 h_c2 h_eps by linarith
qed

lemma farkas_4pt_weak_duality:
  fixes y0 y1 y2 y3 :: real
    and a0_0 a1_0 a2_0 rhs0 :: real
    and a0_1 a1_1 a2_1 rhs1 :: real
    and a0_2 a1_2 a2_2 rhs2 :: real
    and a0_3 a1_3 a2_3 rhs3 :: real
    and c0 c1 c2 eps :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 = 0"
    and hnorm: "y0 + y1 + y2 + y3 = 1"
    and hfeas:
      "0 \<le> lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps"
  shows "y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3 \<le> eps"
proof -
  have p0: "0 \<le> y0 * lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy(1) hfeas(1)])
  have p1: "0 \<le> y1 * lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy(2) hfeas(2)])
  have p2: "0 \<le> y2 * lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy(3) hfeas(3)])
  have p3: "0 \<le> y3 * lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy(4) hfeas(4)])
  have fid:
    "y0 * lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps
     + y1 * lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps
     + y2 * lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps
     + y3 * lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps
     = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3)"
    by (rule farkas_4pt_algebraic_identity[OF hm0 hm1 hm2 hnorm])
  show ?thesis
    using p0 p1 p2 p3 fid by linarith
qed

lemma farkas_4pt_complementary_slackness:
  fixes y0 y1 y2 y3 :: real
    and a0_0 a1_0 a2_0 rhs0 :: real
    and a0_1 a1_1 a2_1 rhs1 :: real
    and a0_2 a1_2 a2_2 rhs2 :: real
    and a0_3 a1_3 a2_3 rhs3 :: real
    and c0 c1 c2 eps :: real
  assumes hy_pos: "0 < y0" "0 < y1" "0 < y2" "0 < y3"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 = 0"
    and hnorm: "y0 + y1 + y2 + y3 = 1"
    and hfeas:
      "0 \<le> lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps"
    and hgap: "eps = y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3"
  shows "lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps = 0"
    and "lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps = 0"
    and "lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps = 0"
    and "lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps = 0"
proof -
  have hy0: "0 \<le> y0" and yn0: "y0 \<noteq> 0" using hy_pos(1) by linarith+
  have hy1: "0 \<le> y1" and yn1: "y1 \<noteq> 0" using hy_pos(2) by linarith+
  have hy2: "0 \<le> y2" and yn2: "y2 \<noteq> 0" using hy_pos(3) by linarith+
  have hy3: "0 \<le> y3" and yn3: "y3 \<noteq> 0" using hy_pos(4) by linarith+

  have p0: "0 \<le> y0 * lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy0 hfeas(1)])
  have p1: "0 \<le> y1 * lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy1 hfeas(2)])
  have p2: "0 \<le> y2 * lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy2 hfeas(3)])
  have p3: "0 \<le> y3 * lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps"
    by (rule mult_nonneg_nonneg[OF hy3 hfeas(4)])
  have fid:
    "y0 * lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps
     + y1 * lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps
     + y2 * lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps
     + y3 * lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps
     = eps - (y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3)"
    by (rule farkas_4pt_algebraic_identity[OF hm0 hm1 hm2 hnorm])

  have z0: "y0 * lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps = 0"
    using p0 p1 p2 p3 fid hgap by linarith
  have z1: "y1 * lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps = 0"
    using p0 p1 p2 p3 fid hgap by linarith
  have z2: "y2 * lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps = 0"
    using p0 p1 p2 p3 fid hgap by linarith
  have z3: "y3 * lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps = 0"
    using p0 p1 p2 p3 fid hgap by linarith

  show "lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps = 0" using yn0 z0 by simp
  show "lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps = 0" using yn1 z1 by simp
  show "lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps = 0" using yn2 z2 by simp
  show "lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps = 0" using yn3 z3 by simp
qed

(* Geschlossene analytische Dualgewichte fuer 3 geordnete Stuetzstellen (nu1 < nu2 < nu3) *)
definition cheb_y1 :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "cheb_y1 nu1 nu2 nu3 = (nu3 - nu2) / (2 * (nu3 - nu1))"

definition cheb_y2 :: "real" where
  "cheb_y2 = 1 / 2"

definition cheb_y3 :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "cheb_y3 nu1 nu2 nu3 = (nu2 - nu1) / (2 * (nu3 - nu1))"

lemma chebyshev_3pt_millikan_dual_weights:
  fixes nu1 nu2 nu3 :: real
  assumes h12: "nu1 < nu2"
    and h23: "nu2 < nu3"
  shows "0 < cheb_y1 nu1 nu2 nu3"
    and "0 < cheb_y2"
    and "0 < cheb_y3 nu1 nu2 nu3"
    and "cheb_y1 nu1 nu2 nu3 + cheb_y2 + cheb_y3 nu1 nu2 nu3 = 1"
    and "cheb_y1 nu1 nu2 nu3 - cheb_y2 + cheb_y3 nu1 nu2 nu3 = 0"
    and "cheb_y1 nu1 nu2 nu3 * nu1 - cheb_y2 * nu2 + cheb_y3 nu1 nu2 nu3 * nu3 = 0"
proof -
  let ?D = "2 * (nu3 - nu1)"
  have h13: "nu1 < nu3" using h12 h23 by linarith
  have hD_pos: "0 < ?D" using h13 by simp
  have hD_neq: "?D \<noteq> 0" using hD_pos by linarith
  have h23_diff: "0 < nu3 - nu2" using h23 by linarith
  have h12_diff: "0 < nu2 - nu1" using h12 by linarith

  show "0 < cheb_y1 nu1 nu2 nu3"
    unfolding cheb_y1_def by (rule divide_pos_pos[OF h23_diff hD_pos])
  show "0 < cheb_y2"
    unfolding cheb_y2_def by simp
  show "0 < cheb_y3 nu1 nu2 nu3"
    unfolding cheb_y3_def by (rule divide_pos_pos[OF h12_diff hD_pos])

  have hy2_frac: "cheb_y2 = (nu3 - nu1) / ?D"
    unfolding cheb_y2_def using hD_neq by (simp add: field_simps)

  have sum_num: "(nu3 - nu2) + (nu3 - nu1) + (nu2 - nu1) = ?D"
    by (simp add: algebra_simps, (linarith+)?)
  show "cheb_y1 nu1 nu2 nu3 + cheb_y2 + cheb_y3 nu1 nu2 nu3 = 1"
    unfolding cheb_y1_def cheb_y3_def hy2_frac
    unfolding add_divide_distrib[symmetric] sum_num
    using hD_neq by simp

  have alt_num: "(nu3 - nu2) - (nu3 - nu1) + (nu2 - nu1) = 0"
    by simp
  show "cheb_y1 nu1 nu2 nu3 - cheb_y2 + cheb_y3 nu1 nu2 nu3 = 0"
    unfolding cheb_y1_def cheb_y3_def hy2_frac
    unfolding diff_divide_distrib[symmetric] add_divide_distrib[symmetric] alt_num
    by simp

  have mom_num: "(nu3 - nu2) * nu1 - (nu3 - nu1) * nu2 + (nu2 - nu1) * nu3 = 0"
    by (simp add: algebra_simps, (linarith+)?)
  show "cheb_y1 nu1 nu2 nu3 * nu1 - cheb_y2 * nu2 + cheb_y3 nu1 nu2 nu3 * nu3 = 0"
    unfolding cheb_y1_def cheb_y3_def hy2_frac times_divide_eq_left
    unfolding diff_divide_distrib[symmetric] add_divide_distrib[symmetric] mom_num
    by simp
qed

(* --- 4B. Zwei-Fenster-Sensorzeilen & Klammerung des Puls-Hebelarms --- *)

lemma dark_upper_slack_iff:
  fixes I_k tau c0 c1 c2 eps :: real
  shows "(0 \<le> lp_row_slack 1 tau (tau ^ 2) I_k c0 c1 c2 eps)
         \<longleftrightarrow> (I_k - drift_poly c0 c1 c2 tau \<le> eps)"
proof -
  have s0: "1 * c0 = c0" by simp
  have eq_lhs: "lp_row_slack 1 tau (tau ^ 2) I_k c0 c1 c2 eps = eps - (I_k - drift_poly c0 c1 c2 tau)"
    unfolding lp_row_slack_def drift_poly_def s0 by linarith
  show ?thesis
    unfolding eq_lhs by linarith
qed

lemma pulse_pos_slack_iff:
  fixes I_k tau c0 c1 c2 eps :: real
  shows "(0 \<le> lp_row_slack (- 1) (- tau) (- (tau ^ 2)) (- I_k) c0 c1 c2 eps)
         \<longleftrightarrow> (0 \<le> I_k - drift_poly c0 c1 c2 tau + eps)"
proof -
  have s1: "(- 1) * c0 = - c0" by simp
  have s2: "(- tau) * c1 = - (tau * c1)" by simp
  have s3: "(- (tau ^ 2)) * c2 = - ((tau ^ 2) * c2)" by simp
  have eq_lhs:
    "lp_row_slack (- 1) (- tau) (- (tau ^ 2)) (- I_k) c0 c1 c2 eps
     = I_k - drift_poly c0 c1 c2 tau + eps"
    unfolding lp_row_slack_def drift_poly_def s1 s2 s3 by linarith
  show ?thesis
    unfolding eq_lhs ..
qed

lemma dark_lower_slack_iff:
  fixes I_k tau c0 c1 c2 eps :: real
  shows "(0 \<le> lp_row_slack (- 1) (- tau) (- (tau ^ 2)) (- I_k) c0 c1 c2 eps)
         \<longleftrightarrow> (- eps \<le> I_k - drift_poly c0 c1 c2 tau)"
  unfolding pulse_pos_slack_iff by linarith

lemma pulse_positivity_clamps_drift_overshoot:
  fixes I_mess I_true b_true eta_max tau c0 c1 c2 eps :: real
  assumes h_row: "0 \<le> lp_row_slack (- 1) (- tau) (- (tau ^ 2)) (- I_mess) c0 c1 c2 eps"
    and h_noise: "abs (I_mess - (I_true + b_true)) \<le> eta_max"
  shows "0 \<le> I_mess - drift_poly c0 c1 c2 tau + eps"
    and "drift_poly c0 c1 c2 tau - b_true \<le> I_true + eta_max + eps"
proof -
  show h_pos: "0 \<le> I_mess - drift_poly c0 c1 c2 tau + eps"
    using h_row unfolding pulse_pos_slack_iff .
  show "drift_poly c0 c1 c2 tau - b_true \<le> I_true + eta_max + eps"
    using h_pos h_noise by linarith
qed

(* --- 4C. OES-Boltzmann-Elektronentemperatur & Sheath-Wärmefluss -> CPASS --- *)

definition oes_boltzmann_Te :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "oes_boltzmann_Te delta_E I1 I2 = delta_E / ln (I2 / I1)"

definition sheath_heat_flux :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "sheath_heat_flux h_sheath k_eV_K Te_eV T_center = h_sheath * (k_eV_K * Te_eV - T_center)"

definition axial_T_front :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "axial_T_front T_center q_front d1 k_solid = T_center + (1 / 2) * ((q_front * d1) / k_solid)"

definition axial_T_back :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "axial_T_back T_amb T_center q_front d1 k_solid diff_fac =
     max T_amb (T_center - (1 / 2) * (((q_front * d1) / k_solid) * diff_fac))"

lemma oes_boltzmann_Te_exact_recovery:
  fixes delta_E Te_true I2 :: real
  assumes hdE: "0 < delta_E"
    and hTe: "0 < Te_true"
    and hI2: "0 < I2"
  shows "oes_boltzmann_Te delta_E (I2 * exp (- delta_E / Te_true)) I2 = Te_true"
proof -
  have hexp_pos: "0 < exp (- delta_E / Te_true)" by simp
  have hexp_neq: "exp (- delta_E / Te_true) \<noteq> 0" using hexp_pos by linarith
  have hI2_neq: "I2 \<noteq> 0" using hI2 by linarith
  have prod_one: "exp (delta_E / Te_true) * exp (- delta_E / Te_true) = 1"
  proof -
    have "exp (delta_E / Te_true) * exp (- delta_E / Te_true)
          = exp (delta_E / Te_true + (- delta_E / Te_true))"
      by (rule exp_add[symmetric])
    also have "... = 1"
      by simp
    finally show ?thesis .
  qed
  have cancel_I2:
    "I2 / (I2 * exp (- delta_E / Te_true)) = 1 / exp (- delta_E / Te_true)"
    using hI2_neq hexp_neq by (simp add: field_simps)
  have inv_eq: "1 / exp (- delta_E / Te_true) = exp (delta_E / Te_true)"
    using hexp_neq prod_one by (simp add: divide_simps)
  have ln_eq: "ln (I2 / (I2 * exp (- delta_E / Te_true))) = delta_E / Te_true"
    unfolding cancel_I2 inv_eq by simp
  show ?thesis
    unfolding oes_boltzmann_Te_def ln_eq
    using hdE hTe by (simp add: field_simps)
qed

lemma oes_boltzmann_Te_lower_bound:
  fixes delta_E I1_lp I2_lp I1_min I2_max :: real
  assumes hdE: "0 < delta_E"
    and hI1_min: "0 < I1_min"
    and hI1_ge: "I1_min \<le> I1_lp"
    and hI12_lt: "I1_lp < I2_lp"
    and hI2_le: "I2_lp \<le> I2_max"
  shows "delta_E / ln (I2_max / I1_min) \<le> oes_boltzmann_Te delta_E I1_lp I2_lp"
    and "0 < oes_boltzmann_Te delta_E I1_lp I2_lp"
proof -
  have hI1_pos: "0 < I1_lp" using hI1_min hI1_ge by linarith
  have hI2_pos: "0 < I2_lp" using hI1_pos hI12_lt by linarith
  have hI2_max_pos: "0 < I2_max" using hI2_pos hI2_le by linarith
  have h_rat_gt1: "1 < I2_lp / I1_lp"
    using hI1_pos hI12_lt by (simp add: field_simps)
  have h_rat_pos: "0 < I2_lp / I1_lp"
    using h_rat_gt1 by linarith
  have h_bound_pos: "0 < I2_max / I1_min"
    by (rule divide_pos_pos[OF hI2_max_pos hI1_min])

  have hI2_max_nn: "0 \<le> I2_max" using hI2_max_pos by linarith
  have hI1_min_nn: "0 \<le> I1_min" using hI1_min by linarith
  have h_cross: "I2_lp * I1_min \<le> I2_max * I1_lp"
    by (rule mult_mono[OF hI2_le hI1_ge hI2_max_nn hI1_min_nn])
  have h_rat_le: "I2_lp / I1_lp \<le> I2_max / I1_min"
    using hI1_pos hI1_min h_cross by (simp add: field_simps)

  have h_ln_pos: "0 < ln (I2_lp / I1_lp)"
    using h_rat_pos h_rat_gt1 by simp
  have h_ln_le: "ln (I2_lp / I1_lp) \<le> ln (I2_max / I1_min)"
    using h_rat_pos h_bound_pos h_rat_le by simp
  have h_ln_bound_pos: "0 < ln (I2_max / I1_min)"
    using h_ln_pos h_ln_le by linarith
  have h_mul: "delta_E * ln (I2_lp / I1_lp) \<le> delta_E * ln (I2_max / I1_min)"
    using hdE h_ln_le by simp

  show "delta_E / ln (I2_max / I1_min) \<le> oes_boltzmann_Te delta_E I1_lp I2_lp"
    unfolding oes_boltzmann_Te_def
    using h_ln_pos h_ln_bound_pos h_mul by (simp add: field_simps)
  show "0 < oes_boltzmann_Te delta_E I1_lp I2_lp"
    unfolding oes_boltzmann_Te_def
    by (rule divide_pos_pos[OF hdE h_ln_pos])
qed

lemma axial_sheath_creates_macro_gradient:
  fixes T_amb T_center h_sheath k_eV_K Te_min Te_lp d1 k_solid diff_fac :: real
  assumes hT_amb: "0 < T_amb"
    and hT_center_ge: "T_amb \<le> T_center"
    and hh_sh: "0 < h_sheath"
    and hk_conv: "0 < k_eV_K"
    and hTe_hot: "T_center < k_eV_K * Te_min"
    and hTe_ge: "Te_min \<le> Te_lp"
    and hd1: "0 < d1"
    and hk_sol: "0 < k_solid"
    and hdiff: "0 \<le> diff_fac"
  defines "q_f \<equiv> sheath_heat_flux h_sheath k_eV_K Te_lp T_center"
  shows "0 < q_f"
    and "0 < axial_T_back T_amb T_center q_f d1 k_solid diff_fac"
    and "axial_T_back T_amb T_center q_f d1 k_solid diff_fac \<le> T_center"
    and "axial_T_back T_amb T_center q_f d1 k_solid diff_fac
         < axial_T_front T_center q_f d1 k_solid"
proof -
  have hkTe_le: "k_eV_K * Te_min \<le> k_eV_K * Te_lp"
    using hk_conv hTe_ge by simp
  have hdT_sh: "0 < k_eV_K * Te_lp - T_center"
    using hTe_hot hkTe_le by linarith
  show hq_pos: "0 < q_f"
    unfolding q_f_def sheath_heat_flux_def
    by (rule mult_pos_pos[OF hh_sh hdT_sh])

  have hqd1_pos: "0 < q_f * d1"
    by (rule mult_pos_pos[OF hq_pos hd1])
  have hdT_ax_pos: "0 < (q_f * d1) / k_solid"
    by (rule divide_pos_pos[OF hqd1_pos hk_sol])
  have hdT_ax_nn: "0 \<le> (q_f * d1) / k_solid"
    using hdT_ax_pos by linarith
  have hback_drop_nn: "0 \<le> ((q_f * d1) / k_solid) * diff_fac"
    by (rule mult_nonneg_nonneg[OF hdT_ax_nn hdiff])

  have hhalf_nn: "(0 :: real) \<le> 1 / 2" by simp
  have hhalf_pos: "(0 :: real) < 1 / 2" by simp
  have hdrop_half_nn: "0 \<le> (1 / 2) * (((q_f * d1) / k_solid) * diff_fac)"
    by (rule mult_nonneg_nonneg[OF hhalf_nn hback_drop_nn])
  have hfront_add_pos: "0 < (1 / 2) * ((q_f * d1) / k_solid)"
    by (rule mult_pos_pos[OF hhalf_pos hdT_ax_pos])

  show "0 < axial_T_back T_amb T_center q_f d1 k_solid diff_fac"
    unfolding axial_T_back_def using hT_amb by linarith
  show hback_le: "axial_T_back T_amb T_center q_f d1 k_solid diff_fac \<le> T_center"
    unfolding axial_T_back_def using hT_center_ge hdrop_half_nn by linarith
  have hfront_gt: "T_center < axial_T_front T_center q_f d1 k_solid"
    unfolding axial_T_front_def using hfront_add_pos by linarith
  show "axial_T_back T_amb T_center q_f d1 k_solid diff_fac
        < axial_T_front T_center q_f d1 k_solid"
    using hback_le hfront_gt by linarith
qed

(* --- 4D. Durchgehender Hauptsatz (Baustein 1 + 2 + 3 + 4 mit 1:1 min/max-Schmelzschutz) --- *)

theorem holistic_lp_oes_magneto_cpass_theorem:
  fixes y0 y1 y2 y3 :: real
    and a0_0 a1_0 a2_0 rhs0 :: real
    and a0_1 a1_1 a2_1 rhs1 :: real
    and a0_2 a1_2 a2_2 rhs2 :: real
    and a0_3 a1_3 a2_3 rhs3 :: real
    and c0 c1 c2 eps :: real
    and delta_E I1_lp I2_lp I1_min I2_max :: real
    and T_amb T_center T_melt h_sheath k_eV_K k_solid diff_fac :: real
    and d1 ell_k0 lambda_sd Z_ir Z_sub cov :: real
    and abs_G_sq Gamma_L W_base theta p_gas re_part re_lt re_gt :: real
    and kB omega E mu :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 = 0"
    and hnorm: "y0 + y1 + y2 + y3 = 1"
    and hfeas:
      "0 \<le> lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps"
    and hdE: "0 < delta_E"
    and hI1_min: "0 < I1_min"
    and hI1_ge: "I1_min \<le> I1_lp"
    and hI12_lt: "I1_lp < I2_lp"
    and hI2_le: "I2_lp \<le> I2_max"
    and hT_amb: "0 < T_amb"
    and hT_center_ge: "T_amb \<le> T_center"
    and hh_sh: "0 < h_sheath"
    and hk_conv: "0 < k_eV_K"
    and hTe_hot: "T_center < k_eV_K * (delta_E / ln (I2_max / I1_min))"
    and hd1: "0 < d1"
    and hk_sol: "0 < k_solid"
    and hdiff: "0 \<le> diff_fac"
    and hell0: "0 < ell_k0"
    and hlsd: "0 \<le> lambda_sd"
    and hcov: "0 \<le> cov"
    and hT_melt: "T_center < T_melt"
    and hG: "0 < abs_G_sq"
    and hGam: "0 < Gamma_L"
    and hW_base: "0 < W_base"
    and hth_gt: "0 < theta"
    and hth_lt: "theta < pi / 2"
    and hp: "0 \<le> p_gas"
    and hkB: "0 < kB"
    and hw: "0 < omega"
  defines "eps_star \<equiv> y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3"
    and "Te_lp \<equiv> oes_boltzmann_Te delta_E I1_lp I2_lp"
    and "W_eff \<equiv> magneto_chiral_weight W_base theta p_gas"
    and "T_back_ax \<equiv> axial_T_back T_amb T_center
           (sheath_heat_flux h_sheath k_eV_K (oes_boltzmann_Te delta_E I1_lp I2_lp) T_center)
           d1 k_solid diff_fac"
    and "T_R_eff \<equiv> kapitza_T_R
           (axial_T_front T_center
              (sheath_heat_flux h_sheath k_eV_K (oes_boltzmann_Te delta_E I1_lp I2_lp) T_center)
              d1 k_solid)
           (axial_T_back T_amb T_center
              (sheath_heat_flux h_sheath k_eV_K (oes_boltzmann_Te delta_E I1_lp I2_lp) T_center)
              d1 k_solid diff_fac)
           d1 ell_k0 lambda_sd Z_ir Z_sub cov
           (min 400 (max 0 (T_melt - axial_T_back T_amb T_center
              (sheath_heat_flux h_sheath k_eV_K (oes_boltzmann_Te delta_E I1_lp I2_lp) T_center)
              d1 k_solid diff_fac)))"
  shows "eps_star \<le> eps"
    and "delta_E / ln (I2_max / I1_min) \<le> Te_lp"
    and "T_back_ax < T_R_eff"
    and "T_R_eff < T_melt"
    and "- cpass_born_J_ph abs_G_sq Gamma_L W_eff re_part re_lt re_gt kB T_back_ax T_R_eff omega E mu
         = - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back_ax T_R_eff omega E mu"
    and "0 < - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back_ax T_R_eff omega E mu"
proof -
  let ?q_f = "sheath_heat_flux h_sheath k_eV_K Te_lp T_center"
  let ?T_front_ax = "axial_T_front T_center ?q_f d1 k_solid"
  let ?dT_lim = "min 400 (max 0 (T_melt - T_back_ax))"

  have eq_T_back: "T_back_ax = axial_T_back T_amb T_center ?q_f d1 k_solid diff_fac"
    unfolding T_back_ax_def Te_lp_def ..
  have eq_T_R: "T_R_eff = kapitza_T_R ?T_front_ax T_back_ax d1 ell_k0 lambda_sd Z_ir Z_sub cov ?dT_lim"
    unfolding T_R_eff_def T_back_ax_def Te_lp_def ..

  show "eps_star \<le> eps"
    unfolding eps_star_def
    by (rule farkas_4pt_weak_duality[OF hy hm0 hm1 hm2 hnorm hfeas])

  show hTe_ge: "delta_E / ln (I2_max / I1_min) \<le> Te_lp"
    unfolding Te_lp_def
    by (rule oes_boltzmann_Te_lower_bound(1)[OF hdE hI1_min hI1_ge hI12_lt hI2_le])

  have hT_back_pos: "0 < T_back_ax"
    unfolding eq_T_back
    by (rule axial_sheath_creates_macro_gradient(2)[OF hT_amb hT_center_ge hh_sh hk_conv hTe_hot hTe_ge hd1 hk_sol hdiff])
  have hT_back_le_c: "T_back_ax \<le> T_center"
    unfolding eq_T_back
    by (rule axial_sheath_creates_macro_gradient(3)[OF hT_amb hT_center_ge hh_sh hk_conv hTe_hot hTe_ge hd1 hk_sol hdiff])
  have hdT_macro: "T_back_ax < ?T_front_ax"
    unfolding eq_T_back
    by (rule axial_sheath_creates_macro_gradient(4)[OF hT_amb hT_center_ge hh_sh hk_conv hTe_hot hTe_ge hd1 hk_sol hdiff])

  have h_diff_pos: "0 < T_melt - T_back_ax"
    using hT_back_le_c hT_melt by linarith
  have h_diff_nn: "0 \<le> T_melt - T_back_ax"
    using h_diff_pos by linarith
  have hlim_eff: "0 < ?dT_lim"
    using h_diff_pos by (simp add: min_def max_def, (linarith+)?)
  have hmelt_back: "T_back_ax + ?dT_lim \<le> T_melt"
    using h_diff_nn by (simp add: min_def max_def, (linarith+)?)

  show "T_back_ax < T_R_eff"
    unfolding eq_T_R W_eff_def
    by (rule magneto_gdoes_iridium_cpass_master(1)[OF hG hGam hW_base hth_gt hth_lt hp hkB hT_back_pos hdT_macro hd1 hell0 hlsd hcov hlim_eff hmelt_back hw])
  show "T_R_eff < T_melt"
    unfolding eq_T_R W_eff_def
    by (rule magneto_gdoes_iridium_cpass_master(2)[OF hG hGam hW_base hth_gt hth_lt hp hkB hT_back_pos hdT_macro hd1 hell0 hlsd hcov hlim_eff hmelt_back hw])
  show "- cpass_born_J_ph abs_G_sq Gamma_L W_eff re_part re_lt re_gt kB T_back_ax T_R_eff omega E mu
        = - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back_ax T_R_eff omega E mu"
    unfolding eq_T_R W_eff_def
    by (rule magneto_gdoes_iridium_cpass_master(3)[OF hG hGam hW_base hth_gt hth_lt hp hkB hT_back_pos hdT_macro hd1 hell0 hlsd hcov hlim_eff hmelt_back hw])
  show "0 < - cpass_born_J_s abs_G_sq Gamma_L W_eff re_lt re_gt kB T_back_ax T_R_eff omega E mu"
    unfolding eq_T_R W_eff_def
    by (rule magneto_gdoes_iridium_cpass_master(4)[OF hG hGam hW_base hth_gt hth_lt hp hkB hT_back_pos hdT_macro hd1 hell0 hlsd hcov hlim_eff hmelt_back hw])
qed

(* =========================================================================
   LOCALE-KAPSELUNG & KONKRETER INTERPRETER (1:1 ZU SPINMODUL.PY)
   ========================================================================= *)

locale chiral_magneto_cpass_experiment =
  fixes y0 y1 y2 y3 :: real
    and a0_0 a1_0 a2_0 rhs0 :: real
    and a0_1 a1_1 a2_1 rhs1 :: real
    and a0_2 a1_2 a2_2 rhs2 :: real
    and a0_3 a1_3 a2_3 rhs3 :: real
    and c0 c1 c2 eps :: real
    and delta_E I1_lp I2_lp I1_min I2_max :: real
    and T_amb T_center T_melt h_sheath k_eV_K k_solid diff_fac :: real
    and d1 ell_k0 lambda_sd Z_ir Z_sub cov :: real
    and t_hop ed_shift zeeman :: real
    and W_base theta p_gas re_part re_lt re_gt :: real
    and kB omega E mu :: real
  assumes hy: "0 \<le> y0" "0 \<le> y1" "0 \<le> y2" "0 \<le> y3"
    and hm0: "y0 * a0_0 + y1 * a0_1 + y2 * a0_2 + y3 * a0_3 = 0"
    and hm1: "y0 * a1_0 + y1 * a1_1 + y2 * a1_2 + y3 * a1_3 = 0"
    and hm2: "y0 * a2_0 + y1 * a2_1 + y2 * a2_2 + y3 * a2_3 = 0"
    and hnorm: "y0 + y1 + y2 + y3 = 1"
    and hfeas:
      "0 \<le> lp_row_slack a0_0 a1_0 a2_0 rhs0 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_1 a1_1 a2_1 rhs1 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_2 a1_2 a2_2 rhs2 c0 c1 c2 eps"
      "0 \<le> lp_row_slack a0_3 a1_3 a2_3 rhs3 c0 c1 c2 eps"
    and hdE: "0 < delta_E"
    and hI1_min: "0 < I1_min"
    and hI1_ge: "I1_min \<le> I1_lp"
    and hI12_lt: "I1_lp < I2_lp"
    and hI2_le: "I2_lp \<le> I2_max"
    and hT_amb: "0 < T_amb"
    and hT_center_ge: "T_amb \<le> T_center"
    and hh_sh: "0 < h_sheath"
    and hk_conv: "0 < k_eV_K"
    and hTe_hot: "T_center < k_eV_K * (delta_E / ln (I2_max / I1_min))"
    and hd1: "0 < d1"
    and hk_sol: "0 < k_solid"
    and hdiff: "0 \<le> diff_fac"
    and hell0: "0 < ell_k0"
    and hlsd: "0 \<le> lambda_sd"
    and hcov: "0 \<le> cov"
    and hT_melt: "T_center < T_melt"
    and hE_gt: "0 < E"
    and hE_lt: "E < 4 * t_hop"
    and h_nobound: "abs (ed_shift - (1 / 2) * zeeman) < t_hop"
    and hW_base: "0 < W_base"
    and hth_gt: "0 < theta"
    and hth_lt: "theta < pi / 2"
    and hp: "0 \<le> p_gas"
    and hkB: "0 < kB"
    and hw: "0 < omega"
begin

definition eps_star :: real where
  "eps_star = y0 * rhs0 + y1 * rhs1 + y2 * rhs2 + y3 * rhs3"

definition Te_lp :: real where
  "Te_lp = oes_boltzmann_Te delta_E I1_lp I2_lp"

definition q_f :: real where
  "q_f = sheath_heat_flux h_sheath k_eV_K Te_lp T_center"

definition T_front_ax :: real where
  "T_front_ax = axial_T_front T_center q_f d1 k_solid"

definition T_back_ax :: real where
  "T_back_ax = axial_T_back T_amb T_center q_f d1 k_solid diff_fac"

definition dT_limit_eff :: real where
  "dT_limit_eff = min 400 (max 0 (T_melt - T_back_ax))"

definition W_eff :: real where
  "W_eff = magneto_chiral_weight W_base theta p_gas"

definition T_R_eff :: real where
  "T_R_eff = kapitza_T_R T_front_ax T_back_ax d1 ell_k0 lambda_sd Z_ir Z_sub cov dT_limit_eff"

definition H_dot_eff :: real where
  "H_dot_eff = H_dot_up t_hop ed_shift zeeman"

definition Re_SigL_eff :: real where
  "Re_SigL_eff = Re_Sigma_L_1d E t_hop"

definition Gamma_L_eff :: real where
  "Gamma_L_eff = Gamma_L_1d E t_hop"

definition Sig_ph_r_born :: complex where
  "Sig_ph_r_born = kb_sigma_retarded re_part
     (kb_born_sigma_lt re_lt W_eff
        (fermi_dirac (E - omega) mu (kB * T_back_ax))
        (bose_einstein omega (kB * T_R_eff)))
     (kb_born_sigma_gt re_gt W_eff
        (fermi_dirac (E - omega) mu (kB * T_back_ax))
        (bose_einstein omega (kB * T_R_eff)))"

definition abs_G_sq_born :: real where
  "abs_G_sq_born = (cmod (dyson_G_up_r E H_dot_eff Re_SigL_eff Gamma_L_eff Sig_ph_r_born)) ^ 2"

definition J_s_forward :: real where
  "J_s_forward = - cpass_born_J_s abs_G_sq_born Gamma_L_eff W_eff re_lt re_gt kB T_back_ax T_R_eff omega E mu"

definition J_ph_forward :: real where
  "J_ph_forward = - cpass_born_J_ph abs_G_sq_born Gamma_L_eff W_eff re_part re_lt re_gt kB T_back_ax T_R_eff omega E mu"

lemma certified_lp_noise_floor: "eps_star \<le> eps"
  unfolding eps_star_def
  by (rule farkas_4pt_weak_duality[OF hy hm0 hm1 hm2 hnorm hfeas])

lemma certified_oes_Te_bound: "delta_E / ln (I2_max / I1_min) \<le> Te_lp"
  unfolding Te_lp_def
  by (rule oes_boltzmann_Te_lower_bound(1)[OF hdE hI1_min hI1_ge hI12_lt hI2_le])

lemma certified_T_back_pos: "0 < T_back_ax"
  unfolding T_back_ax_def q_f_def
  by (rule axial_sheath_creates_macro_gradient(2)[OF
        hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])

lemma certified_dT_limit_far_below_melt:
  assumes "T_center + 400 \<le> T_melt"
  shows "dT_limit_eff = 400"
proof -
  have hT_back_le_c: "T_back_ax \<le> T_center"
    unfolding T_back_ax_def q_f_def
    by (rule axial_sheath_creates_macro_gradient(3)[OF
          hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])
  have h400: "400 \<le> T_melt - T_back_ax"
    using hT_back_le_c assms by linarith
  have h0: "0 \<le> T_melt - T_back_ax"
    using h400 by linarith
  show ?thesis
    unfolding dT_limit_eff_def using h0 h400 by (simp add: min_def max_def)
qed

lemma certified_kapitza_gradient: "T_back_ax < T_R_eff"
proof -
  have hT_back_le_c: "T_back_ax \<le> T_center"
    unfolding T_back_ax_def q_f_def
    by (rule axial_sheath_creates_macro_gradient(3)[OF
          hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])
  have hdT_macro: "T_back_ax < T_front_ax"
    unfolding T_back_ax_def T_front_ax_def q_f_def
    by (rule axial_sheath_creates_macro_gradient(4)[OF
          hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])
  have h_diff_pos: "0 < T_melt - T_back_ax"
    using hT_back_le_c hT_melt by linarith
  have h_diff_nn: "0 \<le> T_melt - T_back_ax"
    using h_diff_pos by linarith
  have hlim_eff: "0 < dT_limit_eff"
    unfolding dT_limit_eff_def using h_diff_pos by (simp add: min_def max_def, (linarith+)?)
  have hmelt_back: "T_back_ax + dT_limit_eff \<le> T_melt"
    unfolding dT_limit_eff_def using h_diff_nn by (simp add: min_def max_def, (linarith+)?)
  show ?thesis
    unfolding T_R_eff_def
    by (rule kapitza_junction_gradient_and_melt_safety(1)[OF
          hdT_macro hd1 hell0 hlsd hcov hlim_eff hmelt_back])
qed

lemma certified_lattice_melt_safety: "T_R_eff < T_melt"
proof -
  have hT_back_le_c: "T_back_ax \<le> T_center"
    unfolding T_back_ax_def q_f_def
    by (rule axial_sheath_creates_macro_gradient(3)[OF
          hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])
  have hdT_macro: "T_back_ax < T_front_ax"
    unfolding T_back_ax_def T_front_ax_def q_f_def
    by (rule axial_sheath_creates_macro_gradient(4)[OF
          hT_amb hT_center_ge hh_sh hk_conv hTe_hot certified_oes_Te_bound hd1 hk_sol hdiff])
  have h_diff_pos: "0 < T_melt - T_back_ax"
    using hT_back_le_c hT_melt by linarith
  have h_diff_nn: "0 \<le> T_melt - T_back_ax"
    using h_diff_pos by linarith
  have hlim_eff: "0 < dT_limit_eff"
    unfolding dT_limit_eff_def using h_diff_pos by (simp add: min_def max_def, (linarith+)?)
  have hmelt_back: "T_back_ax + dT_limit_eff \<le> T_melt"
    unfolding dT_limit_eff_def using h_diff_nn by (simp add: min_def max_def, (linarith+)?)
  show ?thesis
    unfolding T_R_eff_def
    by (rule kapitza_junction_gradient_and_melt_safety(2)[OF
          hdT_macro hd1 hell0 hlsd hcov hlim_eff hmelt_back])
qed

lemma certified_band_offset_cancel:
  "E - H_dot_eff - Re_SigL_eff = (E - 2 * t_hop) / 2 - ed_shift + (1 / 2) * zeeman"
  unfolding H_dot_eff_def Re_SigL_eff_def
  by (rule tight_binding_offset_cancel(1))

lemma certified_in_band_Gamma_L_pos: "0 < Gamma_L_eff"
  unfolding Gamma_L_eff_def
  by (rule tight_binding_Gamma_L_1d_pos[OF hE_gt hE_lt])

lemma certified_born_abs_G_sq_pos: "0 < abs_G_sq_born"
proof -
  have hW_pos: "0 < W_eff"
    unfolding W_eff_def
    by (rule magneto_vortex_weight_positive[OF hW_base hth_gt hth_lt hp])
  have hTR_pos: "0 < T_R_eff"
    using certified_T_back_pos certified_kapitza_gradient by linarith
  have hkTR_pos: "0 < kB * T_R_eff"
    by (rule mult_pos_pos[OF hkB hTR_pos])
  show ?thesis
    unfolding abs_G_sq_born_def H_dot_eff_def Re_SigL_eff_def Gamma_L_eff_def Sig_ph_r_born_def
    by (rule cpass_dyson_in_band_abs_G_sq_positive[OF hE_gt hE_lt hW_pos hw hkTR_pos])
qed

lemma certified_spin_phonon_conservation: "J_ph_forward = J_s_forward"
  unfolding J_ph_forward_def J_s_forward_def cpass_born_J_ph_def cpass_born_J_s_def
            Let_def kadanoff_baym_spin_phonon_conservation ..

lemma certified_positive_cpass_current: "0 < J_s_forward"
proof -
  have hW_pos: "0 < W_eff"
    unfolding W_eff_def
    by (rule magneto_vortex_weight_positive[OF hW_base hth_gt hth_lt hp])
  show ?thesis
    unfolding J_s_forward_def cpass_born_J_s_def
    by (rule cpass_forward_spin_current_positive[OF
          certified_born_abs_G_sq_pos certified_in_band_Gamma_L_pos
          hW_pos hkB certified_T_back_pos certified_kapitza_gradient hw])
qed

definition Sig_ph_r_full :: "real \<Rightarrow> complex" where
  "Sig_ph_r_full E_probe =
     kb_sigma_ph_born_guarded E_probe t_hop re_part re_lt re_gt W_eff
       omega mu (kB * T_back_ax) (kB * T_R_eff)"

definition abs_G_sq_full :: "real \<Rightarrow> real" where
  "abs_G_sq_full E_probe =
     (cmod (dyson_G_up_r E_probe H_dot_eff
              (Re_Sigma_L_1d_full E_probe t_hop)
              (Gamma_L_1d_full E_probe t_hop)
              (Sig_ph_r_full E_probe))) ^ 2"

lemma certified_t_hop_pos: "0 < t_hop"
  using hE_gt hE_lt by linarith

lemma certified_full_axis_matches_born_in_band:
  "abs_G_sq_full E = abs_G_sq_born"
proof -
  have h_in: "in_open_band_1d E t_hop"
    unfolding in_open_band_1d_def using hE_gt hE_lt by simp
  have hW_pos: "0 < W_eff"
    unfolding W_eff_def
    by (rule magneto_vortex_weight_positive[OF hW_base hth_gt hth_lt hp])
  have hTR_pos: "0 < T_R_eff"
    using certified_T_back_pos certified_kapitza_gradient by linarith
  have hkTR_pos: "0 < kB * T_R_eff"
    by (rule mult_pos_pos[OF hkB hTR_pos])
  have h_cond: "in_open_band_1d E t_hop \<and> 0 < W_eff \<and> 0 < omega \<and> 0 < kB * T_R_eff"
    using h_in hW_pos hw hkTR_pos by simp
  have h_sig_eq: "Sig_ph_r_full E = Sig_ph_r_born"
    unfolding Sig_ph_r_full_def Sig_ph_r_born_def kb_sigma_ph_born_guarded_def
    by (rule if_P[OF h_cond])
  have h_re_eq: "Re_Sigma_L_1d_full E t_hop = Re_SigL_eff"
    unfolding Re_SigL_eff_def by (rule Re_Sigma_L_1d_full_in_band[OF hE_gt hE_lt])
  have h_gam_eq: "Gamma_L_1d_full E t_hop = Gamma_L_eff"
    unfolding Gamma_L_eff_def by (rule Gamma_L_1d_full_in_band[OF hE_gt hE_lt])
  show ?thesis
    unfolding abs_G_sq_full_def abs_G_sq_born_def h_sig_eq h_re_eq h_gam_eq ..
qed

lemma certified_full_axis_abs_G_sq_pos:
  fixes E_probe :: real
  shows "0 < abs_G_sq_full E_probe"
  unfolding abs_G_sq_full_def H_dot_eff_def Sig_ph_r_full_def
  by (rule cpass_dyson_full_axis_abs_G_sq_positive[OF certified_t_hop_pos h_nobound])

lemma certified_out_of_band_guard_and_ceiling:
  fixes E_probe :: real
  assumes h_out: "\<not> in_open_band_1d E_probe t_hop"
  shows "Sig_ph_r_full E_probe = 0"
    and "abs_G_sq_full E_probe \<le> 1 / (t_hop - abs (ed_shift - (1 / 2) * zeeman)) ^ 2"
proof -
  show "Sig_ph_r_full E_probe = 0"
    unfolding Sig_ph_r_full_def
    by (rule cpass_dyson_out_of_band_bounded(1)[OF certified_t_hop_pos h_out h_nobound])
  show "abs_G_sq_full E_probe \<le> 1 / (t_hop - abs (ed_shift - (1 / 2) * zeeman)) ^ 2"
    unfolding abs_G_sq_full_def H_dot_eff_def Sig_ph_r_full_def
    by (rule cpass_dyson_out_of_band_bounded(4)[OF certified_t_hop_pos h_out h_nobound])
qed

definition J_s_kms_eq :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "J_s_kms_eq abs_G_sq_eq Gamma_L_eq E_probe =
     - cpass_born_J_s abs_G_sq_eq Gamma_L_eq W_eff re_lt re_gt
         kB T_back_ax T_back_ax omega E_probe mu"

definition J_ph_kms_eq :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "J_ph_kms_eq abs_G_sq_eq Gamma_L_eq E_probe =
     - cpass_born_J_ph abs_G_sq_eq Gamma_L_eq W_eff re_part re_lt re_gt
         kB T_back_ax T_back_ax omega E_probe mu"

lemma certified_kms_equilibrium_zero:
  fixes abs_G_sq_eq Gamma_L_eq E_probe :: real
  shows "J_s_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
    and "J_ph_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
proof -
  have h_js:
    "cpass_born_J_s abs_G_sq_eq Gamma_L_eq W_eff re_lt re_gt
       kB T_back_ax T_back_ax omega E_probe mu = 0"
    by (rule cpass_born_kms_equilibrium(1)[OF hkB certified_T_back_pos hw])
  have h_jph:
    "cpass_born_J_ph abs_G_sq_eq Gamma_L_eq W_eff re_part re_lt re_gt
       kB T_back_ax T_back_ax omega E_probe mu = 0"
    by (rule cpass_born_kms_equilibrium(2)[OF hkB certified_T_back_pos hw])
  show "J_s_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
    unfolding J_s_kms_eq_def h_js by simp
  show "J_ph_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
    unfolding J_ph_kms_eq_def h_jph by simp
qed

end

lemma kobalt_iridium_oes_sheath_hot:
  "(350 :: real) < 11604 * ((3 / 2) / ln ((17 / 2) / 2))"
proof -
  have h_pos: "(0 :: real) < 17 / 4" by simp
  have h_gt1: "(1 :: real) < 17 / 4" by simp
  have h_ln_pos: "0 < ln (17 / 4 :: real)"
    using h_pos h_gt1 by simp
  have h_ln_ub: "ln (17 / 4 :: real) \<le> 17 / 4 - 1"
    by (rule ln_le_minus_one[OF h_pos])
  have h_te_lb: "(6 / 13 :: real) \<le> (3 / 2) / ln (17 / 4 :: real)"
    using h_ln_pos h_ln_ub by (simp add: field_simps, (linarith+)?)
  have h_scale: "(11604 :: real) * (6 / 13) \<le> 11604 * ((3 / 2) / ln (17 / 4 :: real))"
    by (rule mult_left_mono[OF h_te_lb], simp)
  have h_350: "(350 :: real) < 11604 * (6 / 13)" by simp
  have h_main: "(350 :: real) < 11604 * ((3 / 2) / ln (17 / 4 :: real))"
    by (rule less_le_trans[OF h_350 h_scale])
  thus ?thesis by simp
qed

lemma tilt_45deg_bounds:
  shows "(0 :: real) < pi / 4"
    and "pi / 4 < pi / 2"
  using pi_gt_zero by (simp_all add: field_simps, (linarith+)?)

interpretation kobalt_iridium_puls: chiral_magneto_cpass_experiment
  where y0 = "7 / 64" and y1 = "175 / 352" and y2 = "25 / 64" and y3 = "1 / 352"
    and a0_0 = "- 1" and a1_0 = "0" and a2_0 = "0" and rhs0 = "- 593 / 50"
    and a0_1 = "1" and a1_1 = "3 / 2" and a2_1 = "9 / 4" and rhs1 = "53 / 4"
    and a0_2 = "- 1" and a1_2 = "- 2" and a2_2 = "- 4" and rhs2 = "- 66713 / 5000"
    and a0_3 = "1" and a1_3 = "25 / 2" and a2_3 = "625 / 4" and rhs3 = "1589 / 100"
    and c0 = "153387 / 12800" and c1 = "16497 / 20000"
    and c2 = "- 1671 / 40000" and eps = "1579 / 12800"
    and delta_E = "3 / 2" and I1_lp = "12 / 5" and I2_lp = "8"
    and I1_min = "2" and I2_max = "17 / 2"
    and T_amb = "6463 / 20" and T_center = "350" and T_melt = "35363 / 20"
    and h_sheath = "120" and k_eV_K = "11604" and k_solid = "80" and diff_fac = "1 / 2"
    and d1 = "1 / 10" and ell_k0 = "50 / 1000000000" and lambda_sd = "38 / 1000000000"
    and Z_ir = "22560 * 4650" and Z_sub = "8900 * 4720" and cov = "1 / 2"
    and t_hop = "23023 / 25" and ed_shift = "- 135" and zeeman = "7 / 80"
    and W_base = "5" and theta = "pi / 4" and p_gas = "2"
    and re_part = "0" and re_lt = "0" and re_gt = "0"
    and kB = "86173 / 1000000" and omega = "181 / 5" and E = "20" and mu = "15"
  by (unfold_locales,
      simp_all add: lp_row_slack_def
                    kobalt_iridium_oes_sheath_hot[simplified]
                    tilt_45deg_bounds)

corollary kobalt_iridium_puls_zertifikat:
  shows "kobalt_iridium_puls.eps_star = 1579 / 12800"
    and "kobalt_iridium_puls.dT_limit_eff = 400"
    and "kobalt_iridium_puls.Re_SigL_eff = - 22773 / 25"
    and "0 < kobalt_iridium_puls.Gamma_L_eff"
    and "0 < kobalt_iridium_puls.abs_G_sq_born"
    and "\<And>E_probe. 0 < kobalt_iridium_puls.abs_G_sq_full E_probe"
    and "kobalt_iridium_puls.Sig_ph_r_full 0 = 0"
    and "kobalt_iridium_puls.Sig_ph_r_full (- 20) = 0"
    and "kobalt_iridium_puls.Sig_ph_r_full (- 724 / 5) = 0"
    and "kobalt_iridium_puls.abs_G_sq_full (- 724 / 5) \<le> (800 / 628701) ^ 2"
    and "kobalt_iridium_puls.T_back_ax < kobalt_iridium_puls.T_R_eff"
    and "kobalt_iridium_puls.T_R_eff < 35363 / 20"
    and "kobalt_iridium_puls.J_ph_forward = kobalt_iridium_puls.J_s_forward"
    and "0 < kobalt_iridium_puls.J_s_forward"
    and "\<And>abs_G_sq_eq Gamma_L_eq E_probe.
           kobalt_iridium_puls.J_s_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
    and "\<And>abs_G_sq_eq Gamma_L_eq E_probe.
           kobalt_iridium_puls.J_ph_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
proof -
  show "kobalt_iridium_puls.eps_star = 1579 / 12800"
    unfolding kobalt_iridium_puls.eps_star_def by simp
  have h_far: "(350 :: real) + 400 \<le> 35363 / 20" by simp
  show "kobalt_iridium_puls.dT_limit_eff = 400"
    by (rule kobalt_iridium_puls.certified_dT_limit_far_below_melt[OF h_far])
  show "kobalt_iridium_puls.Re_SigL_eff = - 22773 / 25"
    by (simp add: kobalt_iridium_puls.Re_SigL_eff_def Re_Sigma_L_1d_def)
  show "0 < kobalt_iridium_puls.Gamma_L_eff"
    by (rule kobalt_iridium_puls.certified_in_band_Gamma_L_pos)
  show "0 < kobalt_iridium_puls.abs_G_sq_born"
    by (rule kobalt_iridium_puls.certified_born_abs_G_sq_pos)
  show "\<And>E_probe. 0 < kobalt_iridium_puls.abs_G_sq_full E_probe"
    by (rule kobalt_iridium_puls.certified_full_axis_abs_G_sq_pos)

  have h_out_0: "\<not> in_open_band_1d 0 (23023 / 25)"
    unfolding in_open_band_1d_def by simp
  have h_out_m20: "\<not> in_open_band_1d (- 20) (23023 / 25)"
    unfolding in_open_band_1d_def by simp
  have h_out_m144: "\<not> in_open_band_1d (- 724 / 5) (23023 / 25)"
    unfolding in_open_band_1d_def by simp

  show "kobalt_iridium_puls.Sig_ph_r_full 0 = 0"
    by (rule kobalt_iridium_puls.certified_out_of_band_guard_and_ceiling(1)[OF h_out_0])
  show "kobalt_iridium_puls.Sig_ph_r_full (- 20) = 0"
    by (rule kobalt_iridium_puls.certified_out_of_band_guard_and_ceiling(1)[OF h_out_m20])
  show "kobalt_iridium_puls.Sig_ph_r_full (- 724 / 5) = 0"
    by (rule kobalt_iridium_puls.certified_out_of_band_guard_and_ceiling(1)[OF h_out_m144])

  have "kobalt_iridium_puls.abs_G_sq_full (- 724 / 5)
        \<le> 1 / ((23023 / 25 :: real) - abs ((- 135) - (1 / 2) * (7 / 80))) ^ 2"
    by (rule kobalt_iridium_puls.certified_out_of_band_guard_and_ceiling(2)[OF h_out_m144])
  also have "... = (800 / 628701) ^ 2"
    by (simp add: power_divide)
  finally show "kobalt_iridium_puls.abs_G_sq_full (- 724 / 5) \<le> (800 / 628701) ^ 2" .

  show "kobalt_iridium_puls.T_back_ax < kobalt_iridium_puls.T_R_eff"
    by (rule kobalt_iridium_puls.certified_kapitza_gradient)
  show "kobalt_iridium_puls.T_R_eff < 35363 / 20"
    by (rule kobalt_iridium_puls.certified_lattice_melt_safety)
  show "kobalt_iridium_puls.J_ph_forward = kobalt_iridium_puls.J_s_forward"
    by (rule kobalt_iridium_puls.certified_spin_phonon_conservation)
  show "0 < kobalt_iridium_puls.J_s_forward"
    by (rule kobalt_iridium_puls.certified_positive_cpass_current)
  show "\<And>abs_G_sq_eq Gamma_L_eq E_probe.
          kobalt_iridium_puls.J_s_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
    by (rule kobalt_iridium_puls.certified_kms_equilibrium_zero(1))
  show "\<And>abs_G_sq_eq Gamma_L_eq E_probe.
          kobalt_iridium_puls.J_ph_kms_eq abs_G_sq_eq Gamma_L_eq E_probe = 0"
    by (rule kobalt_iridium_puls.certified_kms_equilibrium_zero(2))
qed

value "(7 / 64) * (- 593 / 50) + (175 / 352) * (53 / 4)
     + (25 / 64) * (- 66713 / 5000) + (1 / 352) * (1589 / 100 :: real)"

end
