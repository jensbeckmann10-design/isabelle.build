theory Drehimpuls_Quantenport_Bridge
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Chiral_Magneto_Suite.Spintronic_Sammeltheorie
begin

(* =========================================================================
   FORMALE EINHEITEN- & QUANTENRATEN-BRUECKE (SPINMODUL <-> SPINTRONIC <-> PLANCK)
   Beweist fuer den Uebergang I_s -> J_L [J/m^2 = N/m] -> j_spin [A/m^2]:
   1. Explizite Quantenraten-Kette mit hbar im Phasenraum UND hbar pro Spin-Flip
   2. Kurzform aus Spinmodul.py / Spintronic.py (gekuerztes hbar in J_L)
   3. Direkte Landauer-Quantenleitwert-Identitaet ueber G_0 = 2 * e^2 / h (Planck.py)
   4. Schutz-Invariante gegen fehlerhafte doppelte 1/hbar-Skalierung
   ========================================================================= *)

definition planck_h_from_hbar :: "real \<Rightarrow> real" where
  "planck_h_from_hbar hbar = 2 * pi * hbar"

definition landauer_G0 :: "real \<Rightarrow> real \<Rightarrow> real" where
  "landauer_G0 e_ch hbar = (2 * (e_ch ^ 2)) / planck_h_from_hbar hbar"

definition spin_flip_rate_N_dot :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "spin_flip_rate_N_dot I_V e_ch hbar = (e_ch * I_V) / planck_h_from_hbar hbar"

definition spin_quantum_flux_n_dot :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "spin_quantum_flux_n_dot I_V e_ch hbar A_chan =
     (spin_flip_rate_N_dot I_V e_ch hbar) / A_chan"

definition drehimpuls_stromdichte_explizit :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "drehimpuls_stromdichte_explizit I_V e_ch hbar A_chan =
     hbar * (spin_quantum_flux_n_dot I_V e_ch hbar A_chan)"

definition ishe_stromdichte_explizit :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "ishe_stromdichte_explizit I_V e_ch hbar A_chan =
     e_ch * (spin_quantum_flux_n_dot I_V e_ch hbar A_chan)"

definition i_s_kanal_drehmoment_py :: "real \<Rightarrow> real \<Rightarrow> real" where
  "i_s_kanal_drehmoment_py I_V e_ch = (I_V / (2 * pi)) * e_ch"

definition drehimpuls_stromdichte_py :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "drehimpuls_stromdichte_py I_V e_ch A_chan =
     (i_s_kanal_drehmoment_py I_V e_ch) / A_chan"

definition ishe_stromdichte_py :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "ishe_stromdichte_py I_V e_ch hbar A_chan =
     ((drehimpuls_stromdichte_py I_V e_ch A_chan) / hbar) * e_ch"

definition ishe_stromdichte_landauer_G0 :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "ishe_stromdichte_landauer_G0 I_V e_ch hbar A_chan =
     ((landauer_G0 e_ch hbar) / 2) * (I_V / A_chan)"

theorem cpass_drehimpuls_landauer_port_isomorphism:
  fixes I_V e_ch hbar A_chan :: real
  assumes hhbar: "0 < hbar"
    and he: "0 < e_ch"
    and hA: "0 < A_chan"
  shows "drehimpuls_stromdichte_explizit I_V e_ch hbar A_chan
         = drehimpuls_stromdichte_py I_V e_ch A_chan"
    and "ishe_stromdichte_explizit I_V e_ch hbar A_chan
         = ishe_stromdichte_py I_V e_ch hbar A_chan"
    and "ishe_stromdichte_py I_V e_ch hbar A_chan
         = ishe_stromdichte_landauer_G0 I_V e_ch hbar A_chan"
    and "0 < I_V \<longrightarrow>
         (ishe_stromdichte_py I_V e_ch hbar A_chan)
         / (drehimpuls_stromdichte_py I_V e_ch A_chan) = e_ch / hbar"
    and "(0 < I_V \<and> hbar \<noteq> 1) \<longrightarrow>
         (((drehimpuls_stromdichte_py I_V e_ch A_chan) / hbar) / hbar) * e_ch
         \<noteq> ishe_stromdichte_explizit I_V e_ch hbar A_chan"
proof -
  have hpi_neq: "pi \<noteq> (0 :: real)"
    using pi_gt_zero by linarith
  have hhbar_neq: "hbar \<noteq> 0"
    using hhbar by linarith
  have he_neq: "e_ch \<noteq> 0"
    using he by linarith
  have hA_neq: "A_chan \<noteq> 0"
    using hA by linarith

  show "drehimpuls_stromdichte_explizit I_V e_ch hbar A_chan
        = drehimpuls_stromdichte_py I_V e_ch A_chan"
    unfolding drehimpuls_stromdichte_explizit_def drehimpuls_stromdichte_py_def
              spin_quantum_flux_n_dot_def spin_flip_rate_N_dot_def
              i_s_kanal_drehmoment_py_def planck_h_from_hbar_def
    using hpi_neq hhbar_neq hA_neq
    by (simp add: field_simps)

  show eq_ishe:
    "ishe_stromdichte_explizit I_V e_ch hbar A_chan
     = ishe_stromdichte_py I_V e_ch hbar A_chan"
    unfolding ishe_stromdichte_explizit_def ishe_stromdichte_py_def
              drehimpuls_stromdichte_py_def i_s_kanal_drehmoment_py_def
              spin_quantum_flux_n_dot_def spin_flip_rate_N_dot_def
              planck_h_from_hbar_def
    using hpi_neq hhbar_neq hA_neq
    by (simp add: field_simps)

  show "ishe_stromdichte_py I_V e_ch hbar A_chan
        = ishe_stromdichte_landauer_G0 I_V e_ch hbar A_chan"
    unfolding ishe_stromdichte_py_def ishe_stromdichte_landauer_G0_def
              drehimpuls_stromdichte_py_def i_s_kanal_drehmoment_py_def
              landauer_G0_def planck_h_from_hbar_def power2_eq_square
    using hpi_neq hhbar_neq hA_neq
    by (simp add: field_simps)

  show "0 < I_V \<longrightarrow>
        (ishe_stromdichte_py I_V e_ch hbar A_chan)
        / (drehimpuls_stromdichte_py I_V e_ch A_chan) = e_ch / hbar"
  proof
    assume hIV: "0 < I_V"
    have h2pi_pos: "0 < 2 * pi"
      using pi_gt_zero by linarith
    have h1: "0 < I_V / (2 * pi)"
      by (rule divide_pos_pos[OF hIV h2pi_pos])
    have h2: "0 < i_s_kanal_drehmoment_py I_V e_ch"
      unfolding i_s_kanal_drehmoment_py_def by (rule mult_pos_pos[OF h1 he])
    have hJL_pos: "0 < drehimpuls_stromdichte_py I_V e_ch A_chan"
      unfolding drehimpuls_stromdichte_py_def by (rule divide_pos_pos[OF h2 hA])
    have hJL_neq: "drehimpuls_stromdichte_py I_V e_ch A_chan \<noteq> 0"
      using hJL_pos by linarith
    show "(ishe_stromdichte_py I_V e_ch hbar A_chan)
          / (drehimpuls_stromdichte_py I_V e_ch A_chan) = e_ch / hbar"
      unfolding ishe_stromdichte_py_def
      using hJL_neq hhbar_neq
      by (simp add: field_simps)
  qed

  show "(0 < I_V \<and> hbar \<noteq> 1) \<longrightarrow>
        (((drehimpuls_stromdichte_py I_V e_ch A_chan) / hbar) / hbar) * e_ch
        \<noteq> ishe_stromdichte_explizit I_V e_ch hbar A_chan"
  proof
    assume h_cond: "0 < I_V \<and> hbar \<noteq> 1"
    have hIV: "0 < I_V" using h_cond by simp
    have hhb_not1: "hbar \<noteq> 1" using h_cond by simp
    let ?J = "drehimpuls_stromdichte_py I_V e_ch A_chan"
    let ?X = "?J / hbar"
    have h2pi_pos: "0 < 2 * pi" using pi_gt_zero by linarith
    have h1: "0 < I_V / (2 * pi)" by (rule divide_pos_pos[OF hIV h2pi_pos])
    have h2: "0 < i_s_kanal_drehmoment_py I_V e_ch"
      unfolding i_s_kanal_drehmoment_py_def by (rule mult_pos_pos[OF h1 he])
    have hJ_pos: "0 < ?J"
      unfolding drehimpuls_stromdichte_py_def by (rule divide_pos_pos[OF h2 hA])
    have hJ_neq: "?J \<noteq> 0" using hJ_pos by linarith

    show "(?X / hbar) * e_ch \<noteq> ishe_stromdichte_explizit I_V e_ch hbar A_chan"
    proof
      assume heq: "(?X / hbar) * e_ch = ishe_stromdichte_explizit I_V e_ch hbar A_chan"
      have heq2: "(?X / hbar) * e_ch = ?X * e_ch"
        using heq unfolding eq_ishe ishe_stromdichte_py_def .
      have s1: "?X / hbar = ?X"
        using heq2 he_neq by simp
      have s2: "(?X / hbar) * hbar = ?X * hbar"
        unfolding s1 ..
      have lhs_c: "(?X / hbar) * hbar = ?X"
      proof -
        have "(?X / hbar) * hbar = (?X * hbar) / hbar"
          by (rule times_divide_eq_left)
        also have "... = ?X"
          by (rule nonzero_mult_div_cancel_right[OF hhbar_neq])
        finally show ?thesis .
      qed

      have "?X = ?X * hbar"
        using s2 unfolding lhs_c .
      also have "... = (?J * hbar) / hbar"
        by (rule times_divide_eq_left)
      also have "... = ?J"
        by (rule nonzero_mult_div_cancel_right[OF hhbar_neq])
      finally have eq_J: "?X = ?J" .

      have step_jh: "(?J / hbar) * hbar = ?J * hbar"
        unfolding eq_J ..
      have "?J * hbar = (?J / hbar) * hbar"
        by (rule step_jh[symmetric])
      also have "... = (?J * hbar) / hbar"
        by (rule times_divide_eq_left)
      also have "... = ?J"
        by (rule nonzero_mult_div_cancel_right[OF hhbar_neq])
      finally have eq_Jh: "?J * hbar = ?J" .

      have "hbar = (hbar * ?J) / ?J"
        by (rule nonzero_mult_div_cancel_right[OF hJ_neq, symmetric])
      also have "... = (?J * hbar) / ?J"
        unfolding mult.commute[of hbar ?J] ..
      also have "... = ?J / ?J"
        unfolding eq_Jh ..
      also have "... = 1"
        by (rule divide_self[OF hJ_neq])
      finally have h1: "hbar = 1" .

      show False
        by (rule notE[OF hhb_not1 h1])
    qed
  qed
qed

end
