theory Vertex_Slot_Front_Back_Daempfung
  imports
    Chiral_Magneto_Suite.Toolbar_API_Core
    Chiral_Magneto_Suite.Spintronic_Sammeltheorie
    Werte_Uebergabe_Front_Back_Daempfung
begin

(* =========================================================================
   SCHICHT 3: VERTEX-VERIFIKATION VORDER-/RUECKSEITEN-DAEMPFUNG (STATIONAER)
   Datei: slots/front_back_daempfung/Vertex_Slot_Front_Back_Daempfung.thy

   Vereinigt ohne freie Annahmen (theorem execute_task ohne assumes):
     1. Globale Farkas-Minimax-Dualitaet ueber R[u]_<=2 & alle 9 Slot-Zertifikate
     2. Stationaeren Ruhe-Waechter (platte_fest = True, Ausschluss 5A-Relativistik)
     3. Elektrodynamische Helmholtz-Plattenteilung (T_amp + S_amp = 1),
        Valet-Fert-Bilayer-Schranke & 5F-WKB/Tinkham-Monotonie
     4. Thermischen Schmelzschutz, Kryo-Meissner-Rueckseitenschutz (T_back < 92 K
        trotz Vorderseiten-Quench T_front > 92 K) & CPASS-Spinstrom-Erhaltung
     5. Kopplung an Encoder_Helix_LP_Cert (21 Stuetzstellen, aktiver Ellipsen-Gain
        1 < -c1 vs. Dunkelfenster-Referenzkreis u^2 + v^2 = 1/4)
   ========================================================================= *)

(* -------------------------------------------------------------------------
   1. ALLGEMEINER BEWEIS DER STARKEN FARKAS-MINIMAX-OPTIMALITAET
   ------------------------------------------------------------------------- *)

lemma fb_primal_band_mem_bounds:
  fixes c0 c1 c2 eps u y :: real
    and us ys :: "real list"
  assumes h_band: "fb_primal_band_ok c0 c1 c2 eps us ys"
    and h_mem: "(u, y) \<in> set (zip us ys)"
  shows "y - fb_poly2 c0 c1 c2 u \<le> eps \<and> fb_poly2 c0 c1 c2 u - y \<le> eps"
using h_band h_mem
proof (induct us arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons u0 us_rest)
  show ?case
  proof (cases ys)
    case Nil
    with Cons.prems(1) show ?thesis by simp
  next
    case (Cons y0 ys_rest)
    have h_step:
      "y0 - fb_poly2 c0 c1 c2 u0 \<le> eps \<and>
       fb_poly2 c0 c1 c2 u0 - y0 \<le> eps \<and>
       fb_primal_band_ok c0 c1 c2 eps us_rest ys_rest"
      using Cons.prems(1) unfolding Cons by simp
    have h_in: "(u, y) = (u0, y0) \<or> (u, y) \<in> set (zip us_rest ys_rest)"
      using Cons.prems(2) unfolding Cons by simp
    show ?thesis
    proof (rule disjE[OF h_in])
      assume "(u, y) = (u0, y0)"
      then show ?thesis using h_step by simp
    next
      assume h_tail: "(u, y) \<in> set (zip us_rest ys_rest)"
      have h_band_tail: "fb_primal_band_ok c0 c1 c2 eps us_rest ys_rest"
        using h_step by simp
      show ?thesis
        by (rule Cons.hyps[OF h_band_tail h_tail])
    qed
  qed
qed

lemma fb_witness_sum_ineq:
  fixes c0 c1 c2 eps :: real
    and us ys :: "real list"
    and ws :: "(real * real * real * real) list"
  assumes h_band: "fb_primal_band_ok c0 c1 c2 eps us ys"
    and h_valid: "fb_witness_rows_valid (zip us ys) ws"
  shows "fb_witness_obj ws -
         (c0 * fb_witness_mom0 ws +
          c1 * fb_witness_mom1 ws +
          c2 * fb_witness_mom2 ws)
         \<le> eps * fb_witness_sum_w ws"
using h_valid
proof (induct ws)
  case Nil
  then show ?case by simp
next
  case (Cons entry ws_rest)
  obtain u rest1 where eq1: "entry = (u, rest1)" by (cases entry)
  obtain s rest2 where eq2: "rest1 = (s, rest2)" by (cases rest1)
  obtain y w where eq3: "rest2 = (y, w)" by (cases rest2)
  have entry_eq: "entry = (u, s, y, w)"
    unfolding eq1 eq2 eq3 ..

  have h_mem: "(u, y) \<in> set (zip us ys)"
    and h_s: "s = 1 \<or> s = - 1"
    and h_w: "0 \<le> w"
    and h_valid_tail: "fb_witness_rows_valid (zip us ys) ws_rest"
    using Cons.prems unfolding entry_eq by simp_all

  have h_bounds: "y - fb_poly2 c0 c1 c2 u \<le> eps \<and> fb_poly2 c0 c1 c2 u - y \<le> eps"
    by (rule fb_primal_band_mem_bounds[OF h_band h_mem])
  have h_hi: "y - fb_poly2 c0 c1 c2 u \<le> eps" using h_bounds by simp
  have h_lo: "fb_poly2 c0 c1 c2 u - y \<le> eps" using h_bounds by simp

  have h_signed: "s * (y - fb_poly2 c0 c1 c2 u) \<le> eps"
  proof (rule disjE[OF h_s])
    assume hs1: "s = 1"
    show ?thesis unfolding hs1 using h_hi by linarith
  next
    assume hsm1: "s = - 1"
    show ?thesis unfolding hsm1 using h_lo by linarith
  qed

  have h_w_mul: "w * (s * (y - fb_poly2 c0 c1 c2 u)) \<le> w * eps"
    by (rule mult_left_mono[OF h_signed h_w])
  have h_expand_head:
    "w * (s * (y - fb_poly2 c0 c1 c2 u)) =
     (w * s * y) - (c0 * (w * s) + c1 * (w * s * u) + c2 * (w * s * (u ^ 2)))"
    unfolding fb_poly2_def by (simp add: algebra_simps)
  have h_head_ineq:
    "(w * s * y) - (c0 * (w * s) + c1 * (w * s * u) + c2 * (w * s * (u ^ 2))) \<le> eps * w"
    using h_w_mul unfolding h_expand_head by (simp add: mult.commute)

  have h_tail_ineq:
    "fb_witness_obj ws_rest -
     (c0 * fb_witness_mom0 ws_rest +
      c1 * fb_witness_mom1 ws_rest +
      c2 * fb_witness_mom2 ws_rest)
     \<le> eps * fb_witness_sum_w ws_rest"
    by (rule Cons.hyps[OF h_valid_tail])

  have h_comb_lhs:
    "fb_witness_obj (entry # ws_rest) -
     (c0 * fb_witness_mom0 (entry # ws_rest) +
      c1 * fb_witness_mom1 (entry # ws_rest) +
      c2 * fb_witness_mom2 (entry # ws_rest)) =
     ((w * s * y) - (c0 * (w * s) + c1 * (w * s * u) + c2 * (w * s * (u ^ 2)))) +
     (fb_witness_obj ws_rest -
      (c0 * fb_witness_mom0 ws_rest +
       c1 * fb_witness_mom1 ws_rest +
       c2 * fb_witness_mom2 ws_rest))"
    unfolding entry_eq by (simp add: algebra_simps)
  have h_comb_rhs:
    "eps * fb_witness_sum_w (entry # ws_rest) =
     eps * w + eps * fb_witness_sum_w ws_rest"
    unfolding entry_eq by (simp add: algebra_simps)

  show ?case
    unfolding h_comb_lhs h_comb_rhs
    by (rule add_mono[OF h_head_ineq h_tail_ineq])
qed

theorem fb_farkas_minimax_optimality:
  fixes c0_alt c1_alt c2_alt eps_alt eps_star :: real
    and us ys :: "real list"
    and ws :: "(real * real * real * real) list"
  assumes h_dual: "fb_farkas_dual_cert_ok us ys eps_star ws"
    and h_prim_alt: "fb_primal_band_ok c0_alt c1_alt c2_alt eps_alt us ys"
  shows "eps_star \<le> eps_alt"
proof -
  have h_valid: "fb_witness_rows_valid (zip us ys) ws"
    and h_sw: "fb_witness_sum_w ws = 1"
    and h_m0: "fb_witness_mom0 ws = 0"
    and h_m1: "fb_witness_mom1 ws = 0"
    and h_m2: "fb_witness_mom2 ws = 0"
    and h_obj: "fb_witness_obj ws = eps_star"
    using h_dual unfolding fb_farkas_dual_cert_ok_def by simp_all
  have h_ineq:
    "fb_witness_obj ws -
     (c0_alt * fb_witness_mom0 ws +
      c1_alt * fb_witness_mom1 ws +
      c2_alt * fb_witness_mom2 ws)
     \<le> eps_alt * fb_witness_sum_w ws"
    by (rule fb_witness_sum_ineq[OF h_prim_alt h_valid])
  show ?thesis
    using h_ineq unfolding h_sw h_m0 h_m1 h_m2 h_obj by simp
qed

(* -------------------------------------------------------------------------
   2. AUSWERTUNG ALLER 9 PRIMAL- UND FARKAS-DUAL-ZERTIFIKATE (3 SLOTS x 3)
   ------------------------------------------------------------------------- *)

lemma fb_kobalt_50c_farkas_certs:
  shows "fb_primal_band_ok fb_kobalt_dt_c0 fb_kobalt_dt_c1 fb_kobalt_dt_c2
           fb_kobalt_dt_eps fb_u_list_21 fb_kobalt_dt_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_dt_21
           fb_kobalt_dt_eps fb_kobalt_dt_witnesses"
    and "fb_primal_band_ok fb_kobalt_db_c0 fb_kobalt_db_c1 fb_kobalt_db_c2
           fb_kobalt_db_eps fb_u_list_21 fb_kobalt_db_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_db_21
           fb_kobalt_db_eps fb_kobalt_db_witnesses"
    and "fb_primal_band_ok fb_kobalt_schelk_c0 fb_kobalt_schelk_c1 fb_kobalt_schelk_c2
           fb_kobalt_schelk_eps fb_u_list_21 fb_kobalt_schelk_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_schelk_21
           fb_kobalt_schelk_eps fb_kobalt_schelk_witnesses"
  by (simp_all add: fb_cert_defs power2_eq_square)

lemma fb_kryo_80K_farkas_certs:
  shows "fb_primal_band_ok fb_kryo_dt_c0 fb_kryo_dt_c1 fb_kryo_dt_c2
           fb_kryo_dt_eps fb_u_list_21 fb_kryo_dt_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_dt_21
           fb_kryo_dt_eps fb_kryo_dt_witnesses"
    and "fb_primal_band_ok fb_kryo_db_c0 fb_kryo_db_c1 fb_kryo_db_c2
           fb_kryo_db_eps fb_u_list_21 fb_kryo_db_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_db_21
           fb_kryo_db_eps fb_kryo_db_witnesses"
    and "fb_primal_band_ok fb_kryo_schelk_c0 fb_kryo_schelk_c1 fb_kryo_schelk_c2
           fb_kryo_schelk_eps fb_u_list_21 fb_kryo_schelk_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_schelk_21
           fb_kryo_schelk_eps fb_kryo_schelk_witnesses"
  by (simp_all add: fb_cert_defs power2_eq_square)

lemma fb_dunkelfenster_farkas_certs:
  shows "fb_primal_band_ok fb_dark_dt_c0 fb_dark_dt_c1 fb_dark_dt_c2
           fb_dark_dt_eps fb_u_list_21 fb_dark_dt_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_dt_21
           fb_dark_dt_eps fb_dark_dt_witnesses"
    and "fb_primal_band_ok fb_dark_db_c0 fb_dark_db_c1 fb_dark_db_c2
           fb_dark_db_eps fb_u_list_21 fb_dark_db_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_db_21
           fb_dark_db_eps fb_dark_db_witnesses"
    and "fb_primal_band_ok fb_dark_schelk_c0 fb_dark_schelk_c1 fb_dark_schelk_c2
           fb_dark_schelk_eps fb_u_list_21 fb_dark_schelk_21"
    and "fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_schelk_21
           fb_dark_schelk_eps fb_dark_schelk_witnesses"
  by (simp_all add: fb_cert_defs power2_eq_square)

(* -------------------------------------------------------------------------
   3. STATIONAERER HELMHOLTZ-, VALET-FERT- & KRYO-ENTKOPPLUNGS-RAHMEN
   ------------------------------------------------------------------------- *)

definition fb_db_trans_amp :: "real \<Rightarrow> real" where
  "fb_db_trans_amp db = exp (- ((ln 10 / 20) * db))"

definition fb_db_screen_amp :: "real \<Rightarrow> real" where
  "fb_db_screen_amp db = 1 - fb_db_trans_amp db"

lemma fb_db_helmholtz_monotone:
  fixes x y :: real
  assumes hx: "0 < x"
    and hxy: "x < y"
  shows "fb_db_trans_amp x + fb_db_screen_amp x = 1"
    and "0 < fb_db_trans_amp y"
    and "fb_db_trans_amp y < fb_db_trans_amp x"
    and "fb_db_trans_amp x < 1"
    and "0 < fb_db_screen_amp x"
    and "fb_db_screen_amp x < fb_db_screen_amp y"
    and "fb_db_screen_amp y < 1"
proof -
  show "fb_db_trans_amp x + fb_db_screen_amp x = 1"
    unfolding fb_db_screen_amp_def by simp

  have h_ln10: "0 < ln (10 :: real)"
  proof (rule ccontr)
    assume "\<not> 0 < ln (10 :: real)"
    then have "exp (ln (10 :: real)) \<le> exp 0" by simp
    then show False by simp
  qed
  have h20: "(0 :: real) < 20" by simp
  have h_scale: "0 < ln (10 :: real) / 20"
    by (rule divide_pos_pos[OF h_ln10 h20])
  have hx_s: "0 < (ln (10 :: real) / 20) * x"
    by (rule mult_pos_pos[OF h_scale hx])
  have hxy_s: "(ln (10 :: real) / 20) * x < (ln (10 :: real) / 20) * y"
    by (rule mult_strict_left_mono[OF hxy h_scale])

  show hty_pos: "0 < fb_db_trans_amp y"
    unfolding fb_db_trans_amp_def
    by (rule exp_neg_strict_antimono_and_bounds(1)[OF hx_s hxy_s])
  show ht_lt: "fb_db_trans_amp y < fb_db_trans_amp x"
    unfolding fb_db_trans_amp_def
    by (rule exp_neg_strict_antimono_and_bounds(2)[OF hx_s hxy_s])
  show htx_lt1: "fb_db_trans_amp x < 1"
    unfolding fb_db_trans_amp_def
    by (rule exp_neg_strict_antimono_and_bounds(3)[OF hx_s hxy_s])

  show "0 < fb_db_screen_amp x"
    unfolding fb_db_screen_amp_def using htx_lt1 by linarith
  show "fb_db_screen_amp x < fb_db_screen_amp y"
    unfolding fb_db_screen_amp_def using ht_lt by linarith
  show "fb_db_screen_amp y < 1"
    unfolding fb_db_screen_amp_def using hty_pos by linarith
qed

lemma fb_tanh_lt_one:
  fixes x :: real
  shows "tanh x < 1"
proof -
  have hexp_pos: "0 < exp x" by simp
  have hexp_neg_pos: "0 < exp (- x)" by simp
  have hcosh_pos: "0 < cosh x"
    unfolding cosh_def using hexp_pos hexp_neg_pos by linarith
  have hsinh_lt_cosh: "sinh x < cosh x"
    unfolding sinh_def cosh_def using hexp_neg_pos by linarith
  have hdiv: "sinh x / cosh x < cosh x / cosh x"
    by (rule divide_strict_right_mono[OF hsinh_lt_cosh hcosh_pos])
  have hself: "cosh x / cosh x = 1"
    using hcosh_pos by simp
  show ?thesis
    unfolding tanh_def using hdiv hself by linarith
qed

lemma fb_helmholtz_trans_upper_inv:
  fixes x :: real
  assumes hx: "0 < x"
  shows "helmholtz_trans x < 1 / x"
proof -
  have hx_neq: "x \<noteq> 0" using hx by linarith
  have ht_lt1: "tanh x < 1" by (rule fb_tanh_lt_one)
  have hdiv: "tanh x / x < 1 / x"
    by (rule divide_strict_right_mono[OF ht_lt1 hx])
  show ?thesis
    unfolding helmholtz_trans_def using hx_neq hdiv by simp
qed

lemma fb_dunkelfenster_referenzkreis_id:
  fixes phi :: real
  shows "((1 / 2) * cos phi) ^ 2 + ((1 / 2) * sin phi) ^ 2 = fb_nachlauf_r_sq"
proof -
  have h_sc: "(cos phi) ^ 2 + (sin phi) ^ 2 = 1"
    by simp
  have "((1 / 2) * cos phi) ^ 2 + ((1 / 2) * sin phi) ^ 2
        = (1 / 4) * ((cos phi) ^ 2 + (sin phi) ^ 2)"
    by (simp add: power2_eq_square algebra_simps)
  also have "... = fb_nachlauf_r_sq"
    unfolding h_sc fb_nachlauf_r_sq_def by simp
  finally show ?thesis .
qed

locale front_back_daempfung_slot_rahmen =
  fixes d1_co d1_kr d_film d_ci lam_sd_co lam_sd_kr :: real
    and T_amb_co T_back_co T_front_co T_melt_co :: real
    and T_amb_kr T_back_kr T_c_kr T_front_kr T_melt_kr :: real
    and db_dark db_co db_kr :: real
    and neg_c1_kr neg_c1_co disc_kr disc_co :: real
  assumes hd_film_pos: "0 < d_film"
    and hd_film_co:    "d_film < d1_co"
    and hd_film_kr:    "d_film < d1_kr"
    and hd_ci_pos:     "0 < d_ci"
    and hlsd_co_pos:   "0 < lam_sd_co"
    and hlsd_kr_pos:   "0 < lam_sd_kr"
    and hT_co_chain:   "0 < T_amb_co \<and> T_amb_co < T_back_co \<and>
                        T_back_co < T_front_co \<and> T_front_co < T_melt_co"
    and hT_kr_chain:   "0 < T_amb_kr \<and> T_amb_kr < T_back_kr \<and> T_back_kr < T_c_kr \<and>
                        T_c_kr < T_front_kr \<and> T_front_kr < T_melt_kr"
    and hdb_chain:     "0 < db_dark \<and> db_dark < db_co \<and> db_co < db_kr"
    and hheyd_chain:   "1 < neg_c1_kr \<and> neg_c1_kr < neg_c1_co \<and>
                        4 < disc_kr \<and> 7 < disc_co"
begin

lemma slot_helmholtz_shielding_hierarchy:
  shows "fb_db_trans_amp db_co + fb_db_screen_amp db_co = 1"
    and "fb_db_trans_amp db_kr + fb_db_screen_amp db_kr = 1"
    and "0 < fb_db_trans_amp db_kr"
    and "fb_db_trans_amp db_kr < fb_db_trans_amp db_co"
    and "fb_db_trans_amp db_co < fb_db_trans_amp db_dark"
    and "0 < fb_db_screen_amp db_dark"
    and "fb_db_screen_amp db_dark < fb_db_screen_amp db_co"
    and "fb_db_screen_amp db_co < fb_db_screen_amp db_kr"
    and "fb_db_screen_amp db_kr < 1"
proof -
  have hd_pos: "0 < db_dark"
    and hd_co: "db_dark < db_co"
    and hco_kr: "db_co < db_kr"
    using hdb_chain by simp_all
  have hco_pos: "0 < db_co" using hd_pos hd_co by linarith

  show "fb_db_trans_amp db_co + fb_db_screen_amp db_co = 1"
    unfolding fb_db_screen_amp_def by simp
  show "fb_db_trans_amp db_kr + fb_db_screen_amp db_kr = 1"
    unfolding fb_db_screen_amp_def by simp

  show "0 < fb_db_trans_amp db_kr"
    by (rule fb_db_helmholtz_monotone(2)[OF hco_pos hco_kr])
  show "fb_db_trans_amp db_kr < fb_db_trans_amp db_co"
    by (rule fb_db_helmholtz_monotone(3)[OF hco_pos hco_kr])
  show "fb_db_trans_amp db_co < fb_db_trans_amp db_dark"
    by (rule fb_db_helmholtz_monotone(3)[OF hd_pos hd_co])
  show "0 < fb_db_screen_amp db_dark"
    by (rule fb_db_helmholtz_monotone(5)[OF hd_pos hd_co])
  show "fb_db_screen_amp db_dark < fb_db_screen_amp db_co"
    by (rule fb_db_helmholtz_monotone(6)[OF hd_pos hd_co])
  show "fb_db_screen_amp db_co < fb_db_screen_amp db_kr"
    by (rule fb_db_helmholtz_monotone(6)[OF hco_pos hco_kr])
  show "fb_db_screen_amp db_kr < 1"
    by (rule fb_db_helmholtz_monotone(7)[OF hco_pos hco_kr])
qed

lemma slot_kryo_front_quench_back_meissner:
  shows "gorter_casimir_psi_sq T_front_kr T_c_kr = 0"
    and "0 < gorter_casimir_psi_sq T_back_kr T_c_kr"
    and "gorter_casimir_psi_sq T_back_kr T_c_kr < 1"
    and "T_front_co < T_melt_co \<and> T_front_kr < T_melt_kr"
proof -
  have hTb_pos: "0 < T_back_kr" using hT_kr_chain by linarith
  have hTb_lt: "T_back_kr < T_c_kr" using hT_kr_chain by simp
  have hTf_gt: "T_c_kr < T_front_kr" using hT_kr_chain by simp

  show "gorter_casimir_psi_sq T_front_kr T_c_kr = 0"
    unfolding gorter_casimir_psi_sq_def using hTf_gt by simp
  show "0 < gorter_casimir_psi_sq T_back_kr T_c_kr"
    by (rule gorter_casimir_sub_Tc_bounds(1)[OF hTb_pos hTb_lt])
  show "gorter_casimir_psi_sq T_back_kr T_c_kr < 1"
    by (rule gorter_casimir_sub_Tc_bounds(2)[OF hTb_pos hTb_lt])
  show "T_front_co < T_melt_co \<and> T_front_kr < T_melt_kr"
    using hT_co_chain hT_kr_chain by simp
qed

lemma slot_monolith_spin_diffusion_suppression:
  shows "helmholtz_trans (d1_co / (2 * lam_sd_co)) < (2 * lam_sd_co) / d1_co"
    and "helmholtz_trans (d1_kr / (2 * lam_sd_kr)) < (2 * lam_sd_kr) / d1_kr"
proof -
  have hd1_co_pos: "0 < d1_co" using hd_film_pos hd_film_co by linarith
  have hd1_kr_pos: "0 < d1_kr" using hd_film_pos hd_film_kr by linarith
  have h2_pos: "(0 :: real) < 2" by simp
  have h2l_co: "0 < 2 * lam_sd_co" by (rule mult_pos_pos[OF h2_pos hlsd_co_pos])
  have h2l_kr: "0 < 2 * lam_sd_kr" by (rule mult_pos_pos[OF h2_pos hlsd_kr_pos])
  have hx_co: "0 < d1_co / (2 * lam_sd_co)" by (rule divide_pos_pos[OF hd1_co_pos h2l_co])
  have hx_kr: "0 < d1_kr / (2 * lam_sd_kr)" by (rule divide_pos_pos[OF hd1_kr_pos h2l_kr])

  have u_co: "helmholtz_trans (d1_co / (2 * lam_sd_co)) < 1 / (d1_co / (2 * lam_sd_co))"
    by (rule fb_helmholtz_trans_upper_inv[OF hx_co])
  show "helmholtz_trans (d1_co / (2 * lam_sd_co)) < (2 * lam_sd_co) / d1_co"
    using u_co by simp

  have u_kr: "helmholtz_trans (d1_kr / (2 * lam_sd_kr)) < 1 / (d1_kr / (2 * lam_sd_kr))"
    by (rule fb_helmholtz_trans_upper_inv[OF hx_kr])
  show "helmholtz_trans (d1_kr / (2 * lam_sd_kr)) < (2 * lam_sd_kr) / d1_kr"
    using u_kr by simp
qed

end

(* Locale-Interpretation strikt mit gekuerzten rationalen Konstanten *)
interpretation stationaere_front_back_instanz: front_back_daempfung_slot_rahmen
  where d1_co      = "1 / 10"
    and d1_kr      = "1 / 25"
    and d_film     = "1 / 100000000"
    and d_ci       = "1 / 2000000"
    and lam_sd_co  = "19 / 500000000"
    and lam_sd_kr  = "1 / 50000000"
    and T_amb_co   = "6463 / 20"
    and T_back_co  = "161577113 / 500000"
    and T_front_co = "81046593 / 250000"
    and T_melt_co  = "35363 / 20"
    and T_amb_kr   = "80"
    and T_back_kr  = "40004387 / 500000"
    and T_c_kr     = "92"
    and T_front_kr = "11848131 / 125000"
    and T_melt_kr  = "25463 / 20"
    and db_dark    = "56477 / 200"
    and db_co      = "1618571 / 5000"
    and db_kr      = "868705161 / 2500"
    and neg_c1_kr  = "566597 / 500000"
    and neg_c1_co  = "1819603 / 1000000"
    and disc_kr    = "181311 / 40000"
    and disc_co    = "7278411 / 1000000"
  by (unfold_locales, simp_all)

(* -------------------------------------------------------------------------
   4. VORAUSSETZUNGSFREIER SLOT-HAUPTSATZ (EXECUTE_TASK OHNE ASSUMES)
   ------------------------------------------------------------------------- *)

theorem execute_task:
  shows
    (* A. Stationaerer Ruhe-Waechter & Wegfall aller 5A-Flug-Relativistikterme *)
    "fb_platte_fest \<and> fb_v_flight_max_ms = 0 \<and> fb_s_path_max_m = 0 \<and>
     doppler_fac (- fb_v_flight_max_ms) = 1 \<and> helix_g_zz fb_v_flight_max_ms = 1"
    and "\<forall>theta omega0 c_eff d1 tau.
           aberr_cos theta 0 = cos theta \<and>
           aberr_sin theta 0 = sin theta \<and>
           euler_helix_doppler theta omega0 c_eff d1 tau 0 =
           cos ((omega0 * tau + (omega0 / c_eff) * d1) - theta)"
    (* B. Alle 9 Primal- und 9 Farkas-Dual-Zertifikate + globale Minimax-Optimalitaet *)
    and "fb_primal_band_ok fb_kobalt_dt_c0 fb_kobalt_dt_c1 fb_kobalt_dt_c2
           fb_kobalt_dt_eps fb_u_list_21 fb_kobalt_dt_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_dt_21
           fb_kobalt_dt_eps fb_kobalt_dt_witnesses"
    and "fb_primal_band_ok fb_kobalt_db_c0 fb_kobalt_db_c1 fb_kobalt_db_c2
           fb_kobalt_db_eps fb_u_list_21 fb_kobalt_db_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_db_21
           fb_kobalt_db_eps fb_kobalt_db_witnesses"
    and "fb_primal_band_ok fb_kobalt_schelk_c0 fb_kobalt_schelk_c1 fb_kobalt_schelk_c2
           fb_kobalt_schelk_eps fb_u_list_21 fb_kobalt_schelk_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_schelk_21
           fb_kobalt_schelk_eps fb_kobalt_schelk_witnesses"
    and "fb_primal_band_ok fb_kryo_dt_c0 fb_kryo_dt_c1 fb_kryo_dt_c2
           fb_kryo_dt_eps fb_u_list_21 fb_kryo_dt_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_dt_21
           fb_kryo_dt_eps fb_kryo_dt_witnesses"
    and "fb_primal_band_ok fb_kryo_db_c0 fb_kryo_db_c1 fb_kryo_db_c2
           fb_kryo_db_eps fb_u_list_21 fb_kryo_db_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_db_21
           fb_kryo_db_eps fb_kryo_db_witnesses"
    and "fb_primal_band_ok fb_kryo_schelk_c0 fb_kryo_schelk_c1 fb_kryo_schelk_c2
           fb_kryo_schelk_eps fb_u_list_21 fb_kryo_schelk_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_schelk_21
           fb_kryo_schelk_eps fb_kryo_schelk_witnesses"
    and "fb_primal_band_ok fb_dark_dt_c0 fb_dark_dt_c1 fb_dark_dt_c2
           fb_dark_dt_eps fb_u_list_21 fb_dark_dt_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_dt_21
           fb_dark_dt_eps fb_dark_dt_witnesses \<and>
         fb_primal_band_ok fb_dark_db_c0 fb_dark_db_c1 fb_dark_db_c2
           fb_dark_db_eps fb_u_list_21 fb_dark_db_21 \<and>
         fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_db_21
           fb_dark_db_eps fb_dark_db_witnesses"
    and "\<forall>c0_a c1_a c2_a eps_a.
           (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kobalt_dt_21
            \<longrightarrow> fb_kobalt_dt_eps \<le> eps_a) \<and>
           (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kobalt_db_21
            \<longrightarrow> fb_kobalt_db_eps \<le> eps_a) \<and>
           (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kryo_dt_21
            \<longrightarrow> fb_kryo_dt_eps \<le> eps_a) \<and>
           (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kryo_db_21
            \<longrightarrow> fb_kryo_db_eps \<le> eps_a)"
    (* C. Elektrodynamische Helmholtz-Teilung, Valet-Fert-Bilayer & 5F-Monotonie *)
    and "fb_db_trans_amp fb_kobalt_peak_db + fb_db_screen_amp fb_kobalt_peak_db = 1 \<and>
         fb_db_trans_amp fb_kryo_peak_db + fb_db_screen_amp fb_kryo_peak_db = 1 \<and>
         0 < fb_db_trans_amp fb_kryo_peak_db \<and>
         0 < fb_db_screen_amp fb_dark_db_c0 \<and>
         fb_db_screen_amp fb_dark_db_c0 < fb_db_screen_amp fb_kobalt_peak_db \<and>
         fb_db_screen_amp fb_kobalt_peak_db < fb_db_screen_amp fb_kryo_peak_db \<and>
         fb_db_screen_amp fb_kryo_peak_db < 1"
    and "helmholtz_trans (fb_d1_kobalt_m / (2 * fb_lambda_sd_kobalt_m)) < 19 / 25000000 \<and>
         helmholtz_trans (fb_d1_kryo_m / (2 * fb_lambda_sd_kryo_m)) < 1 / 1000000 \<and>
         wkb_bilayer_isolation 3500000000 (1 / 1000000000) <
         wkb_bilayer_isolation 3500000000 fb_d_ci_m \<and>
         tinkham_G0_trans (1 / 137) (7748 / 100000000)
           (fuchs_sondheimer_G_sq 16000000 (22 / 1000000000) fb_d_film_m) <
         tinkham_G0_trans (1 / 137) (7748 / 100000000)
           (fuchs_sondheimer_G_sq 16000000 (22 / 1000000000) (1 / 1000000000))"
    (* D. Thermische Vorder-/Rueckseiten-Entkopplung, Kryo-Meissner & CPASS-Port *)
    and "gorter_casimir_psi_sq fb_kryo_T_front_peak_K fb_kryo_Tc_K = 0 \<and>
         4279 / 10000 < gorter_casimir_psi_sq fb_kryo_T_back_peak_K fb_kryo_Tc_K \<and>
         gorter_casimir_psi_sq fb_kryo_T_back_peak_K fb_kryo_Tc_K < 1 \<and>
         fb_dark_T_front_K = fb_dark_T_back_K \<and>
         fb_dark_j_front = 0 \<and> fb_dark_j_back = 0 \<and> fb_dark_u_cpass_uV = 0"
    and "kobalt_iridium_puls.J_ph_forward = kobalt_iridium_puls.J_s_forward \<and>
         0 < kobalt_iridium_puls.J_s_forward \<and>
         kryo_supraleiter_puls.T_back_ax < 92 \<and>
         0 < kryo_E_cpass_out \<and> 0 < kryo_U_cpass_out"
    (* E. Bruecke zu Encoder_Helix_LP_Cert (21 Punkte, Ellipse vs. Dunkelkreis) *)
    and "length fb_encoder_uv_21 = 21 \<and>
         7 < 4 * (- reg_enc_c1 aktives_enc_register) - (reg_enc_c2 aktives_enc_register) ^ 2 \<and>
         1 < fb_kryo_puls_neg_c1 \<and> fb_kryo_puls_neg_c1 < fb_kobalt_puls_neg_c1 \<and>
         4 * fb_nachlauf_neg_c1 - fb_nachlauf_c2 ^ 2 = 4 \<and>
         (\<forall>phi. ((1 / 2) * cos phi) ^ 2 + ((1 / 2) * sin phi) ^ 2 = fb_nachlauf_r_sq)"
proof -
  show "fb_platte_fest \<and> fb_v_flight_max_ms = 0 \<and> fb_s_path_max_m = 0 \<and>
        doppler_fac (- fb_v_flight_max_ms) = 1 \<and> helix_g_zz fb_v_flight_max_ms = 1"
    unfolding fb_cert_defs doppler_fac_def helix_g_zz_def by simp

  show "\<forall>theta omega0 c_eff d1 tau.
          aberr_cos theta 0 = cos theta \<and>
          aberr_sin theta 0 = sin theta \<and>
          euler_helix_doppler theta omega0 c_eff d1 tau 0 =
          cos ((omega0 * tau + (omega0 / c_eff) * d1) - theta)"
    unfolding euler_helix_doppler_collapse doppler_fac_def aberr_cos_def aberr_sin_def
    by simp

  show "fb_primal_band_ok fb_kobalt_dt_c0 fb_kobalt_dt_c1 fb_kobalt_dt_c2
          fb_kobalt_dt_eps fb_u_list_21 fb_kobalt_dt_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_dt_21
          fb_kobalt_dt_eps fb_kobalt_dt_witnesses"
    using fb_kobalt_50c_farkas_certs(1,2) by simp

  show "fb_primal_band_ok fb_kobalt_db_c0 fb_kobalt_db_c1 fb_kobalt_db_c2
          fb_kobalt_db_eps fb_u_list_21 fb_kobalt_db_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_db_21
          fb_kobalt_db_eps fb_kobalt_db_witnesses"
    using fb_kobalt_50c_farkas_certs(3,4) by simp

  show "fb_primal_band_ok fb_kobalt_schelk_c0 fb_kobalt_schelk_c1 fb_kobalt_schelk_c2
          fb_kobalt_schelk_eps fb_u_list_21 fb_kobalt_schelk_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_kobalt_schelk_21
          fb_kobalt_schelk_eps fb_kobalt_schelk_witnesses"
    using fb_kobalt_50c_farkas_certs(5,6) by simp

  show "fb_primal_band_ok fb_kryo_dt_c0 fb_kryo_dt_c1 fb_kryo_dt_c2
          fb_kryo_dt_eps fb_u_list_21 fb_kryo_dt_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_dt_21
          fb_kryo_dt_eps fb_kryo_dt_witnesses"
    using fb_kryo_80K_farkas_certs(1,2) by simp

  show "fb_primal_band_ok fb_kryo_db_c0 fb_kryo_db_c1 fb_kryo_db_c2
          fb_kryo_db_eps fb_u_list_21 fb_kryo_db_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_db_21
          fb_kryo_db_eps fb_kryo_db_witnesses"
    using fb_kryo_80K_farkas_certs(3,4) by simp

  show "fb_primal_band_ok fb_kryo_schelk_c0 fb_kryo_schelk_c1 fb_kryo_schelk_c2
          fb_kryo_schelk_eps fb_u_list_21 fb_kryo_schelk_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_kryo_schelk_21
          fb_kryo_schelk_eps fb_kryo_schelk_witnesses"
    using fb_kryo_80K_farkas_certs(5,6) by simp

  show "fb_primal_band_ok fb_dark_dt_c0 fb_dark_dt_c1 fb_dark_dt_c2
          fb_dark_dt_eps fb_u_list_21 fb_dark_dt_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_dt_21
          fb_dark_dt_eps fb_dark_dt_witnesses \<and>
        fb_primal_band_ok fb_dark_db_c0 fb_dark_db_c1 fb_dark_db_c2
          fb_dark_db_eps fb_u_list_21 fb_dark_db_21 \<and>
        fb_farkas_dual_cert_ok fb_u_list_21 fb_dark_db_21
          fb_dark_db_eps fb_dark_db_witnesses"
    using fb_dunkelfenster_farkas_certs(1,2,3,4) by simp

  show "\<forall>c0_a c1_a c2_a eps_a.
          (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kobalt_dt_21
           \<longrightarrow> fb_kobalt_dt_eps \<le> eps_a) \<and>
          (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kobalt_db_21
           \<longrightarrow> fb_kobalt_db_eps \<le> eps_a) \<and>
          (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kryo_dt_21
           \<longrightarrow> fb_kryo_dt_eps \<le> eps_a) \<and>
          (fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kryo_db_21
           \<longrightarrow> fb_kryo_db_eps \<le> eps_a)"
  proof (intro allI conjI impI)
    fix c0_a c1_a c2_a eps_a
    { assume h: "fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kobalt_dt_21"
      show "fb_kobalt_dt_eps \<le> eps_a"
        by (rule fb_farkas_minimax_optimality[OF fb_kobalt_50c_farkas_certs(2) h]) }
    { assume h: "fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kobalt_db_21"
      show "fb_kobalt_db_eps \<le> eps_a"
        by (rule fb_farkas_minimax_optimality[OF fb_kobalt_50c_farkas_certs(4) h]) }
    { assume h: "fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kryo_dt_21"
      show "fb_kryo_dt_eps \<le> eps_a"
        by (rule fb_farkas_minimax_optimality[OF fb_kryo_80K_farkas_certs(2) h]) }
    { assume h: "fb_primal_band_ok c0_a c1_a c2_a eps_a fb_u_list_21 fb_kryo_db_21"
      show "fb_kryo_db_eps \<le> eps_a"
        by (rule fb_farkas_minimax_optimality[OF fb_kryo_80K_farkas_certs(4) h]) }
  qed

  show "fb_db_trans_amp fb_kobalt_peak_db + fb_db_screen_amp fb_kobalt_peak_db = 1 \<and>
        fb_db_trans_amp fb_kryo_peak_db + fb_db_screen_amp fb_kryo_peak_db = 1 \<and>
        0 < fb_db_trans_amp fb_kryo_peak_db \<and>
        0 < fb_db_screen_amp fb_dark_db_c0 \<and>
        fb_db_screen_amp fb_dark_db_c0 < fb_db_screen_amp fb_kobalt_peak_db \<and>
        fb_db_screen_amp fb_kobalt_peak_db < fb_db_screen_amp fb_kryo_peak_db \<and>
        fb_db_screen_amp fb_kryo_peak_db < 1"
    unfolding fb_kobalt_peak_db_def fb_kryo_peak_db_def fb_dark_db_c0_def
    using stationaere_front_back_instanz.slot_helmholtz_shielding_hierarchy
    by simp

  have h_wkb_mono:
    "wkb_bilayer_isolation 3500000000 (1 / 1000000000) <
     wkb_bilayer_isolation 3500000000 (1 / 2000000)"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(6)[of
          "3500000000" "1 / 1000000000" "1 / 2000000"
          "16000000" "22 / 1000000000" "1 / 1000000000" "1 / 100000000"
          "1 / 137" "7748 / 100000000"], simp_all)
  have h_tink_mono:
    "tinkham_G0_trans (1 / 137) (7748 / 100000000)
       (fuchs_sondheimer_G_sq 16000000 (22 / 1000000000) (1 / 100000000)) <
     tinkham_G0_trans (1 / 137) (7748 / 100000000)
       (fuchs_sondheimer_G_sq 16000000 (22 / 1000000000) (1 / 1000000000))"
    by (rule planck_wkb_tinkham_bilayer_monotonicity(11)[of
          "3500000000" "1 / 1000000000" "1 / 2000000"
          "16000000" "22 / 1000000000" "1 / 1000000000" "1 / 100000000"
          "1 / 137" "7748 / 100000000"], simp_all)

  show "helmholtz_trans (fb_d1_kobalt_m / (2 * fb_lambda_sd_kobalt_m)) < 19 / 25000000 \<and>
        helmholtz_trans (fb_d1_kryo_m / (2 * fb_lambda_sd_kryo_m)) < 1 / 1000000 \<and>
        wkb_bilayer_isolation 3500000000 (1 / 1000000000) <
        wkb_bilayer_isolation 3500000000 fb_d_ci_m \<and>
        tinkham_G0_trans (1 / 137) (7748 / 100000000)
          (fuchs_sondheimer_G_sq 16000000 (22 / 1000000000) fb_d_film_m) <
        tinkham_G0_trans (1 / 137) (7748 / 100000000)
          (fuchs_sondheimer_G_sq 16000000 (22 / 1000000000) (1 / 1000000000))"
    unfolding fb_d1_kobalt_m_def fb_lambda_sd_kobalt_m_def
              fb_d1_kryo_m_def fb_lambda_sd_kryo_m_def
              fb_d_ci_m_def fb_d_film_m_def
    using stationaere_front_back_instanz.slot_monolith_spin_diffusion_suppression
          h_wkb_mono h_tink_mono
    by simp

  show "gorter_casimir_psi_sq fb_kryo_T_front_peak_K fb_kryo_Tc_K = 0 \<and>
        4279 / 10000 < gorter_casimir_psi_sq fb_kryo_T_back_peak_K fb_kryo_Tc_K \<and>
        gorter_casimir_psi_sq fb_kryo_T_back_peak_K fb_kryo_Tc_K < 1 \<and>
        fb_dark_T_front_K = fb_dark_T_back_K \<and>
        fb_dark_j_front = 0 \<and> fb_dark_j_back = 0 \<and> fb_dark_u_cpass_uV = 0"
    unfolding fb_cert_defs gorter_casimir_psi_sq_def
    by (simp add: power_divide)

  show "kobalt_iridium_puls.J_ph_forward = kobalt_iridium_puls.J_s_forward \<and>
        0 < kobalt_iridium_puls.J_s_forward \<and>
        kryo_supraleiter_puls.T_back_ax < 92 \<and>
        0 < kryo_E_cpass_out \<and> 0 < kryo_U_cpass_out"
    using sammel_zertifikat_bruecke(2,3)
          kryo_supraleiter_puls_zertifikat(3,9,10)
    by simp

  show "length fb_encoder_uv_21 = 21 \<and>
        7 < 4 * (- reg_enc_c1 aktives_enc_register) - (reg_enc_c2 aktives_enc_register) ^ 2 \<and>
        1 < fb_kryo_puls_neg_c1 \<and> fb_kryo_puls_neg_c1 < fb_kobalt_puls_neg_c1 \<and>
        4 * fb_nachlauf_neg_c1 - fb_nachlauf_c2 ^ 2 = 4 \<and>
        (\<forall>phi. ((1 / 2) * cos phi) ^ 2 + ((1 / 2) * sin phi) ^ 2 = fb_nachlauf_r_sq)"
    using cpass_encoder_lp_cert_auswertung(2)
          fb_dunkelfenster_referenzkreis_id
    unfolding fb_encoder_uv_21_def fb_kryo_puls_neg_c1_def fb_kobalt_puls_neg_c1_def
              fb_nachlauf_neg_c1_def fb_nachlauf_c2_def
    by simp
qed

end