theory Optik_Drift_LP_Cert
  imports Complex_Main
begin

(* 1. PRIMAL- UND DUAL-ZERTIFIKAT DER OES-BASISLINIENKALIBRIERUNG *)
  (* Zeile  1 | k= 0 | tau=0 | vorlauf_unter  | Dualgewicht y = 7/64 *)
  (* Zeile  6 | k= 3 | tau=3/2 | vorlauf_ober   | Dualgewicht y = 175/352 *)
  (* Zeile  8 | k= 4 | tau=2 | puls_pos       | Dualgewicht y = 25/64 *)
  (* Zeile 29 | k=25 | tau=25/2 | nachlauf_ober  | Dualgewicht y = 1/352 *)

definition c0_opt :: real where "c0_opt = (153387 / 12800)"
definition c1_opt :: real where "c1_opt = (16497 / 20000)"
definition c2_opt :: real where "c2_opt = (- 1671 / 40000)"
definition eps_opt :: real where "eps_opt = (1579 / 12800)"

lemma optik_lp_primal_feasible:
  shows "(593 / 50) - (c0_opt + 0 * c1_opt + 0 * c2_opt) <= eps_opt"
    and "- eps_opt <= (593 / 50) - (c0_opt + 0 * c1_opt + 0 * c2_opt)"
    and "(1233 / 100) - (c0_opt + (1 / 2) * c1_opt + (1 / 4) * c2_opt) <= eps_opt"
    and "- eps_opt <= (1233 / 100) - (c0_opt + (1 / 2) * c1_opt + (1 / 4) * c2_opt)"
    and "(321 / 25) - (c0_opt + 1 * c1_opt + 1 * c2_opt) <= eps_opt"
    and "- eps_opt <= (321 / 25) - (c0_opt + 1 * c1_opt + 1 * c2_opt)"
    and "(53 / 4) - (c0_opt + (3 / 2) * c1_opt + (9 / 4) * c2_opt) <= eps_opt"
    and "- eps_opt <= (53 / 4) - (c0_opt + (3 / 2) * c1_opt + (9 / 4) * c2_opt)"
    and "0 <= (66713 / 5000) - (c0_opt + 2 * c1_opt + 4 * c2_opt) + eps_opt"
    and "0 <= (140943 / 10000) - (c0_opt + (5 / 2) * c1_opt + (25 / 4) * c2_opt) + eps_opt"
    and "0 <= (74687 / 5000) - (c0_opt + 3 * c1_opt + 9 * c2_opt) + eps_opt"
    and "0 <= (7983 / 500) - (c0_opt + (7 / 2) * c1_opt + (49 / 4) * c2_opt) + eps_opt"
    and "0 <= (166789 / 10000) - (c0_opt + 4 * c1_opt + 16 * c2_opt) + eps_opt"
    and "0 <= (172479 / 10000) - (c0_opt + (9 / 2) * c1_opt + (81 / 4) * c2_opt) + eps_opt"
    and "0 <= (172517 / 10000) - (c0_opt + 5 * c1_opt + 25 * c2_opt) + eps_opt"
    and "0 <= (170213 / 10000) - (c0_opt + (11 / 2) * c1_opt + (121 / 4) * c2_opt) + eps_opt"
    and "0 <= (164241 / 10000) - (c0_opt + 6 * c1_opt + 36 * c2_opt) + eps_opt"
    and "0 <= (160469 / 10000) - (c0_opt + (13 / 2) * c1_opt + (169 / 4) * c2_opt) + eps_opt"
    and "0 <= (15751 / 1000) - (c0_opt + 7 * c1_opt + 49 * c2_opt) + eps_opt"
    and "0 <= (161439 / 10000) - (c0_opt + (15 / 2) * c1_opt + (225 / 4) * c2_opt) + eps_opt"
    and "0 <= (168827 / 10000) - (c0_opt + 8 * c1_opt + 64 * c2_opt) + eps_opt"
    and "0 <= (87671 / 5000) - (c0_opt + (17 / 2) * c1_opt + (289 / 4) * c2_opt) + eps_opt"
    and "0 <= (183213 / 10000) - (c0_opt + 9 * c1_opt + 81 * c2_opt) + eps_opt"
    and "0 <= (92457 / 5000) - (c0_opt + (19 / 2) * c1_opt + (361 / 4) * c2_opt) + eps_opt"
    and "0 <= (182701 / 10000) - (c0_opt + 10 * c1_opt + 100 * c2_opt) + eps_opt"
    and "0 <= (10964 / 625) - (c0_opt + (21 / 2) * c1_opt + (441 / 4) * c2_opt) + eps_opt"
    and "0 <= (169077 / 10000) - (c0_opt + 11 * c1_opt + 121 * c2_opt) + eps_opt"
    and "0 <= (32469 / 2000) - (c0_opt + (23 / 2) * c1_opt + (529 / 4) * c2_opt) + eps_opt"
    and "0 <= (39767 / 2500) - (c0_opt + 12 * c1_opt + 144 * c2_opt) + eps_opt"
    and "(1589 / 100) - (c0_opt + (25 / 2) * c1_opt + (625 / 4) * c2_opt) <= eps_opt"
    and "- eps_opt <= (1589 / 100) - (c0_opt + (25 / 2) * c1_opt + (625 / 4) * c2_opt)"
    and "(1571 / 100) - (c0_opt + 13 * c1_opt + 169 * c2_opt) <= eps_opt"
    and "- eps_opt <= (1571 / 100) - (c0_opt + 13 * c1_opt + 169 * c2_opt)"
    and "(773 / 50) - (c0_opt + (27 / 2) * c1_opt + (729 / 4) * c2_opt) <= eps_opt"
    and "- eps_opt <= (773 / 50) - (c0_opt + (27 / 2) * c1_opt + (729 / 4) * c2_opt)"
    and "(761 / 50) - (c0_opt + 14 * c1_opt + 196 * c2_opt) <= eps_opt"
    and "- eps_opt <= (761 / 50) - (c0_opt + 14 * c1_opt + 196 * c2_opt)"
  unfolding c0_opt_def c1_opt_def c2_opt_def eps_opt_def
  by simp_all

lemma optik_lp_dual_lower_bound:
  fixes c0 c1 c2 eps :: real
  assumes h_0_vorlauf_unter_k0: "- eps <= (593 / 50) - (c0 + 0 * c1 + 0 * c2)"
    and h_1_vorlauf_ober_k3: "(53 / 4) - (c0 + (3 / 2) * c1 + (9 / 4) * c2) <= eps"
    and h_2_puls_pos_k4: "0 <= (66713 / 5000) - (c0 + 2 * c1 + 4 * c2) + eps"
    and h_3_nachlauf_ober_k25: "(1589 / 100) - (c0 + (25 / 2) * c1 + (625 / 4) * c2) <= eps"
  shows "eps >= eps_opt"
proof -
  let ?t0 = "(7 / 64) * ((- 1) * c0 + 0 * c1 + 0 * c2 + eps - (- 593 / 50))"
  let ?t1 = "(175 / 352) * (1 * c0 + (3 / 2) * c1 + (9 / 4) * c2 + eps - (53 / 4))"
  let ?t2 = "(25 / 64) * ((- 1) * c0 + (- 2) * c1 + (- 4) * c2 + eps - (- 66713 / 5000))"
  let ?t3 = "(1 / 352) * (1 * c0 + (25 / 2) * c1 + (625 / 4) * c2 + eps - (1589 / 100))"

  have s0: "0 <= ?t0"
    using h_0_vorlauf_unter_k0 by (simp add: field_simps, (linarith+)?)
  have s1: "0 <= ?t1"
    using h_1_vorlauf_ober_k3 by (simp add: field_simps, (linarith+)?)
  have s2: "0 <= ?t2"
    using h_2_puls_pos_k4 by (simp add: field_simps, (linarith+)?)
  have s3: "0 <= ?t3"
    using h_3_nachlauf_ober_k25 by (simp add: field_simps, (linarith+)?)

  have sum01: "0 <= ?t0 + ?t1"
    by (rule add_nonneg_nonneg[OF s0 s1])
  have sum012: "0 <= ?t0 + ?t1 + ?t2"
    by (rule add_nonneg_nonneg[OF sum01 s2])
  have sum_all: "0 <= ?t0 + ?t1 + ?t2 + ?t3"
    by (rule add_nonneg_nonneg[OF sum012 s3])

  have farkas_id: "?t0 + ?t1 + ?t2 + ?t3 = eps - eps_opt"
    unfolding eps_opt_def by (simp add: field_simps, (linarith+)?)

  show "eps >= eps_opt"
    using sum_all unfolding farkas_id by linarith
qed

(* 2. DIAGNOSE A: QUADRATISCHER HEBELARM UEBER DAS 10-s-PULSFENSTER
   Gegenlaeufige Rauschflanken (+/- eta bei t = 0, 1.5, 12.5, 14.0 s)
   woelben jede unbeschraenkte Parabel in der Pulsmitte (t = 7.0 s) um
   mindestens (317 / 75) * eta (> 4.22 * eta) nach oben auf. *)
lemma dunkelfenster_hebelarm_pulsmitte:
  fixes d0 d1 d2 eta :: real
  assumes eta_pos: "eta > 0"
    and rand_vorlauf:   "d0 <= - eta"
    and innen_vorlauf:  "d0 + (3 / 2) * d1 + (9 / 4) * d2 >= eta"
    and innen_nachlauf: "d0 + (25 / 2) * d1 + (625 / 4) * d2 >= eta"
    and rand_nachlauf:  "d0 + 14 * d1 + 196 * d2 <= - eta"
  defines "woelbung_mitte == d0 + 7 * d1 + 49 * d2"
  shows "woelbung_mitte >= (317 / 75) * eta"
    and "woelbung_mitte > (422 / 100) * eta"
  using assms unfolding woelbung_mitte_def
  by (simp_all, (linarith+)?)

(* 3. DIAGNOSE B: OES-TEMPERATUR- UND CPASS-SPINSTROM-FEHLERFORTPFLANZUNG
   Mit T0 = 0.03 eV, alpha_th = 85 K/eV und S_cpass = 1.4e5 A/(m^2 K)
   aus Spinmodul.py skaliert ein Driftfehler delta_Te exakt mit 1.19e7 A/(m^2 eV). *)
lemma oes_cpass_spinstrom_schranke:
  fixes Te Te_ref delta_Te :: real
  assumes err_te: "abs (Te - Te_ref) <= delta_Te"
  defines "dT == 85 * (Te - (3 / 100))"
  defines "dT_ref == 85 * (Te_ref - (3 / 100))"
  defines "Js == 140000 * dT"
  defines "Js_ref == 140000 * dT_ref"
  shows "abs (dT - dT_ref) <= 85 * delta_Te"
    and "abs (Js - Js_ref) <= 11900000 * delta_Te"
  using err_te unfolding Js_def Js_ref_def dT_def dT_ref_def
  by (simp_all add: algebra_simps, (linarith+)?)

end
