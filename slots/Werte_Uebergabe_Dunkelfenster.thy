theory Werte_Uebergabe_Dunkelfenster
  imports Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
begin

(* =========================================================================
   SCHICHT 2: RATIONALE WERTE-UEBERGABE FUER SLOT DUNKELFENSTER
   Automatisch geprueft & erzeugt durch Tensor_Rahmen_Check.py (reines ASCII)
   ========================================================================= *)

definition c0_dunkelfenster :: real where
  "c0_dunkelfenster = 501 / 2000"

definition c1_dunkelfenster :: real where
  "c1_dunkelfenster = - 1"

definition c2_dunkelfenster :: real where
  "c2_dunkelfenster = 0"

definition c3_dunkelfenster :: real where
  "c3_dunkelfenster = 0"

definition c4_dunkelfenster :: real where
  "c4_dunkelfenster = 0"

definition eps_dunkelfenster :: real where
  "eps_dunkelfenster = 11 / 2000"

definition reg_dunkelfenster :: enc_kalib_register where
  "reg_dunkelfenster = \<lparr>
     reg_enc_c0  = c0_dunkelfenster,
     reg_enc_c1  = c1_dunkelfenster,
     reg_enc_c2  = c2_dunkelfenster,
     reg_enc_c3  = c3_dunkelfenster,
     reg_enc_c4  = c4_dunkelfenster,
     reg_enc_eps = eps_dunkelfenster \<rparr>"

definition heyd_pt_ok :: "enc_kalib_register \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "heyd_pt_ok reg u v =
     (abs (u ^ 2 - (reg_enc_c0 reg + (reg_enc_c1 reg) * (v ^ 2)
                    + (reg_enc_c2 reg) * u * v
                    + (reg_enc_c3 reg) * u + (reg_enc_c4 reg) * v))
      \<le> reg_enc_eps reg)"

(* 1. Primal-Zulaessigkeit auf allen 21 Stuetzstellen *)
lemma dunkelfenster_primal_21pts:
  shows "heyd_pt_ok reg_dunkelfenster (49 / 100) (9 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (47 / 100) (9 / 50)"
    and "heyd_pt_ok reg_dunkelfenster (43 / 100) (1 / 4)"
    and "heyd_pt_ok reg_dunkelfenster (19 / 50) (8 / 25)"
    and "heyd_pt_ok reg_dunkelfenster (8 / 25) (19 / 50)"
    and "heyd_pt_ok reg_dunkelfenster (1 / 4) (43 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (9 / 50) (47 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (1 / 10) (49 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (1 / 100) (1 / 2)"
    and "heyd_pt_ok reg_dunkelfenster (- (7 / 100)) (49 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (- (4 / 25)) (12 / 25)"
    and "heyd_pt_ok reg_dunkelfenster (- (23 / 100)) (11 / 25)"
    and "heyd_pt_ok reg_dunkelfenster (- (3 / 10)) (2 / 5)"
    and "heyd_pt_ok reg_dunkelfenster (- (37 / 100)) (17 / 50)"
    and "heyd_pt_ok reg_dunkelfenster (- (21 / 50)) (27 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (- (23 / 50)) (1 / 5)"
    and "heyd_pt_ok reg_dunkelfenster (- (49 / 100)) (3 / 25)"
    and "heyd_pt_ok reg_dunkelfenster (- (1 / 2)) (3 / 100)"
    and "heyd_pt_ok reg_dunkelfenster (- (1 / 2)) (- (1 / 20))"
    and "heyd_pt_ok reg_dunkelfenster (- (12 / 25)) (- (13 / 100))"
    and "heyd_pt_ok reg_dunkelfenster (- (9 / 20)) (- (21 / 100))"
  unfolding heyd_pt_ok_def reg_dunkelfenster_def
            c0_dunkelfenster_def c1_dunkelfenster_def c2_dunkelfenster_def
            c3_dunkelfenster_def c4_dunkelfenster_def eps_dunkelfenster_def
  by (simp_all add: power2_eq_square)

(* 2. Kreis-Regime: Exakte Parameter-Identitaeten des Dunkelfensters *)
lemma dunkelfenster_circle_identities:
  shows "0 < reg_enc_c0 reg_dunkelfenster"
    and "- reg_enc_c1 reg_dunkelfenster = 1"
    and "reg_enc_c2 reg_dunkelfenster = 0"
    and "reg_enc_c3 reg_dunkelfenster = 0"
    and "reg_enc_c4 reg_dunkelfenster = 0"
  unfolding reg_dunkelfenster_def
            c0_dunkelfenster_def c1_dunkelfenster_def c2_dunkelfenster_def c3_dunkelfenster_def c4_dunkelfenster_def
  by simp_all



end
