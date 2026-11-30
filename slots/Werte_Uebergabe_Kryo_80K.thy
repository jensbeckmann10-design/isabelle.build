theory Werte_Uebergabe_Kryo_80K
  imports Chiral_Magneto_Suite.Heydemann_Inversion_Bridge
begin

(* =========================================================================
   SCHICHT 2: RATIONALE WERTE-UEBERGABE FUER SLOT KRYO_80K
   Automatisch geprueft & erzeugt durch Tensor_Rahmen_Check.py (reines ASCII)
   ========================================================================= *)

definition c0_kryo_80k :: real where
  "c0_kryo_80k = 3364596947557 / 11848506368000"

definition c1_kryo_80k :: real where
  "c1_kryo_80k = - (16829068513 / 14810632960)"

definition c2_kryo_80k :: real where
  "c2_kryo_80k = - (6608019 / 370265824)"

definition c3_kryo_80k :: real where
  "c3_kryo_80k = - (179156109 / 18513291200)"

definition c4_kryo_80k :: real where
  "c4_kryo_80k = - (43827779 / 185132912000)"

definition eps_kryo_80k :: real where
  "eps_kryo_80k = 292485798607 / 59242531840000"

definition reg_kryo_80k :: enc_kalib_register where
  "reg_kryo_80k = \<lparr>
     reg_enc_c0  = c0_kryo_80k,
     reg_enc_c1  = c1_kryo_80k,
     reg_enc_c2  = c2_kryo_80k,
     reg_enc_c3  = c3_kryo_80k,
     reg_enc_c4  = c4_kryo_80k,
     reg_enc_eps = eps_kryo_80k \<rparr>"

definition heyd_pt_ok :: "enc_kalib_register \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "heyd_pt_ok reg u v =
     (abs (u ^ 2 - (reg_enc_c0 reg + (reg_enc_c1 reg) * (v ^ 2)
                    + (reg_enc_c2 reg) * u * v
                    + (reg_enc_c3 reg) * u + (reg_enc_c4 reg) * v))
      \<le> reg_enc_eps reg)"

(* 1. Primal-Zulaessigkeit auf allen 21 Stuetzstellen *)
lemma kryo_80k_primal_21pts:
  shows "heyd_pt_ok reg_kryo_80k (1 / 2) (4 / 25)"
    and "heyd_pt_ok reg_kryo_80k (43 / 100) (7 / 25)"
    and "heyd_pt_ok reg_kryo_80k (33 / 100) (39 / 100)"
    and "heyd_pt_ok reg_kryo_80k (21 / 100) (23 / 50)"
    and "heyd_pt_ok reg_kryo_80k (3 / 50) (1 / 2)"
    and "heyd_pt_ok reg_kryo_80k (- (9 / 100)) (49 / 100)"
    and "heyd_pt_ok reg_kryo_80k (- (23 / 100)) (9 / 20)"
    and "heyd_pt_ok reg_kryo_80k (- (9 / 25)) (37 / 100)"
    and "heyd_pt_ok reg_kryo_80k (- (23 / 50)) (27 / 100)"
    and "heyd_pt_ok reg_kryo_80k (- (13 / 25)) (7 / 50)"
    and "heyd_pt_ok reg_kryo_80k (- (27 / 50)) 0"
    and "heyd_pt_ok reg_kryo_80k (- (13 / 25)) (- (7 / 50))"
    and "heyd_pt_ok reg_kryo_80k (- (9 / 20)) (- (27 / 100))"
    and "heyd_pt_ok reg_kryo_80k (- (7 / 20)) (- (19 / 50))"
    and "heyd_pt_ok reg_kryo_80k (- (23 / 100)) (- (9 / 20))"
    and "heyd_pt_ok reg_kryo_80k (- (2 / 25)) (- (49 / 100))"
    and "heyd_pt_ok reg_kryo_80k (7 / 100) (- (1 / 2))"
    and "heyd_pt_ok reg_kryo_80k (21 / 100) (- (23 / 50))"
    and "heyd_pt_ok reg_kryo_80k (17 / 50) (- (19 / 50))"
    and "heyd_pt_ok reg_kryo_80k (11 / 25) (- (7 / 25))"
    and "heyd_pt_ok reg_kryo_80k (1 / 2) (- (3 / 20))"
  unfolding heyd_pt_ok_def reg_kryo_80k_def
            c0_kryo_80k_def c1_kryo_80k_def c2_kryo_80k_def
            c3_kryo_80k_def c4_kryo_80k_def eps_kryo_80k_def
  by (simp_all add: power2_eq_square)

(* 2. Exakte 6-Punkt-Farkas-Optimalitaet fuer eps_kryo_80k *)
lemma kryo_80k_farkas_minimax_optimal:
  fixes c0 c1 c2 c3 c4 eps :: real
  assumes hf0: "0 \<le> heyd_lin_slack 1 (1 / 4) (3 / 100) (3 / 50) (1 / 2) (9 / 2500) c0 c1 c2 c3 c4 eps"
      and hf1: "0 \<le> heyd_lin_slack (- 1) (- (81 / 400)) (207 / 2000) (23 / 100) (- (9 / 20)) (- (529 / 10000)) c0 c1 c2 c3 c4 eps"
      and hf2: "0 \<le> heyd_lin_slack 1 (49 / 2500) (91 / 1250) (- (13 / 25)) (- (7 / 50)) (169 / 625) c0 c1 c2 c3 c4 eps"
      and hf3: "0 \<le> heyd_lin_slack (- 1) (- (2401 / 10000)) (- (49 / 1250)) (2 / 25) (49 / 100) (- (4 / 625)) c0 c1 c2 c3 c4 eps"
      and hf4: "0 \<le> heyd_lin_slack 1 (1 / 4) (- (7 / 200)) (7 / 100) (- (1 / 2)) (49 / 10000) c0 c1 c2 c3 c4 eps"
      and hf5: "0 \<le> heyd_lin_slack (- 1) (- (9 / 400)) (3 / 40) (- (1 / 2)) (3 / 20) (- (1 / 4)) c0 c1 c2 c3 c4 eps"
  shows "eps_kryo_80k \<le> eps"
proof -
  have h_dual:
    "(1035210961 / 11848506368) * (9 / 2500)
     + (37858483 / 370265824) * (- (529 / 10000))
     + (1110978965 / 11848506368) * (169 / 625)
     + (1003829485 / 2962126592) * (- (4 / 625))
     + (1889031629 / 5924253184) * (49 / 10000)
     + (174365947 / 2962126592) * (- (1 / 4)) \<le> eps"
    by (rule farkas_6pt_heydemann_weak_duality[
          of "1035210961 / 11848506368" "37858483 / 370265824" "1110978965 / 11848506368" "1003829485 / 2962126592" "1889031629 / 5924253184" "174365947 / 2962126592",
          OF _ _ _ _ _ _ _ _ _ _ _ _ hf0 hf1 hf2 hf3 hf4 hf5],
        simp_all)
  have h_eq:
    "(1035210961 / 11848506368) * (9 / 2500)
     + (37858483 / 370265824) * (- (529 / 10000))
     + (1110978965 / 11848506368) * (169 / 625)
     + (1003829485 / 2962126592) * (- (4 / 625))
     + (1889031629 / 5924253184) * (49 / 10000)
     + (174365947 / 2962126592) * (- (1 / 4)) = eps_kryo_80k"
    unfolding eps_kryo_80k_def by simp
  show ?thesis
    using h_dual unfolding h_eq .
qed

(* 3. Kompakte Vorbedingungs-Schranken fuer Schicht 3 *)
lemma kryo_80k_bridge_guards:
  shows "0 < reg_enc_c0 reg_kryo_80k"
    and "0 < heyd_disc reg_kryo_80k"
    and "4 < heyd_disc reg_kryo_80k"
    and "1 < - reg_enc_c1 reg_kryo_80k"
    and "reg_enc_c2 reg_kryo_80k \<noteq> 0"
  unfolding reg_kryo_80k_def heyd_disc_def
            c0_kryo_80k_def c1_kryo_80k_def c2_kryo_80k_def
  by (simp_all add: power2_eq_square)

end
