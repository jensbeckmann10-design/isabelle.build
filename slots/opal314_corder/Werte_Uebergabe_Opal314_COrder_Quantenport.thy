theory Werte_Uebergabe_Opal314_COrder_Quantenport
  imports Complex_Main
begin

(* =========================================================================
   SCHICHT 2 (STANDALONE-SUBSLOT OPAL-314-A): C-ORDER-QUBIT-REGISTERLEITER
   (N = 2..5, sd_4_1: 18 -> 26), DREIPFADIGE LANDAUER-G0-QUANTENPORT-BRUECKE
   & ERWEITERTER DEMUX 2 (corder_retract D=30, S=6 fuer cyc div 6 / 5+1-Scan).
   Koexistiert konfliktfrei mit Werte_Uebergabe_Register_2B_Quantenport.thy.
   Reines 7-Bit-ASCII auf Complex_Main (annahmenfrei, Isar-rein, kein Plus-Kombinator).
   ========================================================================= *)

record register_2b_quantenport =
  r2b_d_co_m          :: real
  r2b_d_ir_m          :: real
  r2b_theta_sh_eff    :: real
  r2b_l_active_spot_m :: real
  r2b_abs_is_mev      :: real
  r2b_bg4_witness     :: nat

definition reg_2b_opal_314_a :: register_2b_quantenport where
  "reg_2b_opal_314_a = \<lparr>
     r2b_d_co_m          = 19 / 20000000000,
     r2b_d_ir_m          = 1 / 250000000,
     r2b_theta_sh_eff    = 21 / 200,
     r2b_l_active_spot_m = 3 / 5000,
     r2b_abs_is_mev      = 25 / 2,
     r2b_bg4_witness     = 10 \<rparr>"

(* --- 1. C-Order-Registerleiter (Row-Major Strides) & sd_4_1-Zeugen --- *)

definition c_order_embed_stride :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "c_order_embed_stride stride bg bit_b =
     (bg div stride) * (2 * stride) + bit_b * stride + (bg mod stride)"

definition sd_4_1 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sd_4_1 bg4 bit_b = c_order_embed_stride 8 bg4 bit_b"

lemma c_order_ladder_witnesses_N2_to_N5:
  shows "(2 :: nat) < 2 ^ 2"
    and "(6 :: nat) < 2 ^ 3"
    and "(11 :: nat) < 2 ^ 4"
    and "(26 :: nat) < 2 ^ 5"
    and "sd_4_1 10 0 = 18"
    and "sd_4_1 10 1 = 26"
    and "sd_4_1 10 1 - sd_4_1 10 0 = 8"
  unfolding sd_4_1_def c_order_embed_stride_def
  by simp_all

lemma c_order_embed_bit_separation:
  fixes stride bg :: nat
  assumes hs: "0 < stride"
  shows "c_order_embed_stride stride bg 1 = c_order_embed_stride stride bg 0 + stride"
    and "c_order_embed_stride stride bg 0 \<noteq> c_order_embed_stride stride bg 1"
proof -
  show h_diff:
    "c_order_embed_stride stride bg 1 = c_order_embed_stride stride bg 0 + stride"
    unfolding c_order_embed_stride_def by simp
  show "c_order_embed_stride stride bg 0 \<noteq> c_order_embed_stride stride bg 1"
    using hs unfolding h_diff by linarith
qed

(* --- 2. Dreipfadige Landauer-G0-Quantenport-Bruecke & Doppel-1/hbar-Guard --- *)

definition landauer_g0 :: "real \<Rightarrow> real \<Rightarrow> real" where
  "landauer_g0 e_ch hbar_val = (e_ch ^ 2) / (pi * hbar_val)"

definition klitzing_rk :: "real \<Rightarrow> real \<Rightarrow> real" where
  "klitzing_rk e_ch hbar_val = (2 * pi * hbar_val) / (e_ch ^ 2)"

definition j_spin_path1_hbar :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "j_spin_path1_hbar delta_e a_cell hbar_val e_ch =
     ((delta_e / a_cell) / hbar_val) * e_ch"

definition j_spin_path2_g0 :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "j_spin_path2_g0 delta_e a_cell hbar_val e_ch =
     (pi * landauer_g0 e_ch hbar_val * (delta_e / e_ch)) / a_cell"

definition j_spin_path3_rk :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "j_spin_path3_rk delta_e a_cell hbar_val e_ch =
     ((2 * pi * (delta_e / e_ch)) / klitzing_rk e_ch hbar_val) / a_cell"

theorem landauer_quantenport_three_path_identity:
  fixes delta_e a_cell hbar_val e_ch :: real
  assumes ha: "0 < a_cell"
    and hh: "0 < hbar_val"
    and he: "0 < e_ch"
  shows "j_spin_path2_g0 delta_e a_cell hbar_val e_ch
         = j_spin_path1_hbar delta_e a_cell hbar_val e_ch"
    and "j_spin_path3_rk delta_e a_cell hbar_val e_ch
         = j_spin_path1_hbar delta_e a_cell hbar_val e_ch"
    and "(delta_e \<noteq> 0 \<and> hbar_val \<noteq> 1) \<Longrightarrow>
         (j_spin_path1_hbar delta_e a_cell hbar_val e_ch) / hbar_val
         \<noteq> j_spin_path2_g0 delta_e a_cell hbar_val e_ch"
proof -
  have ha_neq: "a_cell \<noteq> 0" using ha by linarith
  have hh_neq: "hbar_val \<noteq> 0" using hh by linarith
  have he_neq: "e_ch \<noteq> 0" using he by linarith
  have hpi_neq: "(pi :: real) \<noteq> 0" using pi_gt_zero by linarith

  show h21:
    "j_spin_path2_g0 delta_e a_cell hbar_val e_ch
     = j_spin_path1_hbar delta_e a_cell hbar_val e_ch"
    unfolding j_spin_path2_g0_def j_spin_path1_hbar_def landauer_g0_def
    using ha_neq hh_neq he_neq hpi_neq
    by (simp add: power2_eq_square field_simps)

  show "j_spin_path3_rk delta_e a_cell hbar_val e_ch
        = j_spin_path1_hbar delta_e a_cell hbar_val e_ch"
    unfolding j_spin_path3_rk_def j_spin_path1_hbar_def klitzing_rk_def
    using ha_neq hh_neq he_neq hpi_neq
    by (simp add: power2_eq_square field_simps)

  show "(delta_e \<noteq> 0 \<and> hbar_val \<noteq> 1) \<Longrightarrow>
        (j_spin_path1_hbar delta_e a_cell hbar_val e_ch) / hbar_val
        \<noteq> j_spin_path2_g0 delta_e a_cell hbar_val e_ch"
  proof -
    assume h_nd: "delta_e \<noteq> 0 \<and> hbar_val \<noteq> 1"
    have hde_neq: "delta_e \<noteq> 0" using h_nd by simp
    have hh_not1: "hbar_val \<noteq> 1" using h_nd by simp
    have hj1_neq: "j_spin_path1_hbar delta_e a_cell hbar_val e_ch \<noteq> 0"
      unfolding j_spin_path1_hbar_def
      using hde_neq ha_neq hh_neq he_neq by simp
    show "(j_spin_path1_hbar delta_e a_cell hbar_val e_ch) / hbar_val
          \<noteq> j_spin_path2_g0 delta_e a_cell hbar_val e_ch"
      unfolding h21 using hj1_neq hh_neq hh_not1 by (simp add: field_simps)
  qed
qed

(* --- 3. Erweiterter Demux 2: C-Order-Retrakt (D=30, S=6) & Kanal-Interpreter --- *)

locale corder_retract =
  fixes D :: nat and S :: nat
    and encode :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and decode_ab :: "nat \<Rightarrow> nat"
    and decode_sp :: "nat \<Rightarrow> nat"
  assumes enc_bound: "\<And>r s. \<lbrakk>r < 4; s < S\<rbrakk> \<Longrightarrow> encode r s < D"
    and left_inv_ab: "\<And>r s. \<lbrakk>r < 4; s < S\<rbrakk> \<Longrightarrow> decode_ab (encode r s) = r"
    and left_inv_sp: "\<And>r s. \<lbrakk>r < 4; s < S\<rbrakk> \<Longrightarrow> decode_sp (encode r s) = s"

definition interp_values_in_order :: "(nat \<Rightarrow> 'a) \<Rightarrow> nat list \<Rightarrow> 'a list" where
  "interp_values_in_order f ks = map f ks"

lemma interp_values_in_order_cong:
  assumes "\<And>k. k \<in> set ks \<Longrightarrow> f k = g k"
  shows "interp_values_in_order f ks = interp_values_in_order g ks"
  unfolding interp_values_in_order_def
  by (rule map_cong[OF refl assms])

definition demux2_frame_idx :: "nat \<Rightarrow> nat" where
  "demux2_frame_idx cyc = cyc div 6"

definition demux2_sub_takt :: "nat \<Rightarrow> nat" where
  "demux2_sub_takt cyc = cyc mod 6"

definition demux2_opt_encode :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "demux2_opt_encode r s = 4 * s + r"

definition demux2_opt_decode_ab :: "nat \<Rightarrow> nat" where
  "demux2_opt_decode_ab i = i mod 4"

definition demux2_opt_decode_sp :: "nat \<Rightarrow> nat" where
  "demux2_opt_decode_sp i = i div 4"

definition demux2_ks_opt_takt :: "nat \<Rightarrow> nat list" where
  "demux2_ks_opt_takt s =
     [demux2_opt_encode 0 s, demux2_opt_encode 1 s,
      demux2_opt_encode 2 s, demux2_opt_encode 3 s]"

definition demux2_ks_s4_5plus1 :: "nat list" where
  "demux2_ks_s4_5plus1 = [24, 25, 26, 27, 28, 29]"

definition demux2_write_s4_ext ::
  "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real)"
where
  "demux2_write_s4_ext buf s4_6 i =
     (if 24 \<le> i \<and> i < 30 then s4_6 (i - 24) else buf i)"

interpretation demux2_retract_30_6: corder_retract
  where D = "30" and S = "6"
    and encode = "demux2_opt_encode"
    and decode_ab = "demux2_opt_decode_ab"
    and decode_sp = "demux2_opt_decode_sp"
proof (unfold_locales)
  fix r s :: nat assume hr: "r < 4" and hs: "s < 6"
  show "demux2_opt_encode r s < 30"
    unfolding demux2_opt_encode_def using hr hs by linarith
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 6"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5" using hs by linarith
  show "demux2_opt_decode_ab (demux2_opt_encode r s) = r"
    using hrc hsc
    by (elim disjE) (simp_all add: demux2_opt_decode_ab_def demux2_opt_encode_def)
next
  fix r s :: nat assume hr: "r < 4" and hs: "s < 6"
  have hrc: "r = 0 \<or> r = 1 \<or> r = 2 \<or> r = 3" using hr by linarith
  have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5" using hs by linarith
  show "demux2_opt_decode_sp (demux2_opt_encode r s) = s"
    using hrc hsc
    by (elim disjE) (simp_all add: demux2_opt_decode_sp_def demux2_opt_encode_def)
qed

theorem demux2_cyc_div6_and_s4_quarz_shielding:
  fixes cyc s :: nat
    and buf s4_6 :: "nat \<Rightarrow> real"
  shows "demux2_sub_takt cyc < 6"
    and "6 * demux2_frame_idx cyc + demux2_sub_takt cyc = cyc"
    and "s < 6 \<Longrightarrow>
         interp_values_in_order (demux2_write_s4_ext buf s4_6) (demux2_ks_opt_takt s)
         = interp_values_in_order buf (demux2_ks_opt_takt s)"
    and "interp_values_in_order (demux2_write_s4_ext buf s4_6) demux2_ks_s4_5plus1
         = [s4_6 0, s4_6 1, s4_6 2, s4_6 3, s4_6 4, s4_6 5]"
proof -
  show "demux2_sub_takt cyc < 6"
    unfolding demux2_sub_takt_def by simp
  show "6 * demux2_frame_idx cyc + demux2_sub_takt cyc = cyc"
    unfolding demux2_frame_idx_def demux2_sub_takt_def by simp
  show "s < 6 \<Longrightarrow>
        interp_values_in_order (demux2_write_s4_ext buf s4_6) (demux2_ks_opt_takt s)
        = interp_values_in_order buf (demux2_ks_opt_takt s)"
  proof -
    assume hs: "s < 6"
    have hsc: "s = 0 \<or> s = 1 \<or> s = 2 \<or> s = 3 \<or> s = 4 \<or> s = 5" using hs by linarith
    have h_eq: "\<And>k. k \<in> set (demux2_ks_opt_takt s) \<Longrightarrow>
                demux2_write_s4_ext buf s4_6 k = buf k"
    proof -
      fix k :: nat
      assume hk: "k \<in> set (demux2_ks_opt_takt s)"
      have hk_lt: "k < 24"
        using hsc hk unfolding demux2_ks_opt_takt_def demux2_opt_encode_def by auto
      show "demux2_write_s4_ext buf s4_6 k = buf k"
        using hk_lt unfolding demux2_write_s4_ext_def by simp
    qed
    show "interp_values_in_order (demux2_write_s4_ext buf s4_6) (demux2_ks_opt_takt s)
          = interp_values_in_order buf (demux2_ks_opt_takt s)"
      by (rule interp_values_in_order_cong[OF h_eq])
  qed
  show "interp_values_in_order (demux2_write_s4_ext buf s4_6) demux2_ks_s4_5plus1
        = [s4_6 0, s4_6 1, s4_6 2, s4_6 3, s4_6 4, s4_6 5]"
    unfolding interp_values_in_order_def demux2_ks_s4_5plus1_def demux2_write_s4_ext_def
    by simp
qed

end
