import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2L2A

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

set_option maxHeartbeats 800000 in
lemma l2_det_implication {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ))
    (hkp_L : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hqb : QBlkProps K k)
    (hbb : (∀ e : BlkIdx K, ((K ^ 2 : ℕ) : ℝ) ≤ (mBlk K e : ℝ) ∧ (mBlk K e : ℝ) ≤ 9 * ((K ^ 2 : ℕ) : ℝ)) ∧
      (∀ e : BlkIdx K, |sgnBlk K e| = 1) ∧ Function.Injective (mBlk K))
    (K0 : ℕ) (hK0_ge : 1000 ≤ K0)
    (h2K0_lo : ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/5) / 2 < (2 : ℝ) ^ K0)
    (hu_range : ∀ e : BlkIdx K, 0 ≤ Real.log ((mBlk K e : ℝ) / ((K ^ 2 : ℕ) : ℝ)) / 4 ∧ Real.log ((mBlk K e : ℝ) / ((K ^ 2 : ℕ) : ℝ)) / 4 < 1)
    (uBin : (d : ℕ) → BlkIdx K → Fin (2 ^ d))
    (huBin_val : ∀ d e, (uBin d e).val = ⌊(2 : ℝ) ^ d * (Real.log ((mBlk K e : ℝ) / ((K ^ 2 : ℕ) : ℝ)) / 4)⌋₊)
    (bReal : ℕ → ℝ → ℕ)
    (hbReal_eq : ∀ d x, bReal d x = ⌊(2 : ℝ) ^ d * x⌋₊)
    (hb_half : ∀ (d : ℕ) (x : ℝ), 1 ≤ d → 0 ≤ x → bReal d x / 2 = bReal (d - 1) x)
    (hQ_sum : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * (MBlk K k : ℝ))
    (hv0_bd : ∀ d ≤ K0, ∀ j : ℕ, ∑ e ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val = j), qBlk K k e ≤ 4000 * (MBlk K k : ℝ) / (2 : ℝ) ^ d)
    (hN_L10 : (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 10 ≤ ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/100))
    (hc0_inv_le_L : 1 / (tIntBlk k 2 0 / uCutBlk k) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (ω : BlkIdx K → Bool)
    (hna : ¬(((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) * ((tIntBlk k 2 0 / uCutBlk k) / 8) ≤
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω|))
    (hnd : ¬(∃ d ∈ Finset.Icc 1 K0, ∃ jd ∈ Finset.range (2 ^ (d + 1)),
      ∃ (p1 p2 : Fin 2) (s1 s2 : Bool),
        ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) * ((tIntBlk k 2 0 / uCutBlk k) / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
               ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                 J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0|))
    (hnb1 : ¬(∃ j ∈ Finset.range (2 ^ (K0 + 1)),
      ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) * ((tIntBlk k 2 0 / uCutBlk k) / 128) ≤
        |∑ e1 : BlkIdx K, (∑ e2 ∈ Finset.univ.filter (fun e2 : BlkIdx K => e2 ≠ e1 ∧ (uBin K0 e1).val + (uBin K0 e2).val = j), qBlk K k e2) * etaE (qBlk K k) e1 ω|))
    (hnb2 : ¬(∃ j ∈ Finset.range (2 ^ (K0 + 1)),
      ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) * ((tIntBlk k 2 0 / uCutBlk k) / 64) ≤
        |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
               J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
          then ∏ e ∈ J, etaE (qBlk K k) e ω else 0|)) :
    ¬∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * ((K ^ 2 : ℕ) : ℝ) ^ 2⌋₊,
      tIntBlk k 2 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
        |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
            ∏ e ∈ J, etaE (qBlk K k) e ω| := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  set M : ℝ := (MBlk K k : ℝ)
  have hM_le : M ≤ kp * N ^ ((1:ℝ)/50) / L := hqb.hM_le
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hb.hN_pos _)) (by linarith)) hqb.hM_lo
  set c0 : ℝ := tIntBlk k 2 0 / uCutBlk k
  have hc0_pos : 0 < c0 := div_pos (by unfold tIntBlk; have := etaScaleBlk_pos k; positivity) (lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k))
  let w_bd : ℕ → BlkIdx K → ℝ := fun j e1 => ∑ e2 ∈ Finset.univ.filter (fun e2 : BlkIdx K => e2 ≠ e1 ∧ (uBin K0 e1).val + (uBin K0 e2).val = j), qBlk K k e2
  rintro ⟨n, hnI, hbig⟩
  have hn_hi : (n : ℝ) ≤ uCutBlk k * N ^ 2 :=
    (by exact_mod_cast (Finset.mem_Icc.mp hnI).2 : (n : ℝ) ≤ ⌊uCutBlk k * N ^ 2⌋₊).trans
      (Nat.floor_le (by have := uCutBlk_ge1 k; positivity))
  have hn_lo : N ^ 2 ≤ (n : ℝ) := by
    by_contra hlt; push Not at hlt
    have hz : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
          ∏ e ∈ J, etaE (qBlk K k) e ω = 0 := Finset.sum_eq_zero fun J hJ => by
      have hm_ge : N ^ 2 ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; calc N ^ 2 = ∏ _e ∈ J, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
          _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
      rw [Nat.floor_eq_zero.mpr ((div_lt_one (lt_of_lt_of_le (pow_pos hb.hN_pos 2) hm_ge)).mpr (lt_of_lt_of_le hlt hm_ge))]; simp
    rw [hz, abs_zero, mul_zero] at hbig
    have : 0 < tIntBlk k 2 0 / 2 := by unfold tIntBlk; have := etaScaleBlk_pos k; positivity
    linarith
  have hfl_decomp : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
      (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) =
      ∑ j ∈ Finset.Icc 1 ⌊uCutBlk k⌋₊, if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ) then (1 : ℝ) else 0 := fun J hJ => by
    have hm_ge : N ^ 2 ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]; calc N ^ 2 = ∏ _e ∈ J, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
        _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
    have hm_pos : (0 : ℝ) < (J.prod (mBlk K) : ℕ) := lt_of_lt_of_le (pow_pos hb.hN_pos 2) hm_ge
    have hle_J : ⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ ≤ ⌊uCutBlk k⌋₊ :=
      Nat.floor_mono ((div_le_iff₀ hm_pos).mpr (hn_hi.trans (mul_le_mul_of_nonneg_left hm_ge (by linarith [uCutBlk_ge1 k]))))
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 ⌊uCutBlk k⌋₊).filter (fun j : ℕ => ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ)) =
        Finset.Icc 1 ⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1j, _⟩, hle⟩
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast h1j
        exact ⟨h1j, Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by have := (le_div_iff₀ hj_pos).mp hle; linarith))⟩
      · rintro ⟨h1j, hjf⟩
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast h1j
        have hjm := (le_div_iff₀ hm_pos).mp ((by exact_mod_cast hjf : (j:ℝ) ≤ _).trans (Nat.floor_le (by positivity)))
        exact ⟨⟨h1j, hjf.trans hle_J⟩, (le_div_iff₀ hj_pos).mpr (by linarith)⟩
    rw [show (∑ j ∈ (Finset.Icc 1 ⌊uCutBlk k⌋₊).filter (fun j : ℕ => ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ)), (1 : ℝ)) =
      ((Finset.Icc 1 ⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊).card : ℝ) by
        rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one],
      Nat.card_Icc, Nat.add_sub_cancel]
  have hslice_bd : ∀ y : ℝ, N ^ 2 ≤ y → y < 81 * N ^ 2 →
      |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y
        then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0| ≤
      (7 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0 := fun y hy_lo hy_hi => by
    set t : ℝ := Real.log (y / N ^ 2) / 4
    have ht_nn : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div (pow_pos hb.hN_pos 2)).mpr hy_lo)) (by norm_num)
    have ht_lt2 : t < 2 := by
      dsimp only [t]; rw [div_lt_iff₀ (by norm_num)]
      have h81 : (81 : ℝ) < Real.exp 8 := by
        have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 8 by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      exact (Real.log_lt_iff_lt_exp (div_pos (lt_of_lt_of_le (pow_pos hb.hN_pos 2) hy_lo) (pow_pos hb.hN_pos 2))).mpr
        (by rw [show (2 : ℝ) * 4 = 8 by norm_num]; exact ((div_lt_iff₀ (pow_pos hb.hN_pos 2)).mpr hy_hi).trans h81)
    have hjt_lt : ∀ d : ℕ, bReal d t < 2 ^ (d + 1) := fun d => by
      rw [hbReal_eq]; exact (Nat.floor_lt (by positivity)).mpr (by push_cast; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d])
    let uReal : BlkIdx K → ℝ := fun e => Real.log ((mBlk K e : ℝ) / N) / 4
    have huBin_b : ∀ d e, (uBin d e).val = bReal d (uReal e) := fun d e => by
      rw [huBin_val, hbReal_eq]
    have hle_iff : ∀ e1 e2 : BlkIdx K, (((e1, e2).1 |> mBlk K : ℕ) * (mBlk K e2 : ℕ) : ℝ) ≤ y ↔ uReal e1 + uReal e2 ≤ t := fun e1 e2 => by
      have h1 : (0 : ℝ) < mBlk K e1 := lt_of_lt_of_le hb.hN_pos (hbb.1 e1).1
      have h2 : (0 : ℝ) < mBlk K e2 := lt_of_lt_of_le hb.hN_pos (hbb.1 e2).1
      dsimp only [uReal, t]
      have hsum : Real.log ((mBlk K e1 : ℝ) / N) / 4 + Real.log ((mBlk K e2 : ℝ) / N) / 4 =
          Real.log (((mBlk K e1 : ℝ) * (mBlk K e2 : ℝ)) / N ^ 2) / 4 := by
        rw [← add_div, ← Real.log_mul (div_pos h1 hb.hN_pos).ne' (div_pos h2 hb.hN_pos).ne']; congr 2; ring
      rw [hsum, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4),
        Real.log_le_log_iff (div_pos (mul_pos h1 h2) (pow_pos hb.hN_pos 2)) (div_pos (lt_of_lt_of_le (pow_pos hb.hN_pos 2) hy_lo) (pow_pos hb.hN_pos 2)),
        div_le_div_iff_of_pos_right (pow_pos hb.hN_pos 2)]
    let insideJ : ℕ → Finset (BlkIdx K) → Prop := fun d J => ∑ e ∈ J, (uBin d e).val + 2 ≤ bReal d t
    have hinside_0 : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, ¬insideJ 0 J := fun J hJ => by
      dsimp only [insideJ]
      have h0 : bReal 0 t < 2 := by simpa using hjt_lt 0
      omega
    have hinside_mono : ∀ d J, J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2 →
        1 ≤ d → insideJ (d - 1) J → insideJ d J := fun d J hJ hd h => by
      dsimp only [insideJ] at h ⊢
      have hu_h : ∀ e, (uBin d e).val / 2 = (uBin (d - 1) e).val := fun e => by
        rw [huBin_b d e, huBin_b (d - 1) e]; exact hb_half d (uReal e) hd (hu_range e).1
      have ht_h : bReal d t / 2 = bReal (d - 1) t := hb_half d t hd ht_nn
      obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
      rw [Finset.sum_pair hne] at h ⊢; have := hu_h e1; have := hu_h e2; omega
    have hinside_imp : ∀ d J, J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2 →
        insideJ d J → ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y := fun d J hJ hin => by
      obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
      rw [Finset.prod_pair hne]; push_cast; rw [hle_iff e1 e2]
      dsimp only [insideJ] at hin; rw [Finset.sum_pair hne] at hin
      have h1 : (2 : ℝ) ^ d * uReal e1 < ((uBin d e1).val : ℝ) + 1 := by rw [huBin_val]; exact Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ^ d * uReal e2 < ((uBin d e2).val : ℝ) + 1 := by rw [huBin_val]; exact Nat.lt_floor_add_one _
      have h3 : (bReal d t : ℝ) ≤ (2 : ℝ) ^ d * t := by rw [hbReal_eq]; exact Nat.floor_le (by positivity)
      have hsum_r : ((uBin d e1).val : ℝ) + ((uBin d e2).val : ℝ) + 2 ≤ (bReal d t : ℝ) := by exact_mod_cast hin
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) d]
    let S_int : ℝ := ∑ d ∈ Finset.Icc 1 K0, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
      if insideJ d J ∧ ¬insideJ (d - 1) J then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0
    let S_bnd : ℝ := ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
      if ¬insideJ K0 J ∧ ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0
    have hsplit_y : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0) =
        S_int + S_bnd := by
      dsimp only [S_int, S_bnd]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J hJ => ?_
      by_cases hinK : insideJ K0 J
      · have hyJ := hinside_imp K0 J hJ hinK
        rw [ite_eq_left hyJ, ite_eq_right (fun h => h.1 hinK), add_zero]
        have hex : ∃ d ∈ Finset.Icc 1 K0, insideJ d J ∧ ¬insideJ (d - 1) J := by
          let S := (Finset.Icc 1 K0).filter (fun d => insideJ d J)
          have hKne : S.Nonempty := ⟨K0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hinK⟩⟩
          let d0 := S.min' hKne
          have hd0m := Finset.mem_filter.mp (Finset.min'_mem S hKne)
          refine ⟨d0, hd0m.1, hd0m.2, ?_⟩
          by_cases h1 : d0 = 1
          · rw [h1]; exact hinside_0 J hJ
          · intro hprev
            have hd0m1 : 1 ≤ d0 - 1 := by
              have := (Finset.mem_Icc.mp hd0m.1).1; omega
            have hle := Finset.min'_le S (d0 - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0m1, by have := (Finset.mem_Icc.mp hd0m.1).2; omega⟩, hprev⟩)
            exact not_le_of_gt (Nat.sub_lt (by have := (Finset.mem_Icc.mp hd0m.1).1; omega) Nat.one_pos) hle
        obtain ⟨d0, hd0, hok⟩ := hex
        have hd01 : 1 ≤ d0 := (Finset.mem_Icc.mp hd0).1
        rw [Finset.sum_eq_single d0 (fun d hd hne => ite_eq_right fun hd' => by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm : insideJ (d0 - 1) J := by
              have : ∀ n, d ≤ n → insideJ n J := fun n hdn => by
                induction n with
                | zero => omega
                | succ n' ihn =>
                  by_cases hdn' : d ≤ n'
                  · exact hinside_mono (n' + 1) J hJ (by omega) (ihn hdn')
                  · have : d = n' + 1 := by omega
                    subst this; exact hd'.1
              exact this (d0 - 1) (by omega)
            exact hok.2 hm
          · have hm : insideJ (d - 1) J := by
              have : ∀ n, d0 ≤ n → insideJ n J := fun n hdn => by
                induction n with
                | zero => omega
                | succ n' ihn =>
                  by_cases hdn' : d0 ≤ n'
                  · exact hinside_mono (n' + 1) J hJ (by omega) (ihn hdn')
                  · have : d0 = n' + 1 := by omega
                    subst this; exact hok.1
              exact this (d - 1) (by omega)
            exact hd'.2 hm) (fun h => absurd hd0 h), ite_eq_left hok]
      · rw [Finset.sum_eq_zero fun d hd => ite_eq_right fun h => hinK (by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have : ∀ n, d ≤ n → insideJ n J := fun n hdn => by
            induction n with
            | zero => omega
            | succ n' ihn =>
              by_cases hdn' : d ≤ n'
              · exact hinside_mono (n' + 1) J hJ (by omega) (ihn hdn')
              · have : d = n' + 1 := by omega
                subst this; exact h.1
          exact this K0 (Finset.mem_Icc.mp hd).2), zero_add]
        by_cases hyJ : ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y
        · rw [ite_eq_left hyJ, ite_eq_left ⟨hinK, hyJ⟩]
        · rw [ite_eq_right hyJ, ite_eq_right (fun h => hyJ h.2)]
    have hSint_bd : |S_int| ≤ (1 / 8 : ℝ) * N ^ ((1:ℝ)/50) * c0 := by
      have hstep_d : ∀ d ∈ Finset.Icc 1 K0,
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if insideJ d J ∧ ¬insideJ (d - 1) J then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0| ≤
          32 * (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2))) := fun d hd => by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        set jt : ℕ := bReal d t
        have hjt : jt < 2 ^ (d + 1) := hjt_lt d
        let S_part := fun (jd : ℕ) (p1 p2 : Fin 2) (s1 s2 : Bool) =>
          ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
               ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                 J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
            then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0
        let valid := fun (jd : ℕ) (p1 p2 : Fin 2) =>
          p1.val + p2.val ≤ jd ∧ jd + 2 ≤ jt ∧ jt ≤ jd + 3 ∧ jt / 2 < (jd - p1.val - p2.val) / 2 + 2
        let jSet : Finset ℕ := (Finset.range (2 ^ (d + 1))).filter (fun jd => jd + 2 ≤ jt ∧ jt ≤ jd + 3)
        have hcard_j : jSet.card ≤ 2 := by
          have hsub : jSet ⊆ {jt - 3, jt - 2} := fun jd hjd => by
            have ⟨_, h1, h2⟩ := Finset.mem_filter.mp hjd; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        have hrew_d : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            (if insideJ d J ∧ ¬insideJ (d - 1) J then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0) =
            ∑ jd ∈ jSet, ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool,
              if valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) then S_part jd p1 p2 s1 s2 else 0 := by
          -- Exact ordered-pair assignment: pick (e1, e2) with (p1 < p2) ∨ (p1 = p2 ∧ (s1 ≤ s2))
          -- Simpler: use factor 1/2 over ALL (p1, p2, s1, s2) and take absolute value with ≤ 32 (half of 64)!
          -- Wait: let's check multiplicity! If (p1, s1) ≠ (p2, s2), J = {e1, e2} appears TWICE (as (e1, e2) and (e2, e1));
          -- if (p1, s1) = (p2, s2), J appears ONCE! So use strict order `p1 < p2 ∨ (p1 = p2 ∧ (!s1 || s2))`!
          have hsum_eq : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              (∑ jd ∈ jSet, ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool,
                if valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) ∧
                  ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                  ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                    J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
                then (1 : ℝ) else 0) = if insideJ d J ∧ ¬insideJ (d - 1) J then 1 else 0 := fun J hJ => by
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
            set jd0 := (uBin d x).val + (uBin d y).val
            have hiff_in : (insideJ d {x, y} ∧ ¬insideJ (d - 1) {x, y}) ↔
                (jd0 + 2 ≤ jt ∧ jt ≤ jd0 + 3 ∧ jt / 2 < ((uBin d x).val / 2 + (uBin d y).val / 2) + 2) := by
              have hx_h : (uBin (d - 1) x).val = (uBin d x).val / 2 := by
                rw [huBin_b d x, huBin_b (d - 1) x]; exact (hb_half d (uReal x) hd1 (hu_range x).1).symm
              have hy_h : (uBin (d - 1) y).val = (uBin d y).val / 2 := by
                rw [huBin_b d y, huBin_b (d - 1) y]; exact (hb_half d (uReal y) hd1 (hu_range y).1).symm
              have ht_h : bReal (d - 1) t = bReal d t / 2 := (hb_half d t hd1 ht_nn).symm
              dsimp only [insideJ]; rw [Finset.sum_pair hxy, Finset.sum_pair hxy, hx_h, hy_h, ht_h]
              dsimp only [jd0, jt]; omega
            let key : BlkIdx K → ℕ × Bool := fun e => ((uBin d e).val % 2, decide (0 < sgnBlk K e))
            have hord : ∃ e1 e2, ({e1, e2} : Finset (BlkIdx K)) = {x, y} ∧
                ((uBin d e1).val % 2 < (uBin d e2).val % 2 ∨
                  ((uBin d e1).val % 2 = (uBin d e2).val % 2 ∧ (decide (0 < sgnBlk K e1) = false ∨ decide (0 < sgnBlk K e2) = true))) := by
              by_cases h1 : (uBin d x).val % 2 < (uBin d y).val % 2
              · exact ⟨x, y, rfl, Or.inl h1⟩
              by_cases h2 : (uBin d y).val % 2 < (uBin d x).val % 2
              · exact ⟨y, x, Finset.pair_comm y x, Or.inl h2⟩
              have heq : (uBin d x).val % 2 = (uBin d y).val % 2 := by omega
              by_cases hs : decide (0 < sgnBlk K x) = false ∨ decide (0 < sgnBlk K y) = true
              · exact ⟨x, y, rfl, Or.inr ⟨heq, hs⟩⟩
              · have hsy : decide (0 < sgnBlk K y) = false :=
                  Bool.eq_false_iff.mpr fun hy => hs (Or.inr hy)
                exact ⟨y, x, Finset.pair_comm y x, Or.inr ⟨heq.symm, Or.inl hsy⟩⟩
            obtain ⟨e1, e2, hpair_eq, hkey_ord⟩ := hord
            have hne12 : e1 ≠ e2 := fun he => by subst he; have := (Finset.mem_powersetCard.mp (hpair_eq.symm ▸ hJ)).2; simp at this
            have hjd_eq : (uBin d e1).val + (uBin d e2).val = jd0 := by
              have := congrArg (fun S : Finset (BlkIdx K) => ∑ e ∈ S, (uBin d e).val) hpair_eq
              rwa [Finset.sum_pair hne12, Finset.sum_pair hxy] at this
            have hdiv_eq : (uBin d e1).val / 2 + (uBin d e2).val / 2 = (uBin d x).val / 2 + (uBin d y).val / 2 := by
              have := congrArg (fun S : Finset (BlkIdx K) => ∑ e ∈ S, (uBin d e).val / 2) hpair_eq
              rwa [Finset.sum_pair hne12, Finset.sum_pair hxy] at this
            set p10 : Fin 2 := ⟨(uBin d e1).val % 2, Nat.mod_lt _ (by norm_num)⟩
            set p20 : Fin 2 := ⟨(uBin d e2).val % 2, Nat.mod_lt _ (by norm_num)⟩
            set s10 : Bool := decide (0 < sgnBlk K e1)
            set s20 : Bool := decide (0 < sgnBlk K e2)
            have hdiv_p : (jd0 - p10.val - p20.val) / 2 = (uBin d x).val / 2 + (uBin d y).val / 2 := by
              rw [← hdiv_eq, ← hjd_eq]; dsimp only [p10, p20]; omega
            by_cases hcond : insideJ d {x, y} ∧ ¬insideJ (d - 1) {x, y}
            · rw [ite_eq_left hcond]
              have hinf := hiff_in.mp hcond
              have hjd0_mem : jd0 ∈ jSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinf.1, hinf.2.1⟩
              have huniq : ∀ jd p1 p2 s1 s2,
                  (valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) ∧
                    ∃ a ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                    ∃ b ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                      ({x, y} : Finset (BlkIdx K)) = {a, b} ∧ (uBin d a).val + (uBin d b).val = jd) →
                  jd = jd0 ∧ p1 = p10 ∧ p2 = p20 ∧ s1 = s10 ∧ s2 = s20 := by
                rintro jd p1 p2 s1 s2 ⟨_, hord', a, ha, b, hb, hab, hjdab⟩
                have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
                have hneab : a ≠ b := fun he => by subst he; have := (Finset.mem_powersetCard.mp (hab ▸ hJ)).2; simp at this
                have hjd_ab : jd = jd0 := by
                  have := congrArg (fun S : Finset (BlkIdx K) => ∑ e ∈ S, (uBin d e).val) hab
                  rw [Finset.sum_pair hxy, Finset.sum_pair hneab] at this; omega
                have hpair2 : ({a, b} : Finset (BlkIdx K)) = {e1, e2} := hab.symm.trans hpair_eq.symm
                have ha_m : a = e1 ∨ a = e2 := by
                  have := Finset.ext_iff.mp hpair2 a; simpa using this.mp (by simp)
                rcases ha_m with hae | hae
                · have hbe : b = e2 := by
                    have := Finset.ext_iff.mp hpair2 b
                    have hbm : b = e1 ∨ b = e2 := by simpa using this.mp (by simp)
                    exact hbm.resolve_left (fun h => hneab (hae.trans h.symm))
                  have ha1 := ha'.1; have ha2 := ha'.2; have hb1 := hb'.1; have hb2 := hb'.2
                  rw [hae] at ha1 ha2; rw [hbe] at hb1 hb2
                  exact ⟨hjd_ab, Fin.ext ha1.symm, Fin.ext hb1.symm, ha2.symm, hb2.symm⟩
                · have hbe : b = e1 := by
                    have := Finset.ext_iff.mp hpair2 b
                    have hbm : b = e1 ∨ b = e2 := by simpa using this.mp (by simp)
                    exact hbm.resolve_right (fun h => hneab (hae.trans h.symm))
                  have ha1 := ha'.1; have ha2 := ha'.2; have hb1 := hb'.1; have hb2 := hb'.2
                  rw [hae] at ha1 ha2; rw [hbe] at hb1 hb2
                  have hlt_eq : p1 = p2 ∧ s1 = s2 := by
                    rcases hord' with h1' | ⟨hp, hs⟩
                    · exfalso; rw [← ha1, ← hb1] at h1'
                      rcases hkey_ord with h2' | ⟨hp2, _⟩ <;> omega
                    · have hp' : (uBin d e1).val % 2 = (uBin d e2).val % 2 := by
                        rw [hb1, ha1, congrArg Fin.val hp]
                      refine ⟨hp, ?_⟩
                      rcases hkey_ord with h2' | ⟨_, hs2⟩
                      · exfalso; omega
                      · dsimp only [s10, s20] at hs2
                        rw [ha2, hb2] at hs2
                        rcases hs with hs1 | hs1 <;> rcases hs2 with hs2' | hs2'
                        · rw [hs1, hs2']
                        · rw [hs1] at hs2'; cases hs2'
                        · rw [hs1] at hs2'; cases hs2'
                        · rw [hs1, hs2']
                  dsimp only [p10, p20, s10, s20]
                  exact ⟨hjd_ab, Fin.ext (by rw [congrArg Fin.val hlt_eq.1, ← hb1]),
                    Fin.ext (by rw [← congrArg Fin.val hlt_eq.1, ← ha1]),
                    by rw [hlt_eq.2, ← hb2], by rw [← hlt_eq.2, ← ha2]⟩
              have hhit : valid jd0 p10 p20 ∧ (p10.val < p20.val ∨ (p10 = p20 ∧ (s10 = false ∨ s20 = true))) ∧
                  ∃ a ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p10.val ∧ decide (0 < sgnBlk K e) = s10),
                  ∃ b ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p20.val ∧ decide (0 < sgnBlk K e) = s20),
                    ({x, y} : Finset (BlkIdx K)) = {a, b} ∧ (uBin d a).val + (uBin d b).val = jd0 :=
                ⟨⟨by dsimp only [p10, p20]; rw [← hjd_eq]; omega, hinf.1, hinf.2.1, by rw [hdiv_p]; exact hinf.2.2⟩,
                  hkey_ord.imp id (fun ⟨h1, h2⟩ => ⟨Fin.ext h1, h2⟩),
                  e1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩,
                  e2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, hpair_eq.symm, hjd_eq⟩
              let g_in : ℕ → Fin 2 → Fin 2 → Bool → Bool → ℝ := fun jd p1 p2 s1 s2 =>
                if valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) ∧
                  ∃ a ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                  ∃ b ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                    ({x, y} : Finset (BlkIdx K)) = {a, b} ∧ (uBin d a).val + (uBin d b).val = jd
                then (1 : ℝ) else 0
              change ∑ jd ∈ jSet, ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, g_in jd p1 p2 s1 s2 = 1
              have hsum_single : ∀ {α : Type} (S : Finset α) (a : α) (f : α → ℝ),
                  a ∈ S → (∀ x ∈ S, x ≠ a → f x = 0) → ∑ x ∈ S, f x = f a :=
                fun S a f ha hf => Finset.sum_eq_single_of_mem a ha hf
              have hs1 : ∑ jd ∈ jSet, (∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, g_in jd p1 p2 s1 s2) =
                  ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, g_in jd0 p1 p2 s1 s2 :=
                hsum_single jSet jd0 _ hjd0_mem fun jd _ hne => Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ =>
                  Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun s2 _ => ite_eq_right fun h => hne (huniq jd p1 p2 s1 s2 h).1
              have hs2 : ∑ p1 : Fin 2, (∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, g_in jd0 p1 p2 s1 s2) =
                  ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool, g_in jd0 p10 p2 s1 s2 :=
                hsum_single Finset.univ p10 _ (Finset.mem_univ _) fun p1 _ hne => Finset.sum_eq_zero fun p2 _ =>
                  Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun s2 _ => ite_eq_right fun h => hne (huniq jd0 p1 p2 s1 s2 h).2.1
              have hs3 : ∑ p2 : Fin 2, (∑ s1 : Bool, ∑ s2 : Bool, g_in jd0 p10 p2 s1 s2) =
                  ∑ s1 : Bool, ∑ s2 : Bool, g_in jd0 p10 p20 s1 s2 :=
                hsum_single Finset.univ p20 _ (Finset.mem_univ _) fun p2 _ hne => Finset.sum_eq_zero fun s1 _ =>
                  Finset.sum_eq_zero fun s2 _ => ite_eq_right fun h => hne (huniq jd0 p10 p2 s1 s2 h).2.2.1
              have hs4 : ∑ s1 : Bool, (∑ s2 : Bool, g_in jd0 p10 p20 s1 s2) =
                  ∑ s2 : Bool, g_in jd0 p10 p20 s10 s2 :=
                hsum_single Finset.univ s10 _ (Finset.mem_univ _) fun s1 _ hne => Finset.sum_eq_zero fun s2 _ =>
                  ite_eq_right fun h => hne (huniq jd0 p10 p20 s1 s2 h).2.2.2.1
              have hs5 : ∑ s2 : Bool, g_in jd0 p10 p20 s10 s2 = g_in jd0 p10 p20 s10 s20 :=
                hsum_single Finset.univ s20 _ (Finset.mem_univ _) fun s2 _ hne =>
                  ite_eq_right fun h => hne (huniq jd0 p10 p20 s10 s2 h).2.2.2.2
              exact (((hs1.trans hs2).trans hs3).trans hs4).trans (hs5.trans (ite_eq_left hhit))
            · rw [ite_eq_right hcond]
              refine Finset.sum_eq_zero fun jd _ => Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ =>
                Finset.sum_eq_zero fun s1 _ => Finset.sum_eq_zero fun s2 _ => ite_eq_right ?_
              rintro ⟨hv, _, a, ha, b, hb, hab, hjdab⟩
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              have hneab : a ≠ b := fun he => by subst he; have := (Finset.mem_powersetCard.mp (hab ▸ hJ)).2; simp at this
              have hjd_eq' : jd = jd0 := by
                have := congrArg (fun S : Finset (BlkIdx K) => ∑ e ∈ S, (uBin d e).val) hab
                rw [Finset.sum_pair hxy, Finset.sum_pair hneab] at this; omega
              have hdiv_eq' : (jd - p1.val - p2.val) / 2 = (uBin d x).val / 2 + (uBin d y).val / 2 := by
                have := congrArg (fun S : Finset (BlkIdx K) => ∑ e ∈ S, (uBin d e).val / 2) hab
                rw [Finset.sum_pair hxy, Finset.sum_pair hneab] at this
                rw [this, ← hjdab, ← ha'.1, ← hb'.1]; omega
              exact hcond (hiff_in.mpr ⟨by omega, by omega, by rw [← hdiv_eq']; exact hv.2.2.2⟩)
          calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                    (if insideJ d J ∧ ¬insideJ (d - 1) J then (1:ℝ) else 0) * ((∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) :=
                Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
            _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                  ∑ jd ∈ jSet, ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool,
                    (if valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) ∧
                      ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                      ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                        J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
                     then (1:ℝ) else 0) * ((∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) :=
                Finset.sum_congr rfl fun J hJ => by
                  have h := (hsum_eq J hJ).symm
                  have h' : (if insideJ d J ∧ ¬insideJ (d - 1) J then (1:ℝ) else 0) =
                      ∑ jd ∈ jSet, ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool,
                        if valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) ∧
                          ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                          ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                            J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
                        then (1:ℝ) else 0 := by convert h
                  refine (congrArg (fun x : ℝ => x * ((∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω)) h').trans ?_
                  simp only [Finset.sum_mul]
            _ = _ := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun jd _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p1 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p2 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s1 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s2 _ => ?_
                dsimp only [S_part]; split_ifs with h
                · refine Finset.sum_congr rfl fun J _ => ?_
                  by_cases h2 : ∃ e1 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p1.val ∧ decide (0 < sgnBlk K e) = s1),
                      ∃ e2 ∈ Finset.univ.filter (fun e : BlkIdx K => (uBin d e).val % 2 = p2.val ∧ decide (0 < sgnBlk K e) = s2),
                        J = {e1, e2} ∧ (uBin d e1).val + (uBin d e2).val = jd
                  · rw [ite_eq_left ⟨h.1, h.2, h2⟩, ite_eq_left h2, one_mul]
                  · rw [ite_eq_right (fun hx => h2 hx.2.2), ite_eq_right h2, zero_mul]
                · refine Finset.sum_eq_zero fun J _ => by
                    rw [ite_eq_right (fun hx => h ⟨hx.1, hx.2.1⟩), zero_mul]
        rw [hrew_d]
        calc _ ≤ ∑ jd ∈ jSet, ∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ s1 : Bool, ∑ s2 : Bool,
                |if valid jd p1 p2 ∧ (p1.val < p2.val ∨ (p1 = p2 ∧ (s1 = false ∨ s2 = true))) then S_part jd p1 p2 s1 s2 else 0| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
                Finset.abs_sum_le_sum_abs _ _))))
          _ ≤ ∑ _jd ∈ jSet, ∑ _p1 : Fin 2, ∑ _p2 : Fin 2, ∑ _s1 : Bool, ∑ _s2 : Bool,
                (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2))) :=
              Finset.sum_le_sum fun jd hjd => Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun p2 _ =>
              Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s2 _ => by
                split_ifs
                · push Not at hnd; exact (hnd d hd jd (Finset.mem_filter.mp hjd).1 p1 p2 s1 s2).le
                · rw [abs_zero]; positivity
          _ = (jSet.card : ℝ) * 16 * (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2))) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 32 * (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2))) := by
              have hc : (jSet.card : ℝ) ≤ 2 := by exact_mod_cast hcard_j
              have hnn : 0 ≤ N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2)) := by positivity
              nlinarith
      dsimp only [S_int]
      calc _ ≤ ∑ d ∈ Finset.Icc 1 K0, 32 * (N ^ ((1:ℝ)/50) * (c0 / (256 * ((d + 1 : ℕ) : ℝ) ^ 2))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep_d)
        _ = ((1 / 8 : ℝ) * N ^ ((1:ℝ)/50) * c0) * ∑ d ∈ Finset.Icc 1 K0, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
        _ ≤ ((1 / 8 : ℝ) * N ^ ((1:ℝ)/50) * c0) * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le_one K0) (by positivity)
        _ = _ := mul_one _
    have hSbnd_bd : |S_bnd| ≤ (3 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0 := by
      set jt := bReal K0 t
      have hjt : jt < 2 ^ (K0 + 1) := hjt_lt K0
      let jSet := (Finset.range (2 ^ (K0 + 1))).filter (fun j => j + 1 = jt ∨ j = jt)
      have hcard_j : jSet.card ≤ 2 :=
        (Finset.card_le_card (s := jSet) (t := {jt - 1, jt}) fun j hj => by
          have := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega).trans Finset.card_le_two
      have hband : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          ¬insideJ K0 J ∧ ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y → ∑ e ∈ J, (uBin K0 e).val ∈ jSet := fun J hJ ⟨hnin, hyJ⟩ => by
        obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
        rw [Finset.prod_pair hne] at hyJ; push_cast at hyJ
        have hule := (hle_iff e1 e2).mp hyJ
        have h1 : ((uBin K0 e1).val : ℝ) ≤ (2 : ℝ) ^ K0 * uReal e1 := by rw [huBin_val]; exact Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) K0) (hu_range e1).1)
        have h2 : ((uBin K0 e2).val : ℝ) ≤ (2 : ℝ) ^ K0 * uReal e2 := by rw [huBin_val]; exact Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) K0) (hu_range e2).1)
        have h3 : (2 : ℝ) ^ K0 * t < (jt : ℝ) + 1 := by dsimp only [jt]; rw [hbReal_eq]; exact Nat.lt_floor_add_one _
        have hsum_le : (uBin K0 e1).val + (uBin K0 e2).val ≤ jt := by
          have hmu := mul_le_mul_of_nonneg_left hule (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K0)
          have : ((uBin K0 e1).val + (uBin K0 e2).val : ℝ) < (jt : ℝ) + 1 := by linarith
          exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast this : (uBin K0 e1).val + (uBin K0 e2).val < jt + 1))
        dsimp only [insideJ] at hnin; rw [Finset.sum_pair hne] at hnin ⊢
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have heta_abs : ∀ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤ etaE (qBlk K k) e ω + 2 * qBlk K k e := fun e => by
        dsimp only [etaE]; cases hω : ω e
        · simp only [Bool.false_eq_true, ite_false, zero_sub, abs_neg]
          rw [abs_of_nonneg (hqb.hq01 e).1]; linarith [(hqb.hq01 e).1]
        · simp only [ite_true]
          rw [abs_of_nonneg (by linarith [(hqb.hq01 e).2])]; linarith [(hqb.hq01 e).1]
      have heta_nn : ∀ e : BlkIdx K, 0 ≤ etaE (qBlk K k) e ω + 2 * qBlk K k e := fun e => (abs_nonneg _).trans (heta_abs e)
      have hS_pos : |S_bnd| ≤ ∑ j ∈ jSet, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e) else 0 := by
        dsimp only [S_bnd]
        calc _ ≤ ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                if ¬insideJ K0 J ∧ ((J.prod (mBlk K) : ℕ) : ℝ) ≤ y then ∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e) else 0 :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => by
                split_ifs
                · rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, one_mul, Finset.abs_prod]
                  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => heta_abs e
                · simp)
          _ ≤ ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                ∑ j ∈ jSet, if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e) else 0 :=
              Finset.sum_le_sum fun J hJ => by
                split_ifs with h
                · have hm := hband J hJ h
                  let gJ2 : ℕ → ℝ := fun j => if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e) else 0
                  have h1 : (∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e)) = gJ2 (∑ e ∈ J, (uBin K0 e).val) := (ite_eq_left rfl).symm
                  exact h1.le.trans (Finset.single_le_sum (f := gJ2) (fun _ _ => by dsimp only [gJ2]; split_ifs <;> [exact Finset.prod_nonneg fun e _ => heta_nn e; norm_num]) hm)
                · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact Finset.prod_nonneg fun e _ => heta_nn e; norm_num]
          _ = _ := Finset.sum_comm
      have hj_bd : ∀ j ∈ jSet, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          (if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e) else 0) ≤
          (3 / 64 : ℝ) * N ^ ((1:ℝ)/50) * c0 := fun j hj => by
        have hj_r : j ∈ Finset.range (2 ^ (K0 + 1)) := (Finset.mem_filter.mp hj).1
        have hexp : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            (if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, (etaE (qBlk K k) e ω + 2 * qBlk K k e) else 0) =
            (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
                   J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
              then ∏ e ∈ J, etaE (qBlk K k) e ω else 0) +
            2 * (∑ e1 : BlkIdx K, w_bd j e1 * etaE (qBlk K k) e1 ω) +
            4 * (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, qBlk K k e else 0) := by
          have hS1_eq : 2 * (∑ e1 : BlkIdx K, w_bd j e1 * etaE (qBlk K k) e1 ω) =
              ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                if ∑ e ∈ J, (uBin K0 e).val = j then
                  ∑ e1 ∈ J, (2 * etaE (qBlk K k) e1 ω * ∏ e2 ∈ J.erase e1, qBlk K k e2) else 0 := by
            have hpair : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                ∑ e1 ∈ J, (2 * etaE (qBlk K k) e1 ω * ∏ e2 ∈ J.erase e1, qBlk K k e2) =
                ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J
                  then 2 * qBlk K k e2 * etaE (qBlk K k) e1 ω else 0 := fun J hJ => by
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
              have hlhs : ∑ e1 ∈ ({a, b} : Finset (BlkIdx K)), (2 * etaE (qBlk K k) e1 ω * ∏ e2 ∈ ({a, b} : Finset (BlkIdx K)).erase e1, qBlk K k e2) =
                  2 * qBlk K k b * etaE (qBlk K k) a ω + 2 * qBlk K k a * etaE (qBlk K k) b ω := by
                rw [Finset.sum_pair hab,
                  show ({a, b} : Finset (BlkIdx K)).erase a = {b} from Finset.erase_insert (Finset.notMem_singleton.mpr hab),
                  show ({a, b} : Finset (BlkIdx K)).erase b = {a} by rw [Finset.pair_comm]; exact Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)]
                simp; ring
              have hrhs : ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, (if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = {a, b}
                  then 2 * qBlk K k e2 * etaE (qBlk K k) e1 ω else 0) =
                  2 * qBlk K k b * etaE (qBlk K k) a ω + 2 * qBlk K k a * etaE (qBlk K k) b ω := by
                rw [← Finset.sum_subset (show ({a, b} : Finset (BlkIdx K)) ⊆ Finset.univ from Finset.subset_univ _)
                  fun e1 _ h1 => Finset.sum_eq_zero fun e2 _ => ite_eq_right fun ⟨_, hp⟩ =>
                    h1 (by rw [← hp]; simp)]
                rw [Finset.sum_pair hab]
                congr 1
                · rw [Finset.sum_eq_single b (fun e2 _ hne => ite_eq_right fun ⟨h1, hp⟩ => by
                    have : e2 ∈ ({a, b} : Finset (BlkIdx K)) := by rw [← hp]; simp
                    rcases Finset.mem_insert.mp this with rfl | hb' <;> [exact h1 rfl; exact hne (Finset.mem_singleton.mp hb')]) (fun h => absurd (Finset.mem_univ b) h),
                    ite_eq_left ⟨hab, rfl⟩]
                · rw [Finset.sum_eq_single a (fun e2 _ hne => ite_eq_right fun ⟨h1, hp⟩ => by
                    have : e2 ∈ ({a, b} : Finset (BlkIdx K)) := by rw [← hp]; simp
                    rcases Finset.mem_insert.mp this with rfl | hb' <;> [exact hne rfl; exact h1 (Finset.mem_singleton.mp hb').symm]) (fun h => absurd (Finset.mem_univ a) h),
                    ite_eq_left ⟨hab.symm, Finset.pair_comm b a⟩]
              rw [hlhs, hrhs]
            have hrew_r : (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                if ∑ e ∈ J, (uBin K0 e).val = j then ∑ e1 ∈ J, (2 * etaE (qBlk K k) e1 ω * ∏ e2 ∈ J.erase e1, qBlk K k e2) else 0) =
                (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                  if ∑ e ∈ J, (uBin K0 e).val = j then
                    ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J
                      then 2 * qBlk K k e2 * etaE (qBlk K k) e1 ω else 0 else 0) :=
              Finset.sum_congr rfl fun J hJ => by
                by_cases hc : ∑ e ∈ J, (uBin K0 e).val = j
                · rw [ite_eq_left hc, ite_eq_left hc, hpair J hJ]
                · rw [ite_eq_right hc, ite_eq_right hc]
            symm
            rw [hrew_r]
            rw [show ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, (if ∑ e ∈ J, (uBin K0 e).val = j then
                  ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J
                    then 2 * qBlk K k e2 * etaE (qBlk K k) e1 ω else 0 else 0) =
                ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                  if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J ∧ ∑ e ∈ J, (uBin K0 e).val = j
                    then 2 * qBlk K k e2 * etaE (qBlk K k) e1 ω else 0 by
              calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K,
                        if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J ∧ ∑ e ∈ J, (uBin K0 e).val = j
                          then 2 * qBlk K k e2 * etaE (qBlk K k) e1 ω else 0 :=
                    Finset.sum_congr rfl fun J _ => by
                      by_cases hJ : ∑ e ∈ J, (uBin K0 e).val = j
                      · rw [ite_eq_left hJ]; refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => by simp [hJ]
                      · rw [ite_eq_right hJ]; symm; exact Finset.sum_eq_zero fun e1 _ => Finset.sum_eq_zero fun e2 _ => by simp [hJ]
                _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e1 _ => Finset.sum_comm]
            dsimp only [w_bd]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e1 _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun e2 _ => ?_
            by_cases hne : e1 ≠ e2
            · have hmem : ({e1, e2} : Finset (BlkIdx K)) ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2 :=
                Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
              rw [Finset.sum_eq_single {e1, e2} (fun J _ hJ => ite_eq_right fun h => hJ h.2.1.symm) (fun h => absurd hmem h)]
              rw [Finset.sum_pair hne]; by_cases hsum : (uBin K0 e1).val + (uBin K0 e2).val = j <;> simp [hne, hne.symm, hsum]; ring
            · push Not at hne; subst hne; simp
          rw [hS1_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
          have hiff : (∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
              ({a, b} : Finset (BlkIdx K)) = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j) ↔
              ∑ e ∈ ({a, b} : Finset (BlkIdx K)), (uBin K0 e).val = j := by
            rw [Finset.sum_pair hab]; constructor
            · rintro ⟨e1, _, e2, _, hpe, hsum⟩
              have hne12 : e1 ≠ e2 := fun he => by subst he; have := (Finset.mem_powersetCard.mp (hpe ▸ hJ)).2; simp at this
              have := congrArg (fun S : Finset (BlkIdx K) => ∑ e ∈ S, (uBin K0 e).val) hpe
              rw [Finset.sum_pair hab, Finset.sum_pair hne12] at this; omega
            · intro hsum; exact ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, rfl, hsum⟩
          by_cases hc : ∑ e ∈ ({a, b} : Finset (BlkIdx K)), (uBin K0 e).val = j
          · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), ite_eq_left hc, ite_eq_left hc]
            rw [Finset.prod_pair hab, Finset.prod_pair hab, Finset.prod_pair hab,
              Finset.sum_pair hab,
              show ({a, b} : Finset (BlkIdx K)).erase a = {b} from Finset.erase_insert (Finset.notMem_singleton.mpr hab),
              show ({a, b} : Finset (BlkIdx K)).erase b = {a} by rw [Finset.pair_comm]; exact Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)]
            simp; ring
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, ite_eq_right hc]; ring
        rw [hexp]
        have h2_bd : |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∃ e1 ∈ (Finset.univ : Finset (BlkIdx K)), ∃ e2 ∈ (Finset.univ : Finset (BlkIdx K)),
                 J = {e1, e2} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
            then ∏ e ∈ J, etaE (qBlk K k) e ω else 0| < N ^ ((1:ℝ)/50) * (c0 / 64) := by
          push Not at hnb2; exact hnb2 j hj_r
        have h1_bd : |∑ e1 : BlkIdx K, w_bd j e1 * etaE (qBlk K k) e1 ω| < N ^ ((1:ℝ)/50) * (c0 / 128) := by
          push Not at hnb1; exact hnb1 j hj_r
        have h0_bd : 4 * (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
            if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, qBlk K k e else 0) ≤ (1 / 64 : ℝ) * N ^ ((1:ℝ)/50) * c0 := by
          set v0 : ℝ := 4000 * M / (2 : ℝ) ^ K0
          have hq2 : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
              (if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, qBlk K k e else 0) ≤ 3 * M * v0 := by
            calc _ ≤ ∑ e1 : BlkIdx K, qBlk K k e1 * w_bd j e1 := by
                  have hrew0 : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                      (if ∑ e ∈ J, (uBin K0 e).val = j then ∏ e ∈ J, qBlk K k e else 0) ≤
                      ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J ∧
                        (uBin K0 e1).val + (uBin K0 e2).val = j then qBlk K k e1 * qBlk K k e2 else 0 := fun J hJ => by
                    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
                    split_ifs with hsum
                    · rw [Finset.sum_pair hab] at hsum; rw [Finset.prod_pair hab]
                      let gPair : BlkIdx K → BlkIdx K → ℝ := fun e1 e2 =>
                        if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = {a, b} ∧ (uBin K0 e1).val + (uBin K0 e2).val = j
                        then qBlk K k e1 * qBlk K k e2 else 0
                      have hg_nn' : ∀ e1 e2, 0 ≤ gPair e1 e2 := fun e1 e2 => by
                        dsimp only [gPair]; split_ifs
                        · exact mul_nonneg (hqb.hq01 e1).1 (hqb.hq01 e2).1
                        · exact le_rfl
                      have h1 : qBlk K k a * qBlk K k b = gPair a b := (ite_eq_left ⟨hab, rfl, hsum⟩).symm
                      exact h1.le.trans ((Finset.single_le_sum (f := fun e2 => gPair a e2) (fun _ _ => hg_nn' a _) (Finset.mem_univ b)).trans
                        (Finset.single_le_sum (f := fun e1 => ∑ e2 : BlkIdx K, gPair e1 e2)
                          (fun e1 _ => Finset.sum_nonneg fun e2 _ => hg_nn' e1 e2) (Finset.mem_univ a)))
                    · exact Finset.sum_nonneg fun e1 _ => Finset.sum_nonneg fun e2 _ => by
                        split_ifs
                        · exact mul_nonneg (hqb.hq01 e1).1 (hqb.hq01 e2).1
                        · exact le_rfl
                  calc _ ≤ ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                          ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J ∧
                            (uBin K0 e1).val + (uBin K0 e2).val = j then qBlk K k e1 * qBlk K k e2 else 0 :=
                        Finset.sum_le_sum hrew0
                    _ = ∑ e1 : BlkIdx K, ∑ e2 : BlkIdx K, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
                          if e1 ≠ e2 ∧ ({e1, e2} : Finset (BlkIdx K)) = J ∧
                            (uBin K0 e1).val + (uBin K0 e2).val = j then qBlk K k e1 * qBlk K k e2 else 0 := by
                        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e1 _ => Finset.sum_comm
                    _ = ∑ e1 : BlkIdx K, qBlk K k e1 * w_bd j e1 := Finset.sum_congr rfl fun e1 _ => by
                        dsimp only [w_bd]; rw [Finset.mul_sum, Finset.sum_filter]
                        refine Finset.sum_congr rfl fun e2 _ => ?_
                        by_cases hne : e1 ≠ e2
                        · have hmem : ({e1, e2} : Finset (BlkIdx K)) ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2 :=
                            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
                          rw [Finset.sum_eq_single {e1, e2} (fun J _ hJ => ite_eq_right fun h => hJ h.2.1.symm) (fun h => absurd hmem h)]
                          by_cases hs : (uBin K0 e1).val + (uBin K0 e2).val = j <;> simp [hne, hne.symm, hs]
                        · push Not at hne; subst hne; simp
              _ ≤ ∑ e1 : BlkIdx K, qBlk K k e1 * v0 := Finset.sum_le_sum fun e1 _ => by
                  have hw_le : w_bd j e1 ≤ v0 := by
                    by_cases hle : (uBin K0 e1).val ≤ j
                    · calc _ ≤ ∑ e2 ∈ Finset.univ.filter (fun e2 : BlkIdx K => (uBin K0 e2).val = j - (uBin K0 e1).val), qBlk K k e2 :=
                            Finset.sum_le_sum_of_subset_of_nonneg (fun e2 he2 =>
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp he2).2.2; omega⟩)
                              fun e2 _ _ => (hqb.hq01 e2).1
                        _ ≤ v0 := hv0_bd K0 le_rfl (j - (uBin K0 e1).val)
                    · rw [show w_bd j e1 = 0 from Finset.sum_eq_zero fun e2 he2 => by
                        have := (Finset.mem_filter.mp he2).2.2; omega]; positivity
                  exact mul_le_mul_of_nonneg_left hw_le (hqb.hq01 e1).1
              _ = (∑ e1 : BlkIdx K, qBlk K k e1) * v0 := (Finset.sum_mul _ _ _).symm
              _ ≤ 3 * M * v0 := mul_le_mul_of_nonneg_right hQ_sum (by positivity)
          have hv0_le : v0 ≤ 8000 * kp * N ^ (-(9:ℝ)/50) / L := by
            dsimp only [v0]
            have hnum_le : 4000 * M ≤ 4000 * (kp * N ^ ((1:ℝ)/50) / L) := mul_le_mul_of_nonneg_left hM_le (by norm_num)
            have hden_pos' : 0 < N ^ ((1:ℝ)/5) / 2 := div_pos (Real.rpow_pos_of_pos hb.hN_pos _) (by norm_num)
            calc 4000 * M / (2 : ℝ) ^ K0 ≤ 4000 * (kp * N ^ ((1:ℝ)/50) / L) / (N ^ ((1:ℝ)/5) / 2) :=
                  div_le_div₀ (by positivity) hnum_le hden_pos' h2K0_lo.le
              _ = 8000 * kp * (N ^ ((1:ℝ)/50) / N ^ ((1:ℝ)/5)) / L := by ring
              _ = 8000 * kp * N ^ (-(9:ℝ)/50) / L := by
                  rw [← Real.rpow_sub hb.hN_pos, show (1:ℝ)/50 - (1:ℝ)/5 = -(9:ℝ)/50 by norm_num]
          have h12 : 4 * 24000 * (64 / c0) ≤ N ^ ((9:ℝ)/50) := by
            have h1c : 4 * 24000 * 64 * (1 / c0) ≤ L ^ 10 := by
              have h1 : (4 * 24000 * 64 : ℝ) ≤ L ^ 9 := by
                calc (4 * 24000 * 64 : ℝ) ≤ (100 : ℝ) ^ 9 := by norm_num
                  _ ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
              exact (mul_le_mul h1 hc0_inv_le_L (div_nonneg zero_le_one hc0_pos.le) (pow_nonneg hL_pos.le 9)).trans_eq (by ring)
            have h12_pre : (4 * 24000 * 64 : ℝ) * (1 / c0) = 4 * 24000 * (64 / c0) := by ring
            rw [← h12_pre]
            exact h1c.trans (hN_L10.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)))
          calc 4 * _ ≤ 12 * M * v0 := by linarith
            _ ≤ 12 * (kp * N ^ ((1:ℝ)/50) / L) * (8000 * kp * N ^ (-(9:ℝ)/50) / L) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hv0_le (by positivity) (by positivity)
            _ = 96000 * (kp / L) ^ 2 * (N ^ ((1:ℝ)/50) * N ^ (-(9:ℝ)/50)) := by ring
            _ ≤ 96000 * 1 * N ^ (-(8:ℝ)/50) := by
                rw [← Real.rpow_add hb.hN_pos, show (1:ℝ)/50 + -(9:ℝ)/50 = -(8:ℝ)/50 by norm_num]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_one₀ (div_nonneg (by linarith) hL_pos.le) ((div_le_one hL_pos).mpr hkp_L)) (by norm_num))
                  (Real.rpow_nonneg hb.hN_pos.le _)
            _ ≤ (c0 / 64) * N ^ ((9:ℝ)/50) * N ^ (-(8:ℝ)/50) := by
                have h' := mul_le_mul_of_nonneg_left h12 (div_nonneg hc0_pos.le (by norm_num : (0:ℝ) ≤ 64))
                rw [show c0 / 64 * (4 * 24000 * (64 / c0)) = 96000 by field_simp [hc0_pos.ne']; ring] at h'
                exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hb.hN_pos.le _)
            _ = (1 / 64 : ℝ) * N ^ ((1:ℝ)/50) * c0 := by
                rw [mul_assoc, ← Real.rpow_add hb.hN_pos, show (9:ℝ)/50 + -(8:ℝ)/50 = (1:ℝ)/50 by norm_num]; ring
        linarith [(le_abs_self _).trans h2_bd.le, (le_abs_self _).trans h1_bd.le, h0_bd]
      refine hS_pos.trans ?_
      calc _ ≤ ∑ _j ∈ jSet, ((3 / 64 : ℝ) * N ^ ((1:ℝ)/50) * c0) := Finset.sum_le_sum hj_bd
        _ = (jSet.card : ℝ) * ((3 / 64 : ℝ) * N ^ ((1:ℝ)/50) * c0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((3 / 64 : ℝ) * N ^ ((1:ℝ)/50) * c0) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_j) (by positivity)
        _ = (3 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0 := by ring
    rw [hsplit_y]; exact (abs_add_le S_int S_bnd).trans (by linarith)
  set J_max : ℕ := ⌊uCutBlk k⌋₊
  let J_lg : Finset ℕ := (Finset.Icc 1 J_max).filter (fun (j : ℕ) => 81 * N ^ 2 ≤ (n : ℝ) / (j : ℝ))
  let J_md : Finset ℕ := (Finset.Icc 1 J_max).filter (fun (j : ℕ) => N ^ 2 ≤ (n : ℝ) / (j : ℝ) ∧ (n : ℝ) / (j : ℝ) < 81 * N ^ 2)
  have hsum_sp : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
          ∏ e ∈ J, etaE (qBlk K k) e ω =
      (J_lg.card : ℝ) * (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω) +
      ∑ j ∈ J_md, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ)
        then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0 := by
    have h1 : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
            ∏ e ∈ J, etaE (qBlk K k) e ω =
        ∑ j ∈ Finset.Icc 1 J_max, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ)
        then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0 := by
      calc _ = ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2, ∑ j ∈ Finset.Icc 1 J_max,
              if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ)
              then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0 :=
            Finset.sum_congr rfl fun J hJ => by rw [hfl_decomp J hJ, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        _ = _ := Finset.sum_comm
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 J_max) (fun j => 81 * N ^ 2 ≤ (n : ℝ) / (j : ℝ))]
    congr 1
    · rw [show (J_lg.card : ℝ) * _ = ∑ _j ∈ J_lg, _ by rw [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun J hJ => ite_eq_left ?_
      have hm_hi : ((J.prod (mBlk K) : ℕ) : ℝ) ≤ 81 * N ^ 2 := by
        rw [Nat.cast_prod]; calc ∏ e ∈ J, (mBlk K e : ℝ) ≤ ∏ _e ∈ J, (9 * N) := by gcongr with e _; exact (hbb.1 e).2
          _ = (9 * N) ^ 2 := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
          _ = 81 * N ^ 2 := by ring
      exact hm_hi.trans (Finset.mem_filter.mp hj).2
    · rw [← Finset.sum_subset (show J_md ⊆ (Finset.Icc 1 J_max).filter (fun j => ¬81 * N ^ 2 ≤ (n : ℝ) / (j : ℝ)) from
          fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, not_le_of_gt (Finset.mem_filter.mp hj).2.2⟩)
        fun j hj hnj => by
          have hlt : (n : ℝ) / (j : ℝ) < N ^ 2 := by
            by_contra hc; push Not at hc
            exact hnj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hc, lt_of_not_ge (Finset.mem_filter.mp hj).2⟩)
          refine Finset.sum_eq_zero fun J hJ => ite_eq_right fun hle => ?_
          have hm_ge : N ^ 2 ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
            rw [Nat.cast_prod]; calc N ^ 2 = ∏ _e ∈ J, N := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]
              _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
          linarith]
  have hJ_card : (Finset.Icc 1 J_max).card = J_max := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hlg_c : (J_lg.card : ℝ) ≤ uCutBlk k := by
    have hc : J_lg.card ≤ J_max := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hJ_card
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith [uCutBlk_ge1 k]))
  have hmd_c : (J_md.card : ℝ) ≤ uCutBlk k := by
    have hc : J_md.card ≤ J_max := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hJ_card
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith [uCutBlk_ge1 k]))
  have hna' : |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
      (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω| < N ^ ((1:ℝ)/50) * (c0 / 8) := lt_of_not_ge hna
  have htot_lt : |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
        (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
          ∏ e ∈ J, etaE (qBlk K k) e ω| < (1 / 2 : ℝ) * N ^ ((1:ℝ)/50) * tIntBlk k 2 0 := by
    rw [hsum_sp]
    have hb1 : |(J_lg.card : ℝ) * (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω)| ≤ uCutBlk k * (N ^ ((1:ℝ)/50) * (c0 / 8)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hlg_c hna'.le (abs_nonneg _) (by linarith [uCutBlk_ge1 k])
    have hb2 : |∑ j ∈ J_md, ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 2,
          if ((J.prod (mBlk K) : ℕ) : ℝ) ≤ (n : ℝ) / (j : ℝ)
          then (∏ e ∈ J, sgnBlk K e) * ∏ e ∈ J, etaE (qBlk K k) e ω else 0| ≤
        uCutBlk k * ((7 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0) := by
      calc _ ≤ ∑ _j ∈ J_md, ((7 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
              hslice_bd ((n : ℝ) / (j : ℝ)) (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2)
        _ = (J_md.card : ℝ) * ((7 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ uCutBlk k * ((7 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0) := mul_le_mul_of_nonneg_right hmd_c (by positivity)
    have hc0_eq : uCutBlk k * c0 = tIntBlk k 2 0 := by dsimp only [c0]; field_simp [(show uCutBlk k ≠ 0 by linarith [uCutBlk_ge1 k])]
    have ht_pos : 0 < N ^ ((1:ℝ)/50) * tIntBlk k 2 0 := by
      exact mul_pos (Real.rpow_pos_of_pos hb.hN_pos _) (by unfold tIntBlk; have := etaScaleBlk_pos k; positivity)
    exact ((abs_add_le _ _).trans (add_le_add hb1 hb2)).trans_lt (by
      have heq : uCutBlk k * (N ^ ((1:ℝ)/50) * (c0 / 8)) + uCutBlk k * ((7 / 32 : ℝ) * N ^ ((1:ℝ)/50) * c0) =
          (11 / 32 : ℝ) * (N ^ ((1:ℝ)/50) * (uCutBlk k * c0)) := by ring
      rw [heq, hc0_eq]; linarith [ht_pos, show (1 / 2 : ℝ) * N ^ ((1:ℝ)/50) * tIntBlk k 2 0 = (1 / 2 : ℝ) * (N ^ ((1:ℝ)/50) * tIntBlk k 2 0) by ring])
  have hn_p : (n : ℝ) ^ (-(1:ℝ)/100) ≤ N ^ (-(1:ℝ)/50) :=
    (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos 2) hn_lo (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hb.hN_pos.le,
        show ((2 : ℕ) : ℝ) * (-(1:ℝ)/100) = -(1:ℝ)/50 by norm_num])
  have hprod_lt := mul_lt_mul_of_pos_left htot_lt (Real.rpow_pos_of_pos (lt_of_lt_of_le (pow_pos hb.hN_pos 2) hn_lo) (-(1:ℝ)/100))
  have hrhs_le : (n : ℝ) ^ (-(1:ℝ)/100) * ((1 / 2 : ℝ) * N ^ ((1:ℝ)/50) * tIntBlk k 2 0) ≤ tIntBlk k 2 0 / 2 := by
    calc _ ≤ N ^ (-(1:ℝ)/50) * ((1 / 2 : ℝ) * N ^ ((1:ℝ)/50) * tIntBlk k 2 0) :=
          mul_le_mul_of_nonneg_right hn_p (by unfold tIntBlk; have := etaScaleBlk_pos k; positivity)
      _ = (1 / 2 : ℝ) * tIntBlk k 2 0 * (N ^ (-(1:ℝ)/50) * N ^ ((1:ℝ)/50)) := by ring
      _ = tIntBlk k 2 0 / 2 := by rw [← Real.rpow_add hb.hN_pos]; norm_num; ring
  linarith

end BH04
end
