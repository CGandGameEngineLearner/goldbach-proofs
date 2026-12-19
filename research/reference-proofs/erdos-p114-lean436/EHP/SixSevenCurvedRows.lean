module

public import EHP.FiniteCurvedPairRows
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EHP

private def schurRatio (n : ℕ) : ℚ := if n=5 then 81/100 else if n=6 then 5/6 else 6/7

private def schurEntry (n j k : ℕ) : ℚ :=
  if j%n=k%n ∧ n+1<j+k then
    let v := ((j:ℚ)+k-1)/n
    let b := |(j:ℚ)-k|/n
    (1+1/v+(1+(8/5)*b)/min (v-1) 1)*(schurRatio n)^(j+k)
  else 0

private theorem radius_weight (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s) (j k : ℕ) :
    s^(-((j:ℝ)+(k:ℝ))*(n:ℝ)⁻¹) ≤ ((schurRatio n:ℚ):ℝ)^(j+k) := by
  have hs0 : 0<s := by linarith
  have hN : (n:ℝ)≠0 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hid : (s^(-(n:ℝ)⁻¹))^n=1/s := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hs0.le]
    rw [show -(n:ℝ)⁻¹*(n:ℝ) = -1 by field_simp,Real.rpow_neg_one,one_div]
  have hu : s^(-(n:ℝ)⁻¹) ≤ ((schurRatio n:ℚ):ℝ) := by
    rcases hn with rfl | rfl | rfl
    · apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num [schurRatio])
      rw [hid]
      apply (div_le_iff₀ hs0).mpr
      norm_num [schurRatio]
      linarith
    · apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num [schurRatio])
      rw [hid]
      apply (div_le_iff₀ hs0).mpr
      norm_num [schurRatio]
      linarith
    · apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num [schurRatio])
      rw [hid]
      apply (div_le_iff₀ hs0).mpr
      norm_num [schurRatio]
      linarith
  have he : s^(-((j:ℝ)+(k:ℝ))*(n:ℝ)⁻¹) = (s^(-(n:ℝ)⁻¹))^(j+k) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hs0.le]
    congr 1
    push_cast
    ring
  rw [he]
  exact pow_le_pow_left₀ (by positivity) hu _

private theorem schurEntry_majorizes (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s)
    (j k : ℕ) : highPairKernel n (n:ℝ)⁻¹ s j k ≤ (schurEntry n j k:ℝ) := by
  have hN : 0<(n:ℝ) := by rcases hn with rfl | rfl | rfl <;> norm_num
  have he : 1<((j:ℝ)+(k:ℝ)-1)*(n:ℝ)⁻¹ ↔ n+1<j+k := by
    rw [←div_eq_mul_inv,lt_div_iff₀ hN,one_mul]
    constructor
    · intro h
      exact_mod_cast (show (n:ℝ)+1<(j:ℝ)+k by linarith)
    · intro h
      have h' : (n:ℝ)+1<(j:ℝ)+k := by exact_mod_cast h
      linarith
  unfold highPairKernel schurEntry
  simp only [ZMod.natCast_eq_natCast_iff',he]
  by_cases h : j%n=k%n ∧ n+1<j+k
  · rw [ite_eq_left h,ite_eq_left h]
    push_cast
    have hv := he.mpr h.2
    have hden : 0< min (((j:ℝ)+(k:ℝ)-1)*(n:ℝ)⁻¹-1) 1 :=
      lt_min (by linarith) zero_lt_one
    have hb : 0 ≤ |(j:ℝ)-k| * (n:ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr hN),curvedRayKernelBound]
    apply mul_le_mul _ (radius_weight n hn s hs j k) (Real.rpow_nonneg (by linarith : 0≤s) _) _
    · apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hden.le)
      apply add_le_add le_rfl
      have hπ : Real.pi/2≤8/5 := by linarith only [Real.pi_lt_d4]
      linarith only [mul_le_mul_of_nonneg_right hπ hb]
    · positivity
  · simp [h]

private theorem geometric_tail_sum (j N : ℕ) :
    HasSum (fun k : ℕ => (9+2*((j:ℝ)+(k+N:ℕ)))*(6/7:ℝ)^(j+(k+N)))
      ((147+14*(j+N:ℕ))*(6/7:ℝ)^(j+N)) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤6/7) (by norm_num : (6/7:ℝ)<1)
  have hk := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(6/7:ℝ)‖<1)
  have h := ((hg.mul_left (9+2*((j+N:ℕ):ℝ))).add (hk.mul_left 2)).mul_left ((6/7:ℝ)^(j+N))
  convert! h using 1
  · ext k
    rw [show j+(k+N)=j+N+k by omega,pow_add]
    push_cast
    ring
  · norm_num
    ring

private theorem geometric_tail_antitone :
    Antitone (fun m : ℕ => (147+14*(m:ℝ))*(6/7:ℝ)^m) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [pow_succ]
  push_cast
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hr : 0≤(6/7:ℝ)^m := by positivity
  nlinarith only [hr,mul_nonneg hm hr]

private theorem schurEntry_coarse (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (j k : ℕ) :
    (schurEntry n j k:ℝ)≤(9+2*((j:ℝ)+k))*(6/7:ℝ)^(j+k) := by
  have hN : (5:ℝ)≤n ∧ (n:ℝ)≤7 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hN₀ : 0<(n:ℝ) := by linarith [hN.1]
  have hr : 0≤((schurRatio n:ℚ):ℝ) ∧ ((schurRatio n:ℚ):ℝ)≤6/7 := by
    rcases hn with rfl | rfl | rfl <;> norm_num [schurRatio]
  unfold schurEntry
  split_ifs with h
  · push_cast
    have hm : (n:ℝ)+2≤(j:ℝ)+k := by exact_mod_cast (show n+2≤j+k by omega)
    let v : ℝ := ((j:ℝ)+k-1)/n
    let b : ℝ := |(j:ℝ)-k|/n
    have hv : 1<v := (lt_div_iff₀ hN₀).mpr (by linarith)
    have hb : 0≤b := by dsimp [b]; positivity
    have hmin : 1/(n:ℝ) ≤ min (v-1) 1 := by
      apply le_min
      · dsimp [v]
        rw [le_sub_iff_add_le]
        have hh : 1/(n:ℝ)+1=(1+n)/n := by field_simp
        rw [hh,div_le_div_iff_of_pos_right hN₀]
        linarith
      · exact (div_le_one hN₀).mpr (by linarith [hN.1])
    have hm0 := (lt_of_lt_of_le (by positivity : (0:ℝ)<1/n) hmin)
    have hrat := div_le_div_of_nonneg_left (show 0≤1+(8/5)*b by positivity)
      (by positivity : (0:ℝ)<1/n) hmin
    have habs : |(j:ℝ)-k|≤(j:ℝ)+k := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
    have hid : (1+(8/5)*b)/(1/(n:ℝ)) = (n:ℝ)+(8/5)*|(j:ℝ)-k| := by
      dsimp only [b]
      field_simp
    rw [hid] at hrat
    have hinv : 1/v≤1 := (div_le_one (by linarith)).mpr hv.le
    change (1+1/v+(1+(8/5)*b)/min (v-1) 1)*_ ≤ _
    apply mul_le_mul _ (pow_le_pow_left₀ hr.1 hr.2 _) (pow_nonneg hr.1 _)
      (by positivity)
    linarith only [hrat,habs,hinv,hN.2,abs_nonneg ((j:ℝ)-k)]
  · push_cast
    positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem schur_prefix_five : ∀ j : Fin 40,
    (∑ k∈Finset.range 72, schurEntry 5 (j.val+2) (k+2)) ≤ (36/25:ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem schur_prefix_six : ∀ j : Fin 40,
    (∑ k∈Finset.range 72, schurEntry 6 (j.val+2) (k+2)) ≤ (12/5:ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem schur_prefix_seven : ∀ j : Fin 40,
    (∑ k∈Finset.range 72, schurEntry 7 (j.val+2) (k+2)) ≤ (51/25:ℚ) := by decide +kernel

/-- Uniform Schur bounds for the curved tails in degrees five through seven.
The first 72 columns in 40 rows are checked over the rationals. The single
geometric series bounds the omitted columns and all remaining rows. -/
theorem five_to_seven_high_pair_rows (n : ℕ) (hn : n=5 ∨ n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))≤
      (if n=5 then (3/2:ℝ) else if n=6 then 5/2 else 21/10)) := by
  have h0 : 0≤s := by linarith
  have ho (j k : ℕ) := schurEntry_majorizes n hn s hs j k
  have hco (j k : ℕ) := (ho j k).trans (schurEntry_coarse n hn j k)
  have hsum (j : ℕ) : Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) :=
    Summable.of_nonneg_of_le (fun k => highPairKernel_nonneg n _ s h0 _ _)
      (fun k => hco (j+2) (k+2)) (geometric_tail_sum (j+2) 2).summable
  refine ⟨hsum,fun j => ?_⟩
  by_cases hj : j<40
  · have hpr : (∑ k∈Finset.range 72, (schurEntry n (j+2) (k+2):ℝ)) ≤
        (if n=5 then (36/25:ℝ) else if n=6 then 12/5 else 51/25) := by
      rcases hn with rfl | rfl | rfl
      · simpa using (show ((∑ k∈Finset.range 72, schurEntry 5 (j+2) (k+2):ℚ):ℝ) ≤
            ((36/25:ℚ):ℝ) by exact_mod_cast schur_prefix_five ⟨j,hj⟩)
      · simpa using (show ((∑ k∈Finset.range 72, schurEntry 6 (j+2) (k+2):ℚ):ℝ) ≤
            ((12/5:ℚ):ℝ) by exact_mod_cast schur_prefix_six ⟨j,hj⟩)
      · simpa using (show ((∑ k∈Finset.range 72, schurEntry 7 (j+2) (k+2):ℚ):ℝ) ≤
            ((51/25:ℚ):ℝ) by exact_mod_cast schur_prefix_seven ⟨j,hj⟩)
    have hfirst := (Finset.sum_le_sum (s:=Finset.range 72) (fun k _ => ho (j+2) (k+2))).trans hpr
    have hm := geometric_tail_sum (j+2) 74
    have hterm := (summable_nat_add_iff 72).mpr (hsum j)
    have htail : (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+72+2)) ≤ (1/50:ℝ) := by
      apply (hterm.tsum_le_tsum (fun k => ?_) hm.summable).trans
      · rw [hm.tsum_eq]
        apply (geometric_tail_antitone (show 76≤j+2+74 by omega)).trans
        norm_num
      · simpa only [show ∀ k : ℕ, k+72+2=k+74 from fun _ => by omega] using hco (j+2) (k+74)
    have he := (hsum j).sum_add_tsum_nat_add 72
    rcases hn with rfl | rfl | rfl <;> norm_num at hfirst ⊢ <;> linarith only [he,hfirst,htail]
  · have hm := geometric_tail_sum (j+2) 2
    apply ((hsum j).tsum_le_tsum (fun k => hco (j+2) (k+2)) hm.summable).trans
    rw [hm.tsum_eq]
    apply (geometric_tail_antitone (show 44≤j+2+2 by omega)).trans
    rcases hn with rfl | rfl | rfl <;> norm_num

theorem six_seven_high_pair_rows (n : ℕ) (hn : n=6 ∨ n=7) (s : ℝ) (hs : 299/100≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))≤
      (if n=6 then (5/2:ℝ) else 21/10)) := by
  have h := five_to_seven_high_pair_rows n (Or.inr hn) s hs
  have hn₅ : n ≠ 5 := by omega
  simpa only [ite_eq_right hn₅] using h

end EHP
