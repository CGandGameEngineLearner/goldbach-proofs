import Conjectures.TriangleLogSaving.Mbr10.Near

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MBarLog MBar Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

theorem shifted_off {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) :
    (∑ m ∈ cutband (↑(i*j:ℕ)), wt (ht K) (↑(i*j:ℕ)) m) ≤ 207360 + shifted K i j := by
  let x : ℝ := (i*j:ℕ)
  have hk : 2 ≤ K := by have := mem_Icc.mp hi; omega
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  obtain ⟨h1,h2⟩ := prod_range hi hj
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hp := ht_pos (show 0 < K by omega)
  let r (m : ℕ) := (m:ℤ)-(i*j:ℕ)
  let g (a : ℤ) := K * q a * truncVM K i j a
  have hg (a : ℤ) : 0 ≤ g a :=
    mul_nonneg (mul_nonneg (by positivity) (q_nn a)) (truncVM_nn hk _ _ _)
  have hsum :
      (∑ m ∈ cutband x, wt (ht K) x m) ≤
      ∑ m ∈ cutband x, ((1440/ht K)*coeff x m + g (r m)) := by
    apply sum_le_sum
    intro m hm
    obtain ⟨_,hr,hm',he⟩ := shift_info hi hj hm
    by_cases h : 2*x ≤ m ∨ 2*m ≤ x
    · exact (prod_far hp (by linarith : 0 < x) hm' h).trans (le_add_of_nonneg_right (hg _))
    push Not at h
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (coeff_nonneg _ _))
    unfold g r
    rw [he]
    exact prod_near hx h2 hm' h.2.le h.1.le (by dsimp [x]; push_cast; ring) hr
  have ha : (∑ m ∈ cutband x, (1440/ht K)*coeff x m) ≤ 207360 := by
    rw [←mul_sum,div_mul_eq_mul_div,div_le_iff₀ hp]
    have hb : (∑ m ∈ cutband x, coeff x m) ≤ 144 * sqrt x :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        coeff_nonneg _ _).trans (coeff_mass hx)
    have he : sqrt x ≤ K := (sqrt_le_sqrt h2).trans_eq (sqrt_ht K)
    linarith [ht_ge (show 1 ≤ K by omega)]
  have hsub : (cutband x).image r ⊆ shifts K := by
    intro a ha'
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ha'
    exact (shift_info hi hj hm).1
  have inj : Set.InjOn r (cutband x) := by
    intro m hm n hn he
    unfold r at he
    omega
  rw [sum_add_distrib] at hsum
  apply hsum.trans
  apply add_le_add ha
  rw [←sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _

theorem prod_spec {rh : RiemannHypothesis} {C : ℝ} (hc : landau rh C)
    {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) :
    spec rh (ht K) (↑(i*j:ℕ)) ≤ ht K * peak (i*j) +
      2*(ratioErr C K + shifted K i j) := by
  have hk : 2 ≤ K := by have := mem_Icc.mp hi; omega
  obtain ⟨h1,h2⟩ := prod_range hi hj
  have hx : 1 < ((i*j:ℕ):ℝ) := by linarith
  have hz := landau_ineq hc hx h2 (peak_nn (i*j))
    (fun m hm => (congrArg peak (Nat.cast_injective (R:=ℝ) hm)).le)
  have hh := hz.trans (add_le_add le_rfl (shifted_off hi hj))
  have h3 : (1:ℝ) ≤ sqrt K := by
    simpa only [Real.sqrt_one] using sqrt_le_sqrt (show (1:ℝ) ≤ K by
      exact_mod_cast (show 1 ≤ K by omega))
  have hb : (1:ℝ)/2 ≤ 1-((i*j:ℕ):ℝ)⁻¹ := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h1
    rw [one_div] at h
    linarith
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_left _ (show 0 < (1 - ((i*j:ℕ):ℝ)⁻¹) by linarith)
  apply hh.trans
  have he := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*(ratioErr C K + shifted K i j) from
    mul_nonneg (by norm_num) (add_nonneg (ratioErr_nn hc.1 K) (shifted_nn hk _ _)))
  unfold ratioErr at *
  linarith

def qTotal := ∑' r : ℤ, q r

theorem qTotal_nn : 0 ≤ qTotal := tsum_nonneg q_nn

theorem shifted_sum {K : ℕ} {δ : ℝ} (hK : 2 ≤ K) (hd : 0 < δ)
    (h : screened K δ) (u : ℕ → ℝ) (hu : ∀ i ∈ grid K, 0 ≤ u i) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, shifted K i j * (u i * u j)) ≤
      3*δ*qTotal*(ht K*log (ht K))*energy K u := by
  have heq (i j : ℕ) : shifted K i j * (u i * u j) =
    ∑ r ∈ shifts K, (K * q r)*(truncVM K i j r*(u i*u j)) := by
    rw [shifted,sum_mul]
    simp only [mul_assoc]
  have hk := log_pos (ht_gt hK)
  have he := energy_nn K u
  simp_rw [heq]
  rw [sum_comm (s:=grid K) (t:=grid K)]
  have hswap (i : ℕ) :
      (∑ j ∈ grid K, ∑ r ∈ shifts K, (K*q r)*(truncVM K j i r*(u j*u i))) =
      ∑ r ∈ shifts K, ∑ j ∈ grid K, (K*q r)*(truncVM K j i r*(u j*u i)) := sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  let a := 3*δ*K*log (ht K)*energy K u
  calc
    _ ≤ ∑ r ∈ shifts K, K*q r*a := by
      apply sum_le_sum
      intro r _
      rw [sum_comm]
      simp only [←mul_sum]
      exact mul_le_mul_of_nonneg_left (weighed_truncVM hK h u hu r)
        (mul_nonneg (by positivity) (q_nn r))
    _ ≤ _ := by
      rw [←sum_mul,←mul_sum]
      have hq : ∑ r ∈ shifts K, q r ≤ qTotal :=
        q_summable.sum_le_tsum _ (fun i _ => q_nn i)
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq
        (Nat.cast_nonneg K)) (show 0 ≤ a by dsimp [a]; positivity)).trans_eq
      dsimp [a,ht]
      ring

end MBR
end
