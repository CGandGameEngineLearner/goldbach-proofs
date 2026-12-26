import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Loss
import Conjectures.Erdos.DissociatedRankDescent.Price

namespace RankDescent

open Finset

variable {ι F : Type} [LinearOrder ι]

/-- Heavy indices use the ordered charge. Light indices pay half the price. -/
noncomputable def mixed (H L B : Finset ι) (w : ι → ℕ) (q a : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ H then debt L B w i else price L w q a i / 2

/-- Each ordered pair contributes the same product in both directions. -/
private theorem future_past_zero (T : Finset ι) (w : ι → ℕ) :
    (∑ i ∈ T, (w i : ℝ) * (future T w i - past T w i)) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  apply sub_eq_zero.mpr
  simp only [past, future, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

/-- A heavy first index allows all charges to be paid from the remaining pairs.
Within the light suffix we transfer half the charge between the two endpoints. -/
private theorem mixed_tail (H L : Finset ι) (w : ι → ℕ) (q a : ι → ℝ)
    (m : ι) (hm : m ∈ L) (hmH : m ∈ H) (hmin : ∀ i ∈ L, m ≤ i)
    (hh : ∀ i ∈ L, ∀ j ∈ L, i ≤ j → j ∈ H → i ∈ H)
    (hq : ∀ i ∈ L, q i ≤ 1) (ha : ∀ i ∈ L, 1 ≤ a i) :
    2 * (∑ i ∈ L, (w i : ℝ) * mixed H L L w q a i) ≤
      mass (L.erase m) w ^ 2 - ∑ i ∈ L.erase m, (w i : ℝ) ^ 2 := by
  let R := L.erase m
  let T := L.filter fun i => i ∉ H
  have hTR : T ⊆ R := by
    intro i hi
    obtain ⟨hiL, hiH⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun h => hiH (h.symm ▸ hmH), hiL⟩
  have hpoint (i : ι) (hi : i ∈ L) :
      2 * ((w i : ℝ) * mixed H L L w q a i) ≤
        2 * ((w i : ℝ) * past R w i) +
          if i ∉ H then (w i : ℝ) * (future T w i - past T w i) else 0 := by
    have hc := cost_erase_le L w m i hm
    rw [mass_erase (L.erase m)] at hc
    by_cases hiH : i ∈ H
    · have hf : future R w i ≤ future L w i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
          (by intros; positivity)
      have hd : debt L L w i ≤ past R w i := by
        apply max_le _ (by unfold past; positivity)
        linarith only [hc, hf]
      rw [mixed, ite_eq_left hiH, ite_eq_right (not_not.mpr hiH), add_zero]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (w i)))
        (by norm_num : (0 : ℝ) ≤ 2)
    · have hf : future R w i ≤ future T w i := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
        intro j hj
        obtain ⟨hjR, hij⟩ := mem_filter.mp hj
        have hjL := mem_of_mem_erase hjR
        have hjH : j ∉ H := fun h => hiH (hh i hi j hjL hij.le h)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hjL, hjH⟩, hij⟩
      have ht : past T w i ≤ past R w i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hTR) (by intros; positivity)
      have hp := price_le (L := L) (w := w) (hq i hi) (ha i hi)
      have hb : price L w q a i ≤ 2 * past R w i + (future T w i - past T w i) := by
        linarith only [hc, hf, ht, hp]
      rw [mixed, ite_eq_right hiH, ite_eq_left hiH]
      linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (w i))]
  have hz := future_past_zero (L.filter fun i => i ∉ H) w
  rw [sum_filter] at hz
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, hz, add_zero, ← mul_sum, ← mul_sum] at hsum
  have he : past R w m = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨hjR, hjm⟩ := mem_filter.mp hj
    exact (not_lt_of_ge (hmin j (mem_of_mem_erase hjR)) hjm).elim
  have hrest : (∑ i ∈ L, (w i : ℝ) * past R w i) = ∑ i ∈ R, (w i : ℝ) * past R w i := by
    rw [← sum_erase_add L _ hm, he, mul_zero, add_zero]
  rw [hrest, past_twice] at hsum
  exact hsum

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a surviving line, the mixed charges are bounded by its off-diagonal energy. -/
theorem mixed_line (H L : Finset ι) (u : ι → F) (w : ι → ℕ) (q a : ι → ℝ)
    (hcard : 2 ≤ L.card) (hu : ∀ i ∈ L, ‖u i‖ = 1)
    (hd : Module.finrank ℝ (Submodule.span ℝ (u '' (L : Set ι))) ≤ 2)
    (hw : ∀ i ∈ L, 0 < w i) (ho : Antitone w)
    (hh : ∀ i ∈ L, ∀ j ∈ L, i ≤ j → j ∈ H → i ∈ H)
    (hq : ∀ i ∈ L, q i ≤ 1) (ha : ∀ i ∈ L, 1 ≤ a i)
    (hp : ∀ i ∈ L, i ∉ H → ((w i : ℝ) * q i + 1) ^ 2 ≤ 4 * (w i : ℝ) * a i) :
    (∑ i ∈ L, (w i : ℝ) * mixed H L L w q a i) +
      (∑ i ∈ L, (w i : ℝ) ^ 2) ≤ energy L u w := by
  by_cases hhvy : ∃ i ∈ L, i ∈ H
  · obtain ⟨j, hj, hjH⟩ := hhvy
    have hn : L.Nonempty := ⟨j, hj⟩
    let m := L.min' hn
    have hm : m ∈ L := min'_mem L hn
    have hf (i : ι) (hi : i ∈ L) : m ≤ i := min'_le _ _ hi
    have hmH := hh m hm j hj (hf j hj) hjH
    have h1 := mixed_tail H L w q a m hm hmH hf hh hq ha
    have h2 := tail_energy L w m hm (fun i hi => ho (hf i hi))
    have h3 := plane_energy L u w hu hd m hm
    dsimp only at h3
    unfold mass at h1 h2
    unfold energy
    linarith only [h1, h2, h3]
  · have hl : ∀ i ∈ L, i ∉ H := fun i hi h => hhvy ⟨i, hi, h⟩
    have he : (∑ i ∈ L, (w i : ℝ) * mixed H L L w q a i) =
        (∑ i ∈ L, (w i : ℝ) * price L w q a i) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [mixed, ite_eq_right (hl i hi), mul_div_assoc]
    have h1 := line_price L u w q a hcard hu hd hw hq ha (fun i hi => hp i hi (hl i hi))
    unfold energy
    linarith only [h1, he]

end RankDescent
