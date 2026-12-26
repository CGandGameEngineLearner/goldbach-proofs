import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Debt
import Conjectures.Erdos.DissociatedRankDescent.Welch

namespace RankDescent

open Finset
open scoped RealInnerProductSpace

variable {ι : Type} [DecidableEq ι]

/-- The charge to index `i` coming from the other indices on the line `L`. -/
noncomputable def price (L : Finset ι) (w : ι → ℕ) (q a : ι → ℝ) (i : ι) : ℝ :=
  q i * mass (L.erase i) w - a i * ↑((L.erase i).sup w)

theorem price_le {L : Finset ι} {w : ι → ℕ} {q a : ι → ℝ} {i : ι}
    (hq : q i ≤ 1) (ha : 1 ≤ a i) :
    price L w q a i ≤ mass (L.erase i) w - (↑((L.erase i).sup w) : ℝ) := by
  exact sub_le_sub (mul_le_of_le_one_left (by unfold mass; positivity) hq)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) ha)

/-- Off the pivot the charge at each index excludes at least the pivot weight. -/
private theorem price_tail (L : Finset ι) (w : ι → ℕ) (q a : ι → ℝ)
    (m : ι) (hm : m ∈ L) (hq : ∀ i ∈ L, q i ≤ 1) (ha : ∀ i ∈ L, 1 ≤ a i) :
    (∑ i ∈ L.erase m, (w i : ℝ) * price L w q a i) +
      (∑ i ∈ L.erase m, (w i : ℝ) ^ 2) ≤ mass (L.erase m) w ^ 2 := by
  rw [← sum_add_distrib, sq (mass (L.erase m) w)]
  change _ ≤ (∑ i ∈ L.erase m, (w i : ℝ)) * mass (L.erase m) w
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hne, hiL⟩ := mem_erase.mp hi
  have hsup : (w m : ℝ) ≤ ↑((L.erase i).sup w) := by
    exact_mod_cast le_sup (f := w) (mem_erase.mpr ⟨hne.symm, hm⟩)
  have his : mass (L.erase i) w + (w i : ℝ) = mass L w :=
    sum_erase_add L (fun j => (w j : ℝ)) hiL
  have hms : mass (L.erase m) w + (w m : ℝ) = mass L w :=
    sum_erase_add L (fun j => (w j : ℝ)) hm
  have hc := price_le (L := L) (w := w) (hq i hiL) (ha i hiL)
  have hi' : price L w q a i + (w i : ℝ) ≤ mass (L.erase m) w := by
    linarith only [hsup, his, hms, hc]
  rw [sq, ← mul_add]
  exact mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg _)

/-- When the pivot is heavier than the tail, complete the square using the
quadratic assumption. Otherwise its ordinary charge suffices. -/
private theorem price_pivot (h S b q a D : ℝ)
    (hh : 0 ≤ h) (hs : 0 ≤ S) (hb : 1 ≤ b) (hbh : b ≤ h)
    (hq : q ≤ 1) (ha : 1 ≤ a) (hp : (h * q + 1) ^ 2 ≤ 4 * h * a) (hd : D ≤ S * b) :
    h * (q * S - a * b) + D + (max (S - h) 0) ^ 2 ≤ S ^ 2 := by
  rcases le_total S h with hS | hS
  · rw [max_eq_right (sub_nonpos.mpr hS)]
    have hA : S ≤ h * a := hS.trans (le_mul_of_one_le_right hh ha)
    have ht := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hA)
    linarith only [ht, hp, hd, sq_nonneg (2 * S - (h * q + 1))]
  · rw [max_eq_left (sub_nonneg.mpr hS)]
    have h0 := mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_of_le_one_left hs hq)
      (le_mul_of_one_le_left (zero_le_one.trans hb) ha)) hh
    have h1 := mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hbh)
    linarith only [h0, h1, hd]

/-- The total weighted charge on an all-surviving line is at most twice its
ordered off-diagonal frame energy. -/
theorem line_price {ι F : Type} [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : Finset ι) (u : ι → F) (w : ι → ℕ) (q a : ι → ℝ)
    (hcard : 2 ≤ L.card) (hu : ∀ i ∈ L, ‖u i‖ = 1)
    (hd : Module.finrank ℝ (Submodule.span ℝ (u '' (L : Set ι))) ≤ 2)
    (hw : ∀ i ∈ L, 0 < w i) (hq : ∀ i ∈ L, q i ≤ 1) (ha : ∀ i ∈ L, 1 ≤ a i)
    (hp : ∀ i ∈ L, ((w i : ℝ) * q i + 1) ^ 2 ≤ 4 * (w i : ℝ) * a i) :
    (∑ i ∈ L, (w i : ℝ) * price L w q a i) + 2 * (∑ i ∈ L, (w i : ℝ) ^ 2) ≤
      2 * (∑ i ∈ L, ∑ j ∈ L, ((w i : ℝ) * (w j : ℝ)) * ⟪u i, u j⟫ ^ 2) := by
  obtain ⟨m, hm, hmax⟩ := L.exists_max_image w (card_pos.mp (by omega))
  let R := L.erase m
  let S := mass R w
  let b : ℝ := ↑(R.sup w)
  have hR : R.Nonempty := (erase_nonempty hm).mpr (one_lt_card_iff_nontrivial.mp hcard)
  have hb : 1 ≤ b := by
    obtain ⟨j, hj⟩ := hR
    have hj1 : 1 ≤ R.sup w :=
      (Nat.one_le_of_lt (hw j (mem_of_mem_erase hj))).trans (le_sup hj)
    unfold b
    exact_mod_cast hj1
  have hbh : b ≤ (w m : ℝ) := by
    have hm' : R.sup w ≤ w m := Finset.sup_le fun _ hj => hmax _ (mem_of_mem_erase hj)
    unfold b
    exact_mod_cast hm'
  have hD : (∑ i ∈ R, (w i : ℝ) ^ 2) ≤ S * b := by
    change _ ≤ (∑ i ∈ R, (w i : ℝ)) * b
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_sup (f := w) hi)) (Nat.cast_nonneg _)
  have hpiv : (w m : ℝ) * price L w q a m + (∑ i ∈ R, (w i : ℝ) ^ 2) +
      (max (S - w m) 0) ^ 2 ≤ S ^ 2 :=
    price_pivot _ S b (q m) (a m) _ (Nat.cast_nonneg _) (by unfold S mass; positivity)
      hb hbh (hq m hm) (ha m hm) (hp m hm) hD
  have he := plane_energy L u w hu hd m hm
  have hS : (∑ j ∈ L, (w j : ℝ)) - w m = S :=
    sub_eq_of_eq_add (sum_erase_add L (fun j => (w j : ℝ)) hm).symm
  dsimp only at he
  rw [hS] at he
  rw [← sum_erase_add L (fun i => (w i : ℝ) * price L w q a i) hm,
    ← sum_erase_add L (fun i => (w i : ℝ) ^ 2) hm]
  have ht := price_tail L w q a m hm hq ha
  linarith only [ht, hpiv, he]

end RankDescent
