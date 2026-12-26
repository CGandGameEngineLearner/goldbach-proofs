import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Loss
import Conjectures.Erdos.DissociatedRankDescent.Price

/-! Weighted contraction. The choice between an ordered loss and a linear price
depends only on the direction, not the other points in a given line. -/

namespace RankDescent
open Finset Submodule Module
variable {ι F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {S I : Finset ι} {D : Finset (Finset ι)} {w : ι → ℕ} {u : ι → F} {z : ℝ}

theorem Support.price_identity [DecidableEq ι] (A : Support S D w I u z)
    (q a : ι → ℝ) {i : ι} (hi : i ∈ S) :
    q i * mass S w - a i * (mass S w - loss D w i) =
      q i * w i + ∑ L ∈ D with i ∈ L, price L w q a i := by
  have hs := pencil_sum A.inc A.pair hi (Subset.refl S) (fun j => (w j : ℝ))
  have he (L : Finset ι) (h : L ∈ D.filter (fun L => i ∈ L)) :
      L ∩ S = L := inter_eq_left.mpr (A.inc L (mem_filter.mp h).1)
  have ht : mass S w = (w i : ℝ) + ∑ L ∈ D with i ∈ L, mass (L.erase i) w := by
    unfold mass
    rw [← add_sum_erase _ _ hi, ← hs]
    congr 1
    exact sum_congr rfl fun L h => by rw [he L h]
  rw [ht, loss]
  simp only [price, sum_sub_distrib, ← mul_sum]
  ring

section
variable [LinearOrder ι]

theorem suffix_tail {H : Finset ι} (hh : H ⊆ I) (w : ι → ℕ)
    (hord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → j ∈ H → i ∈ H)
    {i : ι} (hi : i ∈ H) :
    suffix I w i = mass (I \ H) w + suffix H w i := by
  have he : (I.filter (fun j => i ≤ j)) \ (H.filter (fun j => i ≤ j)) = I \ H := by
    ext j
    simp only [mem_sdiff, mem_filter]
    refine ⟨fun h => ⟨h.1.1, fun hj => h.2 ⟨hj, h.1.2⟩⟩, ?_⟩
    intro h
    have hij := le_of_not_gt (fun hji => h.2 (hord j h.1 i (hh hi) hji.le hi))
    exact ⟨⟨h.1, hij⟩, fun hj => h.2 hj.1⟩
  unfold suffix mass
  rw [← he, sum_sdiff (filter_subset_filter _ hh)]

theorem suffix_floor (H : Finset ι) (hh : H ⊆ I) (w : ι → ℕ)
    (hord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → j ∈ H → i ∈ H)
    (b : ℝ) (hb : b ≤ mass I w) :
    max (b - mass (I \ H) w) 0 ^ 2 ≤
      ∑ i ∈ H, (2 * (w i : ℝ) * max (b - suffix I w i) 0 + (w i : ℝ) ^ 2) := by
  rcases le_total b (mass (I \ H) w) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (by positivity) (le_max_right _ _)) (sq_nonneg _)
  · have ha : mass (I \ H) w + mass H w = mass I w := sum_sdiff hh
    rw [max_eq_left (sub_nonneg.mpr h)]
    refine (suffix_charge H w _ (sub_nonneg.mpr h)
      (show b - mass (I \ H) w ≤ mass H w by linarith)).trans_eq ?_
    refine sum_congr rfl fun i hi => ?_
    rw [suffix_tail hh w hord hi, sub_add_eq_sub_sub]

end


variable [LinearOrder ι]

/-- Suffix accounting on an initial segment and a uniform charge on its complement. -/
theorem Support.two_charges (A : Support S D w I u z)
    (H : Finset ι) (hh : H ⊆ I)
    (hord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → j ∈ H → i ∈ H)
    (x b : ℝ) (hx : 0 ≤ x) (hb : b ≤ 1)
    (hheavy : ∀ i ∈ H, b * mass S w ≤ loss D w i)
    (bill : ι → ℝ) (hbill : (∑ i ∈ I, bill i) ≤ 2 * mass I w * z)
    (hpaid : ∀ i ∈ H, 2 * (w i : ℝ) * max (loss D w i - suffix I w i) 0 +
      (w i : ℝ) ^ 2 ≤ bill i)
    (hl : ∀ i ∈ I \ H, x * mass S w * w i ≤ bill i) :
    (x*b-x^2/4) * mass S w ≤ 2*z := by
  have hsum : x * mass S w * mass (I \ H) w ≤ ∑ i ∈ I \ H, bill i := by
    unfold mass
    rw [mul_sum]
    exact sum_le_sum hl
  have hM : 0 < mass I w :=
    sum_pos (fun i hi => Nat.cast_pos.mpr (A.pos i (A.sub hi))) A.live
  have hmn : mass I w ≤ mass S w :=
    sum_le_sum_of_subset_of_nonneg A.sub (by intros; positivity)
  have hN := hM.trans_le hmn
  rcases H.eq_empty_or_nonempty with he|hne
  · rw [he, sdiff_empty] at hsum
    have ha : x * b - x ^ 2 / 4 ≤ x := by nlinarith
    have ht := mul_le_mul_of_nonneg_right ha hN.le
    exact ht.trans (le_of_mul_le_mul_right (by linarith only [hsum, hbill]) hM)
  obtain ⟨i, hi⟩ := hne
  have hs := suffix_floor H hh w hord (b * mass S w) ((hheavy i hi).trans (A.loss_le (hh hi)))
  have hh' : max (b * mass S w - mass (I \ H) w) 0 ^ 2 ≤ ∑ i ∈ H, bill i := by
    refine hs.trans <| sum_le_sum fun j hj => le_trans ?_ (hpaid j hj)
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub (hheavy j hj) le_rfl) le_rfl) (by positivity)) _
  have hy := add_le_add hsum hh'
  rw [sum_sdiff hh] at hy
  have hz : 0 ≤ z := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * mass I w by positivity)
    refine le_trans ?_ (hy.trans hbill)
    have h : 0 ≤ mass (I \ H) w := by unfold mass; positivity
    positivity
  have htop : 2 * mass I w * z ≤ 2 * mass S w * z := by gcongr
  let Y := max (b * mass S w - mass (I \ H) w) 0
  have he : b * mass S w - mass (I \ H) w ≤ Y := le_max_left _ _
  have hu := mul_le_mul_of_nonneg_left he (show 0 ≤ x * mass S w by positivity)
  apply le_of_mul_le_mul_right _ hN
  linarith only [sq_nonneg (Y - x * mass S w / 2), hu, hy.trans (hbill.trans htop)]

end RankDescent
