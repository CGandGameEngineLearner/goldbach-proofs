import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Mixed
import Conjectures.Erdos.DissociatedRankDescent.Contraction

/-! Projection with a variable reward for the direction removed.
The price inequality is independent of the later choice of a heavy threshold. -/

namespace RankDescent
open Finset Submodule Module

variable {ι : Type}
section
variable [LinearOrder ι] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {S I : Finset ι} {D : Finset (Finset ι)} {w : ι → ℕ} {u : ι → F} {z : ℝ}

theorem Support.mixed_bound (A : Support S D w I u z) (ho : Antitone w)
    (H : Finset ι) (hh : H ⊆ I)
    (hord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → j ∈ H → i ∈ H)
    (x b : ℝ) (hx : 0 ≤ x) (hb : b ≤ 1)
    (hheavy : ∀ i ∈ H, b * mass S w ≤ loss D w i)
    (q a : ι → ℝ) (hq : ∀ i ∈ I, q i ≤ 1) (ha : ∀ i ∈ I, 1 ≤ a i)
    (hdisc : ∀ i ∈ I, i ∉ H → ((w i : ℝ) * q i + 1)^2 ≤ 4 * (w i : ℝ) * a i)
    (hl : ∀ i ∈ I \ H, x * mass S w ≤
      q i * mass S w - a i * (mass S w - loss D w i)) :
    (x*b-x^2/4) * mass S w ≤ 2*z := by
  let p (i : ι) (L : Finset ι) := mixed H L (L ∩ I) w q a i
  let g (i : ι) := ∑ L ∈ D with i ∈ L, p i L
  let bill (i : ι) := 2 * ((w i : ℝ) * g i + (w i : ℝ)^2)
  refine A.two_charges H hh hord x b hx hb hheavy bill ?_ ?_ ?_
  · have hpay : (∑ i ∈ I, (w i : ℝ) * g i) + (∑ i ∈ I, (w i : ℝ)^2) ≤ mass I w * z := by
      refine A.pay p ?_ ?_
      · intro L hL i hi
        have hh' := (mem_inter.mp hi).2
        have hc := A.cost_cap hL hi
        have hn : 0 ≤ mass ((L ∩ I).erase i) w := by unfold mass; positivity
        unfold p mixed
        split
        · have h0 : 0 ≤ future (L ∩ I) w i := by unfold future; positivity
          exact max_le ((sub_le_self _ h0).trans hc) hn
        · have h' := (price_le (L := L) (w := w) (hq i hh') (ha i hh')).trans hc
          linarith only [hn, h']
      · intro L hL hs
        unfold p
        rw [inter_eq_left.mpr hs]
        exact mixed_line H L u w q a (A.two L hL) (fun i h => A.unit i (hs h))
          (A.plane L hL hs) (fun i h => A.pos i (A.inc L hL h)) ho
          (fun i h j h' => hord i (hs h) j (hs h')) (fun i h => hq i (hs h))
          (fun i h => ha i (hs h)) (fun i h => hdisc i (hs h))
    unfold bill
    rw [← mul_sum, sum_add_distrib, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpay (by norm_num)
  · intro i hi
    have hu := mul_le_mul_of_nonneg_left (A.net_loss (hh hi)) (Nat.cast_nonneg (α := ℝ) (w i))
    have he : g i = ∑ L ∈ D with i ∈ L, debt L (L ∩ I) w i := by
      simp only [g, p, mixed, ite_eq_left hi]
    unfold bill
    rw [he]
    linarith only [hu, sq_nonneg (w i : ℝ)]
  · intro i hi
    obtain ⟨hiI, hiH⟩ := mem_sdiff.mp hi
    have he : g i = (∑ L ∈ D with i ∈ L, price L w q a i) / 2 := by
      simp only [g, p, mixed, ite_eq_right hiH, sum_div]
    have ht := hl i hi
    rw [A.price_identity q a (A.sub hiI)] at ht
    have hu := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (w i))
    unfold bill
    rw [he]
    linarith only [hu, mul_le_mul_of_nonneg_right (hq i hiI) (sq_nonneg (w i : ℝ)),
      sq_nonneg (w i : ℝ)]

end

end RankDescent
