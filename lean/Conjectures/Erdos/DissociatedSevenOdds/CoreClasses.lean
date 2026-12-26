import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreCombine
import Conjectures.Erdos.DissociatedSevenOdds.Residue
import Conjectures.Erdos.DissociatedSevenOdds.ChooseH

/-! Applying the residue restrictions to the arithmetic argument for four classes. -/

namespace SevenOdd

open Finset
open scoped Pointwise

namespace ClassBound

variable {S X Y Z : ZS} {r : ℤ}

private theorem forward_classes (hs : Small S 6) (hr : r % 4 = 1)
    (hx : X ⊆ S) (hy : Y ⊆ S)
    (rx : residue X r 16) (ry : residue Y (5*r) 16) : Forward X Y := by
  intro ny R hR m _ nx hc
  exact forward hs hr (hR.trans hx) hy (rx.mono hR) ry nx ny hc

private theorem common_six (hs : Small S 6) (hr : r % 4 = 1)
    (hx : X ⊆ S) (hy : Y ⊆ S)
    (rx : residue X r 16) (ry : residue Y (-3*r) 16) : Common 6 T X (-Y) := by
  intro P hp hc hb t ht
  obtain ⟨y, hy', rfl⟩ := mem_neg.mp ht
  exact outsiderT hs hr (hp.trans hx) (rx.mono hp) hc hb (hy hy') (ry _ hy')

private theorem common_five_sums (hs : Small S 6) (hr : r % 4 = 1)
    (hx : X ⊆ S) (hy : Y ⊆ S)
    (rx : residue X r 16) (ry : residue Y (5*r) 16) : Common 6 (sums 5) X Y := by
  intro P hp hc hb y hy'
  exact outsiderFive hs hr (hp.trans hx) (rx.mono hp) hc hb (hy hy') (ry _ hy')

private theorem five_rule (hs : Small S 6) (hr : r % 4 = 1)
    (hx : X ⊆ S) (hy : Y ⊆ S) (hz : Z ⊆ S)
    (rx : residue X r 16) (ry : residue Y (-3*r) 16) (rz : residue Z (9*r) 16) :
    FiveRule X Y Z := by
  intro P hp hc hb z hz' y hy'
  exact outsiderB hs hr (hp.trans hx) (rx.mono hp) hc hb
    (hz hz') (rz _ hz') (hy hy') (ry _ hy')

end ClassBound

/-- The four classes attached to any odd residue r congruent to one modulo four
cannot form a set of size 33 of dissociative rank at most six. -/
theorem classes_impossible
    {S A B C D : ZS} {r : ℤ}
    (hs : Small S 6) (hA : A ⊆ S) (hB : B ⊆ S) (hC : C ⊆ S) (hD : D ⊆ S)
    (hr : r % 4 = 1) (ra : residue A r 16) (rb : residue B (-3*r) 16)
    (rc : residue C (9*r) 16) (rd : residue D (5*r) 16)
    (ha : C.card ≤ A.card) (hl : 17 ≤ A.card + C.card) (hne : 0 < B.card + D.card)
    (hn : A.card + B.card + C.card + D.card = 33) : False := by
  have br : (-3*r) % 4 = 1 := by omega
  have cr : (9*r) % 4 = 1 := by omega
  have dr : (5*r) % 4 = 1 := by omega
  have rBA : residue A (5*(-3*r)) 16 := by
    intro x hx
    have := ra _ hx
    omega
  have rDC : residue C (5*(5*r)) 16 := by
    intro x hx
    have := rc _ hx
    omega
  have rCD : residue D (-3*(9*r)) 16 := by
    intro x hx
    have := rd _ hx
    omega
  have rCA : residue A (9*(9*r)) 16 := by
    intro x hx
    have := ra _ hx
    omega
  have rDA : residue A (-3*(5*r)) 16 := by
    intro x hx
    have := ra _ hx
    omega
  have rDB : residue B (9*(5*r)) 16 := by
    intro x hx
    have := rb _ hx
    omega
  have hAC : ∀ y ∈ A, ∀ x ∈ C, ¬16 ∣ x-y := by
    intro y hy x hx
    have hy' := ra y hy
    have hx' := rc x hx
    omega
  have rev : ClassBound.Reverse A D := by
    intro nd m _ hc
    exact reverse_of_commonT (commonT_of_H H_bound H_five) hs hr hA hD ra rd nd hc
  refine ClassBound.impossible H_bound H_five ha hl hne hn rd.oneClass hAC
    (ClassBound.forward_classes hs br hB hA rb rBA)
    (ClassBound.forward_classes hs hr hA hD ra rd)
    (ClassBound.forward_classes hs dr hD hC rd rDC) rev
    (ClassBound.common_six hs hr hA hB ra rb)
    (ClassBound.common_five_sums hs hr hA hD ra rd)
    (ClassBound.common_five_sums hs dr hD hC rd rDC)
    (ClassBound.five_rule hs hr hA hB hC ra rb rc)
    (ClassBound.five_rule hs cr hC hD hA rc rCD rCA)
    (ClassBound.five_rule hs dr hD hA hB rd rDA rDB) ?_
  intro P hp hc hb x hx z hz
  exact outsiderD hs hr (hp.trans hA) (ra.mono hp) hc hb
    (hC hx) (rc _ hx) (hD hz) (rd _ hz)

end SevenOdd
