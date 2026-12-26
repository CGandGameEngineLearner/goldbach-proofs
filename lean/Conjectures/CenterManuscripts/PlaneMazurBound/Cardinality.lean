import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil.VariableChange
import Conjectures.CenterManuscripts.MazurElevenRationalLocus
import Conjectures.CenterManuscripts.MazurThirteenModel
import Conjectures.CenterManuscripts.MazurAllowedOrders
import Conjectures.CenterManuscripts.MazurIndependentTorsion
import Conjectures.CenterManuscripts.MazurCardinalityFromOrders
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ForbiddenEmbeddings

/- The group argument follows the proof of the exceptional product cases in
   PlaneCubicCompactQuery.CoreMazurPrime17 by hengbote, c2f5245c29,
   Goldbach proof library, Apache 2.0. The level 13 locus, the two lists of
   forbidden orders and the product obstructions are separated out here. -/

namespace PlaneReduction
open Conjectures.CenterManuscripts
open WeierstrassCurve.Affine
open scoped Classical

def Target : Prop := by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let T := {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0}; T.Finite ∧ T.ncard ≤ 16

theorem no_eleven (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 11 := by
  intro ho
  obtain ⟨x, y, he, hx, hy⟩ := MazurElevenModel E P ho
  exact (MazurElevenRationalLocus x y he).elim hx hy

theorem finiteT (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0}.Finite := by
  have e : {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0} =
      (AddCommGroup.torsion E.toAffine.Point : Set E.toAffine.Point) := by
    ext P
    exact isOfFinAddOrder_iff_nsmul_eq_zero.symm
  rw [e]
  exact WeierstrassCurve.Affine.finite_torsion (W := E.toAffine)

theorem cardinality
    (h17 : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point),
      (addOrderOf P).Prime → addOrderOf P < 17)
    (h13 : ∀ x y : ℚ, y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 → x = 0 ∨ x = -1)
    (hc : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point),
      addOrderOf P ∉ ([14, 15, 16, 20, 21, 24, 27] : List ℕ))
    (hr : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point),
      addOrderOf P ∉ ([18, 25, 35, 49] : List ℕ))
    (h10 : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      MazurTorsion.ForbidsEmbedding (ZMod 2 × ZMod 10) (E.map (algebraMap ℚ ℚ)).toAffine.Point)
    (h12 : ∀ E : WeierstrassCurve ℚ,
      MazurTorsion.ForbidsEmbedding (ZMod 2 × ZMod 12) (E.map (algebraMap ℚ ℚ)).toAffine.Point) :
    Target := by
  intro E _
  have hp : ∀ P : E.toAffine.Point, (addOrderOf P).Prime → addOrderOf P ≤ 7 := by
    intro P hn
    have small : ∀ n ∈ Finset.range 17, Nat.Prime n → n ≠ 11 → n ≠ 13 → n ≤ 7 := by
      decide +kernel
    refine small _ (Finset.mem_range.mpr (h17 E P hn)) hn (no_eleven E P) ?_
    intro ho
    obtain ⟨x, y, he, hx, hy⟩ := MazurThirteenModel E P ho
    exact (h13 x y he).elim hx hy
  have orders := MazurAllowedOrders E hp (hc E) (hr E)
  refine ⟨finiteT E, MazurCardinalityFromOrders E (finiteT E) orders
    (MazurIndependentTorsion E) ?_⟩
  intro n hn f hf
  have hi : E.map (algebraMap ℚ ℚ) = E := by
    rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]
  let e := WeierstrassCurve.Affine.Point.equivOfEq hi.symm
  let g := e.toAddMonoidHom.comp f
  have hg : Function.Injective g := e.injective.comp hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact h10 E g hg
  · exact h12 E g hg

end PlaneReduction
