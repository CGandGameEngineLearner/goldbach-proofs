import Lib.General.Geometry.PointsOfProperSchemes
import Lib.Cohomology.ProperBaseChange.Theorem

/-! # Points of the closed fibre on the test-ring site -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing CommRingCat
set_option backward.isDefEq.respectTransparency false
namespace New.WeakNeron.FibreConnected
open Variety

variable {V : Type} [CommRing V] [IsLocalRing V] {X : Scheme.{0}} (f : X ⟶ Spec (.of V))

abbrev tests (X : Scheme.{0}) := Scheme.Spec.rightOp ⋙ uliftYoneda.obj X
abbrev zero := zeroPoints (pointsToBase f) (maximalIdeal V)
abbrev closedSet := f ⁻¹' {closedPoint V}

theorem closed_mem {B : CommRingCat.{0}} (y : (zero f).toFunctor.obj B) (b : PrimeSpectrum B) :
    (show Spec B ⟶ X from y.val.down) b ∈ closedSet f := by
  let u := baseRingMap (pointsToBase f) y.val
  have e : Spec.map u = y.val.down ≫ f := Spec.map_preimage _
  change f ((show Spec B ⟶ X from y.val.down) b) = closedPoint V
  rw [← Scheme.Hom.comp_apply, ← e]
  apply PrimeSpectrum.ext
  change b.asIdeal.comap u.hom = maximalIdeal V
  refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.comap u.hom).ne_top) (fun a ha => ?_)
  change u a ∈ b.asIdeal
  rw [show u a = 0 from y.property a ha]
  exact b.asIdeal.zero_mem

theorem mem_zero_of_closed {F : Type} [Field F] (z : Spec (.of F) ⟶ X)
    (hz : z (closedPoint F) ∈ closedSet f) : (⟨z⟩ : (tests X).obj (.of F)) ∈ (zero f).obj _ := by
  let u := Spec.preimage (z ≫ f)
  have e : Spec.map u = z ≫ f := Spec.map_preimage _
  have h : (Spec.map u) (closedPoint F) = closedPoint V := by
    rw [e]; exact hz
  intro a ha
  have hb : u a ∈ maximalIdeal F := show a ∈ ((Spec.map u) (closedPoint F) : PrimeSpectrum V).asIdeal from h ▸ ha
  change u a = 0
  simpa using hb

/-- The map on each test spectrum induced by a point killing the maximal ideal. -/
def toClosed {B : CommRingCat.{0}} (y : (zero f).toFunctor.obj B) :
    ContinuousMap (PrimeSpectrum B) (closedSet f) := ⟨fun b => ⟨(show Spec B ⟶ X from y.val.down) b, closed_mem f y b⟩,
      (show Spec B ⟶ X from y.val.down).continuous.subtype_mk _⟩

end New.WeakNeron.FibreConnected
