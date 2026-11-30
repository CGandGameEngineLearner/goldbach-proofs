import Lib.Cohomology.Etale.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Valuation rings centred at all points of an integral scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
set_option backward.isDefEq.respectTransparency false
namespace New.WeakNeron.FibreConnected

variable (X : Scheme.{0}) [IsIntegral X]

abbrev Ω := AlgebraicClosure X.functionField

/-- Fix one geometric generic point for all valuations. -/
def geGeneric : Spec (.of (Ω X)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField (Ω X))) ≫ X.fromSpecStalk (genericPoint X)

/-- For each point of an integral scheme there is a valuation ring of the same
algebraically closed function field with this centre and this geometric generic point. -/
theorem exists_centre (x : X) : ∃ (W : ValuationSubring (Ω X)) (t : Spec (.of W) ⟶ X),
    t (closedPoint W) = x ∧ Spec.map (CommRingCat.ofHom W.subtype) ≫ t = geGeneric X := by
  let s := X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x))
  let v := (algebraMap X.functionField (Ω X)).comp s.hom
  obtain ⟨W, hv, hlocal⟩ := exists_factor_valuationRing v
  let ψ : X.presheaf.stalk x →+* W := v.codRestrict W.toSubring hv
  let t := Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk x
  refine ⟨W, t, ?_, ?_⟩
  · have : IsLocalHom ψ := hlocal
    change X.fromSpecStalk x (Spec.map (CommRingCat.ofHom ψ) (closedPoint W)) = x
    exact (congrArg (fun z : PrimeSpectrum (X.presheaf.stalk x) => X.fromSpecStalk x z)
      (comap_closedPoint ψ)).trans Scheme.fromSpecStalk_closedPoint
  · change _ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ _ = _
    rw [← Spec.map_comp_assoc]
    change Spec.map (s ≫ CommRingCat.ofHom (algebraMap X.functionField (Ω X))) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]
    change _ ≫ Spec.map (X.presheaf.stalkSpecializes _) ≫ X.fromSpecStalk x = _
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    rfl

end New.WeakNeron.FibreConnected
