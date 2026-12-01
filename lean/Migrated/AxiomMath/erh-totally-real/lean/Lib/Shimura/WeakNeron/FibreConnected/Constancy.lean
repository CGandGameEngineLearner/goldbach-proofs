import Lib.Shimura.WeakNeron.FibreConnected.Centres
import Lib.Shimura.WeakNeron.FibreConnected.Extension

/-! # Constancy of degree-zero proper base change on an integral scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing CommRingCat
namespace New.WeakNeron.FibreConnected
open Variety
set_option backward.isDefEq.respectTransparency false

def valuationTest {F : Type} [Field F] [IsAlgClosed F] (W : ValuationSubring F) : TestRing :=
  ⟨.of W, isTest_of_preValuationRing⟩

def fieldTest (F : Type) [Field F] [IsAlgClosed F] : TestRing :=
  ⟨.of F, isTest_of_preValuationRing⟩

variable {V : Type} [CommRing V] [IsAbsIntegrallyClosedLocal V] [PreValuationRing V]
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of V)) [IsProper f]

/-- Every locally constant closed-fibre function agrees at every point with the
value of its extension at the single geometric generic point of the total space. -/
theorem constancy {ℓ : ℕ} [NeZero ℓ] (hℓ : IsUnit (ℓ : V))
    (l : LocallyConstant (closedSet f) (ZMod ℓ)) : ∃ a, ∀ x, l x = a := by
  obtain ⟨h, hh⟩ := exists_extension f hℓ l
  let η := geGeneric X
  let T := fieldTest (Ω X)
  refine ⟨eval h T ⟨η⟩ (closedPoint (Ω X)), fun x => ?_⟩
  obtain ⟨W, t, htx, htη⟩ := exists_centre X x.val
  let Wt := valuationTest W
  let k := ResidueField W
  let kt := fieldTest k
  let rg : Wt ⟶ T := ⟨ofHom W.subtype⟩
  let rs : Wt ⟶ kt := ⟨ofHom (residue W)⟩
  let z := Spec.map (ofHom (residue W)) ≫ t
  have hz : z (closedPoint k) = x.val := by
    change t (Spec.map (ofHom (residue W)) (closedPoint k)) = x.val
    exact (congrArg t (comap_closedPoint (residue W))).trans htx
  let y : (zero f).toFunctor.obj kt.obj := ⟨⟨z⟩, mem_zero_of_closed f z (hz ▸ x.property)⟩
  have hsp := hh kt y (closedPoint k)
  have he₁ := eval_naturality h rs (⟨t⟩ : (tests X).obj Wt.obj) (closedPoint k)
  have he₂ := eval_naturality h rg (⟨t⟩ : (tests X).obj Wt.obj) (closedPoint (Ω X))
  have hx : toClosed f y (closedPoint k) = x := Subtype.ext hz
  rw [hx] at hsp
  have ha : (tests X).map rg.hom ⟨t⟩ = ⟨η⟩ := congrArg ULift.up htη
  rw [ha] at he₂
  have : PreconnectedSpace (PrimeSpectrum Wt.obj) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum W))
  exact hsp.symm.trans (he₁.trans
    (((eval h Wt ⟨t⟩).apply_eq_of_preconnectedSpace _ _).trans he₂.symm))

end New.WeakNeron.FibreConnected
