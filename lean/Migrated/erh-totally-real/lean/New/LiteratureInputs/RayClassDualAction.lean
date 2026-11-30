import New.Congruences.FirstOrder.StrongBrumerStarkOfRayClass
import New.Congruences.FirstOrder.LayerCharsFiniteness

/-!
# The actual ray-class dual action on the finite cyclotomic layer

No literature theorem is assumed here. Class-field duality transports the
existing conjugation action to the actual ray-class dual, and its proved kernel
invariance descends that action to the finite layer quotient. The generator acts
by precomposition with the inverse ray-class automorphism, fixing the
contragredient convention used by the Brumer–Stark interface.
-/
noncomputable section

open New NumberField
open New.OddPart

namespace ERHLiteratureInputs

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
  {𝔮 : FinPlace (maximalRealSubfield E)}
  (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)

local notation "N" => rayClassDualMinus ℓ E O b B ∅ (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- The native Galois action on the actual minus ray-class dual. -/
def rayClassDualNativeRepresentation : Representation O (Gal(New.Ω / E)) N where
  toFun := rayClassDualMinusGal h𝔮
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (layerCharsMinus_inertiaAwayFrom_equiv
      (O := O) (B := B) h𝔮).surjective x
    rw [← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      layerMinusConj_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (layerCharsMinus_inertiaAwayFrom_equiv
      (O := O) (B := B) h𝔮).surjective x
    change rayClassDualMinusGal h𝔮 (g * h) _ =
      rayClassDualMinusGal h𝔮 g (rayClassDualMinusGal h𝔮 h _)
    rw [← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      ← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      ← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj,
      layerMinusConj_mul]
    rfl

/-- Elements fixing the cyclotomic layer act trivially on its ray-class dual. -/
theorem rayClassDualNativeRepresentation_ker (g : Gal(New.Ω / E))
    (hg : g ∈ layerKer ℓ E b) :
    rayClassDualNativeRepresentation (O := O) (b := b) (B := B) h𝔮 g = 1 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (layerCharsMinus_inertiaAwayFrom_equiv
    (O := O) (B := B) h𝔮).surjective x
  change rayClassDualMinusGal h𝔮 g _ = _
  rw [← layerCharsMinus_inertiaAwayFrom_equiv_layerMinusConj]
  have he := layerMinusConj_eq_of_inv_mul_mem_layerKer
    (O := O) (B := B) (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮)
    (g₁ := 1) (g₂ := g) (by simpa using hg)
  rw [← he, layerMinusConj_one]
  rfl

/-- Descent to the actual finite layer quotient, with no chosen section. -/
local instance : (layerKer ℓ E b).Normal := by
  unfold layerKer
  infer_instance

def rayClassDualLayerRepresentation :
    Representation O (Gal(New.Ω / E) ⧸ layerKer ℓ E b) N :=
  QuotientGroup.lift (layerKer ℓ E b) (rayClassDualNativeRepresentation h𝔮)
    (fun g hg ↦ rayClassDualNativeRepresentation_ker h𝔮 g hg)

/-- Exact generator formula on the finite quotient. -/
@[simp] theorem rayClassDualLayerRepresentation_mk (g : Gal(New.Ω / E)) :
    rayClassDualLayerRepresentation (O := O) (b := b) (B := B) h𝔮
      (QuotientGroup.mk g) = rayClassDualMinusGal h𝔮 g := rfl

/-- The actual bounded ray-class dual as a module over the finite layer group ring. -/
abbrev RayClassDualLayerModule :=
  (rayClassDualLayerRepresentation (O := O) (b := b) (B := B) h𝔮).asModule

end ERHLiteratureInputs
