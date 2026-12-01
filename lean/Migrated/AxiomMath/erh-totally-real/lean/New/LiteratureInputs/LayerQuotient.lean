import New.LiteratureInputs.RayClassDualAction

/-! # Finite cyclotomic quotient used in the class-group Fitting comparison -/
noncomputable section
open New NumberField New.OddPart

namespace ERHLiteratureInputs

variable (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
  [Algebra E New.Ω] (b : ℕ)

instance layerQuotientNormal : (layerKer ℓ E b).Normal := by
  unfold layerKer
  infer_instance

/-- The layer quotient embeds in the finite cyclotomic unit group. -/
def layerQuotientEquivRange :
    (Gal(New.Ω / E) ⧸ layerKer ℓ E b) ≃*
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range :=
  QuotientGroup.quotientKerEquivRange _

instance layerQuotientCommGroup : CommGroup (Gal(New.Ω / E) ⧸ layerKer ℓ E b) :=
  { (inferInstance : Group (Gal(New.Ω / E) ⧸ layerKer ℓ E b)) with
    mul_comm := fun x y ↦ (layerQuotientEquivRange ℓ E b).injective (by
      simp only [map_mul, mul_comm]) }

instance layerQuotientFinite : Finite (Gal(New.Ω / E) ⧸ layerKer ℓ E b) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  exact Finite.of_injective (layerQuotientEquivRange ℓ E b)
    (layerQuotientEquivRange ℓ E b).injective


variable {ℓ E b} [IsCMField E] {O : Type} [CommRing O] {B : ℕ}
  {𝔮 : FinPlace (maximalRealSubfield E)}
  (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)

local notation "N" => rayClassDualMinus ℓ E O b B ∅
  (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- The same actual contragredient action, indexed by cyclotomic characters. -/
def rayClassDualCyclicRepresentation :
    Representation O
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range N :=
  (rayClassDualLayerRepresentation h𝔮).comp
    (layerQuotientEquivRange ℓ E b).symm.toMonoidHom

@[simp] theorem rayClassDualCyclicRepresentation_apply (g : Gal(New.Ω / E)) :
    rayClassDualCyclicRepresentation (O := O) (b := b) (B := B) h𝔮
      ⟨New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g, g, rfl⟩ =
      rayClassDualMinusGal h𝔮 g := by
  change rayClassDualLayerRepresentation h𝔮
    ((layerQuotientEquivRange ℓ E b).symm
      ((layerQuotientEquivRange ℓ E b) (QuotientGroup.mk g))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- Actual bounded ray dual over the cyclic group ring in the paper comparison. -/
abbrev RayClassDualCyclicModule :=
  (rayClassDualCyclicRepresentation (O := O) (b := b) (B := B) h𝔮).asModule

end ERHLiteratureInputs
