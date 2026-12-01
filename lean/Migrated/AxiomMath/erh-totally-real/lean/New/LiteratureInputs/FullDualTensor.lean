import New.LiteratureInputs.FullDualAction
import New.LiteratureInputs.RayClassFitting

/-! # Scalar extension of the actual full ray-class dual -/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark NumberField Polynomial
open scoped TensorProduct

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))
  (O : Type) [CommRing O]

local notation "D" => layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮
local notation "Cyc" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b))

/-- The actual scalar-extended source action, with no action parameter. -/
def fullRayDualTensorRepresentation : Representation O Cyc (O ⊗[ℤ] D) :=
  (Module.End.baseChangeHom ℤ O D).toMonoidHom.comp
    (fullRayDualCyclicRepresentation 𝔮)

/-- The full source module over the cyclic group ring. -/
abbrev FullDualTensorModule := (fullRayDualTensorRepresentation (b := b) 𝔮 O).asModule

theorem fullRayDualTensorRepresentation_apply (g : Gal(Ω / E)) :
    fullRayDualTensorRepresentation (b := b) 𝔮 O
      (ERHLiteratureInputs.layerCyclicClass (b := b) g) =
        tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g) := by
  change ((fullRayDualLayerRepresentation 𝔮)
    ((ERHLiteratureInputs.layerQuotientEquivRange ℓ E b).symm
      ((ERHLiteratureInputs.layerQuotientEquivRange ℓ E b) (QuotientGroup.mk g)))).baseChange O = _
  rw [MulEquiv.symm_apply_apply]
  rfl

instance finite_layerRayPontryaginMinus : Finite D := by
  have : Finite (divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮) ⧸
      principalDivisors (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)) :=
    finite_brumerStark_rayClassGroup (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
  have : Finite (Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
      (layerPlacesAbove ℓ E b 𝔮))) :=
    Finite.of_equiv _ (ideleRayClassGroupEmptyEquivBrumerStark
      (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)).symm.toEquiv
  exact inferInstance

instance moduleFinite_fullRayDualTensor : Module.Finite O (O ⊗[ℤ] D) := by
  have : Module.Finite ℤ D := Module.Finite.of_finite
  infer_instance

instance moduleFinite_FullDualTensorModule :
    Module.Finite (MonoidAlgebra O Cyc) (FullDualTensorModule (b := b) 𝔮 O) := by
  have : Module.Finite O (FullDualTensorModule (b := b) 𝔮 O) :=
    Module.Finite.equiv (fullRayDualTensorRepresentation (b := b) 𝔮 O).asModuleEquiv.symm
  exact Module.Finite.of_restrictScalars_finite O _ _

instance moduleFinite_fullRayDualTensor_polynomial (g : Gal(Ω / E)) :
    Module.Finite O[X] (Module.AEval' (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g))) := by
  have : Module.Finite O (Module.AEval' (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g))) :=
    Module.Finite.equiv (Module.AEval'.of (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g)))
  exact Module.Finite.of_restrictScalars_finite O _ _

theorem fullRayDualFitting_polynomial
    (g : Gal(Ω / E)) (m : ℕ) (hm : 0 < m)
    (hgen : ∀ x : Gal(Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ layerKer ℓ E b)
    (hord : ∀ i : ℕ, g ^ i ∈ layerKer ℓ E b ↔ m ∣ i)
    {p : O[X]}
    (hp : New.Selmer.evalGen O (ERHLiteratureInputs.layerCyclicClass (b := b) g) p ∈
      New.Selmer.fitt (MonoidAlgebra O Cyc) (FullDualTensorModule (b := b) 𝔮 O)) :
    p ∈ New.Selmer.fitt O[X]
      (Module.AEval' (tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g))) ⊔
      Ideal.span {(X ^ m - 1 : O[X])} := by
  let ρ := fullRayDualTensorRepresentation (b := b) 𝔮 O
  let G : ρ.asModule →ₗ[O] ρ.asModule :=
    Algebra.lsmul O O ρ.asModule
      (MonoidAlgebra.of O Cyc (ERHLiteratureInputs.layerCyclicClass (b := b) g))
  let G' := tensorEnd O (layerRayPontryaginConj (b := b) 𝔮 g)
  have he : ∀ x, ρ.asModuleEquiv (G x) = G' (ρ.asModuleEquiv x) := by
    intro x
    change ρ.asModuleEquiv
      (MonoidAlgebra.of O Cyc (ERHLiteratureInputs.layerCyclicClass (b := b) g) • x) = _
    have hs := (Representation.asModuleEquiv_symm_map_rho ρ
      (ERHLiteratureInputs.layerCyclicClass (b := b) g) (ρ.asModuleEquiv x)).symm
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f ↦ f (ρ.asModuleEquiv x)) (fullRayDualTensorRepresentation_apply 𝔮 O g)
  have : Module.Finite O[X] (Module.AEval' G) :=
    module_finite_aeval_of_linearEquiv G' G ρ.asModuleEquiv.symm (by
      intro x
      apply ρ.asModuleEquiv.injective
      simp only [LinearEquiv.apply_symm_apply, he])
  have ht := mem_fitt_aeval_sup_of_groupRing (N := ρ.asModule) hm
    (ERHLiteratureInputs.layerCyclicClass_generates g hgen)
    (ERHLiteratureInputs.layerCyclicClass_order g m hord) hp
  rwa [fitt_aeval_eq_of_linearEquiv G G' ρ.asModuleEquiv he] at ht

end ERH.LiteratureInputs
