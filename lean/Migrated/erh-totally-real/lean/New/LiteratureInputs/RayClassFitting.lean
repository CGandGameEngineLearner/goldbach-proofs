import New.LiteratureInputs.LayerQuotient

/-! # Polynomial Fitting transport for the actual bounded ray-class dual

Only the group-ring Fitting membership is assumed. The module, action, generator,
and change to the polynomial presentation are constructed, with no arithmetic axiom.
-/
noncomputable section
open New NumberField New.OddPart Polynomial
namespace ERHLiteratureInputs

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ}
  {𝔮 : FinPlace (maximalRealSubfield E)}
  (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)

local notation "Cyc" => MonoidHom.range (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b))
local notation "N" => rayClassDualMinus ℓ E O b B ∅
  (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)
local notation "M" => RayClassDualCyclicModule (O := O) (b := b) (B := B) h𝔮

def layerCyclicClass (g : Gal(New.Ω / E)) : Cyc :=
  ⟨New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g, g, rfl⟩

omit [NumberField E] [IsCMField E] in
theorem layerCyclicClass_generates (g : Gal(New.Ω / E))
    (hgen : ∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ layerKer ℓ E b) :
    ∀ x : Cyc, ∃ i : ℕ, x = layerCyclicClass (b := b) g ^ i := by
  rintro ⟨x, y, rfl⟩
  obtain ⟨i, hi⟩ := hgen y
  refine ⟨i, Subtype.ext ?_⟩
  change _ = _ ^ i
  change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) ((g ^ i)⁻¹ * y) = 1 at hi
  rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at hi
  exact hi.symm

omit [NumberField E] [IsCMField E] in
theorem layerCyclicClass_order (g : Gal(New.Ω / E)) (m : ℕ)
    (hord : ∀ i : ℕ, g ^ i ∈ layerKer ℓ E b ↔ m ∣ i) :
    ∀ i : ℕ, layerCyclicClass (b := b) g ^ i = 1 ↔ m ∣ i := by
  intro i
  rw [← hord i]
  change _ ↔ New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g ^ i) = 1
  rw [map_pow]
  exact Subtype.ext_iff

theorem rayClassFitting_polynomial
    (g : Gal(New.Ω / E)) (m : ℕ) (hm : 0 < m)
    (hgen : ∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ layerKer ℓ E b)
    (hord : ∀ i : ℕ, g ^ i ∈ layerKer ℓ E b ↔ m ∣ i)
    [Module.Finite (MonoidAlgebra O Cyc) M]
    [Module.Finite O[X] (Module.AEval' (rayClassDualMinusGal (O := O) (b := b) (B := B) h𝔮 g))]
    {p : O[X]}
    (hp : New.Selmer.evalGen O (layerCyclicClass (b := b) g) p ∈
      New.Selmer.fitt (MonoidAlgebra O Cyc) M) :
    p ∈ New.Selmer.fitt O[X] (Module.AEval' (rayClassDualMinusGal (O := O) (b := b) (B := B) h𝔮 g)) ⊔
      Ideal.span {(X ^ m - 1 : O[X])} := by
  let ρ := rayClassDualCyclicRepresentation (O := O) (b := b) (B := B) h𝔮
  let G : M →ₗ[O] M := Algebra.lsmul O O M (MonoidAlgebra.of O Cyc (layerCyclicClass (b := b) g))
  let G' : N →ₗ[O] N := rayClassDualMinusGal h𝔮 g
  have he : ∀ x, ρ.asModuleEquiv (G x) = G' (ρ.asModuleEquiv x) := by
    intro x
    change ρ.asModuleEquiv ((MonoidAlgebra.of O Cyc (layerCyclicClass (b := b) g)) • x) = _
    have hs : MonoidAlgebra.of O Cyc (layerCyclicClass (b := b) g) • x =
        ρ.asModuleEquiv.symm (ρ (layerCyclicClass (b := b) g) (ρ.asModuleEquiv x)) := by
      simpa only [LinearEquiv.symm_apply_apply] using (Representation.asModuleEquiv_symm_map_rho ρ
        (layerCyclicClass (b := b) g) (ρ.asModuleEquiv x)).symm
    rw [hs, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f ↦ f (ρ.asModuleEquiv x)) (rayClassDualCyclicRepresentation_apply h𝔮 g)
  have : Module.Finite O[X] (Module.AEval' G) :=
    module_finite_aeval_of_linearEquiv G' G ρ.asModuleEquiv.symm (by
      intro x
      apply ρ.asModuleEquiv.injective
      simp only [LinearEquiv.apply_symm_apply, he])
  have ht := mem_fitt_aeval_sup_of_groupRing («N» := M) hm
    (layerCyclicClass_generates g hgen) (layerCyclicClass_order g m hord) hp
  rwa [fitt_aeval_eq_of_linearEquiv G G' ρ.asModuleEquiv he] at ht

end ERHLiteratureInputs
