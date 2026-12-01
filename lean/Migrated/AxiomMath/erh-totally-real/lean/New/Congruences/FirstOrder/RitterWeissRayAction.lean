import New.Congruences.FirstOrder.RitterWeissResidual
import New.Congruences.FirstOrder.LayerClassDuality

/-!
# Comparison with the action on the native ray-class module

The image of the norm on full idèle classes projects to precisely the image
of the norm on the finite ray quotient. On the cyclotomic layer this gives
the conjugation endomorphism used by the class-duality caller.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped NumberField.AdeleRing MonoidAlgebra

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

/-- Projection of the integral idèle-class representation onto finite ray classes. -/
abbrev classProjection (F : Type) [Field F] [Algebra F K] (V : Subgroup (𝔸f K)ˣ) :=
  (finiteRayProjection K V).toAdditive.toIntLinearMap ∘ₗ (galoisClassRep F K).asModuleEquiv.toLinearMap

theorem classProjection_surjective (V : Subgroup (𝔸f K)ˣ) : Function.Surjective (classProjection F V) :=
  (finiteRayProjection_surjective K V).comp (galoisClassRep F K).asModuleEquiv.surjective

/-- The integral class projection intertwines an action specified on finite idèles. -/
theorem finiteRayProjection_equivariant (V : Subgroup (𝔸f K)ˣ) (g : K ≃ₐ[F] K)
    (a : Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) →+ Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)))
    (ha : ∀ y : (𝔸f K)ˣ, a (Additive.ofMul (QuotientGroup.mk y)) =
      Additive.ofMul (QuotientGroup.mk (finiteTransport g y)))
    (x : (galoisClassRep F K).asModule) :
    let ρ := galoisClassRep F K
    (finiteRayProjection K V).toAdditive (ρ.asModuleEquiv (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) g • x)) =
      a ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x)) := by
  let ρ := galoisClassRep F K
  change (finiteRayProjection K V).toAdditive (ρ.asModuleEquiv (_ • x)) =
    a ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv x))
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  obtain ⟨y, hy⟩ := GroundTheory.Global.IdeleClassGroup.mk_surjective K (ρ.asModuleEquiv x).toMul
  have hxy := congrArg Additive.ofMul hy
  rw [← show Additive.ofMul (GroundTheory.Global.IdeleClassGroup.mk K y) = ρ.asModuleEquiv x from hxy]
  change Additive.ofMul (finiteRayProjection K V (g • GroundTheory.Global.IdeleClassGroup.mk K y)) = _
  rw [GroundTheory.Global.smul_mk]
  exact (congrArg (fun z : (𝔸f K)ˣ ↦ Additive.ofMul (QuotientGroup.mk z)) (finitePart_smul g y)).trans
    (ha (finitePart K y)).symm

/-- Compute the projected norm using a ray-class action specified on finite
idèle representatives. Surjectivity of the full-to-finite projection gives
both inclusions in the norm image. -/
theorem rayNorm_eq_range (V : Subgroup (𝔸f K)ˣ) (g : K ≃ₐ[F] K)
    (a : Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) →+ Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)))
    (ha : ∀ y : (𝔸f K)ˣ, a (Additive.ofMul (QuotientGroup.mk y)) =
      Additive.ofMul (QuotientGroup.mk (finiteTransport g y))) :
    rayNorm (galoisClassRep F K) V g = LinearMap.range (LinearMap.id + a.toIntLinearMap) := by
  let ρ := galoisClassRep F K
  let π := (finiteRayProjection K V).toAdditive.toIntLinearMap ∘ₗ ρ.asModuleEquiv.toLinearMap
  have hπ (x : ρ.asModule) : π (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) g • x) = a (π x) :=
    finiteRayProjection_equivariant V g a ha x
  have hn (x : ρ.asModule) : π (x + MonoidAlgebra.of ℤ (K ≃ₐ[F] K) g • x) = π x + a (π x) := by
    rw [map_add, hπ]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨π x, (hn x).symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := (finiteRayProjection_surjective K V).comp ρ.asModuleEquiv.surjective z
    change π x = z at hx
    exact ⟨_, ⟨x, rfl⟩, (hn x).trans (congrArg (fun y ↦ y + a y) hx)⟩

section MinusAction

open scoped TensorProduct

variable {X U V : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup V]

/-- A commuting integral endomorphism acts on the minus quotient. -/
def onMinus (c a : U →ₗ[ℤ] U) (h : Function.Commute a c) :
    (U ⧸ LinearMap.range (LinearMap.id + c)) →ₗ[ℤ] (U ⧸ LinearMap.range (LinearMap.id + c)) :=
  (LinearMap.range (LinearMap.id + c)).mapQ _ a <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨a u, ((map_add a u (c u)).trans (congrArg (a u + ·) (h u))).symm⟩

/-- Transport an action on the class representatives through the pure-tensor
formula for the injection. The conclusion applies to every tensor. -/
theorem minusTensor_intertwines (π : X →ₗ[ℤ] U) (hπ : Function.Surjective π)
    (i : X →ₗ[ℤ] V) (t : X →ₗ[ℤ] X) (cu au : U →ₗ[ℤ] U) (cv av : V →ₗ[ℤ] V)
    (hu : Function.Commute au cu) (hv : Function.Commute av cv)
    (hU : ∀ x, π (t x) = au (π x)) (hV : ∀ x, i (t x) = av (i x))
    (f : (ℤ_[2] ⊗[ℤ] (U ⧸ LinearMap.range (LinearMap.id + cu))) →ₗ[ℤ_[2]]
      (ℤ_[2] ⊗[ℤ] (V ⧸ LinearMap.range (LinearMap.id + cv))))
    (hf : ∀ (n : ℤ_[2]) (x : X), f (n ⊗ₜ[ℤ] Submodule.Quotient.mk (π x)) =
      n ⊗ₜ[ℤ] Submodule.Quotient.mk (i x)) :
    f ∘ₗ (onMinus cu au hu).baseChange ℤ_[2] = (onMinus cv av hv).baseChange ℤ_[2] ∘ₗ f := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul n u =>
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨x, rfl⟩ := hπ r
    change f (n ⊗ₜ[ℤ] Submodule.Quotient.mk (au (π x))) =
      (onMinus cv av hv).baseChange ℤ_[2] (f (n ⊗ₜ[ℤ] Submodule.Quotient.mk (π x)))
    rw [← hU, hf, hf, hV]
    rfl

variable {D : Type} [Group D]

/-- A group element acting on an integral group-ring module. -/
abbrev integralAction (M : Type) [AddCommGroup M] [Module ℤ[D] M] (g : D) : M →ₗ[ℤ] M :=
  (smulAddHom ℤ[D] M (MonoidAlgebra.of ℤ D g)).toIntLinearMap

theorem integralAction_commute (M : Type) [AddCommGroup M] [Module ℤ[D] M]
    {g c : D} (h : Commute g c) : Function.Commute (integralAction M g) (integralAction M c) := by
  intro x
  change MonoidAlgebra.of ℤ D g • MonoidAlgebra.of ℤ D c • x =
    MonoidAlgebra.of ℤ D c • MonoidAlgebra.of ℤ D g • x
  rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, h.eq]

end MinusAction

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- The automorphism used by the layer class-field dictionary as an
automorphism over the totally real base. -/
def layerAction (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) :
    letI := ((algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)).toAlgebra
    (layerField ℓ E b) ≃ₐ[maximalRealSubfield E] (layerField ℓ E b) :=
  letI := ((algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)).toAlgebra
  { (twistAutLayerField (ℓ := ℓ) b g ε) with commutes' := twistAutLayerField_fixes_maxReal g ε }

/-- Complex conjugation is central on the finite cyclotomic layer. -/
theorem layerAction_commutes_star (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) :
    Commute (layerAction (ℓ := ℓ) b g ε) (layerAction b (1 : Gal(New.Ω / E)) true) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hk : g⁻¹ * New.conjGal g ∈ layerKer ℓ E b := by
    change New.cyclotomicCharMod New.Ω (ℓ ^ b) (g⁻¹ * New.conjGal g) = 1
    rw [New.cyclotomicCharMod_prime_pow_eq]
    simp
  have he (x : layerField ℓ E b) : New.conjGal g • x.val = g • x.val := by
    have hx : (g⁻¹ * New.conjGal g) • x.val = x.val := x.property ⟨_, hk⟩
    simpa only [mul_smul, smul_inv_smul] using congrArg (fun z : New.Ω ↦ g • z) hx
  let := ((algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)).toAlgebra
  change layerAction b g ε * layerAction b (1 : Gal(New.Ω / E)) true =
    layerAction b (1 : Gal(New.Ω / E)) true * layerAction (ℓ := ℓ) b g ε
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hcg : g • New.cmConj x.val = New.cmConj (g • x.val) :=
    (New.cmConj_conjGal_smul g x.val).symm.trans (congrArg New.cmConj (he x))
  cases ε
  · exact hcg
  · exact congrArg New.cmConj hcg

/-- The norm in the cone is the image of one plus the *actual* conjugation
from the cyclotomic ray-class dictionary, for the native smoothing modulus. -/
theorem layer_rayNorm_eq_starRange (b : ℕ) (q : FinPlace (maximalRealSubfield E))
    (S : Set (FinPlace (layerField ℓ E b)))
    (hS : ∀ w, w ∈ S ↔ w.comap (twistAutLayerField (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true).toRingHom ∈ S) :
    let K := layerField ℓ E b
    letI := ((algebraMap E K).comp (algebraMap (maximalRealSubfield E) E)).toAlgebra
    let T := layerPlacesAbove ℓ E b q
    let c := layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true
    let s := starRayClassAut (ℓ := ℓ) b (S := S) (T := T) hS (layerPlacesAbove_stable_twist b 1 true q)
    rayNorm (galoisClassRep (maximalRealSubfield E) K) (rayIdeleSubgroup K S T) c =
      LinearMap.range (LinearMap.id + s.toAdditive.toIntLinearEquiv.toLinearMap) := by
  let := ((algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)).toAlgebra
  apply rayNorm_eq_range _ (layerAction b (1 : Gal(New.Ω / E)) true)
    (starRayClassAut b (S := S) (T := layerPlacesAbove ℓ E b q) hS
      (layerPlacesAbove_stable_twist b 1 true q)).toAdditive.toAddMonoidHom
  intro x
  rfl

section Transport

local notation "baseField" => maximalRealSubfield E
local instance (b : ℕ) : Algebra baseField (layerField ℓ E b) :=
  ((algebraMap E (layerField ℓ E b)).comp (algebraMap baseField E)).toAlgebra

variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "Klayer" => layerField ℓ E b
local notation "bad" => New.placesDividing Klayer ℓ
local notation "modulus" => layerPlacesAbove ℓ E b q

/-- The integral endomorphism of the localized ray group in the cyclotomic layer. -/
abbrev layerRayAction (g : Gal(New.Ω / E)) (ε : Bool) :
    Module.End ℤ (Additive (IdeleRayClassGroup Klayer bad modulus)) :=
  (twistRayClassAut (ℓ := ℓ) b (S := bad) (T := modulus) g ε
    (placesDividing_stable_twist b g ε) (layerPlacesAbove_stable_twist b g ε q)).toAdditive.toIntLinearEquiv.toLinearMap

theorem layerRayProjection_twist (g : Gal(New.Ω / E)) (ε : Bool) (x : (galoisClassRep baseField Klayer).asModule) :
    let π := classProjection baseField (rayIdeleSubgroup Klayer bad modulus)
    π (integralAction _ (layerAction (ℓ := ℓ) b g ε) x) = layerRayAction (ℓ := ℓ) b q g ε (π x) :=
  finiteRayProjection_equivariant (rayIdeleSubgroup Klayer bad modulus) (layerAction b g ε)
    (layerRayAction b q g ε).toAddMonoidHom (fun _ ↦ rfl) x

/-- The actual twists commute with the native star on the finite ray quotient. -/
theorem layerRayAction_commutes_star (g : Gal(New.Ω / E)) (ε : Bool) :
    Function.Commute (layerRayAction (ℓ := ℓ) b q g ε) (layerRayAction b q 1 true) := by
  intro y
  let π := classProjection baseField (rayIdeleSubgroup Klayer bad modulus)
  obtain ⟨x, rfl⟩ := classProjection_surjective (F := baseField) (rayIdeleSubgroup Klayer bad modulus) y
  change layerRayAction b q g ε (layerRayAction b q 1 true (π x)) =
    layerRayAction b q 1 true (layerRayAction b q g ε (π x))
  rw [← layerRayProjection_twist, ← layerRayProjection_twist, ← layerRayProjection_twist, ← layerRayProjection_twist]
  exact congrArg π (integralAction_commute _ (layerAction_commutes_star (ℓ := ℓ) b g ε) x)

end Transport
end Layer
end New.OddPart.RitterWeiss.Tate
