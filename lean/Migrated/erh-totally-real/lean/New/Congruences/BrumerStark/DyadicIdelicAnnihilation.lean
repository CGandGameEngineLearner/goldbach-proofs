import New.Congruences.FirstOrder.RitterWeissRayCone

/-!
# From the Ritter–Weiss module to the finite idèlic ray classes: annihilation on minus parts

Team T1 (Brumer–Stark conclusions), dyadic statement `ERH.DKSWAtTwoInput`; consumer of erh-18's
`New.OddPart.RitterWeiss.Tate.exists_dyadic_idelic_minus_injection` (Dasgupta–Kakde–Silliman–Wang,
arXiv 2310.16399, Proposition 4.7 in case (A), on the assembled Tate cone).

Theorem 1.2 of the source gives `Fitt_{ℤ₂[G]_-} (∇_{2,-}) = (Θ)`; Fitting ideals annihilate, so `Θ`
kills `ℤ₂ ⊗ ∇ / (1 + c) ∇`.  This file proves the step from there to the class module:

* `dyadic_idelic_annihilation`: an element `θ` of the integral group ring that kills
  `ℤ₂ ⊗ (∇ / (1 + c) ∇)` (`∇` the assembled module of the local-global Tate square) kills
  `ℤ₂ ⊗ (Cl / (1 + c) Cl)`, where `Cl` is the finite idèlic ray class group
  `(𝔸_f)ˣ / (Kˣ · V)` of the square: for every idèle class `x`, the class of `θ x` is zero.

* `dyadic_idelic_character_annihilation`: hence every homomorphism `ψ` from `Cl` to a
  `ℤ₂`-module with `ψ ∘ (1 + c) = 0` satisfies `ψ (θ x) = 0`.

Next consumer: the passage to the characters of `Gal (Ω / H_b)`
(`New.OddPart.annihilation_of_equivariant_surjection` through the duality of node D2), which
gives `RayLocalizedAnnihilationStatement 2` and then `LocalizedAnnihilationStatement 2`.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap NumberField
open scoped MonoidAlgebra NumberField.AdeleRing TensorProduct

variable {D : Type} [Group D] {J : Type} (S : J → Subgroup D) {P : J → Type}
  [∀ j, AddCommGroup (P j)] {τ : ∀ j, Representation ℤ (S j) (P j)}
  {K : Type} [Field K] [NumberField K]
  {ρ : Representation ℤ D (Additive (IdeleClassGroup (𝓞 K) K))}
  (emb : ∀ j, (τ j).IntertwiningMap (ρ.comp (S j).subtype))
  (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) (V : Subgroup (𝔸f K)ˣ)
  (hV : ∀ w ∈ B, (locIdele w).range ≤ V)
  (place : J → D → B ⊕ A) (cover : ∀ i, ∃ j g, place j g = i)
  (loc : ∀ j g, range ((ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ g) ∘ₗ (emb j).toLinearMap) =
    classSubmodule ρ (exceptionalImage B A (place j g)))
  [Fintype D] [TopologicalSpace D] [Fintype J] [∀ j, Fintype (S j)]
  [TopologicalSpace (Additive (IdeleClassGroup (𝓞 K) K))]
  [DiscreteTopology (Additive (IdeleClassGroup (𝓞 K) K))]
  [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  (F : New.Z2 ρ) (p : ∀ j, New.Z2 (τ j))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (emb j))

/-- If `1 ⊗ q = 0` in `ℤ₂ ⊗ Q`, every homomorphism from `Q` to a `ℤ₂`-module kills `q`. -/
theorem apply_eq_zero_of_one_tmul_eq_zero {Q Z : Type*} [AddCommGroup Q] [AddCommGroup Z]
    [Module ℤ_[2] Z] (ψ : Q →+ Z) {q : Q} (hq : (1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0) : ψ q = 0 := by
  let b : ℤ_[2] →ₗ[ℤ] Q →ₗ[ℤ] Z := LinearMap.mk₂ ℤ (fun n q ↦ n • ψ q)
    (fun n m q ↦ add_smul n m (ψ q)) (fun k n q ↦ smul_assoc k n (ψ q))
    (fun n q q' ↦ by rw [map_add, smul_add])
    (fun k n q ↦ by rw [map_zsmul, smul_comm])
  have h := congrArg (TensorProduct.lift b) hq
  rw [TensorProduct.lift.tmul, map_zero] at h
  simpa [b] using h

include hV cover loc in
/-- **Annihilation descends from `∇_{2,-}` to the idèlic ray classes.** With the data of
`exists_dyadic_idelic_minus_injection` (a place of the family fixed by `c`): if `θ ∈ ℤ[D]` kills
`ℤ₂ ⊗ (∇ / (1 + c) ∇)`, then it kills `ℤ₂ ⊗ (Cl / (1 + c) Cl)`. -/
theorem dyadic_idelic_annihilation
    (hA : ∀ w ∉ A, w.IsComplex)
    (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x))
    (c : D) (hc : c * c = 1) {j₀ : J} (hfix : c ∈ S j₀) (θ : ℤ[D])
    (hθ : ∀ t : AssembledModule F S p emb h (residualCoefficient ρ (residualUnits B V) A hA r hr),
      (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • t) :
        AssembledModule F S p emb h (residualCoefficient ρ (residualUnits B V) A hA r hr) ⧸
          normImage c (AssembledModule F S p emb h
            (residualCoefficient ρ (residualUnits B V) A hA r hr))) = 0)
    (x : ρ.asModule) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv (θ • x))) :
        Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) ⧸ rayNorm ρ V c) = 0 := by
  obtain ⟨f, hf, hform⟩ := exists_dyadic_idelic_minus_injection S emb B A V hV place cover loc
    F p h hA r hr c hc hfix
  apply hf
  rw [map_zero, hform 1 (θ • x), Submodule.Quotient.mk_smul, map_smul]
  exact hθ _

include hV cover loc in
/-- **Annihilation of the minus characters of the idèlic ray class group.** Under the hypotheses
of `dyadic_idelic_annihilation`: every homomorphism `ψ` from the finite idèlic ray class group to
a `ℤ₂`-module that vanishes on `(1 + c) Cl` (a character of the minus part) kills `θ x` for every
idèle class `x`. -/
theorem dyadic_idelic_character_annihilation
    (hA : ∀ w ∉ A, w.IsComplex)
    (r : Representation ℤ D (Additive (residualSource (residualUnits B V) A)))
    (hr : ∀ g x, (residualClassMap (residualUnits B V) A hA).toAdditive (r g x) =
      ρ g ((residualClassMap (residualUnits B V) A hA).toAdditive x))
    (c : D) (hc : c * c = 1) {j₀ : J} (hfix : c ∈ S j₀) (θ : ℤ[D])
    (hθ : ∀ t : AssembledModule F S p emb h (residualCoefficient ρ (residualUnits B V) A hA r hr),
      (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • t) :
        AssembledModule F S p emb h (residualCoefficient ρ (residualUnits B V) A hA r hr) ⧸
          normImage c (AssembledModule F S p emb h
            (residualCoefficient ρ (residualUnits B V) A hA r hr))) = 0)
    {Z : Type*} [AddCommGroup Z] [Module ℤ_[2] Z]
    (ψ : Additive ((𝔸f K)ˣ ⧸ (principalIdele.range ⊔ V)) →+ Z)
    (hψ : ∀ y : ρ.asModule, ψ ((finiteRayProjection K V).toAdditive
      (ρ.asModuleEquiv (y + MonoidAlgebra.of ℤ D c • y))) = 0)
    (x : ρ.asModule) :
    ψ ((finiteRayProjection K V).toAdditive (ρ.asModuleEquiv (θ • x))) = 0 := by
  have hle : rayNorm ρ V c ≤ LinearMap.ker ψ.toIntLinearMap := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact hψ y
  have h0 := dyadic_idelic_annihilation S emb B A V hV place cover loc F p h hA r hr c hc hfix θ
    hθ x
  exact apply_eq_zero_of_one_tmul_eq_zero
    ((rayNorm ρ V c).liftQ ψ.toIntLinearMap hle).toAddMonoidHom h0

end New.OddPart.RitterWeiss.Tate
