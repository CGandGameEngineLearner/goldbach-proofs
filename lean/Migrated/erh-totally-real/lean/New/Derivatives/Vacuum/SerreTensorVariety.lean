import New.Derivatives.Vacuum.SerreTensorCMLattice
import New.Derivatives.Vacuum.IdempotentKernelUniformisation

/-!
# The abelian variety of the dictionary lattice of a CM field, as a tensor product over a subfield

Let `E` be a CM field with Weil data and `E₀ ⊆ E` a number field with a family `ψ x : E₀ →+* ℂ`
of embeddings to which the CM type of `E` restricts. Let `A₀` be an abelian variety over `ℂ` with
an action of the integers of `E₀`, a projective embedding and a uniformisation by `ℂ^X₀` whose
lattice is the set of the vectors `(c₀ x · ψ x γ)_x`, `γ` an integer of `E₀`. This file constructs
the abelian variety with complex torus `ℂ^Φ / realLattice E Unit` and the action of the integers
of `E` as the kernel of an idempotent matrix on a power of `A₀`: the tensor product of `A₀` with
the projective module `𝔞₀` over the integers of `E₀`.

Nothing is assumed on `E₀` beyond the embeddings: no Weil data and no roots of unity. In the
cyclotomic tower `P.E s` over the host `P.F`, the bottom `E₀` can be `P.E 0`
(`New.Parameters.exists_stageVariety`) or the host `P.F` itself.

## Main statements

* `New.exists_serreTensor_abelianVariety_presentation`: with the presentation of the lattice as
  the image of the idempotent `r 1`.
* `New.exists_serreTensor_abelianVariety`.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry NumberField LineBundle Variety PointFn Space Module

local notation "ℂS" => Spec (CommRingCat.of ℂ)

variable {E₀ E : Type} [Field E₀] [NumberField E₀] [Field E] [CMType E] [WeilData E]
  [Algebra E₀ E]

/-- **The abelian variety of the dictionary lattice as a tensor product, with the presentation
of the lattice.** Let the CM type of `E`
restrict to the embeddings `ψ x` of `E₀` (`hΦ`), let the lattice `𝔞₀` of `E` be stable under the
integers of `E` (`h_int`), and let `A₀` be an abelian scheme over `ℂ` with an action of `𝓞 E₀`, a
projective embedding `N` whose class satisfies the parallelogram law, and a uniformisation `u₀` by
`ℂ^X₀`, compatible with the action, whose lattice is the set of the vectors `(c₀ x · ψ x γ)_x`
for the integers `γ` of `E₀`. Then there are a size `m + 1`, an additive and multiplicative map
`r` from `𝓞 E` to the matrices over `𝓞 E₀`, and an abelian scheme `K` over `ℂ` with an action of
`𝓞 E`, a projective embedding `M` whose class satisfies the parallelogram law, relative dimension
the number of infinite places of `E`, and a uniformisation `u` by `ℂ^(Φ × Unit)`, compatible with
the action of `𝓞 E`, with lattice `realLattice E Unit`; `K` is the kernel of the idempotent
`matEnd (r 1)` of `A₀^(m+1)`, with inclusion `i` and retraction `ρ`, and `c` in `𝓞 E` acts on `K`
through `matEnd (r c)`. Moreover, for the submodule `L` of `E` over `𝓞 E₀` with the elements of
`𝔞₀`, `r 1` is the matrix of `i' ∘ p'` for linear maps `i' : L → (𝓞 E₀)^(m+1)` and `p'` back with
`p' ∘ i' = id`. -/
theorem exists_serreTensor_abelianVariety_presentation {X₀ : Type} [Fintype X₀] (ψ : X₀ → E₀ →+* ℂ)
    (c₀ : X₀ → ℂ) (hc₀ : ∀ x, c₀ x ≠ 0) (res : InfinitePlace E → X₀)
    (hΦ : ∀ (w : InfinitePlace E) (x : E₀), Φ w (algebraMap E₀ E x) = ψ (res w) x)
    (h_int : ∀ (c : 𝓞 E) (γ : Unit → E), γ ∈ idealLattice E Unit →
      (c : E) • γ ∈ idealLattice E Unit)
    (L : Submodule (𝓞 E₀) E) (hL : ∀ x, x ∈ L ↔ (fun _ : Unit ↦ x) ∈ idealLattice E Unit)
    {A₀ : Over ℂS} [IsAbelianScheme A₀] [ModuleObj (𝓞 E₀) A₀] {κ : Type} [Finite κ]
    {N : LineBundle A₀.left κ} (hN : N.IsProjEmbedding A₀.hom)
    (hN_par : N.picClass.ParallelogramLaw) (u₀ : Uniformisation A₀ (X₀ → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 E₀) (z : X₀ → ℂ), u₀.expMap (diagAction ψ d z) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔ ∃ γ : 𝓞 E₀, (fun x ↦ c₀ x * ψ x (γ : E₀)) = z) :
    ∃ (m : ℕ) (r : 𝓞 E → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 E₀)) (K : Over ℂS)
      (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 E) K) (ι : Type) (_ : Finite ι)
      (M : LineBundle K.left ι) (u : Uniformisation K (InfinitePlace E × Unit → ℂ))
      (i : K ⟶ powObj A₀ m) (ρ : powObj A₀ m ⟶ K),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) K.hom ∧
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        u.expMap (cmActionFock E Unit d z) = d • u.expMap z) ∧
      u.lattice = realLattice E Unit ∧
      IsClosedImmersion i.left ∧ IsAdditive i ∧ IsAdditive ρ ∧ ρ ≫ i = matEnd (r 1) ∧
      i ≫ ρ = 𝟙 K ∧
      (∀ {T' : Over ℂS} (c : 𝓞 E) (x : T' ⟶ K), (c • x) ≫ i = x ≫ i ≫ matEnd (r c)) ∧
      ∃ (i' : L →ₗ[𝓞 E₀] (Fin (m + 1) → 𝓞 E₀)) (p' : (Fin (m + 1) → 𝓞 E₀) →ₗ[𝓞 E₀] L),
        (∀ y, p' (i' y) = y) ∧ r 1 = LinearMap.toMatrix' (i' ∘ₗ p') := by
  obtain ⟨m, r, T, S', hr_add, hr_mul, hST, hTS, hF', hΛ, i', p', hpi', hr_one⟩ :=
    exists_serreTensor_presentation ψ c₀ hc₀ res hΦ h_int L hL u₀.lattice hu₀_L
  obtain ⟨B, hB, hR, i, ρ, u, hi, hi_add, hρ_add, hρi, hiρ, h_act, hM, hM_par, h_dim, -,
      hu_smul, hu_L⟩ :=
    exists_idempotentKernel_uniformisation_of_holomorphic hN hN_par u₀.expMap u₀.surjective
      (fun z ↦ (u₀.immersive z).1) (diagAction ψ) hu₀_smul u₀.lattice
      (fun z ↦ (u₀.eq_zero_iff z).symm) r hr_add hr_mul T S' hST hTS
      (fun c ↦ cmActionFock E Unit c) hF'
  refine ⟨m, r, B, hB, hR, _, inferInstance, _, u, i, ρ, hr_add, hr_mul, hM, hM_par, ?_, hu_smul,
    ?_, hi, hi_add, hρ_add, hρi, hiρ, fun c x ↦ h_act c x, i', p', hpi', hr_one⟩
  · have h_rank : Module.finrank ℂ (InfinitePlace E × Unit → ℂ) =
        Fintype.card (InfinitePlace E) := by simp
    rwa [h_rank] at h_dim
  · ext z
    exact (hu_L z).trans (hΛ z).symm

/-- **The abelian variety of the dictionary lattice as a tensor product.** Let the CM type of `E`
restrict to the embeddings `ψ x` of `E₀` (`hΦ`), let the lattice `𝔞₀` of `E` be stable under the
integers of `E` (`h_int`), and let `A₀` be an abelian scheme over `ℂ` with an action of `𝓞 E₀`, a
projective embedding `N` whose class satisfies the parallelogram law, and a uniformisation `u₀` by
`ℂ^X₀`, compatible with the action, whose lattice is the set of the vectors `(c₀ x · ψ x γ)_x`
for the integers `γ` of `E₀`. Then there are a size `m + 1`, an additive and multiplicative map
`r` from `𝓞 E` to the matrices over `𝓞 E₀`, and an abelian scheme `K` over `ℂ` with an action of
`𝓞 E`, a projective embedding `M` whose class satisfies the parallelogram law, relative dimension
the number of infinite places of `E`, and a uniformisation `u` by `ℂ^(Φ × Unit)`, compatible with
the action of `𝓞 E`, with lattice `realLattice E Unit`; `K` is the kernel of the idempotent
`matEnd (r 1)` of `A₀^(m+1)`, with inclusion `i` and retraction `ρ`, and `c` in `𝓞 E` acts on `K`
through `matEnd (r c)`. -/
theorem exists_serreTensor_abelianVariety {X₀ : Type} [Fintype X₀] (ψ : X₀ → E₀ →+* ℂ)
    (c₀ : X₀ → ℂ) (hc₀ : ∀ x, c₀ x ≠ 0) (res : InfinitePlace E → X₀)
    (hΦ : ∀ (w : InfinitePlace E) (x : E₀), Φ w (algebraMap E₀ E x) = ψ (res w) x)
    (h_int : ∀ (c : 𝓞 E) (γ : Unit → E), γ ∈ idealLattice E Unit →
      (c : E) • γ ∈ idealLattice E Unit)
    {A₀ : Over ℂS} [IsAbelianScheme A₀] [ModuleObj (𝓞 E₀) A₀] {κ : Type} [Finite κ]
    {N : LineBundle A₀.left κ} (hN : N.IsProjEmbedding A₀.hom)
    (hN_par : N.picClass.ParallelogramLaw) (u₀ : Uniformisation A₀ (X₀ → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 E₀) (z : X₀ → ℂ), u₀.expMap (diagAction ψ d z) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔ ∃ γ : 𝓞 E₀, (fun x ↦ c₀ x * ψ x (γ : E₀)) = z) :
    ∃ (m : ℕ) (r : 𝓞 E → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 E₀)) (K : Over ℂS)
      (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 E) K) (ι : Type) (_ : Finite ι)
      (M : LineBundle K.left ι) (u : Uniformisation K (InfinitePlace E × Unit → ℂ))
      (i : K ⟶ powObj A₀ m) (ρ : powObj A₀ m ⟶ K),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) K.hom ∧
      (∀ (d : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
        u.expMap (cmActionFock E Unit d z) = d • u.expMap z) ∧
      u.lattice = realLattice E Unit ∧
      IsClosedImmersion i.left ∧ IsAdditive i ∧ IsAdditive ρ ∧ ρ ≫ i = matEnd (r 1) ∧
      i ≫ ρ = 𝟙 K ∧
      ∀ {T' : Over ℂS} (c : 𝓞 E) (x : T' ⟶ K), (c • x) ≫ i = x ≫ i ≫ matEnd (r c) := by
  obtain ⟨m, r, K, hK, hRK, ι, hι, M, u, i, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, -⟩ :=
    exists_serreTensor_abelianVariety_presentation ψ c₀ hc₀ res hΦ h_int
      (latticeSubmodule E₀ h_int) (fun _ ↦ Iff.rfl) hN hN_par u₀ hu₀_smul hu₀_L
  exact ⟨m, r, K, hK, hRK, ι, hι, M, u, i, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    fun c x ↦ h13 c x⟩

end New
