import New.Derivatives.Vacuum.RealLatticeAbelianVariety
import New.Derivatives.Vacuum.StageTower
import New.Derivatives.Vacuum.SerreTensorCMLattice
import New.Derivatives.Vacuum.IdempotentKernelUniformisation

/-!
# The physical CM abelian varieties as tensor products of one variety

For the cyclotomic tower `P.E s` over the host `P.F`, this file constructs

* `New.Parameters.cmBase P`: the abelian variety over `ℂ` with complex torus `ℂ^Φ₀ / Φ₀(𝓞 (P.E 0))`,
  with the action of the integers of the bottom stage `P.E 0`, its projective embedding, its
  uniformisation and theta coordinates;
* for every stage `s`, a size `P.stageRank s + 1` and an additive, multiplicative map
  `P.stageMatrix s` from the integers of `P.E s` to the matrices over the integers of `P.E 0`
  (a presentation of the half-ideal lattice of `P.E s` as a projective module over the integers of
  `P.E 0`);
* `New.Parameters.exists_stageVariety`: the abelian variety over `ℂ` with complex torus
  `ℂ^Φ / realLattice (P.E s) Unit` and its action of the integers of `P.E s`, as the kernel of the
  idempotent `matEnd (P.stageMatrix s 1)` of the power `(P.cmBase)^(P.stageRank s + 1)`, with the
  inclusion and the retraction.

So every stage variety is the tensor product of the single variety `P.cmBase` with a projective
module, defined by equations inside a power of `P.cmBase`. The same equations define it over any
base over which `P.cmBase` has a model with the action of the integers of `P.E 0`.
-/

noncomputable section

namespace New

open CategoryTheory AlgebraicGeometry NumberField LineBundle Variety ThetaTori PointFn Space
  Module

local notation "ℂS" => Spec (CommRingCat.of ℂ)

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)

/-- **The abelian variety of the integers of the bottom stage.** There is an abelian scheme `A`
over `ℂ` with an action of the integers of `P.E 0`, embedded in projective space by a linear
system `N` whose class satisfies the parallelogram law, of relative dimension the number of
infinite places of `P.E 0`, with a uniformisation `u` by `ℂ^(Φ × Unit)` whose period lattice is
the set of the images of the integers of `P.E 0`, compatible with the actions of the integers, and
along which the points have homogeneous coordinates `θ k z` analytic in `z`. -/
theorem exists_cmBase :
    ∃ (A : Over ℂS) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E 0)) A) (κ : Type)
      (_ : Finite κ) (N : LineBundle A.left κ)
      (u : Uniformisation A (InfinitePlace (P.E 0) × Unit → ℂ))
      (θ : κ → (InfinitePlace (P.E 0) × Unit → ℂ) → ℂ),
      N.IsProjEmbedding A.hom ∧ N.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E 0))) A.hom ∧
      (∀ (d : 𝓞 (P.E 0)) (z : InfinitePlace (P.E 0) × Unit → ℂ),
        u.expMap (cmActionFock (P.E 0) Unit d z) = d • u.expMap z) ∧
      (∀ z, z ∈ u.lattice ↔ ∃ γ : 𝓞 (P.E 0), realImage (fun _ : Unit ↦ (γ : P.E 0)) = z) ∧
      (∀ (j : κ) (z : InfinitePlace (P.E 0) × Unit → ℂ), AnalyticAt ℂ (θ j) z) ∧
      ∀ z : InfinitePlace (P.E 0) × Unit → ℂ,
        N.IsHomogeneousCoords (u.expMap z).left fun j : κ ↦ θ j z := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace (P.E 0)) := inferInstance
  let _ : CMBase (P.E 0) := basedWeilType v
  obtain ⟨β, -, a, -, h⟩ := P.exists_rankOnePEL_at 0 v ∅
  obtain ⟨D, hD, -⟩ := h (a : ℕ) (by exact_mod_cast a.ne_zero) dvd_rfl
  have : Unique D.Index := (hD ▸ (inferInstance : Unique (Fin 1)) : Unique (Fin D.rank))
  obtain ⟨A, hA, hO, N, u, θ, hN, hN_par, h_dim, hu_smul, hu_L, hθ, h_coords⟩ :=
    exists_abelianVariety_integers D
  exact ⟨A, hA, hO, _, inferInstance, N, u, θ, hN, hN_par, h_dim, hu_smul, hu_L, hθ, h_coords⟩

/-- The abelian variety over `ℂ` with complex torus `ℂ^Φ₀ / Φ₀(𝓞 (P.E 0))`: the variety of the
integers of the bottom stage, of which every stage variety is a tensor product. -/
def cmBase : Over ℂS := P.exists_cmBase.choose

instance : IsAbelianScheme P.cmBase := P.exists_cmBase.choose_spec.choose

instance : ModuleObj (𝓞 (P.E 0)) P.cmBase := P.exists_cmBase.choose_spec.choose_spec.choose

/-- The index set of the homogeneous coordinates of the projective embedding of `P.cmBase`. -/
def cmBaseIndex : Type := P.exists_cmBase.choose_spec.choose_spec.choose_spec.choose

instance : Finite P.cmBaseIndex :=
  P.exists_cmBase.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- A linear system that embeds `P.cmBase` in projective space. -/
def cmBaseBundle : LineBundle P.cmBase.left P.cmBaseIndex :=
  P.exists_cmBase.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The uniformisation of `P.cmBase` by `ℂ^(Φ × Unit)`. -/
def cmBaseUniformisation : Uniformisation P.cmBase (InfinitePlace (P.E 0) × Unit → ℂ) :=
  P.exists_cmBase.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Homogeneous coordinates of the points of `P.cmBase` along its uniformisation. -/
def cmBaseTheta : P.cmBaseIndex → (InfinitePlace (P.E 0) × Unit → ℂ) → ℂ :=
  P.exists_cmBase.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose

/-- The properties of `P.cmBase`, its embedding, its uniformisation and its coordinates. -/
theorem cmBase_spec :
    P.cmBaseBundle.IsProjEmbedding P.cmBase.hom ∧ P.cmBaseBundle.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E 0))) P.cmBase.hom ∧
      (∀ (d : 𝓞 (P.E 0)) (z : InfinitePlace (P.E 0) × Unit → ℂ),
        P.cmBaseUniformisation.expMap (cmActionFock (P.E 0) Unit d z) =
          d • P.cmBaseUniformisation.expMap z) ∧
      (∀ z, z ∈ P.cmBaseUniformisation.lattice ↔
        ∃ γ : 𝓞 (P.E 0), realImage (fun _ : Unit ↦ (γ : P.E 0)) = z) ∧
      (∀ (j : P.cmBaseIndex) (z : InfinitePlace (P.E 0) × Unit → ℂ),
        AnalyticAt ℂ (P.cmBaseTheta j) z) ∧
      ∀ z : InfinitePlace (P.E 0) × Unit → ℂ,
        P.cmBaseBundle.IsHomogeneousCoords (P.cmBaseUniformisation.expMap z).left
          fun j : P.cmBaseIndex ↦ P.cmBaseTheta j z :=
  P.exists_cmBase.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec

/-- **The half-ideal lattice of a stage as a projective module over the bottom stage.** For every
stage `s` there are a size `m + 1`, an additive and multiplicative map `r` from the integers of
`P.E s` to the matrices over the integers of `P.E 0`, complex linear maps `T j : ℂ^Φ → ℂ^Φ₀` and a
map `S'` with `S' ∘ T = id`, `T ∘ S' = r 1`, `T (c z) = r c · T z`, such that the lattice
`realLattice (P.E s) Unit` is the set of `z` with all `T j z` in the period lattice of `P.cmBase`. -/
theorem exists_stageData (s : ℕ) :
    ∃ (m : ℕ) (r : 𝓞 (P.E s) → Matrix (Fin (m + 1)) (Fin (m + 1)) (𝓞 (P.E 0)))
      (T : Fin (m + 1) → (InfinitePlace (P.E s) × Unit → ℂ) →L[ℂ]
        (InfinitePlace (P.E 0) × Unit → ℂ))
      (S' : (Fin (m + 1) → InfinitePlace (P.E 0) × Unit → ℂ) →
        (InfinitePlace (P.E s) × Unit → ℂ)),
      (∀ c c', r (c + c') = r c + r c') ∧ (∀ c c', r (c * c') = r c * r c') ∧
      (∀ z, S' (fun j ↦ T j z) = z) ∧
      (∀ v i, T i (S' v) = ∑ j, cmActionFock (P.E 0) Unit (r 1 i j) (v j)) ∧
      (∀ c z i, T i (cmActionFock (P.E s) Unit c z) =
        ∑ j, cmActionFock (P.E 0) Unit (r c i j) (T j z)) ∧
      ∀ z, z ∈ realLattice (P.E s) Unit ↔ ∀ j, T j z ∈ P.cmBaseUniformisation.lattice := by
  let _ : Algebra (P.E 0) (P.E s) := (P.stageZeroHom s).toRingHom.toAlgebra
  exact exists_serreTensor_data (E₀ := P.E 0) (E := P.E s) (P.phi_stageZeroHom s)
    (P.smul_mem_idealLattice_unit s) P.cmBaseUniformisation.lattice P.cmBase_spec.2.2.2.2.1

/-- The stage variety is a direct factor of the power `(P.cmBase)^(P.stageRank s + 1)`. -/
def stageRank (s : ℕ) : ℕ := (P.exists_stageData s).choose

/-- The matrices over the integers of `P.E 0` by which the integers of `P.E s` act on the power
`(P.cmBase)^(P.stageRank s + 1)`; `P.stageMatrix s 1` is the idempotent whose kernel is the stage
variety. -/
def stageMatrix (s : ℕ) :
    𝓞 (P.E s) → Matrix (Fin (P.stageRank s + 1)) (Fin (P.stageRank s + 1)) (𝓞 (P.E 0)) :=
  (P.exists_stageData s).choose_spec.choose

/-- `P.stageMatrix s` is additive. -/
theorem stageMatrix_add (s : ℕ) (c c' : 𝓞 (P.E s)) :
    P.stageMatrix s (c + c') = P.stageMatrix s c + P.stageMatrix s c' :=
  (P.exists_stageData s).choose_spec.choose_spec.choose_spec.choose_spec.1 c c'

/-- `P.stageMatrix s` is multiplicative. -/
theorem stageMatrix_mul (s : ℕ) (c c' : 𝓞 (P.E s)) :
    P.stageMatrix s (c * c') = P.stageMatrix s c * P.stageMatrix s c' :=
  (P.exists_stageData s).choose_spec.choose_spec.choose_spec.choose_spec.2.1 c c'

/-- **The physical CM abelian variety as a tensor product.** For every stage `s` there is an
abelian scheme `K` over `ℂ` with an action of the integers of `P.E s`, embedded in projective
space by a linear system `M` whose class satisfies the parallelogram law, of relative dimension
the number of infinite places of `P.E s`, with a uniformisation `u` by `ℂ^(Φ × Unit)` whose period
lattice is `realLattice (P.E s) Unit`, compatible with the action of the integers; and `K` is the
kernel of the idempotent `matEnd (P.stageMatrix s 1)` of the power `(P.cmBase)^(P.stageRank s + 1)`:
there are a closed immersion `i` and a retraction `ρ`, both homomorphisms, with
`ρ ≫ i = matEnd (P.stageMatrix s 1)`, `i ≫ ρ = 𝟙`, and an integer `c` of `P.E s` acts on `K` through
`matEnd (P.stageMatrix s c)`. -/
theorem exists_stageVariety (s : ℕ) :
    ∃ (K : Over ℂS) (_ : IsAbelianScheme K) (_ : ModuleObj (𝓞 (P.E s)) K) (ι : Type)
      (_ : Finite ι) (M : LineBundle K.left ι)
      (u : Uniformisation K (InfinitePlace (P.E s) × Unit → ℂ)),
      M.IsProjEmbedding K.hom ∧ M.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) K.hom ∧
      (∀ (d : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ),
        u.expMap (fun p ↦ Φ p.1 (d : P.E s) * z p) = d • u.expMap z) ∧
      u.lattice = realLattice (P.E s) Unit ∧
      ∃ (i : K ⟶ powObj P.cmBase (P.stageRank s)) (ρ : powObj P.cmBase (P.stageRank s) ⟶ K),
        IsClosedImmersion i.left ∧ IsAdditive i ∧ IsAdditive ρ ∧
        ρ ≫ i = matEnd (P.stageMatrix s 1) ∧ i ≫ ρ = 𝟙 K ∧
        ∀ {T' : Over ℂS} (c : 𝓞 (P.E s)) (x : T' ⟶ K),
          (c • x) ≫ i = x ≫ i ≫ matEnd (P.stageMatrix s c) := by
  obtain ⟨hN, hN_par, -, hu₀_smul, -, hθ, h_coords⟩ := P.cmBase_spec
  obtain ⟨T, S', -, -, hST, hTS, hF', hΛ⟩ :=
    (P.exists_stageData s).choose_spec.choose_spec
  obtain ⟨B, hB, hR, i, ρ, M, u, hi, hi_add, hρ_add, hρi, hiρ, h_act, hM, hM_par, h_dim, -,
      hu_smul, hu_L, -⟩ :=
    exists_idempotentKernel_uniformisation hN hN_par P.cmBaseUniformisation.expMap
      P.cmBaseUniformisation.surjective (cmActionFock (P.E 0) Unit) hu₀_smul P.cmBaseTheta hθ
      h_coords P.cmBaseUniformisation.lattice
      (fun z ↦ (P.cmBaseUniformisation.eq_zero_iff z).symm) (P.stageMatrix s)
      (P.stageMatrix_add s) (P.stageMatrix_mul s) T S' hST hTS
      (fun c ↦ cmActionFock (P.E s) Unit c) hF'
  refine ⟨B, hB, hR, _, inferInstance, M, u, hM, hM_par, ?_, hu_smul, ?_, i, ρ, hi, hi_add,
    hρ_add, hρi, hiρ, fun c x ↦ h_act c x⟩
  · have h_rank : Module.finrank ℂ (InfinitePlace (P.E s) × Unit → ℂ) =
        Fintype.card (InfinitePlace (P.E s)) := by simp
    rwa [h_rank] at h_dim
  · ext z
    exact (hu_L z).trans (hΛ z).symm

end Parameters

end New
