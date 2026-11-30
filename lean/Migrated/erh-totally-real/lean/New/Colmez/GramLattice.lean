import New.Colmez.LatticePoissonBasic

/-!
# The lattice of a rational quadratic space in a real inner product space

Let `V` be a finite-dimensional `ℚ`-vector space with a nondegenerate bilinear form `β`, and
`ρ : V → E` a `ℚ`-linear map to a real inner product space of the same dimension which carries
`β` to the inner product: `⟪ρ x, ρ y⟫ = β x y`.  For a `ℚ`-basis `b` of `V`:

* `linearIndependent_gram`, `gramBasis`: the vectors `ρ (b j)` form an `ℝ`-basis of `E`
  (pair a vanishing combination with the images of the `β`-dual basis), and `ρ` is injective
  (`gram_injective`);
* `gramLattice b ρ`: the `ℤ`-span of the `ρ (b j)`; it is a discrete `ℤ`-lattice
  (`gramLattice_discreteTopology`, `gramLattice_isZLattice`);
* `gramEquiv`: `ρ` identifies the `ℤ`-span of `b` with `gramLattice b ρ`;
* `gramDualEquiv`: `ρ` identifies `{ξ : V | β ξ (b j) ∈ ℤ for all j}` with the dual lattice
  `dualLattice (gramLattice b ρ)` for the inner product.

This is the abstract form of the determinant argument of `New.Colmez.TraceLattice` (there
`V = K`, `β` the trace form); the consumer is Poisson summation over the integer points of
`K^n` (`New.Colmez.IntegerPoisson`).
-/

noncomputable section

namespace ERH.Colmez.Poisson

open Module

open scoped RealInnerProductSpace

variable {V E J : Type*} [AddCommGroup V] [Module ℚ V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Module ℚ E] [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J]
  (b : Basis J ℚ V) (β : LinearMap.BilinForm ℚ V) (hβ : β.Nondegenerate)
  (ρ : V →ₗ[ℚ] E) (hρ : ∀ x y, ⟪ρ x, ρ y⟫ = ((β x y : ℚ) : ℝ))
  (hcard : Fintype.card J = finrank ℝ E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
/-- The `ℤ`-span in `E` of the images under `ρ` of a `ℚ`-basis of `V`. -/
def gramLattice : Submodule ℤ E := Submodule.span ℤ (Set.range fun j ↦ ρ (b j))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
/-- The lattice `gramLattice b ρ` is the image under `ρ` of the `ℤ`-span of `b`. -/
theorem gramLattice_eq_map :
    gramLattice b ρ =
      (Submodule.span ℤ (Set.range b)).map ρ.toAddMonoidHom.toIntLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

include hβ hρ in
omit [FiniteDimensional ℝ E] in
/-- The images under `ρ` of a `ℚ`-basis of `V` are linearly independent over `ℝ`. -/
theorem linearIndependent_gram : LinearIndependent ℝ fun j ↦ ρ (b j) := by
  rw [Fintype.linearIndependent_iff]
  intro t ht k
  have h1 := congrArg (fun z ↦ ⟪ρ (β.dualBasis hβ b k), z⟫) ht
  simp only [inner_sum, inner_smul_right, inner_zero_right, hρ,
    LinearMap.BilinForm.apply_dualBasis_left] at h1
  simpa [apply_ite (Rat.cast : ℚ → ℝ)] using h1

include hβ hρ in
omit [FiniteDimensional ℝ E] in
/-- A map carrying a nondegenerate form to the inner product is injective. -/
theorem gram_injective : Function.Injective ρ := by
  refine (injective_iff_map_eq_zero ρ).2 fun x hx ↦ hβ.1 x fun y ↦ ?_
  have h := hρ x y
  rw [hx, inner_zero_left] at h
  exact_mod_cast h.symm

/-- The images under `ρ` of a `ℚ`-basis of `V`, as an `ℝ`-basis of `E`. -/
def gramBasis : Basis J ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_gram b β hβ ρ hρ) hcard

theorem gramBasis_apply (j : J) : gramBasis b β hβ ρ hρ hcard j = ρ (b j) := by
  rw [gramBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem gramLattice_eq_span_gramBasis :
    gramLattice b ρ = Submodule.span ℤ (Set.range (gramBasis b β hβ ρ hρ hcard)) := by
  rw [gramLattice, gramBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

include hβ hρ hcard in
/-- The lattice `gramLattice b ρ` is discrete. -/
theorem gramLattice_discreteTopology : DiscreteTopology (gramLattice b ρ) := by
  rw [gramLattice_eq_span_gramBasis b β hβ ρ hρ hcard]
  infer_instance

/-- The lattice `gramLattice b ρ` spans `E` over `ℝ`. -/
theorem gramLattice_isZLattice :
    haveI := gramLattice_discreteTopology b β hβ ρ hρ hcard
    IsZLattice ℝ (gramLattice b ρ) := by
  have := gramLattice_discreteTopology b β hβ ρ hρ hcard
  refine ⟨?_⟩
  rw [gramLattice_eq_span_gramBasis b β hβ ρ hρ hcard]
  exact ZSpan.span_top _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
theorem gram_mem_gramLattice {x : V} (hx : x ∈ Submodule.span ℤ (Set.range b)) :
    ρ x ∈ gramLattice b ρ := by
  rw [gramLattice_eq_map]
  exact Submodule.mem_map_of_mem (f := ρ.toAddMonoidHom.toIntLinearMap) hx

include hβ hρ in
omit [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
theorem gramEquiv_bijective :
    Function.Bijective fun x : {x : V // x ∈ Submodule.span ℤ (Set.range b)} ↦
      (⟨ρ x.1, gram_mem_gramLattice b ρ x.2⟩ : gramLattice b ρ) := by
  refine ⟨fun x y h ↦ Subtype.ext (gram_injective β hβ ρ hρ (congrArg Subtype.val h)), fun ℓ ↦ ?_⟩
  obtain ⟨ℓ, hℓ⟩ := ℓ
  have hℓ' := hℓ
  rw [gramLattice_eq_map] at hℓ'
  obtain ⟨x, hx, hxℓ⟩ := hℓ'
  exact ⟨⟨x, hx⟩, Subtype.ext hxℓ⟩

/-- The map `ρ` identifies the `ℤ`-span of the basis `b` with the lattice `gramLattice b ρ`. -/
def gramEquiv : {x : V // x ∈ Submodule.span ℤ (Set.range b)} ≃ gramLattice b ρ :=
  Equiv.ofBijective _ (gramEquiv_bijective b β hβ ρ hρ)

omit [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
theorem gramEquiv_apply (x : {x : V // x ∈ Submodule.span ℤ (Set.range b)}) :
    ((gramEquiv b β hβ ρ hρ x : gramLattice b ρ) : E) = ρ x.1 := rfl

omit [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
/-- Membership of the dual lattice of `gramLattice b ρ` is tested on the generators. -/
theorem mem_dualLattice_gramLattice {μ : E} :
    μ ∈ dualLattice (gramLattice b ρ) ↔ ∀ j, ∃ k : ℤ, ⟪μ, ρ (b j)⟫ = k := by
  rw [mem_dualLattice]
  refine ⟨fun h j ↦ h _ (Submodule.subset_span ⟨j, rfl⟩), fun h ℓ hℓ ↦ ?_⟩
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact h j
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨k + l, by rw [inner_add_right, hk, hl, Int.cast_add]⟩
  | smul a x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨a * k, by rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, hk, Int.cast_mul]⟩

include hρ in
omit [FiniteDimensional ℝ E] [Fintype J] [DecidableEq J] in
theorem gram_mem_dualLattice {ξ : V} (hξ : ∀ j, ∃ k : ℤ, β ξ (b j) = k) :
    ρ ξ ∈ dualLattice (gramLattice b ρ) := by
  refine (mem_dualLattice_gramLattice b ρ).2 fun j ↦ ?_
  obtain ⟨k, hk⟩ := hξ j
  exact ⟨k, by rw [hρ, hk, Rat.cast_intCast]⟩

include hβ hcard in
theorem gramDualEquiv_bijective :
    Function.Bijective fun ξ : {ξ : V // ∀ j, ∃ k : ℤ, β ξ (b j) = k} ↦
      (⟨ρ ξ.1, gram_mem_dualLattice b β ρ hρ ξ.2⟩ : dualLattice (gramLattice b ρ)) := by
  refine ⟨fun x y h ↦ Subtype.ext (gram_injective β hβ ρ hρ (congrArg Subtype.val h)), fun μ ↦ ?_⟩
  choose k hk using (mem_dualLattice_gramLattice b ρ).1 μ.2
  have hξ : ∀ j, β (∑ i, (k i : ℚ) • β.dualBasis hβ b i) (b j) = k j := by
    intro j
    simp [LinearMap.BilinForm.apply_dualBasis_left]
  refine ⟨⟨∑ i, (k i : ℚ) • β.dualBasis hβ b i, fun j ↦ ⟨k j, hξ j⟩⟩, Subtype.ext ?_⟩
  refine InnerProductSpace.ext_inner_right_basis (gramBasis b β hβ ρ hρ hcard) fun j ↦ ?_
  rw [gramBasis_apply, hρ, hξ, hk, Rat.cast_intCast]

/-- The map `ρ` identifies the vectors of `V` whose `β`-pairings with the basis `b` are
integers with the dual lattice of `gramLattice b ρ` for the inner product. -/
def gramDualEquiv :
    {ξ : V // ∀ j, ∃ k : ℤ, β ξ (b j) = k} ≃ dualLattice (gramLattice b ρ) :=
  Equiv.ofBijective _ (gramDualEquiv_bijective b β hβ ρ hρ hcard)

theorem gramDualEquiv_apply (ξ : {ξ : V // ∀ j, ∃ k : ℤ, β ξ (b j) = k}) :
    ((gramDualEquiv b β hβ ρ hρ hcard ξ : dualLattice (gramLattice b ρ)) : E) = ρ ξ.1 := rfl

end ERH.Colmez.Poisson
