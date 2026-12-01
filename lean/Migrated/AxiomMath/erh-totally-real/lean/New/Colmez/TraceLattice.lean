import Mathlib
import New.Colmez.GlobalAddChar
import New.Colmez.LatticePoissonBasic

/-!
# The Minkowski embedding of a totally real field and the trace form

For a totally real number field `K` the map `realVec : K → ℝ^{InfinitePlace K}`,
`x ↦ (σ_v(x))_v`, carries the trace form to the standard inner product:
`⟪realVec x, realVec y⟫ = Tr_{K/ℚ}(x y)` (`inner_realVec`).  Hence the images of a `ℚ`-basis of
`K` are `ℝ`-linearly independent (`linearIndependent_realVec`: the Gram matrix is the trace
matrix, of nonzero determinant) and form an `ℝ`-basis of the Euclidean space (`realBasis`).

Consumer: Poisson summation for the theta series of Yuan–Zhang §6.1 — the lattices of
fractional ideals in `ℝ^{InfinitePlace K}` and their duals for the trace form
(`Poisson.lattice_poisson_complexGaussian`, `Poisson.dualLattice_span_eq`).
-/

noncomputable section

namespace ERH.Colmez

open NumberField Module

open scoped RealInnerProductSpace

variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The Minkowski embedding `x ↦ (σ_v(x))_v` of a totally real field, as a `ℚ`-linear map. -/
def realVec : K →ₗ[ℚ] EuclideanSpace ℝ (InfinitePlace K) where
  toFun x := WithLp.toLp 2 fun v ↦ realEmb K v x
  map_add' x y := by
    ext v
    simp
  map_smul' q x := by
    ext v
    simp [Algebra.smul_def]

lemma realVec_apply (x : K) (v : InfinitePlace K) : realVec K x v = realEmb K v x := rfl

/-- **The Minkowski embedding carries the trace form to the inner product.** -/
theorem inner_realVec (x y : K) :
    ⟪realVec K x, realVec K y⟫ = ((Algebra.trace ℚ K (x * y) : ℚ) : ℝ) := by
  rw [trace_eq_sum_realEmb]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, realVec_apply, map_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

variable {K}

/-- The images of a `ℚ`-basis of `K` are linearly independent over `ℝ`. -/
theorem linearIndependent_realVec {J : Type*} [Fintype J] [DecidableEq J] (b : Basis J ℚ K) :
    LinearIndependent ℝ fun j ↦ realVec K (b j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- pair with `realVec (b k)`: the trace matrix kills `c`
  have hM : ((Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℝ)).mulVec c = 0 := by
    funext k
    have h1 := congrArg (fun z ↦ ⟪realVec K (b k), z⟫) hc
    simp only [inner_sum, inner_smul_right, inner_zero_right, inner_realVec] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Pi.zero_apply, eq_ratCast]
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdet : ((Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℝ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Algebra.traceMatrix_of_basis]
    exact (map_ne_zero _).2 (det_traceForm_ne_zero b)
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hM
  exact fun j ↦ congrFun hc0 j

variable (K) in
/-- A totally real field has `[K : ℚ]` infinite places. -/
lemma card_infinitePlace_eq_finrank : Fintype.card (InfinitePlace K) = finrank ℚ K := by
  rw [NumberField.IsTotallyReal.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.nrComplexPlaces_eq_zero_iff.2 (inferInstance : NumberField.IsTotallyReal K),
    add_zero]

lemma card_basis_eq_finrank_euclidean {J : Type*} [Fintype J] (b : Basis J ℚ K) :
    Fintype.card J = finrank ℝ (EuclideanSpace ℝ (InfinitePlace K)) := by
  rw [finrank_euclideanSpace, card_infinitePlace_eq_finrank K, Module.finrank_eq_card_basis b]

/-- **The Minkowski images of a `ℚ`-basis of `K` form an `ℝ`-basis of `ℝ^{InfinitePlace K}`.** -/
def realBasis {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (b : Basis J ℚ K) :
    Basis J ℝ (EuclideanSpace ℝ (InfinitePlace K)) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_realVec b)
    (card_basis_eq_finrank_euclidean b)

lemma realBasis_apply {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (b : Basis J ℚ K)
    (j : J) : realBasis b j = realVec K (b j) := by
  rw [realBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- **The dual basis of the Minkowski basis for the inner product is the Minkowski image of the
trace-dual basis.** -/
theorem dualBasis_realBasis {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (b : Basis J ℚ K) (i : J) :
    LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (InfinitePlace K)))
        Poisson.innerₗ_nondegenerate (realBasis b) i = realVec K (b.traceDual i) := by
  set D := LinearMap.BilinForm.dualBasis (innerₗ (EuclideanSpace ℝ (InfinitePlace K)))
    Poisson.innerₗ_nondegenerate (realBasis b) with hD
  refine (D.repr.injective (Finsupp.ext fun j ↦ ?_)).symm
  rw [hD, LinearMap.BilinForm.dualBasis_repr_apply, ← hD, Basis.repr_self, realBasis_apply]
  change ⟪realVec K (b.traceDual i), realVec K (b j)⟫ = _
  rw [inner_realVec, Module.Basis.trace_traceDual_mul, Finsupp.single_apply]
  by_cases h : j = i
  · subst h
    simp
  · have h' : ¬ i = j := fun h'' ↦ h h''.symm
    simp [h, h']

/-- **The dual of the lattice spanned by the Minkowski images of a `ℚ`-basis** is spanned by the
images of the trace-dual basis. -/
theorem dualLattice_span_realBasis {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (b : Basis J ℚ K) :
    Poisson.dualLattice (Submodule.span ℤ (Set.range (realBasis b))) =
      Submodule.span ℤ (Set.range fun i ↦ realVec K (b.traceDual i)) := by
  rw [Poisson.dualLattice_span_eq]
  congr 2
  funext i
  exact dualBasis_realBasis b i

end ERH.Colmez
