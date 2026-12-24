import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.CyclesSwitches

/-!
# Spectral, Random-Walk, Hoffman-Hall, and Hamiltonicity Bridge for Erdos #585

This module provides zero-placeholder canonical bridge theorems connecting `K44`, `Spec`,
`SpectralFoundations`, `SpectralProjections`, `HoffmanRounding`, and `CyclesSwitches`
for Tracks C and D of `2612.05410v1`:

1. **Random-Walk Kernel `Spec.rwPow` Properties**:
   `rwPow_nonneg`, `rwPow_row_sum_eq_one`, `rwPow_reversibility`, `rwPow_add`,
   `rwOp_eq_rwStep_sum`, and `rwMass_succ_le`.
2. **Exact Spectral Orthogonal Decomposition for `Spec.spectralSubspace G ν`**
   via the real symmetric normalized adjacency matrix and `Matrix.IsHermitian.eigenvectorBasis`:
   `spectral_decomp_exists`, `spectral_decomp_energy_add`,
   `spectral_orth_norm_le_two_energy`, and `spectral_subspace_preimage`.
3. **Section 4 Equations (4.1) and (4.2)**:
   `eq42_degNormSq_on_subset`, `eq42_localDirichlet_on_subset`, and
   `eq41_rwPow_le_of_ball_orientation` (via `SpectralFoundations.schur_test_l2`).
4. **Hoffman + Hall Perfect Matching Extractor & Two-Hamiltonian-Cycles Bridge**:
   `conditionB_exists_perfect_matching` (via `HoffmanRounding.hoffman_bipartite_weights` +
   Hall's Marriage Theorem) and `hasTwoEdgeDisjointCycles_of_two_hamiltonian`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ### 1. Random-Walk Kernel `Spec.rwPow` Properties -/

section RandomWalkKernel

variable {V : Type} [Fintype V]

lemma rwStep_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    0 ≤ Spec.rwStep G x y := by
  unfold Spec.rwStep
  split_ifs
  · positivity
  · exact le_rfl

lemma rwStep_row_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x : V) :
    ∑ y : V, Spec.rwStep G x y = 1 := by
  unfold Spec.rwStep
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun y : V => G.Adj x y) = G.neighborFinset x := by
    ext y
    simp
  rw [hfilt, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hpos : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hdeg x).ne'
  field_simp [hpos]

lemma rwStep_reversibility (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x y : V) :
    (G.degree x : ℝ) * Spec.rwStep G x y = (G.degree y : ℝ) * Spec.rwStep G y x := by
  unfold Spec.rwStep
  have hx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hdeg x).ne'
  have hy : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hdeg y).ne'
  by_cases hxy : G.Adj x y
  · have hyx : G.Adj y x := hxy.symm
    simp only [hxy, hyx, ↓reduceIte]
    field_simp [hx, hy]
  · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
    simp [hxy, hyx]

/-- `K44.rwOp G f x = ∑ y, Spec.rwStep G x y * f y`. -/
theorem rwOp_eq_rwStep_sum (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) :
    Conjectures.Erdos.P585.rwOp G f x = ∑ y : V, Spec.rwStep G x y * f y := by
  unfold Conjectures.Erdos.P585.rwOp Spec.rwStep
  have hsum : (∑ y : V, (if G.Adj x y then (1 : ℝ) / (G.degree x : ℝ) else 0) * f y) =
      ∑ y ∈ G.neighborFinset x, ((1 : ℝ) / (G.degree x : ℝ)) * f y := by
    have h1 : ∀ y : V, (if G.Adj x y then (1 : ℝ) / (G.degree x : ℝ) else 0) * f y =
        if G.Adj x y then ((1 : ℝ) / (G.degree x : ℝ)) * f y else 0 := fun y => by
      split_ifs <;> ring
    simp_rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp
  rw [hsum, ← Finset.mul_sum]
  ring

theorem rwPow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (i : ℕ) (x y : V), 0 ≤ Spec.rwPow G i x y
  | 0, x, y => by
    unfold Spec.rwPow
    classical
    split_ifs <;> norm_num
  | i + 1, x, y => by
    unfold Spec.rwPow
    exact Finset.sum_nonneg fun z _ => mul_nonneg (rwStep_nonneg G x z) (rwPow_nonneg G i z y)

theorem rwPow_row_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    ∀ (i : ℕ) (x : V), ∑ y : V, Spec.rwPow G i x y = 1
  | 0, x => by
    unfold Spec.rwPow
    classical
    simp
  | i + 1, x => by
    unfold Spec.rwPow
    rw [Finset.sum_comm]
    have hinner : ∀ z : V, ∑ y : V, Spec.rwStep G x z * Spec.rwPow G i z y = Spec.rwStep G x z := by
      intro z
      rw [← Finset.mul_sum, rwPow_row_sum_eq_one G hdeg i z, mul_one]
    simp_rw [hinner]
    exact rwStep_row_sum_eq_one G hdeg x

lemma rwPow_zero (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (x y : V) :
    Spec.rwPow G 0 x y = if x = y then 1 else 0 := by
  unfold Spec.rwPow
  by_cases h : x = y <;> simp [h]

lemma rwPow_succ (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) (x y : V) :
    Spec.rwPow G (i + 1) x y = ∑ z : V, Spec.rwStep G x z * Spec.rwPow G i z y :=
  rfl

lemma rwPow_one (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Spec.rwPow G 1 x y = Spec.rwStep G x y := by
  classical
  rw [rwPow_succ]
  simp_rw [rwPow_zero]
  simp

theorem rwPow_add (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (i j : ℕ) (x y : V),
      Spec.rwPow G (i + j) x y = ∑ z : V, Spec.rwPow G i x z * Spec.rwPow G j z y
  | 0, j, x, y => by
    classical
    rw [Nat.zero_add]
    simp_rw [rwPow_zero]
    simp
  | i + 1, j, x, y => by
    rw [Nat.succ_add, rwPow_succ]
    simp_rw [rwPow_add G i j, rwPow_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

theorem rwPow_reversibility (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    ∀ (i : ℕ) (x y : V),
      (G.degree x : ℝ) * Spec.rwPow G i x y = (G.degree y : ℝ) * Spec.rwPow G i y x
  | 0, x, y => by
    classical
    rw [rwPow_zero, rwPow_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := fun h => hxy h.symm
      simp [hxy, hyx]
  | i + 1, x, y => by
    have hlhs : (G.degree x : ℝ) * Spec.rwPow G (i + 1) x y =
        ∑ z : V, ((G.degree x : ℝ) * Spec.rwStep G x z) * Spec.rwPow G i z y := by
      rw [rwPow_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hlhs]
    have hstep : ∀ z : V,
        ((G.degree x : ℝ) * Spec.rwStep G x z) * Spec.rwPow G i z y =
          (G.degree y : ℝ) * (Spec.rwPow G i y z * Spec.rwStep G z x) := by
      intro z
      rw [rwStep_reversibility G hdeg x z]
      calc
        ((G.degree z : ℝ) * Spec.rwStep G z x) * Spec.rwPow G i z y
            = Spec.rwStep G z x * ((G.degree z : ℝ) * Spec.rwPow G i z y) := by ring
        _ = Spec.rwStep G z x * ((G.degree y : ℝ) * Spec.rwPow G i y z) := by
            rw [rwPow_reversibility G hdeg i z y]
        _ = (G.degree y : ℝ) * (Spec.rwPow G i y z * Spec.rwStep G z x) := by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [rwPow_add G i 1 y x]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [rwPow_one]

theorem rwMass_succ_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {i : ℕ} {B : Finset V} {β : ℝ}
    (hβ : Spec.rwMassLe G i B β) :
    Spec.rwMassLe G (i + 1) B β := by
  intro x
  unfold Spec.rwMass Spec.rwPow
  rw [Finset.sum_comm]
  calc
    (∑ z : V, ∑ y ∈ B, Spec.rwStep G x z * Spec.rwPow G i z y)
        = ∑ z : V, Spec.rwStep G x z * Spec.rwMass G i z B := by
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ z : V, Spec.rwStep G x z * β :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hβ z) (rwStep_nonneg G x z)
    _ = β := by
          rw [← Finset.sum_mul, rwStep_row_sum_eq_one G hdeg x, one_mul]

lemma degInner_rwOp_selfAdjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f g : V → ℝ) :
    degInner G f (Conjectures.Erdos.P585.rwOp G g) =
      degInner G (Conjectures.Erdos.P585.rwOp G f) g := by
  unfold degInner
  simp_rw [rwOp_eq_rwStep_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hrev := rwStep_reversibility G hdeg x y
  calc
    (G.degree y : ℝ) * f y * (Spec.rwStep G y x * g x)
        = ((G.degree y : ℝ) * Spec.rwStep G y x) * f y * g x := by ring
    _ = ((G.degree x : ℝ) * Spec.rwStep G x y) * f y * g x := by rw [← hrev]
    _ = (G.degree x : ℝ) * (Spec.rwStep G x y * f y) * g x := by ring

lemma rwPow_apply_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : ℕ) (w : V → ℝ) (x : V) :
    (∑ y : V, Spec.rwPow G (i + 1) x y * w y) =
      Conjectures.Erdos.P585.rwOp G (fun z => ∑ y : V, Spec.rwPow G i z y * w y) x := by
  rw [rwOp_eq_rwStep_sum]
  simp_rw [rwPow_succ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring

end RandomWalkKernel

/-! ### 2. Exact Spectral Orthogonal Decomposition for `Spec.spectralSubspace G ν` -/

section SpectralDecomp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Symmetric normalized adjacency matrix `N_{xy} = 1_{x ~ y} / √(d_x d_y)`. -/
noncomputable def normAdj (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun x y =>
    if G.Adj x y then 1 / (Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree y : ℝ)) else 0

omit [DecidableEq V] in
lemma normAdj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (normAdj G).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, normAdj, Matrix.of_apply]
  by_cases h : G.Adj y x
  · have h' : G.Adj x y := h.symm
    simp only [h, h', ↓reduceIte]
    rw [mul_comm]
  · have h' : ¬ G.Adj x y := fun hxy => h hxy.symm
    simp [h, h']

private noncomputable def toNorm (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun x : V => Real.sqrt (G.degree x : ℝ) * f x)

private noncomputable def fromNorm (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : EuclideanSpace ℝ V) : V → ℝ :=
  fun x => u x / Real.sqrt (G.degree x : ℝ)

omit [DecidableEq V] in
private lemma sqrt_deg_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x : V) :
    0 < Real.sqrt (G.degree x : ℝ) :=
  Real.sqrt_pos.2 (Nat.cast_pos.2 (hdeg x))

omit [DecidableEq V] in
private lemma toNorm_fromNorm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (u : EuclideanSpace ℝ V) :
    toNorm G (fromNorm G u) = u := by
  ext x
  simp only [toNorm, fromNorm, WithLp.ofLp_toLp]
  have hne : Real.sqrt (G.degree x : ℝ) ≠ 0 := (sqrt_deg_pos hdeg x).ne'
  field_simp [hne]

omit [DecidableEq V] in
private lemma fromNorm_toNorm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    fromNorm G (toNorm G f) = f := by
  funext x
  simp only [toNorm, fromNorm, WithLp.ofLp_toLp]
  have hne : Real.sqrt (G.degree x : ℝ) ≠ 0 := (sqrt_deg_pos hdeg x).ne'
  field_simp [hne]

omit [DecidableEq V] in
private lemma degInner_eq_euclidean_inner {G : SimpleGraph V} [DecidableRel G.Adj]
    (f g : V → ℝ) :
    degInner G f g = inner ℝ (toNorm G f) (toNorm G g) := by
  unfold degInner toNorm
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree x : ℝ) = (G.degree x : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc
    (G.degree x : ℝ) * f x * g x
        = (Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree x : ℝ)) * f x * g x := by rw [hsq]
    _ = (Real.sqrt (G.degree x : ℝ) * g x) * (Real.sqrt (G.degree x : ℝ) * f x) := by ring

omit [DecidableEq V] in
private lemma rwOp_fromNorm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (u : EuclideanSpace ℝ V) (x : V) :
    Conjectures.Erdos.P585.rwOp G (fromNorm G u) x =
      ((normAdj G).mulVec u x) / Real.sqrt (G.degree x : ℝ) := by
  rw [rwOp_eq_rwStep_sum]
  simp only [Matrix.mulVec, dotProduct, normAdj, Matrix.of_apply, Spec.rwStep, fromNorm]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hx : Real.sqrt (G.degree x : ℝ) ≠ 0 := (sqrt_deg_pos hdeg x).ne'
  have hy : Real.sqrt (G.degree y : ℝ) ≠ 0 := (sqrt_deg_pos hdeg y).ne'
  have hdx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hdeg x).ne'
  by_cases hxy : G.Adj x y
  · simp only [hxy, ↓reduceIte]
    field_simp [hx, hy, hdx]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  · simp [hxy]

/-- The `degInner`-orthonormal eigenbasis of `rwOp G` obtained from `normAdj G`. -/
private noncomputable def rwEigVec (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) : V → ℝ :=
  fromNorm G ((normAdj_isHermitian G).eigenvectorBasis j)

private noncomputable def rwEigVal (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) : ℝ :=
  (normAdj_isHermitian G).eigenvalues j

private noncomputable def rwCoeff (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (j : V) : ℝ :=
  degInner G (rwEigVec G j) f

private lemma rwEigVec_eigen {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (j x : V) :
    Conjectures.Erdos.P585.rwOp G (rwEigVec G j) x = rwEigVal G j * rwEigVec G j x := by
  unfold rwEigVec rwEigVal
  rw [rwOp_fromNorm hdeg]
  have hmv := (normAdj_isHermitian G).mulVec_eigenvectorBasis j
  have hpt : (normAdj G).mulVec ⇑((normAdj_isHermitian G).eigenvectorBasis j) x =
      (normAdj_isHermitian G).eigenvalues j * ((normAdj_isHermitian G).eigenvectorBasis j) x := by
    have := congrFun hmv x
    simpa [Pi.smul_apply, smul_eq_mul] using this
  rw [hpt, fromNorm, mul_div_assoc]

private lemma rwEigVec_orthonormal {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (j k : V) :
    degInner G (rwEigVec G j) (rwEigVec G k) = if j = k then 1 else 0 := by
  rw [degInner_eq_euclidean_inner]
  unfold rwEigVec
  rw [toNorm_fromNorm hdeg, toNorm_fromNorm hdeg]
  have horth := (normAdj_isHermitian G).eigenvectorBasis.orthonormal
  by_cases hjk : j = k
  · subst hjk
    simp [inner_self_eq_norm_sq_to_K, horth.1 j]
  · simp [hjk, horth.2 hjk]

private lemma rwCoeff_eq_inner {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (j : V) :
    rwCoeff G f j = inner ℝ ((normAdj_isHermitian G).eigenvectorBasis j) (toNorm G f) := by
  unfold rwCoeff rwEigVec
  rw [degInner_eq_euclidean_inner, toNorm_fromNorm hdeg]

private lemma rwEigVec_expansion {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (x : V) :
    f x = ∑ j : V, rwCoeff G f j * rwEigVec G j x := by
  let b := (normAdj_isHermitian G).eigenvectorBasis
  have hrep := b.sum_repr' (toNorm G f)
  have hpt : (toNorm G f) x = ∑ j : V, inner ℝ (b j) (toNorm G f) * (b j) x := by
    have h1 := congrArg (fun u : EuclideanSpace ℝ V => u.ofLp x) hrep.symm
    simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
  have hx : Real.sqrt (G.degree x : ℝ) ≠ 0 := (sqrt_deg_pos hdeg x).ne'
  have hfx : f x = (toNorm G f) x / Real.sqrt (G.degree x : ℝ) := by
    simp only [toNorm, WithLp.ofLp_toLp]
    field_simp [hx]
  rw [hfx, hpt, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rwCoeff_eq_inner hdeg f j]
  unfold rwEigVec fromNorm
  rw [mul_div_assoc]

private lemma rwCoeff_sum_eig {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (S : Finset V) (a : V → ℝ) (j : V) :
    rwCoeff G (fun x => ∑ k ∈ S, a k * rwEigVec G k x) j = if j ∈ S then a j else 0 := by
  unfold rwCoeff degInner
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ S,
      (∑ x : V, (G.degree x : ℝ) * rwEigVec G j x * (a k * rwEigVec G k x)) =
        a k * (if j = k then 1 else 0) := by
    intro k _
    have h1 : (∑ x : V, (G.degree x : ℝ) * rwEigVec G j x * (a k * rwEigVec G k x)) =
        a k * degInner G (rwEigVec G j) (rwEigVec G k) := by
      unfold degInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, rwEigVec_orthonormal hdeg j k]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma degInner_parseval {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f g : V → ℝ) :
    degInner G f g = ∑ j : V, rwCoeff G f j * rwCoeff G g j := by
  rw [degInner_eq_euclidean_inner]
  let b := (normAdj_isHermitian G).eigenvectorBasis
  have hparse := b.sum_inner_mul_inner (toNorm G f) (toNorm G g)
  simp_rw [rwCoeff_eq_inner hdeg]
  rw [← hparse]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (toNorm G f) (b j)]

private lemma degNormSq_parseval {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    degNormSq G f = ∑ j : V, (rwCoeff G f j) ^ 2 := by
  unfold degNormSq
  rw [degInner_parseval hdeg f f]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma rwCoeff_rwOp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (j : V) :
    rwCoeff G (Conjectures.Erdos.P585.rwOp G f) j = rwEigVal G j * rwCoeff G f j := by
  unfold rwCoeff
  rw [degInner_rwOp_selfAdjoint G hdeg]
  unfold degInner
  simp_rw [rwEigVec_eigen hdeg j]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma rwCoeff_add {G : SimpleGraph V} [DecidableRel G.Adj]
    (f g : V → ℝ) (j : V) :
    rwCoeff G (fun x => f x + g x) j = rwCoeff G f j + rwCoeff G g j := by
  unfold rwCoeff degInner
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma dirichletEnergy_parseval {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    dirichletEnergy G f = ∑ j : V, (1 - rwEigVal G j) * (rwCoeff G f j) ^ 2 := by
  rw [dirichletEnergy_eq_degInner_sub_rwOp]
  have hsub : degInner G f (fun x => f x - Conjectures.Erdos.P585.rwOp G f x) =
      degNormSq G f - degInner G f (Conjectures.Erdos.P585.rwOp G f) := by
    unfold degNormSq degInner
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub, degNormSq_parseval hdeg f, degInner_parseval hdeg f (Conjectures.Erdos.P585.rwOp G f)]
  simp_rw [rwCoeff_rwOp hdeg f]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma abs_rwEigVal_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (j : V) :
    |rwEigVal G j| ≤ 1 := by
  let φ := rwEigVec G j
  have hnorm : degNormSq G φ = 1 := by
    unfold degNormSq
    simpa using rwEigVec_orthonormal hdeg j j
  have hinner : degInner G φ (Conjectures.Erdos.P585.rwOp G φ) = rwEigVal G j := by
    unfold degInner
    have heig : ∀ x : V, Conjectures.Erdos.P585.rwOp G φ x = rwEigVal G j * φ x :=
      rwEigVec_eigen hdeg j
    simp_rw [heig]
    have h1 : (∑ x : V, (G.degree x : ℝ) * φ x * (rwEigVal G j * φ x)) =
        rwEigVal G j * degNormSq G φ := by
      unfold degNormSq degInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hnorm, mul_one]
  have hle1 : rwEigVal G j ≤ 1 := by
    have hE := dirichletEnergy_nonneg G φ
    rw [dirichletEnergy_eq_degInner_sub_rwOp] at hE
    have hsub : degInner G φ (fun x => φ x - Conjectures.Erdos.P585.rwOp G φ x) =
        degNormSq G φ - degInner G φ (Conjectures.Erdos.P585.rwOp G φ) := by
      unfold degNormSq degInner
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hnorm, hinner] at hE
    linarith
  have hge_neg1 : -1 ≤ rwEigVal G j := by
    have hpos : 0 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x + φ y) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hEq : (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x + φ y) ^ 2 =
        degNormSq G φ + degInner G φ (Conjectures.Erdos.P585.rwOp G φ) := by
      have hsq : ∀ x y : V, (φ x + φ y) ^ 2 = 2 * (φ x ^ 2 + φ y ^ 2) - (φ x - φ y) ^ 2 := by
        intro x y; ring
      have h1 : (1 / 2 : ℝ) * ∑ x : V, ∑ y ∈ G.neighborFinset x, (φ x + φ y) ^ 2 =
          2 * degNormSq G φ - dirichletEnergy G φ := by
        unfold dirichletEnergy localDirichlet
        have hswap : (∑ x : V, ∑ y ∈ G.neighborFinset x, φ y ^ 2) =
            ∑ x : V, ∑ y ∈ G.neighborFinset x, φ x ^ 2 := by
          have ha : ∀ f' : V → V → ℝ,
              (∑ x : V, ∑ y ∈ G.neighborFinset x, f' x y) =
                ∑ x : V, ∑ y : V, if G.Adj x y then f' x y else 0 := fun f' => by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp
          rw [ha, ha, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : G.Adj x y
          · simp [hxy, hxy.symm]
          · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
            simp [hxy, hyx]
        have hdegsum : (∑ x : V, ∑ _y ∈ G.neighborFinset x, φ x ^ 2) = degNormSq G φ := by
          rw [degNormSq_eq_sum_sq]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        simp_rw [hsq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [hswap, hdegsum]
        ring
      rw [h1, dirichletEnergy_eq_degInner_sub_rwOp]
      have hsub : degInner G φ (fun x => φ x - Conjectures.Erdos.P585.rwOp G φ x) =
          degNormSq G φ - degInner G φ (Conjectures.Erdos.P585.rwOp G φ) := by
        unfold degNormSq degInner
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]
      ring
    rw [hEq, hnorm, hinner] at hpos
    linarith
  exact abs_le.2 ⟨hge_neg1, hle1⟩

private lemma rwPow_apply_eigVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (j : V) :
    ∀ (i : ℕ) (x : V),
      (∑ y : V, Spec.rwPow G i x y * rwEigVec G j y) = (rwEigVal G j) ^ i * rwEigVec G j x
  | 0, x => by
    unfold Spec.rwPow
    classical
    simp
  | i + 1, x => by
    rw [rwPow_apply_succ]
    simp_rw [rwPow_apply_eigVec hdeg j i]
    have hsmul : Conjectures.Erdos.P585.rwOp G (fun z => (rwEigVal G j) ^ i * rwEigVec G j z) x =
        (rwEigVal G j) ^ i * Conjectures.Erdos.P585.rwOp G (rwEigVec G j) x := by
      unfold Conjectures.Erdos.P585.rwOp
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hsmul, rwEigVec_eigen hdeg j x]
    ring

private lemma mem_spectralSubspace_iff_coeff_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (ν : ℝ) (f : V → ℝ) :
    f ∈ Spec.spectralSubspace G ν ↔ ∀ j : V, |rwEigVal G j| < ν → rwCoeff G f j = 0 := by
  constructor
  · intro hf
    let S : Submodule ℝ (V → ℝ) :=
      { carrier := {g : V → ℝ | ∀ j : V, |rwEigVal G j| < ν → rwCoeff G g j = 0}
      , add_mem' := fun {a b} ha hb j hj => by
          change rwCoeff G (fun x => a x + b x) j = 0
          rw [rwCoeff_add, ha j hj, hb j hj, zero_add]
      , zero_mem' := fun j _ => by
          unfold rwCoeff degInner
          simp
      , smul_mem' := fun c {a} ha j hj => by
          change degInner G (rwEigVec G j) (fun x => c * a x) = 0
          have h1 : degInner G (rwEigVec G j) (fun x => c * a x) = c * rwCoeff G a j := by
            unfold rwCoeff degInner
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [h1, ha j hj, mul_zero] }
    have hle : Spec.spectralSubspace G ν ≤ S := by
      unfold Spec.spectralSubspace
      rw [Submodule.span_le]
      rintro v ⟨lam, hlam, hv⟩ j hj
      have hne : rwEigVal G j ≠ lam := by
        intro hEq
        rw [hEq] at hj
        linarith
      have h1 : rwCoeff G (Conjectures.Erdos.P585.rwOp G v) j = rwEigVal G j * rwCoeff G v j :=
        rwCoeff_rwOp hdeg v j
      have h2 : rwCoeff G (Conjectures.Erdos.P585.rwOp G v) j = lam * rwCoeff G v j := by
        unfold rwCoeff degInner
        simp_rw [hv]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hsub : (rwEigVal G j - lam) * rwCoeff G v j = 0 := by linarith
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
    exact hle hf
  · intro hzero
    have hf_eq : f = ∑ j ∈ Finset.univ.filter (fun j : V => ν ≤ |rwEigVal G j|),
        rwCoeff G f j • rwEigVec G j := by
      funext x
      rw [rwEigVec_expansion hdeg f x, Finset.sum_apply]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
        (fun j : V => ν ≤ |rwEigVal G j|)]
      have hrest : (∑ j ∈ Finset.univ.filter (fun j : V => ¬ ν ≤ |rwEigVal G j|),
          rwCoeff G f j * rwEigVec G j x) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : |rwEigVal G j| < ν := not_le.1 (Finset.mem_filter.1 hj).2
        rw [hzero j hlt, zero_mul]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [hf_eq]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    exact ⟨rwEigVal G j, (Finset.mem_filter.1 hj).2, rwEigVec_eigen hdeg j⟩

private lemma orth_spectralSubspace_iff_coeff_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (ν : ℝ) (h : V → ℝ) :
    (∀ g' ∈ Spec.spectralSubspace G ν, degInner G g' h = 0) ↔
      ∀ j : V, ν ≤ |rwEigVal G j| → rwCoeff G h j = 0 := by
  constructor
  · intro horth j hj
    have hmem : rwEigVec G j ∈ Spec.spectralSubspace G ν :=
      Submodule.subset_span ⟨rwEigVal G j, hj, rwEigVec_eigen hdeg j⟩
    exact horth (rwEigVec G j) hmem
  · intro hzero g' hg'
    rw [degInner_parseval hdeg g' h]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : ν ≤ |rwEigVal G j|
    · rw [hzero j hj, mul_zero]
    · rw [(mem_spectralSubspace_iff_coeff_zero hdeg ν g').1 hg' j (not_le.1 hj), zero_mul]

/-- Every `f : V → ℝ` decomposes as `f = g + h` with `g ∈ Spec.spectralSubspace G ν` and
`h` `degInner`-orthogonal to `Spec.spectralSubspace G ν`. -/
theorem spectral_decomp_exists (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (ν : ℝ) (f : V → ℝ) :
    ∃ g h : V → ℝ,
      (∀ x : V, f x = g x + h x) ∧
      g ∈ Spec.spectralSubspace G ν ∧
      ∀ g' ∈ Spec.spectralSubspace G ν, degInner G g' h = 0 := by
  let Ihi : Finset V := Finset.univ.filter (fun j : V => ν ≤ |rwEigVal G j|)
  let Ilo : Finset V := Finset.univ.filter (fun j : V => ¬ ν ≤ |rwEigVal G j|)
  let g : V → ℝ := fun x => ∑ j ∈ Ihi, rwCoeff G f j * rwEigVec G j x
  let h : V → ℝ := fun x => ∑ j ∈ Ilo, rwCoeff G f j * rwEigVec G j x
  refine ⟨g, h, ?_, ?_, ?_⟩
  · intro x
    rw [rwEigVec_expansion hdeg f x]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : V => ν ≤ |rwEigVal G j|) (fun j => rwCoeff G f j * rwEigVec G j x)).symm
  · rw [mem_spectralSubspace_iff_coeff_zero hdeg ν g]
    intro j hj
    rw [rwCoeff_sum_eig hdeg Ihi (rwCoeff G f) j]
    have hnot : j ∉ Ihi := fun hm => (not_le_of_gt hj) (Finset.mem_filter.1 hm).2
    simp [hnot]
  · rw [orth_spectralSubspace_iff_coeff_zero hdeg ν h]
    intro j hj
    rw [rwCoeff_sum_eig hdeg Ilo (rwCoeff G f) j]
    have hnot : j ∉ Ilo := fun hm => (Finset.mem_filter.1 hm).2 hj
    simp [hnot]

/-- Dirichlet energy splits additively across the spectral decomposition:
`E(g + h) = E(g) + E(h)`. -/
theorem spectral_decomp_energy_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ν : ℝ} {g h : V → ℝ}
    (hg : g ∈ Spec.spectralSubspace G ν)
    (hh : ∀ g' ∈ Spec.spectralSubspace G ν, degInner G g' h = 0) :
    dirichletEnergy G (fun x => g x + h x) = dirichletEnergy G g + dirichletEnergy G h := by
  rw [dirichletEnergy_parseval hdeg, dirichletEnergy_parseval hdeg g, dirichletEnergy_parseval hdeg h,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rwCoeff_add]
  by_cases hj : ν ≤ |rwEigVal G j|
  · have hh0 : rwCoeff G h j = 0 :=
      (orth_spectralSubspace_iff_coeff_zero hdeg ν h).1 hh j hj
    rw [hh0]
    ring
  · have hg0 : rwCoeff G g j = 0 :=
      (mem_spectralSubspace_iff_coeff_zero hdeg ν g).1 hg j (not_le.1 hj)
    rw [hg0]
    ring

/-- On the orthogonal complement of `Spec.spectralSubspace G ν` (`0 < ν ≤ 1 / 2`),
`|⟨h, P h⟩_d| ≤ ν * ‖h‖_d^2` and `‖h‖_d^2 ≤ 2 * E(h)`. -/
theorem spectral_orth_norm_le_two_energy (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ν : ℝ} (hν0 : 0 < ν) (hνhalf : ν ≤ 1 / 2) {h : V → ℝ}
    (hh : ∀ g' ∈ Spec.spectralSubspace G ν, degInner G g' h = 0) :
    |degInner G h (Conjectures.Erdos.P585.rwOp G h)| ≤ ν * degNormSq G h ∧
    degNormSq G h ≤ 2 * dirichletEnergy G h := by
  have hzero := (orth_spectralSubspace_iff_coeff_zero hdeg ν h).1 hh
  have habs : |degInner G h (Conjectures.Erdos.P585.rwOp G h)| ≤ ν * degNormSq G h := by
    rw [degInner_parseval hdeg h (Conjectures.Erdos.P585.rwOp G h), degNormSq_parseval hdeg h,
      Finset.mul_sum]
    simp_rw [rwCoeff_rwOp hdeg h]
    calc
      |∑ j : V, rwCoeff G h j * (rwEigVal G j * rwCoeff G h j)|
          ≤ ∑ j : V, |rwCoeff G h j * (rwEigVal G j * rwCoeff G h j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : V, ν * (rwCoeff G h j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : ν ≤ |rwEigVal G j|
            · rw [hzero j hj]
              simp
            · have hlt : |rwEigVal G j| < ν := not_le.1 hj
              have hrewrite : |rwCoeff G h j * (rwEigVal G j * rwCoeff G h j)| =
                  |rwEigVal G j| * (rwCoeff G h j) ^ 2 := by
                have h1 : rwCoeff G h j * (rwEigVal G j * rwCoeff G h j) =
                    rwEigVal G j * (rwCoeff G h j) ^ 2 := by ring
                rw [h1, abs_mul, abs_of_nonneg (sq_nonneg (rwCoeff G h j))]
              rw [hrewrite]
              exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
  have hnorm : degNormSq G h ≤ 2 * dirichletEnergy G h := by
    have hE : dirichletEnergy G h =
        degNormSq G h - degInner G h (Conjectures.Erdos.P585.rwOp G h) := by
      rw [dirichletEnergy_eq_degInner_sub_rwOp]
      unfold degNormSq degInner
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hle := (abs_le.1 habs).2
    have hnn := degNormSq_nonneg G h
    have _ := hν0
    nlinarith
  exact ⟨habs, hnorm⟩

/-- Every `g ∈ Spec.spectralSubspace G ν` (`0 < ν`) has a `P^i`-preimage `w` with
`‖w‖_d^2 ≤ ν^(-2i) * ‖g‖_d^2`. -/
theorem spectral_subspace_preimage (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ν : ℝ} (hν : 0 < ν) {g : V → ℝ}
    (hg : g ∈ Spec.spectralSubspace G ν) (i : ℕ) :
    ∃ w : V → ℝ,
      (∀ x : V, g x = ∑ y : V, Spec.rwPow G i x y * w y) ∧
      degNormSq G w ≤ ν ^ (-(2 * (i : ℤ))) * degNormSq G g := by
  let Ihi : Finset V := Finset.univ.filter (fun j : V => ν ≤ |rwEigVal G j|)
  let w : V → ℝ := fun x => ∑ j ∈ Ihi, (rwCoeff G g j / (rwEigVal G j) ^ i) * rwEigVec G j x
  refine ⟨w, ?_, ?_⟩
  · intro x
    have happly : (∑ y : V, Spec.rwPow G i x y * w y) =
        ∑ j ∈ Ihi, rwCoeff G g j * rwEigVec G j x := by
      unfold w
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hμ_ge : ν ≤ |rwEigVal G j| := (Finset.mem_filter.1 hj).2
      have hμ_ne : rwEigVal G j ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hμ_ge
        linarith
      have hpow_ne : (rwEigVal G j) ^ i ≠ 0 := pow_ne_zero i hμ_ne
      calc
        (∑ y : V, Spec.rwPow G i x y * ((rwCoeff G g j / (rwEigVal G j) ^ i) * rwEigVec G j y))
            = (rwCoeff G g j / (rwEigVal G j) ^ i) *
                ∑ y : V, Spec.rwPow G i x y * rwEigVec G j y := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = (rwCoeff G g j / (rwEigVal G j) ^ i) * ((rwEigVal G j) ^ i * rwEigVec G j x) := by
              rw [rwPow_apply_eigVec hdeg j i x]
        _ = rwCoeff G g j * rwEigVec G j x := by
              field_simp [hpow_ne]
    rw [happly, rwEigVec_expansion hdeg g x]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun j : V => ν ≤ |rwEigVal G j|)]
    have hrest : (∑ j ∈ Finset.univ.filter (fun j : V => ¬ ν ≤ |rwEigVal G j|),
        rwCoeff G g j * rwEigVec G j x) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : |rwEigVal G j| < ν := not_le.1 (Finset.mem_filter.1 hj).2
      rw [(mem_spectralSubspace_iff_coeff_zero hdeg ν g).1 hg j hlt, zero_mul]
    rw [hrest, add_zero]
  · rw [degNormSq_parseval hdeg w, degNormSq_parseval hdeg g, Finset.mul_sum]
    have hcw : ∀ j : V, rwCoeff G w j =
        if j ∈ Ihi then rwCoeff G g j / (rwEigVal G j) ^ i else 0 :=
      rwCoeff_sum_eig hdeg Ihi (fun j => rwCoeff G g j / (rwEigVal G j) ^ i)
    simp_rw [hcw]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ Ihi
    · simp only [hj, ↓reduceIte]
      have hμ_ge : ν ≤ |rwEigVal G j| := (Finset.mem_filter.1 hj).2
      have hμ_pos : 0 < |rwEigVal G j| := lt_of_lt_of_le hν hμ_ge
      have hpow_le : ν ^ (2 * i) ≤ |rwEigVal G j| ^ (2 * i) :=
        pow_le_pow_left₀ hν.le hμ_ge (2 * i)
      have hpow_pos : 0 < ν ^ (2 * i) := pow_pos hν (2 * i)
      have hμpow_pos : 0 < |rwEigVal G j| ^ (2 * i) := pow_pos hμ_pos (2 * i)
      have hsq_eq : ((rwEigVal G j) ^ i) ^ 2 = |rwEigVal G j| ^ (2 * i) := by
        rw [← pow_mul, mul_comm i 2, pow_mul, pow_mul, sq_abs]
      have hzpow : ν ^ (-(2 * (i : ℤ))) = (ν ^ (2 * i))⁻¹ := by
        rw [zpow_neg]
        congr 1
      rw [div_pow, hsq_eq, hzpow, div_eq_mul_inv, mul_comm ((ν ^ (2 * i))⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpow_pos hpow_le) (sq_nonneg _)
    · simp only [hj, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_nonneg (zpow_nonneg hν.le _) (sq_nonneg _)

end SpectralDecomp

/-! ### 3. Section 4 Equations (4.1) and (4.2) -/

section Section4Bounds

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma jensen_rwPow_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (i : ℕ) (w : V → ℝ) (x : V) :
    (∑ y : V, Spec.rwPow G i x y * w y) ^ 2 ≤ ∑ y : V, Spec.rwPow G i x y * (w y) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun y => Real.sqrt (Spec.rwPow G i x y))
    (fun y => Real.sqrt (Spec.rwPow G i x y) * w y)
  have h1 : (∑ y : V, Real.sqrt (Spec.rwPow G i x y) *
      (Real.sqrt (Spec.rwPow G i x y) * w y)) =
      ∑ y : V, Spec.rwPow G i x y * w y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (rwPow_nonneg G i x y)]
  have h2 : (∑ y : V, (Real.sqrt (Spec.rwPow G i x y)) ^ 2) = 1 := by
    have : ∀ y : V, (Real.sqrt (Spec.rwPow G i x y)) ^ 2 = Spec.rwPow G i x y :=
      fun y => Real.sq_sqrt (rwPow_nonneg G i x y)
    simp_rw [this]
    exact rwPow_row_sum_eq_one G hdeg i x
  have h3 : (∑ y : V, (Real.sqrt (Spec.rwPow G i x y) * w y) ^ 2) =
      ∑ y : V, Spec.rwPow G i x y * (w y) ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow, Real.sq_sqrt (rwPow_nonneg G i x y)]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

/-- Section 4 equation (4.2), first inequality:
`∑_{x ∈ B} d_x g_x^2 ≤ β * ν^(-2i) * ‖g‖_d^2` for `g ∈ Spec.spectralSubspace G ν`. -/
theorem eq42_degNormSq_on_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ν β : ℝ} (hν : 0 < ν)
    {g : V → ℝ} (hg : g ∈ Spec.spectralSubspace G ν)
    {B : Finset V} {i : ℕ} (hβ : Spec.rwMassLe G i B β) :
    (∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2) ≤
      β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g := by
  by_cases hV : IsEmpty V
  · have hB : B = ∅ := Finset.eq_empty_of_isEmpty B
    subst hB
    have hN : degNormSq G g = 0 := by
      unfold degNormSq degInner
      simp
    simp [hN]
  · have : Nonempty V := not_isEmpty_iff.1 hV
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hβ_nonneg : 0 ≤ β :=
      le_trans (Finset.sum_nonneg fun y _ => rwPow_nonneg G i x₀ y) (hβ x₀)
    rcases spectral_subspace_preimage G hdeg hν hg i with ⟨w, hw_eq, hw_norm⟩
    have hstep1 : (∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2) ≤ β * degNormSq G w := by
      calc
        (∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2)
            ≤ ∑ x ∈ B, (G.degree x : ℝ) * ∑ y : V, Spec.rwPow G i x y * (w y) ^ 2 := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [hw_eq x]
              exact jensen_rwPow_sq hdeg i w x
        _ = ∑ x ∈ B, ∑ y : V, (G.degree y : ℝ) * Spec.rwPow G i y x * (w y) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← mul_assoc, rwPow_reversibility G hdeg i x y]
        _ = ∑ y : V, (G.degree y : ℝ) * (w y) ^ 2 * Spec.rwMass G i y B := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              unfold Spec.rwMass
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ y : V, (G.degree y : ℝ) * (w y) ^ 2 * β := by
              refine Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (hβ y) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        _ = β * degNormSq G w := by
              rw [← Finset.sum_mul, ← degNormSq_eq_sum_sq, mul_comm]
    calc
      (∑ x ∈ B, (G.degree x : ℝ) * (g x) ^ 2) ≤ β * degNormSq G w := hstep1
      _ ≤ β * (ν ^ (-(2 * (i : ℤ))) * degNormSq G g) := mul_le_mul_of_nonneg_left hw_norm hβ_nonneg
      _ = β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g := by ring

/-- Section 4 equation (4.2), second inequality: under `ConditionP G C_P T` (`0 ≤ C_P`),
`∑_{x ∈ B} E_x(g) ≤ 4 * C_P * T^2 * β * ν^(-2i) * E(g)` for `g ∈ Spec.spectralSubspace G ν`. -/
theorem eq42_localDirichlet_on_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ν β C_P T : ℝ} (hν : 0 < ν) (hCP : 0 ≤ C_P)
    (hP : ConditionP G C_P T) {g : V → ℝ} (hg : g ∈ Spec.spectralSubspace G ν)
    {B : Finset V} {i : ℕ} (hβ : Spec.rwMassLe G i B β) :
    (∑ x ∈ B, localDirichlet G x g) ≤
      4 * C_P * T ^ 2 * β * ν ^ (-(2 * (i : ℤ))) * dirichletEnergy G g := by
  by_cases hV : IsEmpty V
  · have hB : B = ∅ := Finset.eq_empty_of_isEmpty B
    subst hB
    have hE : dirichletEnergy G g = 0 := by
      unfold dirichletEnergy localDirichlet
      simp
    simp [hE]
  · have : Nonempty V := not_isEmpty_iff.1 hV
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hβ_nonneg : 0 ≤ β :=
      le_trans (Finset.sum_nonneg fun y _ => rwPow_nonneg G i x₀ y) (hβ x₀)
    by_cases hν1 : ν ≤ 1
    · let a : ℝ := degMean G g
      let g' : V → ℝ := fun x => g x - a
      have hconst_mem : (fun _ : V => a) ∈ Spec.spectralSubspace G ν := by
        refine Submodule.subset_span ?_
        refine ⟨1, by simpa using hν1, fun x => ?_⟩
        rw [rwOp_eq_rwStep_sum, ← Finset.sum_mul, rwStep_row_sum_eq_one G hdeg x, one_mul]
      have hg'_mem : g' ∈ Spec.spectralSubspace G ν := by
        have hsub : g' = g - (fun _ : V => a) := rfl
        rw [hsub]
        exact Submodule.sub_mem _ hg hconst_mem
      have hloc_eq : ∀ x : V, localDirichlet G x g = localDirichlet G x g' := fun x => by
        unfold localDirichlet g'
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hloc_eq]
      have hsplit : (∑ x ∈ B, localDirichlet G x g') ≤
          2 * (∑ x ∈ B, (G.degree x : ℝ) * (g' x) ^ 2) +
          2 * (∑ y : V, (G.degree y : ℝ) * (g' y) ^ 2 * Spec.rwMass G 1 y B) := by
        have hpt : ∀ x : V, localDirichlet G x g' ≤
            2 * ((G.degree x : ℝ) * (g' x) ^ 2) +
            2 * ∑ y ∈ G.neighborFinset x, (g' y) ^ 2 := by
          intro x
          unfold localDirichlet
          calc
            (∑ y ∈ G.neighborFinset x, (g' x - g' y) ^ 2)
                ≤ ∑ y ∈ G.neighborFinset x, (2 * (g' x) ^ 2 + 2 * (g' y) ^ 2) := by
                  refine Finset.sum_le_sum fun y _ => ?_
                  nlinarith [sq_nonneg (g' x + g' y)]
            _ = (∑ _y ∈ G.neighborFinset x, 2 * (g' x) ^ 2) +
                (∑ y ∈ G.neighborFinset x, 2 * (g' y) ^ 2) := Finset.sum_add_distrib
            _ = 2 * ((G.degree x : ℝ) * (g' x) ^ 2) +
                2 * ∑ y ∈ G.neighborFinset x, (g' y) ^ 2 := by
                  rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
                    ← Finset.mul_sum]
                  ring
        have hsum2 : (∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (g' y) ^ 2) =
            ∑ y : V, (G.degree y : ℝ) * (g' y) ^ 2 * Spec.rwMass G 1 y B := by
          have h1 : ∀ x : V, (∑ y ∈ G.neighborFinset x, (g' y) ^ 2) =
              ∑ y : V, ((G.degree y : ℝ) * Spec.rwStep G y x) * (g' y) ^ 2 := fun x => by
            have hf : (∑ y ∈ G.neighborFinset x, (g' y) ^ 2) =
                ∑ y : V, if G.Adj y x then (g' y) ^ 2 else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext y
              simp [SimpleGraph.adj_comm]
            rw [hf]
            refine Finset.sum_congr rfl fun y _ => ?_
            unfold Spec.rwStep
            have hy : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hdeg y).ne'
            by_cases hyx : G.Adj y x
            · simp only [hyx, ↓reduceIte]
              field_simp [hy]
            · simp [hyx]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold Spec.rwMass
          simp_rw [rwPow_one]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        calc
          (∑ x ∈ B, localDirichlet G x g')
              ≤ ∑ x ∈ B, (2 * ((G.degree x : ℝ) * (g' x) ^ 2) +
                  2 * ∑ y ∈ G.neighborFinset x, (g' y) ^ 2) := Finset.sum_le_sum fun x _ => hpt x
          _ = 2 * (∑ x ∈ B, (G.degree x : ℝ) * (g' x) ^ 2) +
              2 * (∑ x ∈ B, ∑ y ∈ G.neighborFinset x, (g' y) ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 2 * (∑ x ∈ B, (G.degree x : ℝ) * (g' x) ^ 2) +
              2 * (∑ y : V, (G.degree y : ℝ) * (g' y) ^ 2 * Spec.rwMass G 1 y B) := by rw [hsum2]
      have hterm1 : (∑ x ∈ B, (G.degree x : ℝ) * (g' x) ^ 2) ≤
          β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g' :=
        eq42_degNormSq_on_subset G hdeg hν hg'_mem hβ
      have hterm2 : (∑ y : V, (G.degree y : ℝ) * (g' y) ^ 2 * Spec.rwMass G 1 y B) ≤
          β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g' := by
        rcases spectral_subspace_preimage G hdeg hν hg'_mem i with ⟨w', hw'_eq, hw'_norm⟩
        have hβ1 : Spec.rwMassLe G (i + 1) B β := rwMass_succ_le G hdeg hβ
        have hmass_nonneg : ∀ y : V, 0 ≤ Spec.rwMass G 1 y B := fun y =>
          Finset.sum_nonneg fun x _ => rwPow_nonneg G 1 y x
        calc
          (∑ y : V, (G.degree y : ℝ) * (g' y) ^ 2 * Spec.rwMass G 1 y B)
              ≤ ∑ y : V, (G.degree y : ℝ) * (∑ z : V, Spec.rwPow G i y z * (w' z) ^ 2) *
                  Spec.rwMass G 1 y B := by
                refine Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by rw [hw'_eq y]; exact jensen_rwPow_sq hdeg i w' y)
                      (Nat.cast_nonneg _))
                    (hmass_nonneg y)
          _ = ∑ z : V, (G.degree z : ℝ) * (w' z) ^ 2 *
                (∑ y : V, Spec.rwPow G i z y * Spec.rwMass G 1 y B) := by
                have hexp : ∀ y : V,
                    (G.degree y : ℝ) * (∑ z : V, Spec.rwPow G i y z * (w' z) ^ 2) *
                      Spec.rwMass G 1 y B =
                      ∑ z : V, (G.degree z : ℝ) * (w' z) ^ 2 *
                        (Spec.rwPow G i z y * Spec.rwMass G 1 y B) := fun y => by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  have hrev := rwPow_reversibility G hdeg i y z
                  calc
                    (G.degree y : ℝ) * (Spec.rwPow G i y z * (w' z) ^ 2) * Spec.rwMass G 1 y B
                        = ((G.degree y : ℝ) * Spec.rwPow G i y z) * (w' z) ^ 2 *
                            Spec.rwMass G 1 y B := by ring
                    _ = ((G.degree z : ℝ) * Spec.rwPow G i z y) * (w' z) ^ 2 *
                            Spec.rwMass G 1 y B := by rw [hrev]
                    _ = (G.degree z : ℝ) * (w' z) ^ 2 *
                            (Spec.rwPow G i z y * Spec.rwMass G 1 y B) := by ring
                simp_rw [hexp]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ z : V, (G.degree z : ℝ) * (w' z) ^ 2 * Spec.rwMass G (i + 1) z B := by
                refine Finset.sum_congr rfl fun z _ => ?_
                congr 1
                unfold Spec.rwMass
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => (rwPow_add G i 1 z x).symm
          _ ≤ ∑ z : V, (G.degree z : ℝ) * (w' z) ^ 2 * β :=
                Finset.sum_le_sum fun z _ =>
                  mul_le_mul_of_nonneg_left (hβ1 z) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          _ = β * degNormSq G w' := by
                rw [← Finset.sum_mul, ← degNormSq_eq_sum_sq, mul_comm]
          _ ≤ β * (ν ^ (-(2 * (i : ℤ))) * degNormSq G g') :=
                mul_le_mul_of_nonneg_left hw'_norm hβ_nonneg
          _ = β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g' := by ring
      have hpoin : degNormSq G g' ≤ C_P * T ^ 2 * dirichletEnergy G g :=
        (conditionP_iff_degMean G C_P T).1 hP g
      have hfac_nonneg : 0 ≤ 4 * β * ν ^ (-(2 * (i : ℤ))) := by
        exact mul_nonneg (mul_nonneg (by norm_num) hβ_nonneg) (zpow_nonneg hν.le _)
      have htot : (∑ x ∈ B, localDirichlet G x g') ≤
          4 * β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g' := by linarith
      calc
        (∑ x ∈ B, localDirichlet G x g')
            ≤ 4 * β * ν ^ (-(2 * (i : ℤ))) * degNormSq G g' := htot
        _ ≤ 4 * β * ν ^ (-(2 * (i : ℤ))) * (C_P * T ^ 2 * dirichletEnergy G g) :=
              mul_le_mul_of_nonneg_left hpoin hfac_nonneg
        _ = 4 * C_P * T ^ 2 * β * ν ^ (-(2 * (i : ℤ))) * dirichletEnergy G g := by ring
    · have hνgt : 1 < ν := not_le.1 hν1
      have hg0 : ∀ x : V, g x = 0 := fun x => by
        rw [rwEigVec_expansion hdeg g x]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hlt : |rwEigVal G j| < ν := lt_of_le_of_lt (abs_rwEigVal_le_one hdeg j) hνgt
        rw [(mem_spectralSubspace_iff_coeff_zero hdeg ν g).1 hg j hlt, zero_mul]
      have hlhs : (∑ x ∈ B, localDirichlet G x g) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        unfold localDirichlet
        simp [hg0]
      rw [hlhs]
      have hE : 0 ≤ dirichletEnergy G g := dirichletEnergy_nonneg G g
      have hzp : 0 ≤ ν ^ (-(2 * (i : ℤ))) := zpow_nonneg hν.le _
      positivity

omit [DecidableEq V] in
private lemma ballFinset_adj_step (G : SimpleGraph V) {x u z : V} {k : ℕ}
    (hu : u ∈ Spec.ballFinset G x k) (huz : G.Adj u z) :
    z ∈ Spec.ballFinset G x (k + 1) := by
  classical
  unfold Spec.ballFinset at hu ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rcases hu with ⟨hreach, hdist⟩
  rcases hreach.exists_walk_length_eq_dist with ⟨p, hp⟩
  let q : G.Walk x z := p.concat huz
  refine ⟨⟨q⟩, ?_⟩
  have hle : G.dist x z ≤ q.length := SimpleGraph.dist_le q
  have hqlen : q.length = p.length + 1 := SimpleGraph.Walk.length_concat p huz
  omega

omit [DecidableEq V] in
private lemma mem_ballFinset_mono (G : SimpleGraph V) {x y : V} {a b : ℕ}
    (hab : a ≤ b) (hy : y ∈ Spec.ballFinset G x a) :
    y ∈ Spec.ballFinset G x b := by
  classical
  unfold Spec.ballFinset at hy ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  exact ⟨hy.1, le_trans hy.2 hab⟩

/-- Restricted random-walk kernel on a vertex subset `S`. -/
private noncomputable def restrictedStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) : ℝ :=
  if u ∈ S ∧ v ∈ S then Spec.rwStep G u v else 0

private noncomputable def restrictedPow (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ → V → V → ℝ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ z : V, restrictedStep G S u z * restrictedPow G S k z v

private lemma rwPow_eq_restrictedPow_on_ball (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (i : ℕ) :
    ∀ (k : ℕ), k ≤ i → ∀ (u v : V), u ∈ Spec.ballFinset G x (i - k) →
      Spec.rwPow G k u v = restrictedPow G (Spec.ballFinset G x i) k u v
  | 0, _, u, v, _ => by
    rw [rwPow_zero]
    unfold restrictedPow
    rfl
  | k + 1, hk, u, v, hu => by
    unfold Spec.rwPow restrictedPow
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases huz : G.Adj u z
    · have huS : u ∈ Spec.ballFinset G x i := mem_ballFinset_mono G (Nat.sub_le i (k + 1)) hu
      have hz_ball : z ∈ Spec.ballFinset G x (i - k) := by
        have hstep := ballFinset_adj_step G hu huz
        have heq : (i - (k + 1)) + 1 = i - k := by omega
        rwa [heq] at hstep
      have hzS : z ∈ Spec.ballFinset G x i := mem_ballFinset_mono G (Nat.sub_le i k) hz_ball
      have hres : restrictedStep G (Spec.ballFinset G x i) u z = Spec.rwStep G u z := by
        simp [restrictedStep, huS, hzS]
      rw [hres, rwPow_eq_restrictedPow_on_ball G x i k (by omega) z v hz_ball]
    · have h0 : Spec.rwStep G u z = 0 := by simp [Spec.rwStep, huz]
      have h0' : restrictedStep G (Spec.ballFinset G x i) u z = 0 := by
        simp [restrictedStep, Spec.rwStep, huz]
      rw [h0, h0', zero_mul, zero_mul]

/-- Section 4 equation (4.1): if degrees lie in `[c_d D, C_d D]` and the `i`-step ball
`S = Spec.ballFinset G x i` admits an orientation of outdegree at most `r`, then for all `y : V`,
`P^i(x, y) ≤ (C_d / c_d) * (2 √(r C_d D) / (c_d D))^i`. -/
theorem eq41_rwPow_le_of_ball_orientation (G : SimpleGraph V) [DecidableRel G.Adj]
    {c_d C_d D : ℝ} (hc : 0 < c_d) (hC : c_d ≤ C_d) (hD : 0 < D)
    (hdeg_lo : ∀ v : V, c_d * D ≤ (G.degree v : ℝ))
    (hdeg_hi : ∀ v : V, (G.degree v : ℝ) ≤ C_d * D)
    (x : V) (i r : ℕ)
    (horient : ∃ (dir : V → V → Prop),
      let S := Spec.ballFinset G x i
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → dir u v ∨ dir v u) ∧
      ∀ u ∈ S, (by classical exact (S.filter (dir u)).card) ≤ r)
    (y : V) :
    Spec.rwPow G i x y ≤
      (C_d / c_d) * (2 * Real.sqrt ((r : ℝ) * C_d * D) / (c_d * D)) ^ i := by
  classical
  let S : Finset V := Spec.ballFinset G x i
  rcases horient with ⟨dir, hdir_cov, hdir_out⟩
  have hCD_pos : 0 < C_d * D := mul_pos (lt_of_lt_of_le hc hC) hD
  have hcD_pos : 0 < c_d * D := mul_pos hc hD
  let Adir : V → V → ℝ := fun u v =>
    if u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v then 1 else 0
  have hAdir_row : ∀ u : V, ∑ v : V, |Adir u v| ≤ (r : ℝ) := by
    intro u
    by_cases hu : u ∈ S
    · have hle : (∑ v : V, |Adir u v|) ≤ ((S.filter (dir u)).card : ℝ) := by
        have h1 : ∀ v : V, |Adir u v| =
            if u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v then (1 : ℝ) else 0 := fun v => by
          unfold Adir
          split_ifs <;> norm_num
        simp_rw [h1]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : Finset.univ.filter (fun v : V => u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v) ⊆
            S.filter (dir u) := by
          intro v hv
          rcases (Finset.mem_filter.1 hv).2 with ⟨_, hvS, _, hduv⟩
          exact Finset.mem_filter.2 ⟨hvS, hduv⟩
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans hle (by exact_mod_cast hdir_out u hu)
    · have h0 : ∀ v : V, |Adir u v| = 0 := fun v => by simp [Adir, hu]
      simp_rw [h0]
      simp
  have hAdir_col : ∀ v : V, ∑ u : V, |Adir u v| ≤ C_d * D := by
    intro v
    have h1 : ∀ u : V, |Adir u v| =
        if u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v then (1 : ℝ) else 0 := fun u => by
      unfold Adir
      split_ifs <;> norm_num
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : Finset.univ.filter (fun u : V => u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v) ⊆
        G.neighborFinset v := by
      intro u hu
      exact (SimpleGraph.mem_neighborFinset G v u).2 (Finset.mem_filter.1 hu).2.2.2.1.symm
    have hcard : ((Finset.univ.filter (fun u : V => u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v)).card : ℝ) ≤
        (G.degree v : ℝ) := by
      have := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this
      exact_mod_cast this
    exact le_trans hcard (hdeg_hi v)
  let L : ℝ := 2 * Real.sqrt ((r : ℝ) * C_d * D) / (c_d * D)
  have hL_nonneg : 0 ≤ L := by positivity
  have hL_sq : L ^ 2 = 4 * ((r : ℝ) * (C_d * D)) / (c_d * D) ^ 2 := by
    unfold L
    have hrCD_nn : 0 ≤ (r : ℝ) * C_d * D :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (lt_of_lt_of_le hc hC).le) hD.le
    rw [div_pow, mul_pow, Real.sq_sqrt hrCD_nn]
    ring
  have hstep_l2 : ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      (∀ u : V, 0 ≤ ∑ v : V, restrictedStep G S u v * f v) ∧
      (∑ u : V, (∑ v : V, restrictedStep G S u v * f v) ^ 2) ≤
        L ^ 2 * ∑ v : V, (f v) ^ 2 := by
    intro f hf
    have hnn : ∀ u : V, 0 ≤ ∑ v : V, restrictedStep G S u v * f v := fun u =>
      Finset.sum_nonneg fun v _ => mul_nonneg (by
        unfold restrictedStep
        split_ifs
        · exact rwStep_nonneg G u v
        · exact le_rfl) (hf v)
    refine ⟨hnn, ?_⟩
    have hdom : ∀ u : V,
        ∑ v : V, restrictedStep G S u v * f v ≤
          (1 / (c_d * D)) * ((∑ v : V, Adir u v * f v) + (∑ v : V, Adir v u * f v)) := by
      intro u
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hterm : restrictedStep G S u v ≤ (1 / (c_d * D)) * (Adir u v + Adir v u) := by
        unfold restrictedStep Spec.rwStep Adir
        by_cases hcond : u ∈ S ∧ v ∈ S ∧ G.Adj u v
        · rcases hcond with ⟨huS, hvS, huv⟩
          have hvu : G.Adj v u := huv.symm
          simp only [huS, hvS, huv, hvu, and_self, true_and, ↓reduceIte]
          have hinv : (1 : ℝ) / (G.degree u : ℝ) ≤ 1 / (c_d * D) :=
            one_div_le_one_div_of_le hcD_pos (hdeg_lo u)
          have hinv' : (G.degree u : ℝ)⁻¹ ≤ D⁻¹ * c_d⁻¹ := by
            simpa [one_div, mul_inv] using hinv
          have hpos_inv : 0 ≤ D⁻¹ * c_d⁻¹ := by
            simpa [one_div, mul_inv] using (inv_nonneg.2 hcD_pos.le)
          rcases hdir_cov u huS v hvS huv with h1 | h2
          · by_cases h2' : dir v u <;> simp [h1, h2'] <;> linarith
          · by_cases h1' : dir u v <;> simp [h1', h2] <;> linarith
        · have hnot : ¬ (u ∈ S ∧ v ∈ S) ∨ ¬ G.Adj u v := by tauto
          have h0 : (if u ∈ S ∧ v ∈ S then if G.Adj u v then 1 / (G.degree u : ℝ) else 0 else 0) =
              0 := by
            rcases hnot with h1 | h2
            · simp [h1]
            · split_ifs <;> simp
          rw [h0]
          have hnn1 : 0 ≤ (if u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ dir u v then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have hnn2 : 0 ≤ (if v ∈ S ∧ u ∈ S ∧ G.Adj v u ∧ dir v u then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          positivity
      calc
        restrictedStep G S u v * f v ≤ ((1 / (c_d * D)) * (Adir u v + Adir v u)) * f v :=
          mul_le_mul_of_nonneg_right hterm (hf v)
        _ = (1 / (c_d * D)) * (Adir u v * f v + Adir v u * f v) := by ring
    have hschur1 : (∑ u : V, (∑ v : V, Adir u v * f v) ^ 2) ≤
        (r : ℝ) * (C_d * D) * ∑ v : V, (f v) ^ 2 :=
      schur_test_l2 Adir (Nat.cast_nonneg r) hCD_pos.le hAdir_row hAdir_col f
    have hschur2 : (∑ u : V, (∑ v : V, Adir v u * f v) ^ 2) ≤
        (C_d * D) * (r : ℝ) * ∑ v : V, (f v) ^ 2 :=
      schur_test_l2 (fun u v => Adir v u) hCD_pos.le (Nat.cast_nonneg r) hAdir_col hAdir_row f
    have hsq_sum : (∑ u : V, (∑ v : V, restrictedStep G S u v * f v) ^ 2) ≤
        (1 / (c_d * D)) ^ 2 *
          (2 * (∑ u : V, (∑ v : V, Adir u v * f v) ^ 2) +
           2 * (∑ u : V, (∑ v : V, Adir v u * f v) ^ 2)) := by
      calc
        (∑ u : V, (∑ v : V, restrictedStep G S u v * f v) ^ 2)
            ≤ ∑ u : V, ((1 / (c_d * D)) *
                ((∑ v : V, Adir u v * f v) + (∑ v : V, Adir v u * f v))) ^ 2 := by
              refine Finset.sum_le_sum fun u _ =>
                pow_le_pow_left₀ (hnn u) (hdom u) 2
        _ ≤ ∑ u : V, (1 / (c_d * D)) ^ 2 *
              (2 * (∑ v : V, Adir u v * f v) ^ 2 + 2 * (∑ v : V, Adir v u * f v) ^ 2) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              nlinarith [sq_nonneg ((∑ v : V, Adir u v * f v) - (∑ v : V, Adir v u * f v))]
        _ = (1 / (c_d * D)) ^ 2 *
              (2 * (∑ u : V, (∑ v : V, Adir u v * f v) ^ 2) +
               2 * (∑ u : V, (∑ v : V, Adir v u * f v) ^ 2)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      (∑ u : V, (∑ v : V, restrictedStep G S u v * f v) ^ 2)
          ≤ (1 / (c_d * D)) ^ 2 *
              (2 * ((r : ℝ) * (C_d * D) * ∑ v : V, (f v) ^ 2) +
               2 * ((C_d * D) * (r : ℝ) * ∑ v : V, (f v) ^ 2)) :=
            le_trans hsq_sum (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
      _ = L ^ 2 * ∑ v : V, (f v) ^ 2 := by
            rw [hL_sq]
            ring
  have hind : ∀ k : ℕ,
      (∀ u : V, 0 ≤ restrictedPow G S k u y) ∧
      (∑ u : V, (restrictedPow G S k u y) ^ 2) ≤ (L ^ k) ^ 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun u => by unfold restrictedPow; split_ifs <;> norm_num, ?_⟩
      have h1 : (∑ u : V, (restrictedPow G S 0 u y) ^ 2) = 1 := by
        unfold restrictedPow
        simp
      rw [h1]
      norm_num
    | succ k ih =>
      have hrec : ∀ u : V, restrictedPow G S (k + 1) u y =
          ∑ v : V, restrictedStep G S u v * restrictedPow G S k v y := fun _ => rfl
      simp_rw [hrec]
      rcases hstep_l2 (fun v => restrictedPow G S k v y) ih.1 with ⟨hnn', hbound⟩
      refine ⟨hnn', ?_⟩
      calc
        (∑ u : V, (∑ v : V, restrictedStep G S u v * restrictedPow G S k v y) ^ 2)
            ≤ L ^ 2 * ∑ v : V, (restrictedPow G S k v y) ^ 2 := hbound
        _ ≤ L ^ 2 * (L ^ k) ^ 2 := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
        _ = (L ^ (k + 1)) ^ 2 := by ring
  have hx0 : x ∈ Spec.ballFinset G x (i - i) := by
    unfold Spec.ballFinset
    simp
  have heq : Spec.rwPow G i x y = restrictedPow G S i x y :=
    rwPow_eq_restrictedPow_on_ball G x i i le_rfl x y hx0
  have hsq_le : (Spec.rwPow G i x y) ^ 2 ≤ (L ^ i) ^ 2 := by
    rw [heq]
    calc
      (restrictedPow G S i x y) ^ 2
          ≤ ∑ u : V, (restrictedPow G S i u y) ^ 2 :=
            Finset.single_le_sum (f := fun u => (restrictedPow G S i u y) ^ 2)
              (fun u _ => sq_nonneg _) (Finset.mem_univ x)
      _ ≤ (L ^ i) ^ 2 := (hind i).2
  have hle_L : Spec.rwPow G i x y ≤ L ^ i := by
    have hnn1 : 0 ≤ Spec.rwPow G i x y := rwPow_nonneg G i x y
    have hnn2 : 0 ≤ L ^ i := pow_nonneg hL_nonneg i
    nlinarith
  have hratio : 1 ≤ C_d / c_d := (one_le_div hc).2 hC
  calc
    Spec.rwPow G i x y ≤ 1 * L ^ i := by linarith
    _ ≤ (C_d / c_d) * L ^ i := mul_le_mul_of_nonneg_right hratio (pow_nonneg hL_nonneg i)

end Section4Bounds

/-! ### 4. Hoffman + Hall Perfect Matching Extractor & Two-Hamiltonian-Cycles Bridge -/

section MatchingAndHamiltonBridge

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every bipartite graph satisfying Condition (B) (`0 < D`, `0 ≤ γ < 1`) contains a spanning
perfect matching `M ≤ G` (`Spec.IsPerfectMatching M`), proved via
`HoffmanRounding.hoffman_bipartite_weights` and Hall's Marriage Theorem. -/
theorem conditionB_exists_perfect_matching
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts G L R) {D γ : ℝ} (hD : 0 < D) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB : ConditionB G L R D γ) :
    ∃ M : SimpleGraph V, ∃ (_ : DecidableRel M.Adj),
      M ≤ G ∧ Spec.IsPerfectMatching M := by
  classical
  let Lfin : Finset V := Finset.univ.filter (· ∈ L)
  let Rfin : Finset V := Finset.univ.filter (· ∈ R)
  have hcard_eq : Lfin.card = Rfin.card :=
    ConditionB.card_left_eq_card_right hbip hD hB
  let E : {x : V // x ∈ Lfin} → {y : V // y ∈ Rfin} → Prop := fun x y => G.Adj x.1 y.1
  have hcut : ∀ (S_L : Finset {x : V // x ∈ Lfin}) (S_R : Finset {y : V // y ∈ Rfin}),
      |(eLR E S_L S_R : ℝ) - (eRL E S_L S_R : ℝ) - D * ((S_L.card : ℝ) - (S_R.card : ℝ))|
        ≤ γ * ((eLR E S_L S_R : ℝ) + (eRL E S_L S_R : ℝ)) := by
    intro S_L S_R
    let S : Finset V := S_L.image Subtype.val ∪ S_R.image Subtype.val
    have hdisjS : Disjoint (S_L.image Subtype.val) (S_R.image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro v hvL hvR
      rcases Finset.mem_image.1 hvL with ⟨x, _, rfl⟩
      rcases Finset.mem_image.1 hvR with ⟨y, _, hEq⟩
      have hxL : x.1 ∈ L := (Finset.mem_filter.1 x.2).2
      have hyR : y.1 ∈ R := (Finset.mem_filter.1 y.2).2
      exact hbip.not_mem_right_of_mem_left hxL (hEq ▸ hyR)
    have himb : partImbalance L S = (S_L.card : ℝ) - (S_R.card : ℝ) := by
      unfold partImbalance
      rw [Finset.sum_union hdisjS]
      have h1 : (∑ v ∈ S_L.image Subtype.val, partSign L v) = (S_L.card : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        have : ∀ x ∈ S_L, partSign L x.1 = 1 := fun x _ => by
          simp [partSign, (Finset.mem_filter.1 x.2).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (∑ v ∈ S_R.image Subtype.val, partSign L v) = -(S_R.card : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        have : ∀ y ∈ S_R, partSign L y.1 = -1 := fun y _ => by
          simp [partSign, hbip.not_mem_left_of_mem_right (Finset.mem_filter.1 y.2).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h1, h2, sub_eq_add_neg]
    have hSL_filt : S.filter (· ∈ L) = S_L.image Subtype.val := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩ | ⟨y, _, rfl⟩, hvL⟩
        · exact ⟨x, hx, rfl⟩
        · exact False.elim (hbip.not_mem_left_of_mem_right (Finset.mem_filter.1 y.2).2 hvL)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Or.inl ⟨x, hx, rfl⟩, (Finset.mem_filter.1 x.2).2⟩
    have hSR_filt : S.filter (· ∈ R) = S_R.image Subtype.val := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩, hvR⟩
        · exact False.elim (hbip.not_mem_right_of_mem_left (Finset.mem_filter.1 x.2).2 hvR)
        · exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Or.inr ⟨y, hy, rfl⟩, (Finset.mem_filter.1 y.2).2⟩
    have heLR_eq : cutLeftCount G L S = eLR E S_L S_R := by
      unfold cutLeftCount eLR
      rw [hSL_filt, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      have hcard_prod :
          ((S_L ×ˢ (Finset.univ \ S_R)).filter (fun p => E p.1 p.2)).card =
            ∑ x ∈ S_L, ((Finset.univ \ S_R).filter (fun y => E x y)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      rw [hcard_prod]
      refine Finset.sum_congr rfl fun x _ => ?_
      have himg : ((Finset.univ \ S_R).filter (fun y => E x y)).image Subtype.val =
          G.neighborFinset x.1 \ S := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, SimpleGraph.mem_neighborFinset, E]
        constructor
        · rintro ⟨y, ⟨hySR, hxy⟩, rfl⟩
          refine ⟨hxy, ?_⟩
          intro hyS
          rcases Finset.mem_union.1 hyS with hyL | hyR
          · rcases Finset.mem_image.1 hyL with ⟨z, _, hEq⟩
            exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.1 z.2).2
              (hEq ▸ (Finset.mem_filter.1 y.2).2)
          · rcases Finset.mem_image.1 hyR with ⟨z, hz, hEq⟩
            exact hySR (Subtype.ext hEq ▸ hz)
        · rintro ⟨hxv, hvS⟩
          have hvR : v ∈ Rfin := Finset.mem_filter.2
            ⟨Finset.mem_univ _, hbip.adj_mem_right_of_mem_left hxv (Finset.mem_filter.1 x.2).2⟩
          refine ⟨⟨v, hvR⟩, ⟨?_, hxv⟩, rfl⟩
          intro hmem
          exact hvS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨v, hvR⟩, hmem, rfl⟩))
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have heRL_eq : cutRightCount G R S = eRL E S_L S_R := by
      unfold cutRightCount eRL
      rw [hSR_filt, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      have hcard_prod :
          (((Finset.univ \ S_L) ×ˢ S_R).filter (fun p => E p.1 p.2)).card =
            ∑ y ∈ S_R, ((Finset.univ \ S_L).filter (fun x => E x y)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
      rw [hcard_prod]
      refine Finset.sum_congr rfl fun y _ => ?_
      have himg : ((Finset.univ \ S_L).filter (fun x => E x y)).image Subtype.val =
          G.neighborFinset y.1 \ S := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, SimpleGraph.mem_neighborFinset, E]
        constructor
        · rintro ⟨x, ⟨hxSL, hxy⟩, rfl⟩
          refine ⟨hxy.symm, ?_⟩
          intro hxS
          rcases Finset.mem_union.1 hxS with hxL | hxR
          · rcases Finset.mem_image.1 hxL with ⟨z, hz, hEq⟩
            exact hxSL (Subtype.ext hEq ▸ hz)
          · rcases Finset.mem_image.1 hxR with ⟨z, _, hEq⟩
            exact hbip.not_mem_left_of_mem_right (Finset.mem_filter.1 z.2).2
              (hEq ▸ (Finset.mem_filter.1 x.2).2)
        · rintro ⟨hyv, hvS⟩
          have hvL : v ∈ Lfin := Finset.mem_filter.2
            ⟨Finset.mem_univ _, hbip.adj_mem_left_of_mem_right hyv (Finset.mem_filter.1 y.2).2⟩
          refine ⟨⟨v, hvL⟩, ⟨?_, hyv.symm⟩, rfl⟩
          intro hmem
          exact hvS (Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨v, hvL⟩, hmem, rfl⟩))
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hBS := hB S
    rwa [heLR_eq, heRL_eq, himb] at hBS
  rcases (hoffman_bipartite_weights E D γ hγ0).2 hcut with ⟨w, hw0, hwb, hwL, hwR⟩
  have hw_nonneg : ∀ x y, 0 ≤ w x y := fun x y => by
    by_cases h : E x y
    · linarith [(hwb x y h).1]
    · rw [hw0 x y h]
  let t : {x : V // x ∈ Lfin} → Finset {y : V // y ∈ Rfin} :=
    fun x => Finset.univ.filter (fun y => E x y)
  have hhall : ∀ s : Finset {x : V // x ∈ Lfin}, s.card ≤ (s.biUnion t).card := by
    intro s
    let T : Finset {y : V // y ∈ Rfin} := s.biUnion t
    have hmul : D * (s.card : ℝ) ≤ D * (T.card : ℝ) := by
      calc
        D * (s.card : ℝ) = ∑ x ∈ s, ∑ y : {y : V // y ∈ Rfin}, w x y := by
          simp_rw [hwL, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ x ∈ s, ∑ y ∈ T, w x y := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
          have h1 : Finset.univ.filter (· ∈ T) = T := by ext y; simp
          have h2 : (∑ y ∈ Finset.univ.filter (· ∉ T), w x y) = 0 := by
            refine Finset.sum_eq_zero fun y hy => hw0 x y ?_
            intro hExy
            have hyT : y ∈ T := Finset.mem_biUnion.2
              ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hExy⟩⟩
            exact (Finset.mem_filter.1 hy).2 hyT
          rw [h1, h2, add_zero]
        _ = ∑ y ∈ T, ∑ x ∈ s, w x y := Finset.sum_comm
        _ ≤ ∑ y ∈ T, ∑ x : {x : V // x ∈ Lfin}, w x y :=
          Finset.sum_le_sum fun y _ =>
            Finset.sum_le_univ_sum_of_nonneg (fun x => hw_nonneg x y)
        _ = D * (T.card : ℝ) := by
          simp_rw [hwR, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hleR : (s.card : ℝ) ≤ (T.card : ℝ) := le_of_mul_le_mul_left hmul hD
    exact_mod_cast hleR
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hhall with
    ⟨f, hfinj, hfmem⟩
  have hf_adj : ∀ x : {x : V // x ∈ Lfin}, G.Adj x.1 (f x).1 :=
    fun x => (Finset.mem_filter.1 (hfmem x)).2
  have himg_eq : Finset.univ.image f = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Finset.card_univ,
      Fintype.card_coe, Fintype.card_coe, hcard_eq]
  have hf_surj : ∀ y : {y : V // y ∈ Rfin}, ∃ x : {x : V // x ∈ Lfin}, f x = y := fun y => by
    have hy : y ∈ Finset.univ.image f := himg_eq.symm ▸ Finset.mem_univ y
    rcases Finset.mem_image.1 hy with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  let M : SimpleGraph V :=
    { Adj := fun u v =>
        (∃ hu : u ∈ Lfin, (f ⟨u, hu⟩).1 = v) ∨ (∃ hv : v ∈ Lfin, (f ⟨v, hv⟩).1 = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hu, hfu⟩ | ⟨hu, hfu⟩
        · exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.1 hu).2
            (hfu ▸ (Finset.mem_filter.1 (f ⟨u, hu⟩).2).2)
        · exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.1 hu).2
            (hfu ▸ (Finset.mem_filter.1 (f ⟨u, hu⟩).2).2)⟩ }
  refine ⟨M, inferInstance, ?_, ?_⟩
  · intro u v huv
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hf_adj ⟨u, hu⟩
    · exact (hf_adj ⟨v, hv⟩).symm
  · intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases hbip.mem_left_or_right u with huL | huR
    · have huLfin : u ∈ Lfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, huL⟩
      have hnb : M.neighborFinset u = {(f ⟨u, huLfin⟩).1} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨hu', hfu⟩ | ⟨hv, hfv⟩)
          · exact hfu.symm
          · exact False.elim (hbip.not_mem_right_of_mem_left huL
              (hfv ▸ (Finset.mem_filter.1 (f ⟨v, hv⟩).2).2))
        · rintro rfl
          exact Or.inl ⟨huLfin, rfl⟩
      rw [hnb, Finset.card_singleton]
    · have huRfin : u ∈ Rfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, huR⟩
      have huNotL : u ∉ Lfin := fun h => hbip.not_mem_left_of_mem_right huR (Finset.mem_filter.1 h).2
      rcases hf_surj ⟨u, huRfin⟩ with ⟨x, hfx⟩
      have hnb : M.neighborFinset u = {x.1} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨hu', _⟩ | ⟨hv, hfv⟩)
          · exact False.elim (huNotL hu')
          · have hfeq : f ⟨v, hv⟩ = f x := Subtype.ext (hfv.trans (congrArg Subtype.val hfx).symm)
            exact congrArg Subtype.val (hfinj hfeq)
        · rintro rfl
          exact Or.inr ⟨x.2, congrArg Subtype.val hfx⟩
      rw [hnb, Finset.card_singleton]

omit [Fintype V] [DecidableEq V] in
/-- Two edge-disjoint Hamiltonian subgraphs on a common finite vertex set `W ⊆ V` immediately
yield `HasTwoEdgeDisjointCycles G`. -/
theorem hasTwoEdgeDisjointCycles_of_two_hamiltonian
    {G : SimpleGraph V} {W : Finset V}
    {H₁ H₂ : SimpleGraph W}
    (h₁ : H₁ ≤ Spec.induceFinset G W)
    (h₂ : H₂ ≤ Spec.induceFinset G W)
    (hdisj : Spec.EdgeDisjoint H₁ H₂)
    (hHam₁ : Spec.IsHamiltonian H₁)
    (hHam₂ : Spec.IsHamiltonian H₂) :
    HasTwoEdgeDisjointCycles G := by
  rcases hHam₁ with ⟨u, p, hp_cyc, hp_supp⟩
  rcases hHam₂ with ⟨v, q, hq_cyc, hq_supp⟩
  have hind : HasTwoEdgeDisjointCycles (Spec.induceFinset G W) := by
    refine ⟨u, v, p.mapLe h₁, q.mapLe h₂, ?_, ?_, ?_, ?_⟩
    · exact (SimpleGraph.Walk.isCycle_mapLe h₁).2 hp_cyc
    · exact (SimpleGraph.Walk.isCycle_mapLe h₂).2 hq_cyc
    · intro x
      rw [SimpleGraph.Walk.support_mapLe_eq_support, SimpleGraph.Walk.support_mapLe_eq_support]
      exact ⟨fun _ => hq_supp x, fun _ => hp_supp x⟩
    · intro e he₁ he₂
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he₁ he₂
      induction e using Sym2.ind with
      | _ a b =>
        exact hdisj a b ⟨p.adj_of_mem_edges he₁, q.adj_of_mem_edges he₂⟩
  exact HasTwoEdgeDisjointCycles.of_induce hind

end MatchingAndHamiltonBridge

end Conjectures.Erdos.P585
