import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Iwasawa invariant `δ_v` of `GL₂` over a non-archimedean field

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.2:
"the character `δ_v : P(F_v) → ℝ^×`, `(a b; 0 d) ↦ |a / d| ^ (1/2)`, extends to a function
`δ_v : GL₂(F_v) → ℝ^×` by the Iwasawa decomposition". It enters the identity (6.2.1) and, through
`δ_f(g g₀) = δ_f(g₀)`, the proof of the key Lemma 6.1.

For a field `K` with an ultrametric norm (a non-archimedean local field with its normalised
absolute value) this file gives `δ` by a closed formula in the bottom row `(c, d)` of `g`,
`δ(g) = |det g| ^ (1/2) / max |c| |d|`, and proves the two properties that characterise the
extension by the Iwasawa decomposition `GL₂(K) = P(K) · GL₂(𝒪)`:

* `nonarchDelta_upperTriangular_mul`: `δ((a b; 0 d) · g) = |a / d| ^ (1/2) · δ(g)`;
* `nonarchDelta_mul_of_integral`: `δ(g · κ) = δ(g)` for `κ` with entries of norm at most one and
  determinant of norm one (`κ ∈ GL₂(𝒪)`);
* `nonarchDelta_of_integral`: `δ = 1` on `GL₂(𝒪)`; `nonarchDelta_upperTriangular`: the value
  `|a / d| ^ (1/2)` on `P(K)`.
-/

noncomputable section

namespace ERH.Colmez

variable {K : Type*} [NormedField K]

/-- The invariant `δ_v` of `GL₂(K)` over a non-archimedean field (Yuan–Zhang §6.2), by its closed
formula in the bottom row `(c, d)` of `g`: `|det g| ^ (1/2) / max |c| |d|`. -/
def nonarchDelta (g : Matrix (Fin 2) (Fin 2) K) : ℝ :=
  √‖g.det‖ / max ‖g 1 0‖ ‖g 1 1‖

/-- The upper triangular matrix `(a b; 0 d)` over `K`. -/
def upperTriangularK (a b d : K) : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a, b], ![0, d]]

lemma upperTriangularK_mul_one_zero (a b d : K) (g : Matrix (Fin 2) (Fin 2) K) :
    (upperTriangularK a b d * g) 1 0 = d * g 1 0 := by
  simp [upperTriangularK, Matrix.mul_apply, Fin.sum_univ_two]

lemma upperTriangularK_mul_one_one (a b d : K) (g : Matrix (Fin 2) (Fin 2) K) :
    (upperTriangularK a b d * g) 1 1 = d * g 1 1 := by
  simp [upperTriangularK, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_upperTriangularK (a b d : K) : (upperTriangularK a b d).det = a * d := by
  rw [Matrix.det_fin_two]
  simp [upperTriangularK]

/-- Left equivariance under the upper triangular group:
`δ((a b; 0 d) · g) = |a / d| ^ (1/2) · δ(g)`. -/
theorem nonarchDelta_upperTriangular_mul (a b d : K) (hd : d ≠ 0)
    (g : Matrix (Fin 2) (Fin 2) K) :
    nonarchDelta (upperTriangularK a b d * g) = √(‖a‖ / ‖d‖) * nonarchDelta g := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  rw [nonarchDelta, nonarchDelta, upperTriangularK_mul_one_zero, upperTriangularK_mul_one_one,
    Matrix.det_mul, det_upperTriangularK, norm_mul, norm_mul, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ hd'.le, Real.sqrt_mul (mul_nonneg (norm_nonneg a) hd'.le),
    Real.sqrt_mul (norm_nonneg a), Real.sqrt_div (norm_nonneg a)]
  have h : √‖d‖ * √‖d‖ = ‖d‖ := Real.mul_self_sqrt hd'.le
  have hs : √‖d‖ ≠ 0 := (Real.sqrt_pos.2 hd').ne'
  have hk : √‖a‖ * √‖d‖ / ‖d‖ = √‖a‖ / √‖d‖ := by
    rw [div_eq_div_iff hd'.ne' hs]
    linear_combination √‖a‖ * h
  rw [mul_div_mul_comm, hk]

/-- The value on the upper triangular group: `δ((a b; 0 d)) = |a / d| ^ (1/2)`. -/
theorem nonarchDelta_upperTriangular (a b d : K) (hd : d ≠ 0) :
    nonarchDelta (upperTriangularK a b d) = √(‖a‖ / ‖d‖) := by
  have h := nonarchDelta_upperTriangular_mul a b d hd 1
  rw [mul_one] at h
  rw [h, nonarchDelta]
  simp

variable [IsUltrametricDist K]

/-- The bottom row of `g · κ` is bounded by the bottom row of `g` when the entries of `κ` have
norm at most one. -/
lemma max_bottomRow_mul_le (g κ : Matrix (Fin 2) (Fin 2) K) (hκ : ∀ i j, ‖κ i j‖ ≤ 1) :
    max ‖(g * κ) 1 0‖ ‖(g * κ) 1 1‖ ≤ max ‖g 1 0‖ ‖g 1 1‖ := by
  have key (j : Fin 2) : ‖(g * κ) 1 j‖ ≤ max ‖g 1 0‖ ‖g 1 1‖ := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hκ 0 j)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hκ 1 j)
  exact max_le (key 0) (key 1)

/-- Right invariance under `GL₂(𝒪)`: `δ(g · κ) = δ(g)` when the entries of `κ` have norm at most
one and its determinant has norm one. -/
theorem nonarchDelta_mul_of_integral (g κ : Matrix (Fin 2) (Fin 2) K) (hκ : ∀ i j, ‖κ i j‖ ≤ 1)
    (hdet : ‖κ.det‖ = 1) : nonarchDelta (g * κ) = nonarchDelta g := by
  have hle := max_bottomRow_mul_le g κ hκ
  -- the reverse inequality, from `g · det κ = (g κ) · adj κ`
  have h0 : g 1 0 * κ.det = (g * κ) 1 0 * κ 1 1 + (g * κ) 1 1 * (-κ 1 0) := by
    rw [Matrix.det_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    ring
  have h1 : g 1 1 * κ.det = (g * κ) 1 0 * (-κ 0 1) + (g * κ) 1 1 * κ 0 0 := by
    rw [Matrix.det_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    ring
  have hb (x y u v : K) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖x * u + y * v‖ ≤ max ‖x‖ ‖y‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hu
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hv
  have hge : max ‖g 1 0‖ ‖g 1 1‖ ≤ max ‖(g * κ) 1 0‖ ‖(g * κ) 1 1‖ := by
    refine max_le ?_ ?_
    · have := hb ((g * κ) 1 0) ((g * κ) 1 1) (κ 1 1) (-κ 1 0) (hκ 1 1) (by rw [norm_neg]; exact hκ 1 0)
      rwa [← h0, norm_mul, hdet, mul_one] at this
    · have := hb ((g * κ) 1 0) ((g * κ) 1 1) (-κ 0 1) (κ 0 0) (by rw [norm_neg]; exact hκ 0 1) (hκ 0 0)
      rwa [← h1, norm_mul, hdet, mul_one] at this
  rw [nonarchDelta, nonarchDelta, Matrix.det_mul, norm_mul, hdet, mul_one, le_antisymm hle hge]

/-- `δ = 1` on `GL₂(𝒪)`. -/
theorem nonarchDelta_of_integral (κ : Matrix (Fin 2) (Fin 2) K) (hκ : ∀ i j, ‖κ i j‖ ≤ 1)
    (hdet : ‖κ.det‖ = 1) : nonarchDelta κ = 1 := by
  have h := nonarchDelta_mul_of_integral 1 κ hκ hdet
  rw [one_mul] at h
  rw [h, nonarchDelta]
  simp

end ERH.Colmez
