import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The key lemma on pseudo-theta series: the real Iwasawa invariants and the Vandermonde step

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.2
("Approximation by induced theta series") and §6.3 (Lemma 6.1, the key lemma), used in §9.1 for
Theorem 1.7.

The proof of Lemma 6.1 ends with an identity `∑ k ≤ n, ρ∞(g)ᵏ δ(g)ᵏ fₖ(g) = 0` (6.3.1) between
automorphic forms `fₖ`, tested at the rational matrices `g_N = (1 0; N 1)`, where
`ρ∞(g_N) δ∞(g_N) = (1 + i N)⁻ᵈ`, `d = [F : ℚ]`, and concludes `fₖ = 0` from a Vandermonde
determinant. This file proves these two steps:

* `realDelta`, `realRho`: the invariants `δ_v`, `ρ_v` of `GL₂(ℝ)` of §6.2, by their closed
  formulas in the bottom row; `realDelta_mul_rotation`, `realRho_mul_rotation` show that they are
  the invariants of the source: on `(a b; 0 d) · (cos θ  sin θ; −sin θ  cos θ)` with `a > 0` they
  are `|a / d| ^ (1/2)` and `e ^ (i θ)`;
* `realRho_mul_realDelta_lowerUnipotent`: `ρ_v(g_N) δ_v(g_N) = (1 + i N)⁻¹`;
* `eq_zero_of_forall_sum_pow_mul_eq_zero`: the Vandermonde step;
* `eq_zero_of_forall_sum_iwasawa_pow_mul_eq_zero`: the conclusion of the proof of Lemma 6.1 at one
  point `g₀`: if `∑ k, ((1 + i N)⁻ᵈ)ᵏ tᵏ fₖ = 0` for all `N` in a set of multiples, with `t ≠ 0`
  (the value `δ_f(g₀)`), then every `fₖ` vanishes.
-/

noncomputable section

namespace ERH.Colmez

open Complex

/-- The invariant `δ_v` of `GL₂(ℝ)` (Yuan–Zhang §6.2): the extension by the Iwasawa decomposition
of `(a b; 0 d) ↦ |a / d| ^ (1/2)`. In the bottom row `(c, d)` of `g` it is
`|det g| ^ (1/2) / (c² + d²) ^ (1/2)`. -/
def realDelta (g : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  √|g.det| / √(g 1 0 ^ 2 + g 1 1 ^ 2)

/-- The invariant `ρ_v` of `GL₂(ℝ)` at a real place (Yuan–Zhang §6.2): `ρ_v(g) = e ^ (i θ)` for
`g = (a b; 0 d) · (cos θ  sin θ; −sin θ  cos θ)` with `a > 0`. In the bottom row `(c, d)` of `g` it
is `sign (det g) · (d − i c) / (c² + d²) ^ (1/2)` (the sign is `1` for `det g > 0`, else `-1`). -/
def realRho (g : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  (if 0 < g.det then 1 else -1) * ((g 1 1 : ℂ) - (g 1 0 : ℂ) * I) / (√(g 1 0 ^ 2 + g 1 1 ^ 2) : ℝ)

/-- The upper triangular matrix `(a b; 0 d)`. -/
def upperTriangular (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![0, d]]

/-- The rotation `(cos θ  sin θ; −sin θ  cos θ)`. -/
def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

/-- The matrix `g_N = (1 0; N 1)`. -/
def lowerUnipotent (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![N, 1]]

lemma upperTriangular_mul_rotation_one_zero (a b d θ : ℝ) :
    (upperTriangular a b d * rotation θ) 1 0 = -(d * Real.sin θ) := by
  simp [upperTriangular, rotation, Matrix.mul_apply, Fin.sum_univ_two]

lemma upperTriangular_mul_rotation_one_one (a b d θ : ℝ) :
    (upperTriangular a b d * rotation θ) 1 1 = d * Real.cos θ := by
  simp [upperTriangular, rotation, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_upperTriangular_mul_rotation (a b d θ : ℝ) :
    (upperTriangular a b d * rotation θ).det = a * d := by
  rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [upperTriangular, rotation, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  have h := Real.cos_sq_add_sin_sq θ
  ring_nf
  ring_nf at h
  linear_combination (a * d) * h

lemma bottomRow_sq_upperTriangular_mul_rotation (a b d θ : ℝ) :
    (upperTriangular a b d * rotation θ) 1 0 ^ 2 + (upperTriangular a b d * rotation θ) 1 1 ^ 2 =
      d ^ 2 := by
  rw [upperTriangular_mul_rotation_one_zero, upperTriangular_mul_rotation_one_one]
  linear_combination d ^ 2 * Real.cos_sq_add_sin_sq θ

/-- `δ_v` is the invariant of the source: `δ_v((a b; 0 d) k_θ) = |a / d| ^ (1/2)`. -/
theorem realDelta_mul_rotation (a b d θ : ℝ) (hd : d ≠ 0) :
    realDelta (upperTriangular a b d * rotation θ) = √|a / d| := by
  rw [realDelta, bottomRow_sq_upperTriangular_mul_rotation, det_upperTriangular_mul_rotation,
    Real.sqrt_sq_eq_abs, abs_mul, abs_div]
  have hd' : 0 < |d| := abs_pos.2 hd
  rw [Real.sqrt_mul (abs_nonneg a), Real.sqrt_div (abs_nonneg a), div_eq_div_iff hd'.ne'
    (Real.sqrt_ne_zero'.2 hd')]
  have h : √|d| * √|d| = |d| := Real.mul_self_sqrt (abs_nonneg d)
  linear_combination √|a| * h

/-- `ρ_v` is the invariant of the source: `ρ_v((a b; 0 d) k_θ) = e ^ (i θ)` for `a > 0`. -/
theorem realRho_mul_rotation (a b d θ : ℝ) (ha : 0 < a) (hd : d ≠ 0) :
    realRho (upperTriangular a b d * rotation θ) = exp (θ * I) := by
  rw [realRho, bottomRow_sq_upperTriangular_mul_rotation, det_upperTriangular_mul_rotation,
    upperTriangular_mul_rotation_one_zero, upperTriangular_mul_rotation_one_one,
    Real.sqrt_sq_eq_abs, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [div_eq_iff (by exact_mod_cast (abs_pos.2 hd).ne')]
  rcases lt_or_gt_of_ne hd with h | h
  · rw [abs_of_neg h]
    simp only [not_lt.2 (mul_neg_of_pos_of_neg ha h).le, ↓reduceIte]
    push_cast
    ring
  · rw [abs_of_pos h]
    simp only [mul_pos ha h, ↓reduceIte]
    push_cast
    ring

/-- **The explicit computation in the proof of Lemma 6.1** (one real place):
`ρ_v(g_N) δ_v(g_N) = (1 + i N)⁻¹` for `g_N = (1 0; N 1)`. -/
theorem realRho_mul_realDelta_lowerUnipotent (N : ℝ) :
    realRho (lowerUnipotent N) * (realDelta (lowerUnipotent N) : ℂ) = (1 + (N : ℂ) * I)⁻¹ := by
  have hdet : (lowerUnipotent N).det = 1 := by
    rw [Matrix.det_fin_two]; simp [lowerUnipotent]
  have h10 : lowerUnipotent N 1 0 = N := by simp [lowerUnipotent]
  have h11 : lowerUnipotent N 1 1 = 1 := by simp [lowerUnipotent]
  have hpos : (0 : ℝ) < N ^ 2 + 1 := by positivity
  set r : ℝ := √(N ^ 2 + 1) with hr
  have hr2 : r * r = N ^ 2 + 1 := Real.mul_self_sqrt hpos.le
  have hrC : (r : ℂ) * (r : ℂ) = (N : ℂ) ^ 2 + 1 := by
    rw [← ofReal_mul, hr2]; push_cast; ring
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hI : I ^ 2 = -1 := I_sq
  refine eq_inv_of_mul_eq_one_left ?_
  rw [realRho, realDelta, hdet, h10, h11, abs_one, Real.sqrt_one, one_pow, ← hr]
  simp only [zero_lt_one, ↓reduceIte]
  push_cast
  have h : (1 : ℂ) * (1 - (N : ℂ) * I) / r * (1 / r) * (1 + (N : ℂ) * I) =
      ((1 - (N : ℂ) * I) * (1 + (N : ℂ) * I)) / (r * r) := by
    field_simp
  rw [h, hrC, div_eq_one_iff_eq (by rw [← hrC]; exact mul_ne_zero hr0 hr0)]
  linear_combination -(N : ℂ) ^ 2 * hI

/-- **The Vandermonde step of Lemma 6.1.** If `∑ k ≤ n, (z N)ᵏ cₖ = 0` at infinitely many distinct
values `z N`, then every `cₖ` is zero. -/
theorem eq_zero_of_forall_sum_pow_mul_eq_zero {n : ℕ} (c : Fin (n + 1) → ℂ) (z : ℕ → ℂ)
    (hz : Function.Injective z) (h : ∀ N : ℕ, ∑ k : Fin (n + 1), z N ^ (k : ℕ) * c k = 0) :
    c = 0 := by
  let p : Polynomial ℂ := ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ) (c k)
  have hroot : ∀ N : ℕ, p.IsRoot (z N) := fun N ↦ by
    rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum, ← h N]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
  have hsub : Set.range z ⊆ {x | p.IsRoot x} := by
    rintro x ⟨N, rfl⟩
    exact hroot N
  have hp : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p ((Set.infinite_range_of_injective hz).mono hsub)
  funext j
  have hcoeff : p.coeff (j : ℕ) = c j := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
    · simp [Polynomial.coeff_monomial]
    · intro k _ hk
      have hne : (k : ℕ) ≠ (j : ℕ) := fun hkj ↦ hk (Fin.ext hkj)
      simp [Polynomial.coeff_monomial, hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [← hcoeff, hp, Polynomial.coeff_zero, Pi.zero_apply]

/-- The values `(1 + i N)⁻ᵈ` are distinct for distinct natural `N` when `d ≥ 1`: their norms
`(1 + N²) ^ (-d / 2)` are strictly decreasing. -/
lemma injective_inv_one_add_mul_I_pow {d : ℕ} (hd : 0 < d) :
    Function.Injective fun N : ℕ ↦ ((1 + (N : ℂ) * I)⁻¹) ^ d := by
  have hnorm (N : ℕ) : ‖(1 + (N : ℂ) * I)‖ ^ 2 = 1 + (N : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  intro M N hMN
  have h1 : ‖((1 + (M : ℂ) * I)⁻¹) ^ d‖ = ‖((1 + (N : ℂ) * I)⁻¹) ^ d‖ := congrArg norm hMN
  rw [norm_pow, norm_pow, norm_inv, norm_inv] at h1
  have h2 : ‖(1 + (M : ℂ) * I)‖⁻¹ = ‖(1 + (N : ℂ) * I)‖⁻¹ :=
    (pow_left_inj₀ (by positivity) (by positivity) hd.ne').1 h1
  have h3 : ‖(1 + (M : ℂ) * I)‖ = ‖(1 + (N : ℂ) * I)‖ := inv_injective h2
  have h4 : (1 : ℝ) + (M : ℝ) ^ 2 = 1 + (N : ℝ) ^ 2 := by rw [← hnorm M, ← hnorm N, h3]
  have h5 : (M : ℝ) ^ 2 = (N : ℝ) ^ 2 := by linarith
  have h6 : (M : ℝ) = N := by
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [sq_nonneg ((M : ℝ) - N), sq_nonneg ((M : ℝ) + N)]
  exact_mod_cast h6

/-- **The conclusion of the proof of Lemma 6.1 at a point** (Yuan–Zhang §6.3, after (6.3.1)).
Let `d = [F : ℚ] ≥ 1`, let `t ≠ 0` (the value `δ_f(g₀)`), and let `f₀, …, fₙ` be complex numbers
(the values `fₖ(g₀)`). If for all multiples `N` of some `M ≥ 1`
`∑ k ≤ n, ((1 + i N)⁻ᵈ)ᵏ tᵏ fₖ = 0`, then every `fₖ` is zero. -/
theorem eq_zero_of_forall_sum_iwasawa_pow_mul_eq_zero {n d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    {t : ℂ} (ht : t ≠ 0) (f : Fin (n + 1) → ℂ)
    (h : ∀ N : ℕ, M ∣ N →
      ∑ k : Fin (n + 1), (((1 + (N : ℂ) * I)⁻¹) ^ d) ^ (k : ℕ) * t ^ (k : ℕ) * f k = 0) :
    f = 0 := by
  have hz : Function.Injective fun N : ℕ ↦ ((1 + ((M * N : ℕ) : ℂ) * I)⁻¹) ^ d :=
    (injective_inv_one_add_mul_I_pow hd).comp fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hM hab
  have hc := eq_zero_of_forall_sum_pow_mul_eq_zero (fun k ↦ t ^ (k : ℕ) * f k) _ hz fun N ↦ by
    simpa only [mul_assoc] using h (M * N) (dvd_mul_right M N)
  funext k
  have hk := congrFun hc k
  simpa [ht] using hk

end ERH.Colmez
