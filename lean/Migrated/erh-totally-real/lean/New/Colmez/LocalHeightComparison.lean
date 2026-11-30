import New.Colmez.LocalIntersectionSplit

/-!
# Local comparison of the derivative series and the height series (Yuan–Zhang, Proposition 9.2)

In Yuan–Zhang, *On the averaged Colmez conjecture*, §9.1, the local term at a finite place `v` is

`d_φ(1, y, u) = 2 n_φ(1, y, u) log N_v - c_φ(1, y, u) + log |u q(y)|_v φ(y, u)`, `(y, u) ∈ E_v^× × F_v^×`,

and Proposition 9.2 (2) says `d_φ(1, y, u) = - log |d_v q(j_v)|_v φ(y, u)` at a place split in `E`.

This file has the part of it that comes from the height series, at a split place and for the
standard function:

* `two_mul_splitIntersection_std_add_log`:
  `2 n_φ(y, u) log N_w + log |u q(y)|_w φ(y, u) = 0` for `y = diag(a, d)`,

so that `d_φ(1, y, u) = - c_φ(1, y, u)` there. The term `c_φ` (Lemma 7.6 of the source: the
derivative of the normalised intertwining integral) is not in this file.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix

variable {K : Type*} [Field K] [NumberField K] (w : FinPlace K)

/-- **The height-series part of Proposition 9.2 (2)** (split place, standard function):
`2 n_φ(y, u) log N_w + log |u q(y)|_w φ(y, u) = 0` for `y = diag(a, d)`, `q(y) = a d`. -/
theorem two_mul_splitIntersection_std_add_log (a d u : LocField w) (ha : a ≠ 0) (hd : d ≠ 0) :
    2 * splitIntersection w (stdMatFn w) (Matrix.diagonal ![a, d]) u * Real.log (w.q : ℝ) +
      Real.log ‖u * (a * d)‖ * stdMatFn w (Matrix.diagonal ![a, d]) u = 0 := by
  have h := splitIntersection_std w a d u ha hd
  rw [stdMatFn_diagonal] at h ⊢
  by_cases h1 : a ∈ LocInt w ∧ d ∈ LocInt w ∧ Valued.v u = 1
  · simp only [h1, and_self, ↓reduceIte, mul_one] at h ⊢
    rw [norm_mul u, norm_eq_one_of_valued_eq_one (K := K) (w := w) h1.2.2, one_mul]
    linear_combination 2 * h
  · simp only [h1, ↓reduceIte, mul_zero] at h ⊢
    linear_combination 2 * h

end ERH.Colmez
