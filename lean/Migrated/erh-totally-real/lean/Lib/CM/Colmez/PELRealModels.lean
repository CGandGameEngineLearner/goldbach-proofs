import Lib.CM.Colmez.PELHodgeStructure
import Mathlib.Algebra.Quaternion

/-!
# The quaternionic PEL datum at a real place: the model over the CM field and the two real models

Source: X. Yuan and S. Zhang, *On the averaged Colmez conjecture* (arXiv:1507.06903v3), §3.1.
`B = ℍ[F, −δ, 0, c]` (`i² = −δ`, `j² = c`), `E = F(i)`, `B' = B ⊗_F E`. At a real place `σ` of `F`,
with `σ δ = s²` and a complex embedding of `E` over `σ` sending `i` to `i s`, the algebra
`B'_σ` is `M₂(ℂ)` by the model over `E`:

  `x = e₁ + e₂ j ↦ [[e₁, c e₂], [ē₂, ē₁]]`                         (`splitE`).

In this model the involution of `B'` (canonical involution of `B`, complex conjugation of `E`) is
`X ↦ H⁻¹ X* H` with the hermitian matrix `H = diag (1, −c)` (`barE`, `barE_smul_splitE`).

This file compares that model with the two models of `PELHodgeStructure.lean`:

* at a definite place (`σ c = −p² < 0`): conjugation by `diag (1, p)` turns `barE` into the
  conjugate transpose `barDef` (`defChange_mul_barE`);
* at the split place (`τ c = p² > 0`): conjugation by `C = [[i s, i s p], [1, −p]]` turns
  `splitE` into the real matrix model `[[r + p y, −s² x + s² p z], [x + p z, r − p y]]` of
  `r + x i + y j + z k` (`splitChange_mul_splitE`; this is the matrix of
  `ERH.Colmez.coherentIntoMarkedReal_apply`) and `barE` into `barSplit` (`barSplit_mul_splitChange`);
* `hodgeMatrix_mul_splitChange`: the complex structure of the CM point `z₀ = i s` is, in the model
  over `E`, right multiplication by `diag (−i, i)` — the image of the unit `−i / s` of `E_τ`, as
  it must be for the point fixed by `E^×`.
-/

noncomputable section

namespace New.Colmez.PELHodge

open Matrix Complex
open scoped Quaternion

private lemma I_pow_three' : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma I_pow_four' : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring

/-- Close a polynomial identity over `ℂ` that needs `I ^ 2 = -1`. -/
local macro "cring" : tactic =>
  `(tactic| first
    | done
    | (ring; done)
    | (ring_nf; simp only [Complex.I_sq, I_pow_three', I_pow_four']; ring; done)
    | (ring_nf; simp only [Complex.I_sq, I_pow_three', I_pow_four']; done)
    | (field_simp; ring; done)
    | (field_simp; ring_nf; simp only [Complex.I_sq, I_pow_three', I_pow_four']; ring; done)
    | (field_simp; ring_nf; simp only [Complex.I_sq, I_pow_three', I_pow_four']; done)
    | (field_simp; done))

/-- The model of `ℍ[ℝ, −s², 0, c]` over the CM field at a real place: `e₁ + e₂ j` goes to
`[[e₁, c e₂], [ē₂, ē₁]]`, where `e = u + v i` is read as `u + v (i s) ∈ ℂ`. -/
def splitE (s c : ℝ) (q : ℍ[ℝ,-(s ^ 2),0,c]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.re : ℂ) + Complex.I * s * q.imI, c * ((q.imJ : ℂ) + Complex.I * s * q.imK);
    (q.imJ : ℂ) - Complex.I * s * q.imK, (q.re : ℂ) - Complex.I * s * q.imI]

theorem splitE_one (s c : ℝ) : splitE s c 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitE]

/-- The model over `E` is multiplicative. -/
theorem splitE_mul (s c : ℝ) (q q' : ℍ[ℝ,-(s ^ 2),0,c]) :
    splitE s c (q * q') = splitE s c q * splitE s c q' := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  obtain ⟨r0, r1, r2, r3⟩ := q'
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [splitE, QuaternionAlgebra.mk_mul_mk, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      push_cast
      cring

/-- The canonical involution of the quaternion algebra is the adjugate in the model over `E`. -/
theorem splitE_star (s c : ℝ) (q : ℍ[ℝ,-(s ^ 2),0,c]) :
    splitE s c (star q) = (splitE s c q).adjugate := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [splitE, QuaternionAlgebra.star_mk]
      cring

/-- The involution of `B'_σ` in the model over `E`: `X ↦ H⁻¹ X* H`, `H = diag (1, −c)`. -/
def barE (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![starRingEnd ℂ (X 0 0), -((c : ℂ) * starRingEnd ℂ (X 1 0));
    -(starRingEnd ℂ (X 0 1) / (c : ℂ)), starRingEnd ℂ (X 1 1)]

/-- On `B'_σ = B_σ ⊗ ℂ` the involution `barE` is the canonical involution of `B` and the complex
conjugation of `E`: `\overline{λ x} = λ̄ x̄` for `x ∈ B_σ`. -/
theorem barE_smul_splitE {s c : ℝ} (hc : c ≠ 0) (l : ℂ) (q : ℍ[ℝ,-(s ^ 2),0,c]) :
    barE c (l • splitE s c q) = starRingEnd ℂ l • splitE s c (star q) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨q0, q1, q2, q3⟩ := q
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [barE, splitE, QuaternionAlgebra.star_mk, Complex.conj_ofReal]
      cring

/-! ### A definite place: `c = −p²` -/

/-- At a definite place, conjugation by `diag (1, p)` turns the involution of the model over `E`
into the conjugate transpose: `C · barE X = barDef (C X C⁻¹) · C`. -/
theorem defChange_mul_barE {p : ℝ} (hp : p ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.diagonal ![(1 : ℂ), p] * barE (-(p ^ 2)) X =
      barDef (Matrix.diagonal ![(1 : ℂ), p] * X * Matrix.diagonal ![(1 : ℂ), (p : ℂ)⁻¹]) *
        Matrix.diagonal ![(1 : ℂ), p] := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [barE, barDef, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Complex.conj_ofReal]
      cring

/-! ### The split place: `c = p²` -/

/-- The change of basis at the split place: its columns are `(z₀, 1)` and `−p (z̄₀, 1)` for the
CM point `z₀ = i s`. -/
def splitChange (s p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * s, Complex.I * s * p; 1, -(p : ℂ)]

/-- The real matrix model of `r + x i + y j + z k` at the split place. -/
def realModel (s p : ℝ) (q : ℍ[ℝ,-(s ^ 2),0,p ^ 2]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((q.re + p * q.imJ : ℝ) : ℂ), ((-(s ^ 2 * q.imI) + s ^ 2 * p * q.imK : ℝ) : ℂ);
    ((q.imI + p * q.imK : ℝ) : ℂ), ((q.re - p * q.imJ : ℝ) : ℂ)]

/-- The change of basis carries the model over `E` to the real matrix model. -/
theorem splitChange_mul_splitE (s p : ℝ) (q : ℍ[ℝ,-(s ^ 2),0,p ^ 2]) :
    splitChange s p * splitE s (p ^ 2) q = realModel s p q * splitChange s p := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [splitChange, splitE, realModel, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      push_cast
      cring

/-- The change of basis carries the involution of the model over `E` to `barSplit`: if
`Y C = C X` then `barSplit Y · C = C · barE X`. -/
theorem barSplit_mul_splitChange {s p : ℝ} (hs : s ≠ 0) (hp : p ≠ 0)
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (h : Y * splitChange s p = splitChange s p * X) :
    barSplit Y * splitChange s p = splitChange s p * barE (p ^ 2) X := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  -- solve `Y C = C X` for the entries of `X`
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [splitChange, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e01 e10 e11
  have x00 : X 0 0 = (Y 0 0 * (Complex.I * s) + Y 0 1 + Complex.I * s * (Y 1 0 * (Complex.I * s) +
      Y 1 1)) / (2 * Complex.I * s) := by
    rw [eq_div_iff (by simp [hs'])]
    linear_combination (-1 : ℂ) * e00 - Complex.I * s * e10
  have x10 : X 1 0 = (Y 0 0 * (Complex.I * s) + Y 0 1 - Complex.I * s * (Y 1 0 * (Complex.I * s) +
      Y 1 1)) / (2 * Complex.I * s * p) := by
    rw [eq_div_iff (by simp [hs', hp'])]
    linear_combination (-1 : ℂ) * e00 + Complex.I * s * e10
  have x01 : X 0 1 = (Y 0 0 * (Complex.I * s * p) - Y 0 1 * p + Complex.I * s * (Y 1 0 *
      (Complex.I * s * p) - Y 1 1 * p)) / (2 * Complex.I * s) := by
    rw [eq_div_iff (by simp [hs'])]
    linear_combination (-1 : ℂ) * e01 - Complex.I * s * e11
  have x11 : X 1 1 = (Y 0 0 * (Complex.I * s * p) - Y 0 1 * p - Complex.I * s * (Y 1 0 *
      (Complex.I * s * p) - Y 1 1 * p)) / (2 * Complex.I * s * p) := by
    rw [eq_div_iff (by simp [hs', hp'])]
    linear_combination (-1 : ℂ) * e01 + Complex.I * s * e11
  rw [barSplit_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [splitChange, barE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, x00, x01, x10, x11, map_div₀, map_add, map_sub,
        map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      cring

/-- **The complex structure of the CM point in the model over `E`.** For `z₀ = i s`, `s > 0`:
`N_{z₀} C = C diag (−i, i)`. -/
theorem hodgeMatrix_mul_splitChange {s : ℝ} (hs : s ≠ 0) (p : ℝ) :
    hodgeMatrix (Complex.I * s) * splitChange s p =
      splitChange s p * Matrix.diagonal ![-Complex.I, Complex.I] := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [hodgeMatrix, splitChange, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
      cring

end New.Colmez.PELHodge

end
