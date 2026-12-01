import Lib.GroupScheme.Tate.CyclicBasis
import Lib.GroupScheme.Tate.ParamsJacobian
import Mathlib

/-!
# The Fourier projectors on a simultaneous eigenbasis (node H1.LA3)

`K` is a field, `Aε` and `Aπ` are square matrices over `K`, `ζ` is a root of unity with
`ζ ^ (q - 1) = 1`, the number `q - 1` is invertible in `K`, and the powers `ζ ^ ex s`, `s < h`,
are pairwise distinct. We are given a basis of column vectors, the columns of a matrix `V` with
two-sided inverse `W`, such that every column is an eigenvector of `Aε` and of `Aπ`: the column
`k` has the eigenvalue `ζ ^ ex s` for `Aε` if its label `lab k` is `some s`, it is killed by `Aε`
if its label is `none`, and it has the eigenvalue `θ k` for `Aπ`. In matrix form:
`Aε * V = V * diagonal (eig ζ ex lab)` and `Aπ * V = V * diagonal θ`.

Write `F s = Tate.CyclicBasis.proj Aε ζ q (ex s)` for the Fourier projectors of `Aε`.

## Main results

* `proj_mul_basis`, `proj_eq`: `F s` is the projector onto the span of the columns with the
  label `some s`, along the span of the other columns.
* `sum_proj_eq` (C4): `∑ s, F s = Aε ^ (q - 1)`.
* `trace_proj_eq` (C3): the trace of `F s` is the number of columns with the label `some s`.
* `aeval_mul_proj_eq_zero` (C5): a product of factors `X - θ k` which contains every column with
  the label `some s`, evaluated at `Aπ`, kills `F s`.
* `exists_theta`, `trace_proj_eq_of_card`: the facts (C5) and (C3) in the form used by
  `Tate.CyclicBasis.norm_last_row`.
* `pow_eq_of_eigenbasis`, `commute_of_eigenbasis`: `Aε ^ q = Aε` and `Aε * Aπ = Aπ * Aε`.
-/

open Matrix Polynomial

namespace Tate.EigenbasisFacts

open Tate.CyclicBasis

/-! ### Matrices which are diagonal on a basis -/

section Basis

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Two matrices which agree on the columns of a matrix `V` with a right inverse are equal. -/
theorem eq_of_mul_basis_eq {V : Matrix ι κ K} {W : Matrix κ ι K} (hVW : V * W = 1)
    {M N : Matrix ι ι K} (h : M * V = N * V) : M = N := by
  rw [← Matrix.mul_one M, ← Matrix.mul_one N, ← hVW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

/-- If the columns of `V` are eigenvectors of `A` with the eigenvalues `ε k`, they are
eigenvectors of `A ^ n` with the eigenvalues `ε k ^ n`. -/
theorem pow_mul_basis [DecidableEq κ] {A : Matrix ι ι K} {V : Matrix ι κ K} {ε : κ → K}
    (hA : A * V = V * diagonal ε) (n : ℕ) : A ^ n * V = V * diagonal (fun k ↦ ε k ^ n) := by
  induction n with
  | zero =>
    have h1 : (fun k ↦ ε k ^ 0) = fun _ ↦ (1 : K) := funext fun k ↦ pow_zero _
    rw [pow_zero, Matrix.one_mul, h1, diagonal_one, Matrix.mul_one]
  | succ n ih =>
    have h1 : (fun k ↦ ε k ^ (n + 1)) = fun k ↦ ε k ^ n * ε k := funext fun k ↦ pow_succ _ _
    rw [pow_succ, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      diagonal_mul_diagonal, h1]

/-- If the columns of `V` are eigenvectors of `A` with the eigenvalues `θ k`, they are
eigenvectors of `m(A)`, for a polynomial `m`, with the eigenvalues `m(θ k)`. -/
theorem aeval_mul_basis [DecidableEq κ] {A : Matrix ι ι K} {V : Matrix ι κ K} {θ : κ → K}
    (hA : A * V = V * diagonal θ) (m : K[X]) :
    aeval A m * V = V * diagonal (fun k ↦ m.eval (θ k)) := by
  induction m using Polynomial.induction_on' with
  | add p r hp hr =>
    have h1 : (fun k ↦ (p + r).eval (θ k)) = fun k ↦ p.eval (θ k) + r.eval (θ k) :=
      funext fun k ↦ eval_add
    rw [map_add, Matrix.add_mul, hp, hr, h1, ← diagonal_add, Matrix.mul_add]
  | monomial n a =>
    have h1 : (fun k ↦ (monomial n a).eval (θ k)) = fun k ↦ a * θ k ^ n :=
      funext fun k ↦ eval_monomial
    have h2 : (diagonal fun k ↦ a * θ k ^ n) = a • diagonal fun k ↦ θ k ^ n := by
      ext i j
      rw [Matrix.smul_apply, diagonal_apply, diagonal_apply, smul_eq_mul]
      split_ifs
      · rfl
      · rw [mul_zero]
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      Matrix.smul_mul, pow_mul_basis hA, h1, h2, Matrix.mul_smul]

end Basis

/-! ### The eigenvalues of `Aε` -/

section Eig

variable {K : Type*} [NormedField K] {κ : Type*} {h : ℕ}

/-- The eigenvalue of `Aε` on the column `k` of the eigenbasis: `ζ ^ ex s` if the label of `k` is
`some s`, and `0` if the label of `k` is `none`. -/
def eig (ζ : K) (ex : Fin h → ℕ) (lab : κ → Option (Fin h)) (k : κ) : K :=
  (lab k).elim 0 fun s ↦ ζ ^ ex s

/-- The eigenvalue of `Aε` on a column with the label `some s` is `ζ ^ ex s`. -/
theorem eig_some (ζ : K) (ex : Fin h → ℕ) {lab : κ → Option (Fin h)} {k : κ} {s : Fin h}
    (hk : lab k = some s) : eig ζ ex lab k = ζ ^ ex s := by
  rw [eig, hk, Option.elim_some]

/-- The eigenvalue of `Aε` on a column with the label `none` is `0`. -/
theorem eig_none (ζ : K) (ex : Fin h → ℕ) {lab : κ → Option (Fin h)} {k : κ}
    (hk : lab k = none) : eig ζ ex lab k = 0 := by
  rw [eig, hk, Option.elim_none]

/-- The Fourier sum `(q - 1)⁻¹ ∑ j < q - 1, ζ⁻¹ ^ (ex s * (j + 1)) * ε ^ (j + 1)` at the
eigenvalue `ε` of the column `k` is `1` if the label of `k` is `some s`, and `0` otherwise. -/
theorem fourier_sum_eig {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq0 : ((q - 1 : ℕ) : K) ≠ 0) (ex : Fin h → ℕ)
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') (lab : κ → Option (Fin h)) (s : Fin h)
    (k : κ) :
    (((q - 1 : ℕ) : K))⁻¹ * ∑ j ∈ Finset.range (q - 1),
      ζ⁻¹ ^ (ex s * (j + 1)) * eig ζ ex lab k ^ (j + 1) = if lab k = some s then 1 else 0 := by
  have hζ0 : ζ ≠ 0 := ne_zero_of_pow_pred_eq_one hq hζ
  cases hk : lab k with
  | none =>
    rw [eig_none ζ ex hk, ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
      Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (Nat.succ_ne_zero j), mul_zero], mul_zero]
  | some s' =>
    have h1 : ∀ j, ζ⁻¹ ^ (ex s * (j + 1)) * (ζ ^ ex s') ^ (j + 1) =
        (ζ⁻¹ ^ ex s * ζ ^ ex s') ^ (j + 1) := fun j ↦ by rw [pow_mul, mul_pow]
    rw [eig_some ζ ex hk, Finset.sum_congr rfl fun j _ ↦ h1 j]
    by_cases hs : s' = s
    · subst hs
      rw [ite_eq_left_of_eq_true _ _ (eq_self _), inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hq0
    · have h2 : (ζ⁻¹ ^ ex s * ζ ^ ex s') ^ (q - 1) = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (ex s), mul_comm (ex s'), pow_mul, pow_mul,
          inv_pow, hζ, inv_one, one_pow, one_pow, one_mul]
      have h3 : ζ⁻¹ ^ ex s * ζ ^ ex s' ≠ 1 := by
        rw [inv_pow, Ne, inv_mul_eq_one₀ (pow_ne_zero _ hζ0)]
        exact hdist s s' (Ne.symm hs)
      rw [Tate.ParamsJacobian.sum_pow_succ_eq_zero h2 h3, mul_zero,
        ite_eq_right_of_eq_false _ _ (eq_false fun h4 ↦ hs (Option.some.inj h4))]

/-- The power `q - 1` of the eigenvalue of `Aε` on the column `k` is `1` if the label of `k` is
`some s` for some `s`, and `0` if it is `none`. -/
theorem eig_pow_pred {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1) (ex : Fin h → ℕ)
    (lab : κ → Option (Fin h)) (k : κ) :
    eig ζ ex lab k ^ (q - 1) = if lab k = none then 0 else 1 := by
  cases hk : lab k with
  | none => rw [eig_none ζ ex hk, ite_eq_left_of_eq_true _ _ (eq_self _), zero_pow (by omega)]
  | some s =>
    rw [eig_some ζ ex hk, ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ← pow_mul,
      mul_comm, pow_mul, hζ, one_pow]

end Eig

/-! ### The facts (C3), (C4), (C5) -/

section Facts

variable {K : Type*} [NormedField K] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {h : ℕ}

/-- The Fourier projector `F s` acts on the eigenbasis as the projector onto the columns with
the label `some s`: `F s * V = V * diagonal (1 on the label some s, 0 elsewhere)`. -/
theorem proj_mul_basis {Aε : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K}
    {lab : κ → Option (Fin h)} (hε : Aε * V = V * diagonal (eig ζ ex lab)) (s : Fin h) :
    proj Aε ζ q (ex s) * V = V * diagonal (fun k ↦ if lab k = some s then (1 : K) else 0) := by
  have h1 : proj Aε ζ q (ex s) * V = V * diagonal (fun k ↦ (((q - 1 : ℕ) : K))⁻¹ *
      ∑ j ∈ Finset.range (q - 1), ζ⁻¹ ^ (ex s * (j + 1)) * eig ζ ex lab k ^ (j + 1)) := by
    unfold proj
    rw [Matrix.smul_mul, Matrix.sum_mul]
    ext i k
    rw [Matrix.smul_apply, Matrix.sum_apply, mul_diagonal, smul_eq_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, pow_mul_basis hε, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
    ring
  rw [h1]
  exact congrArg (fun d ↦ V * diagonal d)
    (funext fun k ↦ fourier_sum_eig hq hζ hq0 ex hdist lab s k)

/-- The Fourier projector `F s` is the projector onto the span of the columns of the eigenbasis
with the label `some s`: `F s = V * diagonal (1 on the label some s, 0 elsewhere) * W`. -/
theorem proj_eq {Aε : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) {lab : κ → Option (Fin h)}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) (s : Fin h) :
    proj Aε ζ q (ex s) = V * diagonal (fun k ↦ if lab k = some s then (1 : K) else 0) * W := by
  rw [← proj_mul_basis hq hζ hq0 hdist hε s, Matrix.mul_assoc, hVW, Matrix.mul_one]

/-- (C4) The Fourier projectors `F s` add up to `Aε ^ (q - 1)`. -/
theorem sum_proj_eq {Aε : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) {lab : κ → Option (Fin h)}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) :
    ∑ s, proj Aε ζ q (ex s) = Aε ^ (q - 1) := by
  refine eq_of_mul_basis_eq hVW ?_
  rw [Matrix.sum_mul, Finset.sum_congr rfl fun s _ ↦ proj_mul_basis hq hζ hq0 hdist hε s,
    pow_mul_basis hε, ← Matrix.mul_sum]
  congr 1
  ext i k
  rw [Matrix.sum_apply, diagonal_apply]
  simp only [diagonal_apply]
  split_ifs with hik
  · subst hik
    rw [eig_pow_pred hq hζ]
    cases hk : lab i with
    | none => simp
    | some s' => simp
  · simp

/-- (C3) The trace of the Fourier projector `F s` is the number of columns of the eigenbasis
with the label `some s`. -/
theorem trace_proj_eq {Aε : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) (s : Fin h) :
    Matrix.trace (proj Aε ζ q (ex s)) =
      ((Finset.univ.filter fun k ↦ lab k = some s).card : K) := by
  rw [proj_eq hq hζ hq0 hdist hVW hε s, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWV,
    Matrix.one_mul, Matrix.trace_diagonal, Finset.sum_boole]

/-- (C5) If every column of the eigenbasis with the label `some s` occurs among the `t a`, the
polynomial `∏ a, (X - θ (t a))` evaluated at `Aπ` kills the Fourier projector `F s`. -/
theorem aeval_mul_proj_eq_zero {Aε Aπ : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q)
    (hζ : ζ ^ (q - 1) = 1) (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) (hπ : Aπ * V = V * diagonal θ) (s : Fin h)
    {α : Type*} [Fintype α] (t : α → κ) (ht : ∀ k, lab k = some s → ∃ a, t a = k) :
    aeval Aπ (∏ a, (X - C (θ (t a)))) * proj Aε ζ q (ex s) = 0 := by
  refine eq_of_mul_basis_eq hVW ?_
  rw [Matrix.zero_mul, Matrix.mul_assoc, proj_mul_basis hq hζ hq0 hdist hε s, ← Matrix.mul_assoc,
    aeval_mul_basis hπ, Matrix.mul_assoc, diagonal_mul_diagonal]
  have h1 : (fun k ↦ (∏ a, (X - C (θ (t a)))).eval (θ k) *
      (if lab k = some s then (1 : K) else 0)) = fun _ ↦ 0 := by
    funext k
    split_ifs with hk
    · obtain ⟨a, ha⟩ := ht k hk
      rw [mul_one, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [eval_sub, eval_X, eval_C, ha, sub_self]
    · rw [mul_zero]
  rw [h1, diagonal_zero, Matrix.mul_zero]

/-- The fact (C5) in the form used downstream: if `d s` columns of the eigenbasis have the label
`some s` and the eigenvalues `θ k` of `Aπ` on the columns with a label `some _` all have the norm
`r`, there are `θ' j`, `j < d s`, of norm `r` such that `∏ j, (Aπ - θ' j)` kills `F s`. -/
theorem exists_theta {Aε Aπ : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q)
    (hζ : ζ ^ (q - 1) = 1) (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) (hπ : Aπ * V = V * diagonal θ) {d : Fin h → ℕ}
    (hd : ∀ s, (Finset.univ.filter fun k ↦ lab k = some s).card = d s) {r : ℝ}
    (hr : ∀ k, lab k ≠ none → ‖θ k‖ = r) (s : Fin h) :
    ∃ θ' : Fin (d s) → K, (∀ j, ‖θ' j‖ = r) ∧
      aeval Aπ (∏ j, (X - C (θ' j))) * proj Aε ζ q (ex s) = 0 := by
  have hcard : Fintype.card {k // lab k = some s} = d s := by
    rw [Fintype.card_subtype, hd s]
  let e : {k // lab k = some s} ≃ Fin (d s) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j ↦ θ (e.symm j).1, fun j ↦ hr _ ?_, ?_⟩
  · rw [(e.symm j).2]
    exact Option.some_ne_none s
  · exact aeval_mul_proj_eq_zero hq hζ hq0 hdist hVW hε hπ s (fun j ↦ (e.symm j).1)
      fun k hk ↦ ⟨e ⟨k, hk⟩, by rw [Equiv.symm_apply_apply]⟩

/-- The fact (C3) in the form used downstream: if `d s` columns of the eigenbasis have the label
`some s`, the trace of the Fourier projector `F s` is `d s`. -/
theorem trace_proj_eq_of_card {Aε : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q)
    (hζ : ζ ^ (q - 1) = 1) (hq0 : ((q - 1 : ℕ) : K) ≠ 0) {ex : Fin h → ℕ}
    (hdist : ∀ s s', s ≠ s' → ζ ^ ex s ≠ ζ ^ ex s') {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) {d : Fin h → ℕ}
    (hd : ∀ s, (Finset.univ.filter fun k ↦ lab k = some s).card = d s) (s : Fin h) :
    Matrix.trace (proj Aε ζ q (ex s)) = (d s : K) := by
  rw [trace_proj_eq hq hζ hq0 hdist hVW hWV hε s, hd s]

/-- A matrix `Aε` with an eigenbasis whose eigenvalues are `0` or powers of `ζ`, where
`ζ ^ (q - 1) = 1`, satisfies `Aε ^ q = Aε`. -/
theorem pow_eq_of_eigenbasis {Aε : Matrix ι ι K} {ζ : K} {q : ℕ} (hq : 2 ≤ q)
    (hζ : ζ ^ (q - 1) = 1) {ex : Fin h → ℕ} {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) {lab : κ → Option (Fin h)}
    (hε : Aε * V = V * diagonal (eig ζ ex lab)) : Aε ^ q = Aε := by
  refine eq_of_mul_basis_eq hVW ?_
  rw [pow_mul_basis hε, hε]
  congr 2
  funext k
  obtain ⟨N, rfl⟩ : ∃ N, q = N + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hζ
  have h1 := eig_pow_pred (κ := κ) (Nat.le_refl 2 |>.trans hq) hζ ex lab k
  rw [Nat.add_sub_cancel] at h1
  rw [pow_succ, h1]
  cases hk : lab k with
  | none => rw [ite_eq_left_of_eq_true _ _ (eq_self _), zero_mul, eig_none ζ ex hk]
  | some s => rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), one_mul]

/-- Two matrices with a simultaneous eigenbasis commute. -/
theorem commute_of_eigenbasis {Aε Aπ : Matrix ι ι K} {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) {ε θ : κ → K} (hε : Aε * V = V * diagonal ε)
    (hπ : Aπ * V = V * diagonal θ) : Aε * Aπ = Aπ * Aε := by
  refine eq_of_mul_basis_eq hVW ?_
  have h1 : (fun k ↦ ε k * θ k) = fun k ↦ θ k * ε k := funext fun k ↦ mul_comm _ _
  rw [Matrix.mul_assoc, hπ, ← Matrix.mul_assoc, hε, Matrix.mul_assoc, diagonal_mul_diagonal,
    Matrix.mul_assoc Aπ, hε, ← Matrix.mul_assoc, hπ, Matrix.mul_assoc, diagonal_mul_diagonal, h1]

end Facts

end Tate.EigenbasisFacts
