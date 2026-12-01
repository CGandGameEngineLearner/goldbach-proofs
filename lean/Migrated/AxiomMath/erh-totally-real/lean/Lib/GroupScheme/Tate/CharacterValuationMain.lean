import Lib.GroupScheme.Tate.CharacterEigenvector
import Lib.GroupScheme.Tate.CyclicBasis
import Lib.GroupScheme.Tate.ParamsJacobian
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Mathlib

/-!
# The logarithmic differential of the character on a tangent eigenvector: the assembly

This file proves equation (5) of `h1-full-proof-audit.md` §3 with no chosen parameters and no
chosen basis: the theorem `norm_dlog_character_eigenvector`. For an integral character `χ` and a
common tangent eigenvector `v` of the uniformiser `π` (eigenvalue of the norm of `π0`) and of the
limit endomorphism `ε` (eigenvalue `ζ ^ p ^ s`) in an occupied row `s`,
`‖⟨dχ, v⟩‖ = ‖⟨d h_s, v⟩‖ · p ^ (-(1 / (p - 1) - ρ_s))`.

`K` is a complete field of characteristic zero with an ultrametric norm; "integral" means "of
norm `≤ 1`". Write `Aε = jac Sε`, `Aπ = jac Sπ` for the Jacobians, `q = p ^ h`, and `F s` for the
Fourier projector `CyclicBasis.proj Aε ζ q (p ^ s)` of `Aε` for the eigenvalue `ζ ^ p ^ s`.

## What the theorem consumes

(I) Series identities on the chart (coordinates `ι`):
* `‖p‖ = p⁻¹`, `ϖ ^ (p - 1) = -p`, `‖π0‖ = p ^ (-1 / ram)`, `0 < h`, `0 < ram`;
* three integral families `Sε`, `Sπ`, `Sp` with zero constant terms, which commute pairwise,
  with `Sε^{∘ p^h} = Sε` and the linear part of `Sp` equal to `p`;
* a primitive root of unity `ζ` of order `p ^ h - 1`;
* integral series `hgen s`, `s < h`, with zero constant terms (the generators);
* an integral series `χ` with constant term `1` and `χ ∘ Sp = χ ^ p` (the character).

(II) Four facts about the cotangent lattice:
* (C4) `∑ s, F s = Aε ^ (q - 1)`: the only eigenvalues of `ε` on the cotangent space are `0`
  and the `ζ ^ p ^ s`;
* (C3) the trace of `F s` is `d s`: the `s`-part has rank `d s`;
* (C1) every integral row vector in the image of `F s` is an integral multiple of
  `grad (hgen s) ᵥ* F s` plus an integral row vector in the image of `F s` times `Aπ`: the
  differential of the generator generates the `s`-part of the cotangent lattice modulo `π`;
* (C5) a product of `d s` factors `Aπ - θ k` with `‖θ k‖ = ‖π0‖` kills `F s`: the eigenvalues
  of `π` on the `s`-part have the norm of `π0`.

(III) The evaluations at the torsion point `ξ`:
* `‖ξ z‖ < 1`, `Sπ` vanishes at `ξ`, `Sε^{∘(q-1)}` fixes `ξ`;
* the series `hgen s ∘ Sε^{∘k}` take the values `ζ ^ (p ^ s · k) · xs s` at `ξ`, with
  `‖xs s‖ = p ^ (-ρ_s)`, in the occupied rows;
* the value of `χ` at `ξ` is a non-trivial `p`-th root of unity.

The fact (C2) of the cyclic basis (`Aπ ^ N * Aε ^ (q - 1)` is `p` times an integral matrix) is
not assumed: it is derived from (C4) and (C5) in `exists_pow_mul_sum_eq`.

## Main results

* `exists_aeval_prod_eq`, `exists_pow_mul_eq_smul`, `exists_pow_mul_eq_natCast_smul`,
  `exists_pow_mul_sum_eq`: (C2) from (C5).
* `grad_fourier`, `cyclicRows_eq`: the gradients of the marked parameters are the rows
  `(grad (hgen s) ᵥ* F s) ᵥ* Aπ ^ i`.
* `norm_dlog_character_eigenvector`: equation (5).
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.MarkedCharacterValuation Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter constantCoeff_iter norm_coeff_iter_le)

namespace Tate.CharacterValuationMain

/-! ### Integral matrices -/

section Integral

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {l m : Type*}

/-- The difference of two matrices with entries of norm `≤ 1` has entries of norm `≤ 1`. -/
theorem norm_sub_apply_le_one (A B : Matrix l m K) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (i : l) (j : m) : ‖(A - B) i j‖ ≤ 1 := by
  rw [Matrix.sub_apply]
  exact Tate.LimitEndomorphism.norm_sub_le_of_le (hA i j) (hB i j)

omit [IsUltrametricDist K] in
/-- A multiple, by a scalar of norm `≤ 1`, of a matrix with entries of norm `≤ 1` has entries of
norm `≤ 1`. -/
theorem norm_smul_apply_le_one (c : K) (hc : ‖c‖ ≤ 1) (A : Matrix l m K)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (i : l) (j : m) : ‖(c • A) i j‖ ≤ 1 := by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact (mul_le_mul hc (hA i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

end Integral

/-! ### (C2) from (C5) -/

section Nilpotent

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A product of `n` factors `X - θ k` with `‖θ k‖ = ‖c‖ ≤ 1`, `c ≠ 0`, evaluated at an integral
matrix `A`, is `A ^ n` plus `c` times an integral matrix. -/
theorem exists_aeval_prod_eq (A : Matrix ι ι K) (hA : ∀ i j, ‖A i j‖ ≤ 1) {α : Type*}
    (θ : α → K) (c : K) (hc0 : c ≠ 0) (hc1 : ‖c‖ ≤ 1) (hθ : ∀ k, ‖θ k‖ = ‖c‖) (S : Finset α) :
    ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      Polynomial.aeval A (∏ k ∈ S, (Polynomial.X - Polynomial.C (θ k))) =
        A ^ S.card + c • B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun i j ↦ ?_, ?_⟩
    · rw [Matrix.zero_apply, norm_zero]
      exact zero_le_one
    · rw [Finset.prod_empty, map_one, Finset.card_empty, pow_zero, smul_zero, add_zero]
  | insert a S ha ih =>
    obtain ⟨B, hB, hBe⟩ := ih
    have hθc : c * (θ a / c) = θ a := mul_div_cancel₀ _ hc0
    have hθc1 : ‖θ a / c‖ ≤ 1 := by
      rw [norm_div, hθ a, div_self (norm_ne_zero_iff.mpr hc0)]
    have hθ1 : ‖θ a‖ ≤ 1 := (hθ a).le.trans hc1
    refine ⟨A * B - (θ a / c) • A ^ S.card - θ a • B, ?_, ?_⟩
    · exact norm_sub_apply_le_one _ _
        (norm_sub_apply_le_one _ _ (CyclicBasis.norm_mul_apply_le_one A B hA hB)
          (norm_smul_apply_le_one _ hθc1 _ (CyclicBasis.norm_pow_apply_le_one A hA _)))
        (norm_smul_apply_le_one _ hθ1 _ hB)
    · rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, map_mul, hBe, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, pow_succ']
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_sub, smul_smul, hθc]
      module

/-- If a product of `n` factors `A - θ k` with `‖θ k‖ = ‖c‖ ≤ 1`, `c ≠ 0`, kills the matrix
`F`, where `A` and `F` are integral, then `A ^ n * F` is `c` times an integral matrix. -/
theorem exists_pow_mul_eq_smul (A F : Matrix ι ι K) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hF : ∀ i j, ‖F i j‖ ≤ 1) (n : ℕ) (θ : Fin n → K) (c : K) (hc0 : c ≠ 0) (hc1 : ‖c‖ ≤ 1)
    (hθ : ∀ k, ‖θ k‖ = ‖c‖)
    (hann : Polynomial.aeval A (∏ k, (Polynomial.X - Polynomial.C (θ k))) * F = 0) :
    ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧ A ^ n * F = c • B := by
  obtain ⟨B, hB, hBe⟩ := exists_aeval_prod_eq A hA θ c hc0 hc1 hθ Finset.univ
  rw [hBe, Finset.card_univ, Fintype.card_fin, Matrix.add_mul, Matrix.smul_mul] at hann
  refine ⟨-(B * F), fun i j ↦ ?_, ?_⟩
  · rw [Matrix.neg_apply, norm_neg]
    exact CyclicBasis.norm_mul_apply_le_one B F hB hF i j
  · rw [smul_neg]
    exact eq_neg_of_add_eq_zero_left hann

omit [IsUltrametricDist K] in
/-- The positive powers of an idempotent matrix are the matrix. -/
theorem pow_succ_of_idempotent (F : Matrix ι ι K) (hFF : F * F = F) (k : ℕ) :
    F ^ (k + 1) = F := by
  induction k with
  | zero => rw [zero_add, pow_one]
  | succ k ih => rw [pow_succ, ih, hFF]

/-- Let `F` be an integral idempotent matrix which commutes with the integral matrix `A`, killed
by a product of `n` factors `A - θ k` with `‖θ k‖ = ‖c‖`, where `‖c‖ ^ ram = ‖p‖ < 1` and
`0 < ram`. Then `A ^ N * F` is `p` times an integral matrix for every `N ≥ n * ram`. -/
theorem exists_pow_mul_eq_natCast_smul (A F : Matrix ι ι K) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hF : ∀ i j, ‖F i j‖ ≤ 1) (hcomm : Commute A F) (hFF : F * F = F) (n : ℕ) (θ : Fin n → K)
    (c : K) (hc0 : c ≠ 0) (p ram : ℕ) (hram : 0 < ram) (hcp : ‖c‖ ^ ram = ‖(p : K)‖)
    (hp : ‖(p : K)‖ < 1) (hθ : ∀ k, ‖θ k‖ = ‖c‖)
    (hann : Polynomial.aeval A (∏ k, (Polynomial.X - Polynomial.C (θ k))) * F = 0) (N : ℕ)
    (hN : n * ram ≤ N) :
    ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧ A ^ N * F = (p : K) • B := by
  have hc1 : ‖c‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg c) hram.ne').mp (hcp.le.trans hp.le)
  have hp0 : (p : K) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcp
    exact hc0 (norm_eq_zero.mp ((pow_eq_zero_iff hram.ne').mp hcp))
  obtain ⟨B, hB, hBe⟩ := exists_pow_mul_eq_smul A F hA hF n θ c hc0 hc1 hθ hann
  obtain ⟨k, rfl⟩ : ∃ k, ram = k + 1 := ⟨ram - 1, by omega⟩
  have h1 : A ^ (n * (k + 1)) * F = c ^ (k + 1) • B ^ (k + 1) :=
    calc A ^ (n * (k + 1)) * F = (A ^ n) ^ (k + 1) * F ^ (k + 1) := by
          rw [pow_mul, pow_succ_of_idempotent F hFF k]
      _ = (A ^ n * F) ^ (k + 1) := ((hcomm.pow_left n).mul_pow (k + 1)).symm
      _ = (c • B) ^ (k + 1) := by rw [hBe]
      _ = c ^ (k + 1) • B ^ (k + 1) := smul_pow c B (k + 1)
  have hcu : c ^ (k + 1) = (p : K) * (c ^ (k + 1) / (p : K)) := (mul_div_cancel₀ _ hp0).symm
  have hu : ‖c ^ (k + 1) / (p : K)‖ ≤ 1 := by
    rw [norm_div, norm_pow, hcp, div_self (norm_ne_zero_iff.mpr hp0)]
  refine ⟨A ^ (N - n * (k + 1)) * ((c ^ (k + 1) / (p : K)) • B ^ (k + 1)), ?_, ?_⟩
  · exact CyclicBasis.norm_mul_apply_le_one _ _ (CyclicBasis.norm_pow_apply_le_one A hA _)
      (norm_smul_apply_le_one _ hu _ (CyclicBasis.norm_pow_apply_le_one B hB _))
  · have h2 : A ^ N * F = A ^ (N - n * (k + 1)) * (A ^ (n * (k + 1)) * F) := by
      rw [← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hN]
    rw [h2, h1, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← hcu]

/-- **(C2) from (C5).** Let `F s`, `s < h`, be integral idempotent matrices which commute with
the integral matrix `A`, each `F s` killed by a product of `d s` factors `A - θ k` with
`‖θ k‖ = ‖c‖`, where `‖c‖ ^ ram = ‖p‖ < 1` and `0 < ram`. Then
`A ^ (ram * ∑ s, d s) * ∑ s, F s` is `p` times an integral matrix. -/
theorem exists_pow_mul_sum_eq (A : Matrix ι ι K) (hA : ∀ i j, ‖A i j‖ ≤ 1) {h : ℕ}
    (F : Fin h → Matrix ι ι K) (hF : ∀ s i j, ‖F s i j‖ ≤ 1) (hcomm : ∀ s, Commute A (F s))
    (hFF : ∀ s, F s * F s = F s) (d : ℕ → ℕ) (c : K) (hc0 : c ≠ 0) (p ram : ℕ)
    (hram : 0 < ram) (hcp : ‖c‖ ^ ram = ‖(p : K)‖) (hp : ‖(p : K)‖ < 1)
    (hann : ∀ s : Fin h, ∃ θ : Fin (d s) → K, (∀ k, ‖θ k‖ = ‖c‖) ∧
      Polynomial.aeval A (∏ k, (Polynomial.X - Polynomial.C (θ k))) * F s = 0) :
    ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      A ^ (ram * ∑ s : Fin h, d s) * ∑ s, F s = (p : K) • B := by
  have key : ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      A ^ (ram * ∑ s : Fin h, d s) * F s = (p : K) • B := by
    intro s
    obtain ⟨θ, hθ, hz⟩ := hann s
    refine exists_pow_mul_eq_natCast_smul A (F s) hA (hF s) (hcomm s) (hFF s) (d s) θ c hc0 p
      ram hram hcp hp hθ hz _ ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left ram
      (Finset.single_le_sum (f := fun s : Fin h ↦ d s) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ s))
  choose B hB hBe using key
  refine ⟨∑ s, B s, fun i j ↦ ?_, ?_⟩
  · rw [Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ ↦ hB s i j
  · rw [Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ hBe s

end Nilpotent

/-! ### The two matrices of cyclic rows -/

section Rows

variable {K : Type*} [NormedField K] {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℕ}
  {d : ℕ → ℕ}

/-- The gradient of the Fourier projection of a series `g` with zero constant term is the
gradient of `g` times the Fourier projector of the Jacobian of `Sε`. -/
theorem grad_fourier {Sε : ι → MvPowerSeries ι K} (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (ζ : K) (q j : ℕ) {g : MvPowerSeries ι K} (hg0 : constantCoeff g = 0) :
    grad (MarkedParameters.fourier Sε ζ q j g) = grad g ᵥ* CyclicBasis.proj (jac Sε) ζ q j := by
  funext z
  have hk : ∀ k, coeff (Finsupp.single z 1) (g.subst (iter Sε (k + 1))) =
      ∑ w, grad g w * (jac Sε ^ (k + 1)) w z := fun k ↦ by
    rw [← jac_iter hSε0]
    exact congrFun (grad_subst hg0 (constantCoeff_iter hSε0 (k + 1))) z
  unfold MarkedParameters.fourier CyclicBasis.proj
  simp only [grad_apply, coeff_C_mul, map_sum, hk, Matrix.vecMul, dotProduct, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The matrix of the gradients of the marked parameters `fourier(h_s) ∘ Sπ^{∘i}` is the matrix
with the rows `(grad h_s ᵥ* F s) ᵥ* (jac Sπ) ^ i`, where `F s` is the Fourier projector of the
Jacobian of `Sε` for the exponent `p ^ s`. -/
theorem cyclicRows_eq {Sε Sπ : ι → MvPowerSeries ι K} (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (ζ : K) (p : ℕ) {hgen : Fin h → MvPowerSeries ι K}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0) :
    CharacterEigenvector.cyclicRows (d := d) Sε Sπ ζ p hgen =
      CyclicBasis.cyclicRows (jac Sπ) h d
        (fun s ↦ grad (hgen s) ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) := by
  ext x z
  have h1 := congrFun (grad_subst
    (constantCoeff_fourier hSε0 ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen0 x.1))
    (constantCoeff_iter hSπ0 (x.2 : ℕ))) z
  rw [jac_iter hSπ0, grad_fourier hSε0 ζ _ _ (hgen0 x.1)] at h1
  exact h1

end Rows

/-! ### The main theorem -/

section Main

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {p ram : ℕ}
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]

/-- **Equation (5) of `h1-full-proof-audit.md` §3, with no chosen parameters and no chosen
basis.** Let `Sε`, `Sπ`, `Sp` be commuting integral families without constant terms on a chart
with the coordinates `ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is `p`), `ζ` a primitive
root of unity of order `p ^ h - 1`, and `hgen s` integral series without constant terms. Let
`F s` be the Fourier projector of the Jacobian of `Sε` for the exponent `p ^ s`, and suppose:
(C4) the sum of the `F s` is `(jac Sε) ^ (p ^ h - 1)`; (C3) the trace of `F s` is `d s`;
(C1) every integral row vector in the image of `F s` is an integral multiple of
`grad (hgen s) ᵥ* F s` plus an integral row vector in the image of `F s` times `jac Sπ`;
(C5) a product of `d s` factors `jac Sπ - θ k` with `‖θ k‖ = ‖π0‖` kills `F s`.
Let `ξ` be a point killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at which the eigen-series of the
generators have the values `ζ ^ (p ^ s k) · xs s` with `‖xs s‖ = p ^ (-ρ s)`, and let `χ` be an
integral series with constant term `1`, `χ ∘ Sp = χ ^ p`, whose value at `ξ` is a non-trivial
`p`-th root of unity. Let `s` be an occupied row and `v` a tangent vector which is an
eigenvector of the Jacobian of `Sπ` for an eigenvalue `θ` with `‖θ‖ = ‖π0‖` and of the Jacobian
of `Sε` for the eigenvalue `ζ ^ p ^ s`. Then the pairing of the linear coefficients of `χ` with
`v` has the norm of the pairing of the linear coefficients of `hgen s` with `v`, times
`p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_dlog_character_eigenvector (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    [Fintype ι] [DecidableEq ι]
    -- (a) the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (b) the root of unity
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (c) the generators
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    -- (C4) the eigenvalues of the limit endomorphism on the cotangent space
    (hsum : ∑ s : Fin h, CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) =
      jac Sε ^ (p ^ h - 1))
    -- (C3) the ranks of the parts
    (htr : ∀ s : Fin h,
      Matrix.trace (CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) = (d s : K))
    -- (C1) the generators generate the parts of the cotangent lattice modulo the uniformiser
    (hgenF : ∀ (s : Fin h) (ℓ : ι → K), (∀ z, ‖ℓ z‖ ≤ 1) →
      ℓ ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = ℓ →
      ∃ c : K, ‖c‖ ≤ 1 ∧ ∃ ℓ' : ι → K, (∀ z, ‖ℓ' z‖ ≤ 1) ∧
        ℓ' ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = ℓ' ∧
        ℓ = c • (grad (hgen s) ᵥ* CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ))) +
          ℓ' ᵥ* jac Sπ)
    -- (C5) the eigenvalues of the uniformiser on the parts
    (hann : ∀ s : Fin h, ∃ θ : Fin (d s) → K, (∀ k, ‖θ k‖ = ‖π0‖) ∧
      Polynomial.aeval (jac Sπ) (∏ k, (Polynomial.X - Polynomial.C (θ k))) *
        CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)) = 0)
    -- (f) the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (g) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    {xs : Fin h → K}
    (hxs : ∀ s : Fin h, 0 < d s → ‖xs s‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hgenξ : ∀ s : Fin h, 0 < d s → ∀ k,
      eval ξ ((hgen s).subst (iter Sε k)) = ζ ^ (p ^ (s : ℕ) * k) * xs s)
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp)
    -- (h) the tangent eigenvector
    (s : Fin h) (hd : 0 < d s) (v : ι → K) (θ : K) (hπv : jac Sπ *ᵥ v = θ • v)
    (hθ : ‖θ‖ = ‖π0‖) (hεv : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v) :
    ‖∑ z, coeff (Finsupp.single z 1) χ * v z‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * v z‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hpos : 1 ≤ p ^ h := by omega
  have hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := norm_natCast_pow_sub_one (by omega) hh hpK1
  have hqK0 : ((p ^ h - 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hqK
    exact zero_ne_one hqK
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  -- the Jacobians
  have hAε : ∀ i j, ‖jac Sε i j‖ ≤ 1 := fun i j ↦ hSε i _
  have hAπ : ∀ i j, ‖jac Sπ i j‖ ≤ 1 := fun i j ↦ hSπ i _
  have hAεq : jac Sε ^ (p ^ h) = jac Sε := by rw [← jac_iter hSε0, hεq]
  have hcomm : jac Sε * jac Sπ = jac Sπ * jac Sε := by
    rw [← jac_subst hSε0 hSπ0, ← jac_subst hSπ0 hSε0]
    exact congrArg jac (funext fun i ↦ (hπε i).symm)
  have hcomm' : Commute (jac Sπ) (jac Sε) := hcomm.symm
  have hdist : ∀ s s' : Fin h, s ≠ s' → ζ ^ p ^ (s : ℕ) ≠ ζ ^ p ^ (s' : ℕ) := by
    intro s s' hne h1
    have hdvd := dvd_of_pow_eq hζ hζ0 h1
    push_cast [Nat.cast_sub hpos] at hdvd
    exact hne (Fin.ext (eq_of_dvd_pow_sub_pow hp2 s'.2 s.2 hdvd)).symm
  -- the uniformiser
  have hπ00 : π0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hπ
    exact (Real.rpow_pos_of_pos hp0 _).ne hπ
  have hram0 : (ram : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hram.ne'
  have hcp : ‖π0‖ ^ ram = ‖(p : K)‖ := by
    rw [hπ, hpK, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, neg_mul, one_div,
      inv_mul_cancel₀ hram0, Real.rpow_neg_one]
  -- (C2)
  have hnil : ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      jac Sπ ^ (ram * ∑ s : Fin h, d s) * jac Sε ^ (p ^ h - 1) = (p : K) • B := by
    rw [← hsum]
    exact exists_pow_mul_sum_eq (jac Sπ) hAπ
      (fun s : Fin h ↦ CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ (s : ℕ)))
      (fun s ↦ CyclicBasis.norm_proj_apply_le (jac Sε) hAε ζ (p ^ h) hq2 hζ.pow_eq_one hqK _)
      (fun s ↦ CyclicBasis.commute_proj (jac Sε) ζ (p ^ h) _ (jac Sπ) hcomm')
      (fun s ↦ CyclicBasis.proj_mul_proj_self (jac Sε) ζ (p ^ h) hq2 hAεq hζ.pow_eq_one hqK0 _)
      d π0 hπ00 p ram hram hcp hpK1 hann
  -- the cyclic basis
  obtain ⟨Vw, hVw, hUV, hVU⟩ := CyclicBasis.exists_dual_cyclic_basis (jac Sε) (jac Sπ) hAε hAπ
    hcomm (p ^ h) hq2 hAεq ζ hζ.pow_eq_one hqK h (fun s ↦ p ^ (s : ℕ)) hdist p hpK1
    (ram * ∑ s : Fin h, d s) d (fun s ↦ grad (hgen s)) (fun s z ↦ hgen1 s _) hsum htr hgenF hnil
  have hrows := cyclicRows_eq (d := d) hSε0 hSπ0 ζ p hgen0
  have hlast := fun (x y : Coord h d) (hx : (x.2 : ℕ) + 1 = d x.1) (hy : (y.1 : ℕ) = x.1) ↦
    CyclicBasis.norm_last_row (jac Sε) (jac Sπ) hcomm ζ (p ^ h) h (fun s ↦ p ^ (s : ℕ)) d
      (fun s ↦ grad (hgen s)) Vw hUV x.1 ‖π0‖ (hann x.1) x y rfl hx hy
  refine CharacterEigenvector.norm_jac_character_eigenvector hh hram hpK hϖ hπ hSε hSε0 hSπ hSπ0
    hSp hSp0 hεq hπε hpε hpπ hSplin hζ hgen1 hgen0 (Vw := Vw) hVw ?_ ?_ ?_ ?_ hχ1 hχ0 hχp hξ hξπ
    hξε hxs hgenξ hζp1 hζpp hχξ s hd v θ hπv hθ hεv
  · rw [hrows]
    exact hUV
  · rw [hrows]
    exact hVU
  · intro x y hx hy
    rw [hrows]
    exact (hlast x y hx hy).1
  · intro x y hx hy hy0
    rw [hrows, hy0, Nat.sub_zero]
    exact (hlast x y hx hy).2 hy0

end Main

end Tate.CharacterValuationMain
