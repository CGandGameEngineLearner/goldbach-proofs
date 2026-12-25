module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory
variable {A : Type} [CommRing A]

def prodGt (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem coeffEqF_2 {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem degreeLtAdd {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem degreeLtE_3 {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem matrixEqProdGt (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    polyMulMatrix q e e' *ᵥ prodGt e f = prodGt e' (q * f) := by
  funext r
  conv_rhs => rw [← coeffEqF_2 hf]
  simp only [mulVec, dotProduct, polyMulMatrix, prodGt, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem natDegreeLeOne_2 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (rowPolynomial g i).natDegree ≤ 1 := natDegree_linear_le

theorem natDegreeLeN (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (rowPolynomial g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natDegreeLeOne_2 g i)

theorem matrixMatrixLtE (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := natDegreeLeN g 0 j
  have h₁ := natDegreeLeN g 1 (e - 1 - j)
  omega

theorem degreeEqProdGt {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = prodGt e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [prodGt, Fin.val_inj]

theorem fIdentity_4 {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : prodGt e f = prodGt e f') : f = f' := by
  rw [← coeffEqF_2 hf, ← coeffEqF_2 hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem rangeIdentity_11 (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem algebraMapInProof_2 (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem matrixMatrixEqAdd (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (rowPolynomial g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [rangeIdentity_11, rowPolynomial, coeff_X, coeff_C]
  ring

theorem matrixMatrixEqPow (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (rowPolynomial g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [rangeIdentity_11]
  | succ n ih => rw [pow_succ, algebraMapInProof_2 p (natDegreeLeN g i n) (natDegreeLeOne_2 g i), ih, matrixMatrixEqAdd, pow_succ]

theorem matrixMatrixIdentity {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (rowPolynomial g i).map φ = rowPolynomial (g.map φ) i := by
  simp [rowPolynomial]

theorem matrixIdentity_35 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (symPowMatrix g e).map φ = symPowMatrix (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, symPowMatrix, ← matrixMatrixIdentity, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem matrixIdentity_38 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : monomialRow p e * symPowMatrix γ e =
    monomialRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := algebraMapInProof_2 p (natDegreeLeN γ 0 j) (natDegreeLeN γ 1 (d - j))
  rw [matrixMatrixEqPow, matrixMatrixEqPow, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), rangeIdentity_11] at h
  exact h

theorem matrixEqProdGt_2 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    symPowMatrix g e *ᵥ y = prodGt e (∑ j, C (y j) * (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, symPowMatrix, prodGt, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrixMatrixIdentity_2 (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    rowPolynomial (g * γ) i = C (g i 0) * rowPolynomial γ 0 + C (g i 1) * rowPolynomial γ 1 := by
  simp only [rowPolynomial, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem matrixIdentity_16 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e := by
  ext i j
  have h := congrFun₂ (matrixIdentity_38 (g.map C) (rowPolynomial γ 0, rowPolynomial γ 1) e) () j
  simp only [← matrixIdentity_35, monomialRow, Matrix.mul_apply, Matrix.map_apply, ← matrixMatrixIdentity_2] at h
  rw [symPowMatrix, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem matrixEqOne_3 (e : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [symPowMatrix, rowPolynomial, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem matrixNeZero_2 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (symPowMatrix g e).det ≠ 0 := by
  have h := congrArg det (matrixIdentity_16 g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, matrixEqOne_3, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end ArithmeticProofFramework.BinaryForms.ValInjValAddNatTheory
