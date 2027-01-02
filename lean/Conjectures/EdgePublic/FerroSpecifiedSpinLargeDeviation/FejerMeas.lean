import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumEntropy
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SpinOps
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.TwistVar

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators Matrix ComplexOrder

noncomputable def rotToZ (a : Fin 3) : Mat2 :=
  fun b1 b2 =>
    if a = 2 then mat2One b1 b2
    else if a = 0 then ((Real.sqrt 2 : ℂ)⁻¹) * (if b1 = false ∧ b2 = false then -1 else 1)
    else ((Real.sqrt 2 : ℂ)⁻¹) *
      (if b1 = true then 1 else if b2 = true then Complex.I else -Complex.I)

lemma rotToZ_unitary (a : Fin 3) : mat2Mul (mat2Dag (rotToZ a)) (rotToZ a) = mat2One := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  fin_cases a <;> funext b1 b2 <;> cases b1 <;> cases b2 <;>
    simp [mat2Mul, mat2Dag, rotToZ, mat2One, Fintype.sum_bool, hconj] <;>
    (ring_nf; try simp only [hs2, Complex.I_sq]; norm_num)

lemma rotToZ_unitary_right (a : Fin 3) : mat2Mul (rotToZ a) (mat2Dag (rotToZ a)) = mat2One := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  fin_cases a <;> funext b1 b2 <;> cases b1 <;> cases b2 <;>
    simp [mat2Mul, mat2Dag, rotToZ, mat2One, Fintype.sum_bool, hconj] <;>
    (ring_nf; try simp only [hs2, Complex.I_sq]; norm_num)

lemma rotToZ_conj_pauli2 (a : Fin 3) :
    mat2Mul (mat2Mul (mat2Dag (rotToZ a)) (pauli2 a)) (rotToZ a) = pauli2 2 := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  fin_cases a <;> funext b1 b2 <;> cases b1 <;> cases b2 <;>
    simp [mat2Mul, mat2Dag, rotToZ, pauli2, mat2One, Fintype.sum_bool, hconj] <;>
    (ring_nf; try simp only [hs2, Complex.I_sq]; norm_num)

noncomputable def diagU (l : ℕ) (a : Fin 3) : Mat l :=
  siteProd l (fun _ => rotToZ a)

lemma diagU_unitary (l : ℕ) (a : Fin 3) : (diagU l a)ᴴ * diagU l a = 1 :=
  siteProd_unitary (fun _ => rotToZ_unitary a)

lemma diagU_unitary_right (l : ℕ) (a : Fin 3) : diagU l a * (diagU l a)ᴴ = 1 :=
  siteProd_unitary_right (fun _ => rotToZ_unitary_right a)

def sVal (b : Bool) : ℝ := if b then 1 else -1

lemma sVal_abs (b : Bool) : |sVal b| = 1 := by
  cases b <;> simp [sVal]

lemma pauli2_two_eq (b1 b2 : Bool) :
    pauli2 2 b1 b2 = if b1 = b2 then (sVal b1 : ℂ) else 0 := by
  cases b1 <;> cases b2 <;> simp [pauli2, sVal]

lemma sigma_two_eq_diag (l : ℕ) (x : X l) :
    sigma l x 2 = Matrix.diagonal (fun η : Cfg l => (sVal (η x) : ℂ)) := by
  ext η ζ
  unfold sigma siteOp
  rw [Matrix.diagonal_apply]
  by_cases h : η = ζ
  · subst h
    simp [pauli2_two_eq]
  · rw [if_neg h]
    by_cases hxy : ∀ y : X l, y ≠ x → η y = ζ y
    · rw [if_pos hxy]
      have hne : η x ≠ ζ x := by
        intro heq; apply h; funext y
        by_cases hy : y = x
        · subst hy; exact heq
        · exact hxy y hy
      simp [pauli2_two_eq, hne]
    · rw [if_neg hxy]

lemma diagU_conj_sigma (l : ℕ) (x : X l) (a : Fin 3) :
    (diagU l a)ᴴ * sigma l x a * diagU l a =
      Matrix.diagonal (fun η : Cfg l => (sVal (η x) : ℂ)) := by
  rw [← sigma_two_eq_diag l x]
  unfold diagU sigma
  rw [siteProd_conjTranspose]
  have h1 := siteProd_conj_siteOp (fun _ : X l => mat2Dag (rotToZ a))
    (fun _ => by rw [mat2Dag_dag]; exact rotToZ_unitary a) x (pauli2 a)
  rw [siteProd_conjTranspose] at h1
  simp only [mat2Dag_dag] at h1
  rw [h1, rotToZ_conj_pauli2]

noncomputable def mat2ExpPauli (a : Fin 3) (θ : ℝ) : Mat2 :=
  mat2Add (mat2Smul (Real.cos θ : ℂ) mat2One)
    (mat2Smul (Complex.I * (Real.sin θ : ℂ)) (pauli2 a))

lemma mat2ExpPauli_zero (a : Fin 3) : mat2ExpPauli a 0 = mat2One := by
  funext b1 b2; simp [mat2ExpPauli, mat2Add, mat2Smul]

lemma mat2ExpPauli_dag (a : Fin 3) (θ : ℝ) :
    mat2Dag (mat2ExpPauli a θ) = mat2ExpPauli a (-θ) := by
  funext b1 b2
  unfold mat2Dag mat2ExpPauli mat2Add mat2Smul
  have hpa := congr_fun (congr_fun (pauli2_dag a) b1) b2
  unfold mat2Dag at hpa
  have h1 : star (mat2One b2 b1) = mat2One b1 b2 := by cases b1 <;> cases b2 <;> simp [mat2One]
  rw [star_add, star_mul', star_mul', h1, hpa, Real.cos_neg, Real.sin_neg]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I, star_mul', Complex.ofReal_neg]
  ring

lemma pauli2_sq_eq_one (a : Fin 3) : mat2Mul (pauli2 a) (pauli2 a) = mat2One := by
  fin_cases a <;> funext b1 b2 <;> cases b1 <;> cases b2 <;>
    simp [mat2Mul, pauli2, mat2One, Fintype.sum_bool]

lemma mat2ExpPauli_mul (a : Fin 3) (θ1 θ2 : ℝ) :
    mat2Mul (mat2ExpPauli a θ1) (mat2ExpPauli a θ2) = mat2ExpPauli a (θ1 + θ2) := by
  have hsq := pauli2_sq_eq_one a
  funext b1 b2
  have hsq_b := congr_fun (congr_fun hsq b1) b2
  have hm1 := congr_fun (congr_fun (mat2Mul_one_left (pauli2 a)) b1) b2
  have hm2 := congr_fun (congr_fun (mat2Mul_one_right (pauli2 a)) b1) b2
  have hm3 := congr_fun (congr_fun (mat2Mul_one_left mat2One) b1) b2
  unfold mat2Mul at hsq_b hm1 hm2 hm3 ⊢
  unfold mat2ExpPauli mat2Add mat2Smul
  rw [Real.cos_add, Real.sin_add]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Fintype.sum_bool] at hsq_b hm1 hm2 hm3 ⊢
  linear_combination
    ((Real.cos θ1 : ℂ) * (Real.cos θ2 : ℂ)) * hm3 +
    ((Real.cos θ1 : ℂ) * (Complex.I * (Real.sin θ2 : ℂ))) * hm1 +
    ((Complex.I * (Real.sin θ1 : ℂ)) * (Real.cos θ2 : ℂ)) * hm2 +
    ((Complex.I * (Real.sin θ1 : ℂ)) * (Complex.I * (Real.sin θ2 : ℂ))) * hsq_b +
    ((Real.sin θ1 : ℂ) * (Real.sin θ2 : ℂ) * mat2One b1 b2) * Complex.I_sq

lemma mat2ExpPauli_unitary (a : Fin 3) (θ : ℝ) :
    mat2Mul (mat2Dag (mat2ExpPauli a θ)) (mat2ExpPauli a θ) = mat2One := by
  rw [mat2ExpPauli_dag, mat2ExpPauli_mul, neg_add_cancel, mat2ExpPauli_zero]

lemma mat2ExpPauli_unitary_right (a : Fin 3) (θ : ℝ) :
    mat2Mul (mat2ExpPauli a θ) (mat2Dag (mat2ExpPauli a θ)) = mat2One := by
  rw [mat2ExpPauli_dag, mat2ExpPauli_mul, add_neg_cancel, mat2ExpPauli_zero]

lemma rotToZ_conj_expPauli (a : Fin 3) (θ : ℝ) :
    mat2Mul (mat2Mul (mat2Dag (rotToZ a)) (mat2ExpPauli a θ)) (rotToZ a) =
      fun b1 b2 => if b1 = b2 then Complex.exp (Complex.I * (θ : ℂ) * (sVal b1 : ℂ)) else 0 := by
  have hu := rotToZ_unitary a
  have hp := rotToZ_conj_pauli2 a
  funext b1 b2
  have hu_b := congr_fun (congr_fun hu b1) b2
  have hp_b := congr_fun (congr_fun hp b1) b2
  have hlin : mat2Mul (mat2Mul (mat2Dag (rotToZ a)) (mat2ExpPauli a θ)) (rotToZ a) b1 b2 =
      (Real.cos θ : ℂ) * mat2Mul (mat2Dag (rotToZ a)) (rotToZ a) b1 b2 +
      (Complex.I * (Real.sin θ : ℂ)) *
        mat2Mul (mat2Mul (mat2Dag (rotToZ a)) (pauli2 a)) (rotToZ a) b1 b2 := by
    have h1 : mat2Mul (mat2Dag (rotToZ a)) mat2One = mat2Dag (rotToZ a) :=
      mat2Mul_one_right _
    unfold mat2Mul mat2ExpPauli mat2Add mat2Smul
    simp only [Fintype.sum_bool, mat2One]
    cases b1 <;> cases b2 <;> simp <;> ring
  rw [hlin, hu_b, hp_b, pauli2_two_eq]
  cases b1 <;> cases b2
  · simp only [mat2One, ↓reduceIte, sVal, Bool.false_eq_true, Complex.ofReal_neg, Complex.ofReal_one]
    rw [show Complex.I * (θ : ℂ) * (-1) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · simp [mat2One]
  · simp [mat2One]
  · simp only [mat2One, ↓reduceIte, sVal, Complex.ofReal_one]
    rw [show Complex.I * (θ : ℂ) * 1 = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

noncomputable def F_op (l : ℕ) (w : X l → ℝ) (a : Fin 3) : Mat l :=
  ∑ x : X l, (w x : ℂ) • sigma l x a

lemma F_op_herm (l : ℕ) (w : X l → ℝ) (a : Fin 3) : (F_op l w a).IsHermitian := by
  unfold F_op Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, (sigma_herm l x a).eq, Complex.star_def, Complex.conj_ofReal]

noncomputable def eigF (l : ℕ) (w : X l → ℝ) (η : Cfg l) : ℝ :=
  ∑ x : X l, w x * sVal (η x)

lemma abs_eigF_le (l : ℕ) (w : X l → ℝ) (η : Cfg l) :
    |eigF l w η| ≤ ∑ x : X l, |w x| := by
  unfold eigF
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [abs_mul, sVal_abs, mul_one]

lemma diagU_conj_F_op (l : ℕ) (w : X l → ℝ) (a : Fin 3) :
    (diagU l a)ᴴ * F_op l w a * diagU l a =
      Matrix.diagonal (fun η : Cfg l => (eigF l w η : ℂ)) := by
  unfold F_op
  rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ x : X l, (diagU l a)ᴴ * ((w x : ℂ) • sigma l x a) * diagU l a =
      Matrix.diagonal (fun η : Cfg l => ((w x * sVal (η x) : ℝ) : ℂ)) := fun x => by
    rw [Matrix.mul_smul, Matrix.smul_mul, diagU_conj_sigma]
    ext η ζ
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul]
    split_ifs <;> ring
  trans ∑ x : X l, Matrix.diagonal (fun η : Cfg l => ((w x * sVal (η x) : ℝ) : ℂ))
  · exact Finset.sum_congr rfl fun x _ => hterm x
  · ext η ζ
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, eigF, Complex.ofReal_sum]
    by_cases h : η = ζ
    · simp [h]
    · simp [h]

noncomputable def fejerU (l : ℕ) (w : X l → ℝ) (a : Fin 3) (θ : ℝ) : Mat l :=
  siteProd l (fun x => mat2ExpPauli a (θ * w x))

lemma fejerU_zero (l : ℕ) (w : X l → ℝ) (a : Fin 3) : fejerU l w a 0 = 1 := by
  unfold fejerU
  have h : (fun x => mat2ExpPauli a (0 * w x)) = fun _ => mat2One := by
    funext x; rw [zero_mul, mat2ExpPauli_zero]
  rw [h, siteProd_one]

lemma fejerU_dag (l : ℕ) (w : X l → ℝ) (a : Fin 3) (θ : ℝ) :
    (fejerU l w a θ)ᴴ = fejerU l w a (-θ) := by
  unfold fejerU
  rw [siteProd_conjTranspose]
  refine congrArg (siteProd l) ?_
  funext x; rw [mat2ExpPauli_dag, neg_mul]

lemma fejerU_mul (l : ℕ) (w : X l → ℝ) (a : Fin 3) (θ1 θ2 : ℝ) :
    fejerU l w a θ1 * fejerU l w a θ2 = fejerU l w a (θ1 + θ2) := by
  unfold fejerU
  rw [siteProd_mul]
  refine congrArg (siteProd l) ?_
  funext x; rw [mat2ExpPauli_mul, add_mul]

lemma fejerU_unitary (l : ℕ) (w : X l → ℝ) (a : Fin 3) (θ : ℝ) :
    (fejerU l w a θ)ᴴ * fejerU l w a θ = 1 := by
  rw [fejerU_dag, fejerU_mul, neg_add_cancel, fejerU_zero]

lemma fejerU_unitary_right (l : ℕ) (w : X l → ℝ) (a : Fin 3) (θ : ℝ) :
    fejerU l w a θ * (fejerU l w a θ)ᴴ = 1 := by
  rw [fejerU_dag, fejerU_mul, add_neg_cancel, fejerU_zero]

lemma diagU_conj_fejerU (l : ℕ) (w : X l → ℝ) (a : Fin 3) (θ : ℝ) :
    (diagU l a)ᴴ * fejerU l w a θ * diagU l a =
      Matrix.diagonal (fun η : Cfg l => Complex.exp (Complex.I * (θ : ℂ) * (eigF l w η : ℂ))) := by
  unfold diagU fejerU
  rw [siteProd_conjTranspose, siteProd_mul, siteProd_mul]
  ext η ζ
  unfold siteProd
  rw [Matrix.diagonal_apply]
  have hfac : ∀ x : X l,
      mat2Mul (mat2Mul (mat2Dag (rotToZ a)) (mat2ExpPauli a (θ * w x))) (rotToZ a) (η x) (ζ x) =
      if η x = ζ x then Complex.exp (Complex.I * ((θ * w x : ℝ) : ℂ) * (sVal (η x) : ℂ)) else 0 :=
    fun x => congr_fun (congr_fun (rotToZ_conj_expPauli a (θ * w x)) (η x)) (ζ x)
  trans ∏ x : X l, (if η x = ζ x then Complex.exp (Complex.I * ((θ * w x : ℝ) : ℂ) * (sVal (η x) : ℂ)) else 0)
  · exact Finset.prod_congr rfl fun x _ => hfac x
  · by_cases h : η = ζ
    · subst h
      simp only [↓reduceIte]
      rw [← Complex.exp_sum]
      refine congrArg Complex.exp ?_
      unfold eigF
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    · rw [if_neg h]
      have hex : ∃ x : X l, η x ≠ ζ x := by
        by_contra hall
        push_neg at hall
        exact h (funext hall)
      rcases hex with ⟨x0, hx0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ x0) (if_neg hx0)

def fejerIdx (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)

noncomputable def fejerUWeight (M : ℕ) (j : ℤ) : ℝ :=
  max 0 ((M : ℝ) + 1 - |(j : ℝ)|)

lemma fejerUWeight_nonneg (M : ℕ) (j : ℤ) : 0 ≤ fejerUWeight M j :=
  le_max_left _ _

lemma fejerUWeight_neg (M : ℕ) (j : ℤ) : fejerUWeight M (-j) = fejerUWeight M j := by
  unfold fejerUWeight; simp

lemma fejerUWeight_eq_zero_of_gt (M : ℕ) {j : ℤ} (hj : (M : ℤ) < |j|) :
    fejerUWeight M j = 0 := by
  unfold fejerUWeight
  have h1 : (M : ℤ) + 1 ≤ |j| := by omega
  have h2 : (M : ℝ) + 1 ≤ |(j : ℝ)| := by
    have : ((M : ℤ) + 1 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using this
  exact max_eq_left (by linarith)

lemma fejerUWeight_diff_le (M : ℕ) (j : ℤ) :
    |fejerUWeight M j - fejerUWeight M (j - 1)| ≤ 1 := by
  unfold fejerUWeight
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v => by
    by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
    · rw [max_eq_right hu, max_eq_right hv]
    · push_neg at hv; rw [max_eq_right hu, max_eq_left hv.le, sub_zero, abs_of_nonneg hu,
        abs_of_nonneg (by linarith)]; linarith
    · push_neg at hu; rw [max_eq_left hu.le, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
        abs_of_nonpos (by linarith)]; linarith
    · push_neg at hu hv; rw [max_eq_left hu.le, max_eq_left hv.le, sub_self, abs_zero]
      exact abs_nonneg _
  refine (hmax _ _).trans ?_
  have hsub : ((M : ℝ) + 1 - |(j : ℝ)|) - ((M : ℝ) + 1 - |((j - 1 : ℤ) : ℝ)|) =
      |((j - 1 : ℤ) : ℝ)| - |(j : ℝ)| := by ring
  rw [hsub]
  have htri := abs_abs_sub_abs_le_abs_sub ((j - 1 : ℤ) : ℝ) (j : ℝ)
  have h1 : |((j - 1 : ℤ) : ℝ) - (j : ℝ)| = 1 := by push_cast; norm_num
  linarith

noncomputable def fejerNormSq (M : ℕ) : ℝ :=
  ∑ j ∈ fejerIdx M, fejerUWeight M j ^ 2

lemma fejerNormSq_formula (M : ℕ) :
    3 * fejerNormSq M = ((M : ℝ) + 1) * (2 * ((M : ℝ) + 1) ^ 2 + 1) := by
  have hsum_pos : ∀ n : ℕ, 3 * (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ 2) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hsplit : fejerNormSq M =
      ((M : ℝ) + 1) ^ 2 + 2 * ∑ k ∈ Finset.range M, ((M - k : ℕ) : ℝ) ^ 2 := by
    unfold fejerNormSq fejerIdx
    have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by simp
    rw [← Finset.add_sum_erase _ _ hmem0]
    have h0 : fejerUWeight M 0 ^ 2 = ((M : ℝ) + 1) ^ 2 := by
      unfold fejerUWeight; simp
      have : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
      rw [max_eq_right this]
    rw [h0]
    congr 1
    have herase : (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 =
        Finset.Icc (1 : ℤ) (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-1 : ℤ) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (M : ℤ)) (Finset.Icc (-(M : ℤ)) (-1 : ℤ)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_Icc] at hz1 hz2; omega
    rw [herase, Finset.sum_union hdisj]
    have hneg_eq : ∑ j ∈ Finset.Icc (-(M : ℤ)) (-1 : ℤ), fejerUWeight M j ^ 2 =
        ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ), fejerUWeight M j ^ 2 := by
      refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; refine ⟨-b, ?_, by omega⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro j _; rw [fejerUWeight_neg]
    rw [hneg_eq, ← two_mul]
    congr 1
    refine Finset.sum_bij (fun j _ => (j - 1).toNat) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      refine ⟨(k : ℤ) + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      unfold fejerUWeight
      have hj_pos : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ j by omega)
      rw [abs_of_nonneg hj_pos]
      have hge : (0 : ℝ) ≤ (M : ℝ) + 1 - (j : ℝ) := by
        have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj.2
        linarith
      rw [max_eq_right hge]
      have hcast : ((M - (j - 1).toNat : ℕ) : ℝ) = (M : ℝ) + 1 - (j : ℝ) := by
        have h1 : (j - 1).toNat ≤ M := by omega
        rw [Nat.cast_sub h1]
        have h2 : (((j - 1).toNat : ℤ) : ℝ) = (j : ℝ) - 1 := by
          have : ((j - 1).toNat : ℤ) = j - 1 := by omega
          rw [this]; push_cast; ring
        have h3 : ((j - 1).toNat : ℝ) = (j : ℝ) - 1 := by exact_mod_cast h2
        linarith
      rw [hcast]
  rw [hsplit]
  cases M with
  | zero => simp; norm_num
  | succ m =>
    have hrev : ∑ k ∈ Finset.range (m + 1), (((m + 1) - k : ℕ) : ℝ) ^ 2 =
        ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        refine ⟨m - k, ?_, by omega⟩; simp only [Finset.mem_range]; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        have : m + 1 - k = m - k + 1 := by omega
        rw [this]
    rw [hrev, mul_add, show 3 * (2 * ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ 2) =
      2 * (3 * ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ 2) by ring, hsum_pos m]
    push_cast; ring

lemma fejerNormSq_pos (M : ℕ) : 0 < fejerNormSq M := by
  have h := fejerNormSq_formula M
  have hpos : (0 : ℝ) < ((M : ℝ) + 1) * (2 * ((M : ℝ) + 1) ^ 2 + 1) := by positivity
  linarith

noncomputable def fejerA (M : ℕ) (j : ℤ) : ℝ :=
  fejerUWeight M j / Real.sqrt (fejerNormSq M)

lemma fejerA_nonneg (M : ℕ) (j : ℤ) : 0 ≤ fejerA M j :=
  div_nonneg (fejerUWeight_nonneg M j) (Real.sqrt_nonneg _)

lemma fejerA_neg (M : ℕ) (j : ℤ) : fejerA M (-j) = fejerA M j := by
  unfold fejerA; rw [fejerUWeight_neg]

lemma fejerA_eq_zero_of_gt (M : ℕ) {j : ℤ} (hj : (M : ℤ) < |j|) : fejerA M j = 0 := by
  unfold fejerA; rw [fejerUWeight_eq_zero_of_gt M hj, zero_div]

lemma fejerA_sq_sum (M : ℕ) : ∑ j ∈ fejerIdx M, fejerA M j ^ 2 = 1 := by
  unfold fejerA
  have hpos := fejerNormSq_pos M
  trans (∑ j ∈ fejerIdx M, fejerUWeight M j ^ 2) / fejerNormSq M
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, Real.sq_sqrt hpos.le]
  · exact div_self hpos.ne'

lemma fejerA_diff_sq_sum_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1), (fejerA M j - fejerA M (j - 1)) ^ 2 ≤
      3 / (M : ℝ) ^ 2 := by
  have hpos := fejerNormSq_pos M
  have h1 : ∑ j ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1), (fejerA M j - fejerA M (j - 1)) ^ 2 ≤
      ((2 * M + 2 : ℕ) : ℝ) / fejerNormSq M := by
    have hstep : ∀ j : ℤ, (fejerA M j - fejerA M (j - 1)) ^ 2 ≤ 1 / fejerNormSq M := fun j => by
      unfold fejerA
      rw [← sub_div, div_pow, Real.sq_sqrt hpos.le]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      have hd := fejerUWeight_diff_le M j
      have hsq : (fejerUWeight M j - fejerUWeight M (j - 1)) ^ 2 =
          |fejerUWeight M j - fejerUWeight M (j - 1)| ^ 2 := (sq_abs _).symm
      rw [hsq]
      nlinarith [abs_nonneg (fejerUWeight M j - fejerUWeight M (j - 1))]
    refine (Finset.sum_le_sum fun j _ => hstep j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcard : (Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1)).card = 2 * M + 2 := by
      rw [Int.card_Icc]; omega
    rw [hcard]
  refine h1.trans ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [div_le_div_iff₀ hpos (pow_pos hMpos 2)]
  have hf := fejerNormSq_formula M
  push_cast
  nlinarith [hMpos, sq_nonneg (M : ℝ)]

noncomputable def yGrid (M : ℕ) (k : Fin (8 * M + 1)) : ℝ :=
  2 * Real.pi * ((k.val : ℝ) - 4 * (M : ℝ)) / ((8 * M + 1 : ℕ) : ℝ)

lemma abs_yGrid_le_pi (M : ℕ) (k : Fin (8 * M + 1)) : |yGrid M k| ≤ Real.pi := by
  unfold yGrid
  have hD : (0 : ℝ) < ((8 * M + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hk : (k.val : ℝ) ≤ 8 * (M : ℝ) := by
    have : k.val ≤ 8 * M := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have habs : |(k.val : ℝ) - 4 * (M : ℝ)| ≤ 4 * (M : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  push_cast
  nlinarith [Real.pi_pos]

lemma sum_exp_yGrid (M : ℕ) (m : ℤ) (hm : m.natAbs < 8 * M + 1) :
    ∑ k : Fin (8 * M + 1), Complex.exp (Complex.I * (m : ℂ) * (yGrid M k : ℂ)) =
      if m = 0 then ((8 * M + 1 : ℕ) : ℂ) else 0 := by
  set D : ℕ := 8 * M + 1
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [if_neg hm0]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (D : ℂ))
    set c : ℂ := Complex.exp (-(8 * Real.pi * Complex.I * (m : ℂ) * (M : ℂ) / (D : ℂ)))
    have hterm : ∀ k : Fin D,
        Complex.exp (Complex.I * (m : ℂ) * (yGrid M k : ℂ)) = c * ζ ^ k.val := fun k => by
      dsimp only [c, ζ, yGrid]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      refine congrArg Complex.exp ?_
      have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [D]; omega)
      dsimp only [D] at hD0 ⊢
      push_cast; field_simp [hD0]; ring
    trans c * ∑ k : Fin D, ζ ^ k.val
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hterm k
    · have hsum_eq : ∑ k : Fin D, ζ ^ k.val = ∑ k ∈ Finset.range D, ζ ^ k :=
        Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) D
      rw [hsum_eq]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [D]; omega)
        have hmn : (m : ℂ) = (n : ℂ) * (D : ℂ) := by
          have h2 : (2 * Real.pi * Complex.I : ℂ) * ((m : ℂ) / (D : ℂ)) =
              (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
            linear_combination hn
          have h3 := mul_left_cancel₀ hpi0 h2
          exact (div_eq_iff hD0).mp h3
        have hmnZ : m = n * (D : ℤ) := by exact_mod_cast hmn
        have hdiv : (D : ℤ) ∣ m := ⟨n, by linarith⟩
        have hdivN : D ∣ m.natAbs := Int.natCast_dvd.mp hdiv
        have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
        have hle := Nat.le_of_dvd hpos hdivN
        omega
      have hζD : ζ ^ D = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [D]; omega)
        have hmul : (D : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (D : ℂ)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hD0]
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have hgeom : (ζ - 1) * ∑ k ∈ Finset.range D, ζ ^ k = ζ ^ D - 1 := by
        rw [mul_comm]; exact geom_sum_mul ζ D
      rw [hζD, sub_self] at hgeom
      have h0 : ∑ k ∈ Finset.range D, ζ ^ k = 0 :=
        (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
      rw [h0, mul_zero]

noncomputable def fejerL_val (M : ℕ) (k : Fin (8 * M + 1)) (x : ℝ) : ℝ :=
  (Real.sqrt ((8 * M + 1 : ℕ) : ℝ))⁻¹ *
    ∑ j ∈ fejerIdx M, fejerA M j * Real.cos ((j : ℝ) * (x - yGrid M k))

lemma fejerL_val_ofReal_eq_exp (M : ℕ) (k : Fin (8 * M + 1)) (x : ℝ) :
    (fejerL_val M k x : ℂ) =
      ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) *
        ∑ j ∈ fejerIdx M, (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := by
  unfold fejerL_val
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
  congr 1
  have hneg : ∑ j ∈ fejerIdx M,
      (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) =
      ∑ j ∈ fejerIdx M,
      (fejerA M j : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) := by
    refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
    · intro j hj; unfold fejerIdx at hj ⊢; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; refine ⟨-b, ?_, by omega⟩
      unfold fejerIdx at hb ⊢; simp only [Finset.mem_Icc] at hb ⊢; omega
    · intro j _; rw [fejerA_neg]; push_cast; congr 2; ring
  have havg : (2 : ℂ) * ∑ j ∈ fejerIdx M,
      (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) =
      ∑ j ∈ fejerIdx M, (fejerA M j : ℂ) *
        (Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) +
         Complex.exp (-(Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)))) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hneg]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcos : ∀ j : ℤ,
      Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) +
      Complex.exp (-(Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) =
      (2 : ℂ) * (Real.cos ((j : ℝ) * (x - yGrid M k)) : ℂ) := fun j => by
    rw [show Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ) = (((j : ℝ) * (x - yGrid M k) : ℝ) : ℂ) * Complex.I
        by push_cast; ring,
      show -((((j : ℝ) * (x - yGrid M k) : ℝ) : ℂ) * Complex.I) =
        ((-((j : ℝ) * (x - yGrid M k)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2 : (2 : ℂ) * ∑ j ∈ fejerIdx M, (fejerA M j : ℂ) * (Real.cos ((j : ℝ) * (x - yGrid M k)) : ℂ) =
      (2 : ℂ) * ∑ j ∈ fejerIdx M,
        (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := by
    rw [havg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [hcos j]; ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

lemma fejerL_val_sq_sum (M : ℕ) (x : ℝ) :
    ∑ k : Fin (8 * M + 1), fejerL_val M k x ^ 2 = 1 := by
  have hC : ((∑ k : Fin (8 * M + 1), fejerL_val M k x ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    set D : ℕ := 8 * M + 1
    have hsq : ∀ k : Fin D, ((fejerL_val M k x : ℂ) ^ 2) =
        ((D : ℂ)⁻¹) * ∑ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
          (fejerA M j : ℂ) * (fejerA M j' : ℂ) *
            Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ)) := fun k => by
      have h1 := fejerL_val_ofReal_eq_exp M k x
      have h2 := congr_arg (starRingEnd ℂ) h1
      rw [Complex.conj_ofReal, map_mul, map_inv₀, Complex.conj_ofReal, map_sum] at h2
      have hsq_step : (fejerL_val M k x : ℂ) ^ 2 = (fejerL_val M k x : ℂ) * (fejerL_val M k x : ℂ) := sq _
      rw [hsq_step]
      conv_lhs => arg 1; rw [h1]
      conv_lhs => arg 2; rw [h2]
      have hDsq : ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) *
          ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) = (D : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      rw [mul_mul_mul_comm, hDsq]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
      rw [show (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) *
          ((fejerA M j' : ℂ) * Complex.exp (-Complex.I * (j' : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) =
          (fejerA M j : ℂ) * (fejerA M j' : ℂ) *
            (Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) *
             Complex.exp (-Complex.I * (j' : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) by ring,
        ← Complex.exp_add, mul_assoc ((fejerA M j : ℂ) * (fejerA M j' : ℂ)), ← Complex.exp_add]
      congr 2; push_cast; ring
    trans ∑ k : Fin D, ((D : ℂ)⁻¹) * ∑ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
        (fejerA M j : ℂ) * (fejerA M j' : ℂ) *
          Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))
    · exact Finset.sum_congr rfl fun k _ => hsq k
    · rw [← Finset.mul_sum, Finset.sum_comm]
      trans ((D : ℂ)⁻¹) * ∑ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
          ((fejerA M j : ℂ) * (fejerA M j' : ℂ) *
            Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ))) *
            ∑ k : Fin D, Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
      · have hinner : ∀ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
            ((fejerA M j : ℂ) * (fejerA M j' : ℂ) *
              Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ))) *
              ∑ k : Fin D, Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ)) =
            (fejerA M j : ℂ) ^ 2 * (D : ℂ) := fun j hj => by
          rw [Finset.sum_eq_single j]
          · rw [sub_self, sum_exp_yGrid M 0 (by simp [D])]
            simp [D, sq]
          · intro j' hj' hne
            unfold fejerIdx at hj hj'; simp only [Finset.mem_Icc] at hj hj'
            rw [sum_exp_yGrid M (j' - j) (by omega), if_neg (sub_ne_zero.mpr hne), mul_zero]
          · intro h; exact absurd hj h
        trans ((D : ℂ)⁻¹) * ∑ j ∈ fejerIdx M, (fejerA M j : ℂ) ^ 2 * (D : ℂ)
        · congr 1; exact Finset.sum_congr rfl hinner
        · rw [← Finset.sum_mul, ← mul_assoc, mul_comm ((D : ℂ)⁻¹), mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by dsimp only [D]; omega)), mul_one]
          have h1 := congr_arg Complex.ofReal (fejerA_sq_sum M)
          simpa using h1
  exact Complex.ofReal_injective (by simpa using hC)

lemma sq_le_sixteen_norm_exp_sub {t : ℝ} (ht : |t| ≤ Real.pi + 1) :
    t ^ 2 ≤ 16 * ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 := by
  have hnorm : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.one_im, mul_zero, zero_mul, sub_zero, add_zero, sub_self, mul_one]
    have hcs := Real.sin_sq_add_cos_sq t
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    nlinarith [hcs, hcos]
  rw [hnorm]
  set u : ℝ := |t| / 2
  have hu0 : 0 ≤ u := by positivity
  have hu_hi : u ≤ (Real.pi + 1) / 2 := by dsimp only [u]; linarith
  have hsin_eq : |Real.sin (t / 2)| = Real.sin u := by
    have h1 : |Real.sin (t / 2)| = |Real.sin (|t| / 2)| := by
      by_cases h : 0 ≤ t
      · rw [abs_of_nonneg h]
      · push_neg at h; rw [abs_of_neg h, neg_div, Real.sin_neg, abs_neg]
    rw [h1]
    have hu_pi : u ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu_pi)
  have hsin_lb : u / 4 ≤ Real.sin u := by
    by_cases hhalf : u ≤ Real.pi / 2
    · have hm := Real.mul_le_sin hu0 hhalf
      have hpi4 : (1 / 4 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      nlinarith
    · push_neg at hhalf
      have hpu0 : 0 ≤ Real.pi - u := by linarith [Real.pi_gt_three]
      have hpu_hi : Real.pi - u ≤ Real.pi / 2 := by linarith
      have hm := Real.mul_le_sin hpu0 hpu_hi
      rw [Real.sin_pi_sub] at hm
      have hlb1 : (Real.pi - 1) / 2 ≤ Real.pi - u := by linarith
      have hpi_lb : (2 / Real.pi) * ((Real.pi - 1) / 2) ≥ 2 / 3 := by
        have : (2 / Real.pi) * ((Real.pi - 1) / 2) = 1 - 1 / Real.pi := by
          field_simp [Real.pi_ne_zero]
        rw [this]
        have : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
        linarith
      have h2pi_pos : 0 < 2 / Real.pi := by positivity
      have hu4 : u / 4 ≤ 2 / 3 := by linarith [Real.pi_lt_four]
      nlinarith
  have hsq_sin : (u / 4) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), hsin_eq]
    nlinarith [hu0]
  have ht_sq : t ^ 2 = 4 * u ^ 2 := by
    dsimp only [u]; rw [div_pow, sq_abs]; ring
  linarith

lemma fejer_accuracy_scalar {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : |x| ≤ 1) :
    ∑ k : Fin (8 * M + 1), (x - yGrid M k) ^ 2 * fejerL_val M k x ^ 2 ≤ 48 / (M : ℝ) ^ 2 := by
  set D : ℕ := 8 * M + 1
  have hstep : ∀ k : Fin D, (x - yGrid M k) ^ 2 * fejerL_val M k x ^ 2 ≤
      16 * (‖Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) - 1‖ ^ 2 * fejerL_val M k x ^ 2) := fun k => by
    have hbound : |x - yGrid M k| ≤ Real.pi + 1 := by
      have hy := abs_yGrid_le_pi M k
      have htri := abs_sub x (yGrid M k)
      linarith
    have hsq := sq_le_sixteen_norm_exp_sub hbound
    have hnn : 0 ≤ fejerL_val M k x ^ 2 := sq_nonneg _
    nlinarith
  refine (Finset.sum_le_sum fun k _ => hstep k).trans ?_
  rw [← Finset.mul_sum]
  set J1 : Finset ℤ := Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1)
  have hparseval : ∑ k : Fin D,
      ‖Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) - 1‖ ^ 2 * fejerL_val M k x ^ 2 =
      ∑ j ∈ J1, (fejerA M j - fejerA M (j - 1)) ^ 2 := by
    have hC : ((∑ k : Fin D,
        ‖Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) - 1‖ ^ 2 * fejerL_val M k x ^ 2 : ℝ) : ℂ) =
        ((∑ j ∈ J1, (fejerA M j - fejerA M (j - 1)) ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hdiff_id : ∀ k : Fin D,
          (1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))) * (fejerL_val M k x : ℂ) =
          ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * ∑ j ∈ J1,
            ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := fun k => by
        rw [fejerL_val_ofReal_eq_exp]
        rw [show (1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))) *
            (((Real.sqrt (D : ℝ) : ℂ)⁻¹) * ∑ j ∈ fejerIdx M, _) =
            ((Real.sqrt (D : ℝ) : ℂ)⁻¹) *
            ((1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))) * ∑ j ∈ fejerIdx M, _) by ring]
        congr 1
        rw [sub_mul, one_mul, Finset.mul_sum]
        have h1 : ∑ j ∈ fejerIdx M, (fejerA M j : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) =
            ∑ j ∈ J1, (fejerA M j : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := by
          have hsub : J1 = insert ((M : ℤ) + 1) (fejerIdx M) := by
            ext z; simp only [J1, fejerIdx, Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : ((M : ℤ) + 1) ∉ fejerIdx M := by
            simp only [fejerIdx, Finset.mem_Icc]; omega
          have hgt1 : (M : ℤ) < |(M : ℤ) + 1| := by
            rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (M : ℤ) + 1)]; omega
          rw [hsub, Finset.sum_insert hnot, fejerA_eq_zero_of_gt M hgt1,
            Complex.ofReal_zero, zero_mul, zero_add]
        have h2 : ∑ j ∈ fejerIdx M, Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) *
            ((fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) =
            ∑ j ∈ J1, (fejerA M (j - 1) : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := by
          have hshift : ∑ j ∈ fejerIdx M, Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) *
              ((fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) =
              ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1), (fejerA M (j - 1) : ℂ) *
              Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := by
            refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [fejerIdx, Finset.mem_Icc] at hj ⊢; omega
            · intro a _ b _ h; omega
            · intro b hb; simp only [Finset.mem_Icc] at hb
              refine ⟨b - 1, ?_, by omega⟩; simp only [fejerIdx, Finset.mem_Icc]; omega
            · intro j _
              rw [show j + 1 - 1 = j by omega,
                show Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) *
                  ((fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) =
                  (fejerA M j : ℂ) * (Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) by ring,
                ← Complex.exp_add]
              congr 2; push_cast; ring
          rw [hshift]
          have hsub : J1 = insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1)) := by
            ext z; simp only [J1, Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : -(M : ℤ) ∉ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1) := by
            simp only [Finset.mem_Icc]; omega
          have hgt2 : (M : ℤ) < |-(M : ℤ) - 1| := by
            rw [abs_of_nonpos (by omega : -(M : ℤ) - 1 ≤ 0)]; omega
          rw [hsub, Finset.sum_insert hnot, fejerA_eq_zero_of_gt M hgt2,
            Complex.ofReal_zero, zero_mul, zero_add]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      have hterm : ∀ k : Fin D,
          ((‖Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) - 1‖ ^ 2 : ℝ) : ℂ) *
            ((fejerL_val M k x ^ 2 : ℝ) : ℂ) =
          ((D : ℂ)⁻¹) * ∑ j ∈ J1, ∑ j' ∈ J1,
            ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) * ((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ)) *
              Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ)) := fun k => by
        set z : ℂ := (1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))) * (fejerL_val M k x : ℂ)
        have hnz : ((‖Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) - 1‖ ^ 2 : ℝ) : ℂ) *
            ((fejerL_val M k x ^ 2 : ℝ) : ℂ) = z * star z := by
          have hns : (‖Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ)) - 1‖ ^ 2 : ℝ) =
              ‖1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))‖ ^ 2 := by
            rw [norm_sub_rev]
          rw [hns, Complex.ofReal_pow, Complex.ofReal_pow]
          dsimp only [z]
          rw [Complex.star_def, map_mul, Complex.conj_ofReal]
          have h1 : (1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))) *
              (starRingEnd ℂ) (1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))) =
              (‖1 - Complex.exp (Complex.I * ((x - yGrid M k : ℝ) : ℂ))‖ : ℂ) ^ 2 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [← h1]; ring
        rw [hnz]
        have hz : z = ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * ∑ j ∈ J1,
            ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) := hdiff_id k
        rw [hz, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
        have hDsq : ((Real.sqrt (D : ℝ) : ℂ)⁻¹) * ((Real.sqrt (D : ℝ) : ℂ)⁻¹) = (D : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]
        rw [mul_mul_mul_comm, hDsq]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
        rw [show ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) *
            (((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (j' : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) =
            ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) * ((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (j : ℂ) * ((x - yGrid M k : ℝ) : ℂ)) *
             Complex.exp (-Complex.I * (j' : ℂ) * ((x - yGrid M k : ℝ) : ℂ))) by ring,
          ← Complex.exp_add,
          mul_assoc (((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) * ((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ)),
          ← Complex.exp_add]
        congr 2; push_cast; ring
      trans ∑ k : Fin D, ((D : ℂ)⁻¹) * ∑ j ∈ J1, ∑ j' ∈ J1,
          ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) * ((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))
      · exact Finset.sum_congr rfl fun k _ => hterm k
      · rw [← Finset.mul_sum, Finset.sum_comm]
        trans ((D : ℂ)⁻¹) * ∑ j ∈ J1, ∑ j' ∈ J1,
            (((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) * ((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ))) *
              ∑ k : Fin D, Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => by rw [Finset.mul_sum]
        · have hinner : ∀ j ∈ J1, ∑ j' ∈ J1,
              (((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) * ((fejerA M j' - fejerA M (j' - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((j - j' : ℤ) : ℂ) * (x : ℂ))) *
                ∑ k : Fin D, Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ)) =
              ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) ^ 2 * (D : ℂ) := fun j hj => by
            rw [Finset.sum_eq_single j]
            · rw [sub_self, sum_exp_yGrid M 0 (by simp [D])]
              simp [D, sq]
            · intro j' hj' hne
              dsimp only [J1] at hj hj'; simp only [Finset.mem_Icc] at hj hj'
              rw [sum_exp_yGrid M (j' - j) (by omega), if_neg (sub_ne_zero.mpr hne), mul_zero]
            · intro h; exact absurd hj h
          trans ((D : ℂ)⁻¹) * ∑ j ∈ J1, ((fejerA M j - fejerA M (j - 1) : ℝ) : ℂ) ^ 2 * (D : ℂ)
          · congr 1; exact Finset.sum_congr rfl hinner
          · rw [← Finset.sum_mul, ← mul_assoc, mul_comm ((D : ℂ)⁻¹), mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by dsimp only [D]; omega)), mul_one]
            refine Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_pow]
    exact Complex.ofReal_injective hC
  rw [hparseval]
  have hd := fejerA_diff_sq_sum_le hM
  have h16 : 16 * (3 / (M : ℝ) ^ 2) = 48 / (M : ℝ) ^ 2 := by ring
  linarith

noncomputable def fejerL (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (k : Fin (8 * M + 1)) : Mat l :=
  ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) •
    ∑ j ∈ fejerIdx M,
      ((fejerA M j : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (yGrid M k : ℂ)))) •
        fejerU l w a (j : ℝ)

lemma diagU_conj_fejerL (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (k : Fin (8 * M + 1)) :
    (diagU l a)ᴴ * fejerL l w a M k * diagU l a =
      Matrix.diagonal (fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) := by
  unfold fejerL
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ j : ℤ,
      (diagU l a)ᴴ *
        (((fejerA M j : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (yGrid M k : ℂ)))) •
          fejerU l w a (j : ℝ)) * diagU l a =
      Matrix.diagonal (fun η : Cfg l =>
        (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((eigF l w η - yGrid M k : ℝ) : ℂ))) := fun j => by
    rw [Matrix.mul_smul, Matrix.smul_mul, diagU_conj_fejerU]
    ext η ζ
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    · simp
  trans ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) •
      ∑ j ∈ fejerIdx M, Matrix.diagonal (fun η : Cfg l =>
        (fejerA M j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * ((eigF l w η - yGrid M k : ℝ) : ℂ)))
  · refine congrArg (((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) • ·) ?_
    exact Finset.sum_congr rfl fun j _ => hterm j
  · ext η ζ
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : η = ζ
    · subst h
      simp only [↓reduceIte, fejerL_val_ofReal_eq_exp]
    · simp [h]

lemma fejerL_herm (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (k : Fin (8 * M + 1)) :
    (fejerL l w a M k).IsHermitian := by
  have h1 := diagU_conj_fejerL l w a M k
  have h2 : fejerL l w a M k =
      diagU l a * Matrix.diagonal (fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) * (diagU l a)ᴴ := by
    calc fejerL l w a M k
        = (diagU l a * (diagU l a)ᴴ) * fejerL l w a M k * (diagU l a * (diagU l a)ᴴ) := by
            rw [diagU_unitary_right, Matrix.one_mul, Matrix.mul_one]
      _ = diagU l a * ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) * (diagU l a)ᴴ := by
            simp only [mul_assoc]
      _ = diagU l a * Matrix.diagonal (fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) * (diagU l a)ᴴ := by
            rw [h1]
  rw [h2]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  have hd : Matrix.diagonal (star fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) =
      Matrix.diagonal (fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) := by
    ext η ζ; simp only [Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [hd]; simp only [mul_assoc]

lemma fejerL_sq_sum (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) :
    ∑ k : Fin (8 * M + 1), (fejerL l w a M k)ᴴ * fejerL l w a M k = 1 := by
  have hdiag : (diagU l a)ᴴ * (∑ k : Fin (8 * M + 1), (fejerL l w a M k)ᴴ * fejerL l w a M k) * diagU l a = 1 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ k : Fin (8 * M + 1),
        (diagU l a)ᴴ * ((fejerL l w a M k)ᴴ * fejerL l w a M k) * diagU l a =
        Matrix.diagonal (fun η : Cfg l => ((fejerL_val M k (eigF l w η) ^ 2 : ℝ) : ℂ)) := fun k => by
      rw [(fejerL_herm l w a M k).eq]
      calc (diagU l a)ᴴ * (fejerL l w a M k * fejerL l w a M k) * diagU l a
          = ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) *
              ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) := by
              have hmid : diagU l a * (diagU l a)ᴴ = 1 := diagU_unitary_right l a
              calc (diagU l a)ᴴ * (fejerL l w a M k * fejerL l w a M k) * diagU l a
                  = (diagU l a)ᴴ * fejerL l w a M k * 1 * fejerL l w a M k * diagU l a := by
                      rw [Matrix.mul_one]; simp only [mul_assoc]
                _ = (diagU l a)ᴴ * fejerL l w a M k * (diagU l a * (diagU l a)ᴴ) *
                      fejerL l w a M k * diagU l a := by rw [hmid]
                _ = ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) *
                      ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) := by simp only [mul_assoc]
        _ = Matrix.diagonal (fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) *
              Matrix.diagonal (fun η : Cfg l => (fejerL_val M k (eigF l w η) : ℂ)) := by
              rw [diagU_conj_fejerL]
        _ = Matrix.diagonal (fun η : Cfg l => ((fejerL_val M k (eigF l w η) ^ 2 : ℝ) : ℂ)) := by
              rw [Matrix.diagonal_mul_diagonal]
              ext η ζ; simp only [Matrix.diagonal_apply, Complex.ofReal_pow, sq, Complex.ofReal_mul]
    trans ∑ k : Fin (8 * M + 1),
        Matrix.diagonal (fun η : Cfg l => ((fejerL_val M k (eigF l w η) ^ 2 : ℝ) : ℂ))
    · exact Finset.sum_congr rfl fun k _ => hterm k
    · ext η ζ
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : η = ζ
      · subst h; simp only [↓reduceIte, ← Complex.ofReal_sum, fejerL_val_sq_sum, Complex.ofReal_one]
      · simp [h]
  calc ∑ k : Fin (8 * M + 1), (fejerL l w a M k)ᴴ * fejerL l w a M k
      = diagU l a * ((diagU l a)ᴴ * (∑ k : Fin (8 * M + 1), (fejerL l w a M k)ᴴ * fejerL l w a M k) *
          diagU l a) * (diagU l a)ᴴ := by
          simp only [← mul_assoc]
          rw [diagU_unitary_right, Matrix.one_mul, mul_assoc, diagU_unitary_right, Matrix.mul_one]
    _ = diagU l a * 1 * (diagU l a)ᴴ := by rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, diagU_unitary_right]

lemma fejer_accuracy (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (w : X l → ℝ)
    (hw : ∑ x : X l, |w x| ≤ 1) (a : Fin 3) {M : ℕ} (hM : 1 ≤ M) :
    ∑ k : Fin (8 * M + 1),
      qExpR τ (fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
        (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k) ≤
      48 / (M : ℝ) ^ 2 := by
  set S : Mat l := ∑ k : Fin (8 * M + 1),
      fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
        (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k
  have hqS : ∑ k : Fin (8 * M + 1),
      qExpR τ (fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
        (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k) = qExpR τ S := by
    unfold S qExpR; rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [hqS]
  have hdiagS : (diagU l a)ᴴ * S * diagU l a =
      Matrix.diagonal (fun η : Cfg l =>
        ((∑ k : Fin (8 * M + 1), (eigF l w η - yGrid M k) ^ 2 * fejerL_val M k (eigF l w η) ^ 2 : ℝ) : ℂ)) := by
    unfold S
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm : ∀ k : Fin (8 * M + 1),
        (diagU l a)ᴴ * (fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
          (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k) * diagU l a =
        Matrix.diagonal (fun η : Cfg l =>
          (((eigF l w η - yGrid M k) ^ 2 * fejerL_val M k (eigF l w η) ^ 2 : ℝ) : ℂ)) := fun k => by
      have hmid : diagU l a * (diagU l a)ᴴ = 1 := diagU_unitary_right l a
      have hFy : (diagU l a)ᴴ * (F_op l w a - (yGrid M k : ℂ) • 1) * diagU l a =
          Matrix.diagonal (fun η : Cfg l => ((eigF l w η - yGrid M k : ℝ) : ℂ)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, diagU_conj_F_op, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, diagU_unitary]
        ext η ζ
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Complex.ofReal_sub]
        split_ifs <;> ring
      have hsplit : (diagU l a)ᴴ * (fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
            (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k) * diagU l a =
          ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) *
          ((diagU l a)ᴴ * (F_op l w a - (yGrid M k : ℂ) • 1) * diagU l a) *
          ((diagU l a)ᴴ * (F_op l w a - (yGrid M k : ℂ) • 1) * diagU l a) *
          ((diagU l a)ᴴ * fejerL l w a M k * diagU l a) := by
        have h1 : ∀ A B : Mat l, A * B = A * (diagU l a * (diagU l a)ᴴ) * B := fun A B => by
          rw [hmid, Matrix.mul_one]
        conv_lhs =>
          rw [show (diagU l a)ᴴ * (fejerL l w a M k * (F_op l w a - (yGrid M k : ℂ) • 1) *
                (F_op l w a - (yGrid M k : ℂ) • 1) * fejerL l w a M k) * diagU l a =
              (diagU l a)ᴴ * fejerL l w a M k * ((F_op l w a - (yGrid M k : ℂ) • 1) *
                ((F_op l w a - (yGrid M k : ℂ) • 1) * (fejerL l w a M k * diagU l a))) by
                simp only [mul_assoc]]
        rw [h1 ((diagU l a)ᴴ * fejerL l w a M k) _,
          h1 (F_op l w a - (yGrid M k : ℂ) • 1) ((F_op l w a - (yGrid M k : ℂ) • 1) * _),
          h1 (F_op l w a - (yGrid M k : ℂ) • 1) (fejerL l w a M k * diagU l a)]
        simp only [mul_assoc]
      rw [hsplit, diagU_conj_fejerL, hFy, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext η ζ; simp only [Matrix.diagonal_apply]
      split_ifs <;> (push_cast; ring)
    trans ∑ k : Fin (8 * M + 1), Matrix.diagonal (fun η : Cfg l =>
        (((eigF l w η - yGrid M k) ^ 2 * fejerL_val M k (eigF l w η) ^ 2 : ℝ) : ℂ))
    · exact Finset.sum_congr rfl fun k _ => hterm k
    · ext η ζ
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, Complex.ofReal_sum]
      split_ifs <;> simp
  have hpsd : (((48 / (M : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat l) - S).PosSemidef := by
    set d : Cfg l → ℝ := fun η =>
      48 / (M : ℝ) ^ 2 - ∑ k : Fin (8 * M + 1), (eigF l w η - yGrid M k) ^ 2 * fejerL_val M k (eigF l w η) ^ 2
    have hd_nn : ∀ η : Cfg l, 0 ≤ d η := fun η => by
      dsimp only [d]
      have hx : |eigF l w η| ≤ 1 := (abs_eigF_le l w η).trans hw
      linarith [fejer_accuracy_scalar hM hx]
    have hD_psd : (Matrix.diagonal (fun η : Cfg l => (d η : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun η => ofReal_nonneg_complex (hd_nn η)
    have heq : ((48 / (M : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat l) - S =
        diagU l a * Matrix.diagonal (fun η : Cfg l => (d η : ℂ)) * (diagU l a)ᴴ := by
      have hconj : (diagU l a)ᴴ * (((48 / (M : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat l) - S) * diagU l a =
          Matrix.diagonal (fun η : Cfg l => (d η : ℂ)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          diagU_unitary, hdiagS]
        ext η ζ
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
          smul_eq_mul, d, Complex.ofReal_sub]
        split_ifs <;> ring
      calc ((48 / (M : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat l) - S
          = diagU l a * ((diagU l a)ᴴ * (((48 / (M : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat l) - S) *
              diagU l a) * (diagU l a)ᴴ := by
              simp only [← mul_assoc]
              rw [diagU_unitary_right, Matrix.one_mul, mul_assoc, diagU_unitary_right, Matrix.mul_one]
        _ = diagU l a * Matrix.diagonal (fun η : Cfg l => (d η : ℂ)) * (diagU l a)ᴴ := by
              rw [hconj]
    rw [heq]
    exact hD_psd.mul_mul_conjTranspose_same (diagU l a)
  have hle := qExpR_mono hτ.psd hpsd
  have h1 : qExpR τ (((48 / (M : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Mat l)) = 48 / (M : ℝ) ^ 2 := by
    unfold qExpR; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hτ.tr_one,
      smul_eq_mul, mul_one, Complex.ofReal_re]
  linarith

noncomputable def fejerForget (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (X : Mat l) : Mat l :=
  ∑ k : Fin (8 * M + 1), fejerL l w a M k * X * fejerL l w a M k

lemma fejerForget_eq_rot_avg_gen {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℕ) (U : ℤ → Matrix n n ℂ) (hU : ∀ j : ℤ, U (-j) = (U j)ᴴ) (X : Matrix n n ℂ) :
    ∑ k : Fin (8 * M + 1),
      (((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) • ∑ j ∈ fejerIdx M,
          ((fejerA M j : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (yGrid M k : ℂ)))) • U j) * X *
      (((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) • ∑ j' ∈ fejerIdx M,
          ((fejerA M j' : ℂ) * Complex.exp (-(Complex.I * (j' : ℂ) * (yGrid M k : ℂ)))) • U j') =
      ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) • (U j * X * (U j)ᴴ) := by
  have hD0 : ((8 * M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDsq : ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) *
      ((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) = ((8 * M + 1 : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hterm : ∀ k : Fin (8 * M + 1),
      (((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) • ∑ j ∈ fejerIdx M,
          ((fejerA M j : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (yGrid M k : ℂ)))) • U j) * X *
      (((Real.sqrt ((8 * M + 1 : ℕ) : ℝ) : ℂ)⁻¹) • ∑ j' ∈ fejerIdx M,
          ((fejerA M j' : ℂ) * Complex.exp (-(Complex.I * (j' : ℂ) * (yGrid M k : ℂ)))) • U j') =
      (((8 * M + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
        ((fejerA M j : ℂ) * (fejerA M j' : ℂ) *
          Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))) •
          (U j * X * (U j')ᴴ) := fun k => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hDsq]
    refine congrArg ((((8 * M + 1 : ℕ) : ℂ)⁻¹) • ·) ?_
    have hflip : ∑ j' ∈ fejerIdx M,
        ((fejerA M j' : ℂ) * Complex.exp (-(Complex.I * (j' : ℂ) * (yGrid M k : ℂ)))) • U j' =
        ∑ j' ∈ fejerIdx M,
        ((fejerA M j' : ℂ) * Complex.exp (Complex.I * (j' : ℂ) * (yGrid M k : ℂ))) • (U j')ᴴ := by
      refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [fejerIdx, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 _ j2 _ h; omega
      · intro b hb; refine ⟨-b, ?_, by omega⟩
        simp only [fejerIdx, Finset.mem_Icc] at hb ⊢; omega
      · intro j _
        have hUeq : (U (-j))ᴴ = U j := by rw [hU j, Matrix.conjTranspose_conjTranspose]
        rw [fejerA_neg, hUeq]
        refine congrArg (fun c : ℂ => c • U j) ?_
        rw [Int.cast_neg]; congr 2; ring
    conv_lhs => arg 2; rw [hflip]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine congrArg (fun c : ℂ => c • (U j * X * (U j')ᴴ)) ?_
    have hsc : ((fejerA M j : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (yGrid M k : ℂ)))) *
        ((fejerA M j' : ℂ) * Complex.exp (Complex.I * (j' : ℂ) * (yGrid M k : ℂ))) =
        (fejerA M j : ℂ) * (fejerA M j' : ℂ) *
        (Complex.exp (-(Complex.I * (j : ℂ) * (yGrid M k : ℂ))) *
         Complex.exp (Complex.I * (j' : ℂ) * (yGrid M k : ℂ))) := by ring
    rw [hsc, ← Complex.exp_add]
    congr 2; push_cast; ring
  trans ∑ k : Fin (8 * M + 1), (((8 * M + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
      ((fejerA M j : ℂ) * (fejerA M j' : ℂ) *
        Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))) • (U j * X * (U j')ᴴ)
  · exact Finset.sum_congr rfl fun k _ => hterm k
  · rw [← Finset.smul_sum, Finset.sum_comm]
    trans (((8 * M + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ fejerIdx M, ∑ j' ∈ fejerIdx M,
        ((fejerA M j : ℂ) * (fejerA M j' : ℂ) *
          ∑ k : Fin (8 * M + 1), Complex.exp (Complex.I * ((j' - j : ℤ) : ℂ) * (yGrid M k : ℂ))) •
          (U j * X * (U j')ᴴ)
    · refine congrArg ((((8 * M + 1 : ℕ) : ℂ)⁻¹) • ·) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single j]
      · rw [sub_self, sum_exp_yGrid M 0 (by omega), if_pos rfl, smul_smul]
        refine congrArg (fun c : ℂ => c • (U j * X * (U j)ᴴ)) ?_
        rw [Complex.ofReal_pow]
        field_simp [hD0]
      · intro j' hj' hne
        simp only [fejerIdx, Finset.mem_Icc] at hj hj'
        rw [sum_exp_yGrid M (j' - j) (by omega), if_neg (sub_ne_zero.mpr hne),
          mul_zero, zero_smul]
      · intro h; exact absurd hj h

lemma fejerForget_eq_rot_avg (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (X : Mat l) :
    fejerForget l w a M X =
      ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) •
        (fejerU l w a (j : ℝ) * X * (fejerU l w a (j : ℝ))ᴴ) :=
  fejerForget_eq_rot_avg_gen M (fun j => fejerU l w a (j : ℝ))
    (fun j => by rw [fejerU_dag, Int.cast_neg]) X

lemma fejerForget_one (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) :
    fejerForget l w a M 1 = 1 := by
  unfold fejerForget
  trans ∑ k : Fin (8 * M + 1), (fejerL l w a M k)ᴴ * fejerL l w a M k
  · refine Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mul_one, (fejerL_herm l w a M k).eq]
  · exact fejerL_sq_sum l w a M

lemma fejerForget_add (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (X Y : Mat l) :
    fejerForget l w a M (X + Y) = fejerForget l w a M X + fejerForget l w a M Y := by
  unfold fejerForget
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_add, Matrix.add_mul]

lemma fejerForget_sub (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (X Y : Mat l) :
    fejerForget l w a M (X - Y) = fejerForget l w a M X - fejerForget l w a M Y := by
  unfold fejerForget
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_sub, Matrix.sub_mul]

lemma fejerForget_smul (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (c : ℂ) (X : Mat l) :
    fejerForget l w a M (c • X) = c • fejerForget l w a M X := by
  unfold fejerForget
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma fejerForget_sum {ι : Type*} (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ)
    (s : Finset ι) (f : ι → Mat l) :
    fejerForget l w a M (∑ i ∈ s, f i) = ∑ i ∈ s, fejerForget l w a M (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [fejerForget]
  | insert i s hi ih => rw [Finset.sum_insert hi, fejerForget_add, ih, Finset.sum_insert hi]

lemma fejerForget_herm (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) {X : Mat l} (hX : X.IsHermitian) :
    (fejerForget l w a M X).IsHermitian := by
  unfold fejerForget Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (fejerL_herm l w a M k).eq, hX.eq,
    mul_assoc]

lemma fejerForget_opNorm_le (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (X : Mat l) :
    opNorm (fejerForget l w a M X) ≤ opNorm X := by
  rw [fejerForget_eq_rot_avg]
  refine (opNorm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ fejerIdx M,
      opNorm (((fejerA M j ^ 2 : ℝ) : ℂ) • (fejerU l w a (j : ℝ) * X * (fejerU l w a (j : ℝ))ᴴ)) =
      fejerA M j ^ 2 * opNorm X := fun j _ => by
    rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      opNorm_unitary_mul_right _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact fejerU_unitary l w a (j : ℝ)),
      opNorm_unitary_mul_left _ _ (fejerU_unitary l w a (j : ℝ))]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, fejerA_sq_sum, one_mul]

lemma qExp_fejerForget_eq_sum_kraus (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (τ X : Mat l) :
    qExp τ (fejerForget l w a M X) =
      ∑ k : Fin (8 * M + 1), qExp (fejerL l w a M k * τ * (fejerL l w a M k)ᴴ) X := by
  unfold fejerForget qExp
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(fejerL_herm l w a M k).eq,
    show τ * (fejerL l w a M k * X * fejerL l w a M k) =
      (τ * fejerL l w a M k * X) * fejerL l w a M k by simp only [mul_assoc],
    Matrix.trace_mul_comm]
  simp only [mul_assoc]

lemma qExpR_fejerForget_eq_sum_kraus (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (τ X : Mat l) :
    qExpR τ (fejerForget l w a M X) =
      ∑ k : Fin (8 * M + 1), qExpR (fejerL l w a M k * τ * (fejerL l w a M k)ᴴ) X := by
  have h := congr_arg Complex.re (qExp_fejerForget_eq_sum_kraus l w a M τ X)
  simpa [qExpR, qExp] using h

noncomputable def fejerPhi (M : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ fejerIdx M, fejerA M j ^ 2 * Real.cos ((j : ℝ) * t)

lemma fejerPhi_ofReal (M : ℕ) (t : ℝ) :
    (fejerPhi M t : ℂ) = ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by
  unfold fejerPhi
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hneg : ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) =
      ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (t : ℂ))) := by
    refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [fejerIdx, Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; refine ⟨-b, ?_, by omega⟩; simp only [fejerIdx, Finset.mem_Icc] at hb ⊢; omega
    · intro j _; rw [fejerA_neg, Int.cast_neg]; congr 2; ring
  have h2 : (2 : ℂ) * ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) * (Real.cos ((j : ℝ) * t) : ℂ) =
      (2 : ℂ) * ∑ j ∈ fejerIdx M, ((fejerA M j ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by
    conv_rhs => rw [two_mul]; arg 2; rw [hneg]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcos : Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) + Complex.exp (-(Complex.I * (j : ℂ) * (t : ℂ))) =
        (2 : ℂ) * (Real.cos ((j : ℝ) * t) : ℂ) := by
      rw [show Complex.I * (j : ℂ) * (t : ℂ) = (((j : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -((((j : ℝ) * t : ℝ) : ℂ) * Complex.I) = ((-((j : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hmul : ((fejerA M j ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) +
        ((fejerA M j ^ 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (j : ℂ) * (t : ℂ))) =
        ((fejerA M j ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) +
          Complex.exp (-(Complex.I * (j : ℂ) * (t : ℂ)))) := by ring
    rw [hmul, hcos]; ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

lemma abs_fejerPhi_sub_one_le (M : ℕ) (t : ℝ) :
    |fejerPhi M t - 1| ≤ (M : ℝ) ^ 2 * t ^ 2 / 2 := by
  have h1 : fejerPhi M t - 1 = ∑ j ∈ fejerIdx M, fejerA M j ^ 2 * (Real.cos ((j : ℝ) * t) - 1) := by
    unfold fejerPhi
    conv_lhs => arg 2; rw [← fejerA_sq_sum M]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ fejerIdx M,
      |fejerA M j ^ 2 * (Real.cos ((j : ℝ) * t) - 1)| ≤ fejerA M j ^ 2 * ((M : ℝ) ^ 2 * t ^ 2 / 2) := fun j hj => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hnn : 0 ≤ 1 - Real.cos ((j : ℝ) * t) := by linarith [Real.cos_le_one ((j : ℝ) * t)]
    rw [abs_of_nonneg hnn]
    have hcos_abs : Real.cos ((j : ℝ) * t) = Real.cos |(j : ℝ) * t| := by
      by_cases h : 0 ≤ (j : ℝ) * t
      · rw [abs_of_nonneg h]
      · push_neg at h; rw [abs_of_neg h, Real.cos_neg]
    rw [hcos_abs]
    refine (trig_one_sub_cos_le (abs_nonneg _)).trans ?_
    rw [sq_abs, mul_pow]
    have hj_le : |(j : ℝ)| ≤ (M : ℝ) := by
      simp only [fejerIdx, Finset.mem_Icc] at hj
      have h1 : -(M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have h2 : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj.2
      exact abs_le.mpr ⟨h1, h2⟩
    have hj_sq : (j : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      rw [← sq_abs (j : ℝ)]; nlinarith [abs_nonneg (j : ℝ)]
    nlinarith [sq_nonneg t]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, fejerA_sq_sum, one_mul]

lemma abs_fejerPhi_sub_fejerPhi_le (M : ℕ) (t1 t2 : ℝ) :
    |fejerPhi M t1 - fejerPhi M t2| ≤ (M : ℝ) ^ 2 * max |t1| |t2| * |t1 - t2| := by
  have h1 : fejerPhi M t1 - fejerPhi M t2 =
      ∑ j ∈ fejerIdx M, fejerA M j ^ 2 * (Real.cos ((j : ℝ) * t1) - Real.cos ((j : ℝ) * t2)) := by
    unfold fejerPhi
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ fejerIdx M,
      |fejerA M j ^ 2 * (Real.cos ((j : ℝ) * t1) - Real.cos ((j : ℝ) * t2))| ≤
      fejerA M j ^ 2 * ((M : ℝ) ^ 2 * max |t1| |t2| * |t1 - t2|) := fun j hj => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs1 : |Real.sin (((j : ℝ) * t1 + (j : ℝ) * t2) / 2)| ≤ |((j : ℝ) * t1 + (j : ℝ) * t2) / 2| :=
      Real.abs_sin_le_abs
    have hs2 : |Real.sin (((j : ℝ) * t1 - (j : ℝ) * t2) / 2)| ≤ |((j : ℝ) * t1 - (j : ℝ) * t2) / 2| :=
      Real.abs_sin_le_abs
    have hprod : 2 * |Real.sin (((j : ℝ) * t1 + (j : ℝ) * t2) / 2)| *
        |Real.sin (((j : ℝ) * t1 - (j : ℝ) * t2) / 2)| ≤
        2 * |((j : ℝ) * t1 + (j : ℝ) * t2) / 2| * |((j : ℝ) * t1 - (j : ℝ) * t2) / 2| := by
      have ha1 : 0 ≤ |Real.sin (((j : ℝ) * t1 + (j : ℝ) * t2) / 2)| := abs_nonneg _
      have ha2 : 0 ≤ |((j : ℝ) * t1 - (j : ℝ) * t2) / 2| := abs_nonneg _
      nlinarith
    refine hprod.trans ?_
    have hj_le : |(j : ℝ)| ≤ (M : ℝ) := by
      simp only [fejerIdx, Finset.mem_Icc] at hj
      exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have hj_sq : |(j : ℝ)| * |(j : ℝ)| ≤ (M : ℝ) ^ 2 := by nlinarith [abs_nonneg (j : ℝ)]
    have hsum : |((j : ℝ) * t1 + (j : ℝ) * t2) / 2| ≤ |(j : ℝ)| * max |t1| |t2| := by
      rw [show ((j : ℝ) * t1 + (j : ℝ) * t2) / 2 = (j : ℝ) * ((t1 + t2) / 2) by ring,
        abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have ht := abs_add_le t1 t2
      have hm1 := le_max_left |t1| |t2|
      have hm2 := le_max_right |t1| |t2|
      linarith
    have hdiff : |((j : ℝ) * t1 - (j : ℝ) * t2) / 2| = |(j : ℝ)| * |t1 - t2| / 2 := by
      rw [show ((j : ℝ) * t1 - (j : ℝ) * t2) / 2 = (j : ℝ) * (t1 - t2) / 2 by ring,
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hdiff]
    have hmax_nn : 0 ≤ max |t1| |t2| := le_trans (abs_nonneg t1) (le_max_left _ _)
    have h1 : 2 * |((j : ℝ) * t1 + (j : ℝ) * t2) / 2| * (|(j : ℝ)| * |t1 - t2| / 2) ≤
        2 * (|(j : ℝ)| * max |t1| |t2|) * (|(j : ℝ)| * |t1 - t2| / 2) := by
      have : 0 ≤ |(j : ℝ)| * |t1 - t2| / 2 := by positivity
      nlinarith
    refine h1.trans ?_
    have h2 : 2 * (|(j : ℝ)| * max |t1| |t2|) * (|(j : ℝ)| * |t1 - t2| / 2) =
        (|(j : ℝ)| * |(j : ℝ)|) * (max |t1| |t2| * |t1 - t2|) := by ring
    rw [h2]
    exact (mul_le_mul_of_nonneg_right hj_sq (mul_nonneg hmax_nn (abs_nonneg _))).trans_eq (by ring)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, fejerA_sq_sum, one_mul]

lemma diagU_conj_mul (l : ℕ) (a : Fin 3) (A B : Mat l) :
    (diagU l a)ᴴ * (A * B) * diagU l a =
      ((diagU l a)ᴴ * A * diagU l a) * ((diagU l a)ᴴ * B * diagU l a) := by
  calc (diagU l a)ᴴ * (A * B) * diagU l a
      = (diagU l a)ᴴ * A * 1 * B * diagU l a := by
          rw [Matrix.mul_one]; simp only [mul_assoc]
    _ = (diagU l a)ᴴ * A * (diagU l a * (diagU l a)ᴴ) * B * diagU l a := by
          rw [diagU_unitary_right]
    _ = ((diagU l a)ᴴ * A * diagU l a) * ((diagU l a)ᴴ * B * diagU l a) := by
          simp only [mul_assoc]

lemma diagU_conj_fejerForget_apply (l : ℕ) (w : X l → ℝ) (a : Fin 3) (M : ℕ) (X : Mat l) (η ζ : Cfg l) :
    ((diagU l a)ᴴ * fejerForget l w a M X * diagU l a) η ζ =
      (fejerPhi M (eigF l w η - eigF l w ζ) : ℂ) * ((diagU l a)ᴴ * X * diagU l a) η ζ := by
  rw [fejerForget_eq_rot_avg, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, fejerPhi_ofReal,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    diagU_conj_mul, diagU_conj_mul, fejerU_dag, diagU_conj_fejerU, diagU_conj_fejerU,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hre : ((fejerA M j ^ 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((j : ℝ) : ℂ) * (eigF l w η : ℂ)) *
        ((diagU l a)ᴴ * X * diagU l a) η ζ *
        Complex.exp (Complex.I * ((-(j : ℝ) : ℝ) : ℂ) * (eigF l w ζ : ℂ))) =
      ((fejerA M j ^ 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((j : ℝ) : ℂ) * (eigF l w η : ℂ)) *
         Complex.exp (Complex.I * ((-(j : ℝ) : ℝ) : ℂ) * (eigF l w ζ : ℂ))) *
        ((diagU l a)ᴴ * X * diagU l a) η ζ := by ring
  rw [hre, ← Complex.exp_add]
  refine congrArg (· * ((diagU l a)ᴴ * X * diagU l a) η ζ) ?_
  refine congrArg (((fejerA M j ^ 2 : ℝ) : ℂ) * ·) ?_
  refine congrArg Complex.exp ?_
  push_cast; ring

lemma shannon_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : ι, p i = 1) :
    -(∑ i : ι, p i * Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hy_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr hcard_pos
  have hstep : ∑ i : ι, (p i - (Fintype.card ι : ℝ)⁻¹) ≤
      ∑ i : ι, (p i * Real.log (p i) - p i * Real.log ((Fintype.card ι : ℝ)⁻¹)) :=
    Finset.sum_le_sum fun i _ => xlogx_sub_xlogy_ge (hp i) hy_pos
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hcard_pos.ne', sub_self, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul, Real.log_inv] at hstep
  linarith

lemma shannon_le_pred {M : ℕ} (hM : 1 ≤ M) (b : ℝ) (p : Fin (8 * M + 1) → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    -(∑ k : Fin (8 * M + 1), p k * Real.log (p k)) ≤
      Real.log 10 + (M : ℝ) ^ 2 * ∑ k : Fin (8 * M + 1), p k * (yGrid M k - b) ^ 2 := by
  let q : Fin (8 * M + 1) → ℝ := fun k => Real.exp (-((M : ℝ) ^ 2 * (yGrid M k - b) ^ 2))
  let Zq : ℝ := ∑ k : Fin (8 * M + 1), q k
  have hq_pos : ∀ k : Fin (8 * M + 1), 0 < q k := fun k => Real.exp_pos _
  have hZq_pos : 0 < Zq := Finset.sum_pos (fun k _ => hq_pos k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZq_le : Zq ≤ 10 := by
    let h : ℝ := 2 * Real.pi / ((8 * M + 1 : ℕ) : ℝ)
    have hD_pos : (0 : ℝ) < ((8 * M + 1 : ℕ) : ℝ) := by positivity
    have hh_pos : 0 < h := div_pos (by positivity) hD_pos
    have hMh : (2 / 3 : ℝ) ≤ (M : ℝ) * h := by
      dsimp only [h]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hD_le : ((8 * M + 1 : ℕ) : ℝ) ≤ 9 * (M : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
      rw [show (M : ℝ) * (2 * Real.pi / ((8 * M + 1 : ℕ) : ℝ)) =
          2 * Real.pi * (M : ℝ) / ((8 * M + 1 : ℕ) : ℝ) by ring,
        le_div_iff₀ hD_pos]
      nlinarith [Real.pi_gt_three, hM_pos, hD_le]
    let k0 : ℤ := ⌊b / h + 4 * (M : ℝ)⌋
    have hk0_lo : (k0 : ℝ) ≤ b / h + 4 * (M : ℝ) := Int.floor_le _
    have hk0_hi : b / h + 4 * (M : ℝ) < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
    have hexp_base : Real.exp (-(4 / 9 : ℝ)) ≤ 9 / 13 := by
      have h1 := Real.add_one_le_exp (4 / 9 : ℝ)
      rw [Real.exp_neg]
      have h2 : (13 / 9 : ℝ) ≤ Real.exp (4 / 9) := by linarith
      have h3 : (Real.exp (4 / 9))⁻¹ ≤ (13 / 9 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h2
      linarith [show (13 / 9 : ℝ)⁻¹ = 9 / 13 by norm_num]
    have hq_bd : ∀ k : Fin (8 * M + 1),
        q k ≤ if Int.natAbs ((k.val : ℤ) - k0) ≤ 1 then (1 : ℝ)
              else (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) := fun k => by
      by_cases hd : Int.natAbs ((k.val : ℤ) - k0) ≤ 1
      · rw [if_pos hd]
        dsimp only [q]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (M : ℝ), sq_nonneg (yGrid M k - b)])
      · rw [if_neg hd]
        set d : ℕ := Int.natAbs ((k.val : ℤ) - k0)
        have hd2 : 2 ≤ d := by omega
        set m : ℕ := d - 1
        have hm1 : 1 ≤ m := by omega
        have hy_eq : yGrid M k - b = h * ((k.val : ℝ) - (b / h + 4 * (M : ℝ))) := by
          unfold yGrid; dsimp only [h]; field_simp [hh_pos.ne', hD_pos.ne']; ring
        have hdist_idx : (m : ℝ) ≤ |(k.val : ℝ) - (b / h + 4 * (M : ℝ))| := by
          have hd_real : (d : ℝ) = |(k.val : ℝ) - (k0 : ℝ)| := by
            have h1 : ((d : ℕ) : ℤ) = |(k.val : ℤ) - k0| := Int.natCast_natAbs _
            have h2 := congr_arg (fun z : ℤ => (z : ℝ)) h1
            simpa [Int.cast_abs] using h2
          have htri := abs_sub_abs_le_abs_sub ((k.val : ℝ) - (k0 : ℝ)) ((b / h + 4 * (M : ℝ)) - (k0 : ℝ))
          have hsub_eq : ((k.val : ℝ) - (k0 : ℝ)) - ((b / h + 4 * (M : ℝ)) - (k0 : ℝ)) =
              (k.val : ℝ) - (b / h + 4 * (M : ℝ)) := by ring
          rw [hsub_eq] at htri
          have hfrac : |(b / h + 4 * (M : ℝ)) - (k0 : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hm_eq : (m : ℝ) = (d : ℝ) - 1 := by
            dsimp only [m]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          linarith
        have hMdist : (2 / 3 : ℝ) * (m : ℝ) ≤ (M : ℝ) * |yGrid M k - b| := by
          rw [hy_eq, abs_mul, abs_of_pos hh_pos, ← mul_assoc]
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
          nlinarith [hMh, hdist_idx, hm_nn]
        have hsq_lb : (4 / 9 : ℝ) * (m : ℝ) ≤ (M : ℝ) ^ 2 * (yGrid M k - b) ^ 2 := by
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          have hsq1 : ((2 / 3 : ℝ) * (m : ℝ)) ^ 2 ≤ ((M : ℝ) * |yGrid M k - b|) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) by positivity]
          rw [mul_pow, mul_pow, sq_abs] at hsq1
          nlinarith
        dsimp only [q]
        calc Real.exp (-((M : ℝ) ^ 2 * (yGrid M k - b) ^ 2))
            ≤ Real.exp (-((4 / 9 : ℝ) * (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-(4 / 9 : ℝ))) ^ m := by
                rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (9 / 13 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp_base m
    refine (Finset.sum_le_sum fun k _ => hq_bd k).trans ?_
    let S_near : Finset (Fin (8 * M + 1)) :=
      Finset.univ.filter (fun k : Fin (8 * M + 1) => Int.natAbs ((k.val : ℤ) - k0) ≤ 1)
    let S_pos : Finset (Fin (8 * M + 1)) :=
      Finset.univ.filter (fun k : Fin (8 * M + 1) => k0 + 2 ≤ (k.val : ℤ))
    let S_neg : Finset (Fin (8 * M + 1)) :=
      Finset.univ.filter (fun k : Fin (8 * M + 1) => (k.val : ℤ) ≤ k0 - 2)
    have hna_le1 : ∀ z : ℤ, Int.natAbs z ≤ 1 ↔ -1 ≤ z ∧ z ≤ 1 := fun z => by
      cases z with
      | ofNat n => simp
      | negSucc n => simp; omega
    have hcover : ∀ k : Fin (8 * M + 1), (if Int.natAbs ((k.val : ℤ) - k0) ≤ 1 then (1 : ℝ)
        else (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1)) =
        (if k ∈ S_near then (1 : ℝ) else 0) +
        (if k ∈ S_pos then (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) else 0) +
        (if k ∈ S_neg then (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) else 0) := fun k => by
      simp only [S_near, S_pos, S_neg, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : Int.natAbs ((k.val : ℤ) - k0) ≤ 1
      · have habs := (hna_le1 _).mp h1
        have h2 : ¬ (k0 + 2 ≤ (k.val : ℤ)) := by omega
        have h3 : ¬ ((k.val : ℤ) ≤ k0 - 2) := by omega
        simp [h1, h2, h3]
      · by_cases h2 : k0 + 2 ≤ (k.val : ℤ)
        · have h3 : ¬ ((k.val : ℤ) ≤ k0 - 2) := by omega
          simp [h1, h2, h3]
        · have h3 : (k.val : ℤ) ≤ k0 - 2 := by
            by_contra hlt
            have hle1 : Int.natAbs ((k.val : ℤ) - k0) ≤ 1 := (hna_le1 _).mpr ⟨by omega, by omega⟩
            exact h1 hle1
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun k _ => hcover k, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hnear_le : ∑ _k ∈ S_near, (1 : ℝ) ≤ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : S_near.card ≤ 3 := by
        have hinj : S_near.card ≤ (Finset.Icc (k0 - 1) (k0 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun k => (k.val : ℤ)) ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, S_near, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have habs := (hna_le1 _).mp hk
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · intro k1 _ k2 _ h; exact Fin.ext (Int.ofNat.inj h)
        have hIcc : (Finset.Icc (k0 - 1) (k0 + 1)).card = 3 := by rw [Int.card_Icc]; omega
        omega
      exact_mod_cast hcard
    have hgeom_sum : ∀ N : ℕ, ∑ m ∈ Finset.range N, (9 / 13 : ℝ) ^ m ≤ 13 / 4 := fun N => by
      have h1 := geom_sum_eq (by norm_num : (9 / 13 : ℝ) ≠ 1) N
      rw [h1]
      have h2 : ((9 / 13 : ℝ) ^ N - 1) / (9 / 13 - 1) = (13 / 4) * (1 - (9 / 13 : ℝ) ^ N) := by ring
      have hpow : (0 : ℝ) ≤ (9 / 13 : ℝ) ^ N := by positivity
      linarith
    have hpos_le : ∑ k ∈ S_pos, (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) ≤ 13 / 4 := by
      let N : ℕ := Int.natAbs k0 + (8 * M + 1) + 2
      have hle : ∑ k ∈ S_pos, (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) ≤
          ∑ m ∈ Finset.range N, (9 / 13 : ℝ) ^ m := by
        let f : Fin (8 * M + 1) → ℕ := fun k => Int.natAbs ((k.val : ℤ) - k0) - 1
        have hf_eq : ∀ k ∈ S_pos, (f k : ℤ) = (k.val : ℤ) - k0 - 1 := fun k hk => by
          simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          dsimp only [f]
          have hna : (Int.natAbs ((k.val : ℤ) - k0) : ℤ) = (k.val : ℤ) - k0 :=
            Int.natAbs_of_nonneg (by omega)
          have hge1 : 1 ≤ Int.natAbs ((k.val : ℤ) - k0) := by omega
          rw [Nat.cast_sub hge1, hna]; simp
        have hsub : S_pos.image f ⊆ Finset.range N := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          simp only [Finset.mem_range, N]
          have hfk := hf_eq k hk
          have hkl : k.val < 8 * M + 1 := k.isLt
          have hk0_ab : -(Int.natAbs k0 : ℤ) ≤ k0 := neg_le_of_abs_le (by rw [← Int.natCast_natAbs])
          omega
        have hinj : Set.InjOn f S_pos := by
          intro k1 hk1 k2 hk2 hfeq
          have h1 := hf_eq k1 hk1
          have h2 := hf_eq k2 hk2
          exact Fin.ext (by omega)
        rw [← Finset.sum_image (fun k1 hk1 k2 hk2 h => hinj hk1 hk2 h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
      exact hle.trans (hgeom_sum N)
    have hneg_le : ∑ k ∈ S_neg, (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) ≤ 13 / 4 := by
      let N : ℕ := Int.natAbs k0 + (8 * M + 1) + 2
      have hle : ∑ k ∈ S_neg, (9 / 13 : ℝ) ^ (Int.natAbs ((k.val : ℤ) - k0) - 1) ≤
          ∑ m ∈ Finset.range N, (9 / 13 : ℝ) ^ m := by
        let f : Fin (8 * M + 1) → ℕ := fun k => Int.natAbs ((k.val : ℤ) - k0) - 1
        have hf_eq : ∀ k ∈ S_neg, (f k : ℤ) = k0 - (k.val : ℤ) - 1 := fun k hk => by
          simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          dsimp only [f]
          have hna : (Int.natAbs ((k.val : ℤ) - k0) : ℤ) = k0 - (k.val : ℤ) := by
            have := Int.ofNat_natAbs_of_nonpos (show (k.val : ℤ) - k0 ≤ 0 by omega)
            omega
          have hge1 : 1 ≤ Int.natAbs ((k.val : ℤ) - k0) := by omega
          rw [Nat.cast_sub hge1, hna]; simp
        have hsub : S_neg.image f ⊆ Finset.range N := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          simp only [Finset.mem_range, N]
          have hfk := hf_eq k hk
          have hk0_ab : k0 ≤ (Int.natAbs k0 : ℤ) := by
            rw [Int.natCast_natAbs]; exact le_abs_self k0
          omega
        have hinj : Set.InjOn f S_neg := by
          intro k1 hk1 k2 hk2 hfeq
          have h1 := hf_eq k1 hk1
          have h2 := hf_eq k2 hk2
          exact Fin.ext (by omega)
        rw [← Finset.sum_image (fun k1 hk1 k2 hk2 h => hinj hk1 hk2 h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
      exact hle.trans (hgeom_sum N)
    linarith
  have hstep : ∑ k : Fin (8 * M + 1), (p k - q k / Zq) ≤
      ∑ k : Fin (8 * M + 1), (p k * Real.log (p k) - p k * Real.log (q k / Zq)) :=
    Finset.sum_le_sum fun k _ => xlogx_sub_xlogy_ge (hp k) (div_pos (hq_pos k) hZq_pos)
  have hlhs : ∑ k : Fin (8 * M + 1), (p k - q k / Zq) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_div]
    change 1 - Zq / Zq = 0
    rw [div_self hZq_pos.ne', sub_self]
  have hrhs : ∑ k : Fin (8 * M + 1), p k * Real.log (q k / Zq) =
      -(M : ℝ) ^ 2 * (∑ k : Fin (8 * M + 1), p k * (yGrid M k - b) ^ 2) - Real.log Zq := by
    have hterm : ∀ k : Fin (8 * M + 1), p k * Real.log (q k / Zq) =
        -((M : ℝ) ^ 2) * (p k * (yGrid M k - b) ^ 2) - p k * Real.log Zq := fun k => by
      rw [Real.log_div (hq_pos k).ne' hZq_pos.ne']
      dsimp only [q]; rw [Real.log_exp]; ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, one_mul]
  rw [hlhs, Finset.sum_sub_distrib, hrhs] at hstep
  have hlog_le : Real.log Zq ≤ Real.log 10 := Real.log_le_log hZq_pos hZq_le
  linarith

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

