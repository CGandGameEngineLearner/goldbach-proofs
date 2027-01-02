import Mathlib

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section MatrixTools

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def toEucCLM (A : Matrix n n ℂ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

noncomputable def opNorm (A : Matrix n n ℂ) : ℝ :=
  ‖toEucCLM A‖

lemma opNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ opNorm A :=
  norm_nonneg _

lemma toEucCLM_apply (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (toEucCLM A v).ofLp = A *ᵥ v.ofLp := rfl

lemma toEucCLM_injective : Function.Injective (toEucCLM (n := n)) := by
  intro A B h
  ext i j
  have hv := congr_fun (congr_arg WithLp.ofLp (congr_arg (fun f => f (EuclideanSpace.single j (1 : ℂ))) h)) i
  simpa [toEucCLM_apply, Matrix.mulVec_single] using hv

lemma toEucCLM_zero : toEucCLM (0 : Matrix n n ℂ) = 0 := by
  ext v i; simp [toEucCLM_apply]

lemma toEucCLM_one : toEucCLM (1 : Matrix n n ℂ) = ContinuousLinearMap.id ℂ _ := by
  ext v i; simp [toEucCLM_apply]

lemma toEucCLM_add (A B : Matrix n n ℂ) :
    toEucCLM (A + B) = toEucCLM A + toEucCLM B := by
  ext v i; simp [toEucCLM_apply, Matrix.add_mulVec]

lemma toEucCLM_sub (A B : Matrix n n ℂ) :
    toEucCLM (A - B) = toEucCLM A - toEucCLM B := by
  ext v i; simp [toEucCLM_apply, Matrix.sub_mulVec]

lemma toEucCLM_smul (c : ℂ) (A : Matrix n n ℂ) :
    toEucCLM (c • A) = c • toEucCLM A := by
  ext v i; simp [toEucCLM_apply, Matrix.smul_mulVec]

lemma toEucCLM_mul (A B : Matrix n n ℂ) :
    toEucCLM (A * B) = (toEucCLM A).comp (toEucCLM B) := by
  ext v i; simp [toEucCLM_apply, Matrix.mulVec_mulVec]

lemma toEucCLM_pow (A : Matrix n n ℂ) (k : ℕ) :
    toEucCLM (A ^ k) = (toEucCLM A) ^ k := by
  induction k with
  | zero => exact toEucCLM_one
  | succ k ih =>
    rw [pow_succ, pow_succ, toEucCLM_mul, ih]; rfl

lemma toEucCLM_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    toEucCLM (∑ i ∈ s, f i) = ∑ i ∈ s, toEucCLM (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact toEucCLM_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, toEucCLM_add, ih]

lemma opNorm_zero : opNorm (0 : Matrix n n ℂ) = 0 := by
  simp [opNorm, toEucCLM_zero]

lemma opNorm_add_le (A B : Matrix n n ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [toEucCLM_add]; exact norm_add_le _ _

lemma opNorm_sub_le (A B : Matrix n n ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [toEucCLM_sub]; exact norm_sub_le _ _

lemma opNorm_smul (c : ℂ) (A : Matrix n n ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm; rw [toEucCLM_smul, norm_smul]

lemma opNorm_mul_le (A B : Matrix n n ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [toEucCLM_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _

lemma opNorm_pow_le (A : Matrix n n ℂ) (k : ℕ) : opNorm (A ^ k) ≤ opNorm A ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [toEucCLM_one, ContinuousLinearMap.id_apply, one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (opNorm_nonneg A))

lemma norm_mulVec_le_opNorm (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ‖toEucCLM A v‖ ≤ opNorm A * ‖v‖ :=
  ContinuousLinearMap.le_opNorm _ v

lemma opNorm_le_of_mulVec {A : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ n, ‖toEucCLM A v‖ ≤ C * ‖v‖) : opNorm A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

lemma opNorm_one_le : opNorm (1 : Matrix n n ℂ) ≤ 1 := by
  refine opNorm_le_of_mulVec zero_le_one fun v => ?_
  rw [toEucCLM_one, ContinuousLinearMap.id_apply, one_mul]

lemma norm_entry_le_opNorm (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ opNorm A := by
  have h1 : ‖(toEucCLM A (EuclideanSpace.single j (1 : ℂ))).ofLp i‖ ≤
      ‖toEucCLM A (EuclideanSpace.single j (1 : ℂ))‖ :=
    PiLp.norm_apply_le _ i
  have h2 : (toEucCLM A (EuclideanSpace.single j (1 : ℂ))).ofLp i = A i j := by
    simp [toEucCLM_apply, Matrix.mulVec_single]
  have h3 := norm_mulVec_le_opNorm A (EuclideanSpace.single j (1 : ℂ))
  have h4 : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ n)‖ = 1 := by
    simp
  rw [h2] at h1
  rw [h4, mul_one] at h3
  exact h1.trans h3

lemma inner_toEucCLM_eq (A : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    inner ℂ u (toEucCLM A v) = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma inner_toEucCLM_adjoint (A : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    inner ℂ (toEucCLM Aᴴ u) v = inner ℂ u (toEucCLM A v) := by
  rw [inner_toEucCLM_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star (Aᴴ *ᵥ u.ofLp) ⬝ᵥ v.ofLp = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

lemma opNorm_conjTranspose (A : Matrix n n ℂ) : opNorm Aᴴ = opNorm A := by
  have hle : ∀ B : Matrix n n ℂ, opNorm Bᴴ ≤ opNorm B := fun B => by
    refine opNorm_le_of_mulVec (opNorm_nonneg B) fun v => ?_
    by_cases hv : toEucCLM Bᴴ v = 0
    · rw [hv, norm_zero]; exact mul_nonneg (opNorm_nonneg B) (norm_nonneg v)
    · have hpos : 0 < ‖toEucCLM Bᴴ v‖ := norm_pos_iff.mpr hv
      have hsq : ‖toEucCLM Bᴴ v‖ ^ 2 ≤ opNorm B * ‖toEucCLM Bᴴ v‖ * ‖v‖ := by
        have h1 : ‖toEucCLM Bᴴ v‖ ^ 2 = ‖inner ℂ (toEucCLM Bᴴ v) (toEucCLM Bᴴ v)‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow]
          simp
        rw [h1, inner_toEucCLM_adjoint]
        have h2 := norm_mulVec_le_opNorm B (toEucCLM Bᴴ v)
        calc ‖inner ℂ v (toEucCLM B (toEucCLM Bᴴ v))‖
            ≤ ‖v‖ * ‖toEucCLM B (toEucCLM Bᴴ v)‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (opNorm B * ‖toEucCLM Bᴴ v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = opNorm B * ‖toEucCLM Bᴴ v‖ * ‖v‖ := by ring
      nlinarith
  exact le_antisymm (hle A) (by simpa [Matrix.conjTranspose_conjTranspose] using hle Aᴴ)

lemma opNorm_unitary_mul_left (U A : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    opNorm (U * A) = opNorm A := by
  have hiso : ∀ v : EuclideanSpace ℂ n, ‖toEucCLM U v‖ = ‖v‖ := fun v => by
    have hsq : ‖toEucCLM U v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ((‖toEucCLM U v‖ ^ 2 : ℝ) : ℂ) = inner ℂ (toEucCLM U v) (toEucCLM U v) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      apply Complex.ofReal_injective
      rw [h1, h2, ← inner_toEucCLM_adjoint, ← ContinuousLinearMap.comp_apply, ← toEucCLM_mul,
        hU, toEucCLM_one, ContinuousLinearMap.id_apply]
    nlinarith [norm_nonneg (toEucCLM U v), norm_nonneg v]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_mulVec (opNorm_nonneg A) fun v => ?_
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, hiso]
    exact norm_mulVec_le_opNorm A v
  · refine opNorm_le_of_mulVec (opNorm_nonneg (U * A)) fun v => ?_
    rw [← hiso (toEucCLM A v), ← ContinuousLinearMap.comp_apply, ← toEucCLM_mul]
    exact norm_mulVec_le_opNorm (U * A) v

lemma opNorm_unitary_mul_right (A U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    opNorm (A * U) = opNorm A := by
  rw [← opNorm_conjTranspose, Matrix.conjTranspose_mul, opNorm_unitary_mul_left _ _ (by
    rw [Matrix.conjTranspose_conjTranspose]; exact hU), opNorm_conjTranspose]

lemma opNorm_diagonal_le (d : n → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    opNorm (Matrix.diagonal d) ≤ C := by
  refine opNorm_le_of_mulVec hC fun v => ?_
  have hsq : ‖toEucCLM (Matrix.diagonal d) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(Matrix.diagonal d *ᵥ v.ofLp) i‖ ^ 2 ≤ C ^ 2 * ‖v.ofLp i‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (toEucCLM (Matrix.diagonal d) v), mul_nonneg hC (norm_nonneg v)]

lemma opNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [opNorm_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (opNorm_add_le _ _).trans (by linarith)

lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  RCLike.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

noncomputable def hermFuncC {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (Matrix.diagonal (fun i => f (hA.eigenvalues i)))

noncomputable def hermFunc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℂ :=
  hermFuncC hA (fun x => (f x : ℂ))

lemma hermFuncC_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) :
    hermFuncC hA f =
      (hA.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun i => f (hA.eigenvalues i)) *
        (star (hA.eigenvectorUnitary : Matrix n n ℂ)) := rfl

lemma hermFuncC_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℂ) :
    hermFuncC hA f * hermFuncC hA g = hermFuncC hA (fun x => f x * g x) := by
  unfold hermFuncC
  rw [← map_mul, Matrix.diagonal_mul_diagonal]

lemma hermFuncC_add {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℂ) :
    hermFuncC hA f + hermFuncC hA g = hermFuncC hA (fun x => f x + g x) := by
  unfold hermFuncC
  rw [← map_add]
  congr 1; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

lemma hermFuncC_sub {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℂ) :
    hermFuncC hA f - hermFuncC hA g = hermFuncC hA (fun x => f x - g x) := by
  unfold hermFuncC
  rw [← map_sub]
  congr 1; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

lemma hermFuncC_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℂ) (f : ℝ → ℂ) :
    c • hermFuncC hA f = hermFuncC hA (fun x => c * f x) := by
  unfold hermFuncC
  rw [← map_smul]
  congr 1; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

lemma hermFuncC_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hermFuncC hA (fun _ => (1 : ℂ)) = 1 := by
  unfold hermFuncC
  rw [Matrix.diagonal_one, map_one]

lemma hermFuncC_id {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hermFuncC hA (fun x => (x : ℂ)) = A :=
  hA.spectral_theorem.symm

lemma hermFuncC_pow {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    hermFuncC hA (fun x => (x : ℂ) ^ k) = A ^ k := by
  induction k with
  | zero => simp [hermFuncC_one]
  | succ k ih =>
    calc hermFuncC hA (fun x => (x : ℂ) ^ (k + 1))
        = hermFuncC hA (fun x => (x : ℂ) ^ k * (x : ℂ)) := rfl
      _ = hermFuncC hA (fun x => (x : ℂ) ^ k) * hermFuncC hA (fun x => (x : ℂ)) :=
            (hermFuncC_mul hA _ _).symm
      _ = A ^ k * A := by rw [ih, hermFuncC_id]
      _ = A ^ (k + 1) := (pow_succ A k).symm

lemma hermFuncC_conjTranspose {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) :
    (hermFuncC hA f)ᴴ = hermFuncC hA (fun x => star (f x)) := by
  change star (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (Matrix.diagonal (fun i => f (hA.eigenvalues i)))) = _
  rw [← map_star]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal_apply]
  · have hji : j ≠ i := Ne.symm h
    simp [Matrix.diagonal_apply, h, hji]

lemma hermFunc_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFunc hA f).IsHermitian := by
  change (hermFuncC hA (fun x => (f x : ℂ)))ᴴ = hermFuncC hA (fun x => (f x : ℂ))
  rw [hermFuncC_conjTranspose]
  exact congrArg (hermFuncC hA) (funext fun x => by simp)

lemma hermFuncC_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) :
    (hermFuncC hA f).trace = ∑ i, f (hA.eigenvalues i) := by
  rw [hermFuncC_eq, Matrix.trace_mul_cycle]
  have hu : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hu, Matrix.one_mul, Matrix.trace_diagonal]

lemma hermFuncC_mulVec_eigenvectorBasis {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) (j : n) :
    hermFuncC hA f *ᵥ ⇑(hA.eigenvectorBasis j) = f (hA.eigenvalues j) • ⇑(hA.eigenvectorBasis j) := by
  rw [hermFuncC_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hA.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single, mul_one]
  have hsing : Pi.single j (f (hA.eigenvalues j)) = f (hA.eigenvalues j) • Pi.single j (1 : ℂ) := by
    ext k; by_cases hk : k = j <;> simp [Pi.single_apply, hk]
  rw [hsing, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec]

lemma hermFuncC_opNorm_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ‖f (hA.eigenvalues i)‖ ≤ C) : opNorm (hermFuncC hA f) ≤ C := by
  rw [hermFuncC_eq]
  have hu1 : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.mul_assoc, opNorm_unitary_mul_left _ _ hu1]
  have hu3 : (star (hA.eigenvectorUnitary : Matrix n n ℂ)) * (star (hA.eigenvectorUnitary : Matrix n n ℂ))ᴴ = 1 := by
    change (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]; exact hu1
  rw [opNorm_unitary_mul_right _ _ hu3]
  exact opNorm_diagonal_le _ hC hf

lemma hermFunc_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (hermFunc hA f).PosSemidef := by
  rw [hermFunc, hermFuncC_eq]
  have hd : (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => ofReal_nonneg_complex (hf i)
  exact hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n ℂ)

lemma hermFuncC_congr {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℂ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hermFuncC hA f = hermFuncC hA g := by
  unfold hermFuncC
  congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, h]

lemma hermFuncC_commute_of_commute {A B : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ)
    (hAB : A * B = B * A) : hermFuncC hA f * B = B * hermFuncC hA f := by
  let S : Finset ℝ := Finset.univ.image hA.eigenvalues
  let p : Polynomial ℂ :=
    ∑ r ∈ S, Polynomial.C (f r) * ∏ s ∈ S.erase r,
      Polynomial.C (((r - s : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (s : ℂ))
  have hp_eval : ∀ r ∈ S, Polynomial.eval (r : ℂ) p = f r := by
    intro r hr
    change Polynomial.evalRingHom (r : ℂ) p = f r
    dsimp only [p]
    rw [map_sum]
    rw [Finset.sum_eq_single r]
    · rw [map_mul, map_prod]
      have hprod : ∏ s ∈ S.erase r, Polynomial.evalRingHom (r : ℂ)
          (Polynomial.C (((r - s : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (s : ℂ))) = 1 := by
        refine Finset.prod_eq_one fun s hs => ?_
        have hne : r ≠ s := (Finset.mem_erase.mp hs).1.symm
        have hsub : ((r - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
        simp only [map_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
        rw [← Complex.ofReal_sub]
        exact inv_mul_cancel₀ hsub
      rw [hprod, mul_one]; simp
    · intro t ht htr
      rw [map_mul, map_prod]
      have hr_mem : r ∈ S.erase t := Finset.mem_erase.mpr ⟨htr.symm, hr⟩
      have hzero : ∏ s ∈ S.erase t, Polynomial.evalRingHom (r : ℂ)
          (Polynomial.C (((t - s : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (s : ℂ))) = 0 :=
        Finset.prod_eq_zero hr_mem (by simp)
      rw [hzero, mul_zero]
    · intro hnr; exact absurd hr hnr
  have haeval : Polynomial.aeval A p = hermFuncC hA f := by
    have hdiag : ∀ q : Polynomial ℂ,
        Polynomial.aeval A q = hermFuncC hA (fun x => Polynomial.eval (x : ℂ) q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 =>
        rw [map_add, hp1, hp2, hermFuncC_add]
        congr 1; funext x; simp
      | monomial k a =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, ← hermFuncC_pow hA k, hermFuncC_smul]
        congr 1; funext x; simp [Polynomial.eval_monomial]
    rw [hdiag p]
    refine hermFuncC_congr hA fun i => ?_
    exact hp_eval (hA.eigenvalues i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [← haeval]
  have hcomm_pow : ∀ k : ℕ, A ^ k * B = B * A ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hcomm_poly : ∀ q : Polynomial ℂ, Polynomial.aeval A q * B = B * Polynomial.aeval A q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 =>
      rw [map_add, Matrix.add_mul, Matrix.mul_add, hp1, hp2]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hcomm_pow k]
  exact hcomm_poly p

noncomputable def matExp (A : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (A ^ k) i j

lemma matExp_summable_entry (A : Matrix n n ℂ) (i j : n) :
    Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹) * (A ^ k) i j := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => opNorm A ^ k / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial (opNorm A)) fun k => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_entry_le_opNorm (A ^ k) i j).trans (opNorm_pow_le A k))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma matExp_summable_norm_entry (A : Matrix n n ℂ) (i j : n) :
    Summable fun k : ℕ => ‖((k.factorial : ℂ)⁻¹) * (A ^ k) i j‖ :=
  (matExp_summable_entry A i j).norm

lemma commute_binom {A B : Matrix n n ℂ} (hAB : A * B = B * A) (m : ℕ) :
    (A + B) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ k * B ^ (m - k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcomm_B : ∀ k : ℕ, B ^ k * A = A * B ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [pow_succ, Matrix.mul_assoc, ← hAB, ← Matrix.mul_assoc, ihk, Matrix.mul_assoc]
    rw [pow_succ, ih, Matrix.mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ k * B ^ (m - k)) * A =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ (k + 1) * B ^ (m - k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_assoc, hcomm_B (m - k), ← Matrix.mul_assoc, ← pow_succ]
    have h2 : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ k * B ^ (m - k)) * B =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ k * B ^ (m + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ, Nat.sub_add_comm hkm]
    rw [h1, h2]
    have hsplit : ∑ k ∈ Finset.range (m + 1 + 1), ((m + 1).choose k : ℂ) • (A ^ k * B ^ (m + 1 - k)) =
        (1 : ℂ) • (A ^ 0 * B ^ (m + 1)) +
        (∑ k ∈ Finset.range m, ((m.choose k : ℂ) + (m.choose (k + 1) : ℂ)) • (A ^ (k + 1) * B ^ (m - k))) +
        (1 : ℂ) • (A ^ (m + 1) * B ^ 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
        Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
      abel
    have hleft : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ (k + 1) * B ^ (m - k)) =
        (∑ k ∈ Finset.range m, (m.choose k : ℂ) • (A ^ (k + 1) * B ^ (m - k))) +
        (1 : ℂ) • (A ^ (m + 1) * B ^ 0) := by
      rw [Finset.sum_range_succ]; simp
    have hright : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) • (A ^ k * B ^ (m + 1 - k)) =
        (1 : ℂ) • (A ^ 0 * B ^ (m + 1)) +
        (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℂ) • (A ^ (k + 1) * B ^ (m - k))) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hsplit, hleft, hright]
    simp_rw [add_smul, Finset.sum_add_distrib]
    abel

lemma matExp_add_of_commute {A B : Matrix n n ℂ} (hAB : A * B = B * A) :
    matExp (A + B) = matExp A * matExp B := by
  ext i j
  change ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) * ((A + B) ^ m) i j =
    ∑ r : n, (∑' a : ℕ, ((a.factorial : ℂ)⁻¹) * (A ^ a) i r) *
      (∑' b : ℕ, ((b.factorial : ℂ)⁻¹) * (B ^ b) r j)
  have hprod : ∀ r : n,
      (∑' a : ℕ, ((a.factorial : ℂ)⁻¹) * (A ^ a) i r) *
        (∑' b : ℕ, ((b.factorial : ℂ)⁻¹) * (B ^ b) r j) =
      ∑' m : ℕ, ∑ k ∈ Finset.range (m + 1),
        (((k.factorial : ℂ)⁻¹) * (A ^ k) i r) * ((((m - k).factorial : ℂ)⁻¹) * (B ^ (m - k)) r j) := by
    intro r
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (matExp_summable_norm_entry A i r) (matExp_summable_norm_entry B r j)]
    refine tsum_congr fun m => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (f := fun p : ℕ × ℕ => (((p.1.factorial : ℂ)⁻¹) * (A ^ p.1) i r) *
        (((p.2.factorial : ℂ)⁻¹) * (B ^ p.2) r j)) m]
  simp_rw [hprod]
  have hsum_m : ∀ r : n, Summable fun m : ℕ => ∑ k ∈ Finset.range (m + 1),
      (((k.factorial : ℂ)⁻¹) * (A ^ k) i r) * ((((m - k).factorial : ℂ)⁻¹) * (B ^ (m - k)) r j) := by
    intro r
    refine Summable.of_norm_bounded (g := fun m : ℕ => (opNorm A + opNorm B) ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial (opNorm A + opNorm B)) fun m => ?_
    have hbinom_real : ∀ (x y : ℝ) (d : ℕ),
        (x + y) ^ d = ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ k * y ^ (d - k)) := by
      intro x y d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
        have h1 : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ k * y ^ (d - k)) * x =
            ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ (k + 1) * y ^ (d - k)) :=
          Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
        have h2 : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ k * y ^ (d - k)) * y =
            ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ k * y ^ (d + 1 - k)) :=
          Finset.sum_congr rfl fun k hk => by
            have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Nat.sub_add_comm hkd, pow_succ]; ring
        rw [h1, h2]
        have hsplit : ∑ k ∈ Finset.range (d + 1 + 1), ((d + 1).choose k : ℝ) * (x ^ k * y ^ (d + 1 - k)) =
            1 * (x ^ 0 * y ^ (d + 1)) +
            (∑ k ∈ Finset.range d, ((d.choose k : ℝ) + (d.choose (k + 1) : ℝ)) * (x ^ (k + 1) * y ^ (d - k))) +
            1 * (x ^ (d + 1) * y ^ 0) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
            Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
          ring
        have hleft : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ (k + 1) * y ^ (d - k)) =
            (∑ k ∈ Finset.range d, (d.choose k : ℝ) * (x ^ (k + 1) * y ^ (d - k))) +
            1 * (x ^ (d + 1) * y ^ 0) := by
          rw [Finset.sum_range_succ]; simp
        have hright : ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (x ^ k * y ^ (d + 1 - k)) =
            1 * (x ^ 0 * y ^ (d + 1)) +
            (∑ k ∈ Finset.range d, (d.choose (k + 1) : ℝ) * (x ^ (k + 1) * y ^ (d - k))) := by
          rw [Finset.sum_range_succ']; simp [add_comm]
        rw [hsplit, hleft, hright]
        simp_rw [add_mul, Finset.sum_add_distrib]
        ring
    calc ‖∑ k ∈ Finset.range (m + 1),
            (((k.factorial : ℂ)⁻¹) * (A ^ k) i r) * ((((m - k).factorial : ℂ)⁻¹) * (B ^ (m - k)) r j)‖
        ≤ ∑ k ∈ Finset.range (m + 1),
            ‖(((k.factorial : ℂ)⁻¹) * (A ^ k) i r) * ((((m - k).factorial : ℂ)⁻¹) * (B ^ (m - k)) r j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            ((k.factorial : ℝ)⁻¹ * opNorm A ^ k) * (((m - k).factorial : ℝ)⁻¹ * opNorm B ^ (m - k)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left ((norm_entry_le_opNorm (A ^ k) i r).trans (opNorm_pow_le A k))
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left ((norm_entry_le_opNorm (B ^ (m - k)) r j).trans (opNorm_pow_le B (m - k)))
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (opNorm_nonneg A) k))
      _ = (opNorm A + opNorm B) ^ m / (m.factorial : ℝ) := by
          rw [hbinom_real (opNorm A) (opNorm B) m, Finset.sum_div]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
          have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hmk0 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
          field_simp [hm0, hk0, hmk0]
          linear_combination (opNorm A ^ k * opNorm B ^ (m - k)) * hch.symm
  rw [← Summable.tsum_finsetSum fun r _ => hsum_m r]
  refine tsum_congr fun m => ?_
  rw [commute_binom hAB m, Matrix.sum_apply, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hch : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hcoeff : ((m.factorial : ℂ)⁻¹) * (m.choose k : ℂ) =
      ((k.factorial : ℂ)⁻¹) * (((m - k).factorial : ℂ)⁻¹) := by
    field_simp [hm0, hk0, hmk0]
    linear_combination hch
  calc ((m.factorial : ℂ)⁻¹) * ((m.choose k : ℂ) * ((A ^ k) i r * (B ^ (m - k)) r j))
      = (((m.factorial : ℂ)⁻¹) * (m.choose k : ℂ)) * ((A ^ k) i r * (B ^ (m - k)) r j) := by ring
    _ = (((k.factorial : ℂ)⁻¹) * (((m - k).factorial : ℂ)⁻¹)) * ((A ^ k) i r * (B ^ (m - k)) r j) := by
        rw [hcoeff]
    _ = (((k.factorial : ℂ)⁻¹) * (A ^ k) i r) * ((((m - k).factorial : ℂ)⁻¹) * (B ^ (m - k)) r j) := by ring

lemma matExp_eq_hermFuncC {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ) :
    matExp (z • A) = hermFuncC hA (fun x => Complex.exp (z * (x : ℂ))) := by
  ext i j
  change ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * ((z • A) ^ k) i j = _
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hpow : ∀ k : ℕ, ((z • A) ^ k) i j =
      ∑ m : n, U i m * (z * (hA.eigenvalues m : ℂ)) ^ k * (star U) m j := by
    intro k
    have h1 : (z • A) ^ k = hermFuncC hA (fun x => (z * (x : ℂ)) ^ k) := by
      rw [smul_pow, ← hermFuncC_pow hA k, hermFuncC_smul]
      congr 1; funext x; rw [mul_pow]
    rw [h1, hermFuncC_eq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_diagonal]
  simp_rw [hpow, Finset.mul_sum]
  have hs : ∀ m : n, Summable fun k : ℕ =>
      ((k.factorial : ℂ)⁻¹) * (U i m * (z * (hA.eigenvalues m : ℂ)) ^ k * (star U) m j) := by
    intro m
    have h0 := (NormedSpace.expSeries_div_summable (z * (hA.eigenvalues m : ℂ))).mul_left (U i m * (star U) m j)
    refine h0.congr fun k => ?_
    rw [div_eq_inv_mul]; ring
  rw [Summable.tsum_finsetSum fun m _ => hs m, hermFuncC_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_diagonal]
  have hterm : (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * (U i m * (z * (hA.eigenvalues m : ℂ)) ^ k * (star U) m j)) =
      fun k : ℕ => (U i m * (star U) m j) * ((z * (hA.eigenvalues m : ℂ)) ^ k / (k.factorial : ℂ)) := by
    funext k; rw [div_eq_inv_mul]; ring
  have hexp : (∑' k : ℕ, (z * (hA.eigenvalues m : ℂ)) ^ k / (k.factorial : ℂ)) =
      Complex.exp (z * (hA.eigenvalues m : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hterm, tsum_mul_left, hexp]; ring

lemma opNorm_le_of_hermitian_eigs {A : Matrix n n ℂ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ i, |hA.eigenvalues i| ≤ C) : opNorm A ≤ C := by
  rw [← hermFuncC_id hA]
  refine hermFuncC_opNorm_le hA (fun x => (x : ℂ)) hC fun i => ?_
  simpa [Complex.norm_real, Real.norm_eq_abs] using he i

lemma opNorm_posSemidef_le_of_le_one {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (h1 : (1 - A).PosSemidef) : opNorm A ≤ 1 := by
  refine opNorm_le_of_hermitian_eigs hA.isHermitian zero_le_one fun i => ?_
  have hge := hA.eigenvalues_nonneg i
  have hle : hA.isHermitian.eigenvalues i ≤ 1 := by
    have hq := h1.re_dotProduct_nonneg (hA.isHermitian.eigenvectorBasis i).ofLp
    have hmul : (1 - A) *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
        (1 - (hA.isHermitian.eigenvalues i : ℂ)) • (hA.isHermitian.eigenvectorBasis i).ofLp := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA.isHermitian.mulVec_eigenvectorBasis,
        RCLike.real_smul_eq_coe_smul (K := ℂ), sub_smul, one_smul]
      rfl
    rw [hmul, dotProduct_smul, smul_eq_mul] at hq
    have hnorm : star (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hA.isHermitian.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [hnorm, mul_one] at hq
    change 0 ≤ (1 - (hA.isHermitian.eigenvalues i : ℂ)).re at hq
    simp at hq; linarith
  rw [abs_of_nonneg hge]; exact hle

lemma proj_eigs_zero_or_one {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (i : n) :
    hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  have hv : P *ᵥ (hP.eigenvectorBasis i).ofLp =
      (hP.eigenvalues i : ℂ) • (hP.eigenvectorBasis i).ofLp := by
    have hm := hP.mulVec_eigenvectorBasis i
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hm
    exact hm
  have h2v : (P * P) *ᵥ (hP.eigenvectorBasis i).ofLp =
      ((hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ)) • (hP.eigenvectorBasis i).ofLp := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
  rw [hP2, hv] at h2v
  have hne : (hP.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h0
    have hn := hP.eigenvectorBasis.orthonormal.1 i
    have : ‖hP.eigenvectorBasis i‖ = 0 := by
      rw [norm_eq_zero]; ext a; exact congr_fun h0 a
    linarith
  have hreq := congr_arg Complex.re (smul_left_injective ℂ hne h2v)
  simp at hreq
  have hfac : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

structure IsDensity (ρ : Matrix n n ℂ) : Prop where
  psd : ρ.PosSemidef
  tr_one : ρ.trace = 1

lemma IsDensity.hermitian {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) : ρ.IsHermitian :=
  hρ.psd.isHermitian

lemma IsDensity.eigs_nonneg {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) (i : n) :
    0 ≤ hρ.hermitian.eigenvalues i :=
  hρ.psd.eigenvalues_nonneg i

lemma IsDensity.sum_eigs_eq_one {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    ∑ i, hρ.hermitian.eigenvalues i = 1 := by
  have ht := hρ.hermitian.trace_eq_sum_eigenvalues
  rw [hρ.tr_one] at ht
  have hre := congr_arg Complex.re ht
  simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at hre
  exact hre.symm

lemma IsDensity.eigs_le_one {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) (i : n) :
    hρ.hermitian.eigenvalues i ≤ 1 := by
  rw [← hρ.sum_eigs_eq_one]
  exact Finset.single_le_sum (fun j _ => hρ.eigs_nonneg j) (Finset.mem_univ i)

lemma IsDensity.unitary_conj {ρ U : Matrix n n ℂ} (hρ : IsDensity ρ) (hU : Uᴴ * U = 1) :
    IsDensity (U * ρ * Uᴴ) := by
  refine ⟨hρ.psd.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, hρ.tr_one]

lemma IsDensity.convex_comb {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ρ : ι → Matrix n n ℂ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) (hρ : ∀ k ∈ s, IsDensity (ρ k)) :
    IsDensity (∑ k ∈ s, (w k : ℂ) • ρ k) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.posSemidef_sum s fun k hk => ?_
    exact (hρ k hk).psd.smul (ofReal_nonneg_complex (hw k hk))
  · rw [Matrix.trace_sum]
    have htr : ∑ k ∈ s, ((w k : ℂ) • ρ k).trace = ∑ k ∈ s, (w k : ℂ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Matrix.trace_smul, (hρ k hk).tr_one, smul_eq_mul, mul_one]
    rw [htr, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

noncomputable def qExp (ρ A : Matrix n n ℂ) : ℂ := (ρ * A).trace

noncomputable def qExpR (ρ A : Matrix n n ℂ) : ℝ := (ρ * A).trace.re

lemma trace_eq_sum_inner_basis (B : Matrix n n ℂ) (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    B.trace = ∑ i, inner ℂ (b i) (toEucCLM B (b i)) := by
  let L : Module.End ℂ (EuclideanSpace ℂ n) := Matrix.toEuclideanLin B
  have h1 : B.trace = LinearMap.trace ℂ (EuclideanSpace ℂ n) L := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun n ℂ).toBasis L]
    congr 1; ext i j
    simp [L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  rw [h1, LinearMap.trace_eq_matrix_trace ℂ b.toBasis L]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

lemma qExp_eq_sum_eigs {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (A : Matrix n n ℂ) :
    qExp ρ A = ∑ i, (hρ.eigenvalues i : ℂ) *
      inner ℂ (hρ.eigenvectorBasis i) (toEucCLM A (hρ.eigenvectorBasis i)) := by
  unfold qExp
  rw [Matrix.trace_mul_comm, trace_eq_sum_inner_basis (A * ρ) hρ.eigenvectorBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEucCLM_mul, ContinuousLinearMap.comp_apply]
  have heig : toEucCLM ρ (hρ.eigenvectorBasis i) = (hρ.eigenvalues i : ℂ) • hρ.eigenvectorBasis i := by
    ext j
    have hm := congr_fun (hρ.mulVec_eigenvectorBasis i) j
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hm
    exact hm
  rw [heig, map_smul, inner_smul_right]

lemma qExp_hermitian_im_zero {ρ A : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    (qExp ρ A).im = 0 := by
  rw [qExp_eq_sum_eigs hρ A, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have him : (inner ℂ (hρ.eigenvectorBasis i) (toEucCLM A (hρ.eigenvectorBasis i))).im = 0 := by
    have hconj : (starRingEnd ℂ) (inner ℂ (hρ.eigenvectorBasis i) (toEucCLM A (hρ.eigenvectorBasis i))) =
        inner ℂ (hρ.eigenvectorBasis i) (toEucCLM A (hρ.eigenvectorBasis i)) := by
      rw [inner_conj_symm, ← inner_toEucCLM_adjoint, hA.eq]
    have h1 := congr_arg Complex.im hconj
    rw [Complex.conj_im] at h1; linarith
  simp [Complex.mul_im, him]

lemma qExp_eq_ofReal_qExpR {ρ A : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    qExp ρ A = (qExpR ρ A : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [qExp_hermitian_im_zero hρ hA]

lemma qExpR_nonneg_of_posSemidef {ρ A : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ qExpR ρ A := by
  unfold qExpR
  change 0 ≤ (qExp ρ A).re
  rw [qExp_eq_sum_eigs hρ.isHermitian A, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hre : 0 ≤ (inner ℂ (hρ.isHermitian.eigenvectorBasis i)
      (toEucCLM A (hρ.isHermitian.eigenvectorBasis i))).re := by
    rw [inner_toEucCLM_eq]
    exact hA.re_dotProduct_nonneg _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hρ.eigenvalues_nonneg i) hre

lemma qExpR_mono {ρ A B : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hAB : (B - A).PosSemidef) :
    qExpR ρ A ≤ qExpR ρ B := by
  have h := qExpR_nonneg_of_posSemidef hρ hAB
  unfold qExpR at h ⊢
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma norm_qExp_le_opNorm {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) (A : Matrix n n ℂ) :
    ‖qExp ρ A‖ ≤ opNorm A := by
  rw [qExp_eq_sum_eigs hρ.hermitian A]
  calc ‖∑ i, (hρ.hermitian.eigenvalues i : ℂ) *
        inner ℂ (hρ.hermitian.eigenvectorBasis i) (toEucCLM A (hρ.hermitian.eigenvectorBasis i))‖
      ≤ ∑ i, ‖(hρ.hermitian.eigenvalues i : ℂ) *
          inner ℂ (hρ.hermitian.eigenvectorBasis i) (toEucCLM A (hρ.hermitian.eigenvectorBasis i))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, hρ.hermitian.eigenvalues i * opNorm A := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ.eigs_nonneg i)]
        refine mul_le_mul_of_nonneg_left ?_ (hρ.eigs_nonneg i)
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (hρ.hermitian.eigenvectorBasis i)
          (toEucCLM A (hρ.hermitian.eigenvectorBasis i))
        have hmv := norm_mulVec_le_opNorm A (hρ.hermitian.eigenvectorBasis i)
        have hunit := hρ.hermitian.eigenvectorBasis.orthonormal.1 i
        rw [hunit, one_mul] at hcs
        rw [hunit, mul_one] at hmv
        exact hcs.trans hmv
    _ = (∑ i, hρ.hermitian.eigenvalues i) * opNorm A := (Finset.sum_mul _ _ _).symm
    _ = opNorm A := by rw [hρ.sum_eigs_eq_one, one_mul]

lemma abs_qExpR_le_opNorm {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) (A : Matrix n n ℂ) :
    |qExpR ρ A| ≤ opNorm A :=
  (Complex.abs_re_le_norm (qExp ρ A)).trans (norm_qExp_le_opNorm hρ A)

lemma qExp_cauchy_schwarz {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (A B : Matrix n n ℂ) :
    ‖qExp ρ (A * B)‖ ^ 2 ≤ qExpR ρ (A * Aᴴ) * qExpR ρ (Bᴴ * B) := by
  have h1 : qExp ρ (A * B) = ∑ i, (hρ.isHermitian.eigenvalues i : ℂ) *
      inner ℂ (toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i))
        (toEucCLM B (hρ.isHermitian.eigenvectorBasis i)) := by
    rw [qExp_eq_sum_eigs hρ.isHermitian (A * B)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, inner_toEucCLM_adjoint]
  have hA : qExpR ρ (A * Aᴴ) = ∑ i, hρ.isHermitian.eigenvalues i *
      ‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 := by
    change (qExp ρ (A * Aᴴ)).re = _
    rw [qExp_eq_sum_eigs hρ.isHermitian (A * Aᴴ), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, ← inner_toEucCLM_adjoint,
      inner_self_eq_norm_sq_to_K]
    change ((hρ.isHermitian.eigenvalues i : ℂ) *
      ((‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖ : ℂ) ^ 2)).re = _
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hB : qExpR ρ (Bᴴ * B) = ∑ i, hρ.isHermitian.eigenvalues i *
      ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 := by
    change (qExp ρ (Bᴴ * B)).re = _
    rw [qExp_eq_sum_eigs hρ.isHermitian (Bᴴ * B), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toEucCLM_mul, ContinuousLinearMap.comp_apply, ← inner_toEucCLM_adjoint,
      Matrix.conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]
    change ((hρ.isHermitian.eigenvalues i : ℂ) *
      ((‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖ : ℂ) ^ 2)).re = _
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [h1, hA, hB]
  have hnorm : ‖∑ i, (hρ.isHermitian.eigenvalues i : ℂ) *
      inner ℂ (toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i))
        (toEucCLM B (hρ.isHermitian.eigenvectorBasis i))‖ ≤
      ∑ i, (Real.sqrt (hρ.isHermitian.eigenvalues i) *
          ‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖) *
        (Real.sqrt (hρ.isHermitian.eigenvalues i) *
          ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖) := by
    calc _ ≤ ∑ i, ‖(hρ.isHermitian.eigenvalues i : ℂ) *
          inner ℂ (toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i))
            (toEucCLM B (hρ.isHermitian.eigenvectorBasis i))‖ := norm_sum_le _ _
      _ ≤ ∑ i, hρ.isHermitian.eigenvalues i *
          (‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖ *
           ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ.eigenvalues_nonneg i)]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (hρ.eigenvalues_nonneg i)
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsq : Real.sqrt (hρ.isHermitian.eigenvalues i) ^ 2 = hρ.isHermitian.eigenvalues i :=
            Real.sq_sqrt (hρ.eigenvalues_nonneg i)
          calc hρ.isHermitian.eigenvalues i *
                (‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖ *
                 ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖)
              = Real.sqrt (hρ.isHermitian.eigenvalues i) ^ 2 *
                  (‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖ *
                   ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖) := by rw [hsq]
            _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun i => Real.sqrt (hρ.isHermitian.eigenvalues i) * ‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖)
    (fun i => Real.sqrt (hρ.isHermitian.eigenvalues i) * ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖)
  have hsq1 : (∑ i, (Real.sqrt (hρ.isHermitian.eigenvalues i) *
      ‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖) ^ 2) =
      ∑ i, hρ.isHermitian.eigenvalues i * ‖toEucCLM Aᴴ (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hρ.eigenvalues_nonneg i)]
  have hsq2 : (∑ i, (Real.sqrt (hρ.isHermitian.eigenvalues i) *
      ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖) ^ 2) =
      ∑ i, hρ.isHermitian.eigenvalues i * ‖toEucCLM B (hρ.isHermitian.eigenvectorBasis i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hρ.eigenvalues_nonneg i)]
  rw [hsq1, hsq2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

lemma qExp_cauchy_schwarz_sqrt {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (A B : Matrix n n ℂ) :
    ‖qExp ρ (A * B)‖ ≤ Real.sqrt (qExpR ρ (A * Aᴴ)) * Real.sqrt (qExpR ρ (Bᴴ * B)) := by
  have h1 := qExp_cauchy_schwarz hρ A B
  have hA : 0 ≤ qExpR ρ (A * Aᴴ) := qExpR_nonneg_of_posSemidef hρ (Matrix.posSemidef_self_mul_conjTranspose A)
  have hB : 0 ≤ qExpR ρ (Bᴴ * B) := qExpR_nonneg_of_posSemidef hρ (Matrix.posSemidef_conjTranspose_mul_self B)
  have hsq : ‖qExp ρ (A * B)‖ ^ 2 ≤ (Real.sqrt (qExpR ρ (A * Aᴴ)) * Real.sqrt (qExpR ρ (Bᴴ * B))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; exact h1
  nlinarith [norm_nonneg (qExp ρ (A * B)),
    mul_nonneg (Real.sqrt_nonneg (qExpR ρ (A * Aᴴ))) (Real.sqrt_nonneg (qExpR ρ (Bᴴ * B)))]

lemma qExpR_sq_le {ρ A : Matrix n n ℂ} (hρ : IsDensity ρ) (hA : A.IsHermitian) :
    (qExpR ρ A) ^ 2 ≤ qExpR ρ (A * A) := by
  have hcs := qExp_cauchy_schwarz hρ.psd 1 A
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mul, hA.eq] at hcs
  have h1 : qExpR ρ 1 = 1 := by
    unfold qExpR; rw [Matrix.mul_one, hρ.tr_one]; simp
  rw [h1, one_mul] at hcs
  have habs : (qExpR ρ A) ^ 2 ≤ ‖qExp ρ A‖ ^ 2 :=
    by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact habs.trans hcs

end MatrixTools

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
