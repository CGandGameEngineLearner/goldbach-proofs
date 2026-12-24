import Mathlib

/-!
# Unconditional Lieb Concavity Theorem and Matrix Functional Calculus

Self-contained, fully verified formalization of:
1. Scalar Klein and logarithmic inequalities.
2. Hermitian/real-symmetric matrix functional calculus (`cfc`) eigenvector toolkit.
3. Hansen-Pedersen operator Jensen inequality for matrix logarithm (from Mathlib `CFC.concaveOn_log`).
4. Effros joint operator concavity of the logarithm perspective and joint convexity of quantum
   relative entropy via Kronecker products.
5. Matrix Klein inequality and Tropp variational proof of full unconditional Lieb Concavity Theorem
   (both complex Hermitian and real symmetric forms), plus trace-exponential monotonicity and
   finite weighted Lieb-Jensen inequality.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker BigOperators

namespace MatrixBernstein

/-! ## Section 1: Scalar Elementary Inequalities -/

/-- Scalar Klein inequality: `0 ≤ y log y - y log b - y + b` for `y, b > 0`. -/
lemma scalar_klein_ineq {y b : ℝ} (hy : 0 < y) (hb : 0 < b) :
    0 ≤ y * Real.log y - y * Real.log b - y + b := by
  have h1 : Real.log (b / y) ≤ b / y - 1 := Real.log_le_sub_one_of_pos (div_pos hb hy)
  rw [Real.log_div hb.ne' hy.ne'] at h1
  have h2 : y * (Real.log b - Real.log y) ≤ y * (b / y - 1) :=
    mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : y * (b / y - 1) = b - y := by field_simp
  linarith

/-- Scalar inequality `Real.log (1 + x) ≤ x` for `0 ≤ x`. -/
lemma scalar_log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

lemma isHermitian_smul_real {n : Type*} (r : ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

lemma isHermitian_finset_sum {ι n : Type*} (s : Finset ι) {f : ι → Matrix n n ℝ}
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## Section 2: Eigenvector Functional Calculus Toolkit -/

section CFCUtils

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If `w` is an eigenvector of Hermitian `A` with real eigenvalue `μ`, then
`cfc f A *ᵥ w = (f μ : 𝕜) • w` for any function `f : ℝ → ℝ`. -/
lemma cfc_mulVec_of_mulVec_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {w : n → 𝕜} {μ : ℝ} (hw : A *ᵥ w = (μ : 𝕜) • w) :
    cfc f A *ᵥ w = (f μ : 𝕜) • w := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  set y : n → 𝕜 := (star U) *ᵥ w
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U] using hA.spectral_theorem
  have hdiag_y : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ y = (μ : 𝕜) • y := by
    have h1 : (star U) *ᵥ (A *ᵥ w) = (μ : 𝕜) • y := by
      rw [hw, Matrix.mulVec_smul]
    rw [hspec] at h1
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h1
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.mul_assoc, hUU, Matrix.one_mulVec, y] using h1
  have hfdiag_y : Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ y = (f μ : 𝕜) • y := by
    ext i
    have hi := congr_fun hdiag_y i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
    by_cases hy : y i = 0
    · simp [hy]
    · have heq : (hA.eigenvalues i : 𝕜) = (μ : 𝕜) := mul_right_cancel₀ hy hi
      have heq_real : hA.eigenvalues i = μ := RCLike.ofReal_injective heq
      rw [heq_real]
  calc (U * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) * star U) *ᵥ w
      = U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ y) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc, y]
    _ = U *ᵥ ((f μ : 𝕜) • y) := by rw [hfdiag_y]
    _ = (f μ : 𝕜) • (U *ᵥ y) := by rw [Matrix.mulVec_smul]
    _ = (f μ : 𝕜) • w := by
        have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        simp [y, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]

lemma cfc_mulVec_eigenvectorBasis {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (j : n) :
    cfc f A *ᵥ ⇑(hA.eigenvectorBasis j) = (f (hA.eigenvalues j) : 𝕜) • ⇑(hA.eigenvectorBasis j) := by
  apply cfc_mulVec_of_mulVec_eq hA f
  simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j

/-- Two matrices that agree on an orthonormal basis of `EuclideanSpace 𝕜 n` are equal. -/
lemma eq_of_mulVec_orthonormalBasis {M N : Matrix n n 𝕜}
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n))
    (h : ∀ j, M *ᵥ ⇑(b j) = N *ᵥ ⇑(b j)) : M = N := by
  apply Matrix.toEuclideanLin.injective
  apply b.toBasis.ext
  intro j
  apply WithLp.ofLp_injective 2
  simpa using h j

lemma isHermitian_cfc {A : Matrix n n 𝕜} (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  exact h

lemma trace_cfc_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i : n, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_apply]

lemma cfc_posSemidef_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues : n → 𝕜)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact RCLike.ofReal_nonneg.mpr (hf i)
  simpa [Matrix.star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n 𝕜)

lemma cfc_posDef_of_pos {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues : n → 𝕜)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact RCLike.ofReal_pos.mpr (hf i)
  have hu : IsUnit (hA.eigenvectorUnitary : Matrix n n 𝕜) := Unitary.isUnit_coe
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff hu |>.mpr hd

lemma cfc_le_cfc_of_eig {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff]
  have hsub : cfc g A - cfc f A = cfc (fun x => g x - f x) A := by
    rw [hA.cfc_eq g, hA.cfc_eq f, hA.cfc_eq (fun x => g x - f x)]
    simp only [Matrix.IsHermitian.cfc, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  exact cfc_posSemidef_of_nonneg hA (fun x => g x - f x) (fun i => sub_nonneg.mpr (hfg i))

lemma cfc_exp_posDef {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (cfc Real.exp A).PosDef :=
  cfc_posDef_of_pos hA Real.exp (fun i => Real.exp_pos (hA.eigenvalues i))

lemma cfc_mul_cfc_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A := by
  apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
  intro j
  rw [← Matrix.mulVec_mulVec, cfc_mulVec_eigenvectorBasis hA g j, Matrix.mulVec_smul,
    cfc_mulVec_eigenvectorBasis hA f j, cfc_mulVec_eigenvectorBasis hA (fun x => f x * g x) j,
    smul_smul, ← RCLike.ofReal_mul, mul_comm (f _)]

lemma cfc_comp_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f (cfc g A) = cfc (f ∘ g) A := by
  apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
  intro j
  have h1 := cfc_mulVec_of_mulVec_eq (isHermitian_cfc g) f (cfc_mulVec_eigenvectorBasis hA g j)
  rw [h1, cfc_mulVec_eigenvectorBasis hA (f ∘ g) j]
  rfl

lemma cfc_log_cfc_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc Real.log (cfc Real.exp A) = A := by
  rw [cfc_comp_eq hA Real.log Real.exp]
  apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
  intro j
  rw [cfc_mulVec_eigenvectorBasis hA (Real.log ∘ Real.exp) j]
  simp only [Function.comp_apply, Real.log_exp]
  simpa [RCLike.real_smul_eq_coe_smul] using (hA.mulVec_eigenvectorBasis j).symm

lemma cfc_exp_cfc_log {A : Matrix n n 𝕜} (hA : A.PosDef) :
    cfc Real.exp (cfc Real.log A) = A := by
  rw [cfc_comp_eq hA.isHermitian Real.exp Real.log]
  apply eq_of_mulVec_orthonormalBasis hA.isHermitian.eigenvectorBasis
  intro j
  rw [cfc_mulVec_eigenvectorBasis hA.isHermitian (Real.exp ∘ Real.log) j]
  simp only [Function.comp_apply, Real.exp_log (hA.eigenvalues_pos j)]
  simpa [RCLike.real_smul_eq_coe_smul] using (hA.isHermitian.mulVec_eigenvectorBasis j).symm

/-- Unitary conjugation commutes with `cfc` for Hermitian matrices. -/
lemma cfc_unitary_conj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (S : Matrix.unitaryGroup n 𝕜) (f : ℝ → ℝ) :
    cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) =
      (S : Matrix n n 𝕜)ᴴ * cfc f A * (S : Matrix n n 𝕜) := by
  have hSh : ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hS1 : (S : Matrix n n 𝕜) * (S : Matrix n n 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self S
  have hS2 : (S : Matrix n n 𝕜)ᴴ * (S : Matrix n n 𝕜) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self S
  suffices h : (S : Matrix n n 𝕜) * cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) *
      (S : Matrix n n 𝕜)ᴴ = cfc f A by
    calc cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜))
        = (S : Matrix n n 𝕜)ᴴ * ((S : Matrix n n 𝕜) *
            cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) * (S : Matrix n n 𝕜)ᴴ) *
            (S : Matrix n n 𝕜) := by
          calc cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜))
              = 1 * cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) * 1 := by
                simp
            _ = ((S : Matrix n n 𝕜)ᴴ * (S : Matrix n n 𝕜)) *
                  cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) *
                  ((S : Matrix n n 𝕜)ᴴ * (S : Matrix n n 𝕜)) := by
                rw [hS2]
            _ = _ := by simp [Matrix.mul_assoc]
      _ = (S : Matrix n n 𝕜)ᴴ * cfc f A * (S : Matrix n n 𝕜) := by rw [h]
  apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
  intro j
  set v : n → 𝕜 := ⇑(hA.eigenvectorBasis j)
  have hAv : A *ᵥ v = (hA.eigenvalues j : 𝕜) • v := by
    simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
  have heig : ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) *ᵥ ((S : Matrix n n 𝕜)ᴴ *ᵥ v) =
      (hA.eigenvalues j : 𝕜) • ((S : Matrix n n 𝕜)ᴴ *ᵥ v) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hS1, Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul]
  have hcfc := cfc_mulVec_of_mulVec_eq hSh f heig
  calc ((S : Matrix n n 𝕜) * cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) *
        (S : Matrix n n 𝕜)ᴴ) *ᵥ v
      = (S : Matrix n n 𝕜) *ᵥ (cfc f ((S : Matrix n n 𝕜)ᴴ * A * (S : Matrix n n 𝕜)) *ᵥ
          ((S : Matrix n n 𝕜)ᴴ *ᵥ v)) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (S : Matrix n n 𝕜) *ᵥ ((f (hA.eigenvalues j) : 𝕜) • ((S : Matrix n n 𝕜)ᴴ *ᵥ v)) := by
        rw [hcfc]
    _ = (f (hA.eigenvalues j) : 𝕜) • (((S : Matrix n n 𝕜) * (S : Matrix n n 𝕜)ᴴ) *ᵥ v) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = (f (hA.eigenvalues j) : 𝕜) • v := by rw [hS1, Matrix.one_mulVec]
    _ = cfc f A *ᵥ v := (cfc_mulVec_eigenvectorBasis hA f j).symm

/-- Block-diagonal functional calculus on `m ⊕ m`. -/
lemma cfc_fromBlocks_diag {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hZ : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.eq, hB.eq]
  -- Check agreement on all vectors by checking `Sum.elim u 0` and `Sum.elim 0 v`.
  suffices hmul : ∀ w : m ⊕ m → 𝕜,
      cfc f (Matrix.fromBlocks A 0 0 B) *ᵥ w =
        Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) *ᵥ w by
    ext i j
    have h := congr_fun (hmul (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using h
  have hleft : ∀ u : m → 𝕜,
      cfc f (Matrix.fromBlocks A 0 0 B) *ᵥ Sum.elim u (0 : m → 𝕜) =
        Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) *ᵥ Sum.elim u (0 : m → 𝕜) := by
    intro u
    have hbasis : ∀ j : m,
        cfc f (Matrix.fromBlocks A 0 0 B) *ᵥ Sum.elim ⇑(hA.eigenvectorBasis j) (0 : m → 𝕜) =
          Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) *ᵥ
            Sum.elim ⇑(hA.eigenvectorBasis j) (0 : m → 𝕜) := by
      intro j
      have heig : Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim ⇑(hA.eigenvectorBasis j) (0 : m → 𝕜) =
          (hA.eigenvalues j : 𝕜) • Sum.elim ⇑(hA.eigenvectorBasis j) (0 : m → 𝕜) := by
        rw [Matrix.fromBlocks_mulVec]
        simp only [Matrix.zero_mulVec, add_zero, zero_add]
        ext x
        cases x with
        | inl i =>
          have h1 : A *ᵥ ⇑(hA.eigenvectorBasis j) =
              (hA.eigenvalues j : 𝕜) • ⇑(hA.eigenvectorBasis j) := by
            simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
          simpa using congr_fun h1 i
        | inr i => simp
      rw [cfc_mulVec_of_mulVec_eq hZ f heig, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      ext x
      cases x with
      | inl i =>
        have h1 := congr_fun (cfc_mulVec_eigenvectorBasis hA f j) i
        simpa using h1.symm
      | inr i => simp
    have hu : (WithLp.toLp 2 u : EuclideanSpace 𝕜 m) =
        ∑ j : m, (hA.eigenvectorBasis.repr (WithLp.toLp 2 u) j) • hA.eigenvectorBasis j :=
      (hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 u)).symm
    have hu' : u = ∑ j : m, (hA.eigenvectorBasis.repr (WithLp.toLp 2 u) j) •
        ⇑(hA.eigenvectorBasis j) := by
      have := congrArg WithLp.ofLp hu
      simpa using this
    have hsum : Sum.elim u (0 : m → 𝕜) =
        ∑ j : m, (hA.eigenvectorBasis.repr (WithLp.toLp 2 u) j) •
          Sum.elim ⇑(hA.eigenvectorBasis j) (0 : m → 𝕜) := by
      conv_lhs => rw [hu']
      ext x
      cases x with
      | inl i =>
        simp only [Sum.elim_inl, Finset.sum_apply, Pi.smul_apply]
      | inr i =>
        simp only [Sum.elim_inr, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_zero,
          Finset.sum_const_zero]
    rw [hsum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis j]
  have hright : ∀ v : m → 𝕜,
      cfc f (Matrix.fromBlocks A 0 0 B) *ᵥ Sum.elim (0 : m → 𝕜) v =
        Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) *ᵥ Sum.elim (0 : m → 𝕜) v := by
    intro v
    have hbasis : ∀ j : m,
        cfc f (Matrix.fromBlocks A 0 0 B) *ᵥ Sum.elim (0 : m → 𝕜) ⇑(hB.eigenvectorBasis j) =
          Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) *ᵥ
            Sum.elim (0 : m → 𝕜) ⇑(hB.eigenvectorBasis j) := by
      intro j
      have heig : Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → 𝕜) ⇑(hB.eigenvectorBasis j) =
          (hB.eigenvalues j : 𝕜) • Sum.elim (0 : m → 𝕜) ⇑(hB.eigenvectorBasis j) := by
        rw [Matrix.fromBlocks_mulVec]
        simp only [Matrix.zero_mulVec, add_zero, zero_add]
        ext x
        cases x with
        | inl i => simp
        | inr i =>
          have h1 : B *ᵥ ⇑(hB.eigenvectorBasis j) =
              (hB.eigenvalues j : 𝕜) • ⇑(hB.eigenvectorBasis j) := by
            simpa [RCLike.real_smul_eq_coe_smul] using hB.mulVec_eigenvectorBasis j
          simpa using congr_fun h1 i
      rw [cfc_mulVec_of_mulVec_eq hZ f heig, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      ext x
      cases x with
      | inl i => simp
      | inr i =>
        have h1 := congr_fun (cfc_mulVec_eigenvectorBasis hB f j) i
        simpa using h1.symm
    have hv : (WithLp.toLp 2 v : EuclideanSpace 𝕜 m) =
        ∑ j : m, (hB.eigenvectorBasis.repr (WithLp.toLp 2 v) j) • hB.eigenvectorBasis j :=
      (hB.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)).symm
    have hv' : v = ∑ j : m, (hB.eigenvectorBasis.repr (WithLp.toLp 2 v) j) •
        ⇑(hB.eigenvectorBasis j) := by
      have := congrArg WithLp.ofLp hv
      simpa using this
    have hsum : Sum.elim (0 : m → 𝕜) v =
        ∑ j : m, (hB.eigenvectorBasis.repr (WithLp.toLp 2 v) j) •
          Sum.elim (0 : m → 𝕜) ⇑(hB.eigenvectorBasis j) := by
      conv_lhs => rw [hv']
      ext x
      cases x with
      | inl i =>
        simp only [Sum.elim_inl, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_zero,
          Finset.sum_const_zero]
      | inr i =>
        simp only [Sum.elim_inr, Finset.sum_apply, Pi.smul_apply]
    rw [hsum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis j]
  intro w
  have hw : w = Sum.elim (w ∘ Sum.inl) (0 : m → 𝕜) + Sum.elim (0 : m → 𝕜) (w ∘ Sum.inr) := by
    ext x
    cases x <;> simp
  rw [hw, Matrix.mulVec_add, Matrix.mulVec_add, hleft, hright]

/-- Pinching/isometry functional calculus identity: if `Vᴴ * V = 1`, `P = V * Vᴴ`, and
`M = P * Z * P + (1 - P) * Z * (1 - P)`, then `Vᴴ * cfc f M * V = cfc f (Vᴴ * Z * V)`. -/
lemma cfc_isometry_pinch {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    {Z : Matrix k k 𝕜} (hZ : Z.IsHermitian) {V : Matrix k m 𝕜} (hV : Vᴴ * V = 1) (f : ℝ → ℝ) :
    let P : Matrix k k 𝕜 := V * Vᴴ
    let M : Matrix k k 𝕜 := P * Z * P + (1 - P) * Z * (1 - P)
    Vᴴ * cfc f M * V = cfc f (Vᴴ * Z * V) := by
  intro P M
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [P, Matrix.conjTranspose_mul]
  have h1P_herm : (1 - P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
  have hM_herm : M.IsHermitian := by
    have h1 : (P * Z * P)ᴴ = P * Z * P := by
      rw [Matrix.conjTranspose_mul (P * Z) P, Matrix.conjTranspose_mul P Z,
        hP_herm.eq, hZ.eq]
      simp only [P, Matrix.mul_assoc]
    have h2 : ((1 - P) * Z * (1 - P))ᴴ = (1 - P) * Z * (1 - P) := by
      rw [Matrix.conjTranspose_mul ((1 - P) * Z) (1 - P), Matrix.conjTranspose_mul (1 - P) Z,
        h1P_herm.eq, hZ.eq, Matrix.mul_assoc]
    rw [Matrix.IsHermitian]
    calc Mᴴ = (P * Z * P)ᴴ + ((1 - P) * Z * (1 - P))ᴴ := Matrix.conjTranspose_add _ _
      _ = M := by rw [h1, h2]
  have hA_herm : (Vᴴ * Z * V).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hZ.eq, Matrix.mul_assoc]
  have hPV : P * V = V := by
    simp only [P, Matrix.mul_assoc, hV, Matrix.mul_one]
  have h1PV : (1 - P) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
  apply eq_of_mulVec_orthonormalBasis hA_herm.eigenvectorBasis
  intro j
  set u : m → 𝕜 := ⇑(hA_herm.eigenvectorBasis j)
  have hAu : (Vᴴ * Z * V) *ᵥ u = (hA_herm.eigenvalues j : 𝕜) • u := by
    simpa [RCLike.real_smul_eq_coe_smul] using hA_herm.mulVec_eigenvectorBasis j
  have hMVu : M *ᵥ (V *ᵥ u) = (hA_herm.eigenvalues j : 𝕜) • (V *ᵥ u) := by
    have hM1 : M * V = V * (Vᴴ * Z * V) := by
      simp only [M, Matrix.add_mul, Matrix.mul_assoc, h1PV, Matrix.mul_zero, add_zero, hPV]
      simp only [P, Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, hM1, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul]
  have hcfcM := cfc_mulVec_of_mulVec_eq hM_herm f hMVu
  calc (Vᴴ * cfc f M * V) *ᵥ u
      = Vᴴ *ᵥ (cfc f M *ᵥ (V *ᵥ u)) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Vᴴ *ᵥ ((f (hA_herm.eigenvalues j) : 𝕜) • (V *ᵥ u)) := by rw [hcfcM]
    _ = (f (hA_herm.eigenvalues j) : 𝕜) • ((Vᴴ * V) *ᵥ u) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = (f (hA_herm.eigenvalues j) : 𝕜) • u := by rw [hV, Matrix.one_mulVec]
    _ = cfc f (Vᴴ * Z * V) *ᵥ u := (cfc_mulVec_eigenvectorBasis hA_herm f j).symm

end CFCUtils

/-! ## Section 3: Complex Quantum Relative Entropy and Unconditional Lieb Concavity -/

section CStarLogBridge

open scoped Matrix.Norms.L2Operator

/-- Operator concavity of `cfc Real.log` on positive definite complex matrices,
transferred directly from Mathlib `CFC.concaveOn_log`. -/
lemma cfc_log_concave_complex {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    t • cfc Real.log A + s • cfc Real.log B ≤ cfc Real.log (t • A + s • B) := by
  have h := CFC.concaveOn_log (A := Matrix k k ℂ).2
    hA.isStrictlyPositive hB.isStrictlyPositive ht hs hts
  simpa only [CFC.log] using h

/-- Operator monotonicity of `cfc Real.log` on positive definite complex matrices,
transferred directly from Mathlib `CFC.log_le_log`. -/
lemma cfc_log_le_cfc_log_complex {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.PosDef) (hAB : A ≤ B) :
    cfc Real.log A ≤ cfc Real.log B := by
  have h := CFC.log_le_log (A := Matrix k k ℂ) hAB hA.isStrictlyPositive
  simpa only [CFC.log] using h

end CStarLogBridge

section ComplexLieb

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Hansen-Pedersen Operator Jensen Inequality for matrix logarithm on `Matrix k k ℂ`:
if `Z > 0` and `Vᴴ * V = 1`, then `Vᴴ * cfc Real.log Z * V ≤ cfc Real.log (Vᴴ * Z * V)`. -/
lemma operator_jensen_log_complex {k : Type*} [Fintype k] [DecidableEq k]
    {Z : Matrix k k ℂ} (hZ : Z.PosDef) {V : Matrix k m ℂ} (hV : Vᴴ * V = 1) :
    Vᴴ * cfc Real.log Z * V ≤ cfc Real.log (Vᴴ * Z * V) := by
  set P : Matrix k k ℂ := V * Vᴴ
  set S : Matrix k k ℂ := (2 : ℝ) • P - 1
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [P, Matrix.conjTranspose_mul]
  have hP_sq : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V Vᴴ, hV, Matrix.one_mul]
  have hS_herm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hP_herm.eq]
  have hS_sq : S * S = 1 := by
    have hsmul : (2 : ℝ) • P = (2 : ℂ) • P := by
      ext i j; simp
    simp only [S, hsmul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP_sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hS_mem : S ∈ Matrix.unitaryGroup k ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hS_herm]
    exact hS_sq
  set Su : Matrix.unitaryGroup k ℂ := ⟨S, hS_mem⟩
  -- Key algebraic identity: `(1/2) Z + (1/2) Sᴴ Z S = P Z P + (1 - P) Z (1 - P)`.
  have hpinch : ∀ X : Matrix k k ℂ,
      (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (Sᴴ * X * S) = P * X * P + (1 - P) * X * (1 - P) := by
    intro X
    rw [hS_herm]
    have hS2 : S = (2 : ℂ) • P - 1 := by ext i j; simp [S]
    have hhalf : ∀ Y : Matrix k k ℂ, (1 / 2 : ℝ) • Y = ((1 / 2 : ℂ)) • Y := by
      intro Y; ext i j; simp
    rw [hhalf X, hhalf (S * X * S), hS2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- `Sᴴ * Z * S` is positive definite.
  have hSZS_pos : (Sᴴ * Z * S).PosDef := by
    have hunit : IsUnit S := ⟨⟨S, S, hS_sq, hS_sq⟩, rfl⟩
    have hunit' : IsUnit Sᴴ := hS_herm.symm ▸ hunit
    simpa [Matrix.star_eq_conjTranspose, hS_herm] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit').mpr hZ
  have hconc := cfc_log_concave_complex hZ hSZS_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlogS : cfc Real.log (Sᴴ * Z * S) = Sᴴ * cfc Real.log Z * S := by
    simpa [Su] using cfc_unitary_conj hZ.isHermitian Su Real.log
  rw [hlogS, hpinch (cfc Real.log Z), hpinch Z] at hconc
  rw [Matrix.le_iff] at hconc ⊢
  have hconj := hconc.conjTranspose_mul_mul_same V
  have hPV : P * V = V := by simp only [P, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hVhP : Vᴴ * P = Vᴴ := by
    simp only [P, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have h1PV : (1 - P) * V = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
  have hLHS : Vᴴ * (P * cfc Real.log Z * P + (1 - P) * cfc Real.log Z * (1 - P)) * V =
      Vᴴ * cfc Real.log Z * V := by
    rw [Matrix.mul_add, Matrix.add_mul]
    have hzero : Vᴴ * ((1 - P) * cfc Real.log Z * (1 - P)) * V = 0 := by
      simp [Matrix.mul_assoc, h1PV]
    rw [hzero, add_zero]
    calc Vᴴ * (P * cfc Real.log Z * P) * V
        = (Vᴴ * P) * cfc Real.log Z * (P * V) := by simp [Matrix.mul_assoc]
      _ = Vᴴ * cfc Real.log Z * V := by rw [hVhP, hPV]
  have hRHS : Vᴴ * cfc Real.log (P * Z * P + (1 - P) * Z * (1 - P)) * V =
      cfc Real.log (Vᴴ * Z * V) := by
    simpa [P] using cfc_isometry_pinch hZ.isHermitian hV Real.log
  have hsub : Vᴴ * (cfc Real.log (P * Z * P + (1 - P) * Z * (1 - P)) -
        (P * cfc Real.log Z * P + (1 - P) * cfc Real.log Z * (1 - P))) * V =
      cfc Real.log (Vᴴ * Z * V) - Vᴴ * cfc Real.log Z * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hRHS, hLHS]
  rwa [hsub] at hconj

/-- The logarithm perspective `W^{1/2} log(W^{-1/2} X W^{-1/2}) W^{1/2}` using `cfc`. -/
noncomputable def logPersp (X W : Matrix m m ℂ) : Matrix m m ℂ :=
  cfc Real.sqrt W * cfc Real.log (cfc (fun x => (Real.sqrt x)⁻¹) W * X *
    cfc (fun x => (Real.sqrt x)⁻¹) W) * cfc Real.sqrt W

lemma cfc_invSqrt_mul_sqrt {W : Matrix m m ℂ} (hW : W.PosDef) :
    cfc (fun x => (Real.sqrt x)⁻¹) W * cfc Real.sqrt W = 1 := by
  rw [cfc_mul_cfc_eq hW.isHermitian]
  apply eq_of_mulVec_orthonormalBasis hW.isHermitian.eigenvectorBasis
  intro j
  rw [cfc_mulVec_eigenvectorBasis hW.isHermitian]
  have hpos : Real.sqrt (hW.isHermitian.eigenvalues j) ≠ 0 :=
    (Real.sqrt_pos.mpr (hW.eigenvalues_pos j)).ne'
  simp [inv_mul_cancel₀ hpos]

lemma cfc_sqrt_mul_invSqrt {W : Matrix m m ℂ} (hW : W.PosDef) :
    cfc Real.sqrt W * cfc (fun x => (Real.sqrt x)⁻¹) W = 1 := by
  rw [cfc_mul_cfc_eq hW.isHermitian]
  apply eq_of_mulVec_orthonormalBasis hW.isHermitian.eigenvectorBasis
  intro j
  rw [cfc_mulVec_eigenvectorBasis hW.isHermitian]
  have hpos : Real.sqrt (hW.isHermitian.eigenvalues j) ≠ 0 :=
    (Real.sqrt_pos.mpr (hW.eigenvalues_pos j)).ne'
  simp [mul_inv_cancel₀ hpos]

lemma cfc_sqrt_mul_sqrt {W : Matrix m m ℂ} (hW : W.PosDef) :
    cfc Real.sqrt W * cfc Real.sqrt W = W := by
  rw [cfc_mul_cfc_eq hW.isHermitian]
  apply eq_of_mulVec_orthonormalBasis hW.isHermitian.eigenvectorBasis
  intro j
  rw [cfc_mulVec_eigenvectorBasis hW.isHermitian]
  rw [Real.mul_self_sqrt (hW.eigenvalues_pos j).le]
  simpa [RCLike.real_smul_eq_coe_smul] using (hW.isHermitian.mulVec_eigenvectorBasis j).symm

/-- Effros joint operator concavity of the logarithm perspective `(X, W) ↦ logPersp X W`. -/
lemma logPersp_joint_concave_complex {X₁ X₂ W₁ W₂ : Matrix m m ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    t • logPersp X₁ W₁ + s • logPersp X₂ W₂ ≤ logPersp (t • X₁ + s • X₂) (t • W₁ + s • W₂) := by
  set X : Matrix m m ℂ := t • X₁ + s • X₂
  set W : Matrix m m ℂ := t • W₁ + s • W₂
  have hW : W.PosDef := (hW₁.smul ht).add (hW₂.smul hs)
  set Wsq := cfc Real.sqrt W
  set Winv := cfc (fun x => (Real.sqrt x)⁻¹) W
  set W₁sq := cfc Real.sqrt W₁
  set W₁inv := cfc (fun x => (Real.sqrt x)⁻¹) W₁
  set W₂sq := cfc Real.sqrt W₂
  set W₂inv := cfc (fun x => (Real.sqrt x)⁻¹) W₂
  have hWsq_h : Wsqᴴ = Wsq := (isHermitian_cfc Real.sqrt).eq
  have hWinv_h : Winvᴴ = Winv := (isHermitian_cfc _).eq
  have hW₁sq_h : W₁sqᴴ = W₁sq := (isHermitian_cfc Real.sqrt).eq
  have hW₁inv_h : W₁invᴴ = W₁inv := (isHermitian_cfc _).eq
  have hW₂sq_h : W₂sqᴴ = W₂sq := (isHermitian_cfc Real.sqrt).eq
  have hW₂inv_h : W₂invᴴ = W₂inv := (isHermitian_cfc _).eq
  set V₁ : Matrix m m ℂ := Real.sqrt t • (W₁sq * Winv)
  set V₂ : Matrix m m ℂ := Real.sqrt s • (W₂sq * Winv)
  set V : Matrix (m ⊕ m) m ℂ := Matrix.fromRows V₁ V₂
  have hV_conj : Vᴴ = Matrix.fromCols V₁ᴴ V₂ᴴ := by
    ext i j
    cases j <;> simp [V, Matrix.conjTranspose_apply]
  have hV_iso : Vᴴ * V = 1 := by
    rw [hV_conj, Matrix.fromCols_mul_fromRows]
    have h1 : V₁ᴴ * V₁ = t • (Winv * W₁ * Winv) := by
      simp only [V₁, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
        hW₁sq_h, hWinv_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht.le]
      congr 1
      calc Winv * W₁sq * (W₁sq * Winv)
          = Winv * (W₁sq * W₁sq) * Winv := by simp [Matrix.mul_assoc]
        _ = Winv * W₁ * Winv := by rw [cfc_sqrt_mul_sqrt hW₁]
    have h2 : V₂ᴴ * V₂ = s • (Winv * W₂ * Winv) := by
      simp only [V₂, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
        hW₂sq_h, hWinv_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs.le]
      congr 1
      calc Winv * W₂sq * (W₂sq * Winv)
          = Winv * (W₂sq * W₂sq) * Winv := by simp [Matrix.mul_assoc]
        _ = Winv * W₂ * Winv := by rw [cfc_sqrt_mul_sqrt hW₂]
    rw [h1, h2]
    have hsum : t • (Winv * W₁ * Winv) + s • (Winv * W₂ * Winv) = Winv * W * Winv := by
      simp only [W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum]
    calc Winv * W * Winv
        = Winv * (Wsq * Wsq) * Winv := by rw [cfc_sqrt_mul_sqrt hW]
      _ = (Winv * Wsq) * (Wsq * Winv) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [cfc_invSqrt_mul_sqrt hW, cfc_sqrt_mul_invSqrt hW, Matrix.one_mul]
  set Z₁ : Matrix m m ℂ := W₁inv * X₁ * W₁inv
  set Z₂ : Matrix m m ℂ := W₂inv * X₂ * W₂inv
  set Z : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks Z₁ 0 0 Z₂
  have hZ₁_pos : Z₁.PosDef := by
    have hu : IsUnit W₁inv := ⟨⟨W₁inv, W₁sq, cfc_invSqrt_mul_sqrt hW₁, cfc_sqrt_mul_invSqrt hW₁⟩, rfl⟩
    simpa [Z₁, Matrix.star_eq_conjTranspose, hW₁inv_h] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hX₁
  have hZ₂_pos : Z₂.PosDef := by
    have hu : IsUnit W₂inv := ⟨⟨W₂inv, W₂sq, cfc_invSqrt_mul_sqrt hW₂, cfc_sqrt_mul_invSqrt hW₂⟩, rfl⟩
    simpa [Z₂, Matrix.star_eq_conjTranspose, hW₂inv_h] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hX₂
  have hZ_pos : Z.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        hZ₁_pos.isHermitian.eq, hZ₂_pos.isHermitian.eq]
    · intro w hw
      have hw' : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
        ext x; cases x <;> rfl
      have hdot : star w ⬝ᵥ (Z *ᵥ w) =
          star (w ∘ Sum.inl) ⬝ᵥ (Z₁ *ᵥ (w ∘ Sum.inl)) +
          star (w ∘ Sum.inr) ⬝ᵥ (Z₂ *ᵥ (w ∘ Sum.inr)) := by
        have hZw : Z *ᵥ w = Sum.elim (Z₁ *ᵥ (w ∘ Sum.inl)) (Z₂ *ᵥ (w ∘ Sum.inr)) := by
          conv_lhs => rw [hw']
          simp only [Z, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
            Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hZw]
        conv_lhs => arg 1; arg 1; rw [hw']
        simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
      rw [hdot]
      have hne : (w ∘ Sum.inl) ≠ 0 ∨ (w ∘ Sum.inr) ≠ 0 := by
        by_contra h
        push Not at h
        apply hw
        ext x
        cases x with
        | inl i => exact congr_fun h.1 i
        | inr i => exact congr_fun h.2 i
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg
          ((Matrix.posDef_iff_dotProduct_mulVec.mp hZ₁_pos).2 h1)
          (hZ₂_pos.posSemidef.dotProduct_mulVec_nonneg _)
      · exact add_pos_of_nonneg_of_pos
          (hZ₁_pos.posSemidef.dotProduct_mulVec_nonneg _)
          ((Matrix.posDef_iff_dotProduct_mulVec.mp hZ₂_pos).2 h2)
  -- Block computation for `Vᴴ * fromBlocks A 0 0 B * V`.
  have hblock : ∀ A B : Matrix m m ℂ,
      Vᴴ * Matrix.fromBlocks A 0 0 B * V = V₁ᴴ * A * V₁ + V₂ᴴ * B * V₂ := by
    intro A B
    have hmul : Matrix.fromBlocks A 0 0 B * V = Matrix.fromRows (A * V₁) (B * V₂) := by
      ext i j
      cases i with
      | inl i =>
        simp [V, Matrix.mul_apply, Fintype.sum_sum_type]
      | inr i =>
        simp [V, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [Matrix.mul_assoc, hmul, hV_conj, Matrix.fromCols_mul_fromRows,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hVZV : Vᴴ * Z * V = Winv * X * Winv := by
    rw [hblock Z₁ Z₂]
    have h1 : V₁ᴴ * Z₁ * V₁ = t • (Winv * X₁ * Winv) := by
      simp only [V₁, Z₁, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
        hW₁sq_h, hWinv_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht.le]
      refine congrArg (t • ·) ?_
      calc Winv * W₁sq * (W₁inv * X₁ * W₁inv) * (W₁sq * Winv)
          = Winv * (W₁sq * W₁inv) * X₁ * (W₁inv * W₁sq) * Winv := by simp [Matrix.mul_assoc]
        _ = Winv * X₁ * Winv := by
          rw [cfc_sqrt_mul_invSqrt hW₁, cfc_invSqrt_mul_sqrt hW₁, Matrix.mul_one, Matrix.mul_one]
    have h2 : V₂ᴴ * Z₂ * V₂ = s • (Winv * X₂ * Winv) := by
      simp only [V₂, Z₂, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
        hW₂sq_h, hWinv_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs.le]
      refine congrArg (s • ·) ?_
      calc Winv * W₂sq * (W₂inv * X₂ * W₂inv) * (W₂sq * Winv)
          = Winv * (W₂sq * W₂inv) * X₂ * (W₂inv * W₂sq) * Winv := by simp [Matrix.mul_assoc]
        _ = Winv * X₂ * Winv := by
          rw [cfc_sqrt_mul_invSqrt hW₂, cfc_invSqrt_mul_sqrt hW₂, Matrix.mul_one, Matrix.mul_one]
    rw [h1, h2]
    simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hjensen := operator_jensen_log_complex hZ_pos hV_iso
  rw [hVZV] at hjensen
  have hlogZ : cfc Real.log Z = Matrix.fromBlocks (cfc Real.log Z₁) 0 0 (cfc Real.log Z₂) := by
    simpa [Z] using cfc_fromBlocks_diag hZ₁_pos.isHermitian hZ₂_pos.isHermitian Real.log
  rw [hlogZ, hblock (cfc Real.log Z₁) (cfc Real.log Z₂)] at hjensen
  -- Conjugate both sides by `Wsq`.
  rw [Matrix.le_iff] at hjensen ⊢
  have hconj := hjensen.conjTranspose_mul_mul_same Wsq
  rw [hWsq_h] at hconj
  have hterm1 : Wsq * (V₁ᴴ * cfc Real.log Z₁ * V₁) * Wsq = t • logPersp X₁ W₁ := by
    simp only [V₁, logPersp, Z₁, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      hW₁sq_h, hWinv_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht.le]
    refine congrArg (t • ·) ?_
    calc Wsq * (Winv * W₁sq * cfc Real.log (W₁inv * X₁ * W₁inv) * (W₁sq * Winv)) * Wsq
        = (Wsq * Winv) * W₁sq * cfc Real.log (W₁inv * X₁ * W₁inv) * W₁sq * (Winv * Wsq) := by
          simp [Matrix.mul_assoc]
      _ = W₁sq * cfc Real.log (W₁inv * X₁ * W₁inv) * W₁sq := by
          rw [cfc_sqrt_mul_invSqrt hW, cfc_invSqrt_mul_sqrt hW, Matrix.one_mul, Matrix.mul_one]
  have hterm2 : Wsq * (V₂ᴴ * cfc Real.log Z₂ * V₂) * Wsq = s • logPersp X₂ W₂ := by
    simp only [V₂, logPersp, Z₂, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      hW₂sq_h, hWinv_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs.le]
    refine congrArg (s • ·) ?_
    calc Wsq * (Winv * W₂sq * cfc Real.log (W₂inv * X₂ * W₂inv) * (W₂sq * Winv)) * Wsq
        = (Wsq * Winv) * W₂sq * cfc Real.log (W₂inv * X₂ * W₂inv) * W₂sq * (Winv * Wsq) := by
          simp [Matrix.mul_assoc]
      _ = W₂sq * cfc Real.log (W₂inv * X₂ * W₂inv) * W₂sq := by
          rw [cfc_sqrt_mul_invSqrt hW, cfc_invSqrt_mul_sqrt hW, Matrix.one_mul, Matrix.mul_one]
  have hsub : Wsq * (cfc Real.log (Winv * X * Winv) -
        (V₁ᴴ * cfc Real.log Z₁ * V₁ + V₂ᴴ * cfc Real.log Z₂ * V₂)) * Wsq =
      logPersp X W - (t • logPersp X₁ W₁ + s • logPersp X₂ W₂) := by
    rw [Matrix.mul_sub Wsq, Matrix.sub_mul, Matrix.mul_add Wsq, Matrix.add_mul, hterm1, hterm2]
    rfl
  rwa [hsub] at hconj

/-- Helper: `cfc f Aᵀ = (cfc f A)ᵀ` for Hermitian `A : Matrix n n ℂ`. -/
lemma cfc_transpose {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f Aᵀ = (cfc f A)ᵀ := by
  have hAT : Aᵀ.IsHermitian := by
    ext i j
    have hij := congr_fun (congr_fun hA.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hij
  have heig_star : ∀ (M : Matrix n n ℂ) (v : n → ℂ) (μ : ℝ),
      M.IsHermitian → M *ᵥ v = (μ : ℂ) • v → Mᵀ *ᵥ star v = (μ : ℂ) • star v := by
    intro M v μ hM hMv
    ext i
    have hi := congr_fun hMv i
    have hconj := congrArg star hi
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Complex.star_def, Complex.conj_ofReal] at hconj ⊢
    convert hconj using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hMij := congr_fun (congr_fun hM.eq j) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hMij
    simp only [Matrix.transpose_apply, hMij]
  -- Check agreement on `star ∘ b_j` which spans `ℂ^n`.
  suffices h : ∀ w : n → ℂ, cfc f Aᵀ *ᵥ w = (cfc f A)ᵀ *ᵥ w by
    ext i j
    have := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  intro w
  -- Expand `star w` in `hA.eigenvectorBasis`, then apply `star`.
  set sw : EuclideanSpace ℂ n := WithLp.toLp 2 (star w)
  have hsw : sw = ∑ j : n, (hA.eigenvectorBasis.repr sw j) • hA.eigenvectorBasis j :=
    (hA.eigenvectorBasis.sum_repr sw).symm
  have hw_exp : w = ∑ j : n, star (hA.eigenvectorBasis.repr sw j) •
      star ⇑(hA.eigenvectorBasis j) := by
    have h1 : star w = ∑ j : n, (hA.eigenvectorBasis.repr sw j) • ⇑(hA.eigenvectorBasis j) := by
      have := congrArg WithLp.ofLp hsw
      simpa [sw] using this
    have h2 := congrArg star h1
    simpa [star_sum, star_smul] using h2
  rw [hw_exp, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  have h1 : A *ᵥ ⇑(hA.eigenvectorBasis j) = (hA.eigenvalues j : ℂ) • ⇑(hA.eigenvectorBasis j) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
  have h2 := heig_star A _ _ hA h1
  rw [cfc_mulVec_of_mulVec_eq hAT f h2]
  have h3 := cfc_mulVec_eigenvectorBasis hA f j
  exact (heig_star (cfc f A) _ _ (isHermitian_cfc f) h3).symm

/-- Helper: `cfc f (Y ⊗ₖ 1) = cfc f Y ⊗ₖ 1` for Hermitian `Y : Matrix n n ℂ`. -/
lemma cfc_kronecker_one_right {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Y ⊗ₖ (1 : Matrix n n ℂ)) = cfc f Y ⊗ₖ (1 : Matrix n n ℂ) := by
  have hH : (Y ⊗ₖ (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hY.eq]
  suffices h : ∀ w : n × n → ℂ,
      cfc f (Y ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ w = (cfc f Y ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ w by
    ext i j
    have := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  -- Check on tensor vectors `v_j ⊗ e_k`.
  have hbasis : ∀ (j k : n),
      cfc f (Y ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (fun p : n × n => ⇑(hY.eigenvectorBasis j) p.1 *
        (Pi.single k (1 : ℂ) : n → ℂ) p.2) =
      (cfc f Y ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ (fun p : n × n => ⇑(hY.eigenvectorBasis j) p.1 *
        (Pi.single k (1 : ℂ) : n → ℂ) p.2) := by
    intro j k
    set vec : n × n → ℂ := fun p =>
      ⇑(hY.eigenvectorBasis j) p.1 * (Pi.single k (1 : ℂ) : n → ℂ) p.2
    have hmul_kron : ∀ (M : Matrix n n ℂ),
        (M ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ vec =
          fun p => (M *ᵥ ⇑(hY.eigenvectorBasis j)) p.1 * (Pi.single k (1 : ℂ) : n → ℂ) p.2 := by
      intro M
      ext ⟨a, b⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Matrix.one_apply, vec]
      trans ∑ x : n, M a x * ⇑(hY.eigenvectorBasis j) x * (Pi.single k (1 : ℂ) : n → ℂ) b
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b]
        · simp [mul_assoc]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · rw [← Finset.sum_mul]
    have heig : (Y ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ vec = (hY.eigenvalues j : ℂ) • vec := by
      rw [hmul_kron Y]
      ext ⟨a, b⟩
      have h1 : Y *ᵥ ⇑(hY.eigenvectorBasis j) =
          (hY.eigenvalues j : ℂ) • ⇑(hY.eigenvectorBasis j) := by
        simpa [RCLike.real_smul_eq_coe_smul] using hY.mulVec_eigenvectorBasis j
      have h1a := congr_fun h1 a
      simp only [Pi.smul_apply, smul_eq_mul] at h1a ⊢
      rw [h1a]
      simp only [vec]
      ring
    rw [cfc_mulVec_of_mulVec_eq hH f heig, hmul_kron (cfc f Y)]
    ext ⟨a, b⟩
    have h1 := congr_fun (cfc_mulVec_eigenvectorBasis hY f j) a
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
    exact (mul_assoc _ _ _).symm
  intro w
  -- Decompose `w` into `∑ k, ∑ j, c_{j,k} • (u_j ⊗ e_k)`.
  have hw : w = ∑ k : n, ∑ j : n,
      (hY.eigenvectorBasis.repr (WithLp.toLp 2 (fun a => w (a, k))) j) •
        (fun p : n × n => ⇑(hY.eigenvectorBasis j) p.1 * (Pi.single k (1 : ℂ) : n → ℂ) p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same, mul_one]
      have hrep := congrArg (fun v : EuclideanSpace ℂ n => WithLp.ofLp v a)
        (hY.eigenvectorBasis.sum_repr (WithLp.toLp 2 (fun x => w (x, b))))
      simpa [Finset.sum_apply] using hrep.symm
    · intro k _ hkb
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Pi.single_eq_of_ne (Ne.symm hkb)]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hw]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hbasis j k]

/-- Logarithm of a Kronecker product of positive definite matrices:
`cfc Real.log (C ⊗ₖ D) = cfc Real.log C ⊗ₖ 1 + 1 ⊗ₖ cfc Real.log D`. -/
lemma cfc_log_kronecker {C D : Matrix n n ℂ} (hC : C.PosDef) (hD : D.PosDef) :
    cfc Real.log (C ⊗ₖ D) = cfc Real.log C ⊗ₖ (1 : Matrix n n ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ cfc Real.log D := by
  have hCD : (C ⊗ₖ D).PosDef := hC.kronecker hD
  suffices h : ∀ w : n × n → ℂ,
      cfc Real.log (C ⊗ₖ D) *ᵥ w =
        (cfc Real.log C ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ cfc Real.log D) *ᵥ w by
    ext i j
    have := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  have hkron_vec : ∀ (M N : Matrix n n ℂ) (u v : n → ℂ),
      (M ⊗ₖ N) *ᵥ (fun p : n × n => u p.1 * v p.2) = fun p => (M *ᵥ u) p.1 * (N *ᵥ v) p.2 := by
    intro M N u v
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hbasis : ∀ (j k : n),
      cfc Real.log (C ⊗ₖ D) *ᵥ (fun p : n × n => ⇑(hC.isHermitian.eigenvectorBasis j) p.1 *
          ⇑(hD.isHermitian.eigenvectorBasis k) p.2) =
        (cfc Real.log C ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) ⊗ₖ cfc Real.log D) *ᵥ
          (fun p : n × n => ⇑(hC.isHermitian.eigenvectorBasis j) p.1 *
            ⇑(hD.isHermitian.eigenvectorBasis k) p.2) := by
    intro j k
    set u := ⇑(hC.isHermitian.eigenvectorBasis j)
    set v := ⇑(hD.isHermitian.eigenvectorBasis k)
    set uv : n × n → ℂ := fun p => u p.1 * v p.2
    have hCu : C *ᵥ u = (hC.isHermitian.eigenvalues j : ℂ) • u := by
      simpa [RCLike.real_smul_eq_coe_smul] using hC.isHermitian.mulVec_eigenvectorBasis j
    have hDv : D *ᵥ v = (hD.isHermitian.eigenvalues k : ℂ) • v := by
      simpa [RCLike.real_smul_eq_coe_smul] using hD.isHermitian.mulVec_eigenvectorBasis k
    have heig : (C ⊗ₖ D) *ᵥ uv =
        ((hC.isHermitian.eigenvalues j * hD.isHermitian.eigenvalues k : ℝ) : ℂ) • uv := by
      rw [hkron_vec, hCu, hDv]
      ext ⟨a, b⟩
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, uv]
      ring
    rw [cfc_mulVec_of_mulVec_eq hCD.isHermitian Real.log heig]
    have hlog_mul : Real.log (hC.isHermitian.eigenvalues j * hD.isHermitian.eigenvalues k) =
        Real.log (hC.isHermitian.eigenvalues j) + Real.log (hD.isHermitian.eigenvalues k) :=
      Real.log_mul (hC.eigenvalues_pos j).ne' (hD.eigenvalues_pos k).ne'
    change ((Real.log (hC.isHermitian.eigenvalues j * hD.isHermitian.eigenvalues k) : ℝ) : ℂ) • uv = _
    rw [hlog_mul, Matrix.add_mulVec, hkron_vec, hkron_vec, Matrix.one_mulVec, Matrix.one_mulVec]
    have hlogCu : cfc Real.log C *ᵥ u = (Real.log (hC.isHermitian.eigenvalues j) : ℂ) • u :=
      cfc_mulVec_eigenvectorBasis hC.isHermitian Real.log j
    have hlogDv : cfc Real.log D *ᵥ v = (Real.log (hD.isHermitian.eigenvalues k) : ℂ) • v :=
      cfc_mulVec_eigenvectorBasis hD.isHermitian Real.log k
    rw [hlogCu, hlogDv]
    ext ⟨a, b⟩
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_add, uv]
    ring
  intro w
  -- Decompose `w` in the tensor product basis `u_j ⊗ v_k`.
  have hw : w = ∑ j : n, ∑ k : n,
      (hD.isHermitian.eigenvectorBasis.repr
        (WithLp.toLp 2 (fun b =>
          hC.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 (fun a => w (a, b))) j)) k) •
        (fun p : n × n => ⇑(hC.isHermitian.eigenvectorBasis j) p.1 *
          ⇑(hD.isHermitian.eigenvectorBasis k) p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hinner : ∀ j : n,
        ∑ k : n,
          (hD.isHermitian.eigenvectorBasis.repr
            (WithLp.toLp 2 (fun b' =>
              hC.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 (fun a' => w (a', b'))) j)) k) *
            (⇑(hC.isHermitian.eigenvectorBasis j) a * ⇑(hD.isHermitian.eigenvectorBasis k) b) =
          hC.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 (fun a' => w (a', b))) j *
            ⇑(hC.isHermitian.eigenvectorBasis j) a := by
      intro j
      have hsumD := congrArg (fun x : EuclideanSpace ℂ n => WithLp.ofLp x b)
        (hD.isHermitian.eigenvectorBasis.sum_repr
          (WithLp.toLp 2 (fun b' =>
            hC.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 (fun a' => w (a', b'))) j)))
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hsumD
      calc ∑ k : n,
            (hD.isHermitian.eigenvectorBasis.repr _ k) *
              (⇑(hC.isHermitian.eigenvectorBasis j) a * ⇑(hD.isHermitian.eigenvectorBasis k) b)
          = (∑ k : n, (hD.isHermitian.eigenvectorBasis.repr _ k) *
              ⇑(hD.isHermitian.eigenvectorBasis k) b) *
              ⇑(hC.isHermitian.eigenvectorBasis j) a := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by rw [hsumD]
    simp_rw [hinner]
    have hsumC := congrArg (fun x : EuclideanSpace ℂ n => WithLp.ofLp x a)
      (hC.isHermitian.eigenvectorBasis.sum_repr (WithLp.toLp 2 (fun a' => w (a', b))))
    simpa [Finset.sum_apply] using hsumC.symm
  rw [hw]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hbasis j k]

/-- Trace identity for the diagonal vector `e (i, j) = if i = j then 1 else 0`:
`star e ⬝ᵥ ((M ⊗ₖ N) *ᵥ e) = (M * Nᵀ).trace`. -/
lemma dotProduct_kronecker_diagVec (M N : Matrix n n ℂ) :
    let e : n × n → ℂ := fun p => if p.1 = p.2 then 1 else 0
    star e ⬝ᵥ ((M ⊗ₖ N) *ᵥ e) = (M * Nᵀ).trace := by
  intro e
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Pi.star_apply, e]
  have h1 : ∀ i : n, (∑ j : n, star (if i = j then (1 : ℂ) else 0) *
      ∑ k : n, ∑ l : n, M i k * N j l * (if k = l then (1 : ℂ) else 0)) =
      ∑ k : n, M i k * N i k := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [h1]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- Evaluation of the Kronecker log-perspective on the diagonal vector yields negative quantum
relative entropy: `star e ⬝ᵥ (logPersp (1 ⊗ₖ Aᵀ) (Y ⊗ₖ 1) *ᵥ e) = -(Y * log Y - Y * log A).trace`. -/
lemma dotProduct_logPersp_kronecker {Y A : Matrix n n ℂ} (hY : Y.PosDef) (hA : A.PosDef) :
    let e : n × n → ℂ := fun p => if p.1 = p.2 then 1 else 0
    star e ⬝ᵥ (logPersp ((1 : Matrix n n ℂ) ⊗ₖ Aᵀ) (Y ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ e) =
      -((Y * cfc Real.log Y - Y * cfc Real.log A).trace) := by
  intro e
  have hYinv_pos : (cfc (fun x : ℝ => x⁻¹) Y).PosDef :=
    cfc_posDef_of_pos hY.isHermitian _ (fun i => inv_pos.mpr (hY.eigenvalues_pos i))
  have hAT_pos : Aᵀ.PosDef := hA.transpose
  have hsqrt : cfc Real.sqrt (Y ⊗ₖ (1 : Matrix n n ℂ)) = cfc Real.sqrt Y ⊗ₖ (1 : Matrix n n ℂ) :=
    cfc_kronecker_one_right hY.isHermitian Real.sqrt
  have hinvsqrt : cfc (fun x => (Real.sqrt x)⁻¹) (Y ⊗ₖ (1 : Matrix n n ℂ)) =
      cfc (fun x => (Real.sqrt x)⁻¹) Y ⊗ₖ (1 : Matrix n n ℂ) :=
    cfc_kronecker_one_right hY.isHermitian (fun x => (Real.sqrt x)⁻¹)
  have hinvsq : cfc (fun x => (Real.sqrt x)⁻¹) Y * cfc (fun x => (Real.sqrt x)⁻¹) Y =
      cfc (fun x : ℝ => x⁻¹) Y := by
    rw [cfc_mul_cfc_eq hY.isHermitian]
    apply eq_of_mulVec_orthonormalBasis hY.isHermitian.eigenvectorBasis
    intro j
    rw [cfc_mulVec_eigenvectorBasis hY.isHermitian, cfc_mulVec_eigenvectorBasis hY.isHermitian]
    rw [← mul_inv, Real.mul_self_sqrt (hY.eigenvalues_pos j).le]
  have harg : cfc (fun x => (Real.sqrt x)⁻¹) (Y ⊗ₖ (1 : Matrix n n ℂ)) *
      ((1 : Matrix n n ℂ) ⊗ₖ Aᵀ) *
      cfc (fun x => (Real.sqrt x)⁻¹) (Y ⊗ₖ (1 : Matrix n n ℂ)) =
      cfc (fun x : ℝ => x⁻¹) Y ⊗ₖ Aᵀ := by
    rw [hinvsqrt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hinvsq]
  have hlog_inv : cfc Real.log (cfc (fun x : ℝ => x⁻¹) Y) = -cfc Real.log Y := by
    rw [cfc_comp_eq hY.isHermitian Real.log (fun x : ℝ => x⁻¹)]
    apply eq_of_mulVec_orthonormalBasis hY.isHermitian.eigenvectorBasis
    intro j
    rw [cfc_mulVec_eigenvectorBasis hY.isHermitian, Matrix.neg_mulVec,
      cfc_mulVec_eigenvectorBasis hY.isHermitian]
    simp [Function.comp_apply, Real.log_inv]
  have hlog_T : cfc Real.log Aᵀ = (cfc Real.log A)ᵀ := cfc_transpose hA.isHermitian Real.log
  have hpersp : logPersp ((1 : Matrix n n ℂ) ⊗ₖ Aᵀ) (Y ⊗ₖ (1 : Matrix n n ℂ)) =
      (-(Y * cfc Real.log Y)) ⊗ₖ (1 : Matrix n n ℂ) + Y ⊗ₖ (cfc Real.log A)ᵀ := by
    rw [logPersp, harg, cfc_log_kronecker hYinv_pos hAT_pos, hlog_inv, hlog_T, hsqrt]
    rw [Matrix.mul_add, Matrix.add_mul]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    have hcomm : cfc Real.sqrt Y * (-cfc Real.log Y) * cfc Real.sqrt Y = -(Y * cfc Real.log Y) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
      congr 1
      rw [cfc_mul_cfc_eq hY.isHermitian, cfc_mul_cfc_eq hY.isHermitian]
      apply eq_of_mulVec_orthonormalBasis hY.isHermitian.eigenvectorBasis
      intro j
      rw [cfc_mulVec_eigenvectorBasis hY.isHermitian, ← Matrix.mulVec_mulVec,
        cfc_mulVec_eigenvectorBasis hY.isHermitian, Matrix.mulVec_smul]
      have hYj : Y *ᵥ ⇑(hY.isHermitian.eigenvectorBasis j) =
          (hY.isHermitian.eigenvalues j : ℂ) • ⇑(hY.isHermitian.eigenvectorBasis j) := by
        simpa [RCLike.real_smul_eq_coe_smul] using hY.isHermitian.mulVec_eigenvectorBasis j
      rw [hYj, smul_smul]
      have hr : Real.sqrt (hY.isHermitian.eigenvalues j) *
          Real.log (hY.isHermitian.eigenvalues j) *
          Real.sqrt (hY.isHermitian.eigenvalues j) =
          Real.log (hY.isHermitian.eigenvalues j) * hY.isHermitian.eigenvalues j := by
        calc Real.sqrt (hY.isHermitian.eigenvalues j) * Real.log (hY.isHermitian.eigenvalues j) *
              Real.sqrt (hY.isHermitian.eigenvalues j)
            = Real.log (hY.isHermitian.eigenvalues j) *
                (Real.sqrt (hY.isHermitian.eigenvalues j) *
                  Real.sqrt (hY.isHermitian.eigenvalues j)) := by ring
          _ = Real.log (hY.isHermitian.eigenvalues j) * hY.isHermitian.eigenvalues j := by
              rw [Real.mul_self_sqrt (hY.eigenvalues_pos j).le]
      have hcoe : ((Real.sqrt (hY.isHermitian.eigenvalues j) *
            Real.log (hY.isHermitian.eigenvalues j) *
            Real.sqrt (hY.isHermitian.eigenvalues j) : ℝ) : ℂ) =
          (Real.log (hY.isHermitian.eigenvalues j) : ℂ) * (hY.isHermitian.eigenvalues j : ℂ) := by
        rw [hr, Complex.ofReal_mul]
      exact congrArg (· • ⇑(hY.isHermitian.eigenvectorBasis j)) hcoe
    rw [hcomm, cfc_sqrt_mul_sqrt hY]
  rw [hpersp, Matrix.add_mulVec, dotProduct_add, dotProduct_kronecker_diagVec,
    dotProduct_kronecker_diagVec]
  simp only [Matrix.transpose_one, Matrix.transpose_transpose, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_neg]
  ring

/-- Joint convexity of quantum relative entropy `D(Y || A) = Re tr(Y log Y - Y log A)`. -/
lemma quantum_relEntropy_joint_convex_complex {Y₁ Y₂ A₁ A₂ : Matrix n n ℂ}
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    let Y := t • Y₁ + s • Y₂
    let A := t • A₁ + s • A₂
    ((Y * cfc Real.log Y - Y * cfc Real.log A).trace).re ≤
      t * ((Y₁ * cfc Real.log Y₁ - Y₁ * cfc Real.log A₁).trace).re +
      s * ((Y₂ * cfc Real.log Y₂ - Y₂ * cfc Real.log A₂).trace).re := by
  intro Y A
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hs1 : s = 1 := by linarith
    simp [Y, A, hs1]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    simp [Y, A, ht1]
  have hY : Y.PosDef := (hY₁.smul ht_pos).add (hY₂.smul hs_pos)
  have hA : A.PosDef := (hA₁.smul ht_pos).add (hA₂.smul hs_pos)
  have hconc := logPersp_joint_concave_complex
    (Matrix.PosDef.one.kronecker hA₁.transpose) (Matrix.PosDef.one.kronecker hA₂.transpose)
    (hY₁.kronecker Matrix.PosDef.one) (hY₂.kronecker Matrix.PosDef.one) ht_pos hs_pos
  have hlinX : t • ((1 : Matrix n n ℂ) ⊗ₖ A₁ᵀ) + s • ((1 : Matrix n n ℂ) ⊗ₖ A₂ᵀ) =
      (1 : Matrix n n ℂ) ⊗ₖ Aᵀ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [A, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    ring
  have hlinW : t • (Y₁ ⊗ₖ (1 : Matrix n n ℂ)) + s • (Y₂ ⊗ₖ (1 : Matrix n n ℂ)) =
      Y ⊗ₖ (1 : Matrix n n ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Y, Matrix.kroneckerMap_apply]
    ring
  rw [hlinX, hlinW, Matrix.le_iff] at hconc
  set e : n × n → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hre := hconc.re_dotProduct_nonneg e
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, Complex.sub_re, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    RCLike.re_to_complex] at hre
  rw [dotProduct_logPersp_kronecker hY hA, dotProduct_logPersp_kronecker hY₁ hA₁,
    dotProduct_logPersp_kronecker hY₂ hA₂] at hre
  simp only [Complex.neg_re] at hre
  linarith

/-- Matrix Klein inequality for positive definite complex matrices:
`0 ≤ Re tr(Y log Y - Y log B - Y + B)`. -/
lemma klein_ineq_complex {Y B : Matrix n n ℂ} (hY : Y.PosDef) (hB : B.PosDef) :
    0 ≤ ((Y * cfc Real.log Y - Y * cfc Real.log B - Y + B).trace).re := by
  set y := hY.isHermitian.eigenvalues
  set b := hB.isHermitian.eigenvalues
  set U : Matrix n n ℂ := (hY.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set V : Matrix n n ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  set W : Matrix n n ℂ := Uᴴ * V
  -- `W` is unitary, so `c i j := ‖W i j‖^2` is doubly stochastic.
  have hW_unitary : W ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose, U] using Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
    have hVV : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, V] using Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
    calc W * Wᴴ = Uᴴ * V * (Vᴴ * U) := by
          simp [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Uᴴ * (V * Vᴴ) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hVV, Matrix.mul_one]
      _ = 1 := hUU
  have hW_row : ∀ i : n, ∑ j : n, ‖W i j‖ ^ 2 = 1 := by
    intro i
    have h1 : (W * Wᴴ) i i = 1 := by
      have hWW : W * Wᴴ = 1 := Unitary.mul_star_self_of_mem hW_unitary
      simp [hWW]
    have h2 := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h2
    exact h2
  have hW_col : ∀ j : n, ∑ i : n, ‖W i j‖ ^ 2 = 1 := by
    intro j
    have h1 : (Wᴴ * W) j j = 1 := by
      have hWW : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hW_unitary
      simp [hWW]
    have h2 := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h2
    convert h2 using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htr_YlogY : ((Y * cfc Real.log Y).trace).re = ∑ i : n, y i * Real.log (y i) := by
    have hmul : Y * cfc Real.log Y = cfc (fun t => t * Real.log t) Y := by
      have hid : Y = cfc id Y := (cfc_id ℝ Y).symm
      conv_lhs => arg 1; rw [hid]
      exact cfc_mul_cfc_eq hY.isHermitian id Real.log
    rw [hmul, trace_cfc_eq_sum hY.isHermitian]
    simp [Complex.re_sum, y]
  have htr_Y : (Y.trace).re = ∑ i : n, y i := by
    rw [hY.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum, y]
  have htr_B : (B.trace).re = ∑ j : n, b j := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues]
    simp [Complex.re_sum, b]
  have htr_YlogB : ((Y * cfc Real.log B).trace).re = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * (y i * Real.log (b j)) := by
    have hY_spec : Y = U * Matrix.diagonal (Complex.ofReal ∘ y) * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, y] using
        hY.isHermitian.spectral_theorem
    have hlogB_spec : cfc Real.log B = V * Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Vᴴ := by
      rw [hB.isHermitian.cfc_eq Real.log]
      simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, V, b]
    rw [hY_spec, hlogB_spec]
    have hcyc : (U * Matrix.diagonal (Complex.ofReal ∘ y) * Uᴴ *
        (V * Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Vᴴ)).trace =
        (Matrix.diagonal (Complex.ofReal ∘ y) * W *
          Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Wᴴ).trace := by
      calc (U * Matrix.diagonal (Complex.ofReal ∘ y) * Uᴴ *
            (V * Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Vᴴ)).trace
          = (U * (Matrix.diagonal (Complex.ofReal ∘ y) * (Uᴴ * V) *
              Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Vᴴ)).trace := by
            simp [Matrix.mul_assoc]
        _ = (Matrix.diagonal (Complex.ofReal ∘ y) * (Uᴴ * V) *
              Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Vᴴ * U).trace := by
            rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (Complex.ofReal ∘ y) * W *
              Matrix.diagonal (Complex.ofReal ∘ Real.log ∘ b) * Wᴴ).trace := by
            simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : ((y i : ℂ) * W i j * (Real.log (b j) : ℂ) * star (W i j)).re =
        ‖W i j‖ ^ 2 * (y i * Real.log (b j)) := by
      have h1 : (y i : ℂ) * W i j * (Real.log (b j) : ℂ) * star (W i j) =
          ((y i * Real.log (b j) : ℝ) : ℂ) * (W i j * star (W i j)) := by
        push_cast; ring
      rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    exact hprod
  -- Combine all four trace terms as a double sum of `‖W i j‖^2 * (y i log y i - y i log b j - y i + b j)`.
  have htotal : ((Y * cfc Real.log Y - Y * cfc Real.log B - Y + B).trace).re =
      ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * (y i * Real.log (y i) - y i * Real.log (b j) - y i + b j) := by
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
      htr_YlogY, htr_YlogB, htr_Y, htr_B]
    have hsum1 : ∑ i : n, y i * Real.log (y i) =
        ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * (y i * Real.log (y i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hW_row i, one_mul]
    have hsum2 : ∑ i : n, y i = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hW_row i, one_mul]
    have hsum3 : ∑ j : n, b j = ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 * b j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hW_col j, one_mul]
    rw [hsum1, hsum2, hsum3]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htotal]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (sq_nonneg _) (scalar_klein_ineq (hY.eigenvalues_pos i) (hB.eigenvalues_pos j))

/-- **Lieb Concavity Theorem** (unconditional, complex Hermitian version):
for any fixed Hermitian `H : Matrix n n ℂ`, the map `A ↦ Re tr(exp(H + log A))`
is concave on positive definite matrices `{A | A.PosDef}`. -/
theorem lieb_concavity_complex {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef}
      (fun A => ((cfc Real.exp (H + cfc Real.log A)).trace).re) := by
  refine ⟨?_, ?_⟩
  · intro A₁ hA₁ A₂ hA₂ t s ht hs hts
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hs1 : s = 1 := by linarith
      simpa [hs1] using hA₂
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      simpa [ht1] using hA₁
    exact (hA₁.smul ht_pos).add (hA₂.smul hs_pos)
  · intro A₁ hA₁ A₂ hA₂ t s ht hs hts
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hs1 : s = 1 := by linarith
      simp [hs1]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      simp [ht1]
    set A : Matrix n n ℂ := t • A₁ + s • A₂
    have hA : A.PosDef := (hA₁.smul ht_pos).add (hA₂.smul hs_pos)
    have hHA₁ : (H + cfc Real.log A₁).IsHermitian := hH.add (isHermitian_cfc Real.log)
    have hHA₂ : (H + cfc Real.log A₂).IsHermitian := hH.add (isHermitian_cfc Real.log)
    have hHA : (H + cfc Real.log A).IsHermitian := hH.add (isHermitian_cfc Real.log)
    set Y₁ := cfc Real.exp (H + cfc Real.log A₁)
    set Y₂ := cfc Real.exp (H + cfc Real.log A₂)
    set Y := t • Y₁ + s • Y₂
    set B := cfc Real.exp (H + cfc Real.log A)
    have hY₁ : Y₁.PosDef := cfc_exp_posDef hHA₁
    have hY₂ : Y₂.PosDef := cfc_exp_posDef hHA₂
    have hY : Y.PosDef := (hY₁.smul ht_pos).add (hY₂.smul hs_pos)
    have hB : B.PosDef := cfc_exp_posDef hHA
    have hlogY₁ : cfc Real.log Y₁ = H + cfc Real.log A₁ := cfc_log_cfc_exp hHA₁
    have hlogY₂ : cfc Real.log Y₂ = H + cfc Real.log A₂ := cfc_log_cfc_exp hHA₂
    have hlogB : cfc Real.log B = H + cfc Real.log A := cfc_log_cfc_exp hHA
    have hklein := klein_ineq_complex hY hB
    rw [hlogB] at hklein
    have hrel := quantum_relEntropy_joint_convex_complex hY₁ hY₂ hA₁ hA₂ ht hs hts
    have hY₁_eq : Y₁ * cfc Real.log Y₁ - Y₁ * cfc Real.log A₁ = Y₁ * H := by
      rw [hlogY₁, Matrix.mul_add]
      abel
    have hY₂_eq : Y₂ * cfc Real.log Y₂ - Y₂ * cfc Real.log A₂ = Y₂ * H := by
      rw [hlogY₂, Matrix.mul_add]
      abel
    rw [hY₁_eq, hY₂_eq] at hrel
    have hYH : ((Y * H).trace).re = t * ((Y₁ * H).trace).re + s * ((Y₂ * H).trace).re := by
      simp [Y, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
    have hYtr : (Y.trace).re = t * (Y₁.trace).re + s * (Y₂.trace).re := by
      simp [Y, Matrix.trace_add, Matrix.trace_smul]
    have hklein_exp : ((Y * cfc Real.log Y - Y * (H + cfc Real.log A) - Y + B).trace).re =
        ((Y * cfc Real.log Y - Y * cfc Real.log A).trace).re - ((Y * H).trace).re -
          (Y.trace).re + (B.trace).re := by
      have hmat : Y * cfc Real.log Y - Y * (H + cfc Real.log A) - Y + B =
          (Y * cfc Real.log Y - Y * cfc Real.log A) - Y * H - Y + B := by
        rw [Matrix.mul_add]
        abel
      rw [hmat]
      simp [Matrix.trace_add, Matrix.trace_sub]
    rw [hklein_exp] at hklein
    simp only [smul_eq_mul]
    linarith

end ComplexLieb

/-! ## Section 4: Real Symmetric Matrix Stack and Real Lieb Concavity -/

section RealSymmetricBasic

variable {n : Type*}

/-- Embed a real matrix into a complex matrix entrywise via `Complex.ofReal`. -/
def realToComplex (A : Matrix n n ℝ) : Matrix n n ℂ := A.map Complex.ofReal

@[simp] lemma realToComplex_zero : realToComplex (0 : Matrix n n ℝ) = 0 := by
  ext i j; simp [realToComplex]

@[simp] lemma realToComplex_one [DecidableEq n] : realToComplex (1 : Matrix n n ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [realToComplex, Matrix.one_apply, h]

@[simp] lemma realToComplex_add (A B : Matrix n n ℝ) :
    realToComplex (A + B) = realToComplex A + realToComplex B := by
  ext i j; simp [realToComplex]

@[simp] lemma realToComplex_sub (A B : Matrix n n ℝ) :
    realToComplex (A - B) = realToComplex A - realToComplex B := by
  ext i j; simp [realToComplex]

@[simp] lemma realToComplex_smul (r : ℝ) (A : Matrix n n ℝ) :
    realToComplex (r • A) = r • realToComplex A := by
  ext i j; simp [realToComplex, Complex.real_smul]

@[simp] lemma realToComplex_mul [Fintype n] (A B : Matrix n n ℝ) :
    realToComplex (A * B) = realToComplex A * realToComplex B := by
  ext i j; simp [realToComplex, Matrix.mul_apply]

lemma realToComplex_trace [Fintype n] (A : Matrix n n ℝ) :
    (realToComplex A).trace = (A.trace : ℂ) := by
  simp [realToComplex, Matrix.trace, Matrix.diag]

lemma isHermitian_realToComplex_iff {A : Matrix n n ℝ} :
    (realToComplex A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    ext i j
    have hij := congr_fun (congr_fun h.eq i) j
    simpa [realToComplex, Matrix.conjTranspose_apply] using hij
  · intro h
    ext i j
    have hij := congr_fun (congr_fun h.eq i) j
    simpa [realToComplex, Matrix.conjTranspose_apply] using hij

lemma realToComplex_mulVec [Fintype n] (A : Matrix n n ℝ) (v : n → ℝ) :
    realToComplex A *ᵥ (Complex.ofReal ∘ v) = Complex.ofReal ∘ (A *ᵥ v) := by
  ext i
  simp [realToComplex, Matrix.mulVec, dotProduct]

end RealSymmetricBasic

section RealSymmetric

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix exponential for real symmetric matrices via continuous functional calculus. -/
noncomputable def symMatExp (A : Matrix n n ℝ) : Matrix n n ℝ := cfc Real.exp A

/-- Matrix logarithm for positive definite real symmetric matrices via continuous functional calculus. -/
noncomputable def symMatLog (A : Matrix n n ℝ) : Matrix n n ℝ := cfc Real.log A

omit [DecidableEq n] in
/-- Quadratic form identity for `realToComplex A` when `A` is real symmetric. -/
lemma dotProduct_realToComplex_mulVec {A : Matrix n n ℝ} (hA : A.IsHermitian) (v : n → ℂ) :
    star v ⬝ᵥ (realToComplex A *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (A *ᵥ (fun i => (v i).re)) +
        (fun i => (v i).im) ⬝ᵥ (A *ᵥ (fun i => (v i).im)) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, realToComplex, Matrix.map_apply, Pi.star_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_add, Finset.mul_sum,
      zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add, Complex.add_re]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  · simp only [dotProduct, Matrix.mulVec, realToComplex, Matrix.map_apply, Pi.star_apply,
      Complex.star_def, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum, zero_mul, sub_zero,
      neg_mul, add_zero]
    have hsplit : ∑ i : n, ∑ j : n,
        ((v i).re * (A i j * (v j).im) + -((v i).im * (A i j * (v j).re))) =
        (∑ i : n, ∑ j : n, (v i).re * A i j * (v j).im) -
        (∑ i : n, ∑ j : n, (v i).im * A i j * (v j).re) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hswap : ∑ i : n, ∑ j : n, (v i).im * A i j * (v j).re =
        ∑ i : n, ∑ j : n, (v i).re * A i j * (v j).im := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : A j i = A i j := congr_fun (congr_fun hA.eq i) j
      rw [hsym]
      ring
    rw [hswap, sub_self]

omit [DecidableEq n] in
lemma posSemidef_realToComplex_iff {A : Matrix n n ℝ} :
    (realToComplex A).PosSemidef ↔ A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨isHermitian_realToComplex_iff.mp hH, fun x => ?_⟩
    have h := hpos (Complex.ofReal ∘ x)
    rw [realToComplex_mulVec] at h
    have hdot : star (Complex.ofReal ∘ x) ⬝ᵥ (Complex.ofReal ∘ (A *ᵥ x)) =
        ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct]
    rw [hdot] at h
    exact (RCLike.ofReal_nonneg (K := ℂ)).mp h
  · rintro ⟨hH, hpos⟩
    refine ⟨isHermitian_realToComplex_iff.mpr hH, fun v => ?_⟩
    rw [dotProduct_realToComplex_mulVec hH v]
    have hx := hpos (fun i => (v i).re)
    have hy := hpos (fun i => (v i).im)
    simp only [star_trivial] at hx hy
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (add_nonneg hx hy)

omit [DecidableEq n] in
lemma posDef_realToComplex_iff {A : Matrix n n ℝ} :
    (realToComplex A).PosDef ↔ A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨isHermitian_realToComplex_iff.mp hH, fun x hx => ?_⟩
    have hv : (Complex.ofReal ∘ x) ≠ 0 := by
      intro h0
      apply hx
      ext i
      have := congr_fun h0 i
      simpa using this
    have h := hpos hv
    rw [realToComplex_mulVec] at h
    have hdot : star (Complex.ofReal ∘ x) ⬝ᵥ (Complex.ofReal ∘ (A *ᵥ x)) =
        ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct]
    rw [hdot] at h
    exact (RCLike.ofReal_pos (K := ℂ)).mp h
  · rintro ⟨hH, hpos⟩
    refine ⟨isHermitian_realToComplex_iff.mpr hH, fun v hv => ?_⟩
    rw [dotProduct_realToComplex_mulVec hH v]
    have hne : (fun i => (v i).re) ≠ 0 ∨ (fun i => (v i).im) ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      exact Complex.ext (congr_fun h.1 i) (congr_fun h.2 i)
    have hps : A.PosSemidef := (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, hpos⟩).posSemidef
    apply (RCLike.ofReal_pos (K := ℂ)).mpr
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (hpos h1) (hps.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hps.dotProduct_mulVec_nonneg _) (hpos h2)

omit [DecidableEq n] in
lemma le_realToComplex_iff {A B : Matrix n n ℝ} :
    realToComplex A ≤ realToComplex B ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, ← realToComplex_sub, posSemidef_realToComplex_iff]

/-- Functional calculus commutes with embedding real symmetric matrices into complex matrices. -/
lemma realToComplex_cfc {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    realToComplex (cfc f A) = cfc f (realToComplex A) := by
  have hAc : (realToComplex A).IsHermitian := isHermitian_realToComplex_iff.mpr hA
  suffices h : ∀ w : n → ℂ, realToComplex (cfc f A) *ᵥ w = cfc f (realToComplex A) *ᵥ w by
    ext i j
    have := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  have hreal : ∀ x : n → ℝ,
      realToComplex (cfc f A) *ᵥ (Complex.ofReal ∘ x) =
        cfc f (realToComplex A) *ᵥ (Complex.ofReal ∘ x) := by
    have hbasis : ∀ j : n,
        realToComplex (cfc f A) *ᵥ (Complex.ofReal ∘ ⇑(hA.eigenvectorBasis j)) =
          cfc f (realToComplex A) *ᵥ (Complex.ofReal ∘ ⇑(hA.eigenvectorBasis j)) := by
      intro j
      set u : n → ℝ := ⇑(hA.eigenvectorBasis j)
      have hAu : A *ᵥ u = hA.eigenvalues j • u := hA.mulVec_eigenvectorBasis j
      have heig : realToComplex A *ᵥ (Complex.ofReal ∘ u) =
          (hA.eigenvalues j : ℂ) • (Complex.ofReal ∘ u) := by
        rw [realToComplex_mulVec, hAu]
        ext i
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      rw [cfc_mulVec_of_mulVec_eq hAc f heig, realToComplex_mulVec,
        cfc_mulVec_eigenvectorBasis hA f j]
      ext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id,
        id_eq, Complex.ofReal_mul, u]
      rfl
    intro x
    have hx : x = ∑ j : n, (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) j) •
        ⇑(hA.eigenvectorBasis j) := by
      have := congrArg WithLp.ofLp (hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 x))
      simpa using this.symm
    have hcx : Complex.ofReal ∘ x =
        ∑ j : n, ((hA.eigenvectorBasis.repr (WithLp.toLp 2 x) j : ℝ) : ℂ) •
          (Complex.ofReal ∘ ⇑(hA.eigenvectorBasis j)) := by
      conv_lhs => rw [hx]
      ext i
      simp [Finset.sum_apply]
    rw [hcx, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hbasis j]
  intro w
  have hw : w = (Complex.ofReal ∘ (fun i => (w i).re)) +
      Complex.I • (Complex.ofReal ∘ (fun i => (w i).im)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hw, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hreal, hreal]

lemma symMatExp_isHermitian (A : Matrix n n ℝ) : (symMatExp A).IsHermitian :=
  isHermitian_cfc Real.exp

lemma symMatLog_isHermitian (A : Matrix n n ℝ) : (symMatLog A).IsHermitian :=
  isHermitian_cfc Real.log

lemma symMatExp_posDef {A : Matrix n n ℝ} (hA : A.IsHermitian) : (symMatExp A).PosDef :=
  cfc_exp_posDef hA

lemma symMatLog_symMatExp {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    symMatLog (symMatExp A) = A :=
  cfc_log_cfc_exp hA

lemma symMatExp_symMatLog {A : Matrix n n ℝ} (hA : A.PosDef) :
    symMatExp (symMatLog A) = A :=
  cfc_exp_cfc_log hA

lemma trace_symMatExp_nonneg {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    0 ≤ (symMatExp A).trace := by
  rw [symMatExp, trace_cfc_eq_sum hA Real.exp]
  exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le

/-- Operator monotonicity of `symMatLog` on real positive definite matrices. -/
lemma symMatLog_le_symMatLog {A B : Matrix n n ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    symMatLog A ≤ symMatLog B := by
  have hB : B.PosDef := by
    have hBA : (B - A).PosSemidef := hAB
    have hEq : B = A + (B - A) := by abel
    rw [hEq]
    exact hA.add_posSemidef hBA
  rw [← le_realToComplex_iff, symMatLog, symMatLog,
    realToComplex_cfc hA.isHermitian Real.log, realToComplex_cfc hB.isHermitian Real.log]
  exact cfc_log_le_cfc_log_complex (posDef_realToComplex_iff.mpr hA)
    (le_realToComplex_iff.mpr hAB)

/-- Loewner bound `symMatLog (1 + B) ≤ B` for positive semidefinite real `B`. -/
lemma symMatLog_one_add_le {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    symMatLog (1 + B) ≤ B := by
  have h1B : (1 + B).IsHermitian := Matrix.isHermitian_one.add hB.isHermitian
  have hcfc : symMatLog (1 + B) = cfc (fun x => Real.log (1 + x)) B := by
    apply eq_of_mulVec_orthonormalBasis hB.isHermitian.eigenvectorBasis
    intro j
    have heig : (1 + B) *ᵥ ⇑(hB.isHermitian.eigenvectorBasis j) =
        (1 + hB.isHermitian.eigenvalues j) • ⇑(hB.isHermitian.eigenvectorBasis j) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hB.isHermitian.mulVec_eigenvectorBasis j, add_smul,
        one_smul]
    rw [symMatLog, cfc_mulVec_of_mulVec_eq h1B Real.log heig,
      cfc_mulVec_eigenvectorBasis hB.isHermitian]
    rfl
  have hid : B = cfc id B := (cfc_id ℝ B).symm
  rw [hcfc]
  conv_rhs => rw [hid]
  exact cfc_le_cfc_of_eig hB.isHermitian (fun i => scalar_log_one_add_le (hB.eigenvalues_nonneg i))

/-- Trace exponential monotonicity: `A ≤ B → tr(exp A) ≤ tr(exp B)` for real symmetric matrices. -/
lemma trace_symMatExp_mono {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) : (symMatExp A).trace ≤ (symMatExp B).trace := by
  have hY : (realToComplex (symMatExp A)).PosDef :=
    posDef_realToComplex_iff.mpr (symMatExp_posDef hA)
  have hC : (realToComplex (symMatExp B)).PosDef :=
    posDef_realToComplex_iff.mpr (symMatExp_posDef hB)
  have hklein := klein_ineq_complex hY hC
  have hlogY : cfc Real.log (realToComplex (symMatExp A)) = realToComplex A := by
    rw [← realToComplex_cfc (symMatExp_isHermitian A) Real.log]
    exact congrArg realToComplex (symMatLog_symMatExp hA)
  have hlogC : cfc Real.log (realToComplex (symMatExp B)) = realToComplex B := by
    rw [← realToComplex_cfc (symMatExp_isHermitian B) Real.log]
    exact congrArg realToComplex (symMatLog_symMatExp hB)
  rw [hlogY, hlogC] at hklein
  have hreal_mat : realToComplex (symMatExp A) * realToComplex A -
      realToComplex (symMatExp A) * realToComplex B -
      realToComplex (symMatExp A) + realToComplex (symMatExp B) =
      realToComplex (symMatExp B - symMatExp A - symMatExp A * (B - A)) := by
    simp only [realToComplex_sub, realToComplex_mul, Matrix.mul_sub]
    abel
  rw [hreal_mat, realToComplex_trace, Complex.ofReal_re, Matrix.trace_sub, Matrix.trace_sub] at hklein
  -- Show `0 ≤ (symMatExp A * (B - A)).trace` using `exp(A) = exp(A/2) * exp(A/2)`.
  set S : Matrix n n ℝ := cfc (fun x => Real.exp (x / 2)) A
  have hS_herm : S.IsHermitian := isHermitian_cfc (fun x => Real.exp (x / 2))
  have hSS : S * S = symMatExp A := by
    rw [cfc_mul_cfc_eq hA]
    apply eq_of_mulVec_orthonormalBasis hA.eigenvectorBasis
    intro j
    rw [cfc_mulVec_eigenvectorBasis hA, symMatExp, cfc_mulVec_eigenvectorBasis hA]
    rw [← Real.exp_add, add_halves]
  have htr_nonneg : 0 ≤ (symMatExp A * (B - A)).trace := by
    have hcyc : (symMatExp A * (B - A)).trace = (S * (B - A) * S).trace := by
      rw [← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * (B - A)), Matrix.mul_assoc]
    rw [hcyc]
    have hpsd : (B - A).PosSemidef := hAB
    have hSt : Sᵀ = S := by simpa using hS_herm.eq
    have hconj : (S * (B - A) * S).PosSemidef := by
      simpa [hSt] using hpsd.mul_mul_conjTranspose_same S
    exact hconj.trace_nonneg
  linarith

/-- **Lieb Concavity Theorem** (unconditional, real symmetric version):
for any real symmetric `H : Matrix n n ℝ`, `A ↦ tr(exp(H + log A))` is concave on `{A | A.PosDef}`. -/
theorem lieb_concavity_trace_exp {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℝ | A.PosDef}
      (fun A => (symMatExp (H + symMatLog A)).trace) := by
  have hc := lieb_concavity_complex (isHermitian_realToComplex_iff.mpr hH)
  refine ⟨?_, ?_⟩
  · intro A₁ hA₁ A₂ hA₂ t s ht hs hts
    change (t • A₁ + s • A₂).PosDef
    rw [← posDef_realToComplex_iff, realToComplex_add, realToComplex_smul, realToComplex_smul]
    exact hc.1 (posDef_realToComplex_iff.mpr hA₁) (posDef_realToComplex_iff.mpr hA₂) ht hs hts
  · intro A₁ hA₁ A₂ hA₂ t s ht hs hts
    have hstep := hc.2 (posDef_realToComplex_iff.mpr hA₁) (posDef_realToComplex_iff.mpr hA₂)
      ht hs hts
    dsimp only at hstep
    have hA : (t • A₁ + s • A₂).PosDef := by
      rw [← posDef_realToComplex_iff, realToComplex_add, realToComplex_smul, realToComplex_smul]
      exact hc.1 (posDef_realToComplex_iff.mpr hA₁) (posDef_realToComplex_iff.mpr hA₂) ht hs hts
    have htr_eq : ∀ (M : Matrix n n ℝ), M.PosDef →
        ((cfc Real.exp (realToComplex H + cfc Real.log (realToComplex M))).trace).re =
          (symMatExp (H + symMatLog M)).trace := by
      intro M hM
      have hHM : (H + symMatLog M).IsHermitian := hH.add (symMatLog_isHermitian M)
      rw [← realToComplex_cfc hM.isHermitian Real.log]
      change ((cfc Real.exp (realToComplex H + realToComplex (symMatLog M))).trace).re = _
      rw [← realToComplex_add, ← realToComplex_cfc hHM Real.exp, realToComplex_trace,
        Complex.ofReal_re]
      rfl
    rw [← realToComplex_smul, ← realToComplex_smul, ← realToComplex_add] at hstep
    rw [htr_eq A₁ hA₁, htr_eq A₂ hA₂, htr_eq (t • A₁ + s • A₂) hA] at hstep
    exact hstep

/-- Finite Jensen form of Lieb Concavity Theorem:
for any finite probability weights `w` and random real symmetric matrices `X`,
`∑ ω, w ω * tr(exp(H + X ω)) ≤ tr(exp(H + log(∑ ω, w ω • exp(X ω))))`. -/
theorem lieb_jensen_trace_exp {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    {X : Ω → Matrix n n ℝ} (hX : ∀ ω, (X ω).IsHermitian) :
    ∑ ω : Ω, w ω * (symMatExp (H + X ω)).trace ≤
      (symMatExp (H + symMatLog (∑ ω : Ω, w ω • symMatExp (X ω)))).trace := by
  have hconc := lieb_concavity_trace_exp hH
  have hjen := hconc.le_map_sum (t := Finset.univ) (w := w) (p := fun ω => symMatExp (X ω))
    (fun ω _ => hw ω) hw1 (fun ω _ => symMatExp_posDef (hX ω))
  simp only [smul_eq_mul] at hjen
  have hEq : ∑ ω : Ω, w ω * (symMatExp (H + symMatLog (symMatExp (X ω)))).trace =
      ∑ ω : Ω, w ω * (symMatExp (H + X ω)).trace := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [symMatLog_symMatExp (hX ω)]
  rwa [hEq] at hjen

end RealSymmetric

end MatrixBernstein
