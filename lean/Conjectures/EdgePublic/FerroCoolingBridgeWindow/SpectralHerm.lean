import Mathlib

/-
Hermitian functional calculus, Hilbert-Schmidt norm, and Weyl minimax
eigenvalue counting for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

/-- Hilbert-Schmidt squared norm of a complex matrix. -/
def hsNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

lemma hsNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma complex_mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma hsNormSq_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = (hsNormSq A : ℂ) := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, complex_mul_star_eq_norm_sq]

lemma hsNormSq_eq_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = (hsNormSq A : ℂ) := by
  rw [Matrix.trace_mul_comm, hsNormSq_eq_trace_conjTranspose_mul]

lemma hsNormSq_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNormSq Aᴴ = hsNormSq A := by
  have h : (hsNormSq Aᴴ : ℂ) = (hsNormSq A : ℂ) := by
    rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hsNormSq_eq_trace_mul_conjTranspose]
  exact Complex.ofReal_injective h

lemma hsNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold hsNormSq at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hi
    have hij := hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp [hsNormSq]

lemma hsNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  unfold hsNormSq
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma hsNormSq_mul_unitary_right {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℂ) (U : Matrix n k ℂ) (hU : U * Uᴴ = 1) :
    hsNormSq (A * U) = hsNormSq A := by
  have h : (hsNormSq (A * U) : ℂ) = (hsNormSq A : ℂ) := by
    rw [← hsNormSq_eq_trace_mul_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul,
      hsNormSq_eq_trace_mul_conjTranspose]
  exact Complex.ofReal_injective h

lemma hsNormSq_mul_unitary_left {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (U : Matrix m n ℂ) (A : Matrix n k ℂ) (hU : Uᴴ * U = 1) :
    hsNormSq (U * A) = hsNormSq A := by
  have h : (hsNormSq (U * A) : ℂ) = (hsNormSq A : ℂ) := by
    rw [← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
      hsNormSq_eq_trace_conjTranspose_mul]
  exact Complex.ofReal_injective h

lemma norm_trace_conjTranspose_mul_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ hsNormSq A * hsNormSq B := by
  have htr : ‖(Aᴴ * B).trace‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    calc ‖∑ p : m × n, star (A p.1 p.2) * B p.1 p.2‖
        ≤ ∑ p : m × n, ‖star (A p.1 p.2) * B p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have hA : (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) = hsNormSq A := by
    rw [Fintype.sum_prod_type]; rfl
  have hB : (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) = hsNormSq B := by
    rw [Fintype.sum_prod_type]; rfl
  rw [hA, hB] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans hcs

lemma hsNormSq_proj_mul_proj_le {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m m ℂ) (hPh : Pᴴ = P) (hPp : P * P = P) (A : Matrix m n ℂ) :
    hsNormSq (P * A) ≤ hsNormSq A := by
  have hdiff : hsNormSq A = hsNormSq (P * A) + hsNormSq ((1 - P) * A) := by
    have h1 : (hsNormSq A : ℂ) = (hsNormSq (P * A) : ℂ) + (hsNormSq ((1 - P) * A) : ℂ) := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul, ← hsNormSq_eq_trace_conjTranspose_mul,
        ← hsNormSq_eq_trace_conjTranspose_mul, ← Matrix.trace_add]
      congr 1
      have h1P_h : (1 - P)ᴴ = 1 - P := by simp [Matrix.conjTranspose_sub, hPh]
      have h1P_p : (1 - P) * (1 - P) = 1 - P := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPp]
        abel
      calc Aᴴ * A = Aᴴ * (P + (1 - P)) * A := by simp
        _ = Aᴴ * (P * P + (1 - P) * (1 - P)) * A := by rw [hPp, h1P_p]
        _ = Aᴴ * (Pᴴ * P) * A + Aᴴ * ((1 - P)ᴴ * (1 - P)) * A := by
            rw [hPh, h1P_h, Matrix.mul_add, Matrix.add_mul]
        _ = (P * A)ᴴ * (P * A) + ((1 - P) * A)ᴴ * ((1 - P) * A) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_add] using h1)
  linarith [hsNormSq_nonneg ((1 - P) * A)]

/-- Functional calculus `U * diag(φ ∘ eigenvalues) * Uᴴ` for a Hermitian matrix. -/
def hermFunc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => (φ (hA.eigenvalues i) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma eigenvectorUnitary_mul_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

lemma eigenvectorUnitary_conjTranspose_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2

lemma hermFunc_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (φ : ℝ → ℝ) :
    (hermFunc hA φ)ᴴ = hermFunc hA φ := by
  unfold hermFunc
  have hdiag : (Matrix.diagonal (fun i => (φ (hA.eigenvalues i) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (φ (hA.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag, Matrix.mul_assoc]

lemma hermFunc_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (φ ψ : ℝ → ℝ) :
    hermFunc hA φ * hermFunc hA ψ = hermFunc hA (fun x => φ x * ψ x) := by
  unfold hermFunc
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hA
  calc U * diagonal (fun i => (φ (hA.eigenvalues i) : ℂ)) * Uᴴ *
        (U * diagonal (fun i => (ψ (hA.eigenvalues i) : ℂ)) * Uᴴ)
      = U * diagonal (fun i => (φ (hA.eigenvalues i) : ℂ)) * (Uᴴ * U) *
        diagonal (fun i => (ψ (hA.eigenvalues i) : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (φ (hA.eigenvalues i) : ℂ)) *
        diagonal (fun i => (ψ (hA.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((φ (hA.eigenvalues i) * ψ (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i; simp [Complex.ofReal_mul]

lemma hermFunc_sum {d : ℕ} {ι : Type*} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (s : Finset ι) (φ : ι → ℝ → ℝ) :
    hermFunc hA (fun x => ∑ k ∈ s, φ k x) = ∑ k ∈ s, hermFunc hA (φ k) := by
  unfold hermFunc
  simp only [Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma hermFunc_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFunc hA id = A := by
  unfold hermFunc
  have hs := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs.symm

lemma hermFunc_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    hermFunc hA (fun _ => 1) = 1 := by
  unfold hermFunc
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact eigenvectorUnitary_mul_conjTranspose hA

lemma hermFunc_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (φ : ℝ → ℝ) :
    (hermFunc hA φ).trace = ∑ i : Fin d, (φ (hA.eigenvalues i) : ℂ) := by
  unfold hermFunc
  rw [Matrix.trace_mul_cycle, eigenvectorUnitary_conjTranspose_mul hA, Matrix.one_mul,
    Matrix.trace_diagonal]

lemma hermFunc_trace_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (φ : ℝ → ℝ) :
    (hermFunc hA φ).trace.re = ∑ i : Fin d, φ (hA.eigenvalues i) := by
  rw [hermFunc_trace]
  simp [Complex.re_sum]

lemma hermFunc_exp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    hermFunc hA (fun x => Real.exp (-t * x)) = NormedSpace.exp ((-t : ℂ) • A) := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU1 : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hA
  have hU2 : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hA
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => ((-t * hA.eigenvalues i : ℝ) : ℂ))
  have hA_eq : (-t : ℂ) • A = U * D * Uᴴ := by
    rw [← hermFunc_id hA]
    unfold hermFunc D
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Complex.ofReal_mul, Complex.real_smul]
    · simp [h]
  rw [hA_eq]
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ := ⟨U, Uᴴ, hU1, hU2⟩
  have hexp_conj : NormedSpace.exp (U * D * Uᴴ) = U * NormedSpace.exp D * Uᴴ :=
    Matrix.exp_units_conj u D
  rw [hexp_conj]
  unfold hermFunc
  congr 2
  rw [Matrix.exp_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
  · simp [h]

lemma hermFunc_nonneg_proj_trace_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (P : Matrix (Fin d) (Fin d) ℂ) (hPh : Pᴴ = P) (hPp : P * P = P) :
    0 ≤ (P * hermFunc hA φ).trace.re ∧
    (P * hermFunc hA φ).trace.re ≤ (hermFunc hA φ).trace.re := by
  let S := hermFunc hA (fun x => Real.sqrt (φ x))
  have hSh : Sᴴ = S := hermFunc_conjTranspose hA _
  have hSS : S * S = hermFunc hA φ := by
    rw [hermFunc_mul]
    congr 1; funext x; exact Real.mul_self_sqrt (hφ x)
  have htr_P : (P * hermFunc hA φ).trace = (hsNormSq (P * S) : ℂ) := by
    rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * S) S,
      ← hsNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, hSh, hPh,
      Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPp]
  have htr_1 : (hermFunc hA φ).trace = (hsNormSq S : ℂ) := by
    rw [← hSS]
    nth_rw 1 [← hSh]
    exact hsNormSq_eq_trace_conjTranspose_mul S
  have hre_P : (P * hermFunc hA φ).trace.re = hsNormSq (P * S) := by
    rw [htr_P, Complex.ofReal_re]
  have hre_1 : (hermFunc hA φ).trace.re = hsNormSq S := by
    rw [htr_1, Complex.ofReal_re]
  rw [hre_P, hre_1]
  exact ⟨hsNormSq_nonneg _, hsNormSq_proj_mul_proj_le P hPh hPp S⟩

/-- Eigenvalue counting function `#{i | λ_i ≤ thresh}` for a Hermitian matrix. -/
def eigCount {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (thresh : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin d => hH.eigenvalues i ≤ thresh).card

lemma eigCount_mono {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    eigCount hH t₁ ≤ eigCount hH t₂ := by
  unfold eigCount
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans ht

lemma eigCount_le_dim {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (thresh : ℝ) :
    eigCount hH thresh ≤ d := by
  unfold eigCount
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)

private lemma quad_eq_sum_of_eigenbasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Fin d))) (lam : ι → ℝ)
    (heig : ∀ a : ι, H *ᵥ (b a).ofLp = (lam a : ℂ) • (b a).ofLp)
    (v : EuclideanSpace ℂ (Fin d)) :
    (star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)).re =
      ∑ a : ι, lam a * ‖inner ℂ (b a) v‖ ^ 2 := by
  have hv := (b.sum_repr' v).symm
  have hHv : H *ᵥ v.ofLp =
      ∑ a : ι, ((lam a : ℂ) * inner ℂ (b a) v) • (b a).ofLp := by
    conv_lhs => rw [hv]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [heig a, smul_smul, mul_comm]
  have hdot : star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) =
      ∑ a : ι, (lam a : ℂ) * ((‖inner ℂ (b a) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hHv, dotProduct_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hin : star v.ofLp ⬝ᵥ (b a).ofLp = star (inner ℂ (b a) v) := by
      rw [← inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hin, mul_assoc, complex_mul_star_eq_norm_sq]
  rw [hdot, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma herm_quad_eq_sum_eigenvalues {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℂ (Fin d)) :
    (star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)).re =
      ∑ i : Fin d, hH.eigenvalues i * ‖inner ℂ (hH.eigenvectorBasis i) v‖ ^ 2 := by
  refine quad_eq_sum_of_eigenbasis hH.eigenvectorBasis hH.eigenvalues (fun i => ?_) v
  have hmul := hH.mulVec_eigenvectorBasis i
  ext j
  have hj := congr_fun hmul j
  simpa [Pi.smul_apply, Complex.real_smul] using hj

lemma norm_sq_eq_sum_eigenvectorBasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℂ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, ‖inner ℂ (hH.eigenvectorBasis i) v‖ ^ 2 :=
  (hH.eigenvectorBasis.sum_sq_norm_inner_right v).symm

private lemma card_eigenbasis_le_of_quad_le {d : ℕ}
    {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ (EuclideanSpace ℂ (Fin d))) (lam₁ : ι₁ → ℝ)
    (hquad₁ : ∀ v : EuclideanSpace ℂ (Fin d),
      (star v.ofLp ⬝ᵥ (H₁ *ᵥ v.ofLp)).re = ∑ a : ι₁, lam₁ a * ‖inner ℂ (b₁ a) v‖ ^ 2)
    (b₂ : OrthonormalBasis ι₂ ℂ (EuclideanSpace ℂ (Fin d))) (lam₂ : ι₂ → ℝ)
    (hquad₂ : ∀ v : EuclideanSpace ℂ (Fin d),
      (star v.ofLp ⬝ᵥ (H₂ *ᵥ v.ofLp)).re = ∑ a : ι₂, lam₂ a * ‖inner ℂ (b₂ a) v‖ ^ 2)
    (hle : ∀ v : EuclideanSpace ℂ (Fin d),
      (star v.ofLp ⬝ᵥ (H₁ *ᵥ v.ofLp)).re ≤ (star v.ofLp ⬝ᵥ (H₂ *ᵥ v.ofLp)).re)
    (thresh : ℝ) :
    (Finset.univ.filter fun a : ι₂ => lam₂ a ≤ thresh).card ≤
      (Finset.univ.filter fun a : ι₁ => lam₁ a ≤ thresh).card := by
  by_contra hgt
  push Not at hgt
  have hcard₁_tot : Fintype.card ι₁ = d := by
    have h1 := Module.finrank_eq_card_basis b₁.toBasis
    have h2 : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
    omega
  let S₂ := Finset.univ.filter fun a : ι₂ => lam₂ a ≤ thresh
  let S₁ := Finset.univ.filter fun a : ι₁ => thresh < lam₁ a
  have hcard1 : S₁.card = d - (Finset.univ.filter fun a : ι₁ => lam₁ a ≤ thresh).card := by
    have hdisj : Disjoint S₁ (Finset.univ.filter fun a : ι₁ => lam₁ a ≤ thresh) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h2 h1
    have hunion : S₁ ∪ (Finset.univ.filter fun a : ι₁ => lam₁ a ≤ thresh) = Finset.univ := by
      ext a; simp only [S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge thresh (lam₁ a)
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcard₁_tot] at htot
    omega
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    Submodule.span ℂ (Set.range fun a : S₂ => b₂ a.1)
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    Submodule.span ℂ (Set.range fun a : S₁ => b₁ a.1)
  have hdimU : Module.finrank ℂ U = S₂.card := by
    have hli : LinearIndependent ℂ (fun a : S₂ => b₂ a.1) :=
      b₂.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hdimW : Module.finrank ℂ W = S₁.card := by
    have hli : LinearIndependent ℂ (fun a : S₁ => b₁ a.1) :=
      b₁.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hsup : Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≤ d := by
    calc Module.finrank ℂ (U ⊔ W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
        ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.finrank_le _
      _ = d := by simp
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hinf_pos : 0 < Module.finrank ℂ (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) := by
    have hle_tot : (Finset.univ.filter fun a : ι₁ => lam₁ a ≤ thresh).card ≤ d :=
      (Finset.card_le_univ _).trans_eq hcard₁_tot
    change _ < S₂.card at hgt
    omega
  have hne_bot : (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hinf_pos; exact lt_irrefl 0 hinf_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨hvU, hvW⟩ := Submodule.mem_inf.mp hv_mem
  have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hU_orth : ∀ a : ι₂, a ∉ S₂ → inner ℂ (b₂ a) v = 0 := by
    intro a ha
    refine Submodule.span_induction (p := fun x _ => inner ℂ (b₂ a) x = 0)
      ?_ (inner_zero_right _) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hvU
    rintro _ ⟨j, rfl⟩
    exact b₂.orthonormal.2 (fun h => ha (h ▸ j.2))
  have hW_orth : ∀ a : ι₁, a ∉ S₁ → inner ℂ (b₁ a) v = 0 := by
    intro a ha
    refine Submodule.span_induction (p := fun x _ => inner ℂ (b₁ a) x = 0)
      ?_ (inner_zero_right _) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) hvW
    rintro _ ⟨j, rfl⟩
    exact b₁.orthonormal.2 (fun h => ha (h ▸ j.2))
  have hupper : (star v.ofLp ⬝ᵥ (H₂ *ᵥ v.ofLp)).re ≤ thresh * ‖v‖ ^ 2 := by
    rw [hquad₂ v, (b₂.sum_sq_norm_inner_right v).symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ S₂
    · exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp ha).2 (sq_nonneg _)
    · rw [hU_orth a ha, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
  have hlower : thresh * ‖v‖ ^ 2 < (star v.ofLp ⬝ᵥ (H₁ *ᵥ v.ofLp)).re := by
    rw [hquad₁ v, (b₁.sum_sq_norm_inner_right v).symm, Finset.mul_sum]
    have hex : ∃ a ∈ S₁, 0 < ‖inner ℂ (b₁ a) v‖ ^ 2 := by
      by_contra hall
      push Not at hall
      have hz : ‖v‖ ^ 2 = 0 := by
        rw [(b₁.sum_sq_norm_inner_right v).symm]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a ∈ S₁
        · exact le_antisymm (hall a ha) (sq_nonneg _)
        · rw [hW_orth a ha, norm_zero, zero_pow (by norm_num)]
      linarith
    obtain ⟨a0, ha0, hpos0⟩ := hex
    refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a0, Finset.mem_univ a0, ?_⟩
    · by_cases ha : a ∈ S₁
      · exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp ha).2.le (sq_nonneg _)
      · rw [hW_orth a ha, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
    · exact mul_lt_mul_of_pos_right (Finset.mem_filter.mp ha0).2 hpos0
  linarith [hle v]

/-- Weyl minimax comparison for `eigCount`: if `H₁ ≤ H₂` as quadratic forms,
then `eigCount H₂ thresh ≤ eigCount H₁ thresh`. -/
lemma eigCount_minimax {d : ℕ} {H₁ H₂ : Matrix (Fin d) (Fin d) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hle : ∀ v : EuclideanSpace ℂ (Fin d),
      (star v.ofLp ⬝ᵥ (H₁ *ᵥ v.ofLp)).re ≤ (star v.ofLp ⬝ᵥ (H₂ *ᵥ v.ofLp)).re)
    (thresh : ℝ) :
    eigCount hH₂ thresh ≤ eigCount hH₁ thresh :=
  card_eigenbasis_le_of_quad_le hH₁.eigenvectorBasis hH₁.eigenvalues
    (herm_quad_eq_sum_eigenvalues hH₁)
    hH₂.eigenvectorBasis hH₂.eigenvalues
    (herm_quad_eq_sum_eigenvalues hH₂) hle thresh

lemma eigCount_eq_card_eigenbasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Fin d))) (lam : ι → ℝ)
    (heig : ∀ a : ι, H *ᵥ (b a).ofLp = (lam a : ℂ) • (b a).ofLp)
    (thresh : ℝ) :
    eigCount hH thresh = (Finset.univ.filter fun a : ι => lam a ≤ thresh).card := by
  have hqb := quad_eq_sum_of_eigenbasis b lam heig
  have hqh := herm_quad_eq_sum_eigenvalues hH
  exact le_antisymm
    (card_eigenbasis_le_of_quad_le b lam hqb hH.eigenvectorBasis hH.eigenvalues hqh
      (fun _ => le_rfl) thresh)
    (card_eigenbasis_le_of_quad_le hH.eigenvectorBasis hH.eigenvalues hqh b lam hqb
      (fun _ => le_rfl) thresh)

lemma eigCount_unitary_conj {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hH' : (Uᴴ * H * U).IsHermitian) (thresh : ℝ) :
    eigCount hH' thresh = eigCount hH thresh := by
  let eL : EuclideanSpace ℂ (Fin d) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (Uᴴ *ᵥ v.ofLp)
      invFun := fun v => WithLp.toLp 2 (U *ᵥ v.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun v => by
        ext i; change (U *ᵥ (Uᴴ *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      right_inv := fun v => by
        ext i; change (Uᴴ *ᵥ (U *ᵥ v.ofLp)) i = v.ofLp i
        rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec] }
  let eU : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    { toLinearEquiv := eL
      norm_map' := fun v => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have hnorm : ∀ w : EuclideanSpace ℂ (Fin d),
            ‖w‖ ^ 2 = (star w.ofLp ⬝ᵥ w.ofLp).re := by
          intro w
          have h1 : (‖w‖ ^ 2 : ℝ) = (inner ℂ w w).re := by
            rw [inner_self_eq_norm_sq_to_K]
            change ‖w‖ ^ 2 = ((‖w‖ : ℂ) ^ 2).re
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
          congr 1; simp [dotProduct, mul_comm]
        rw [hnorm, hnorm]
        change (star (Uᴴ *ᵥ v.ofLp) ⬝ᵥ (Uᴴ *ᵥ v.ofLp)).re = _
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hU2, Matrix.vecMul_one] }
  let b := hH.eigenvectorBasis.map eU
  have heig : ∀ i : Fin d, (Uᴴ * H * U) *ᵥ (b i).ofLp = (hH.eigenvalues i : ℂ) • (b i).ofLp := by
    intro i
    change (Uᴴ * H * U) *ᵥ (Uᴴ *ᵥ (hH.eigenvectorBasis i).ofLp) =
      (hH.eigenvalues i : ℂ) • (Uᴴ *ᵥ (hH.eigenvectorBasis i).ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᴴ * H), hU2, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hmul : H *ᵥ (hH.eigenvectorBasis i).ofLp =
        (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
      ext j
      have hj := congr_fun (hH.mulVec_eigenvectorBasis i) j
      simpa [Pi.smul_apply, Complex.real_smul] using hj
    rw [hmul, Matrix.mulVec_smul]
  exact eigCount_eq_card_eigenbasis hH' b hH.eigenvalues heig thresh

lemma eigCount_pos_iff_exists_vec {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (thresh : ℝ) :
    0 < eigCount hH thresh ↔
      ∃ v : EuclideanSpace ℂ (Fin d), v ≠ 0 ∧
        (star v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)).re ≤ thresh * ‖v‖ ^ 2 := by
  constructor
  · intro hpos
    unfold eigCount at hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hle : hH.eigenvalues i ≤ thresh := (Finset.mem_filter.mp hi).2
    refine ⟨hH.eigenvectorBasis i, hH.eigenvectorBasis.orthonormal.ne_zero i, ?_⟩
    rw [herm_quad_eq_sum_eigenvalues hH, norm_sq_eq_sum_eigenvectorBasis hH]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · intro j _ hji; rw [hH.eigenvectorBasis.orthonormal.2 hji, norm_zero, zero_pow (by norm_num)]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hji
      rw [hH.eigenvectorBasis.orthonormal.2 hji, norm_zero, zero_pow (by norm_num), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨v, hv_ne, hle⟩
    by_contra h0
    have hcard0 : eigCount hH thresh = 0 := by omega
    have hall : ∀ i : Fin d, thresh < hH.eigenvalues i := by
      intro i
      by_contra h
      push Not at h
      have hmem : i ∈ Finset.univ.filter fun j : Fin d => hH.eigenvalues j ≤ thresh :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hpos : 0 < eigCount hH thresh := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    rw [herm_quad_eq_sum_eigenvalues hH v, norm_sq_eq_sum_eigenvectorBasis hH v,
      Finset.mul_sum] at hle
    have hex : ∃ i : Fin d, 0 < ‖inner ℂ (hH.eigenvectorBasis i) v‖ ^ 2 := by
      by_contra h
      push Not at h
      have hz : ‖v‖ ^ 2 = 0 := by
        rw [norm_sq_eq_sum_eigenvectorBasis hH v]
        exact Finset.sum_eq_zero fun i _ => le_antisymm (h i) (sq_nonneg _)
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hlt : ∑ i : Fin d, thresh * ‖inner ℂ (hH.eigenvectorBasis i) v‖ ^ 2 <
        ∑ i : Fin d, hH.eigenvalues i * ‖inner ℂ (hH.eigenvectorBasis i) v‖ ^ 2 :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hall i).le (sq_nonneg _))
        ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_right (hall i0) hi0⟩
    linarith

lemma eigCount_le_exp_trace {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (thresh : ℝ) :
    (eigCount hH thresh : ℝ) ≤
      Real.exp (t * thresh) * (hermFunc hH (fun x => Real.exp (-t * x))).trace.re := by
  rw [hermFunc_trace_re, Finset.mul_sum]
  have hcard : (eigCount hH thresh : ℝ) =
      ∑ _ ∈ Finset.univ.filter (fun i : Fin d => hH.eigenvalues i ≤ thresh), (1 : ℝ) := by
    simp [eigCount]
  rw [hcard]
  calc ∑ _ ∈ Finset.univ.filter (fun i : Fin d => hH.eigenvalues i ≤ thresh), (1 : ℝ)
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => hH.eigenvalues i ≤ thresh),
          Real.exp (t * thresh) * Real.exp (-t * hH.eigenvalues i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle : hH.eigenvalues i ≤ thresh := (Finset.mem_filter.mp hi).2
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ i : Fin d, Real.exp (t * thresh) * Real.exp (-t * hH.eigenvalues i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i => by positivity

end FerroBridge
