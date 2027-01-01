import Mathlib
import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.Common

/-
Finite-dimensional quantum relative entropy, entropy subadditivity,
SU(2) highest-weight pinching, free-vs-periodic cube comparison,
block spin concentration, and cycle-density concentration (Z9)
for Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

section MatEntropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Functional calculus for real symmetric matrices via spectral theorem. -/
def matFun (A : Matrix n n ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℝ :=
  (hA.eigenvectorUnitary : Matrix n n ℝ) *
    Matrix.diagonal (fun i => f (hA.eigenvalues i)) *
    star (hA.eigenvectorUnitary : Matrix n n ℝ)

lemma matFun_apply_eq (A : Matrix n n ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    matFun A hA f =
      (hA.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i => f (hA.eigenvalues i)) *
        (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  rfl

lemma unitary_mul_transpose (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ) * (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h

lemma transpose_mul_unitary (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h

lemma matFun_symm (A : Matrix n n ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (matFun A hA f).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, matFun_apply_eq,
    transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

lemma matFun_id (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    matFun A hA id = A := by
  have h := hA.spectral_theorem
  rw [matFun_apply_eq]
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h.symm

lemma matFun_const (A : Matrix n n ℝ) (hA : A.IsHermitian) (c : ℝ) :
    matFun A hA (fun _ => c) = c • (1 : Matrix n n ℝ) := by
  rw [matFun_apply_eq, show Matrix.diagonal (fun _ : n => c) = c • (1 : Matrix n n ℝ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, unitary_mul_transpose]

lemma matFun_mul (A : Matrix n n ℝ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matFun A hA f * matFun A hA g = matFun A hA (fun x => f x * g x) := by
  rw [matFun_apply_eq, matFun_apply_eq, matFun_apply_eq]
  set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have ht : Uᵀ * U = 1 := transpose_mul_unitary A hA
  calc U * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ *
        (U * diagonal (fun i => g (hA.eigenvalues i)) * Uᵀ)
      = U * diagonal (fun i => f (hA.eigenvalues i)) * (Uᵀ * U) *
        diagonal (fun i => g (hA.eigenvalues i)) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => f (hA.eigenvalues i)) *
        diagonal (fun i => g (hA.eigenvalues i))) * Uᵀ := by
        rw [ht, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f (hA.eigenvalues i) * g (hA.eigenvalues i)) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

lemma matFun_add (A : Matrix n n ℝ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matFun A hA f + matFun A hA g = matFun A hA (fun x => f x + g x) := by
  rw [matFun_apply_eq, matFun_apply_eq, matFun_apply_eq, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring

lemma matFun_smul (A : Matrix n n ℝ) (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    c • matFun A hA f = matFun A hA (fun x => c * f x) := by
  rw [matFun_apply_eq, matFun_apply_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; simp [Matrix.diagonal_apply]

lemma matFun_trace (A : Matrix n n ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix.trace (matFun A hA f) = ∑ i : n, f (hA.eigenvalues i) := by
  rw [matFun_apply_eq, Matrix.trace_mul_cycle, transpose_mul_unitary, one_mul,
    Matrix.trace_diagonal]

lemma matFun_pow (A : Matrix n n ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) (k : ℕ) :
    (matFun A hA f) ^ k = matFun A hA (fun x => (f x) ^ k) := by
  induction k with
  | zero => simpa [pow_zero] using (matFun_const A hA 1).symm
  | succ k ih =>
    rw [pow_succ, ih, matFun_mul]
    rfl

lemma matFun_id_eq (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := matFun_id A hA
  rw [matFun_apply_eq] at h
  exact h.symm

lemma matFun_exp (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    matFun A hA Real.exp = NormedSpace.exp A := by
  rw [matFun_apply_eq]
  set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set D := Matrix.diagonal hA.eigenvalues
  have hAeq : A = U * D * Uᵀ := matFun_id_eq A hA
  have h1 : Uᵀ * U = 1 := transpose_mul_unitary A hA
  have h2 : U * Uᵀ = 1 := unitary_mul_transpose A hA
  have hpow : ∀ k : ℕ, A ^ k = U * D ^ k * Uᵀ := by
    intro k; induction k with
    | zero => simp [h2]
    | succ k ih =>
      rw [pow_succ, ih, hAeq]
      calc U * D ^ k * Uᵀ * (U * D * Uᵀ)
          = U * D ^ k * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * Uᵀ := by rw [h1, mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D ^ (k + 1) * Uᵀ := by rw [← pow_succ]
  have hhs1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
  have hhs2 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • D ^ k) (NormedSpace.exp D) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) D).hasSum
  have hcont : Continuous (fun M : Matrix n n ℝ => U * M * Uᵀ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  let φ : Matrix n n ℝ →+ Matrix n n ℝ :=
    AddMonoidHom.mk' (fun M => U * M * Uᵀ) (fun M N => by
      simp only [Matrix.mul_add, Matrix.add_mul])
  have hhs3 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) (U * NormedSpace.exp D * Uᵀ) := by
    refine (hhs2.map φ hcont).congr_fun fun k => ?_
    change (k.factorial : ℝ)⁻¹ • A ^ k = U * ((k.factorial : ℝ)⁻¹ • D ^ k) * Uᵀ
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hpow k]
  rw [hhs1.unique hhs3, show D = Matrix.diagonal hA.eigenvalues from rfl, Matrix.exp_diagonal]
  refine congrArg (fun M => U * M * Uᵀ) (congrArg Matrix.diagonal (funext fun i => ?_))
  rw [Real.exp_eq_exp_ℝ]
  have hL : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (hA.eigenvalues i) ^ k)
      (NormedSpace.exp (hA.eigenvalues i)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (hA.eigenvalues i)).hasSum
  have hR : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (hA.eigenvalues i) ^ k)
      (NormedSpace.exp hA.eigenvalues i) := by
    have h0 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • hA.eigenvalues ^ k)
        (NormedSpace.exp hA.eigenvalues) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) hA.eigenvalues).hasSum
    exact Pi.hasSum.mp h0 i
  exact hL.unique hR

lemma matFun_posSemidef (A : Matrix n n ℝ) (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : n, 0 ≤ f (hA.eigenvalues i)) :
    (matFun A hA f).PosSemidef := by
  rw [matFun_apply_eq]
  set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hsqrt : U * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ =
      (U * diagonal (fun i => Real.sqrt (f (hA.eigenvalues i)))) *
      (U * diagonal (fun i => Real.sqrt (f (hA.eigenvalues i))))ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose,
      Matrix.mul_assoc U, Matrix.mul_assoc U, ← Matrix.mul_assoc (diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr 2; congr 1; funext i; exact (Real.mul_self_sqrt (hf i)).symm
  rw [hsqrt]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Spectral independence of `matFun`: if `B` is symmetric with the same action on `A`'s eigenbasis,
    specifically `trace (matFun A hA f)` equals `∑ i, f (lam i)` for any orthogonal diagonalization. -/
lemma matFun_eq_of_diag (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (V : Matrix n n ℝ) (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (d : n → ℝ) (hAV : A = V * diagonal d * Vᵀ) (f : ℝ → ℝ) :
    matFun A hA f = V * diagonal (fun i => f (d i)) * Vᵀ := by
  set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set W := Uᵀ * V
  have hU1 : U * Uᵀ = 1 := unitary_mul_transpose A hA
  have hU2 : Uᵀ * U = 1 := transpose_mul_unitary A hA
  have hW : diagonal hA.eigenvalues * W = W * diagonal d := by
    have hA1 : A = U * diagonal hA.eigenvalues * Uᵀ := matFun_id_eq A hA
    have he := hA1.symm.trans hAV
    calc diagonal hA.eigenvalues * (Uᵀ * V)
        = (Uᵀ * U) * diagonal hA.eigenvalues * (Uᵀ * V) := by rw [hU2, one_mul]
      _ = Uᵀ * (U * diagonal hA.eigenvalues * Uᵀ) * V := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (V * diagonal d * Vᵀ) * V := by rw [he]
      _ = Uᵀ * V * diagonal d * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * V) * diagonal d := by rw [hV2, mul_one]
  have hWf : diagonal (fun i => f (hA.eigenvalues i)) * W = W * diagonal (fun i => f (d i)) := by
    ext i j
    have hij := congrFun (congrFun hW i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases he : hA.eigenvalues i = d j
    · rw [he, mul_comm]
    · have hw0 : W i j = 0 := by
        have : (hA.eigenvalues i - d j) * W i j = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr he)
      simp [hw0]
  rw [matFun_apply_eq]
  calc U * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ
      = U * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ * (V * Vᵀ) := by rw [hV1, mul_one]
    _ = U * (diagonal (fun i => f (hA.eigenvalues i)) * W) * Vᵀ := by simp only [W, Matrix.mul_assoc]
    _ = U * (W * diagonal (fun i => f (d i))) * Vᵀ := by rw [hWf]
    _ = (U * Uᵀ) * V * diagonal (fun i => f (d i)) * Vᵀ := by simp only [W, Matrix.mul_assoc]
    _ = V * diagonal (fun i => f (d i)) * Vᵀ := by rw [hU1, one_mul]

/-- If `A` commutes with a symmetric matrix `B`, then `matFun A hA f` commutes with `B`. -/
lemma matFun_comm (A B : Matrix n n ℝ) (hA : A.IsHermitian) (hcomm : A * B = B * A) (f : ℝ → ℝ) :
    matFun A hA f * B = B * matFun A hA f := by
  set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU1 : U * Uᵀ = 1 := unitary_mul_transpose A hA
  have hU2 : Uᵀ * U = 1 := transpose_mul_unitary A hA
  have hA1 : A = U * diagonal hA.eigenvalues * Uᵀ := matFun_id_eq A hA
  set C := Uᵀ * B * U
  have hCD : diagonal hA.eigenvalues * C = C * diagonal hA.eigenvalues := by
    have hl : diagonal hA.eigenvalues * C = Uᵀ * (A * B) * U := by
      conv_rhs => rw [hA1]
      calc diagonal hA.eigenvalues * (Uᵀ * B * U)
          = (Uᵀ * U) * diagonal hA.eigenvalues * Uᵀ * B * U := by rw [hU2, one_mul]; simp only [Matrix.mul_assoc]
        _ = Uᵀ * ((U * diagonal hA.eigenvalues * Uᵀ) * B) * U := by simp only [Matrix.mul_assoc]
    have hr : C * diagonal hA.eigenvalues = Uᵀ * (B * A) * U := by
      conv_rhs => rw [hA1]
      calc (Uᵀ * B * U) * diagonal hA.eigenvalues
          = Uᵀ * B * U * diagonal hA.eigenvalues * (Uᵀ * U) := by rw [hU2, mul_one]
        _ = Uᵀ * (B * (U * diagonal hA.eigenvalues * Uᵀ)) * U := by simp only [Matrix.mul_assoc]
    rw [hl, hr, hcomm]
  have hCf : diagonal (fun i => f (hA.eigenvalues i)) * C =
      C * diagonal (fun i => f (hA.eigenvalues i)) := by
    ext i j
    have hij := congrFun (congrFun hCD i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases he : hA.eigenvalues i = hA.eigenvalues j
    · rw [he, mul_comm]
    · have hc0 : C i j = 0 := by
        have : (hA.eigenvalues i - hA.eigenvalues j) * C i j = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr he)
      simp [hc0]
  rw [matFun_apply_eq]
  have hB : B = U * C * Uᵀ := by
    calc B = (U * Uᵀ) * B * (U * Uᵀ) := by rw [hU1, one_mul, mul_one]
      _ = U * C * Uᵀ := by simp only [C, Matrix.mul_assoc]
  rw [hB]
  calc U * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ * (U * C * Uᵀ)
      = U * diagonal (fun i => f (hA.eigenvalues i)) * (Uᵀ * U) * C * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => f (hA.eigenvalues i)) * C) * Uᵀ := by rw [hU2, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (C * diagonal (fun i => f (hA.eigenvalues i))) * Uᵀ := by rw [hCf]
    _ = U * C * (Uᵀ * U) * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ := by rw [hU2, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * C * Uᵀ * (U * diagonal (fun i => f (hA.eigenvalues i)) * Uᵀ) := by simp only [Matrix.mul_assoc]

/-- Real function `x * log x` (with `0 * log 0 = 0`). -/
def xlogx (x : ℝ) : ℝ := x * Real.log x

/-- Quantum negative entropy `Tr(ρ log ρ)`. -/
def negEnt (ρ : Matrix n n ℝ) (hρ : ρ.IsHermitian) : ℝ :=
  Matrix.trace (matFun ρ hρ xlogx)

/-- Quantum relative entropy `Tr(ρ log ρ) - Tr(ρ log γ)`. -/
def qRelEnt (ρ : Matrix n n ℝ) (hρ : ρ.IsHermitian) (γ : Matrix n n ℝ) (hγ : γ.IsHermitian) : ℝ :=
  Matrix.trace (matFun ρ hρ xlogx) - Matrix.trace (ρ * matFun γ hγ Real.log)

lemma xlogx_sub_mul_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ xlogx x - x * Real.log y := by
  by_cases h0 : x = 0
  · subst h0; simp [xlogx]; linarith
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxp)
    rw [Real.log_div hy.ne' hxp.ne'] at hlog
    have := mul_le_mul_of_nonneg_left hlog hxp.le
    unfold xlogx
    have hmul : x * (y / x - 1) = y - x := by field_simp
    linarith

/-- Klein's inequality: `qRelEnt ρ γ ≥ 0` for symmetric PSD `ρ` and symmetric PD `γ` with `Tr ρ = Tr γ`. -/
lemma qRelEnt_nonneg (ρ : Matrix n n ℝ) (hρ : ρ.IsHermitian) (hρ_nn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (γ : Matrix n n ℝ) (hγ : γ.IsHermitian) (hγ_pos : ∀ j, 0 < hγ.eigenvalues j)
    (htr : Matrix.trace ρ = Matrix.trace γ) :
    0 ≤ qRelEnt ρ hρ γ hγ := by
  set U := (hρ.eigenvectorUnitary : Matrix n n ℝ)
  set V := (hγ.eigenvectorUnitary : Matrix n n ℝ)
  set W := Uᵀ * V
  have hrow : ∀ i : n, ∑ j : n, (W i j) ^ 2 = 1 := by
    intro i
    have h : (W * Wᵀ) i i = 1 := by
      have hm : W * Wᵀ = 1 := by
        calc (Uᵀ * V) * (Uᵀ * V)ᵀ = Uᵀ * (V * Vᵀ) * U := by
              rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [unitary_mul_transpose γ hγ, mul_one, transpose_mul_unitary ρ hρ]
      rw [hm]; simp
    simpa [Matrix.mul_apply, sq] using h
  have hcol : ∀ j : n, ∑ i : n, (W i j) ^ 2 = 1 := by
    intro j
    have h : (Wᵀ * W) j j = 1 := by
      have hm : Wᵀ * W = 1 := by
        calc (Uᵀ * V)ᵀ * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by
              rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [unitary_mul_transpose ρ hρ, mul_one, transpose_mul_unitary γ hγ]
      rw [hm]; simp
    simpa [Matrix.mul_apply, sq] using h
  have hterm1 : Matrix.trace (matFun ρ hρ xlogx) =
      ∑ i : n, ∑ j : n, (W i j) ^ 2 * xlogx (hρ.eigenvalues i) := by
    rw [matFun_trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, one_mul]
  have hρeq : ρ = U * diagonal hρ.eigenvalues * Uᵀ := matFun_id_eq ρ hρ
  have hterm2 : Matrix.trace (ρ * matFun γ hγ Real.log) =
      ∑ i : n, ∑ j : n, (W i j) ^ 2 * (hρ.eigenvalues i * Real.log (hγ.eigenvalues j)) := by
    conv_lhs => rw [hρeq]
    rw [matFun_apply_eq γ hγ Real.log]
    have hcyc : Matrix.trace (U * diagonal hρ.eigenvalues * Uᵀ *
        (V * diagonal (fun j => Real.log (hγ.eigenvalues j)) * Vᵀ)) =
        Matrix.trace ((diagonal hρ.eigenvalues * W) *
        (diagonal (fun j => Real.log (hγ.eigenvalues j)) * Wᵀ)) := by
      rw [show U * diagonal hρ.eigenvalues * Uᵀ *
          (V * diagonal (fun j => Real.log (hγ.eigenvalues j)) * Vᵀ) =
          U * ((diagonal hρ.eigenvalues * W) *
          (diagonal (fun j => Real.log (hγ.eigenvalues j)) * Vᵀ)) by simp only [W, Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm U]
      simp only [Matrix.mul_assoc]
      rw [show Vᵀ * U = Wᵀ by rw [transpose_mul, transpose_transpose]]
    rw [hcyc]
    have h1 : ∀ i j : n, (diagonal hρ.eigenvalues * W) i j = hρ.eigenvalues i * W i j :=
      fun i j => Matrix.diagonal_mul _ _ i j
    have h2 : ∀ i j : n, (diagonal (fun k => Real.log (hγ.eigenvalues k)) * Wᵀ) j i =
        Real.log (hγ.eigenvalues j) * W i j :=
      fun i j => by rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h1, h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdiff_tr : ∑ i : n, ∑ j : n, (W i j) ^ 2 * (hρ.eigenvalues i - hγ.eigenvalues j) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hs1 : ∑ i : n, ∑ j : n, (W i j) ^ 2 * hρ.eigenvalues i = Matrix.trace ρ := by
      have := matFun_trace ρ hρ id
      rw [matFun_id] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hrow i, one_mul]; rfl
    have hs2 : ∑ i : n, ∑ j : n, (W i j) ^ 2 * hγ.eigenvalues j = Matrix.trace γ := by
      have := matFun_trace γ hγ id
      rw [matFun_id] at this
      rw [this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hcol j, one_mul]; rfl
    linarith
  unfold qRelEnt
  rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc (0 : ℝ)
      = ∑ i : n, ∑ j : n, (W i j) ^ 2 * (hρ.eigenvalues i - hγ.eigenvalues j) := hdiff_tr.symm
    _ ≤ ∑ i : n, ∑ j : n,
        ((W i j) ^ 2 * xlogx (hρ.eigenvalues i) -
         (W i j) ^ 2 * (hρ.eigenvalues i * Real.log (hγ.eigenvalues j))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (xlogx_sub_mul_log (hρ_nn i) (hγ_pos j)) (sq_nonneg _)

/-- Gibbs variational principle: `Tr(ρ A) ≤ log Tr(exp A) + Tr(ρ log ρ)`. -/
private lemma dp_conj_mulVec {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (U : Matrix m₁ m₂ ℝ) (D : Matrix m₂ m₂ ℝ) (v : m₁ → ℝ) :
    dotProduct v ((U * D * Uᵀ).mulVec v) = dotProduct (Uᵀ.mulVec v) (D.mulVec (Uᵀ.mulVec v)) := by
  have hvt : v ᵥ* U = Uᵀ.mulVec v := by
    funext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mul_assoc U, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvt,
    ← Matrix.mulVec_mulVec]

lemma gibbs_var (ρ : Matrix n n ℝ) (hρ : ρ.IsHermitian) (hρ_nn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (htr : Matrix.trace ρ = 1) (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    Matrix.trace (ρ * A) ≤ Real.log (Matrix.trace (NormedSpace.exp A)) + negEnt ρ hρ := by
  set Z := Matrix.trace (NormedSpace.exp A)
  have hZ : 0 < Z := by
    rw [show Z = Matrix.trace (matFun A hA Real.exp) by rw [matFun_exp], matFun_trace]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) (by
      by_contra hne
      have he : ∀ i : n, i ∉ (univ : Finset n) := fun i hi => hne ⟨i, hi⟩
      have : IsEmpty n := ⟨fun i => he i (mem_univ i)⟩
      have : Matrix.trace ρ = 0 := by simp [Matrix.trace]
      linarith)
  set γ := matFun A hA (fun x => Real.exp x / Z)
  have hγ : γ.IsHermitian := matFun_symm A hA _
  have hγ_pos : ∀ j, 0 < hγ.eigenvalues j := by
    have heq : γ = (hA.eigenvectorUnitary : Matrix n n ℝ) *
        diagonal (fun i => Real.exp (hA.eigenvalues i) / Z) *
        (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := matFun_apply_eq A hA _
    have hpsd : ∀ v : n → ℝ, v ≠ 0 → 0 < dotProduct v (γ.mulVec v) := by
      intro v hv
      set U := (hA.eigenvectorUnitary : Matrix n n ℝ)
      set w := Uᵀ.mulVec v
      have hw : w ≠ 0 := by
        intro hw0
        have : v = U.mulVec w := by
          rw [show w = Uᵀ.mulVec v from rfl, Matrix.mulVec_mulVec, unitary_mul_transpose A hA,
            Matrix.one_mulVec]
        rw [hw0, Matrix.mulVec_zero] at this
        exact hv this
      have hq : dotProduct v (γ.mulVec v) =
          ∑ i : n, (Real.exp (hA.eigenvalues i) / Z) * (w i) ^ 2 := by
        rw [heq, dp_conj_mulVec]
        simp only [dotProduct, Matrix.mulVec_diagonal, w]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hq]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hw (funext hall)
      calc (0 : ℝ) < (Real.exp (hA.eigenvalues i₀) / Z) * (w i₀) ^ 2 :=
            mul_pos (div_pos (Real.exp_pos _) hZ) (sq_pos_of_ne_zero hi₀)
        _ ≤ ∑ i : n, (Real.exp (hA.eigenvalues i) / Z) * (w i) ^ 2 :=
            Finset.single_le_sum (fun i _ => mul_nonneg (div_pos (Real.exp_pos _) hZ).le (sq_nonneg _))
              (mem_univ i₀)
    intro j
    have hv := hγ.eigenvectorBasis.orthonormal.1 j
    set v : n → ℝ := ⇑(hγ.eigenvectorBasis j)
    have hnorm1 : ∑ i : n, (v i) ^ 2 = 1 := by
      have hsq : ‖hγ.eigenvectorBasis j‖ ^ 2 = 1 := by rw [hv]; norm_num
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    have hne : v ≠ 0 := by
      intro h0
      have : ∑ i : n, (v i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
        rw [show v i = 0 from congrFun h0 i]; ring
      linarith
    have hev : γ.mulVec v = hγ.eigenvalues j • v := hγ.mulVec_eigenvectorBasis j
    have h1 := hpsd v hne
    rw [hev, dotProduct_smul, smul_eq_mul] at h1
    have hv2 : dotProduct v v = 1 := by rw [dotProduct]; simpa [sq] using hnorm1
    rw [hv2, mul_one] at h1
    exact h1
  have htrγ : Matrix.trace γ = 1 := by
    rw [matFun_trace, ← Finset.sum_div,
      show ∑ i : n, Real.exp (hA.eigenvalues i) = Z by
        rw [show Z = Matrix.trace (matFun A hA Real.exp) by rw [matFun_exp], matFun_trace],
      div_self hZ.ne']
  have hkl := qRelEnt_nonneg ρ hρ hρ_nn γ hγ hγ_pos (htr.trans htrγ.symm)
  have hlogγ : matFun γ hγ Real.log = A - Real.log Z • (1 : Matrix n n ℝ) := by
    rw [matFun_eq_of_diag γ hγ (hA.eigenvectorUnitary : Matrix n n ℝ)
      (unitary_mul_transpose A hA) (transpose_mul_unitary A hA)
      (fun i => Real.exp (hA.eigenvalues i) / Z) (matFun_apply_eq A hA _) Real.log]
    have heq : (fun i => Real.log (Real.exp (hA.eigenvalues i) / Z)) =
        (fun i => hA.eigenvalues i - Real.log Z) := by
      funext i; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    rw [heq]
    have := matFun_add A hA id (fun _ => -Real.log Z)
    rw [matFun_id, matFun_const, matFun_apply_eq] at this
    simpa [sub_eq_add_neg, neg_smul] using this.symm
  unfold qRelEnt at hkl
  unfold negEnt
  rw [hlogγ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    mul_one, htr, smul_eq_mul, mul_one] at hkl
  linarith

/-- Upper bound on von Neumann entropy: `negEnt ρ ≥ -log |n|`. -/
lemma negEnt_ge_neg_log_card (ρ : Matrix n n ℝ) (hρ : ρ.IsHermitian)
    (hρ_nn : ∀ i, 0 ≤ hρ.eigenvalues i) (htr : Matrix.trace ρ = 1) :
    -Real.log (Fintype.card n : ℝ) ≤ negEnt ρ hρ := by
  have h := gibbs_var ρ hρ hρ_nn htr 0 Matrix.isHermitian_zero
  rw [Matrix.mul_zero, Matrix.trace_zero, NormedSpace.exp_zero, Matrix.trace_one] at h
  linarith

private lemma eigenvectorBasis_dp_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (j : m) :
    dotProduct (hA.eigenvectorBasis j : m → ℝ) (hA.eigenvectorBasis j : m → ℝ) = 1 := by
  have hnorm : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.1 j]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
  rw [dotProduct]
  have hsq : ∑ x : m, (hA.eigenvectorBasis j x) ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  simpa [sq] using hsq

/-- Data processing for block-diagonal pinching: for orthogonal projections `P_k` summing to `1`,
    `negEnt (∑ P_k ρ P_k) ≤ negEnt ρ`. -/
lemma negEnt_pinch_le {K : Type*} [Fintype K] [DecidableEq K]
    (ρ : Matrix n n ℝ) (hρ : ρ.IsHermitian) (hρ_nn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (P : K → Matrix n n ℝ) (hPs : ∀ k, (P k).IsHermitian)
    (hP2 : ∀ k, P k * P k = P k) (hP0 : ∀ k₁ k₂, k₁ ≠ k₂ → P k₁ * P k₂ = 0)
    (hPsum : ∑ k : K, P k = 1) :
    let σ := ∑ k : K, P k * ρ * P k
    ∃ hσ : σ.IsHermitian, negEnt σ hσ ≤ negEnt ρ hρ := by
  intro σ
  have hσ : σ.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [σ, transpose_sum, transpose_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hPs k
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hp
    have hr := hρ
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hr
    rw [hp, hr, Matrix.mul_assoc]
  refine ⟨hσ, ?_⟩
  -- For any ε > 0, apply Klein's inequality to ρ + ε I and σ + ε I!
  have hσ_comm : ∀ k, P k * σ = σ * P k := by
    intro k
    simp only [σ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
    · simp only [Matrix.mul_assoc, hP2]
      rw [← Matrix.mul_assoc (P k) (P k), hP2]
    · intro k' _ hne; rw [Matrix.mul_assoc, hP0 k' k hne, Matrix.mul_zero]
    · intro hk; exact (hk (mem_univ k)).elim
    · intro k' _ hne; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP0 k k' hne.symm,
        Matrix.zero_mul, Matrix.zero_mul]
    · intro hk; exact (hk (mem_univ k)).elim
  have htr_pinch : ∀ M : Matrix n n ℝ, (∀ k, P k * M = M * P k) →
      Matrix.trace (ρ * M) = Matrix.trace (σ * M) := by
    intro M hM
    simp only [σ, Finset.sum_mul, Matrix.trace_sum]
    calc Matrix.trace (ρ * M)
        = Matrix.trace ((∑ k : K, P k) * (ρ * M)) := by rw [hPsum, one_mul]
      _ = ∑ k : K, Matrix.trace (P k * ρ * M) := by
          rw [Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]
      _ = ∑ k : K, Matrix.trace (P k * ρ * P k * M) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc Matrix.trace (P k * ρ * M)
              = Matrix.trace (P k * P k * ρ * M) := by rw [hP2]
            _ = Matrix.trace (P k * ρ * M * P k) := by
                rw [show P k * P k * ρ * M = P k * (P k * ρ * M) by simp only [Matrix.mul_assoc],
                  Matrix.trace_mul_comm]
            _ = Matrix.trace (P k * ρ * P k * M) := by
                rw [Matrix.mul_assoc (P k * ρ), ← hM k, ← Matrix.mul_assoc]
  have hstep : ∀ ε : ℝ, 0 < ε →
      let ρε := ρ + ε • (1 : Matrix n n ℝ)
      let σε := σ + ε • (1 : Matrix n n ℝ)
      ∃ (hρε : ρε.IsHermitian) (hσε : σε.IsHermitian),
        negEnt σε hσε ≤ negEnt ρε hρε := by
    intro ε hε ρε σε
    have hεone : (ε • (1 : Matrix n n ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_one]
    have hρε : ρε.IsHermitian := hρ.add hεone
    have hσε : σε.IsHermitian := hσ.add hεone
    refine ⟨hρε, hσε, ?_⟩
    have hρ_ev : ∀ i, 0 < hρε.eigenvalues i := by
      intro i
      have hq : 0 ≤ dotProduct (hρε.eigenvectorBasis i : n → ℝ)
          (ρ.mulVec (hρε.eigenvectorBasis i : n → ℝ)) := by
        have hpsd := matFun_posSemidef ρ hρ (f := id) hρ_nn
        rw [matFun_id] at hpsd
        simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (hρε.eigenvectorBasis i : n → ℝ)
      have hv := hρε.mulVec_eigenvectorBasis i
      have hn1 : dotProduct (hρε.eigenvectorBasis i : n → ℝ) (hρε.eigenvectorBasis i : n → ℝ) = 1 :=
        eigenvectorBasis_dp_self hρε i
      have he : dotProduct (hρε.eigenvectorBasis i : n → ℝ)
          (ρε.mulVec (hρε.eigenvectorBasis i : n → ℝ)) = hρε.eigenvalues i := by
        rw [hv, dotProduct_smul, smul_eq_mul, hn1, mul_one]
      have hadd : dotProduct (hρε.eigenvectorBasis i : n → ℝ)
          (ρε.mulVec (hρε.eigenvectorBasis i : n → ℝ)) =
          dotProduct (hρε.eigenvectorBasis i : n → ℝ)
            (ρ.mulVec (hρε.eigenvectorBasis i : n → ℝ)) + ε := by
        simp [ρε, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, hn1]
      linarith
    have hσ_ev_nn : ∀ v : n → ℝ, 0 ≤ dotProduct v (σ.mulVec v) := by
      intro v
      have hpsd := matFun_posSemidef ρ hρ (f := id) hρ_nn
      rw [matFun_id] at hpsd
      simp only [σ, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      have hp := hPs k
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hp
      have : dotProduct v ((P k * ρ * P k).mulVec v) =
          dotProduct ((P k).mulVec v) (ρ.mulVec ((P k).mulVec v)) := by
        have h := dp_conj_mulVec (P k) ρ v
        rwa [hp] at h
      rw [this]
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg ((P k).mulVec v)
    have hσ_ev : ∀ i, 0 < hσε.eigenvalues i := by
      intro i
      have hn1 : dotProduct (hσε.eigenvectorBasis i : n → ℝ) (hσε.eigenvectorBasis i : n → ℝ) = 1 :=
        eigenvectorBasis_dp_self hσε i
      have he : dotProduct (hσε.eigenvectorBasis i : n → ℝ)
          (σε.mulVec (hσε.eigenvectorBasis i : n → ℝ)) = hσε.eigenvalues i := by
        rw [hσε.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hn1, mul_one]
      have hadd : dotProduct (hσε.eigenvectorBasis i : n → ℝ)
          (σε.mulVec (hσε.eigenvectorBasis i : n → ℝ)) =
          dotProduct (hσε.eigenvectorBasis i : n → ℝ)
            (σ.mulVec (hσε.eigenvectorBasis i : n → ℝ)) + ε := by
        simp [σε, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, hn1]
      linarith [hσ_ev_nn (hσε.eigenvectorBasis i : n → ℝ)]
    have htr_eq : Matrix.trace ρε = Matrix.trace σε := by
      simp only [ρε, σε, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
      congr 1
      have := htr_pinch 1 (fun k => by simp)
      simpa using this
    have hkl := qRelEnt_nonneg ρε hρε (fun i => (hρ_ev i).le) σε hσε hσ_ev htr_eq
    have hcomm_σε : ∀ k, P k * σε = σε * P k := fun k => by
      simp only [σε, Matrix.mul_add, Matrix.add_mul, hσ_comm k, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul]
    have hlog_eq : Matrix.trace (ρε * matFun σε hσε Real.log) =
        Matrix.trace (σε * matFun σε hσε Real.log) := by
      have hcm := fun k => matFun_comm σε (P k) hσε (hcomm_σε k).symm Real.log
      have hcm' : ∀ k, P k * matFun σε hσε Real.log = matFun σε hσε Real.log * P k :=
        fun k => (hcm k).symm
      have hp := htr_pinch (matFun σε hσε Real.log) hcm'
      simp only [ρε, σε, Matrix.add_mul, Matrix.trace_add, hp]
    have hσε_log : Matrix.trace (σε * matFun σε hσε Real.log) = negEnt σε hσε := by
      unfold negEnt
      calc Matrix.trace (σε * matFun σε hσε Real.log)
          = Matrix.trace (matFun σε hσε id * matFun σε hσε Real.log) := by rw [matFun_id]
        _ = Matrix.trace (matFun σε hσε xlogx) := by rw [matFun_mul]; rfl
    unfold qRelEnt at hkl
    unfold negEnt
    rw [hlog_eq, hσε_log] at hkl
    unfold negEnt at hkl
    linarith
  -- Pass ε → 0 using continuity of xlogx on [0, ∞) and eigenvalues shifted by +ε!
  have hshift : ∀ (A : Matrix n n ℝ) (hA : A.IsHermitian) (ε : ℝ)
      (hAε : (A + ε • (1 : Matrix n n ℝ)).IsHermitian),
      negEnt (A + ε • (1 : Matrix n n ℝ)) hAε = ∑ i : n, xlogx (hA.eigenvalues i + ε) := by
    intro A hA ε hAε
    unfold negEnt
    have heq : A + ε • (1 : Matrix n n ℝ) =
        (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun i => hA.eigenvalues i + ε) *
        (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
      have := matFun_add A hA id (fun _ => ε)
      rw [matFun_id, matFun_const, matFun_apply_eq] at this
      simpa [id] using this
    rw [matFun_eq_of_diag _ hAε (hA.eigenvectorUnitary : Matrix n n ℝ)
      (unitary_mul_transpose A hA) (transpose_mul_unitary A hA) _ heq xlogx,
      Matrix.trace_mul_cycle, transpose_mul_unitary, one_mul, Matrix.trace_diagonal]
  have hcont : Continuous xlogx := by
    unfold xlogx; exact Real.continuous_mul_log
  have hlim_σ : Tendsto (fun m : ℕ => ∑ i : n, xlogx (hσ.eigenvalues i + 1 / ((m : ℝ) + 1)))
      atTop (nhds (negEnt σ hσ)) := by
    rw [negEnt, matFun_trace]
    refine tendsto_finsetSum _ fun i _ => (hcont.tendsto _).comp ?_
    simpa using (tendsto_const_nhds (x := hσ.eigenvalues i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_ρ : Tendsto (fun m : ℕ => ∑ i : n, xlogx (hρ.eigenvalues i + 1 / ((m : ℝ) + 1)))
      atTop (nhds (negEnt ρ hρ)) := by
    rw [negEnt, matFun_trace]
    refine tendsto_finsetSum _ fun i _ => (hcont.tendsto _).comp ?_
    simpa using (tendsto_const_nhds (x := hρ.eigenvalues i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto_of_tendsto hlim_σ hlim_ρ (Eventually.of_forall fun m => ?_)
  obtain ⟨hρε, hσε, hle⟩ := hstep (1 / ((m : ℝ) + 1)) (by positivity)
  rw [hshift ρ hρ _ hρε, hshift σ hσ _ hσε] at hle
  exact hle

/-- Partial trace of a matrix on `X → Bool` over `X \ B`, leaving `B → Bool`. -/
def ptr {X : Type*} [Fintype X] [DecidableEq X] (B : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) : Matrix (B → Bool) (B → Bool) ℝ :=
  fun u v => ∑ r : ({x : X // x ∉ B} → Bool),
    ρ (fun x => if hx : x ∈ B then u ⟨x, hx⟩ else r ⟨x, hx⟩)
      (fun x => if hx : x ∈ B then v ⟨x, hx⟩ else r ⟨x, hx⟩)

/-- Tensor product of two matrices on `A → Bool` and `B → Bool` embedded into `X → Bool`
    (assuming `Disjoint A B` and `A ∪ B = univ`). -/
def matKron {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M : Matrix (A → Bool) (A → Bool) ℝ)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    Matrix (X → Bool) (X → Bool) ℝ :=
  fun w v => M (fun x => w x.1) (fun x => v x.1) * N (fun x => w x.1) (fun x => v x.1)

lemma matKron_mul {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M₁ M₂ : Matrix (A → Bool) (A → Bool) ℝ)
    (N₁ N₂ : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    matKron A M₁ N₁ * matKron A M₂ N₂ = matKron A (M₁ * M₂) (N₁ * N₂) := by
  let e : (X → Bool) ≃ (A → Bool) × ({x : X // x ∉ A} → Bool) := {
    toFun := fun w => (fun x => w x.1, fun x => w x.1)
    invFun := fun ⟨u, r⟩ x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩
    left_inv := fun w => by funext x; by_cases hx : x ∈ A <;> simp [hx]
    right_inv := fun ⟨u, r⟩ => by
      ext1
      · funext ⟨x, hx⟩; simp [hx]
      · funext ⟨x, hx⟩; simp [hx]
  }
  ext w v
  simp only [Matrix.mul_apply, matKron]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  calc ∑ u : A → Bool, ∑ r : {x : X // x ∉ A} → Bool,
        M₁ (fun x => w x.1) (fun x => e.symm (u, r) x.1) *
          N₁ (fun x => w x.1) (fun x => e.symm (u, r) x.1) *
        (M₂ (fun x => e.symm (u, r) x.1) (fun x => v x.1) *
          N₂ (fun x => e.symm (u, r) x.1) (fun x => v x.1))
      = ∑ u : A → Bool, ∑ r : {x : X // x ∉ A} → Bool,
        (M₁ (fun x => w x.1) u * M₂ u (fun x => v x.1)) *
        (N₁ (fun x => w x.1) r * N₂ r (fun x => v x.1)) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
        have h1 : (fun x : A => e.symm (u, r) x.1) = u := by funext ⟨x, hx⟩; simp [e, hx]
        have h2 : (fun x : {x : X // x ∉ A} => e.symm (u, r) x.1) = r := by funext ⟨x, hx⟩; simp [e, hx]
        rw [h1, h2]; ring
    _ = _ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma matKron_one {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) :
    matKron A 1 1 = (1 : Matrix (X → Bool) (X → Bool) ℝ) := by
  ext w v
  simp only [matKron, Matrix.one_apply]
  by_cases h : w = v
  · subst h; simp
  · have : (fun x : A => w x.1) ≠ (fun x : A => v x.1) ∨
        (fun x : {x : X // x ∉ A} => w x.1) ≠ (fun x : {x : X // x ∉ A} => v x.1) := by
      by_contra hall; push Not at hall
      apply h; funext x
      by_cases hx : x ∈ A
      · exact congrFun hall.1 ⟨x, hx⟩
      · exact congrFun hall.2 ⟨x, hx⟩
    rw [ite_eq_right h]
    rcases this with h1 | h2
    · simp [h1]
    · simp [h2]

lemma matKron_transpose {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M : Matrix (A → Bool) (A → Bool) ℝ)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    (matKron A M N)ᵀ = matKron A Mᵀ Nᵀ := by
  ext w v; simp [matKron]

lemma matKron_trace {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (M : Matrix (A → Bool) (A → Bool) ℝ)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) :
    Matrix.trace (matKron A M N) = Matrix.trace M * Matrix.trace N := by
  let e : (X → Bool) ≃ (A → Bool) × ({x : X // x ∉ A} → Bool) := {
    toFun := fun w => (fun x => w x.1, fun x => w x.1)
    invFun := fun ⟨u, r⟩ x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩
    left_inv := fun w => by funext x; by_cases hx : x ∈ A <;> simp [hx]
    right_inv := fun ⟨u, r⟩ => by
      ext1
      · funext ⟨x, hx⟩; simp [hx]
      · funext ⟨x, hx⟩; simp [hx]
  }
  simp only [Matrix.trace, Matrix.diag_apply, matKron]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [show ∀ (u : A → Bool) (r : {x : X // x ∉ A} → Bool),
      M (fun x => e.symm (u, r) x.1) (fun x => e.symm (u, r) x.1) *
      N (fun x => e.symm (u, r) x.1) (fun x => e.symm (u, r) x.1) =
      M u u * N r r from fun u r => by
    have h1 : (fun x : A => e.symm (u, r) x.1) = u := by funext ⟨x, hx⟩; simp [e, hx]
    have h2 : (fun x : {x : X // x ∉ A} => e.symm (u, r) x.1) = r := by funext ⟨x, hx⟩; simp [e, hx]
    rw [h1, h2]]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma trace_mul_matKron_left {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (M : Matrix (A → Bool) (A → Bool) ℝ) :
    Matrix.trace (ρ * matKron A M 1) = Matrix.trace (ptr A ρ * M) := by
  let e : (X → Bool) ≃ (A → Bool) × ({x : X // x ∉ A} → Bool) := {
    toFun := fun w => (fun x => w x.1, fun x => w x.1)
    invFun := fun ⟨u, r⟩ x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩
    left_inv := fun w => by funext x; by_cases hx : x ∈ A <;> simp [hx]
    right_inv := fun ⟨u, r⟩ => by
      ext1
      · funext ⟨x, hx⟩; simp [hx]
      · funext ⟨x, hx⟩; simp [hx]
  }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matKron, Matrix.one_apply, ptr]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  calc ∑ u : A → Bool, ∑ r : {x : X // x ∉ A} → Bool,
        ∑ v : X → Bool, ρ (e.symm (u, r)) v *
          (M (fun x => v x.1) (fun x => e.symm (u, r) x.1) *
           if (fun x : {x : X // x ∉ A} => v x.1) = (fun x => e.symm (u, r) x.1) then 1 else 0)
      = ∑ u : A → Bool, ∑ r : {x : X // x ∉ A} → Bool,
        ∑ u' : A → Bool, ∑ r' : {x : X // x ∉ A} → Bool,
          ρ (e.symm (u, r)) (e.symm (u', r')) *
          (M u' u * if r' = r then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun r' _ => ?_
        have h1 : (fun x : A => e.symm (u, r) x.1) = u := by funext ⟨x, hx⟩; simp [e, hx]
        have h2 : (fun x : {x : X // x ∉ A} => e.symm (u, r) x.1) = r := by funext ⟨x, hx⟩; simp [e, hx]
        have h3 : (fun x : A => e.symm (u', r') x.1) = u' := by funext ⟨x, hx⟩; simp [e, hx]
        have h4 : (fun x : {x : X // x ∉ A} => e.symm (u', r') x.1) = r' := by funext ⟨x, hx⟩; simp [e, hx]
        rw [h1, h2, h3, h4]
    _ = ∑ u : A → Bool, ∑ u' : A → Bool,
        (∑ r : {x : X // x ∉ A} → Bool, ρ (e.symm (u, r)) (e.symm (u', r))) * M u' u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hne; simp [hne]
        · intro hn; exact (hn (mem_univ r)).elim

lemma ptr_isHermitian {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) :
    (ptr A ρ).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext u v
  simp only [Matrix.transpose_apply, ptr]
  refine Finset.sum_congr rfl fun r _ => ?_
  have htrp : ρᵀ = ρ := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hρ
  exact congrFun (congrFun htrp
    (fun x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩))
    (fun x => if hx : x ∈ A then v ⟨x, hx⟩ else r ⟨x, hx⟩)

lemma ptr_posSemidef {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i) :
    ∀ j, 0 ≤ (ptr_isHermitian A ρ hρ).eigenvalues j := by
  intro j
  set σ := ptr A ρ
  have hσ := ptr_isHermitian A ρ hρ
  set v : (A → Bool) → ℝ := ⇑(hσ.eigenvectorBasis j)
  have hq : dotProduct v (σ.mulVec v) = hσ.eigenvalues j := by
    have hn1 : dotProduct v v = 1 := eigenvectorBasis_dp_self hσ j
    rw [hσ.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  rw [← hq]
  have hpsd := matFun_posSemidef ρ hρ (f := id) hnn
  rw [matFun_id] at hpsd
  have hsum : dotProduct v (σ.mulVec v) =
      ∑ r : ({x : X // x ∉ A} → Bool),
        dotProduct (fun w : X → Bool => if (fun x : {x : X // x ∉ A} => w x.1) = r then v (fun x => w x.1) else 0)
          (ρ.mulVec (fun w : X → Bool => if (fun x : {x : X // x ∉ A} => w x.1) = r then v (fun x => w x.1) else 0)) := by
    simp only [dotProduct, Matrix.mulVec, σ, ptr]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    let emb : (A → Bool) → (X → Bool) := fun u x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩
    have hsum1 : ∀ f : (X → Bool) → ℝ,
        ∑ w : X → Bool, (if (fun x : {x : X // x ∉ A} => w x.1) = r then f w else 0) =
        ∑ u : A → Bool, f (emb u) := by
      intro f
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun u _ => emb u)
        (fun u _ => mem_filter.mpr ⟨mem_univ _, by funext ⟨x, hx⟩; simp [emb, hx]⟩)
        (fun u₁ _ u₂ _ h => funext fun ⟨x, hx⟩ => by have := congrFun h x; simpa [emb, hx] using this)
        (fun w hw => ⟨fun x => w x.1, mem_univ _, funext fun x => by
          by_cases hx : x ∈ A
          · simp [emb, hx]
          · simp [emb, hx, ← congrFun (mem_filter.mp hw).2 ⟨x, hx⟩]⟩)
        (fun _ _ => rfl)
    calc ∑ u : A → Bool, ∑ u' : A → Bool, v u * (ρ (emb u) (emb u') * v u')
        = ∑ u : A → Bool, v u * ∑ u' : A → Bool, ρ (emb u) (emb u') * v u' :=
          Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ w : X → Bool, if (fun x : {x : X // x ∉ A} => w x.1) = r then
            v (fun x => w x.1) * ∑ w' : X → Bool, ρ w w' *
              (if (fun x : {x : X // x ∉ A} => w' x.1) = r then v (fun x => w' x.1) else 0) else 0 := by
          rw [hsum1]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h1 : (fun x : A => emb u x.1) = u := by funext ⟨x, hx⟩; simp [emb, hx]
          rw [h1]; congr 1
          have h2 : ∑ w' : X → Bool, ρ (emb u) w' *
              (if (fun x : {x : X // x ∉ A} => w' x.1) = r then v (fun x => w' x.1) else 0) =
              ∑ w' : X → Bool, if (fun x : {x : X // x ∉ A} => w' x.1) = r then
                ρ (emb u) w' * v (fun x => w' x.1) else 0 :=
            Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
          rw [h2, hsum1]
          refine Finset.sum_congr rfl fun u' _ => ?_
          have h3 : (fun x : A => emb u' x.1) = u' := by funext ⟨x, hx⟩; simp [emb, hx]
          rw [h3]
      _ = _ := Finset.sum_congr rfl fun w _ => by
          by_cases hw : (fun x : {x : X // x ∉ A} => w x.1) = r
          · rw [ite_eq_left hw, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
          · simp [hw]
  rw [hsum]
  exact Finset.sum_nonneg fun r _ => by simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg _

lemma ptr_trace {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) :
    Matrix.trace (ptr A ρ) = Matrix.trace ρ := by
  have := trace_mul_matKron_left A ρ 1
  rw [matKron_one, mul_one, mul_one] at this
  exact this.symm

lemma matFun_exp_log {m : Type*} [Fintype m] [DecidableEq m]
    (γ : Matrix m m ℝ) (hγ : γ.IsHermitian) (hpos : ∀ j, 0 < hγ.eigenvalues j) :
    NormedSpace.exp (matFun γ hγ Real.log) = γ := by
  have hlog := matFun_symm γ hγ Real.log
  rw [← matFun_exp (matFun γ hγ Real.log) hlog]
  rw [matFun_eq_of_diag _ hlog (hγ.eigenvectorUnitary : Matrix m m ℝ)
    (unitary_mul_transpose γ hγ) (transpose_mul_unitary γ hγ)
    (fun j => Real.log (hγ.eigenvalues j)) (matFun_apply_eq γ hγ Real.log) Real.exp]
  have hre : (fun j => Real.exp (Real.log (hγ.eigenvalues j))) = hγ.eigenvalues :=
    funext fun j => Real.exp_log (hpos j)
  rw [hre]
  have hid := matFun_id γ hγ
  rw [matFun_apply_eq] at hid
  exact hid

private lemma eig_le_one {m : Type*} [Fintype m] [DecidableEq m] (Q : Matrix m m ℝ) (hQ : Q.IsHermitian)
    (hnnQ : ∀ i, 0 ≤ hQ.eigenvalues i) (htrQ : Matrix.trace Q = 1) (i : m) :
    hQ.eigenvalues i ≤ 1 := by
  have hs : ∑ j, hQ.eigenvalues j = 1 := by
    have := matFun_trace Q hQ id; rw [matFun_id, htrQ] at this; exact this.symm
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hnnQ j) (mem_univ i)

private lemma negEnt_eq_of_poly_trace {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Nonempty m₂] (hcard : Fintype.card m₁ = Fintype.card m₂)
    (M : Matrix m₁ m₁ ℝ) (hM : M.IsHermitian) (hnn : ∀ i, 0 ≤ hM.eigenvalues i) (htr : M.trace = 1)
    (M' : Matrix m₂ m₂ ℝ) (hM' : M'.IsHermitian) (hnn' : ∀ j, 0 ≤ hM'.eigenvalues j) (htr' : M'.trace = 1)
    (hpoly : ∀ p : Polynomial ℝ,
      Matrix.trace (matFun M' hM' (fun x => p.eval x)) =
      Matrix.trace (matFun M hM (fun x => p.eval x))) :
    negEnt M' hM' = negEnt M hM := by
  have hB1 : ∀ i, hM'.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => ⟨hnn' i, eig_le_one M' hM' hnn' htr' i⟩
  have hB2 : ∀ i, hM.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => ⟨hnn i, eig_le_one M hM hnn htr i⟩
  unfold negEnt
  rw [matFun_trace, matFun_trace]
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  have hNpos : (0 : ℝ) < Fintype.card m₂ := by exact_mod_cast Fintype.card_pos
  have hcont : ContinuousOn xlogx (Set.Icc (0 : ℝ) 1) := by
    have : xlogx = fun x => x * Real.log x := rfl
    rw [this]; exact Real.continuous_mul_log.continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 xlogx hcont
    (ε / (2 * (Fintype.card m₂ : ℝ))) (by positivity)
  have h1 := hpoly p
  rw [matFun_trace, matFun_trace] at h1
  have hd1 : |∑ i, xlogx (hM'.eigenvalues i) - ∑ i, p.eval (hM'.eigenvalues i)| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |xlogx (hM'.eigenvalues i) - p.eval (hM'.eigenvalues i)|
        ≤ ∑ _i : m₂, (ε / (2 * (Fintype.card m₂ : ℝ))) :=
          Finset.sum_le_sum fun i _ => by rw [abs_sub_comm]; exact (hp _ (hB1 i)).le
      _ = (Fintype.card m₂ : ℝ) * (ε / (2 * (Fintype.card m₂ : ℝ))) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]
      _ = ε / 2 := by field_simp
  have hd2 : |∑ i, p.eval (hM.eigenvalues i) - ∑ i, xlogx (hM.eigenvalues i)| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |p.eval (hM.eigenvalues i) - xlogx (hM.eigenvalues i)|
        ≤ ∑ _i : m₁, (ε / (2 * (Fintype.card m₂ : ℝ))) :=
          Finset.sum_le_sum fun i _ => (hp _ (hB2 i)).le
      _ = (Fintype.card m₂ : ℝ) * (ε / (2 * (Fintype.card m₂ : ℝ))) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcard]
      _ = ε / 2 := by field_simp
  have := abs_add_le (∑ i, xlogx (hM'.eigenvalues i) - ∑ i, p.eval (hM'.eigenvalues i))
    (∑ i, p.eval (hM.eigenvalues i) - ∑ i, xlogx (hM.eigenvalues i))
  rw [show (∑ i, xlogx (hM'.eigenvalues i) - ∑ i, p.eval (hM'.eigenvalues i)) +
      (∑ i, p.eval (hM.eigenvalues i) - ∑ i, xlogx (hM.eigenvalues i)) =
      ∑ i, xlogx (hM'.eigenvalues i) - ∑ i, xlogx (hM.eigenvalues i) by linarith] at this
  linarith

private lemma negEnt_reindex_poly {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (M : Matrix m₁ m₁ ℝ) (hM : M.IsHermitian)
    (M' : Matrix m₂ m₂ ℝ) (hM' : M'.IsHermitian)
    (P : Matrix m₂ m₁ ℝ) (hP1 : P * Pᵀ = 1) (hP2 : Pᵀ * P = 1) (hconj : M' = P * M * Pᵀ)
    (p : Polynomial ℝ) :
    Matrix.trace (matFun M' hM' (fun x => p.eval x)) =
    Matrix.trace (matFun M hM (fun x => p.eval x)) := by
  have hconj_pow : ∀ k : ℕ, M' ^ k = P * M ^ k * Pᵀ := by
    intro k; induction k with
    | zero => simp [hP1]
    | succ k ih =>
      rw [pow_succ, ih, hconj]
      calc P * M ^ k * Pᵀ * (P * M * Pᵀ)
          = P * M ^ k * (Pᵀ * P) * M * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * (M ^ k * M) * Pᵀ := by rw [hP2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * M ^ (k + 1) * Pᵀ := by rw [← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [← matFun_add, Matrix.trace_add, hp, hq, ← Matrix.trace_add, matFun_add]
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    have hm1 : matFun M' hM' (fun x => a * x ^ k) = a • M' ^ k := by
      rw [← matFun_smul, ← matFun_pow, show (fun x : ℝ => x) = id from rfl, matFun_id]
    have hm2 : matFun M hM (fun x => a * x ^ k) = a • M ^ k := by
      rw [← matFun_smul, ← matFun_pow, show (fun x : ℝ => x) = id from rfl, matFun_id]
    rw [hm1, hm2, Matrix.trace_smul, Matrix.trace_smul, hconj_pow,
      Matrix.trace_mul_cycle, hP2, one_mul]

lemma negEnt_reindex {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Nonempty m₂]
    (e : m₁ ≃ m₂) (M : Matrix m₁ m₁ ℝ) (hM : M.IsHermitian) (hnn : ∀ i, 0 ≤ hM.eigenvalues i)
    (htr : Matrix.trace M = 1)
    (M' : Matrix m₂ m₂ ℝ) (hdef : ∀ r₁ r₂, M' r₁ r₂ = M (e.symm r₁) (e.symm r₂)) :
    ∃ (hM' : M'.IsHermitian), (∀ j, 0 ≤ hM'.eigenvalues j) ∧ Matrix.trace M' = 1 ∧
      negEnt M' hM' = negEnt M hM := by
  have hM' : M'.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext r₁ r₂
    rw [Matrix.transpose_apply, hdef, hdef]
    have hB : Mᵀ = M := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
    exact congrFun (congrFun hB (e.symm r₁)) (e.symm r₂)
  have hnn' : ∀ j, 0 ≤ hM'.eigenvalues j := by
    intro j
    have hpsd := matFun_posSemidef M hM (f := id) hnn
    rw [matFun_id] at hpsd
    set v : m₂ → ℝ := ⇑(hM'.eigenvectorBasis j)
    have hn1 : dotProduct v v = 1 := eigenvectorBasis_dp_self hM' j
    have he : dotProduct v (M'.mulVec v) = hM'.eigenvalues j := by
      rw [hM'.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hn1, mul_one]
    rw [← he]
    have h2 : dotProduct v (M'.mulVec v) =
        dotProduct (fun w => v (e w)) (M.mulVec (fun w => v (e w))) := by
      simp only [dotProduct, Matrix.mulVec, hdef]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← e.sum_comp]; simp [e.symm_apply_apply]
    rw [h2]
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (fun w => v (e w))
  have htr' : Matrix.trace M' = 1 := by
    have : Matrix.trace M' = Matrix.trace M := by
      simp only [Matrix.trace, Matrix.diag_apply, hdef]
      exact e.symm.sum_comp (fun w => M w w)
    rw [this, htr]
  refine ⟨hM', hnn', htr', ?_⟩
  let P : Matrix m₂ m₁ ℝ := Matrix.of fun r w => if e.symm r = w then 1 else 0
  have hP1 : P * Pᵀ = 1 := by
    ext r₁ r₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm r₁)]
    · simp [P, e.symm.injective.eq_iff, eq_comm]
    · intro w _ hne; simp [P, hne.symm]
    · intro hn; exact (hn (mem_univ _)).elim
  have hP2 : Pᵀ * P = 1 := by
    ext w₁ w₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e w₁)]
    · simp [P, e.symm_apply_apply]
    · intro r _ hne
      have : e.symm r ≠ w₁ := fun h => hne (by rw [← h, e.apply_symm_apply])
      simp [P, this]
    · intro hn; exact (hn (mem_univ _)).elim
  have hconj : M' = P * M * Pᵀ := by
    ext r₁ r₂
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (e.symm r₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm r₁)]
      · simp [P, hdef]
      · intro w _ hne; simp [P, hne.symm]
      · intro hn; exact (hn (mem_univ _)).elim
    · intro w _ hne; rw [show Pᵀ w r₂ = 0 by simp [P, hne.symm], mul_zero]
    · intro hn; exact (hn (mem_univ _)).elim
  exact negEnt_eq_of_poly_trace (Fintype.card_congr e) M hM hnn htr M' hM' hnn' htr'
    (negEnt_reindex_poly M hM M' hM' P hP1 hP2 hconj)

private lemma negEnt_subadd_step {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (htr : Matrix.trace ρ = 1)
    (ρA : Matrix (A → Bool) (A → Bool) ℝ) (hρA : ρA.IsHermitian)
    (hnnA : ∀ i, 0 ≤ hρA.eigenvalues i) (htrA : Matrix.trace ρA = 1)
    (hρA_tr : ∀ M : Matrix (A → Bool) (A → Bool) ℝ, Matrix.trace (ρ * matKron A M 1) = Matrix.trace (ρA * M))
    (ρB : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ) (hρB : ρB.IsHermitian)
    (hnnB : ∀ j, 0 ≤ hρB.eigenvalues j) (htrB : Matrix.trace ρB = 1)
    (hρB_tr : ∀ M : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ,
      Matrix.trace (ρ * matKron A 1 M) = Matrix.trace (ρB * M))
    {ε : ℝ} (hε : 0 < ε) :
    (∑ i, xlogx (hρA.eigenvalues i + ε)) + (∑ j, xlogx (hρB.eigenvalues j + ε)) ≤
    negEnt ρ hρ +
    ((1 + ε * Fintype.card (A → Bool)) * (1 + ε * Fintype.card ({x : X // x ∉ A} → Bool)) - 1) +
    ε ^ 2 * Fintype.card (A → Bool) + ε ^ 2 * Fintype.card ({x : X // x ∉ A} → Bool) := by
  let MA := matFun ρA hρA (fun x => x + ε)
  let MB := matFun ρB hρB (fun x => x + ε)
  let γ := matKron A MA MB
  have hMA_h : MA.IsHermitian := matFun_symm ρA hρA _
  have hMB_h : MB.IsHermitian := matFun_symm ρB hρB _
  have hγ : γ.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, matKron_transpose]
    have ha : MAᵀ = MA := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hMA_h
    have hb : MBᵀ = MB := by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hMB_h
    rw [ha, hb]
  let UA : Matrix (A → Bool) (A → Bool) ℝ := (hρA.eigenvectorUnitary : Matrix _ _ ℝ)
  let UB : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ :=
    (hρB.eigenvectorUnitary : Matrix _ _ ℝ)
  have hkron_spec : ∀ (f g : ℝ → ℝ),
      matKron A (matFun ρA hρA f) (matFun ρB hρB g) =
      matKron A UA UB *
        diagonal (fun w : X → Bool => f (hρA.eigenvalues (fun x => w x.1)) *
          g (hρB.eigenvalues (fun x => w x.1))) *
      (matKron A UA UB)ᵀ := by
    intro f g
    rw [matFun_apply_eq ρA hρA f, matFun_apply_eq ρB hρB g, matKron_transpose,
      ← matKron_mul, ← matKron_mul]
    refine congrArg (fun M => matKron A UA UB * M * matKron A UAᵀ UBᵀ) ?_
    ext w v
    simp only [matKron, Matrix.diagonal_apply]
    by_cases h : w = v
    · subst h; simp
    · have : (fun x : A => w x.1) ≠ (fun x : A => v x.1) ∨
          (fun x : {x : X // x ∉ A} => w x.1) ≠ (fun x : {x : X // x ∉ A} => v x.1) := by
        by_contra hall; push Not at hall
        apply h; funext x
        by_cases hx : x ∈ A
        · exact congrFun hall.1 ⟨x, hx⟩
        · exact congrFun hall.2 ⟨x, hx⟩
      rw [ite_eq_right h]
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
  have hU1 : matKron A UA UB * (matKron A UA UB)ᵀ = 1 := by
    rw [matKron_transpose, matKron_mul,
      show UA * UAᵀ = 1 from unitary_mul_transpose ρA hρA,
      show UB * UBᵀ = 1 from unitary_mul_transpose ρB hρB, matKron_one]
  have hU2 : (matKron A UA UB)ᵀ * matKron A UA UB = 1 := by
    rw [matKron_transpose, matKron_mul,
      show UAᵀ * UA = 1 from transpose_mul_unitary ρA hρA,
      show UBᵀ * UB = 1 from transpose_mul_unitary ρB hρB, matKron_one]
  have hdiag := hkron_spec (fun x => x + ε) (fun x => x + ε)
  have hlog_γ : matFun γ hγ Real.log =
      matKron A (matFun ρA hρA (fun x => Real.log (x + ε))) 1 +
      matKron A 1 (matFun ρB hρB (fun x => Real.log (x + ε))) := by
    rw [matFun_eq_of_diag γ hγ (matKron A UA UB) hU1 hU2 _ hdiag Real.log]
    have h1 := hkron_spec (fun x => Real.log (x + ε)) (fun _ => 1)
    have h2 := hkron_spec (fun _ => 1) (fun x => Real.log (x + ε))
    rw [matFun_const ρB hρB 1, one_smul] at h1
    rw [matFun_const ρA hρA 1, one_smul] at h2
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext w v; simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [Real.log_mul (by linarith [hnnA (fun x => w x.1), hε])
        (by linarith [hnnB (fun x => w x.1), hε])]; ring
    · ring
  have ha_sum : ∑ i, hρA.eigenvalues i = 1 := by
    have := matFun_trace ρA hρA id; rw [matFun_id, htrA] at this; exact this.symm
  have hb_sum : ∑ j, hρB.eigenvalues j = 1 := by
    have := matFun_trace ρB hρB id; rw [matFun_id, htrB] at this; exact this.symm
  have htr_γ : Matrix.trace γ =
      (1 + ε * Fintype.card (A → Bool)) * (1 + ε * Fintype.card ({x : X // x ∉ A} → Bool)) := by
    rw [matKron_trace, matFun_trace, matFun_trace, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [ha_sum, hb_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgv := gibbs_var ρ hρ hnn htr (matFun γ hγ Real.log) (matFun_symm γ hγ _)
  have hexp_log : NormedSpace.exp (matFun γ hγ Real.log) = γ := by
    have hγ_pos : ∀ j, 0 < hγ.eigenvalues j := by
      intro j
      set v : (X → Bool) → ℝ := ⇑(hγ.eigenvectorBasis j)
      have hn1 : dotProduct v v = 1 := eigenvectorBasis_dp_self hγ j
      have he : dotProduct v (γ.mulVec v) = hγ.eigenvalues j := by
        rw [hγ.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hn1, mul_one]
      rw [← he, show γ = matKron A (matFun ρA hρA (fun x => x + ε))
          (matFun ρB hρB (fun x => x + ε)) from rfl, hdiag, dp_conj_mulVec]
      set w := (matKron A UA UB)ᵀ.mulVec v
      have hw1 : dotProduct w w = 1 := by
        have h := dp_conj_mulVec (matKron A UA UB) 1 v
        simpa [hU1, Matrix.one_mulVec, hn1, w] using h.symm
      have hq : dotProduct w ((diagonal fun x : X → Bool =>
          (hρA.eigenvalues (fun a => x a.1) + ε) * (hρB.eigenvalues (fun b => x b.1) + ε)).mulVec w) =
          ∑ x : X → Bool, (hρA.eigenvalues (fun a => x a.1) + ε) *
            (hρB.eigenvalues (fun b => x b.1) + ε) * (w x) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hq]
      calc (0 : ℝ) < ∑ x : X → Bool, ε * ε * (w x) ^ 2 := by
            rw [← Finset.mul_sum, show ∑ x, (w x) ^ 2 = 1 by simpa [dotProduct, sq] using hw1, mul_one]
            positivity
        _ ≤ _ := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith [hnnA (fun a => x a.1)]) (by linarith [hnnB (fun b => x b.1)])
                hε.le (by linarith [hnnA (fun a => x a.1), hε]))
              (sq_nonneg _)
    exact matFun_exp_log γ hγ hγ_pos
  rw [hexp_log, htr_γ, hlog_γ, Matrix.mul_add, Matrix.trace_add, hρA_tr, hρB_tr] at hgv
  have htA : Matrix.trace (ρA * matFun ρA hρA (fun x => Real.log (x + ε))) =
      ∑ i, hρA.eigenvalues i * Real.log (hρA.eigenvalues i + ε) := by
    calc Matrix.trace (ρA * matFun ρA hρA (fun x => Real.log (x + ε)))
        = Matrix.trace (matFun ρA hρA id * matFun ρA hρA (fun x => Real.log (x + ε))) := by rw [matFun_id]
      _ = ∑ i, hρA.eigenvalues i * Real.log (hρA.eigenvalues i + ε) := by rw [matFun_mul, matFun_trace]; rfl
  have htB : Matrix.trace (ρB * matFun ρB hρB (fun x => Real.log (x + ε))) =
      ∑ j, hρB.eigenvalues j * Real.log (hρB.eigenvalues j + ε) := by
    calc Matrix.trace (ρB * matFun ρB hρB (fun x => Real.log (x + ε)))
        = Matrix.trace (matFun ρB hρB id * matFun ρB hρB (fun x => Real.log (x + ε))) := by rw [matFun_id]
      _ = ∑ j, hρB.eigenvalues j * Real.log (hρB.eigenvalues j + ε) := by rw [matFun_mul, matFun_trace]; rfl
  rw [htA, htB] at hgv
  have hlog_le : Real.log ((1 + ε * Fintype.card (A → Bool)) *
      (1 + ε * Fintype.card ({x : X // x ∉ A} → Bool))) ≤
      (1 + ε * Fintype.card (A → Bool)) * (1 + ε * Fintype.card ({x : X // x ∉ A} → Bool)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiffA : ∑ i, xlogx (hρA.eigenvalues i + ε) -
      ∑ i, hρA.eigenvalues i * Real.log (hρA.eigenvalues i + ε) =
      ∑ i, ε * Real.log (hρA.eigenvalues i + ε) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold xlogx; ring
  have hdiffB : ∑ j, xlogx (hρB.eigenvalues j + ε) -
      ∑ j, hρB.eigenvalues j * Real.log (hρB.eigenvalues j + ε) =
      ∑ j, ε * Real.log (hρB.eigenvalues j + ε) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold xlogx; ring
  have hlogA : ∑ i, ε * Real.log (hρA.eigenvalues i + ε) ≤
      ε * ∑ i, (hρA.eigenvalues i + ε - 1) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (by linarith [hnnA i])) hε.le
  have hlogB : ∑ j, ε * Real.log (hρB.eigenvalues j + ε) ≤
      ε * ∑ j, (hρB.eigenvalues j + ε - 1) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => Real.log_le_sub_one_of_pos (by linarith [hnnB j])) hε.le
  have hboundA : ε * ∑ i, (hρA.eigenvalues i + ε - 1) ≤ ε ^ 2 * Fintype.card (A → Bool) := by
    have hc : (1 : ℝ) ≤ Fintype.card (A → Bool) := by exact_mod_cast Fintype.card_pos
    have : ∑ i, (hρA.eigenvalues i + ε - 1) =
        1 + ε * Fintype.card (A → Bool) - Fintype.card (A → Bool) := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
    nlinarith
  have hboundB : ε * ∑ j, (hρB.eigenvalues j + ε - 1) ≤ ε ^ 2 * Fintype.card ({x : X // x ∉ A} → Bool) := by
    have hc : (1 : ℝ) ≤ Fintype.card ({x : X // x ∉ A} → Bool) := by exact_mod_cast Fintype.card_pos
    have : ∑ j, (hρB.eigenvalues j + ε - 1) =
        1 + ε * Fintype.card ({x : X // x ∉ A} → Bool) - Fintype.card ({x : X // x ∉ A} → Bool) := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hb_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
    nlinarith
  linarith

/-- Subadditivity of von Neumann entropy: `negEnt ρ_A + negEnt ρ_{Aᶜ} ≤ negEnt ρ`. -/
lemma negEnt_subadd {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (htr : Matrix.trace ρ = 1) :
    negEnt (ptr A ρ) (ptr_isHermitian A ρ hρ) +
    negEnt (ptr Aᶜ ρ) (ptr_isHermitian Aᶜ ρ hρ) ≤ negEnt ρ hρ := by
  set ρA := ptr A ρ
  have hρA := ptr_isHermitian A ρ hρ
  have hnnA := ptr_posSemidef A ρ hρ hnn
  have htrA : Matrix.trace ρA = 1 := (ptr_trace A ρ).trans htr
  let e : ({x : X // x ∈ Aᶜ} → Bool) ≃ ({x : X // x ∉ A} → Bool) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun x => Finset.mem_compl) (Equiv.refl Bool)
  let ρB : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ :=
    Matrix.of fun r₁ r₂ => ptr Aᶜ ρ (e.symm r₁) (e.symm r₂)
  obtain ⟨hρB, hnnB, htrB, htr_eq_neg⟩ :=
    negEnt_reindex e (ptr Aᶜ ρ) (ptr_isHermitian Aᶜ ρ hρ) (ptr_posSemidef Aᶜ ρ hρ hnn)
      ((ptr_trace Aᶜ ρ).trans htr) ρB (fun _ _ => rfl)
  have htr_ρB : ∀ M : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ,
      Matrix.trace (ρ * matKron A 1 M) = Matrix.trace (ρB * M) := by
    intro M
    let e2 : (X → Bool) ≃ (A → Bool) × ({x : X // x ∉ A} → Bool) := {
      toFun := fun w => (fun x => w x.1, fun x => w x.1)
      invFun := fun ⟨u, r⟩ x => if hx : x ∈ A then u ⟨x, hx⟩ else r ⟨x, hx⟩
      left_inv := fun w => by funext x; by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun ⟨u, r⟩ => by
        ext1
        · funext ⟨x, hx⟩; simp [hx]
        · funext ⟨x, hx⟩; simp [hx]
    }
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matKron, Matrix.one_apply,
      show ∀ r₁ r₂, ρB r₁ r₂ = ptr Aᶜ ρ (e.symm r₁) (e.symm r₂) from fun _ _ => rfl, ptr]
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc ∑ u : A → Bool, ∑ v : X → Bool,
          ρ (e2.symm (u, r)) v *
            ((if (fun x : A => v x.1) = (fun x => e2.symm (u, r) x.1) then 1 else 0) *
             M (fun x => v x.1) (fun x => e2.symm (u, r) x.1))
        = ∑ u : A → Bool, ∑ u' : A → Bool, ∑ r' : {x : X // x ∉ A} → Bool,
          ρ (e2.symm (u, r)) (e2.symm (u', r')) * ((if u' = u then 1 else 0) * M r' r) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun r' _ => ?_
          have h1 : (fun x : A => e2.symm (u, r) x.1) = u := by funext ⟨x, hx⟩; simp [e2, hx]
          have h2 : (fun x : {x : X // x ∉ A} => e2.symm (u, r) x.1) = r := by funext ⟨x, hx⟩; simp [e2, hx]
          have h3 : (fun x : A => e2.symm (u', r') x.1) = u' := by funext ⟨x, hx⟩; simp [e2, hx]
          have h4 : (fun x : {x : X // x ∉ A} => e2.symm (u', r') x.1) = r' := by funext ⟨x, hx⟩; simp [e2, hx]
          rw [h1, h2, h3, h4]
      _ = ∑ r' : {x : X // x ∉ A} → Bool,
          (∑ u : A → Bool, ρ (e2.symm (u, r)) (e2.symm (u, r'))) * M r' r := by
          calc ∑ u : A → Bool, ∑ u' : A → Bool, ∑ r' : {x : X // x ∉ A} → Bool,
                ρ (e2.symm (u, r)) (e2.symm (u', r')) * ((if u' = u then 1 else 0) * M r' r)
              = ∑ u : A → Bool, ∑ r' : {x : X // x ∉ A} → Bool,
                ρ (e2.symm (u, r)) (e2.symm (u, r')) * M r' r := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_eq_single u]
                · simp
                · intro u' _ hne; simp [hne]
                · intro hn; exact (hn (mem_univ u)).elim
            _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r' _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun r' _ => ?_
          congr 1
          let ea : (A → Bool) ≃ ({x : X // x ∉ Aᶜ} → Bool) :=
            Equiv.arrowCongr (Equiv.subtypeEquivRight fun x => by simp) (Equiv.refl Bool)
          rw [← ea.symm.sum_comp]
          refine Finset.sum_congr rfl fun u _ => ?_
          congr 1 <;> funext x <;> by_cases hx : x ∈ A <;> simp [e2, e, ea, hx] <;> rfl
  rw [← htr_eq_neg]
  have hcont : Continuous xlogx := Real.continuous_mul_log
  have hlimL : Tendsto (fun m : ℕ =>
      (∑ i, xlogx (hρA.eigenvalues i + 1 / ((m : ℝ) + 1))) +
      (∑ j, xlogx (hρB.eigenvalues j + 1 / ((m : ℝ) + 1))))
      atTop (nhds (negEnt ρA hρA + negEnt ρB hρB)) := by
    rw [negEnt, negEnt, matFun_trace, matFun_trace]
    refine (tendsto_finsetSum _ fun i _ => (hcont.tendsto _).comp ?_).add
      (tendsto_finsetSum _ fun j _ => (hcont.tendsto _).comp ?_)
    · simpa using (tendsto_const_nhds (x := hρA.eigenvalues i)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · simpa using (tendsto_const_nhds (x := hρB.eigenvalues j)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimR : Tendsto (fun m : ℕ =>
      negEnt ρ hρ +
      ((1 + (1 / ((m : ℝ) + 1)) * Fintype.card (A → Bool)) *
        (1 + (1 / ((m : ℝ) + 1)) * Fintype.card ({x : X // x ∉ A} → Bool)) - 1) +
      (1 / ((m : ℝ) + 1)) ^ 2 * Fintype.card (A → Bool) +
      (1 / ((m : ℝ) + 1)) ^ 2 * Fintype.card ({x : X // x ∉ A} → Bool))
      atTop (nhds (negEnt ρ hρ)) := by
    have hz : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (((tendsto_const_nhds (x := negEnt ρ hρ)).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).add (hz.mul_const _)).mul
       ((tendsto_const_nhds (x := (1 : ℝ))).add (hz.mul_const _))).sub_const 1)).add
      ((hz.pow 2).mul_const _)).add ((hz.pow 2).mul_const _)
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Eventually.of_forall fun m =>
      negEnt_subadd_step A ρ hρ hnn htr ρA hρA hnnA htrA (trace_mul_matKron_left A ρ)
        ρB hρB hnnB htrB htr_ρB (by positivity))

end MatEntropy

end FerroODCM
end
