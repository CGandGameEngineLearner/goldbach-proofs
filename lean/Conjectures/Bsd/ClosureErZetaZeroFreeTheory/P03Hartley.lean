import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Hartley
OAI/NumberTheory/RankCircuits/Analytic/Box
Adapted to the definitions exported by ClosureExportErUpperMegaB.
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB

open NumberField Module

variable {K : Type*} [Field K]

/-- One real coordinate per embedding. -/
def hart (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring

theorem hart_def (σ : Arch K) (x : K) : hart σ x = (σ x).re + (σ x).im := rfl

theorem hart_star (σ : Arch K) (x : K) :
    hart (star σ) x = (σ x).re - (σ x).im := by
  simp [hart_def, sub_eq_add_neg]

theorem abs_hart_le (σ : Arch K) (x : K) : |hart σ x| ≤ 2 * ‖σ x‖ := by
  rw [hart_def, two_mul]
  exact (abs_add_le ..).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _))

theorem norm_sq_hart (σ : Arch K) (x : K) :
    ‖σ x‖ ^ 2 = (hart σ x ^ 2 + hart (star σ) x ^ 2) / 2 := by
  rw [hart_star, hart_def, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_le_hart {σ : Arch K} {x : K} {r : ℝ}
    (h : |hart σ x| ≤ r) (h' : |hart (star σ) x| ≤ r) :
    ‖σ x‖ ≤ r := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans h)
  rw [norm_sq_hart]
  linarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
    sq_le_sq' (abs_le.mp h').1 (abs_le.mp h').2]

variable [NumberField K]

private theorem sum_avg_star (f : Arch K → ℝ) :
    ∑ σ, f σ = ∑ σ, (f σ + f (star σ))/2 := by
  have h : ∑ σ, f (star σ) = ∑ σ, f σ := Equiv.sum_comp (star_involutive.toPerm _) f
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

theorem hart_pairing (x y : K) :
    ∑ σ : Arch K, hart σ x * hart (star σ) y = (Algebra.trace ℚ K (x*y) : ℝ) := by
  have h : (Algebra.trace ℚ K (x*y) : ℂ) = ∑ σ : Arch K, σ (x*y) := by
    simpa using (trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*y)).trans
      (Equiv.sum_comp (RingHom.equivRatAlgHom K ℂ).symm (fun σ : Arch K ↦ σ (x*y)))
  rw [sum_avg_star, ← Complex.ratCast_re, h, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [star_star, hart_star, hart_star, hart_def, hart_def, map_mul, Complex.mul_re]
  ring

theorem sum_weight_hart_sq (x : K) (w : Arch K → ℝ) (hw : ∀ σ, w (star σ) = w σ) :
    ∑ σ : Arch K, w σ * hart σ x ^ 2 = ∑ σ : Arch K, w σ * ‖σ x‖ ^ 2 := by
  rw [sum_avg_star]
  apply Finset.sum_congr rfl
  intro σ _
  rw [norm_sq_hart, hw]
  ring

variable (K)

lemma rdLog_nonneg : 0 ≤ rdLog K :=
  div_nonneg
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K)))
    (by positivity)

lemma deg_cast_pos : 0 < (finrank ℚ K : ℝ) := by
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))

lemma exp_rdLog : Real.exp (finrank ℚ K * rdLog K) = |(discr K : ℝ)| := by
  rw [rdLog, mul_div_cancel₀ _ (deg_cast_pos K).ne', Real.exp_log]
  exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

end Conjectures.Bsd.ErUpperMegaB

namespace Conjectures.Bsd.ErUpperMegaB.HR

open NumberField Module Real

variable {K : Type*} [Field K] [NumberField K]

/-- Determinant formula via the trace pairing. -/
lemma hart_det [DecidableEq (Arch K)] (b : Arch K → K) :
    |(Matrix.of fun σ i ↦ hart σ (b i)).det| ^ 2 = |(Algebra.discr ℚ b : ℝ)| := by
  let A := Matrix.of fun σ i ↦ hart σ (b i)
  let P : Equiv.Perm (Arch K) := star_involutive.toPerm _
  rw [Algebra.discr_def]
  change |A.det| ^ 2 = |(algebraMap ℚ ℝ) _|
  rw [RingHom.map_det]
  have heq : (algebraMap ℚ ℝ).mapMatrix (Algebra.traceMatrix ℚ b) =
      A.transpose * A.submatrix P id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Matrix.map_apply, Matrix.mul_apply]
    exact (hart_pairing ..).symm
  rw [heq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, abs_mul, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign P) with h | h <;> rw [h] <;> simp [sq]

/-- Reindex a rational basis by embeddings. -/
def archIdx {ι : Type*} [Fintype ι] (b : Basis ι ℚ K) : ι ≃ Arch K :=
  Fintype.equivOfCardEq (((finrank_eq_card_basis b).symm.trans (Embeddings.card K ℂ).symm))

end Conjectures.Bsd.ErUpperMegaB.HR
