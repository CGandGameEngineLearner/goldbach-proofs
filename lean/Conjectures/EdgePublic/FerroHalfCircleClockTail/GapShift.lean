import Conjectures.EdgePublic.FerroHalfCircleClockTail.GapCost
noncomputable section
namespace FTOD.HC.Gap
open Filter Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Topology Matrix.Norms.L2Operator

variable {l : ℕ}

variable {s : ℝ} {F U : W l → ℝ}

def shadow (x : X l) (F : W l → ℝ) (n : ℕ) (w : W l) :=
  runs (far x) F n w +
    mark (runs (far x) (fun v => F (tick (x,0) v))) n w

lemma shadow_succ (x : X l) (F : W l → ℝ) (n : ℕ) (w : W l) :
    shadow x F (n+1) w =
      (∑ i ∈ far x, shadow x F n (tick i w)) + runs (far x) F n (tick (x,0) w) := by
  unfold shadow
  rw [runs_succ, runs_mark, shifted, sum_add_distrib, add_assoc]

def cost (s : ℝ) (U : W l → ℝ) (n : ℕ) (w : W l) :=
  2592 * mark (mark (runs univ U)) n w + 72 * s * mark (runs univ U) n w

lemma cost_nn (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w) (n : ℕ) (w : W l) :
    0 ≤ cost s U n w := by
  have h1 := mark_nn (runs_nn univ hu) n w
  have h2 := mark_nn (mark_nn (runs_nn univ hu)) n w
  unfold cost
  positivity

lemma cost_succ (s : ℝ) (U : W l → ℝ) (n : ℕ) (w : W l) :
    cost s U (n+1) w = (∑ i, cost s U n (tick i w)) +
      (5184 * mark (runs univ U) n w + 72 * s * runs univ U n w) := by
  unfold cost
  rw [runs_double, runs_mark, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem gap_runs (x : X l) (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
    (hh : toll U) (h1 : ∀ w, Half x w → |F w| ≤ s*U w)
    (n : ℕ) (w : W l) (hw : Clear x w) :
    |runs univ F n w - shadow x F n w| ≤ cost s U n w := by
  induction n generalizing w with
  | zero =>
    simp only [shadow,runs_zero,mark_zero,add_zero,sub_self,abs_zero,cost,mul_zero,le_refl]
  | succ n ih =>
    rw [runs_succ,shadow_succ,split_all x (fun i => runs univ F n (tick i w)), add_sub_add_comm,← sum_sub_distrib,cost_succ]
    refine (abs_add_le _ _).trans (add_le_add ?_ (near_residual x hs hu hf hh h1 n w hw))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      ih _ (clear_far hi hw)).trans ?_)
    exact far_le _ _ fun _ => cost_nn hs hu _ _

lemma clear_cancel (x : X l) (s : ℝ) (F : W l → ℝ)
    (h0 : ∀ w, Clear x w → F w + s * F (tick (x,0) w) = 0)
    (n : ℕ) (w : W l) (hw : Clear x w) :
    runs (far x) F n w + s * runs (far x) (fun v => F (tick (x,0) v)) n w = 0 := by
  induction n generalizing w with
  | zero => simpa only [runs_zero] using h0 w hw
  | succ n ih =>
    rw [runs_succ,runs_succ,Finset.mul_sum,← sum_add_distrib]
    exact sum_eq_zero fun i hi => ih _ (clear_far hi hw)

end FTOD.HC.Gap
