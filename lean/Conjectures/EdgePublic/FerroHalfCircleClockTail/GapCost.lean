import Conjectures.EdgePublic.FerroHalfCircleClockTail.GapMoves
noncomputable section
namespace FTOD.HC.Gap
open Filter Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Topology Matrix.Norms.L2Operator

variable {l : ℕ}

variable {s : ℝ} {F U : W l → ℝ}

lemma runs_abs (hf : ∀ w, |F w| ≤ U w) (n : ℕ) (w : W l) :
    |runs univ F n w| ≤ runs univ U n w := by
  induction n generalizing w with
  | zero => simpa only [runs_zero] using hf w
  | succ n ih =>
    rw [runs_succ,runs_succ]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ih _)

lemma runs_half (x : X l) (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w)
    (h1 : ∀ w, Half x w → |F w| ≤ s*U w)
    (n : ℕ) (w : W l) (hw : Half x w) :
    |runs (far x) F n w| ≤ s * runs univ U n w := by
  induction n generalizing w with
  | zero => simpa only [runs_zero] using h1 w hw
  | succ n ih =>
    rw [runs_succ,runs_succ]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ hi =>
      ih _ (half_far hi hw)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (far_le _ _ (fun i => runs_nn univ hu _ _)) hs

theorem one_hit (x : X l) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
    (hh : toll U) (n : ℕ) (w : W l) :
    |runs univ F n w - runs (far x) F n w| ≤ 72 * mark (runs univ U) n w := by
  induction n generalizing w with
  | zero => simp only [runs_zero,sub_self,abs_zero,mark_zero,mul_zero,le_refl]
  | succ n ih =>
    rw [runs_succ,runs_succ,split_all x (fun i => runs univ F n (tick i w)), add_sub_right_comm, ← sum_sub_distrib, runs_mark]
    refine (abs_add_le _ _).trans ?_
    have h0 := runs_nn univ hu n w
    have h1 : |∑ i ∈ near x, runs univ F n (tick i w)| ≤ 12 * (6 * runs univ U n w) :=
      near_le x _ (by positivity) fun i => (runs_abs hf n _).trans
        (toll_tick (runs_toll univ hh n) i w)
    have h2 : (∑ i ∈ far x, 72 * mark (runs univ U) n (tick i w)) ≤
        ∑ i, 72 * mark (runs univ U) n (tick i w) :=
      far_le x _ (fun i => mul_nonneg (by norm_num) (mark_nn (runs_nn univ hu) n _))
    refine (add_le_add ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => ih _).trans h2))
      h1).trans_eq ?_
    rw [← Finset.mul_sum]
    ring

lemma near_residual (x : X l) (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
    (hh : toll U) (h1 : ∀ w, Half x w → |F w| ≤ s*U w)
    (n : ℕ) (w : W l) (hw : Clear x w) :
    |(∑ i ∈ near x, runs univ F n (tick i w)) - runs (far x) F n (tick (x,0) w)| ≤
      5184 * mark (runs univ U) n w + 72*s * runs univ U n w := by
  have h0 := runs_nn univ hu n w
  have h2 := mark_nn (runs_nn univ hu) n w
  let g (i : E l) := runs univ F n (tick i w) -
    if i = (x,0) then runs (far x) F n (tick i w) else 0
  have hbound (i : E l) : |g i| ≤
      72 * (6 * mark (runs univ U) n w) + s * (6 * runs univ U n w) := by
    have h3 := (one_hit x hu hf hh n (tick i w)).trans
      (mul_le_mul_of_nonneg_left (toll_tick (mark_toll (runs_toll univ hh) n) i w)
        (by norm_num))
    unfold g
    by_cases hi : i = (x,0)
    · rw [ite_eq_left hi]
      exact h3.trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hi,sub_zero]
    have he := abs_add_le (runs univ F n (tick i w) - runs (far x) F n (tick i w))
      (runs (far x) F n (tick i w))
    rw [sub_add_cancel] at he
    refine he.trans (add_le_add h3 ?_)
    exact (runs_half x hs hu h1 n _ (tick_half hi hw)).trans
      (mul_le_mul_of_nonneg_left (toll_tick (runs_toll univ hh n) i w) hs)
  have he : ∑ i ∈ near x, g i =
      (∑ i ∈ near x, runs univ F n (tick i w)) - runs (far x) F n (tick (x,0) w) := by
    simp only [g,sum_sub_distrib,sum_ite_eq',near_mem,↓reduceIte]
  rw [← he]
  exact (near_le x g (by positivity) hbound).trans_eq (by ring)

end FTOD.HC.Gap
