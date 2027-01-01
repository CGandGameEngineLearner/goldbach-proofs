import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadLocal

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}
open FixedClock.Gap (runs runs_succ runs_zero runs_nn runs_abs runs_toll runs_mark
  mark mark_zero mark_nn mark_toll toll toll_tick cost cost_nn cost_succ)
variable {F U : W l → ℝ}

lemma shifted (x : E l) (F : W l → ℝ) (n : ℕ) (w : W l) :
    runs (far x) (fun v => F (tick x v)) n w =
      runs (far x) F n (tick x w) := by
  induction n generalizing w with
  | zero => simp only [runs_zero]
  | succ n ih =>
    rw [runs_succ,runs_succ]
    exact sum_congr rfl fun i hi => by rw [ih,far_tick hi]

lemma split_all (x : E l) (f : E l → ℝ) :
    (∑ i, f i) = (∑ i ∈ far x, f i) + ∑ i ∈ near x, f i :=
  (sum_sdiff (subset_univ _) : (∑ i ∈ univ \ near x, f i) +
    (∑ i ∈ near x, f i) = ∑ i, f i).symm

lemma far_le (x : E l) (f : E l → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ far x, f i) ≤ ∑ i, f i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

lemma near_le (x : E l) (f : E l → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, |f i| ≤ C) :
    |∑ i ∈ near x, f i| ≤ 12 * C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_bound x) hc

lemma runs_half (x : E l) (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w)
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

theorem one_hit (x : E l) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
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

lemma near_residual (x : E l) (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
    (hh : toll U) (h1 : ∀ w, Half x w → |F w| ≤ s*U w)
    (n : ℕ) (w : W l) (hw : Clear x w) :
    |(∑ i ∈ near x, runs univ F n (tick i w)) - runs (far x) F n (tick x w)| ≤
      5184 * mark (runs univ U) n w + 72*s * runs univ U n w := by
  have h0 := runs_nn univ hu n w
  have h2 := mark_nn (runs_nn univ hu) n w
  let g (i : E l) := runs univ F n (tick i w) -
    if i = x then runs (far x) F n (tick i w) else 0
  have hbound (i : E l) : |g i| ≤
      72 * (6 * mark (runs univ U) n w) + s * (6 * runs univ U n w) := by
    have h3 := (one_hit x hu hf hh n (tick i w)).trans
      (mul_le_mul_of_nonneg_left (toll_tick (mark_toll (runs_toll univ hh) n) i w)
        (by norm_num))
    unfold g
    by_cases hi : i = x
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
      (∑ i ∈ near x, runs univ F n (tick i w)) - runs (far x) F n (tick x w) := by
    simp only [g,sum_sub_distrib,sum_ite_eq',near_mem,↓reduceIte]
  rw [← he]
  exact (near_le x g (by positivity) hbound).trans_eq (by ring)

def shadow (x : E l) (F : W l → ℝ) (n : ℕ) (w : W l) :=
  runs (far x) F n w +
    mark (runs (far x) (fun v => F (tick x v))) n w

lemma shadow_succ (x : E l) (F : W l → ℝ) (n : ℕ) (w : W l) :
    shadow x F (n+1) w =
      (∑ i ∈ far x, shadow x F n (tick i w)) + runs (far x) F n (tick x w) := by
  unfold shadow
  rw [runs_succ, runs_mark, shifted, sum_add_distrib, add_assoc]

theorem gap_runs (x : E l) (hs : 0 ≤ s) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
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

end FTOD.FLC.Read
