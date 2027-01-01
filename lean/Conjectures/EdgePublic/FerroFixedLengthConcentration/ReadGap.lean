import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadCost

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}
open FixedClock.Gap (runs runs_succ runs_zero runs_nn runs_abs runs_toll runs_mark
  mark mark_zero mark_nn mark_toll toll toll_tick cost cost_nn cost_succ)
variable {F U : W l → ℝ}


lemma clear_le (x : E l) (s : ℝ) (F U : W l → ℝ)
    (hd : 0 ≤ δ) (hu : ∀ w, 0 ≤ U w)
    (h0 : ∀ w, Clear x w → |F w + s * F (tick x w)| ≤ δ * U w)
    (n : ℕ) (w : W l) (hw : Clear x w) :
    |runs (far x) F n w + s * runs (far x) (fun v => F (tick x v)) n w| ≤
      δ * runs univ U n w := by
  induction n generalizing w with
  | zero => simpa only [runs_zero] using h0 w hw
  | succ n ih =>
    rw [runs_succ,runs_succ,runs_succ,Finset.mul_sum,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      ih _ (clear_far hi hw)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (far_le x _ (fun _ => runs_nn univ hu _ _)) hd

lemma sum_shadow (x : E l) (F U : W l → ℝ) (hs : 0 < s) (hd : 0 ≤ δ)
    (hu : ∀ w, 0 ≤ U w)
    (h0 : ∀ w, Clear x w → |F w + s * F (tick x w)| ≤ δ * U w) :
    ∃ a, Gap.Sum s (shadow x F) (zeroW l) a ∧
      |a| ≤ δ * ∑ w, ker l s w * U w := by
  let G w := F (tick x w)
  let z := zeroW l
  have hclear : Clear x z := ⟨notMem_empty _,rfl,rfl,by simp [z,zeroW]⟩
  have hc (n : ℕ) :
      |Gap.coeff s n * runs (far x) F n z + s * (Gap.coeff s n * runs (far x) G n z)| ≤
      δ * (Gap.coeff s n * runs univ U n z) := by
    have hpos : 0 ≤ Gap.coeff s n := by unfold Gap.coeff; positivity
    rw [mul_left_comm s,← mul_add,abs_mul,abs_of_nonneg hpos,mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (clear_le x s F U hd hu h0 n z hclear) hpos
  have hf := Gap.sum_runs (far x) F s z
  have hg := Gap.sum_runs (far x) G s z
  have hm := Gap.sum_mark hg
  have hu' := Gap.sum_univ U s
  unfold Gap.Sum at *
  have h := hf.add (hg.mul_left s)
  have h' := hu'.mul_left δ
  refine ⟨_,?_,abs_le.mpr ⟨hasSum_le (fun n => (abs_le.mp (hc n)).1)
    h'.neg h,hasSum_le (fun n => (abs_le.mp (hc n)).2) h h'⟩⟩
  refine (hf.add hm).congr_fun fun n => ?_
  simp only [shadow,mul_add,G,z]

theorem slice_bound (x : E l) (hs : 0 < s) (hd : 0 ≤ δ)
    (F U : W l → ℝ) (hu : ∀ w, 0 ≤ U w) (hf : ∀ w, |F w| ≤ U w)
    (hu' : toll U)
    (h0 : ∀ w, Clear x w → |F w + s * F (tick x w)| ≤ δ * U w)
    (h1 : ∀ w, Half x w → |F w| ≤ s*U w) :
    |∑ w, ker l s w * F w| ≤ (2664*s^2 + δ) * ∑ w, ker l s w * U w := by
  have hclear : Clear x (zeroW l) := ⟨notMem_empty _,rfl,rfl,by simp [zeroW]⟩
  have hcost (n : ℕ) :
      |Gap.coeff s n * runs univ F n (zeroW l) -
       Gap.coeff s n * shadow x F n (zeroW l)| ≤
      Gap.coeff s n * cost s U n (zeroW l) := by
    have hpos : 0 ≤ Gap.coeff s n := by unfold Gap.coeff; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (gap_runs x hs.le hu hf hu' h1 n _ hclear) hpos
  have hF := Gap.sum_univ F s
  obtain ⟨a,hG,ha⟩ := sum_shadow x F U hs hd hu h0
  have hU := Gap.sum_cost U s
  unfold Gap.Sum at hF hG hU
  have h := hF.sub hG
  have he : |(∑ w, ker l s w * F w) - a| ≤ 2664*s^2 * ∑ w, ker l s w * U w :=
    abs_le.mpr ⟨hasSum_le (fun n => (abs_le.mp (hcost n)).1) hU.neg h,
      hasSum_le (fun n => (abs_le.mp (hcost n)).2) h hU⟩
  rw [add_mul]
  have hb := abs_add_le ((∑ w, ker l s w * F w) - a) a
  rw [sub_add_cancel] at hb
  exact hb.trans (add_le_add he ha)

end FTOD.FLC.Read
