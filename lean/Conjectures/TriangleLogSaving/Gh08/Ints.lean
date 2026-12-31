import Conjectures.TriangleLogSaving.Gh08.Tent

open Real Set
open scoped Interval
noncomputable section
namespace AreaH

private theorem piece (c l r : ℝ) (hl : 0 < l) (hr : 0 < r) (hcl : l < c) (hcr : r < c) :
    (∫ t in l..r, (1/t)*(1/(c-t))) = log (r*(c-l)/(l*(c-r))) / c := by
  have hc : 0 < c := hl.trans hcl
  have pos (t : ℝ) (ht : t ∈ [[l,r]]) : 0 < t ∧ 0 < c-t :=
    ⟨lt_of_lt_of_le (lt_min hl hr) ht.1, sub_pos.mpr (ht.2.trans_lt (max_lt hcl hcr))⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (log t - log (c-t))/c)]
  · rw [log_div (by positivity) (by positivity), log_mul hr.ne' (sub_pos.mpr hcl).ne',
      log_mul hl.ne' (sub_pos.mpr hcr).ne']
    ring
  · intro t ht
    obtain ⟨h₁,h₂⟩ := pos t ht
    convert ((Real.hasDerivAt_log h₁.ne').sub
      (((hasDerivAt_id' t).const_sub c).log h₂.ne')).div_const c using 1
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.div continuousOn_id (fun t ht => (pos t ht).1.ne')).mul
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => (pos t ht).2.ne'))

theorem innerInt (a : ℝ) (ha : a ∈ Set.Icc (3/10:ℝ) (13/25)) :
    (∫ t in (1/4:ℝ)..((1-a)/2), (1/t)*(1/(1-a-t))) = curve true a := by
  obtain ⟨_, h⟩ := ha
  rw [piece _ _ _ (by norm_num) (by linarith) (by linarith) (by linarith)]
  simp only [curve, ite_true]
  congr 2
  have hp : 0 < 1-a-(1-a)/2 := by linarith
  apply (div_eq_iff (by positivity)).2
  ring

theorem outerInt (hi : Bool) :
    (∫ t in (leftE hi)..(rightE hi), (1/t)*curve false t) =
      (if hi then Real.log (3/2) else Real.log (4/3)) := by
  cases hi <;> simp only [leftE, rightE, curve, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [piece _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

theorem tentInt : (∫ t in (1/4:ℝ)..1, tent t) = 3/8 := by
  have h : Continuous tent := by unfold tent; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (1/4) (1/2)) (h.intervalIntegrable (1/2) 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => 2*t^2-t) _ (h.intervalIntegrable (1/4) (1/2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => 2*t-t^2) _ (h.intervalIntegrable (1/2) 1)]
  · norm_num
  · intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [tent, min_eq_right (by linarith [ht.1]), max_eq_left (by linarith [ht.1])]
    convert ((hasDerivAt_id' t).const_mul 2).sub ((hasDerivAt_id' t).pow 2) using 1
    ring
  · intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [tent, min_eq_left (by linarith [ht.2]), max_eq_right (by linarith [ht.2])]
    convert (((hasDerivAt_id' t).pow 2).const_mul 2).sub (hasDerivAt_id' t) using 1
    ring

end AreaH
