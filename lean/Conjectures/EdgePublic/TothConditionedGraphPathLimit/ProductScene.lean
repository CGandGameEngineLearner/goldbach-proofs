import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductScale

noncomputable section
namespace GPath.PSteps

open MeasureTheory Filter Topology GPathBridge GPathHeat TothPTL
open scoped Classical

variable {d r : ℕ}

lemma measurable_curve (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) :
    Measurable (s.refPath R j ω) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun u =>
    measurable_pi_iff.mpr fun k => ?_
  have h (t : ℝ) : Measurable (fun ξ : R.Ξ => s.stitch R j ω i ξ t) := by
    unfold Scene.stitch
    split
    · exact measurable_const
    split
    · exact measurable_const
    exact measurable_rwPos _ _ _
  exact ((show Measurable (fun x : ℤ => (x : ℝ)) from measurable_of_countable _).comp
    ((measurable_pi_apply k).comp ((h _).comp (measurable_pi_apply i)))).sub_const _ |>.div_const _

lemma curve_bound {s : Scene d r} (R : RWData d) (j : J r) (ω : s.I.Ω)
    {η : ℝ} (hv : s.Valid) (hg : s.Good j η ω) (ξ : Fin r → R.Ξ) (i : Fin r)
    (hpin : disp R.N (ξ i) (s.mid j i) = s.gap ω i) (q : Q) (k : Fin d) :
    |s.refPath R j ω ξ i q k -
      scale s j i * Multi.coord R (s.mid j i) (innerTime s j i) (ξ i) q k| ≤ 3 * |η| := by
  have hβ : 0 < s.β := zero_lt_one.trans_le hv.1
  have hb := mid_pos hv j i
  have hs : 0 < Real.sqrt s.β := by positivity
  have he : η * Real.sqrt s.β ≤ |η| * Real.sqrt s.β :=
    mul_le_mul_of_nonneg_right (le_abs_self η) hs.le
  have hn := mul_nonneg (abs_nonneg η) hs.le
  have hmul (u : ℝ) : scale s j i * (u / Real.sqrt (s.mid j i)) = u / Real.sqrt s.β := by
    unfold scale
    field_simp
  unfold Scene.refPath Multi.coord
  rw [hmul, ← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  obtain ⟨hl,hr,hleft,hright⟩ := hg i
  let t := (q.val:ℝ)*s.tm j i
  change |((s.stitch R j ω i (ξ i) t k:ℝ) - (s.a i k:ℝ)) - _| ≤ _
  unfold Scene.stitch
  split
  · next ht =>
    have hz : innerTime s j i q = 0 :=
      (congrArg (min (s.mid j i)) (max_eq_left (sub_nonpos.mpr ht))).trans (min_eq_right hb.le)
    rw [hz,show disp R.N (ξ i) 0 k = 0 by simp [disp,R.hN0], Int.cast_zero, sub_zero]
    exact (hleft q ht k).trans (by linarith)
  · next ht =>
    split
    · next ht' =>
      have hz : innerTime s j i q = s.mid j i := by
        apply min_eq_left
        exact le_max_of_le_right (show s.mid j i ≤ t - s.h by unfold Scene.mid; linarith)
      rw [hz,hpin,Scene.gap,Pi.sub_apply,Int.cast_sub]
      have htail := abs_le.mp (hright q ht' k)
      change -_ ≤ ((s.right i (s.tm j i-t) ω k:ℝ) - (s.b i k:ℝ)) ∧ _ at htail
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (hl k),abs_le.mp (hr k)]
    · next ht' =>
      have hz : innerTime s j i q = t - s.h := by
        apply (congrArg (min (s.mid j i)) (max_eq_right (sub_nonneg.mpr (le_of_not_ge ht)))).trans
        apply min_eq_right
        unfold Scene.mid
        linarith
      rw [hz]
      simp only [rwPos,disp,Int.cast_add,Int.cast_natCast,Int.cast_sub]
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (hl k)]

lemma pin_ae (R : RWData d) (b : Fin r → ℝ) (z : Fin r → Lat d)
    (h : ∀ i, R.ν {ξ | disp R.N ξ (b i) = z i} ≠ 0) :
    ∀ᵐ w ∂Measure.pi (fun i => Multi.cond R (b i) (z i)), ∀ i,
        disp R.N (w i) (b i) = z i := by
  refine ae_all_iff.mpr fun i => ?_
  refine (measurePreserving_eval (fun j => Multi.cond R (b j) (z j)) i).quasiMeasurePreserving.ae
    (p:=fun ξ => disp R.N ξ (b i) = z i) ?_
  let E := {ξ | disp R.N ξ (b i) = z i}
  have hcond : Multi.cond R (b i) (z i) = ProbabilityTheory.cond R.ν E := by
    change (if R.ν E = 0 then R.ν else ProbabilityTheory.cond R.ν E) = _
    exact ite_eq_right (h i)
  rw [hcond]
  exact ProbabilityTheory.ae_cond_mem (meas_disp R.hN_meas _ (measurableSet_singleton _))

end GPath.PSteps
end
