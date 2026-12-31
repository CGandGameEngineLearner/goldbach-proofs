import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductScene
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductTarget

noncomputable section
namespace GPath.PSteps

open MeasureTheory Filter Topology GPathBridge GPathBridge.RW TothPTL
open GPathHeat hiding Paths
open scoped Classical

variable {d r : ℕ}

def pinRows (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω) (i : Fin r) :=
  pinned R (s.mid j i) (s.gap ω i)

lemma value_bound (s : Scene d r) (R : RWData d) (j : J r) (ω : s.I.Ω)
    {f : U d r → ℝ} (hf : Test f) {m : ℕ} {η ε C : ℝ} (he : 0 < η) (hc : 0 < C)
    (hv : s.Valid) (hg : s.Good j ε ω) (hC : ∀ i, |scale s j i| ≤ C)
    (h : ∀ i, R.ν {ξ | disp R.N ξ (s.mid j i) = s.gap ω i} ≠ 0)
    (hp : ∀ i, (Multi.cond R (s.mid j i) (s.gap ω i)).real
      (Multi.bad R (s.mid j i) (innerTime s j i) m η) ≤ η) :
    |s.value R j f ω - view f (scale s j) (snap 1 m) (pinRows s R j ω)| ≤
      (3*|ε| + C*η) + (r:ℝ)*η*2 := by
  let p := fun (i : Fin r) (ξ : R.Ξ) => clamped 1 (path R.N (s.mid j i) ξ)
  let μ := fun i => Multi.cond R (s.mid j i) (s.gap ω i)
  have hm (i) : Measurable (p i) := meas_clamped_path R.hN_meas _ _
  have hm' : Measurable (fun w : Fin r → R.Ξ => fun i => p i (w i)) :=
    measurable_pi_iff.mpr fun i => (hm i).comp (measurable_pi_apply i)
  rw [view_map μ hf (scale s j) (snap 1 m) _ p hm (fun _ => rfl), Scene.value]
  refine close_test μ hf (measurable_curve s R j ω)
    (y:=fun w => read (scale s j) (snap 1 m) (fun i => p i (w i)))
    ((read_meas _ _).comp hm')
    (B:=fun i => Multi.bad R (s.mid j i) (innerTime s j i) m η)
    (fun _ => Multi.bad_meas _ _ _ _ _) (by positivity) hp ?_
  filter_upwards [pin_ae R (s.mid j) (s.gap ω) h] with ξ hξ
  intro i hi q k
  have hb : |Multi.coord R (s.mid j i) (innerTime s j i) (ξ i) q k -
      p i (ξ i) (snap 1 m q.val) k| ≤ η :=
    le_of_not_gt (fun h' => hi ⟨q,k,h'⟩)
  refine (abs_sub_le _ _ _).trans (add_le_add (curve_bound R j ω hv hg ξ i (hξ i) q k) ?_)
  unfold read
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (hC i) hb (abs_nonneg _) hc.le

variable (hd : 3 ≤ d) (R : RWData d) {κ : Measure (W d)} [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) {z : Fin r → Y d} (j : J r)
    (s : ℕ → Scene d r) (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0))
    (hz : ∀ i k, Tendsto (fun n => (s n).off i k) atTop (𝓝 (z i k)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ω : ∀ n, (s n).I.Ω)
    (hg : ∀ᶠ n in atTop, (s n).Good j (ε n) (ω n))

include hd hκ hv hb hh hz hε hg in
lemma convergence (i : Fin r) :
    Tendsto (fun n => pinRows (s n) R j (ω n) i) atTop (𝓝 (limitRows κ z j i)) :=
  weak hd R hκ (mid_top hv hb hh j i) (gap_limit hv hh hz hε ω hg i)

include hv hb hh hz hε hg in
lemma positive :
    ∀ᶠ n in atTop, ∀ i, R.ν {ξ | disp R.N ξ ((s n).mid j i) = (s n).gap (ω n) i} ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  have h := Fdd.mass_limit R (mid_top hv hb hh j i) (gap_limit hv hh hz hε ω hg i)
  filter_upwards [h.eventually (lt_mem_nhds (Fdd.dens_prod_pos _))] with n hn
  have hh' : 0 < R.ν.real {ξ | disp R.N ξ ((s n).mid j i) = (s n).gap (ω n) i} :=
    pos_of_mul_pos_right hn (by positivity)
  exact (ENNReal.toReal_pos_iff.mp hh').1.ne'

include hd hκ hv hb hh hz hε hg in
lemma estimate {η : ℝ} (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ i,
      (limitRows κ z j i : Measure (Paths d)).real (far m η) ≤ η ∧
      ∀ᶠ n in atTop, (Multi.cond R ((s n).mid j i) ((s n).gap (ω n) i)).real
        (Multi.bad R ((s n).mid j i) (innerTime (s n) j i) m η) ≤ η := by
  refine eventually_all.mpr fun i => ?_
  have h := Multi.eventual_miss R (mid_top hv hb hh j i) (gap_limit hv hh hz hε ω hg i) he
  filter_upwards [h,eventually_gt_atTop 0] with m hM hm
  refine ⟨far_limit he (convergence hd R hκ j s hv hb hh hz hε ω hg i) ?_, ?_⟩
  · filter_upwards [hM] with n hn
    rw [pinRows,pin_far]
    apply hn
    intro q
    have hq : 0 ≤ (q.val:ℝ) := by exact_mod_cast q.property.1
    have hu : (q.val:ℝ) ≤ 1 := by exact_mod_cast q.property.2
    have hp := mid_pos (hv n) j i
    exact ⟨mul_nonneg hq hp.le, mul_le_of_le_one_left hp.le hu,
      by rw [sub_self,abs_zero]; positivity⟩
  filter_upwards [hM, inner_spaced hv hh j i hm] with n hn hn'
  exact hn _ hn'

end GPath.PSteps
end
