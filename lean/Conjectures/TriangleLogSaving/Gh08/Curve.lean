import Conjectures.TriangleLogSaving.Gh08.Move
import Conjectures.TriangleLogSaving.Gh08.Ints

open Finset Filter
open scoped Topology Interval

namespace AreaH

private theorem margin_tiny : ∀ᶠ x : ℕ in atTop, margin x < 1/100 := by
  have ht : Tendsto margin atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact ht.eventually (gt_mem_nhds (by norm_num))

theorem inner_curve (ε:ℝ) (he:0<ε) : ∀ᶠ x:ℕ in atTop, ∀ p : ℕ, ∀ η:ℝ,
 |η| ≤ margin x → lv x p ∈ Set.Icc (3/10:ℝ) (13/25) → lv x p ≤ 1/2+|η| →
 |(∑ r ∈ splitP x p η, (1/(r:ℝ)) * (1/(1-lv x p-lv x r))) - curve true (lv x p)| ≤ ε := by
  let g := fun z t : ℝ => 1 / max (1/20) (1-z-t)
  have hg : Continuous (fun z : ℝ × ℝ => g z.1 z.2) := by
    have hd : Continuous (fun z : ℝ × ℝ => max (1/20) (1-z.1-z.2)) := by fun_prop
    exact continuous_const.div hd (fun z => ne_of_gt
      (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/20) (le_max_left _ _)))
  filter_upwards [moving (by norm_num : (3/10:ℝ) ≤ 13/25) g hg.continuousOn ε he,
    margin_tiny] with x hx hm
  intro p η hη hp hpa
  have hη' := abs_le.mp hη
  have ht := hx (lv x p) hp (1/4) ((1-lv x p)/2)
    (1/4+η) ((1-lv x p)/2-η)
    (by constructor <;> norm_num)
    (by constructor <;> linarith [hp.1, hp.2])
    (by constructor <;> linarith)
    (by constructor <;> linarith [hp.1, hp.2])
    (by rw [add_sub_cancel_left]; exact hη)
    (by rw [sub_right_comm, sub_self, zero_sub, abs_neg]; exact hη)
    (by linarith [abs_nonneg η])
  have hs : (∑ r ∈ splitP x p η, (1/(r:ℝ)) * (1/(1-lv x p-lv x r))) =
      ∑ r ∈ splitP x p η, (1/(r:ℝ)) * g (lv x p) (lv x r) := by
    refine sum_congr rfl fun r hr => ?_
    have h := (mem_filter.mp hr).2.2
    unfold g
    rw [max_eq_right (by linarith [hp.2] : 1/20 ≤ 1-lv x p-lv x r)]
  have hi : (∫ t in (1/4:ℝ)..((1-lv x p)/2), (1/t)*(1/(1-lv x p-t))) =
      ∫ t in (1/4:ℝ)..((1-lv x p)/2), (1/t)*g (lv x p) t := by
    apply intervalIntegral.integral_congr
    intro t h
    have h' : t ≤ max (1/4) ((1-lv x p)/2) := h.2
    have hu : t ≤ 1-lv x p-1/20 :=
      h'.trans (max_le (by linarith [hp.2]) (by linarith [hp.2]))
    unfold g
    dsimp only
    rw [max_eq_right (by linarith : 1/20 ≤ 1-lv x p-t)]
  rw [hs, ← innerInt _ hp, hi]
  exact ht

private theorem curve_cont (j : Bool) :
    ContinuousOn (fun z : ℝ × ℝ => curve j z.2)
      (Set.Icc (0:ℝ) 0 ×ˢ Set.Icc (1/5:ℝ) (3/5)) := by
  have h (z : ℝ × ℝ) (hz : z ∈ Set.Icc (0:ℝ) 0 ×ˢ Set.Icc (1/5:ℝ) (3/5)) :
      1-z.2 ≠ 0 := by linarith [hz.2.2]
  cases j
  · exact continuousOn_const.div (continuousOn_const.sub continuous_snd.continuousOn) h
  · exact ((continuousOn_const.sub
      (continuousOn_const.mul continuous_snd.continuousOn)).log
      (fun z hz => by change 3 - 4 * z.2 ≠ 0; linarith [hz.2.2])).div
        (continuousOn_const.sub continuous_snd.continuousOn) h

theorem outer_curve (ε:ℝ) (he:0<ε) : ∀ᶠ x:ℕ in atTop, ∀ hi j:Bool, ∀ η:ℝ, |η| ≤ margin x →
 |(∑ p ∈ layer x (leftE hi+η) (rightE hi-η), 1/(p:ℝ)*curve j (lv x p)) -
   ∫ a in (leftE hi)..(rightE hi), (1/a)*curve j a| ≤ ε := by
  rw [eventually_all]
  intro hi
  rw [eventually_all]
  intro j
  filter_upwards [moving (le_refl (0:ℝ)) (fun _ => curve j) (curve_cont j) ε he,
    margin_tiny] with x hx hm
  intro η hη
  have hη' := abs_le.mp hη
  have hl : 1/3 ≤ leftE hi ∧ leftE hi ≤ rightE hi ∧ rightE hi ≤ 1/2 := by
    cases hi <;> norm_num [leftE, rightE]
  exact hx 0 ⟨le_rfl,le_rfl⟩ (leftE hi) (rightE hi) (leftE hi+η) (rightE hi-η)
    (by constructor <;> linarith)
    (by constructor <;> linarith)
    (by constructor <;> linarith)
    (by constructor <;> linarith)
    (by rw [add_sub_cancel_left]; exact hη)
    (by rw [sub_right_comm, sub_self, zero_sub, abs_neg]; exact hη)
    (by linarith)

end AreaH
