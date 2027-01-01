import Conjectures.EdgePublic.FerroPressureDifferentiability.Pressure

noncomputable section
namespace FTOD.Press
open Finset Filter NormedSpace
open scoped Topology

variable {β : ℝ}

lemma convex_limit {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (hc : ∀ i, ConvexOn ℝ Set.univ (u i)) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto (h (a • x + b • y))
    (((h x).const_mul a).add ((h y).const_mul b))
    (Eventually.of_forall fun i => (hc i).2 hx hy ha hb hab)

theorem field_value_convex (l : ℕ) (hb : 0 < β) :
    ConvexOn ℝ Set.univ (fun x => value β x l) := by
  have hh : Lee.Good (exp (spinH l β)) := by
    simpa only [mul_one] using (Lee.Heat.ordinary l hb.le).forward 1 Lee.good_one
  have he : (fun x => value β x l) =
      fieldRate (V l) (Lee.row (exp (spinH l β)) 1 1) := by
    funext x
    rw [value,fieldRate,Lee.row_trace,part_trace,one_mul,div_one]
  rw [he]
  exact hh.row_convex _ (volume_pos l) one_pos

def moment (β : ℝ) := derivWithin (limit β) (Set.Ioi 0) 0

theorem field_limit (hb : 0 < β) :
    Tendsto (fun x => (limit β x - limit β 0) / x) (𝓝[>] 0) (𝓝 (moment β)) := by
  have hc : ConvexOn ℝ Set.univ (limit β) :=
    convex_limit (u:=fun l h => value β h l) (value_limit hb) (fun l => field_value_convex l hb)
  have ht := hc.hasDerivWithinAt_rightDeriv_of_mem_interior
    (x:=0) (by simp)
  refine ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp ht).congr (fun y => ?_)
  simp only [slope_def_field,sub_zero]

theorem has_mag (hb : 0 < β) : Mag β (moment β) := by
  refine ⟨fun h => limit β h - 3*β/2,fun h => (value_limit hb h).sub_const _,?_⟩
  intro ε he
  obtain ⟨d,hd,hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp (field_limit hb) ε he
  refine ⟨d,hd,?_⟩
  intro h hh' hsmall
  rw [sub_sub_sub_cancel_right, ← Real.dist_eq]
  exact hh hh' (by rwa [Real.dist_eq,sub_zero,abs_of_pos hh'])

end FTOD.Press
