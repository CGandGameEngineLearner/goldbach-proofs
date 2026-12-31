import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.Glue
import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjRun

noncomputable section
namespace HC10
open Adj
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal

theorem finish : FinishGoal := by
  intro d b β lam v w f m a hd hb hv hw hi hwlk q c hq D u μ hmesh hf
  obtain ⟨hlam,hl,hw1,fn,h0,bf,hup,hbal,hcov,hrms⟩ := hwlk
  subst f
  let ν := fun l => Air495.mark d l β
  let _ : ∀ l, IsProbabilityMeasure (ν l) := fun l => markProb d l hd hb
  let _ : ∀ l j, IsProbabilityMeasure (μ l j) := fun l j => cells_prob (ν l) (D l) (q l) j
  have hp : ∀ l, 0 < D l := fun l => markVolPos d l hd hb
  have hu : ∀ l j, 0 ≤ u l j := fun l => mass_nonneg (ν l) (D l) (q l) (hp l)
  have hs : ∀ l, ∑ j, u l j = D l := fun l => mass_sum (ν l) (D l) (q l) (hp l) (hq l)
  obtain ⟨ha,has⟩ := fractions c hp hu hs hf
  let F := fun l n => liftF (d:=d) (l:=l) (m:=m l) (fn n)
  let C := fun l => ∫ z, fn 0 (score z) ∂clocks d l β
  have hc (l) : (∫ x, F l 0 x ∂Measure.pi (μ l)) = C l :=
    lift_avg hd hb (hq l) (fn 0) ⟨1,bf 0⟩
  have hbd (l y) : |fn 0 y - C l| ≤ 1 + |C l| :=
    (abs_sub _ _).trans (add_le_add (bf 0 y) le_rfl)
  have hr : Tendsto (fun l => rms (μ l) (F l 0)) atTop (𝓝 v) := by
    refine hrms.congr' (Eventually.of_forall fun l => ?_)
    dsimp only
    rw [rms,hc]
    refine (lift_avg hd hb (hq l) (fun y => (fn 0 y - C l)^2)
      ⟨(1 + |C l|)^2,fun y => ?_⟩).symm
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd l y) _
  refine ⟨hr,spectral ha has hlam hl hv hw hi hw1 μ u c D (fun _ _ z => z.length)
    (fun _ _ => []) F hp (pointVolTop hd hb) hu hs (fun l n => lift_meas _ _ _ (fn n))
    (fun _ n _ => bf n _) (fun _ _ _ => List.length_eq_zero_iff) (fun l =>
      cell_count (ν l) (D l) (q l) (hp l)) hr ?_
    (run_lift hd hb q c hq fn bf hup hbal hmesh hf ha)⟩
  intro n
  refine (hcov n).congr' (Eventually.of_forall fun l => ?_)
  dsimp only
  rw [hc]
  refine (lift_avg hd hb (hq l) (fun y => (fn 0 y - C l)*fn n y)
    ⟨1 + |C l|,fun y => ?_⟩).symm
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bf n y)).trans (hbd l y)

end HC10
end
