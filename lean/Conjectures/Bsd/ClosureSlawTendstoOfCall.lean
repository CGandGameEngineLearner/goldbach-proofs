import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d

open MeasureTheory Filter Conjectures.Bsd.SeedC03
theorem Conjectures.Bsd.ClosureSlawTendstoOfCall : (∀ {ι : Type} {l : Filter ι} {f : ι → Conjectures.Bsd.SeedC03.SLaw} {a₀ : Conjectures.Bsd.SeedC03.SLaw}, Filter.Tendsto (fun i => (f i).mass) l (nhds a₀.mass) → Filter.Tendsto (fun i => (f i).moment) l (nhds a₀.moment) → (∀ t, Filter.Tendsto (fun i => (f i).call t) l (nhds (a₀.call t))) → Filter.Tendsto f l (nhds a₀)) := by
  intro ι l f a₀ hm he hc
  have hpar (a : SLaw) (t : ℝ) :
      a.put t = a.call t - (a.moment - a.mass * t) := by
    have hi : Integrable (fun x => max (x-t) 0) a.μ :=
      (a.integrable.sub (integrable_const t)).sup (integrable_const (0:ℝ))
    have hj : Integrable (fun x => max (t-x) 0) a.μ :=
      ((integrable_const t).sub a.integrable).sup (integrable_const (0:ℝ))
    suffices a.call t - a.put t = a.moment - a.mass * t by linarith
    unfold SLaw.call SLaw.put SLaw.moment SLaw.mass
    rw [← integral_sub hi hj, ← smul_eq_mul, ← integral_const,
        ← integral_sub a.integrable (integrable_const t)]
    apply integral_congr_ae
    filter_upwards with x
    rcases le_total x t with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)];ring
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)];ring
  have hp : Tendsto (fun i => (f i).put) l (nhds a₀.put) := by
    apply tendsto_pi_nhds.mpr
    intro t
    simp only [hpar]
    exact (hc t).sub (he.sub (hm.mul_const t))
  have hci : Tendsto (fun i => (f i).call) l (nhds a₀.call) := tendsto_pi_nhds.mpr hc
  have ind : Topology.IsInducing (fun a : SLaw => (a.call, a.put)) := ⟨rfl⟩
  exact ind.tendsto_nhds_iff.mpr (hci.prodMk_nhds hp)
