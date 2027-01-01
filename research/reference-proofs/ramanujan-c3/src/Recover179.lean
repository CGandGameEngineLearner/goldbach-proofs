import Truncate179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]

variable {g : LaurentSeries k →+* K}



variable [Finite k] [CompleteSpace K] [IsUltrametricDist K]

theorem BoundedPoint.recover (h : BoundedPoint g) (hu : ‖g (coord k)‖ < 1)
    (hp : 0 < ‖g (coord k)‖) :
    g = laurentHom (constants g) (g (coord k)) hu hp := by
  apply IsFractionRing.ringHom_ext (A := PowerSeries k)
  intro p
  rw [laurent_power]
  apply tendsto_nhds_unique _ (term_summable (constants g) p (g (coord k)) hu).hasSum.tendsto_sum_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) hu)
  intro n
  rw [norm_sub_rev]
  exact h.error p n
#print axioms BoundedPoint.recover
