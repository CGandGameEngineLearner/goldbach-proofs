import Evaluate179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

variable (hu : ‖u‖ < 1) (hp : 0 < ‖u‖)
include hp in
theorem subst_injective : Function.Injective (substHom j u hu) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  by_contra hn
  have hpos : 0 < ‖substValue j p u‖ := by
    rw [substitution_norm j p u hn hu hp]
    positivity
  change substValue j p u = 0 at h
  simp [h] at hpos

def laurentHom : LaurentSeries k →+* K :=
  IsFractionRing.lift (K := LaurentSeries k) (subst_injective j u hu hp)

theorem laurent_power :
    laurentHom j u hu hp (algebraMap (PowerSeries k) (LaurentSeries k) f) =
    substValue j f u :=
  IsFractionRing.lift_algebraMap (subst_injective j u hu hp) f

theorem quotient_norm (g : PowerSeries k) (hf : f ≠ 0) (hg : g ≠ 0) :
    let i := algebraMap (PowerSeries k) (LaurentSeries k)
    ‖laurentHom j u hu hp (i f / i g)‖ =
      ‖u‖ ^ ((f.order.toNat : ℤ) - g.order.toNat) := by
  dsimp only
  rw [map_div₀, norm_div, laurent_power, laurent_power, substitution_norm j f u hf hu hp,
    substitution_norm j g u hg hu hp, zpow_sub₀ hp.ne', zpow_natCast, zpow_natCast]
#print axioms quotient_norm
