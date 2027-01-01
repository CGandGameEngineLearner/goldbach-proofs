import LaurentField179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section
variable {k K : Type} [Field k] [Finite k] [NormedField K] [CompleteSpace K]
  [IsUltrametricDist K] (j : k →+* K) (f : PowerSeries k) (u : K)

variable (hu : ‖u‖ < 1) (hp : 0 < ‖u‖)

theorem parameter :
    laurentHom j u hu hp (HahnSeries.single (1 : ℤ) 1) = u := by
  rw [← PowerSeries.coe_X]
  change laurentHom j u hu hp (algebraMap (PowerSeries k) (LaurentSeries k) X) = u
  rw [laurent_power,substValue,tsum_eq_single 1]
  · simp [term]
  intro n hn
  simp [term,coeff_X,hn]

include hu hp in
theorem unit_part (x : LaurentSeries k) (hx : x ≠ 0) :
    ‖substValue j x.powerSeriesPart u‖ = 1 := by
  have hn : x.powerSeriesPart ≠ 0 := (x.powerSeriesPart_eq_zero).not.mpr hx
  have h0 : coeff 0 x.powerSeriesPart ≠ 0 := by
    rw [LaurentSeries.powerSeriesPart_coeff]
    simpa using (HahnSeries.coeff_order_eq_zero (x := x)).not.mpr hx
  have he : x.powerSeriesPart.order = 0 :=
    le_antisymm (order_le 0 h0) (by simp)
  rw [substitution_norm j _ u hn hu (by assumption), he]
  simp

theorem laurent_norm (x : LaurentSeries k) (hx : x ≠ 0) :
    ‖laurentHom j u hu hp x‖ = ‖u‖ ^ x.order := by
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart, RatFunc.single_zpow, map_mul,
    map_zpow₀, parameter,norm_mul,norm_zpow]
  change _ * ‖laurentHom j u hu hp (algebraMap (PowerSeries k) (LaurentSeries k)
    x.powerSeriesPart)‖ = _
  rw [laurent_power,unit_part j u hu hp x hx,mul_one]
#print axioms laurent_norm
