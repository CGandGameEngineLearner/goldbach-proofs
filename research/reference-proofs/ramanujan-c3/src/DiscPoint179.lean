import Bounded179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]

abbrev inc (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
abbrev coord (k : Type) [Field k] : LaurentSeries k := inc k X
def BoundedPoint (g : LaurentSeries k →+* K) : Prop := ∀ p, ‖g (inc k p)‖ ≤ 1

variable {g : LaurentSeries k →+* K}

theorem BoundedPoint.unit (h : BoundedPoint g) {p : PowerSeries k} (hu : IsUnit p) :
    ‖g (inc k p)‖ = 1 := by
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  apply le_antisymm (h p)
  calc
    1 = ‖g (inc k (p*q))‖ := by rw [hq,map_one,map_one,norm_one]
    _ = ‖g (inc k p)‖ * ‖g (inc k q)‖ := by rw [map_mul,map_mul,norm_mul]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (h q)

theorem BoundedPoint.radial (h : BoundedPoint g) (x : LaurentSeries k) (hx : x ≠ 0) :
    ‖g x‖ = ‖g (coord k)‖ ^ x.order := by
  have hh : IsUnit x.powerSeriesPart := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff]
    simpa using (HahnSeries.coeff_order_eq_zero (x := x)).not.mpr hx
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart,RatFunc.single_zpow,map_mul,
    map_zpow₀,norm_mul,norm_zpow,← PowerSeries.coe_X]
  exact (congrArg (_ * ·) (h.unit hh)).trans (mul_one _)
#print axioms BoundedPoint.radial
