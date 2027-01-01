import Algebraic182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

theorem order_unit {f : PowerSeries k} (hf : IsUnit f) : (inc k f).order = 0 := by
  have hx : (inc k f).coeff 0 ≠ 0 := by
    change ((f : LaurentSeries k).coeff 0) ≠ 0
    simpa [PowerSeries.coeff_coe,coeff_zero_eq_constantCoeff_apply]
      using (isUnit_iff_ne_zero.mp (hf.map constantCoeff))
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hx)
  by_contra! hn
  have he := HahnSeries.coeff_order_eq_zero.not.mpr (hf.map (inc k)).ne_zero
  apply he
  change (f : LaurentSeries k).coeff (inc k f).order = _
  rw [PowerSeries.coeff_coe,ite_eq_left hn]

theorem order_part {x : LaurentSeries k} (hx : x ≠ 0) : IsUnit x.powerSeriesPart := by
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff]
  simpa using (HahnSeries.coeff_order_eq_zero (x := x)).not.mpr hx

theorem expand_pos (x : LaurentSeries k) (hx : 0 < x.order) :
    coord k ^ x.order.toNat * inc k x.powerSeriesPart = x := by
  have h : (HahnSeries.single x.order 1 : LaurentSeries k) = coord k ^ x.order.toNat := by
    rw [RatFunc.single_zpow,← PowerSeries.coe_X]
    change coord k ^ x.order = _
    rw [← zpow_natCast,Int.toNat_of_nonneg hx.le]
  exact h ▸ x.single_order_mul_powerSeriesPart
#print axioms expand_pos
#print axioms order_unit
