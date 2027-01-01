import Map182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
attribute [local instance] ring domain dvr char finite complete field algebra frac
variable (M N : LocalModel p E)

namespace Extension
variable {M N} (A : M.Extension N)

theorem positive : 0 < (A.φ (coord M.k)).order := by
  have hx : coord M.k ≠ 0 := (map_ne_zero_iff (inc M.k)
    (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have h := (HahnSeries.coeff_order_eq_zero (x := A.φ (coord M.k))).not.mpr
    ((map_ne_zero_iff _ A.φ.injective).mpr hx)
  have hc : PowerSeries.constantCoeff (A.ψ PowerSeries.X) = 0 := by
    simpa [PowerSeries.isUnit_iff_constantCoeff] using A.nonunit
  by_contra! hn
  apply h
  generalize hd : (A.φ (coord M.k)).order = d at hn ⊢
  unfold coord
  rw [← A.compat]
  change ((A.ψ PowerSeries.X : PowerSeries N.k) : LaurentSeries N.k).coeff d = 0
  rw [PowerSeries.coeff_coe]
  rcases hn.eq_or_lt with rfl | hlt
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  rw [ite_eq_left hlt]
#print axioms positive
