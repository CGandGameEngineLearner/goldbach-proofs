import Mathlib

namespace Cub969

theorem root : (∀ (k : Type) [Field k] [CharP k 3] [IsAlgClosed k] (c : PowerSeries k),
  PowerSeries.constantCoeff c = 0 → PowerSeries.coeff 1 c ≠ 0 →
  let R := PowerSeries k
  let X := PowerSeries.X (R := k)
  let E := PowerSeries.expand (R := k) 3 (by decide)
  ∃ u : R, u ^ 3 = E c ∧ (∃ v : R, IsUnit v ∧ u = X * v)) := by
  intro k instK instC instA c h0 h1
  choose a ha using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff n c) (n := 3) (by decide)
  let u := PowerSeries.mk a
  have hu (n : ℕ) : PowerSeries.coeff n u ^ 3 = PowerSeries.coeff n c := by
    rw [show u = PowerSeries.mk a by rfl, PowerSeries.coeff_mk, ha]
  refine ⟨u, ?_, ?_⟩
  · change u ^ 3 = PowerSeries.expand 3 (by decide) c
    rw [← PowerSeries.map_frobenius_expand 3 (by decide)]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split
    · exact hu _
    · exact map_zero _
  · have z := hu 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0] at z
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr (eq_zero_of_pow_eq_zero z)
    refine ⟨v, PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_), hv⟩
    intro hz
    apply h1
    rw [← hu 1, hv, PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hz]
    exact zero_pow (by decide)

end Cub969
