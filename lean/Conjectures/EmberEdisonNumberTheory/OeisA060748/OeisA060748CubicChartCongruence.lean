import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaLocalCubic

/-! A finite congruence in the three chart coordinates. -/

namespace OEIS.A060748

open IsLocalRing

/-- An exact local chart test can be decided by testing triples of residue
representatives. The coordinate being solved for must have nonzero residue
and the equation is tested at precision `π ^ (d + 4)`. -/
theorem cubicChartTest_iff_pow_dvd {R α : Type*} [CommRing R] [IsLocalRing R]
    {π : R} (hπ : π ∈ maximalIdeal R) (rep : α → R)
    (hrep : Function.Surjective fun i => Ideal.Quotient.mk
      (Ideal.span ({π ^ 4} : Set R)) (rep i)) (a b : R) (c : Rˣ) (d : ℕ) :
    cubicChartTest (Ideal.span ({π ^ 4} : Set R)) π rep a b c d ↔
      ∃ i j k : α, IsUnit (rep k) ∧ π ^ (d + 4) ∣
        a * (rep i) ^ 3 + b * (rep j) ^ 3 + π ^ d * (c : R) * (rep k) ^ 3 := by
  let I := Ideal.span ({π ^ 4} : Set R)
  let q := Ideal.Quotient.mk I
  let ρ := residue R
  have hρπ : ρ π = 0 := (residue_eq_zero_iff π).mpr hπ
  have hρc : ρ (c : R) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr c.isUnit
  have hqπ : q (π ^ 4) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  constructor
  · rintro ⟨i, j, u, hu, hsum, t, ht⟩
    obtain ⟨k, hk⟩ := hrep t
    change q (rep k) = t at hk
    have hqku : q ((c : R) * (rep k) ^ 3) = q u := by
      change t ^ 3 = q ((↑(c⁻¹) : R) * u) at ht
      rw [map_mul, map_pow, hk, ht, map_mul, ← mul_assoc, ← map_mul, Units.mul_inv,
        map_one, one_mul]
    have hdiv : π ^ 4 ∣ (c : R) * (rep k) ^ 3 - u :=
      Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hqku)
    obtain ⟨t', ht'⟩ := hdiv
    have hρeq : ρ (c : R) * (ρ (rep k)) ^ 3 = ρ u := by
      apply sub_eq_zero.mp
      simpa only [map_sub, map_mul, map_pow, hρπ, zero_pow (by decide : (4 : ℕ) ≠ 0),
        zero_mul] using congrArg ρ ht'
    have hunit : IsUnit (rep k) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      intro hz
      rw [hz, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] at hρeq
      exact (residue_ne_zero_iff_isUnit u).mpr hu hρeq.symm
    refine ⟨i, j, k, hunit, t', ?_⟩
    rw [pow_add]
    linear_combination π ^ d * ht' - hsum
  · rintro ⟨i, j, k, hk, t, ht⟩
    rw [pow_add] at ht
    let u : R := (c : R) * (rep k) ^ 3 - π ^ 4 * t
    have hu : IsUnit u := by
      apply (residue_ne_zero_iff_isUnit _).mp
      change ρ ((c : R) * (rep k) ^ 3 - π ^ 4 * t) ≠ 0
      rw [map_sub, map_mul, map_pow, map_mul, map_pow, hρπ,
        zero_pow (by decide : (4 : ℕ) ≠ 0), zero_mul, sub_zero]
      exact mul_ne_zero hρc (pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr hk))
    have hqu : q u = q (c : R) * q (rep k) ^ 3 := by
      simp only [u, map_sub, map_mul, hqπ, zero_mul, sub_zero, map_pow]
    refine ⟨i, j, u, hu, ?_, q (rep k), ?_⟩
    · dsimp only [u]
      linear_combination -ht
    · change q (rep k) ^ 3 = q ((↑(c⁻¹) : R) * u)
      rw [map_mul, hqu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end OEIS.A060748

#print axioms OEIS.A060748.cubicChartTest_iff_pow_dvd
