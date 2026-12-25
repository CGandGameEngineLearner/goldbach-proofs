import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaUnitCubes

/-! Two-coordinate tests for the three charts of a normalized cubic. -/

namespace OEIS.A060748

open IsLocalRing

variable {R A : Type*} [CommRing R] [HenselianLocalRing R]

/-- A unit third coordinate can be normalized to one. Two residue
representatives then suffice for the finite chart check. -/
theorem cubic_chart_unit_iff_two_coordinate_congruence {π : R}
    (hπ : π ∈ maximalIdeal R) (e : Rˣ) (hthree : (3 : R) = π ^ 2 * (e : R))
    (rep : A → R)
    (hrep : Function.Surjective fun i => Ideal.Quotient.mk
      (Ideal.span ({π ^ 4} : Set R)) (rep i))
    (a b : R) (c : Rˣ) (d : ℕ) (hd : d < 3) :
    (∃ x y z : R, IsUnit z ∧ a * x ^ 3 + b * y ^ 3 + π ^ d * (c : R) * z ^ 3 = 0) ↔
      ∃ i j : A, π ^ (d + 4) ∣ a * (rep i) ^ 3 + b * (rep j) ^ 3 + π ^ d * (c : R) := by
  let I := Ideal.span ({π ^ 4} : Set R)
  let q := Ideal.Quotient.mk I
  constructor
  · rintro ⟨x, y, z, hz, heq⟩
    obtain ⟨u, rfl⟩ := hz
    let v : R := ↑(u⁻¹)
    have huv : (u : R) * v = 1 := u.mul_inv
    have hnormalized : a * (x * v) ^ 3 + b * (y * v) ^ 3 + π ^ d * (c : R) = 0 := by
      calc
        _ = a * (x * v) ^ 3 + b * (y * v) ^ 3 + π ^ d * (c : R) * ((u : R) * v) ^ 3 := by
          rw [huv, one_pow, mul_one]
        _ = (a * x ^ 3 + b * y ^ 3 + π ^ d * (c : R) * (u : R) ^ 3) * v ^ 3 := by ring
        _ = 0 := by rw [heq, zero_mul]
    obtain ⟨i, hi⟩ := hrep (q (x * v))
    obtain ⟨j, hj⟩ := hrep (q (y * v))
    have hprecision {p t : R} (h : q p = q t) : π ^ (d + 4) ∣ p ^ 3 - t ^ 3 := by
      apply (pow_dvd_pow π (by omega : d + 4 ≤ 6)).trans
      apply pow_six_dvd_sub_cubes_of_pow_four_dvd_sub ⟨(e : R), hthree⟩
      exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h)
    refine ⟨i, j, ?_⟩
    convert dvd_add (dvd_mul_of_dvd_right (hprecision hi) a)
      (dvd_mul_of_dvd_right (hprecision hj) b) using 1
    linear_combination hnormalized
  · rintro ⟨i, j, t, ht⟩
    let z : R := 1 - π ^ 4 * (↑(c⁻¹) : R) * t
    have hπρ : residue R π = 0 := (residue_eq_zero_iff _).mpr hπ
    have hz : IsUnit z := by
      apply (residue_ne_zero_iff_isUnit _).mp
      simp [z, hπρ]
    have hqπ : q (π ^ 4) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hqz : q z = 1 := by
      change q (1 - π ^ 4 * (↑(c⁻¹) : R) * t) = 1
      rw [map_sub, map_one, map_mul, map_mul, hqπ, zero_mul, zero_mul, sub_zero]
    obtain ⟨w, hw⟩ := (unit_cube_iff_mod_uniformizer_four hπ e hthree hz).mpr
      ⟨1, by rw [hqz, one_pow]⟩
    have hwunit : IsUnit w :=
      (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp (hw.symm ▸ hz)
    refine ⟨rep i, rep j, w, hwunit, ?_⟩
    change a * (rep i) ^ 3 + b * (rep j) ^ 3 + π ^ d * (c : R) * w ^ 3 = 0
    rw [hw]
    rw [pow_add] at ht
    change a * (rep i) ^ 3 + b * (rep j) ^ 3 +
      π ^ d * (c : R) * (1 - π ^ 4 * (↑(c⁻¹) : R) * t) = 0
    have hcinv := c.mul_inv
    linear_combination ht - π ^ d * π ^ 4 * t * hcinv

end OEIS.A060748

#print axioms OEIS.A060748.cubic_chart_unit_iff_two_coordinate_congruence
