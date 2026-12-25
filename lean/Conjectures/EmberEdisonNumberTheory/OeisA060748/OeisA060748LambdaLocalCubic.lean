import Lean.Elab.Tactic.Omega
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaUnitCubes

/-!
# The local cubic search at the prime above three in A060748

When the three coefficients have been normalized to valuations in `{0, 1, 2}`,
a primitive integral solution has a unit coordinate. Fixing that coordinate as
the one to solve for, it suffices to enumerate representatives modulo the
fourth power of the uniformizer for the other two coordinates. The Eisenstein
specialization writes the quotient as the quotient by nine.
-/

namespace OEIS.A060748

open IsLocalRing

/-- For the equation with coefficients `a`, `b`, and `π ^ d * c`, choose the
first two coordinates from `rep`. Divide the negative of their contribution
by `π ^ d` and require a unit quotient. Its ratio to `c` must be a cube
modulo `I`. -/
def cubicChartTest {R α : Type*} [CommRing R] (I : Ideal R)
    (π : R) (rep : α → R) (a b : R) (c : Rˣ) (d : ℕ) : Prop :=
  ∃ i j : α, ∃ u : R, IsUnit u ∧
    -(a * (rep i) ^ 3 + b * (rep j) ^ 3) = π ^ d * u ∧
    ∃ t : R ⧸ I, t ^ 3 = Ideal.Quotient.mk I ((↑(c⁻¹) : R) * u)

section Henselian

variable {R α : Type*} [CommRing R] [HenselianLocalRing R]

/-- The test on one chart is equivalent to an integral solution with the
coordinate being solved for a unit. Any system of representatives of
`R / (π ^ 4)` is sufficient for the test. -/
theorem cubic_chart_iff_mod_uniformizer_four {π : R}
    (hπ : π ∈ maximalIdeal R) (e : Rˣ) (hthree : (3 : R) = π ^ 2 * (e : R))
    (rep : α → R)
    (hrep : Function.Surjective fun i => Ideal.Quotient.mk
      (Ideal.span ({π ^ 4} : Set R)) (rep i))
    (a b : R) (c : Rˣ) (d : ℕ) (hd : d < 3) :
    (∃ x y z : R, IsUnit z ∧ a * x ^ 3 + b * y ^ 3 + π ^ d * (c : R) * z ^ 3 = 0) ↔
      cubicChartTest (Ideal.span ({π ^ 4} : Set R)) π rep a b c d := by
  let I := Ideal.span ({π ^ 4} : Set R)
  let q := Ideal.Quotient.mk I
  change _ ↔ cubicChartTest I π rep a b c d
  constructor
  · rintro ⟨x, y, z, hz, heq⟩
    have hprecision {v w : R} (hvw : q v = q w) : π ^ (d + 4) ∣ v ^ 3 - w ^ 3 := by
      have hsub : π ^ 4 ∣ v - w :=
        Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem v w).mp hvw)
      exact (pow_dvd_pow π (by omega : d + 4 ≤ 6)).trans
        (pow_six_dvd_sub_cubes_of_pow_four_dvd_sub ⟨(e : R), hthree⟩ hsub)
    obtain ⟨i, hi⟩ := hrep (q x)
    obtain ⟨j, hj⟩ := hrep (q y)
    obtain ⟨dx, hx⟩ := hprecision hi
    obtain ⟨dy, hy⟩ := hprecision hj
    let u := (c : R) * z ^ 3 - π ^ 4 * (a * dx + b * dy)
    have huρ : residue R u = residue R (c : R) * (residue R z) ^ 3 := by
      have hπρ : residue R π = 0 := (residue_eq_zero_iff π).mpr hπ
      simp only [u, map_sub, map_mul, map_pow, hπρ,
        zero_pow (by decide : (4 : ℕ) ≠ 0), zero_mul, sub_zero]
    have hu : IsUnit u := by
      apply (residue_ne_zero_iff_isUnit u).mp
      rw [huρ]
      exact mul_ne_zero ((residue_ne_zero_iff_isUnit (c : R)).mpr c.isUnit)
        (pow_ne_zero _ ((residue_ne_zero_iff_isUnit z).mpr hz))
    have hsum : -(a * x ^ 3 + b * y ^ 3) = π ^ d * (c : R) * z ^ 3 := by
      linear_combination -heq
    refine ⟨i, j, u, hu, ?_, q z, ?_⟩
    · calc
        _ = -(a * x ^ 3 + b * y ^ 3) -
              (a * ((rep i) ^ 3 - x ^ 3) + b * ((rep j) ^ 3 - y ^ 3)) := by ring
        _ = π ^ d * u := by
          rw [hsum, hx, hy, pow_add]
          dsimp [u]
          ring
    · have hqπ : q (π ^ 4) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hqu : q u = q (c : R) * (q z) ^ 3 := by
        change q ((c : R) * z ^ 3 - π ^ 4 * (a * dx + b * dy)) = _
        rw [map_sub, map_mul, map_mul, hqπ, zero_mul, sub_zero, map_pow]
      change (q z) ^ 3 = q ((↑(c⁻¹) : R) * u)
      rw [map_mul, hqu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rintro ⟨i, j, u, hu, hsum, t, ht⟩
    have hratio : IsUnit ((↑(c⁻¹) : R) * u) := (c⁻¹).isUnit.mul hu
    obtain ⟨z, hz⟩ := (unit_cube_iff_mod_uniformizer_four hπ e hthree hratio).mpr ⟨t, ht⟩
    have hzunit : IsUnit z := (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp (by rwa [hz])
    have hcz : (c : R) * z ^ 3 = u := by
      rw [hz, ← mul_assoc, Units.mul_inv, one_mul]
    refine ⟨rep i, rep j, z, hzunit, ?_⟩
    rw [mul_assoc, hcz, ← hsum]
    ring

/-- A normalized ternary cubic has a primitive integral solution exactly when
one of the three tests that solve for a unit coordinate passes. -/
theorem primitive_cubic_iff_mod_uniformizer_four {π : R}
    (hπ : π ∈ maximalIdeal R) (e : Rˣ) (hthree : (3 : R) = π ^ 2 * (e : R))
    (rep : α → R)
    (hrep : Function.Surjective fun i => Ideal.Quotient.mk
      (Ideal.span ({π ^ 4} : Set R)) (rep i))
    (b c : Rˣ) {r s : ℕ} (hr : r < 3) (hs : s < 3) :
    (∃ x y z : R, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      x ^ 3 + π ^ r * (b : R) * y ^ 3 + π ^ s * (c : R) * z ^ 3 = 0) ↔
      cubicChartTest (Ideal.span ({π ^ 4} : Set R)) π rep
        (π ^ r * (b : R)) (π ^ s * (c : R)) 1 0 ∨
      cubicChartTest (Ideal.span ({π ^ 4} : Set R)) π rep
        1 (π ^ s * (c : R)) b r ∨
      cubicChartTest (Ideal.span ({π ^ 4} : Set R)) π rep
        1 (π ^ r * (b : R)) c s := by
  have hx := cubic_chart_iff_mod_uniformizer_four hπ e hthree rep hrep
    (π ^ r * (b : R)) (π ^ s * (c : R)) 1 0 (by decide)
  have hy := cubic_chart_iff_mod_uniformizer_four hπ e hthree rep hrep
    1 (π ^ s * (c : R)) b r hr
  have hz := cubic_chart_iff_mod_uniformizer_four hπ e hthree rep hrep
    1 (π ^ r * (b : R)) c s hs
  constructor
  · rintro ⟨x, y, z, hunit, heq⟩
    rcases hunit with h | h | h
    · exact Or.inl (hx.mp ⟨y, z, x, h, by
        simpa [add_comm, add_left_comm, add_assoc] using heq⟩)
    · exact Or.inr (Or.inl (hy.mp ⟨x, z, y, h, by
        simpa [add_comm, add_left_comm, add_assoc] using heq⟩))
    · exact Or.inr (Or.inr (hz.mp ⟨x, y, z, h, by simpa using heq⟩))
  · rintro (h | h | h)
    · obtain ⟨y, z, x, hunit, heq⟩ := hx.mpr h
      exact ⟨x, y, z, Or.inl hunit, by
        simpa [add_comm, add_left_comm, add_assoc] using heq⟩
    · obtain ⟨x, z, y, hunit, heq⟩ := hy.mpr h
      exact ⟨x, y, z, Or.inr (Or.inl hunit), by
        simpa [add_comm, add_left_comm, add_assoc] using heq⟩
    · obtain ⟨x, y, z, hunit, heq⟩ := hz.mpr h
      exact ⟨x, y, z, Or.inr (Or.inr hunit), by simpa using heq⟩

/-- The Eisenstein specialization uses the representatives modulo nine
that appear in the reference local search. -/
theorem eisenstein_primitive_cubic_iff_mod_nine {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hωmax : 1 - ω ∈ maximalIdeal R)
    (rep : α → R)
    (hrep : Function.Surjective fun i => Ideal.Quotient.mk
      (Ideal.span ({(9 : R)} : Set R)) (rep i))
    (b c : Rˣ) {r s : ℕ} (hr : r < 3) (hs : s < 3) :
    (∃ x y z : R, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      x ^ 3 + (1 - ω) ^ r * (b : R) * y ^ 3 + (1 - ω) ^ s * (c : R) * z ^ 3 = 0) ↔
      cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - ω) rep
        ((1 - ω) ^ r * (b : R)) ((1 - ω) ^ s * (c : R)) 1 0 ∨
      cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - ω) rep
        1 ((1 - ω) ^ s * (c : R)) b r ∨
      cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - ω) rep
        1 ((1 - ω) ^ r * (b : R)) c s := by
  have hω₃ : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hωunit : IsUnit ω := .of_mul_eq_one (ω ^ 2) (by simpa [pow_succ'] using hω₃)
  have hram : (1 - ω) ^ 2 = (-3 : R) * ω := by linear_combination hω
  have hfour : (1 - ω) ^ 4 = (9 : R) * ω ^ 2 := by
    calc
      _ = ((1 - ω) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hram]; ring
  have hI : Ideal.span ({(1 - ω) ^ 4} : Set R) = Ideal.span ({(9 : R)} : Set R) := by
    rw [hfour]
    exact Ideal.span_singleton_mul_right_unit (hωunit.pow 2) 9
  have he : IsUnit (-(ω ^ 2)) := (hωunit.pow 2).neg
  have hthree : (3 : R) = (1 - ω) ^ 2 * (he.unit : R) := by
    rw [he.unit_spec, hram]
    calc
      (3 : R) = (3 : R) * ω ^ 3 := by rw [hω₃, mul_one]
      _ = _ := by ring
  rw [← hI] at hrep ⊢
  exact primitive_cubic_iff_mod_uniformizer_four hωmax he.unit hthree rep hrep b c hr hs

end Henselian

end OEIS.A060748

#print axioms OEIS.A060748.cubic_chart_iff_mod_uniformizer_four
#print axioms OEIS.A060748.primitive_cubic_iff_mod_uniformizer_four
#print axioms OEIS.A060748.eisenstein_primitive_cubic_iff_mod_nine
