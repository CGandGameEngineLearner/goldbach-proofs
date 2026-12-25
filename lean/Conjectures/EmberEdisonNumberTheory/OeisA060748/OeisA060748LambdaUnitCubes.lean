import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unit cubes at the prime above three in A060748

The local search in Section 1 of the A060748 note tests the unit part of a
coefficient modulo the fourth power of the uniformizer. The exact arithmetic
in the reference implementation works modulo nine in Eisenstein coordinates.
-/

namespace OEIS.A060748

open IsLocalRing Polynomial

/-- Replacing a coordinate modulo the fourth power preserves its cube modulo
the sixth power. This retains four powers of precision after division by a
normalized coefficient of valuation at most two. -/
theorem pow_six_dvd_sub_cubes_of_pow_four_dvd_sub {R : Type*} [CommRing R]
    {π x y : R} (hthree : π ^ 2 ∣ (3 : R)) (hxy : π ^ 4 ∣ x - y) :
    π ^ 6 ∣ x ^ 3 - y ^ 3 := by
  obtain ⟨c, hc⟩ := hthree
  obtain ⟨t, ht⟩ := hxy
  have hx : x = y + π ^ 4 * t := by linear_combination ht
  refine ⟨c * y ^ 2 * t + π ^ 4 * c * y * t ^ 2 + π ^ 6 * t ^ 3, ?_⟩
  calc
    x ^ 3 - y ^ 3 =
        (3 : R) * y ^ 2 * (π ^ 4 * t) + 3 * y * (π ^ 4 * t) ^ 2 + (π ^ 4 * t) ^ 3 := by
      rw [hx]
      ring
    _ = _ := by
      rw [hc]
      ring

section Henselian

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

local notation "ρ" => residue R

/-- If three is a unit times `π ^ 2`, every principal unit of the form
`1 + π ^ 4 * a` is a cube. The change of variable through a unit `w` makes
the equation monic, with a simple root at the residue of the unit factor of
three. -/
theorem principal_unit_cube_at_three {π : R} (hπ : π ∈ maximalIdeal R) (c : Rˣ)
    (hthree : (3 : R) = π ^ 2 * (c : R)) (a : R) :
    ∃ x : R, x ^ 3 = 1 + π ^ 4 * a := by
  let d : R := c
  let f : R[X] :=
    X ^ 3 - (C d * X ^ 2 + C (π ^ 2 * d * a) * X + C (π ^ 2 * a ^ 2))
  have hmonic : f.Monic := by
    apply monic_X_pow_sub
    have h₂ := degree_C_mul_X_pow_le 2 d
    have h₁ := (degree_C_mul_X_le (π ^ 2 * d * a)).trans
      (WithBot.coe_le_coe.mpr (by decide : (1 : ℕ) ≤ 2))
    have h₀ := (degree_C_le (a := π ^ 2 * a ^ 2)).trans
      (WithBot.coe_le_coe.mpr (by decide : (0 : ℕ) ≤ 2))
    exact (degree_add_le_of_le (degree_add_le_of_le h₂ h₁) h₀).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide : (2 : ℕ) < 3))
  have heval (w : R) : f.eval w =
      w ^ 3 - (d * w ^ 2 + π ^ 2 * d * a * w + π ^ 2 * a ^ 2) := by
    simp only [f, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hπρ : ρ π = 0 := (residue_eq_zero_iff π).mpr hπ
  have hthreeρ : ρ (3 : R) = 0 := by
    rw [hthree, map_mul, map_pow, hπρ, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  have hdρ : ρ d ≠ 0 := (residue_ne_zero_iff_isUnit d).mpr c.isUnit
  have hroot : f.eval d ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    simp only [heval, map_sub, map_add, map_mul, map_pow, hπρ,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
    ring
  have hder : IsUnit (f.derivative.eval d) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hderEval : f.derivative.eval d =
        (3 : R) * d ^ 2 - (d * 2 * d + π ^ 2 * d * a) := by
      simp only [f, derivative_sub, derivative_add, derivative_X_pow,
        derivative_C_mul_X_sq, derivative_C_mul_X, derivative_C, eval_sub, eval_add,
        eval_mul, eval_pow, eval_X, eval_C, add_zero]
      rfl
    have h : ρ (f.derivative.eval d) = (ρ d) ^ 2 := by
      have hchar : (3 : ResidueField R) = 0 := by simpa only [map_ofNat] using hthreeρ
      simp only [hderEval, map_sub, map_add, map_mul, map_pow, hthreeρ, hπρ, map_ofNat,
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
      linear_combination -((ρ d) ^ 2) * hchar
    rw [h]
    exact pow_ne_zero 2 hdρ
  obtain ⟨w, hw, hwd⟩ := HenselianLocalRing.is_henselian f hmonic d hroot hder
  have hwρ : ρ w = ρ d := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (residue_eq_zero_iff _).mpr hwd
  have hwunit : IsUnit w := (residue_ne_zero_iff_isUnit w).mp (by rwa [hwρ])
  obtain ⟨u, rfl⟩ := hwunit
  have hwu : (u : R) ^ 3 = d * (u : R) ^ 2 + π ^ 2 * d * a * (u : R) + π ^ 2 * a ^ 2 := by
    apply sub_eq_zero.mp
    rw [← heval]
    exact hw
  let z : R := ↑(u⁻¹)
  have huz : (u : R) * z = 1 := u.mul_inv
  have hscaled : 1 = d * z + π ^ 2 * d * a * z ^ 2 + π ^ 2 * a ^ 2 * z ^ 3 := by
    calc
      1 = ((u : R) * z) ^ 3 := by rw [huz, one_pow]
      _ = (u : R) ^ 3 * z ^ 3 := mul_pow _ _ _
      _ = d * ((u : R) * z) ^ 2 * z + π ^ 2 * d * a * ((u : R) * z) * z ^ 2 +
          π ^ 2 * a ^ 2 * z ^ 3 := by
        rw [hwu]
        ring
      _ = _ := by
        rw [huz]
        ring
  refine ⟨1 + π ^ 2 * a * z, ?_⟩
  calc
    (1 + π ^ 2 * a * z) ^ 3 = 1 + (3 : R) * (π ^ 2 * a * z) +
        3 * (π ^ 2 * a * z) ^ 2 + (π ^ 2 * a * z) ^ 3 := by ring
    _ = 1 + π ^ 4 * a * (d * z + π ^ 2 * d * a * z ^ 2 + π ^ 2 * a ^ 2 * z ^ 3) := by
      rw [hthree]
      ring
    _ = 1 + π ^ 4 * a := by rw [← hscaled, mul_one]

/-- A unit is a cube exactly when its image modulo the fourth power of the
uniformizer is a cube. The backward implication lifts a single quotient-ring
witness. -/
theorem unit_cube_iff_mod_uniformizer_four {π a : R}
    (hπ : π ∈ maximalIdeal R) (c : Rˣ) (hthree : (3 : R) = π ^ 2 * (c : R))
    (ha : IsUnit a) :
    (∃ x : R, x ^ 3 = a) ↔
      ∃ x : R ⧸ Ideal.span ({π ^ 4} : Set R),
        x ^ 3 = Ideal.Quotient.mk (Ideal.span ({π ^ 4} : Set R)) a := by
  let I := Ideal.span ({π ^ 4} : Set R)
  change (∃ x : R, x ^ 3 = a) ↔ ∃ x : R ⧸ I, x ^ 3 = Ideal.Quotient.mk I a
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Ideal.Quotient.mk I x, by rw [← map_pow, hx]⟩
  · rintro ⟨q, hq⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hab : a - b ^ 3 ∈ I := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem a (b ^ 3)).mp
      simpa only [map_pow] using hq.symm
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hab
    have hπρ : ρ π = 0 := (residue_eq_zero_iff π).mpr hπ
    have hρ : ρ a = (ρ b) ^ 3 := by
      simpa only [map_sub, map_pow, map_mul, hπρ, zero_pow (by decide : (4 : ℕ) ≠ 0),
        zero_mul, sub_eq_zero] using congrArg ρ hv
    have hb : IsUnit b := by
      apply (residue_ne_zero_iff_isUnit b).mp
      intro hb
      have haρ := (residue_ne_zero_iff_isUnit a).mpr ha
      apply haρ
      simpa [hb] using hρ
    obtain ⟨u, rfl⟩ := hb
    let z : R := ↑(u⁻¹)
    have huz : (u : R) * z = 1 := u.mul_inv
    obtain ⟨x, hx⟩ := principal_unit_cube_at_three hπ c hthree (v * z ^ 3)
    refine ⟨(u : R) * x, ?_⟩
    calc
      ((u : R) * x) ^ 3 = (u : R) ^ 3 * (1 + π ^ 4 * (v * z ^ 3)) := by rw [mul_pow, hx]
      _ = (u : R) ^ 3 + π ^ 4 * v * ((u : R) * z) ^ 3 := by ring
      _ = a := by
        rw [huz, one_pow, mul_one]
        linear_combination -hv

/-- For an Eisenstein root `ω` with `1 - ω` in the maximal ideal, the same
cube criterion uses the quotient by nine. This is the modulus used by the
finite search in `sel3.py`. -/
theorem eisenstein_unit_cube_iff_mod_nine {ω a : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hωmax : 1 - ω ∈ maximalIdeal R) (ha : IsUnit a) :
    (∃ x : R, x ^ 3 = a) ↔
      ∃ x : R ⧸ Ideal.span ({(9 : R)} : Set R),
        x ^ 3 = Ideal.Quotient.mk (Ideal.span ({(9 : R)} : Set R)) a := by
  have hω₃ : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hωunit : IsUnit ω := .of_mul_eq_one (ω ^ 2) (by simpa [pow_succ'] using hω₃)
  have hram : (1 - ω) ^ 2 = (-3 : R) * ω := by linear_combination hω
  have hfour : (1 - ω) ^ 4 = (9 : R) * ω ^ 2 := by
    calc
      _ = ((1 - ω) ^ 2) ^ 2 := by ring
      _ = _ := by
        rw [hram]
        ring
  have hI : Ideal.span ({(1 - ω) ^ 4} : Set R) = Ideal.span ({(9 : R)} : Set R) := by
    rw [hfour]
    exact Ideal.span_singleton_mul_right_unit (hωunit.pow 2) 9
  have hc : IsUnit (-(ω ^ 2)) := (hωunit.pow 2).neg
  have hthree : (3 : R) = (1 - ω) ^ 2 * (hc.unit : R) := by
    rw [hc.unit_spec, hram]
    calc
      (3 : R) = (3 : R) * ω ^ 3 := by rw [hω₃, mul_one]
      _ = _ := by ring
  rw [← hI]
  exact unit_cube_iff_mod_uniformizer_four hωmax hc.unit hthree ha

end Henselian

end OEIS.A060748

#print axioms OEIS.A060748.pow_six_dvd_sub_cubes_of_pow_four_dvd_sub
#print axioms OEIS.A060748.principal_unit_cube_at_three
#print axioms OEIS.A060748.unit_cube_iff_mod_uniformizer_four
#print axioms OEIS.A060748.eisenstein_unit_cube_iff_mod_nine
