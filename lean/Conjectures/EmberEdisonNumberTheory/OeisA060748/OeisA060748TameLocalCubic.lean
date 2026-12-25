import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The tame local condition in the A060748 descent

Section 1 of the A060748 note tests local solubility at a prime dividing `m`
away from 3. The exponents of the second and third coefficients can each be
reduced to the interval `[0, 2]` by absorbing a cube into the corresponding
variable. For nonzero total exponent modulo 3, the normalized equation has
three cases, according to which two terms cancel at the smallest valuation.

Here the integral model uses a Henselian local domain and a nonzero
uniformizer generating its maximal ideal. A primitive solution has at least
one coordinate with nonzero residue.
-/

namespace OEIS.A060748

open IsLocalRing Polynomial

private theorem residue_cube_of_binary
    {k : Type*} [Field k] {a b x y : k} (ha : a ≠ 0)
    (hprim : x ≠ 0 ∨ y ≠ 0)
    (heq : a * x ^ 3 + b * y ^ 3 = 0) :
    ∃ t : k, a * t ^ 3 = b := by
  have hy : y ≠ 0 := by
    intro hy
    have hx : a * x ^ 3 = 0 := by simpa [hy] using heq
    have hx0 : x = 0 :=
      (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
        ((mul_eq_zero.mp hx).resolve_left ha)
    exact hprim.elim (fun hn => hn hx0) (fun hn => hn hy)
  refine ⟨-x / y, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 3 hy)]
  linear_combination -heq

section LocalDomain

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

local notation "ρ" => residue R

private theorem uniformizer_dvd_of_residue_eq_zero {π x : R}
    (hgen : maximalIdeal R = Ideal.span ({π} : Set R)) (hx : ρ x = 0) :
    π ∣ x := by
  apply Ideal.mem_span_singleton.mp
  rw [← hgen]
  exact (residue_eq_zero_iff x).mp hx

private theorem uniformizer_residue_eq_zero {π : R}
    (hgen : maximalIdeal R = Ideal.span ({π} : Set R)) :
    ρ π = 0 := by
  apply (residue_eq_zero_iff π).mpr
  rw [hgen]
  exact Ideal.mem_span_singleton_self π

private theorem residue_cube_of_primitive_two_unit_terms
    {π a b c x y z : R} {d : ℕ}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (hd : 0 < d) (hd3 : d < 3) (ha : IsUnit a) (hc : IsUnit c)
    (hprim : ρ x ≠ 0 ∨ ρ y ≠ 0 ∨ ρ z ≠ 0)
    (heq : a * x ^ 3 + b * y ^ 3 + π ^ d * c * z ^ 3 = 0) :
    ∃ t : ResidueField R, ρ a * t ^ 3 = ρ b := by
  have hπ0 : ρ π = 0 := uniformizer_residue_eq_zero hgen
  have hπd : (ρ π) ^ d = 0 := by rw [hπ0, zero_pow (by omega)]
  have hxy : ρ x ≠ 0 ∨ ρ y ≠ 0 := by
    by_cases hx : ρ x = 0
    · by_cases hy : ρ y = 0
      · obtain ⟨x₀, hx₀⟩ := uniformizer_dvd_of_residue_eq_zero hgen hx
        obtain ⟨y₀, hy₀⟩ := uniformizer_dvd_of_residue_eq_zero hgen hy
        have hsplit : π ^ 3 = π ^ d * π ^ (3 - d) := by
          rw [← pow_add, show d + (3 - d) = 3 by omega]
        have hfactor :
            π ^ d * (a * (π ^ (3 - d) * x₀ ^ 3) +
              b * (π ^ (3 - d) * y₀ ^ 3) + c * z ^ 3) = 0 := by
          calc
            _ = a * x ^ 3 + b * y ^ 3 + π ^ d * c * z ^ 3 := by
              simp only [hx₀, hy₀, mul_pow, hsplit]
              ring
            _ = 0 := heq
        have hcancel := (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero d hπ)
        have hπrest : (ρ π) ^ (3 - d) = 0 := by
          rw [hπ0, zero_pow (by omega)]
        have hzprod : ρ c * (ρ z) ^ 3 = 0 := by
          simpa only [map_add, map_mul, map_pow, map_zero, hπrest,
            zero_mul, mul_zero, zero_add] using congrArg ρ hcancel
        have hz : ρ z = 0 :=
          (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
            ((mul_eq_zero.mp hzprod).resolve_left ((residue_ne_zero_iff_isUnit c).mpr hc))
        rcases hprim with h | h | h
        · exact (h hx).elim
        · exact (h hy).elim
        · exact (h hz).elim
      · exact Or.inr hy
    · exact Or.inl hx
  apply residue_cube_of_binary ((residue_ne_zero_iff_isUnit a).mpr ha) hxy
  simpa only [map_add, map_mul, map_pow, map_zero, hπd, zero_mul, add_zero] using
    congrArg ρ heq

end LocalDomain

section Henselian

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

local notation "ρ" => residue R

/-- A cube relation between the reductions of two units lifts when the residue
characteristic is different from three. -/
theorem lift_residue_cube_relation (a b : Rˣ)
    (hthree : (3 : ResidueField R) ≠ 0)
    {t : ResidueField R} (ht : ρ (a : R) * t ^ 3 = ρ (b : R)) :
    ∃ x : R, (a : R) * x ^ 3 = (b : R) := by
  let q : R := (↑(a⁻¹) : R) * (b : R)
  have hq : (a : R) * q = (b : R) := by
    calc
      (a : R) * q = ((a : R) * (↑(a⁻¹) : R)) * (b : R) := (mul_assoc _ _ _).symm
      _ = (b : R) := by rw [Units.mul_inv, one_mul]
  have ha : ρ (a : R) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr a.isUnit
  have hb : ρ (b : R) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr b.isUnit
  have ht_ne : t ≠ 0 := by
    intro h
    apply hb
    simpa [h] using ht.symm
  have hqρ : ρ (a : R) * ρ q = ρ (b : R) := by
    simpa only [map_mul] using congrArg ρ hq
  have hroot : t ^ 3 = ρ q := mul_left_cancel₀ ha (ht.trans hqρ.symm)
  obtain ⟨t₀, ht₀⟩ := residue_surjective t
  let f : R[X] := X ^ 3 - C q
  have hf : f.Monic := monic_X_pow_sub_C q (by decide : (3 : ℕ) ≠ 0)
  have hf₀ : f.eval t₀ ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    simp [f, ht₀, hroot]
  have hf' : IsUnit (f.derivative.eval t₀) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have hderivative : f.derivative.eval t₀ = 3 * t₀ ^ 2 := by
      norm_num [f, derivative_sub, derivative_X_pow]
    rw [hderivative, map_mul, map_pow, map_ofNat, ht₀]
    exact mul_ne_zero hthree (pow_ne_zero 2 ht_ne)
  obtain ⟨x, hx, _⟩ := HenselianLocalRing.is_henselian f hf t₀ hf₀ hf'
  have hxq : x ^ 3 = q := sub_eq_zero.mp (by simpa [Polynomial.IsRoot, f] using hx)
  exact ⟨x, by rw [hxq, hq]⟩

variable [IsDomain R]

/-- The primitive integral model of the A060748 descent cubic away from 3 is
soluble exactly when the corresponding pair of coefficient units has the
same class modulo cubes in the residue field. The exponents `r` and `s` are
the valuations of the second and third coefficients reduced modulo three. -/
theorem tame_cubic_residue_condition
    {π : R} (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (hthree : (3 : ResidueField R) ≠ 0) (b c : Rˣ)
    {r s : ℕ} (hr : r < 3) (hs : s < 3) (he : (r + s) % 3 ≠ 0) :
    (∃ x y z : R, (ρ x ≠ 0 ∨ ρ y ≠ 0 ∨ ρ z ≠ 0) ∧
      x ^ 3 + π ^ r * (b : R) * y ^ 3 + π ^ s * (c : R) * z ^ 3 = 0) ↔
    (r = 0 ∧ ∃ t : ResidueField R, t ^ 3 = ρ (b : R)) ∨
    (s = 0 ∧ ∃ t : ResidueField R, t ^ 3 = ρ (c : R)) ∨
    (r = s ∧ ∃ t : ResidueField R, ρ (b : R) * t ^ 3 = ρ (c : R)) := by
  constructor
  · rintro ⟨x, y, z, hprim, heq⟩
    by_cases hr₀ : r = 0
    · have hs_pos : 0 < s := by omega
      have h := residue_cube_of_primitive_two_unit_terms (a := 1) (b := (b : R))
        hπ hgen hs_pos hs isUnit_one c.isUnit hprim (by simpa [hr₀] using heq)
      exact Or.inl ⟨hr₀, by simpa using h⟩
    by_cases hs₀ : s = 0
    · have hr_pos : 0 < r := by omega
      have hprim' : ρ x ≠ 0 ∨ ρ z ≠ 0 ∨ ρ y ≠ 0 := by
        simpa only [or_comm, or_left_comm, or_assoc] using hprim
      have h := residue_cube_of_primitive_two_unit_terms (a := 1) (b := (c : R))
        hπ hgen hr_pos hr isUnit_one b.isUnit hprim' (by
          simpa [hs₀, add_comm, add_left_comm, add_assoc] using heq)
      exact Or.inr (Or.inl ⟨hs₀, by simpa using h⟩)
    have hrs : r = s := by omega
    subst s
    have hπ0 : ρ π = 0 := uniformizer_residue_eq_zero hgen
    have hπr : (ρ π) ^ r = 0 := by rw [hπ0, zero_pow hr₀]
    have hx : ρ x = 0 := by
      apply (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
      simpa only [map_add, map_mul, map_pow, map_zero, hπr, zero_mul, add_zero] using
        congrArg ρ heq
    obtain ⟨x₀, hx₀⟩ := uniformizer_dvd_of_residue_eq_zero hgen hx
    have hsplit : π ^ 3 = π ^ r * π ^ (3 - r) := by
      rw [← pow_add, show r + (3 - r) = 3 by omega]
    have hfactor : π ^ r * (π ^ (3 - r) * x₀ ^ 3 +
        (b : R) * y ^ 3 + (c : R) * z ^ 3) = 0 := by
      calc
        _ = x ^ 3 + π ^ r * (b : R) * y ^ 3 + π ^ r * (c : R) * z ^ 3 := by
          simp only [hx₀, mul_pow, hsplit]
          ring
        _ = 0 := heq
    have hcancel := (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero r hπ)
    have hπrest : (ρ π) ^ (3 - r) = 0 := by rw [hπ0, zero_pow (by omega)]
    refine Or.inr (Or.inr ⟨rfl, residue_cube_of_binary
      ((residue_ne_zero_iff_isUnit _).mpr b.isUnit) (hprim.resolve_left (fun hn => hn hx)) ?_⟩)
    simpa only [map_add, map_mul, map_pow, map_zero, hπrest, zero_mul, zero_add] using
      congrArg ρ hcancel
  · rintro (⟨hr₀, t, ht⟩ | ⟨hs₀, t, ht⟩ | ⟨hrs, t, ht⟩)
    · obtain ⟨v, hv⟩ := lift_residue_cube_relation (1 : Rˣ) b hthree (t := t)
        (by simpa using ht)
      have hv' : v ^ 3 = (b : R) := by simpa using hv
      refine ⟨-v, 1, 0, Or.inr (Or.inl (by simp)), ?_⟩
      calc
        _ = -(v ^ 3) + (b : R) := by simp [hr₀] <;> ring
        _ = 0 := by rw [hv'] <;> ring
    · obtain ⟨v, hv⟩ := lift_residue_cube_relation (1 : Rˣ) c hthree (t := t)
        (by simpa using ht)
      have hv' : v ^ 3 = (c : R) := by simpa using hv
      refine ⟨-v, 0, 1, Or.inr (Or.inr (by simp)), ?_⟩
      calc
        _ = -(v ^ 3) + (c : R) := by simp [hs₀] <;> ring
        _ = 0 := by rw [hv'] <;> ring
    · obtain ⟨v, hv⟩ := lift_residue_cube_relation b c hthree ht
      refine ⟨0, -v, 1, Or.inr (Or.inr (by simp)), ?_⟩
      calc
        _ = π ^ r * (-((b : R) * v ^ 3) + (c : R)) := by simp [hrs] <;> ring
        _ = 0 := by rw [hv] <;> ring

end Henselian

end OEIS.A060748

#print axioms OEIS.A060748.tame_cubic_residue_condition
