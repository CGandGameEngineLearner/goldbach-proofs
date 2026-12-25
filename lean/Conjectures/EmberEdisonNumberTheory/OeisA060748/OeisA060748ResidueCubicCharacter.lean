import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The finite residue-field cubic character in the tame Selmer rows. -/

namespace OEIS.A060748

/-- In a finite cyclic group of order divisible by three, the kernel of
raising to one third of the group order consists of the cubes. -/
theorem pow_card_div_three_eq_one_iff_cube {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (hcard : 3 ∣ Nat.card G) (a : G) :
    a ^ (Nat.card G / 3) = 1 ↔ ∃ t : G, t ^ 3 = a := by
  have hsplit : (Nat.card G / 3) * 3 = Nat.card G := Nat.div_mul_cancel hcard
  have hpos : 0 < Nat.card G / 3 := by
    have hcardpos : 0 < Nat.card G := Nat.card_pos
    omega
  constructor
  · intro ha
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have horder : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    change g ^ n = a at hn
    rw [← hn, ← pow_mul] at ha
    have hord : 3 * (Nat.card G / 3) = orderOf g := by
      rw [horder, mul_comm 3, hsplit]
    have hdvd : 3 * (Nat.card G / 3) ∣ n * (Nat.card G / 3) := by
      rw [hord]
      exact orderOf_dvd_of_pow_eq_one ha
    have hn3 : 3 ∣ n := Nat.dvd_of_mul_dvd_mul_right hpos hdvd
    obtain ⟨i, hi⟩ := hn3
    refine ⟨g ^ i, ?_⟩
    rw [← hn, ← pow_mul, hi, mul_comm i 3]
  · rintro ⟨t, rfl⟩
    rw [← pow_mul, mul_comm 3, hsplit]
    exact pow_card_eq_one'

section Field

variable {k : Type*} [Field k]

private noncomputable def residueCubicPower {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 3)
    (hcard : 3 ∣ Nat.card kˣ) : kˣ →* Subgroup.zpowers ζ :=
  (powMonoidHom (Nat.card kˣ / 3)).codRestrict _ fun a => by
    rw [hζ.zpowers_eq, mem_rootsOfUnity]
    change (a ^ (Nat.card kˣ / 3)) ^ 3 = 1
    rw [← pow_mul, Nat.div_mul_cancel hcard]
    exact pow_card_eq_one'

/-- Raise to `(|kˣ| / 3)` and read the exponent of the chosen primitive cube
root. This is the field operation used to compute both kinds of tame row. -/
noncomputable def residueCubicCharacter {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 3)
    (hcard : 3 ∣ Nat.card kˣ) : kˣ →* Multiplicative (ZMod 3) :=
  (AddEquiv.toMultiplicativeRight hζ.zmodEquivZPowers.symm).toMonoidHom.comp
    (residueCubicPower hζ hcard)

theorem residueCubicCharacter_eq_iff_power_eq {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 3)
    (hcard : 3 ∣ Nat.card kˣ) (a b : kˣ) :
    residueCubicCharacter hζ hcard a = residueCubicCharacter hζ hcard b ↔
      a ^ (Nat.card kˣ / 3) = b ^ (Nat.card kˣ / 3) := by
  let E := AddEquiv.toMultiplicativeRight hζ.zmodEquivZPowers.symm
  change E (residueCubicPower hζ hcard a) = E (residueCubicPower hζ hcard b) ↔ _
  exact E.injective.eq_iff.trans Subtype.ext_iff

theorem residueCubicCharacter_eq_iff_cube [Finite k] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 3)
    (hcard : 3 ∣ Nat.card kˣ) (a b : kˣ) :
    residueCubicCharacter hζ hcard a = residueCubicCharacter hζ hcard b ↔
      ∃ t : kˣ, a * t ^ 3 = b := by
  rw [residueCubicCharacter_eq_iff_power_eq]
  constructor
  · intro h
    have hpow : (b / a) ^ (Nat.card kˣ / 3) = 1 := by
      rw [div_pow, h, div_self']
    obtain ⟨t, ht⟩ := (pow_card_div_three_eq_one_iff_cube hcard _).mp hpow
    exact ⟨t, by rw [ht, mul_comm, div_mul_cancel]⟩
  · rintro ⟨t, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm 3, Nat.div_mul_cancel hcard, pow_card_eq_one', mul_one]

end Field

open IsLocalRing

section LocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [Finite (ResidueField R)]

/-- Apply the finite-field character to the reduction of a local unit. -/
noncomputable def tameResidueCubicCharacter {ζ : (ResidueField R)ˣ}
    (hζ : IsPrimitiveRoot ζ 3) (hcard : 3 ∣ Nat.card (ResidueField R)ˣ) :
    Rˣ →* Multiplicative (ZMod 3) :=
  (residueCubicCharacter hζ hcard).comp (Units.map (residue R).toMonoidHom)

/-- The character equality recognizes a cube ratio of residue units. -/
theorem tameResidueCubicCharacter_eq_iff_cube {ζ : (ResidueField R)ˣ}
    (hζ : IsPrimitiveRoot ζ 3) (hcard : 3 ∣ Nat.card (ResidueField R)ˣ) (a b : Rˣ) :
    tameResidueCubicCharacter hζ hcard a = tameResidueCubicCharacter hζ hcard b ↔
      ∃ t : ResidueField R, residue R (a : R) * t ^ 3 = residue R (b : R) := by
  rw [tameResidueCubicCharacter, MonoidHom.comp_apply, MonoidHom.comp_apply,
    residueCubicCharacter_eq_iff_cube]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(t : ResidueField R), congrArg Units.val ht⟩
  · rintro ⟨t, ht⟩
    have ht₀ : t ≠ 0 := by
      intro hz
      have hb := (residue_ne_zero_iff_isUnit (b : R)).mpr b.isUnit
      apply hb
      simpa [hz] using ht.symm
    exact ⟨Units.mk0 t ht₀, Units.ext ht⟩

end LocalRing

end OEIS.A060748

#print axioms OEIS.A060748.pow_card_div_three_eq_one_iff_cube
#print axioms OEIS.A060748.residueCubicCharacter_eq_iff_cube
#print axioms OEIS.A060748.tameResidueCubicCharacter_eq_iff_cube
