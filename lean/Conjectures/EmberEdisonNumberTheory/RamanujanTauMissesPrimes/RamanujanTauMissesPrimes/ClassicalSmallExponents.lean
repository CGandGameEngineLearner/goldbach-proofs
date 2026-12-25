import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalPrimePowers
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.solution

namespace RamanujanTauMissesPrimes

def classicalPrimePowerValues (exponent : ℕ) (X : ℝ) : Set ℕ :=
  {q | q.Prime ∧ (q : ℝ) ≤ X ∧ ∃ p : ℕ+, (p : ℕ).Prime ∧
    (tau ((p : ℕ) ^ exponent)).natAbs = q}

private theorem tau_square_formula {p : ℕ} (hp : p.Prime) :
    tau (p ^ 2) = tau p ^ 2 - (p : ℤ) ^ 11 := by
  simpa only [pow_two, show 2 - 1 = (1 : ℕ) by decide, show 2 - 2 = (0 : ℕ) by decide,
    pow_one, pow_zero, tau_one, mul_one] using (tau_prime_pow hp (m := 2) (by decide))

private theorem tau_fourth_identity {p : ℕ} (hp : p.Prime) :
    (2 * tau p ^ 2 - 3 * (p : ℤ) ^ 11) ^ 2 - 5 * (p : ℤ) ^ 22 = 4 * tau (p ^ 4) := by
  have h₃ : tau (p ^ 3) = tau p * tau (p ^ 2) - (p : ℤ) ^ 11 * tau p := by
    simpa only [show 3 - 1 = (2 : ℕ) by decide, show 3 - 2 = (1 : ℕ) by decide,
      pow_one] using (tau_prime_pow hp (m := 3) (by decide))
  rw [tau_prime_pow (m := 4) hp (by decide), show 4 - 1 = (3 : ℕ) by decide,
    show 4 - 2 = (2 : ℕ) by decide, h₃, tau_square_formula hp]
  ring

private theorem bounded_pnat_image {B : ℝ} (hB : 0 ≤ B) (f : ℕ+ → ℕ) :
    ((f '' {p : ℕ+ | (p : ℝ) ≤ B}).ncard : ℝ) ≤ B := by
  have hSub : {p : ℕ+ | (p : ℝ) ≤ B} ⊆ {p : ℕ+ | (p : ℕ) ≤ ⌊B⌋₊} :=
    fun _ hp => (Nat.le_floor_iff hB).mpr hp
  have hc := (Set.ncard_image_le (f := f) (pnat_bounded_finite B)).trans
    ((Set.ncard_le_ncard hSub (pnat_bounded_finite_nat _)).trans (pnat_bounded_ncard_le _))
  exact (by exact_mod_cast hc : ((f '' {p : ℕ+ | (p : ℝ) ≤ B}).ncard : ℝ) ≤ ⌊B⌋₊).trans
    (Nat.floor_le hB)

private theorem exponent_count_le {ι : Type} {e : ℕ} {X B : ℝ} {E : Set ι}
    (hB : 0 ≤ B) (hE : E.Finite) (value : ι → ℕ)
    (cover : ∀ p : ℕ+, (p : ℕ).Prime → (tau ((p : ℕ) ^ e)).natAbs.Prime →
      ((tau ((p : ℕ) ^ e)).natAbs : ℝ) ≤ X → B < (p : ℝ) →
      (tau ((p : ℕ) ^ e)).natAbs ∈ value '' E) :
    ((classicalPrimePowerValues e X).ncard : ℝ) ≤ B + E.ncard := by
  let f : ℕ+ → ℕ := fun p => (tau ((p : ℕ) ^ e)).natAbs
  let small := f '' {p : ℕ+ | (p : ℝ) ≤ B}
  have hSubset : classicalPrimePowerValues e X ⊆ small ∪ value '' E := by
    rintro _ ⟨hq, hqX, p, hp, rfl⟩
    by_cases h : (p : ℝ) ≤ B
    · exact Or.inl ⟨p, h, rfl⟩
    · exact Or.inr (cover p hp hq hqX (lt_of_not_ge h))
  have hs : small.Finite := (pnat_bounded_finite B).image f
  calc
    _ ≤ ((small ∪ value '' E).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hSubset (hs.union (hE.image value))
    _ ≤ (small.ncard : ℝ) + ((value '' E).ncard : ℝ) := by exact_mod_cast Set.ncard_union_le _ _
    _ ≤ B + E.ncard := add_le_add (bounded_pnat_image hB f) (by exact_mod_cast Set.ncard_image_le hE)

theorem classical_square_prime_value_count (X : ℝ) (hX : 0 ≤ X) (hE : (E2_set X).Finite) :
    ((classicalPrimePowerValues 2 X).ncard : ℝ) ≤ X ^ ((2 : ℝ) / 11) + E2 X := by
  refine exponent_count_le (Real.rpow_nonneg hX _) hE
    (fun t : ℕ+ × ℤ => (tau ((t.1 : ℕ) ^ 2)).natAbs) ?_
  intro p hp hq hqX hpX
  let n : ℕ := p
  have hDifference : (n : ℤ) ^ 11 - tau n ^ 2 = -tau (n ^ 2) := by
    rw [tau_square_formula (p := n) hp]
    ring
  have h : |(n : ℤ) ^ 11 - tau n ^ 2| = ((tau (n ^ 2)).natAbs : ℤ) := by
    rw [hDifference, abs_neg, Int.abs_eq_natAbs]
  refine ⟨(p, tau n), ⟨hpX, ?_, ?_⟩, rfl⟩
  · change 1 ≤ |(n : ℤ) ^ 11 - tau n ^ 2|
    rw [h]
    exact_mod_cast hq.one_le
  · have hBound : ((|(n : ℤ) ^ 11 - tau n ^ 2| : ℤ) : ℝ) ≤ X := by
      rw [h, Int.cast_natCast]
      exact hqX
    push_cast at hBound
    exact hBound

theorem classical_fourth_prime_value_count (X : ℝ) (hX : 0 ≤ X) (hE : (E4_set X).Finite) :
    ((classicalPrimePowerValues 4 X).ncard : ℝ) ≤ X ^ ((1 : ℝ) / 11) + E4 X := by
  refine exponent_count_le (Real.rpow_nonneg hX _) hE
    (fun t : ℕ+ × ℤ => (tau ((t.1 : ℕ) ^ 4)).natAbs) ?_
  intro p hp hq hqX hpX
  let n : ℕ := p
  let b := 2 * tau n ^ 2 - 3 * (n : ℤ) ^ 11
  have h : |b ^ 2 - 5 * (n : ℤ) ^ 22| = ((4 * (tau (n ^ 4)).natAbs : ℕ) : ℤ) := by
    change |(2 * tau n ^ 2 - 3 * (n : ℤ) ^ 11) ^ 2 - 5 * (n : ℤ) ^ 22| = _
    rw [tau_fourth_identity (p := n) hp, Int.abs_eq_natAbs, Int.natAbs_mul,
      show (4 : ℤ).natAbs = 4 by decide]
  refine ⟨(p, b), ⟨hpX, ?_, ?_⟩, rfl⟩
  · change 1 ≤ |b ^ 2 - 5 * (n : ℤ) ^ 22|
    rw [h]
    have := hq.one_le
    exact_mod_cast (show 1 ≤ 4 * (tau ((p : ℕ) ^ 4)).natAbs by omega)
  · have hBound : ((|b ^ 2 - 5 * (n : ℤ) ^ 22| : ℤ) : ℝ) ≤ 4 * X := by
      rw [h, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hqX (by norm_num)
    push_cast at hBound
    exact hBound

end RamanujanTauMissesPrimes

#print axioms RamanujanTauMissesPrimes.classical_square_prime_value_count
#print axioms RamanujanTauMissesPrimes.classical_fourth_prime_value_count
