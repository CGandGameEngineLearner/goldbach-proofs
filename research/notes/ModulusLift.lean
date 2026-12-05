import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Lifting a Mangoldt progression from an odd modulus to four times the modulus

The endpoint and normalization are those of Cut1cc83cafa36016d286154ff7.
The proof of the bound for even terms adapts the divisor argument in
Cut566529e7a39697e4e1231e92 (goldbach-proofs, ed11bb4a, Apache-2.0).
-/

namespace BVModulusLift

open Finset

noncomputable section

def psi (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

/-- Precisely the square-divisor condition needed by the task, for every cutoff at least 2. -/
theorem four_mul_square_divisors {r : ℕ} (hr : Odd r) (hs : Squarefree r) :
    ¬ Squarefree (4*r) ∧ ∀ d : ℕ, d^2 ∣ 4*r → d ≤ 2 := by
  constructor
  · intro h
    exact (by decide : ¬ IsUnit (2 : ℕ)) (h 2 ⟨r, rfl⟩)
  · intro d hd
    have hdiv : d ∣ 4 :=
      hs.dvd_of_squarefree_of_mul_dvd_mul_left (by simpa [pow_two] using hd)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hdiv
    by_contra h
    have hd4 : d = 4 := by
      interval_cases d <;> first | rfl | omega
    subst d
    obtain ⟨k, hk⟩ := hr
    change 16 ∣ 4*r at hd
    omega

private theorem even_terms_le_log {X : ℕ} (hX : 1 ≤ X) (s : Finset ℕ)
    (hs : ∀ n ∈ s, Even n ∧ n ≤ X) :
    ∑ n ∈ s, ArithmeticFunction.vonMangoldt n ≤ Real.log X := by
  classical
  rw [← Finset.sum_filter_ne_zero]
  have hsub : s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      (2 ^ Nat.log 2 X).divisors := by
    intro n hn
    obtain ⟨hn, hv⟩ := mem_filter.mp hn
    obtain ⟨he, hle⟩ := hs n hn
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv)
    have hd := Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp he)
    have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    subst p
    exact Nat.mem_divisors.mpr
      ⟨pow_dvd_pow 2 (Nat.le_log_of_pow_le one_lt_two hle), by positivity⟩
  calc
    _ ≤ ∑ n ∈ (2 ^ Nat.log 2 X).divisors, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (2 ^ Nat.log 2 X : ℕ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log X := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0))

/-- Pointwise transfer of a worst-class bound. It applies also at r = 1 and X = 1. -/
theorem odd_modulus_of_four_mul {X r a : ℕ} (hX : 1 ≤ X) (hr : Odd r)
    (ha : a.Coprime r) {B : ℝ}
    (hB : ∀ b : ℕ, b.Coprime (4*r) → |psi X (4*r) b - (X:ℝ)/(4*r).totient| ≤ B) :
    |psi X r a - (X:ℝ)/r.totient| ≤ 2*B + Real.log X := by
  classical
  have h4 : Nat.Coprime 4 r := by
    change Nat.Coprime (2 * 2) r
    exact Nat.coprime_mul_iff_left.mpr ⟨hr.coprime_two_left, hr.coprime_two_left⟩
  let lift (i : ℕ) : ℕ := (Nat.chineseRemainder h4 i a).val
  have hclass (n i : ℕ) :
      n % (4*r) = lift i % (4*r) ↔ n % 4 = i % 4 ∧ n % r = a % r := by
    change n ≡ lift i [MOD 4*r] ↔ n ≡ i [MOD 4] ∧ n ≡ a [MOD r]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h4]
    obtain ⟨hleft, hright⟩ := (Nat.chineseRemainder h4 i a).property
    exact ⟨fun h => ⟨h.1.trans hleft, h.2.trans hright⟩,
      fun h => ⟨h.1.trans hleft.symm, h.2.trans hright.symm⟩⟩
  have hcop (i : ℕ) (hi : i.Coprime 4) : (lift i).Coprime (4*r) := by
    obtain ⟨hleft, hright⟩ := (Nat.chineseRemainder h4 i a).property
    exact Nat.coprime_mul_iff_right.mpr ⟨hleft.gcd_eq.trans hi, hright.gcd_eq.trans ha⟩
  let evens := (Icc 1 X).filter (fun n => n % r = a % r ∧ n % 2 = 0)
  let R := ∑ n ∈ evens, ArithmeticFunction.vonMangoldt n
  have hR : R ≤ Real.log X := by
    apply even_terms_le_log hX
    intro n hn
    obtain ⟨hI, _, he⟩ := mem_filter.mp hn
    exact ⟨Nat.even_iff.mpr he, (mem_Icc.mp hI).2⟩
  have hRpos : 0 ≤ R :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have split_sum : psi X r a = psi X (4*r) (lift 1) + psi X (4*r) (lift 3) + R := by
    unfold psi
    dsimp only [R, evens]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hclass n 1, hclass n 3]
    by_cases h : n % r = a % r
    · have hcases : n % 4 = 1 ∨ n % 4 = 3 ∨ (n % 4 ≠ 1 ∧ n % 4 ≠ 3 ∧ n % 2 = 0) := by omega
      rcases hcases with h1 | h3 | ⟨h1, h3, h2⟩
      · simp [h, h1, show n % 2 ≠ 0 by omega]
      · simp [h, h3, show n % 2 ≠ 0 by omega]
      · simp [h, h1, h3, h2]
    · simp [h]
  have hphi : (4*r).totient = 2*r.totient := by
    rw [Nat.totient_mul h4]
    rfl
  have main_eq : (X : ℝ)/r.totient = (X : ℝ)/(4*r).totient + (X : ℝ)/(4*r).totient := by
    rw [hphi]
    push_cast
    ring
  have e1 := hB (lift 1) (hcop 1 (by decide))
  have e3 := hB (lift 3) (hcop 3 (by decide))
  rw [split_sum, main_eq]
  rw [abs_le] at e1 e3 ⊢
  constructor <;> linarith

/-- A reduced class mod 2r is exactly the odd part of its reduction mod r. -/
theorem twice_odd_modulus {X r a : ℕ} (hX : 1 ≤ X) (hr : Odd r)
    (ha : a.Coprime (2*r)) :
    |psi X (2*r) a - (X:ℝ)/(2*r).totient| ≤
      |psi X r a - (X:ℝ)/r.totient| + Real.log X := by
  classical
  have haodd : Odd a := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp ha).1
  have hclass (n : ℕ) :
      n % (2*r) = a % (2*r) ↔ n % 2 = 1 ∧ n % r = a % r := by
    change n ≡ a [MOD 2*r] ↔ n % 2 = 1 ∧ n % r = a % r
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hr.coprime_two_left]
    change (n % 2 = a % 2 ∧ n % r = a % r) ↔ _
    rw [Nat.odd_iff.mp haodd]
  let evens := (Icc 1 X).filter (fun n => n % r = a % r ∧ n % 2 = 0)
  let R := ∑ n ∈ evens, ArithmeticFunction.vonMangoldt n
  have hR : R ≤ Real.log X := by
    apply even_terms_le_log hX
    intro n hn
    obtain ⟨hI, _, he⟩ := mem_filter.mp hn
    exact ⟨Nat.even_iff.mpr he, (mem_Icc.mp hI).2⟩
  have hRpos : 0 ≤ R :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hsum : psi X r a = psi X (2*r) a + R := by
    unfold psi
    dsimp only [R, evens]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hclass n]
    by_cases h : n % r = a % r
    · rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hn | hn <;> simp [h, hn]
    · simp [h]
  rw [Nat.totient_two_mul_of_odd hr]
  rw [show psi X (2*r) a - (X:ℝ)/r.totient = (psi X r a - (X:ℝ)/r.totient) - R by linarith]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hRpos]; linarith)


end

end BVModulusLift
