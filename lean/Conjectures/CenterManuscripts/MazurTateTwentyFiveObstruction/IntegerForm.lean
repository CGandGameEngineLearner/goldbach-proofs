import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuinticForm

namespace M25.Cyclo

theorem int_power {m : ℤ} (hm : 0 < m) {k : ℕ}
    (hv : ∀ (p : ℕ) [Fact p.Prime], k ∣ padicValInt p m) :
    ∃ t : ℤ, m = t ^ k := by
  let n := m.natAbs
  let f := fun p => p ^ (n.factorization p / k)
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm.ne'
  have h : n = (∏ p ∈ n.primeFactors, f p) ^ k := by
    rw [← Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization hn).trans ?_
    apply Finset.prod_congr rfl
    intro p hp
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hd : k ∣ n.factorization p := by
      rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
      exact hv p
    rw [show f p = p ^ (n.factorization p / k) from rfl, ← pow_mul, Nat.div_mul_cancel hd]
  refine ⟨((∏ p ∈ n.primeFactors, f p : ℕ) : ℤ),?_⟩
  rw [← Int.natCast_pow, ← h]
  exact (Int.natAbs_of_nonneg hm.le).symm

theorem form_pos {x y : ℤ} (hx : x ≠ 0) : 0 < form x y := by
  have h : 2 * form x y = x^4+y^4+(x*(x-y))^2+(y*(x-y))^2 := by unfold form;ring
  have hp : 0 < x^4+y^4+(x*(x-y))^2+(y*(x-y))^2 := by positivity
  omega

theorem fifth_root {m : ℤ} (hm : 0 < m) (h5 : ¬5 ∣ m)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p m) :
    ∃ t : ℤ, m = t^5 := by
  apply int_power hm
  intro p hp
  by_cases h : p = 5
  · subst p
    rw [padicValInt.eq_zero_of_not_dvd (by simpa using h5)]
    exact dvd_zero _
  exact hv p h

theorem val_of_div {x y : ℤ} (hx : 0 < x) (h : x = 5*y)
    (hv : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p x) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → 5 ∣ padicValInt p y := by
  intro p hp hn
  have h5 : ¬(p : ℤ) ∣ 5 := by
    have hh : ¬ p ∣ 5 := fun hd => hn ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd
      |>.resolve_left hp.out.ne_one)
    exact_mod_cast hh
  have h1 := hv p hn
  rwa [h,padicValInt.mul (by norm_num) (by omega),padicValInt.eq_zero_of_not_dvd h5,zero_add] at h1

end M25.Cyclo
