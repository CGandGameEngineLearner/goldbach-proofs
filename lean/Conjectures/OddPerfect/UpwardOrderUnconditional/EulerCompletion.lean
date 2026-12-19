import Mathlib

/-!
An obstruction to using only the valuations on the square part.
This lemma constructs NON-perfect numbers. It is not a refutation of any
statement with a perfect-number hypothesis. The input m need not be a square.
-/
namespace LocalBalance
open Finset

def sigma (n : ℕ) := n.divisors.sum id

theorem sigma_mul_prime {m e : ℕ} (hc : m.Coprime e) (he : e.Prime) :
    sigma (m*e) = sigma m * (e+1) := by
  have hs (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n :=
    (ArithmeticFunction.sigma_one_apply n).symm
  have hv : sigma e = e+1 := by
    unfold sigma
    rw [← pow_one e, Nat.sum_divisors_prime_pow he]
    simp [Finset.sum_range_succ, add_comm]
  rw [hs, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    ← hs, ← hs, hv]

/-- Adjoin a special prime while avoiding a prescribed odd product W,
both in the integer and in its divisor sum. This is a negative control:
the one valuation deliberately left unmatched is that at the new prime. -/
theorem complete_avoiding {m B U W : ℕ} (hm : 0 < m) (hB : B % 6 = 1)
    (hpos : 0 < sigma m) (hbalance : B * sigma m = m * U)
    (hc : U.Coprime (6*m)) (ha : (2*B-1).Coprime (12*m*B)) (L : ℕ)
    (hw : 0 < W) (hmodW : (12*m*B).Coprime W) (hW : (m*sigma m).Coprime W) :
    ∃ e C : ℕ, L < e ∧ m < e ∧ e.Prime ∧ e % 12 = 1 ∧
      sigma (m*e) = 2*m*C ∧ C.Coprime (6*m*e) ∧
      ¬ e ∣ sigma (m*e) ∧ ¬ (m*e).Perfect ∧ (m*e*sigma (m*e)).Coprime W := by
  have hb : 0 < B := by omega
  obtain ⟨z,hza,hzw⟩ := Nat.chineseRemainder hmodW (2*B-1) 1
  have hz : z.Coprime (12*m*B*W) := by
    apply Nat.Coprime.mul_right
    · exact hza.gcd_eq.trans ha.gcd_eq_one
    · exact hzw.gcd_eq.trans (Nat.coprime_one_left _).gcd_eq_one
  obtain ⟨e,he,hep,hz'⟩ := Nat.forall_exists_prime_gt_and_modEq
    (L + m + sigma m + 2*B) (by positivity) hz
  have hmod := (hz'.of_dvd (dvd_mul_right (12*m*B) W)).trans hza
  have hew := (hz'.of_dvd (dvd_mul_left W (12*m*B))).trans hzw
  have hec : e.Coprime W := hew.gcd_eq.trans (Nat.coprime_one_left _).gcd_eq_one
  have hec' : (e+1).Coprime W := by
    have hd : 2 ∣ 12*m*B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    exact (hew.add_right 1).gcd_eq.trans (hmodW.coprime_dvd_left hd).gcd_eq_one
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : 2*B-1 ≤ e)).mp hmod.symm
  have heq : e+1 = 2*B + 12*(m*B*k) := by
    rw [show 12*(m*B*k) = 12*m*B*k by ring]
    omega
  have hcop : m.Coprime e := (hep.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
  have hse := sigma_mul_prime hcop hep
  have hne : ¬ e ∣ sigma (m*e) := by
    rw [hse]
    apply hep.not_dvd_mul (Nat.not_dvd_of_pos_of_lt hpos (by omega))
    rw [Nat.dvd_add_right (dvd_refl e)]
    exact hep.not_dvd_one
  let C := U * (1+6*m*k)
  have hc' : C.Coprime (6*m) :=
    hc.mul_left ((Nat.coprime_add_mul_left_left 1 (6*m) k).mpr (Nat.coprime_one_left _))
  have heq' : sigma (m*e) = 2*m*C := by
    rw [hse,heq]
    calc
      _ = 2 * (B * sigma m) * (1+6*m*k) := by ring
      _ = _ := by rw [hbalance]; unfold C; ring
  have hce : C.Coprime e := by
    apply Nat.Coprime.symm
    apply hep.coprime_iff_not_dvd.mpr
    intro hd
    exact hne (heq' ▸ dvd_mul_of_dvd_right hd (2*m))
  have havoid : (m*e*sigma (m*e)).Coprime W := by
    rw [hse]
    exact (hW.coprime_mul_right.mul_left hec).mul_left (hW.coprime_mul_left.mul_left hec')
  refine ⟨e,C,by omega,by omega,hep,by omega,heq',hc'.mul_right hce,hne,?_,havoid⟩
  intro hperf
  have hs : sigma (m*e) = 2*(m*e) :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  apply hne
  rw [hs]
  exact dvd_mul_of_dvd_right (dvd_mul_left e m) _

/-- Choose an arbitrarily large special prime e congruent to 1 modulo 12.
The old prime factors have exactly their required valuations, 2 has valuation
one when m is odd, and e itself is missing from sigma (m*e). -/
theorem complete_old_support {m B U : ℕ} (hm : 0 < m) (hB : B % 6 = 1)
    (hpos : 0 < sigma m) (hbalance : B * sigma m = m * U)
    (hc : U.Coprime (6*m)) (ha : (2*B-1).Coprime (12*m*B)) (L : ℕ) :
    ∃ e C : ℕ, L < e ∧ m < e ∧ e.Prime ∧ e % 12 = 1 ∧
      sigma (m*e) = 2*m*C ∧ C.Coprime (6*m*e) ∧
      ¬ e ∣ sigma (m*e) ∧ ¬ (m*e).Perfect := by
  obtain ⟨e,C,hL,hm',hp,h12,hs,hc',hne,hnot,_⟩ :=
    complete_avoiding hm hB hpos hbalance hc ha L (by decide : 0 < 1)
      (Nat.coprime_one_right _) (Nat.coprime_one_right _)
  exact ⟨e,C,hL,hm',hp,h12,hs,hc',hne,hnot⟩

end LocalBalance

#print axioms LocalBalance.complete_avoiding
#print axioms LocalBalance.complete_old_support
