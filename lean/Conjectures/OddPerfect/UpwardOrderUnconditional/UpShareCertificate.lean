import Conjectures.OddPerfect.UpwardOrderUnconditional.ClosureCertificate
import Conjectures.OddPerfect.UpwardOrderUnconditional.UpShareRoots
namespace UpwardOrder.Family385
open Finset
open scoped Classical
noncomputable section

def fiveRows : List ℕ := [19,5419,331,292969,163]
def forcedRest : List ℕ := [19,31,61,67,127,139,163,313]
def forcedMass : ℕ := 3^5 * 7^2 * forcedRest.prod

theorem forced_mass_abundant : 2 * forcedMass < LocalBalance.sigma forcedMass := by
  have hb := LocalBalance.compatible_bound forcedRest (by decide +kernel)
  have h3 : LocalBalance.sigma (3^5) = 364 := by
    rw [LocalBalance.sigma,Nat.sum_divisors_prime_pow Nat.prime_three]
    decide
  have h7 : LocalBalance.sigma (7^2) = 57 := by
    rw [LocalBalance.sigma,Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
    decide
  rw [forcedMass, LocalBalance.sigma_mul (by decide +kernel :
    (3^5*7^2 : ℕ).Coprime forcedRest.prod),
    LocalBalance.sigma_mul (by decide : (3^5 : ℕ).Coprime (7^2)),h3,h7]
  exact lt_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_left (364*57) hb)

theorem forced_mass_dvd : forcedMass ∣ ∏ p ∈ fiveRows.toFinset, ∑ i ∈ range 3, p^i := by
  rw [List.prod_toFinset (fun p => ∑ i ∈ range 3, p^i) (show fiveRows.Nodup by decide)]
  simp only [sum_range_succ,sum_range_zero]
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

theorem five_rows_impossible {n : ℕ} (hn : n.Perfect)
    (hs : ∀ p ∈ fiveRows, p ∈ n.primeFactors ∧ 3 ∣ n.factorization p + 1) : False := by
  have ho : Odd forcedMass := Nat.odd_iff.mpr (by decide +kernel)
  have h := LocalBalance.row_cut hn ho fiveRows.toFinset (fun _ => 3)
    (fun p hp => hs p (List.mem_toFinset.mp hp)) forced_mass_dvd
  exact forced_mass_abundant.not_ge h

#print axioms forced_mass_abundant
#print axioms forced_mass_dvd
#print axioms five_rows_impossible
end
end UpwardOrder.Family385
