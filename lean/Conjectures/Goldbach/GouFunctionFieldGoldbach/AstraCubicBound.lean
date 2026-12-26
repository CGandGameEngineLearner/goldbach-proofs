import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCubicBound
section
section
namespace AstraK2


theorem coverBudget {L r s e d : ℕ} (hL : L ≤ d) (hr : r ≤ 2*d)
    (he : e ≤ d) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (1 + 6 * 5^(L + 2*(2*r-s+e))) * 2 ≤ (10:ℕ)^(8*d) := by
  let H := L + 2*(2*r-s+e)
  have hp : 1 ≤ (5:ℕ)^H := Nat.one_le_pow _ _ (by decide)
  calc
    (1 + 6 * 5^H)*2 ≤ 5^(H+2) := by rw [pow_add (5:ℕ) H 2]; norm_num; omega
    _ ≤ 5^(11*d) := Nat.pow_le_pow_right (by decide) (by dsimp [H]; omega)
    _ ≤ 10^(8*d) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _

theorem sum_bound {ι : Type*} {S : Finset ι} {b u : ι → ℕ} {B : ℕ}
    (hb : ∀ i ∈ S, 2 ^ b i ≤ (u i)^2)
    (hu : ∏ i ∈ S, u i ≤ 2^B) :
    ∑ i ∈ S, b i ≤ B*2 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  apply (Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) hb).trans
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left hu _

theorem cubic_reduction {ι : Type*} {S : Finset ι} {b u v t : ι → ℕ} {H : ℕ}
    (hb : ∀ i ∈ S, 2 ^ b i ≤ (u i)^2)
    (hu : ∀ i ∈ S, u i ≤ v i * t i)
    (hv : ∏ i ∈ S, v i ≤ 2)
    (ht : ∏ i ∈ S, t i ≤ 2^(6*5^H)) :
    ∑ i ∈ S, b i ≤ (1+6*5^H)*2 := by
  apply sum_bound hb
  rw [pow_add,pow_one]
  apply (Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) hu).trans
  rw [Finset.prod_mul_distrib]
  exact Nat.mul_le_mul hv ht


end AstraK2

end
end
