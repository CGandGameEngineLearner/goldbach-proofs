import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
import Mathlib.Data.Nat.Factorization.Basic
noncomputable section
open scoped BigOperators
open Real NumberField Module
namespace DOT1.LegacyWallet
open Conjectures.Bsd.SeedPlace

lemma log_nat_factor (n : ℕ) (hn : n≠0) :
    Real.log (n:ℝ)=∑ q∈n.primeFactors, (n.factorization q:ℝ)*Real.log q := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  push_cast
  rw [Real.log_prod (fun q hq => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero))]
  exact Finset.sum_congr rfl (fun q hq => Real.log_pow _ _)

private lemma log_nat_nonneg (q : ℕ) : 0≤Real.log (q:ℝ) := by
  by_cases h : q=0
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

lemma log_factor_subset_le (n : ℕ) (hn : n≠0) (S : Finset ℕ) :
    ∑ q∈S, (n.factorization q:ℝ)*Real.log q ≤ Real.log n := by
  classical
  let U := S∪n.primeFactors
  have hnon (q : ℕ) : 0≤(n.factorization q:ℝ)*Real.log q :=
    mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg q)
  have hz (q : ℕ) (hq : q∉n.primeFactors) : (n.factorization q:ℝ)*Real.log q=0 := by
    have h : n.factorization q=0 := by
      by_contra he
      apply hq
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr he
    rw [h,Nat.cast_zero,zero_mul]
  calc
    _ ≤ ∑ q∈U, (n.factorization q:ℝ)*Real.log q := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun q hq hnot => hnon q)
    _ = ∑ q∈n.primeFactors, (n.factorization q:ℝ)*Real.log q := (Finset.sum_subset Finset.subset_union_right (fun q hq hnot => hz q hnot)).symm
    _ = _ := (log_nat_factor n hn).symm

theorem rd_factor_budget (A n : ℕ) (hA : A≠0) (hn : n≠0) (S : Finset ℕ)
    (hs : A.primeFactors⊆S)
    (hlocal : ∀ q∈A.primeFactors, ((A.factorization q:ℝ)*Real.log q)/(n:ℝ) ≤ Real.log q+(n.factorization q:ℝ)*Real.log q) :
    Real.log A/(n:ℝ)≤Real.log n+∑ q∈S, Real.log q := by
  rw [log_nat_factor A hA,Finset.sum_div]
  calc
    _ ≤ ∑ q∈A.primeFactors, (Real.log q+(n.factorization q:ℝ)*Real.log q) := Finset.sum_le_sum hlocal
    _ = (∑ q∈A.primeFactors, (n.factorization q:ℝ)*Real.log q)+(∑ q∈A.primeFactors,Real.log q) := by rw [Finset.sum_add_distrib,add_comm]
    _ ≤ _ := add_le_add (log_factor_subset_le n hn A.primeFactors)
      (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q hq hnot => log_nat_nonneg q))

lemma nat_log_norm (p : Nat.Primes) (N : ℕ) (hn:N≠0) :
    -Real.log ‖(N : Cp p)‖ = (N.factorization p.val:ℝ)*Real.log p.val := by
  rw [cp_norm_nat, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast,Nat.multiplicity_eq_factorization p.property,zpow_neg,zpow_natCast,
    Real.log_inv,Real.log_pow]
  ring
lemma int_norm_natAbs (p : Nat.Primes) (a : ℤ) : ‖(a:Cp p)‖=‖(a.natAbs:Cp p)‖ := by
  rcases Int.eq_nat_or_neg a with ⟨n,rfl|rfl⟩ <;> simp
end DOT1.LegacyWallet
