import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed

open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace EG05

lemma eventually_poly_le (Q : ℕ) : ∀ᶠ e : ℕ in atTop, (e+1)^Q ≤ 2^e := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt Q
    (by norm_num : (1:ℝ)<2)).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨N,hN⟩ := h.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N] with e he
  have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(e+1))).mp (hN (e+1) (by omega))
  rw [pow_succ] at hh
  exact_mod_cast (show (↑(e+1:ℕ):ℝ)^Q ≤ 2^e by linarith)

lemma prime_tau (Q : ℕ) : ∃ D : ℕ, 1 ≤ D ∧ ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    (e+1)^Q ≤ (if p < 2^Q then D else 1)*p^e := by
  obtain ⟨N,hN⟩ := (eventually_poly_le Q).exists_forall_of_atTop
  refine ⟨(N+1)^Q,one_le_pow₀ (by omega),?_⟩
  intro p hp e
  split_ifs with hl
  · by_cases h : N ≤ e
    · exact (hN e h).trans ((Nat.pow_le_pow_left hp.two_le e).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
    · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ N+1) _).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  · rw [one_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=e)) Q).trans
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt hl) _

lemma tau_budget (Q : ℕ) : ∃ D : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^Q ≤ D*n := by
  obtain ⟨D,hD,h⟩ := prime_tau Q
  refine ⟨D^(2^Q),?_⟩
  intro n hn
  rw [Nat.card_divisors hn.ne',←prod_pow]
  apply le_trans (prod_le_prod' (fun p hp => h p (Nat.prime_of_mem_primeFactors hp)
    (n.factorization p)))
  rw [prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization hn.ne',←prod_filter,prod_const]
  have hh : n.primeFactors.filter (fun p => p < 2^Q) ⊆ range (2^Q) :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right hD ((card_le_card hh).trans_eq (card_range _))

lemma tau_eventual (Q : ℕ) (hq : 0 < Q) :
    ∀ᶠ Y : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y^Q → n.divisors.card ≤ Y^2 := by
  obtain ⟨D,hD⟩ := tau_budget Q
  filter_upwards [eventually_ge_atTop D] with Y hy
  intro n hn h
  have h₀ := (hD n hn).trans (Nat.mul_le_mul (hy.trans (Nat.le_pow hq)) h)
  rw [←sq,←pow_mul,mul_comm,pow_mul] at h₀
  exact (Nat.pow_le_pow_iff_left hq.ne').mp h₀

end EG05
end
