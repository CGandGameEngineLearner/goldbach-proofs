import Conjectures.TriangleLogSaving.Gv06.Base

-- Euler identity adapted from our GW09 Tot, powerset expansion after our GW09 Price
-- and kamyururi's Gu01.
open Finset Real
open scoped Classical
noncomputable section
namespace PairG
private def facT (p : ℕ) : ℝ := 1 + ((p : ℝ) - 1)⁻¹

private theorem eulerT (n : ℕ) (hn : 1 ≤ n) :
    adj n = ∏ p ∈ n.primeFactors, facT p := by
  have h : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 1 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) :=
    prod_pos fun p hp => sub_pos.mpr (hpos p hp)
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  rw [show (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) from prod_congr rfl fun p hp => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]] at he
  unfold adj
  rw [div_eq_iff h.ne', ← mul_left_inj' hprod.ne', mul_right_comm _ _ (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)),
    ← he, mul_comm (n.totient : ℝ), ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hh := sub_pos.mpr (hpos p hp)
  unfold facT
  field_simp
  ring

private def wt (i : ℕ) := ((i:ℝ)-1)⁻¹

private lemma wtPos (i : ℕ) (h : 2 ≤ i) : 0 ≤ wt i := by
  have hi : (2:ℝ) ≤ i := by exact_mod_cast h
  exact inv_nonneg.mpr (by linarith)

private lemma budget (N : ℕ) : (∏ i ∈ Icc 2 N, (1 + wt i / i)) ≤ 4 := by
  have hs (n : ℕ) (hn : 1 ≤ n) :
      (∑ i ∈ Icc 2 n, wt i / i) = 1 - (n:ℝ)⁻¹ := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [show Icc 2 1 = ∅ by decide]
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega), ih, wt, Nat.cast_succ, add_sub_cancel_right]
      have h : 0 < (n:ℝ) := by exact_mod_cast hn
      field_simp
      ring
  by_cases hn : 1 ≤ N
  · refine (Real.prod_one_add_le_exp_sum (Icc 2 N) (f := fun i => wt i / i)
      (fun i => by
        by_cases hi : 2 ≤ i
        · exact div_nonneg (wtPos i hi) (by positivity)
        · have : i ≤ 1 := by omega
          interval_cases i <;> norm_num [wt])).trans ?_
    rw [hs N hn]
    exact (exp_le_exp.mpr (sub_le_self _ (by positivity))).trans
      (by linarith [Real.exp_one_lt_d9])
  · have : N = 0 := by omega
    norm_num [this]

private lemma multBound (N d : ℕ) (hd : 0 < d) :
    (((Icc 1 N).filter (fun n => d ∣ n)).card : ℝ) ≤ N / (d:ℝ) := by
  have h : ((Icc 1 N).filter (fun n => d ∣ n)).card ≤ (Icc 1 (N/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdiv) hd, Nat.div_le_div_right hu⟩
    · intro x hx y hy h
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self N d)

theorem totalAdj (N : ℕ) : ∑ n ∈ Icc 1 N, adj n ≤ 4*(N:ℝ) := by
  let S := Icc 2 N
  let D (t : Finset ℕ) := ∏ i ∈ t, i
  let W (t : Finset ℕ) := ∏ i ∈ t, wt i
  have hw (t : Finset ℕ) (ht : t ∈ S.powerset) : 0 ≤ W t :=
    prod_nonneg fun i hi => wtPos i (mem_Icc.mp (mem_powerset.mp ht hi)).1
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ t ∈ S.powerset, if D t ∣ n then W t else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      rw [eulerT n hl]
      change (∏ i ∈ n.primeFactors, (1 + wt i)) ≤ _
      rw [prod_one_add, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        have hs := mem_powerset.mp ht
        refine mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => ?_),
          dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) hs) (Nat.prod_primeFactors_dvd n)⟩
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (hs hi)).two_le,
          (Nat.le_of_dvd hl (Nat.dvd_of_mem_primeFactors (hs hi))).trans hu⟩
      · exact fun t ht _ => hw t (mem_filter.mp ht).1
    _ ≤ (∏ i ∈ S, (1 + wt i / i)) * (N:ℝ) := by
      rw [sum_comm, prod_one_add, sum_mul]
      refine sum_le_sum fun t ht => ?_
      have hd : 0 < D t := prod_pos fun i hi =>
        lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (mem_powerset.mp ht hi)).1
      rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib, ← Nat.cast_prod]
      refine (mul_le_mul_of_nonneg_right (multBound N (D t) hd) (hw t ht)).trans ?_
      change (N:ℝ) / D t * W t ≤ W t / D t * N
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget N) (by positivity)

end PairG
