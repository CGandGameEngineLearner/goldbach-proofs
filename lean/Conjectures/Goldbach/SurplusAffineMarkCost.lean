import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private theorem mark_cost_sum (N : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log p) ≤ (N : ℝ) * Real.log N := by
  calc
    _ = ∑ p ∈ S, ∑ n ∈ Finset.Ioc 0 N, if p ∣ n then Real.log p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ n ∈ Finset.Ioc 0 N, ∑ p ∈ S, if p ∣ n then Real.log p else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hn
      rw [← Finset.sum_filter]
      calc
        _ = ∑ p ∈ S.filter (fun p => p ∣ n), ArithmeticFunction.vonMangoldt p := by
          apply Finset.sum_congr rfl
          intro p h
          exact (ArithmeticFunction.vonMangoldt_apply_prime (hp p (Finset.mem_filter.mp h).1)).symm
        _ ≤ ∑ p ∈ Nat.divisors n, ArithmeticFunction.vonMangoldt p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p h
            exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2, ha.ne'⟩
          · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log n := ArithmeticFunction.vonMangoldt_sum
        _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb)
    _ = _ := by simp

private theorem mark_cost_count {N r : ℕ} (hp : Nat.Prime r) (hr : r ≤ N) :
    (N : ℝ) ≤ 4 * (Nat.totient r : ℝ) * ((N / r : ℕ) : ℝ) := by
  have ha := Nat.mod_add_div N r
  have hb := Nat.mod_lt N hp.pos
  have hc := Nat.mul_le_mul_left r (Nat.div_pos hr hp.pos)
  have hd : r ≤ 2 * r.totient := by
    rw [Nat.totient_prime hp]
    have := hp.two_le
    omega
  have he := Nat.mul_le_mul_right (N/r) hd
  have hn : N ≤ 4 * r.totient * (N / r) := by
    rw [show 4 * r.totient * (N / r) = 2 * (2 * r.totient * (N / r)) by ring]
    omega
  exact_mod_cast hn

theorem Conjectures.Goldbach.SurplusAffineMarkCost : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    (∑ r ∈ (Finset.Icc 1 N).filter (fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c),
      h r / (Nat.totient r:ℝ)) ≤ K₀) := by
  classical
  intro δ hδ _
  refine ⟨24, by norm_num, 2, ?_⟩
  intro N hN _
  dsimp only
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := Real.log_pos hN1
  let S := (Finset.Icc 1 N).filter (fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^(1/2 - δ))
  apply le_of_mul_le_mul_right _ (mul_pos hN0 hL)
  rw [Finset.sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mark_cost_sum N S (fun _ h => (Finset.mem_filter.mp h).2.1)) (by norm_num : (0:ℝ) ≤ 24))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨hI,hp,hcube,ht⟩ := Finset.mem_filter.mp hr
  have hr0 : (0:ℝ) < r := by exact_mod_cast hp.pos
  have ht0 : (0:ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hu := Real.log_le_log hr0 ht
  rw [Real.log_rpow hN0] at hu
  have hu' : Real.log r / Real.log N ≤ 1/2 := by
    apply (div_le_iff₀ hL).mpr
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  have hh : 1 / (1 - Real.log r / Real.log N) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - Real.log r / Real.log N)).mpr
    linarith
  have hc : Real.log N ≤ 3 * Real.log r := by
    have hs := Real.log_le_log hN0 (show (N:ℝ) ≤ (r:ℝ)^3 by exact_mod_cast hcube.le)
    rw [Real.log_pow] at hs
    norm_num at hs
    exact hs
  have hn := mark_cost_count hp (Finset.mem_Icc.mp hI).2
  rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
  calc
    _ ≤ 2 * ((4 * (r.totient:ℝ) * ((N / r : ℕ) : ℝ)) * (3 * Real.log r)) := by
      apply mul_le_mul hh _ (mul_pos hN0 hL).le (by norm_num)
      exact mul_le_mul hn hc hL.le (by positivity)
    _ = _ := by ring
