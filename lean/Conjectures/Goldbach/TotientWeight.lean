/-
Totient weight: `Σ_{q ≤ Q} q / φ(q)² ≪ (log Q)⁴`.

Route:
1. `q / φ(q) ≤ τ(q)`, equivalently `q ≤ φ(q)·τ(q)`. Euler's product formula
   gives `φ(q) = q ∏_{p|q}(1 - 1/p)`; each prime factor contributes `p/(p-1) ≤ 2`,
   and the divisor count `τ(q) = ∏_{p|q}(a_p+1) ≥ 2^{ω(q)}`.
2. `q / φ(q)² ≤ τ(q)² / q`.
3. Dyadic blocks `[2^k, 2^{k+1})`: the divisor second moment bound
   `sum_tau_sq_le` (`Σ_{n≤x} τ(n)² ≤ 100 x (log x)³`) gives each block at most
   `200 (log 2)³ (k+1)³`; summing `k ≤ log₂ Q` yields `O((log Q)⁴)`.

Constants are deliberately loose; only the growth order matters.
-/

import Mathlib
import Conjectures.Goldbach.DivisorMoment

namespace Conjectures.Goldbach.TotientWeight

open Finset

/-! ## Step 1: `n ≤ φ(n)·τ(n)` -/

/-- `n ≤ φ(n)·τ(n)`, hence `n/φ(n) ≤ τ(n)`. -/
lemma totient_mul_divisor_count_le (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ≤ (Nat.totient n : ℝ) * ((Nat.divisors n).card : ℝ) := by
  set P : Finset ℕ := n.primeFactors with hP
  set prod : ℕ := ∏ p ∈ P, (p - 1) with hprod
  have hprod_pos : 0 < prod := by
    unfold prod
    exact prod_pos fun p hp =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hcard : (Nat.divisors n).card = ∏ p ∈ P, (n.factorization p + 1) :=
    Nat.card_divisors hn.ne'
  have hbound : ∏ p ∈ P, p ≤ (Nat.divisors n).card * prod := by
    calc
      (∏ p ∈ P, p)
        ≤ ∏ p ∈ P, ((n.factorization p + 1) * (p - 1)) := by
          refine prod_le_prod fun p hp => ?_
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
          have hexp : 0 < n.factorization p := by
            have hmem : p ∈ n.factorization.support := by
              rwa [Nat.support_factorization]
            have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
            omega
          calc p ≤ 2 * (p - 1) := by omega
               _ ≤ (n.factorization p + 1) * (p - 1) :=
                 Nat.mul_le_mul_right _ (by omega)
      _ = (∏ p ∈ P, (n.factorization p + 1)) * prod := by
        rw [prod_mul_distrib]
      _ = (Nat.divisors n).card * prod := by rw [hcard]
  have hmul : n * prod = Nat.totient n * ∏ p ∈ P, p :=
    (Nat.totient_mul_prod_primeFactors n).symm
  have h : n * prod ≤ (Nat.totient n * (Nat.divisors n).card) * prod := by
    rw [hmul, mul_assoc]
    exact Nat.mul_le_mul_left _ hbound
  have hcancel : n ≤ Nat.totient n * (Nat.divisors n).card :=
    Nat.le_of_mul_le_mul_right h hprod_pos
  exact_mod_cast hcancel

/-- `n / φ(n) ≤ τ(n)`. -/
lemma totient_ratio_le_tau (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ ((Nat.divisors n).card : ℝ) := by
  have hphi : (0 : ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr hn
  have h : (n : ℝ) ≤ (Nat.totient n : ℝ) * ((Nat.divisors n).card : ℝ) :=
    totient_mul_divisor_count_le n hn
  exact (div_le_iff₀ hphi).mpr (by simpa [mul_comm] using h)

/-- `n / φ(n)² ≤ τ(n)² / n`. -/
lemma totient_weight_le_tau_sq_div (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) ^ 2
      ≤ ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hphi : (0 : ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr hn
  have h : (n : ℝ) / (Nat.totient n : ℝ) ≤ ((Nat.divisors n).card : ℝ) :=
    totient_ratio_le_tau n hn
  have h2 : ((n : ℝ) / (Nat.totient n : ℝ)) * ((n : ℝ) / (Nat.totient n : ℝ))
      ≤ ((Nat.divisors n).card : ℝ) * ((Nat.divisors n).card : ℝ) :=
    mul_self_le_mul_self (by positivity) h
  have h2 : ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2
      ≤ ((Nat.divisors n).card : ℝ) ^ 2 := by
    simpa [pow_two] using h2
  calc
    (n : ℝ) / (Nat.totient n : ℝ) ^ 2
      = ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 / (n : ℝ) := by
        field_simp [hnpos.ne', hphi.ne']
    _ ≤ ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right h2 (by positivity)

/-! ## Dyadic partition of `Ico 1 (2^J)` into blocks `Ico (2^k) (2^(k+1))` -/

private lemma dyadic_partition_sum (J : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ Ico 1 (2^J), f q
      = ∑ k ∈ range J, ∑ q ∈ Ico (2^k) (2^(k+1)), f q := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hdisj : Disjoint (Ico 1 (2^J)) (Ico (2^J) (2^(J+1))) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have ⟨_, h1⟩ := mem_Ico.mp hq1
      have ⟨h2, _⟩ := mem_Ico.mp hq2
      omega
    have hunion :
        Ico 1 (2^(J+1)) = Ico 1 (2^J) ∪ Ico (2^J) (2^(J+1)) := by
      ext q
      simp only [mem_Ico, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : q < 2^J
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨by omega, by omega⟩
    rw [hunion, sum_union hdisj, ih, sum_range_succ]

/-! ## Block estimate for `τ(q)²/q` -/

private lemma tau_sq_first_block :
    ∑ q ∈ Ico 1 2, ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ) = 1 := by
  have hset : Ico (1 : ℕ) 2 = {1} := by
    ext q
    simp only [mem_Ico, mem_singleton]
    omega
  rw [hset]
  simp [Nat.divisors_one]

private lemma tau_sq_block_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ q ∈ Ico (2^k) (2^(k+1)),
        ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ)
      ≤ 200 * (Real.log 2) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
  set B : Finset ℕ := Ico (2^k) (2^(k+1)) with hB
  set x : ℕ := 2^(k+1) with hx
  have hx3 : 3 ≤ x := by
    rw [hx]
    have h : 2^2 ≤ 2^(k+1) := by gcongr; omega
    omega
  have hBsub : B ⊆ Icc 1 x := by
    intro q hq
    have ⟨h1, h2⟩ := mem_Ico.mp hq
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hrec : ∀ q ∈ B, (1 : ℝ) / (q : ℝ) ≤ 1 / ((2^k : ℝ)) := by
    intro q hq
    have h1 : (2^k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_Ico.mp hq).1
    exact one_div_le_one_div_of_le (by positivity) h1
  calc
    ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ)
      = ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 * (1 / (q : ℝ)) := by
        apply sum_congr rfl
        intro q _
        ring
    _ ≤ (1 / ((2^k : ℝ))) * ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 := by
        have h2kpos : 0 ≤ (2^k : ℝ) := by positivity
        have hterm : ∀ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 * (1 / (q : ℝ))
            ≤ ((Nat.divisors q).card : ℝ) ^ 2 * (1 / ((2^k : ℝ))) := by
          intro q hq
          exact mul_le_mul_of_nonneg_left (hrec q hq) (by positivity)
        have hsum : ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 * (1 / (q : ℝ))
            ≤ ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 * (1 / ((2^k : ℝ))) :=
          sum_le_sum hterm
        have hsum2 : ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 * (1 / ((2^k : ℝ)))
            = (1 / ((2^k : ℝ))) * ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro q _
          ring
        rwa [hsum2] at hsum
    _ ≤ (1 / ((2^k : ℝ))) * ∑ q ∈ Icc 1 x, ((Nat.divisors q).card : ℝ) ^ 2 := by
        have hsubsum : ∑ q ∈ B, ((Nat.divisors q).card : ℝ) ^ 2
            ≤ ∑ q ∈ Icc 1 x, ((Nat.divisors q).card : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hBsub (fun _ _ _ => by positivity)
        exact mul_le_mul_of_nonneg_left hsubsum (by positivity)
    _ ≤ (1 / ((2^k : ℝ))) * (100 * (x : ℝ) * (Real.log x) ^ 3) := by
        gcongr
        exact DivisorMoment.sum_tau_sq_le x hx3
    _ = 200 * (Real.log 2) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
        have hx2 : (x : ℝ) = 2 * (2^k : ℝ) := by
          rw [hx]
          push_cast
          rw [pow_succ]
          ring
        have hcast : (x : ℝ) = (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast hx
        have hlog : Real.log x = ((k : ℝ) + 1) * Real.log 2 := by
          rw [hcast, Real.log_pow]
          norm_cast
        rw [hlog, hx2]
        field_simp
        ring

/-! ## Main theorem -/

theorem totient_weight_sum_le (Q : ℕ) (hQ : 3 ≤ Q) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / (Nat.totient q : ℝ) ^ 2
      ≤ 10000 * (Real.log Q) ^ 4 := by
  classical
  set K : ℕ := Nat.log 2 Q with hK
  set J : ℕ := K + 1 with hJ
  have hQne : Q ≠ 0 := by omega
  have hK1 : 2^K ≤ Q := Nat.pow_log_le_self 2 hQne
  have hK2 : Q < 2^J := Nat.lt_pow_succ_log_self (by norm_num) Q
  have hJpow : (2^J : ℝ) ≤ 2 * (Q : ℝ) := by
    have hJ2 : (2^J : ℝ) = 2 * (2^K : ℝ) := by
      rw [hJ, pow_succ]
      ring
    rw [hJ2]
    exact_mod_cast Nat.mul_le_mul_left 2 hK1
  have hsub : Icc 1 Q ⊆ Ico 1 (2^J) := by
    intro q hq
    have ⟨h1, h2⟩ := mem_Icc.mp hq
    have hqlt : q < 2^J := h2.trans_lt hK2
    exact mem_Ico.mpr ⟨h1, hqlt⟩
  have hterm : ∀ q ∈ Icc 1 Q,
      (q : ℝ) / (Nat.totient q : ℝ) ^ 2
        ≤ ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ) := by
    intro q hq
    have hqpos : 0 < q := by have := mem_Icc.mp hq; omega
    exact totient_weight_le_tau_sq_div q hqpos
  have hlog2half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hsplit : (1 : ℝ) - (2 : ℝ)⁻¹ = (1 : ℝ) / 2 := by norm_num
    rw [hsplit] at h
    exact h
  have hblock : ∀ k ∈ range J,
      ∑ q ∈ Ico (2^k) (2^(k+1)), ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ)
        ≤ 200 * (Real.log 2) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      have hblock0 : Ico (2^0) (2^(0+1)) = Ico 1 2 := by simp
      rw [hblock0, tau_sq_first_block]
      have h1 : (1 : ℝ) ≤ 200 * (Real.log 2) ^ 3 := by
        have h3 : (1 : ℝ) / 2 ≤ Real.log 2 := hlog2half
        have h4 : ((1 : ℝ) / 2) ^ 3 ≤ (Real.log 2) ^ 3 := by gcongr
        have h6 : ((1 : ℝ) / 2) ^ 3 = (1 : ℝ) / 8 := by norm_num
        rw [h6] at h4
        linarith
      simpa using h1
    · have hk1 : 1 ≤ k := by omega
      exact tau_sq_block_le k hk1
  have hcube : ∑ k ∈ range J, ((k : ℝ) + 1) ^ 3 ≤ (J : ℝ) ^ 4 := by
    have hle : ∀ k ∈ range J, ((k : ℝ) + 1) ^ 3 ≤ (J : ℝ) ^ 3 := by
      intro k hk
      have hk' : k < J := mem_range.mp hk
      have hkj : k + 1 ≤ J := by omega
      have hcast : (k : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hkj
      gcongr
    calc
      ∑ k ∈ range J, ((k : ℝ) + 1) ^ 3
        ≤ ∑ k ∈ range J, (J : ℝ) ^ 3 := sum_le_sum hle
      _ = (J : ℝ) ^ 3 * (J : ℝ) := by
        rw [sum_const, card_range]
        simp [nsmul_eq_mul]
        ring
      _ = (J : ℝ) ^ 4 := by ring
  have hJ : (J : ℝ) * Real.log 2 ≤ 2 * Real.log Q := by
    have h1 : Real.log ((2^J : ℝ)) ≤ Real.log (2 * (Q : ℝ)) :=
      Real.log_le_log (by positivity) hJpow
    have h2 : Real.log ((2^J : ℝ)) = (J : ℝ) * Real.log 2 := by
      rw [← Real.log_pow (x := (2 : ℝ))]
    have h3 : Real.log (2 * (Q : ℝ)) = Real.log 2 + Real.log Q := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast hQne)]
    rw [h2, h3] at h1
    have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast (by linarith [hQ] : 2 ≤ Q)
    have h4 : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ2
    linarith
  have hJ4 : (J : ℝ) ^ 4 * (Real.log 2) ^ 4 ≤ 16 * (Real.log Q) ^ 4 := by
    have h6 : ((J : ℝ) * Real.log 2) ^ 4 ≤ (2 * Real.log Q) ^ 4 := by gcongr
    rw [mul_pow, mul_pow] at h6
    have h7 : (2 : ℝ) ^ 4 = 16 := by norm_num
    rw [h7] at h6
    exact h6
  have hmain :
      200 * (Real.log 2) ^ 3 * (J : ℝ) ^ 4 ≤ 6400 * (Real.log Q) ^ 4 := by
    have h8 : (Real.log 2) ^ 3 ≤ 2 * (Real.log 2) ^ 4 := by
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc (Real.log 2) ^ 3
          = (Real.log 2) ^ 3 * (1 : ℝ) := by ring
        _ ≤ (Real.log 2) ^ 3 * (2 * Real.log 2) := by gcongr; linarith
        _ = 2 * (Real.log 2) ^ 4 := by ring
    have h7 : (Real.log 2) ^ 3 * (J : ℝ) ^ 4
        ≤ 2 * (Real.log 2) ^ 4 * (J : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right h8 (by positivity)
    calc
      200 * (Real.log 2) ^ 3 * (J : ℝ) ^ 4
        = 200 * ((Real.log 2) ^ 3 * (J : ℝ) ^ 4) := by ring
      _ ≤ 200 * (2 * (Real.log 2) ^ 4 * (J : ℝ) ^ 4) := by gcongr
      _ = 400 * ((Real.log 2) ^ 4 * (J : ℝ) ^ 4) := by ring
      _ ≤ 400 * (16 * (Real.log Q) ^ 4) := by
        have h9 : (Real.log 2) ^ 4 * (J : ℝ) ^ 4 ≤ 16 * (Real.log Q) ^ 4 := by
          have h10 : (J : ℝ) ^ 4 * (Real.log 2) ^ 4 =
              (Real.log 2) ^ 4 * (J : ℝ) ^ 4 := by ring
          rw [h10] at hJ4
          exact hJ4
        exact mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = 6400 * (Real.log Q) ^ 4 := by ring
  calc
    ∑ q ∈ Icc 1 Q, (q : ℝ) / (Nat.totient q : ℝ) ^ 2
      ≤ ∑ q ∈ Icc 1 Q, ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ) :=
        sum_le_sum hterm
    _ ≤ ∑ q ∈ Ico 1 (2^J), ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ range J, ∑ q ∈ Ico (2^k) (2^(k+1)),
          ((Nat.divisors q).card : ℝ) ^ 2 / (q : ℝ) :=
        dyadic_partition_sum J _
    _ ≤ ∑ k ∈ range J, 200 * (Real.log 2) ^ 3 * ((k : ℝ) + 1) ^ 3 :=
        sum_le_sum hblock
    _ = 200 * (Real.log 2) ^ 3 * ∑ k ∈ range J, ((k : ℝ) + 1) ^ 3 := by
        rw [Finset.mul_sum]
    _ ≤ 200 * (Real.log 2) ^ 3 * (J : ℝ) ^ 4 := by gcongr
    _ ≤ 6400 * (Real.log Q) ^ 4 := hmain
    _ ≤ 10000 * (Real.log Q) ^ 4 := by
        have h1Q : 1 < Q := by omega
        have h1Q' : (1 : ℝ) < Q := by exact_mod_cast h1Q
        have hpos : 0 ≤ Real.log Q := (Real.log_pos h1Q').le
        gcongr
        norm_num

end Conjectures.Goldbach.TotientWeight
