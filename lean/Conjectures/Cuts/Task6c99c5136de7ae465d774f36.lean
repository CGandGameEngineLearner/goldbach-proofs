import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

private theorem noncoprimeMangoldtBound (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k.Coprime q),
      ArithmeticFunction.vonMangoldt k) ≤ (q.primeFactors.card : ℝ) * Real.log (n : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  let K := (Finset.range (n + 1)).filter (fun k => ¬ k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := Finset.Icc 1 (Nat.log p n)
  have repr {k : ℕ} (hk : k ∈ T) :
      k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac ^ a = k := by
    obtain ⟨hkK, hkPow⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkRange, hkBad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).mp hkPow
    have hd : p ∣ q := by
      by_contra h
      exact hkBad ((hp.coprime_iff_not_dvd.mpr h).pow_left a)
    rw [Nat.pow_minFac ha.ne', hp.minFac_eq]
    have hle : p ^ a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkRange)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hq0⟩,
      a, Finset.mem_Icc.mpr ⟨ha, Nat.le_log_of_pow_le hp.one_lt hle⟩, rfl⟩
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T with k.minFac = p, ArithmeticFunction.vonMangoldt k) ≤ Real.log (n : ℝ) := by
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac = p) ⊆ (E p).image (fun a => p ^ a) := by
      intro k hk
      obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac = p)).card ≤ Nat.log p n := by
      have hImage := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E] using hImage
    have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hpPow : (p : ℝ) ^ Nat.log p n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p hn0
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpPrime.one_le)
    calc
      _ = ∑ _k ∈ T with _k.minFac = p, Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
        have hkPow : IsPrimePow k := (Finset.mem_filter.mp hkT).2
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hkPow, hbase]
      _ ≤ (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow _ _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (pow_pos hpPos _) hpPow
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hkK hkT
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        (fun hkPow => hkT (Finset.mem_filter.mpr ⟨hkK, hkPow⟩))
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ T with k.minFac = p, ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (n : ℝ) := Finset.sum_le_sum fiber
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

private theorem smallPrimeFactorsCard {q : ℕ} (hq : 0 < q) (hqMax : q ≤ 105) :
    q.primeFactors.card ≤ 3 := by
  by_contra hcard
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (show 4 ≤ q.primeFactors.card by omega)
  let small : Finset ℕ := {2, 3, 5}
  let A := S ∩ small
  let B := S \ small
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (hS hp)
  have hSmallCard : small.card = 3 := by
    change ({2, 3, 5} : Finset ℕ).card = 3
    decide
  have hA : A ⊆ small := fun _ hp => (Finset.mem_inter.mp hp).2
  have hAcard : A.card ≤ 3 := (Finset.card_le_card hA).trans_eq hSmallCard
  have hCards : A.card + B.card = 4 :=
    (Finset.card_inter_add_card_sdiff S small).trans hScard
  have hUnion : B ∪ A = S := Finset.sdiff_union_inter S small
  have hDisjoint : Disjoint B A := Finset.disjoint_left.mpr fun _ hpB hpA =>
    (Finset.mem_sdiff.mp hpB).2 (Finset.mem_inter.mp hpA).2
  have hUpper : (∏ p ∈ B, p) * (∏ p ∈ A, p) ≤ 105 := by
    rw [← Finset.prod_union hDisjoint, hUnion]
    exact (Nat.le_of_dvd hq
      (dvd_trans (Finset.prod_dvd_prod_of_subset S q.primeFactors (fun p => p) hS)
        (Nat.prod_primeFactors_dvd q))).trans hqMax
  have hAprod : 2 ^ A.card ≤ ∏ p ∈ A, p := by
    rw [← Finset.prod_const (s := A) (2 : ℕ)]
    apply Finset.prod_le_prod
    intro p hp
    exact (hPrime p (Finset.mem_inter.mp hp).1).two_le
  have hBprod : 7 ^ B.card ≤ ∏ p ∈ B, p := by
    rw [← Finset.prod_const (s := B) (7 : ℕ)]
    apply Finset.prod_le_prod
    intro p hp
    obtain ⟨hpS, hpOut⟩ := Finset.mem_sdiff.mp hp
    have hpPrime := hPrime p hpS
    have hpMin := hpPrime.two_le
    obtain ⟨hp2, hp3, hp5⟩ : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
      simpa only [small, Finset.mem_insert, Finset.mem_singleton, not_or] using hpOut
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hpPrime
    have hp6 : p ≠ 6 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 6) hpPrime
    omega
  by_cases hB1 : B.card = 1
  · have hEq : A = small :=
      Finset.eq_of_subset_of_card_le hA (hSmallCard.trans_le (by omega))
    have hSmallProd : (∏ p ∈ ({2, 3, 5} : Finset ℕ), p) = 30 := by decide
    have h30 : 30 ≤ ∏ p ∈ A, p := by
      simpa only [hEq] using hSmallProd.ge
    have h7 : 7 ≤ ∏ p ∈ B, p := by simpa only [hB1, pow_one] using hBprod
    have hLower : 210 ≤ (∏ p ∈ B, p) * (∏ p ∈ A, p) := Nat.mul_le_mul h7 h30
    exact (by decide : ¬ (210 : ℕ) ≤ 105) (hLower.trans hUpper)
  · by_cases hB2 : B.card = 2
    · have hA2 : A.card = 2 := by omega
      have h4 : 4 ≤ ∏ p ∈ A, p := by rw [hA2] at hAprod; exact hAprod
      have h49 : 49 ≤ ∏ p ∈ B, p := by rw [hB2] at hBprod; exact hBprod
      have hLower : 196 ≤ (∏ p ∈ B, p) * (∏ p ∈ A, p) := Nat.mul_le_mul h49 h4
      exact (by decide : ¬ (196 : ℕ) ≤ 105) (hLower.trans hUpper)
    · have hB3 : 3 ≤ B.card := by omega
      have hpow : (7 : ℕ) ^ (3 : ℕ) ≤ 7 ^ B.card := Nat.pow_le_pow_right (by decide) hB3
      have h343 : 343 ≤ ∏ p ∈ B, p := hpow.trans hBprod
      have hOne : 1 ≤ ∏ p ∈ A, p :=
        Finset.one_le_prod fun p hp => (hPrime p (Finset.mem_inter.mp hp).1).one_le
      have hLower : 343 ≤ (∏ p ∈ B, p) * (∏ p ∈ A, p) := Nat.mul_le_mul h343 hOne
      exact (by decide : ¬ (343 : ℕ) ≤ 105) (hLower.trans hUpper)

theorem Conjectures.Cuts.Task6c99c5136de7ae465d774f36 : (∀ (x1 x2 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (1 : ℕ) ≤ x2 → |∑ x6 ∈ Finset.range (x2 + (1 : ℕ)) with x6.Coprime x1, ArithmeticFunction.vonMangoldt x6 - ∑ x6 ∈ Finset.range (x2 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x6| ≤ (3 : ℝ) * Real.log ↑x2) := by
  intro x1 x2 hx1 hx105 hx2
  let s := Finset.range (x2 + 1)
  let coprime := ∑ k ∈ s with k.Coprime x1, ArithmeticFunction.vonMangoldt k
  let full := ∑ k ∈ s, ArithmeticFunction.vonMangoldt k
  let rest := ∑ k ∈ s with ¬ k.Coprime x1, ArithmeticFunction.vonMangoldt k
  have hSplit : coprime + rest = full :=
    Finset.sum_filter_add_sum_filter_not s (fun k => k.Coprime x1)
      (fun k => ArithmeticFunction.vonMangoldt k)
  have hRest : 0 ≤ rest :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hDiff : coprime - full = -rest := by
    rw [← hSplit]
    ring
  have hq : 1 ≤ x1 := by omega
  have hqPos : 0 < x1 := by omega
  have hCard : (x1.primeFactors.card : ℝ) ≤ 3 := by
    exact_mod_cast smallPrimeFactorsCard hqPos hx105
  change |coprime - full| ≤ 3 * Real.log (x2 : ℝ)
  rw [hDiff, abs_neg, abs_of_nonneg hRest]
  exact (noncoprimeMangoldtBound x1 x2 hq hx2).trans
    (mul_le_mul_of_nonneg_right hCard (Real.log_nonneg (by exact_mod_cast hx2)))
