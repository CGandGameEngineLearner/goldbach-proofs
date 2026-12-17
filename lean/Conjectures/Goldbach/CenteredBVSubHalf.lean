import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort

/-!
Centered worst-class Bombieri--Vinogradov below the square-root level.

For every fixed sigma below one half, the sum over moduli q up to X to the power sigma of the worst
deviation of the von Mangoldt sum in a reduced class from the mean over all reduced classes is
at most C X over a power of log X. Derived from the verified module
Conjectures.TwinPrimes.UnconditionalShort (OAI.LargePrimeGaps.roughFifthBVSubHalf), using that the
centered error is at most twice endpointError.

threeFifths_of_band reduces the level-3/5 centered statement to the band of moduli between
X to the power sigma and X to the power 3/5; it does not weaken that band estimate.
-/

open OAI.LargePrimeGaps Filter

namespace Conjectures.Goldbach.CenteredBVSubHalf_aux

theorem classSum_eq_residuePrefix (X q a : ℕ) :
    (∑ k ∈ Finset.Icc (1 : ℕ) X with Nat.mod k q = Nat.mod a q, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k)
      = residuePrefix ArithmeticFunction.vonMangoldt X q (Nat.mod a q) := by
  simp only [residuePrefix, residueSlice]
  rfl

theorem coprime_mod_iff (n q : ℕ) : (Nat.mod n q).Coprime q ↔ n.Coprime q := by
  simp only [Nat.Coprime]
  change Nat.gcd (HMod.hMod n q) q = 1 ↔ _
  rw [← Nat.gcd_rec q n, Nat.gcd_comm q n]

theorem coprimeSum_eq (X q : ℕ) (hq : 0 < q) :
    (∑ k ∈ Finset.Icc (1 : ℕ) X with k.Coprime q, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k)
      = ∑ c ∈ (Finset.range q).filter (fun c => c.Coprime q),
          residuePrefix ArithmeticFunction.vonMangoldt X q c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.mod k q)
    (t := (Finset.range q).filter (fun c => c.Coprime q))]
  · refine Finset.sum_congr rfl ?_
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    simp only [residuePrefix, residueSlice, Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩
      exact ⟨⟨by omega, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      refine ⟨⟨by omega, h2⟩, ?_, h4⟩
      rw [← coprime_mod_iff]
      change (HMod.hMod n q).Coprime q
      rw [h4]
      exact hc.2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨Nat.mod_lt _ hq, (coprime_mod_iff k q).2 hk.2⟩

theorem card_coprime_eq_totient (q : ℕ) :
    ((Finset.range q).filter (fun c => c.Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext c
  simp [Nat.coprime_comm]

theorem centered_le_two_endpoint (X q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    |(∑ k ∈ Finset.Icc (1 : ℕ) X with Nat.mod k q = Nat.mod a q, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k)
      - (∑ k ∈ Finset.Icc (1 : ℕ) X with k.Coprime q,
          (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) / (q.totient : ℝ)|
      ≤ 2 * (endpointError (X : ℝ) q : ℝ) := by
  set E : ℝ := (endpointError (X : ℝ) q : ℝ)
  set C := (Finset.range q).filter (fun c => c.Coprime q)
  set r := fun c => residuePrefix ArithmeticFunction.vonMangoldt X q c
  have hcls : ∀ c ∈ C, |r c - (X : ℝ) / q.totient| ≤ E := by
    intro c hc
    simp only [C, Finset.mem_filter, Finset.mem_range] at hc
    exact endpointClassError_le X hc.1 hc.2
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : (C.card : ℝ) = q.totient := by
    exact_mod_cast card_coprime_eq_totient q
  rw [classSum_eq_residuePrefix, coprimeSum_eq X q hq]
  have hamem : Nat.mod a q ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hq, (coprime_mod_iff a q).2 ha⟩
  have h1 := hcls _ hamem
  have hmean : (∑ c ∈ C, r c) / (q.totient : ℝ) - (X : ℝ) / q.totient
      = (∑ c ∈ C, (r c - (X : ℝ) / q.totient)) / q.totient := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  have h2 : |(∑ c ∈ C, r c) / (q.totient : ℝ) - (X : ℝ) / q.totient| ≤ E := by
    rw [hmean, abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
    calc |∑ c ∈ C, (r c - (X : ℝ) / q.totient)|
        ≤ ∑ c ∈ C, |r c - (X : ℝ) / q.totient| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ C, E := Finset.sum_le_sum hcls
      _ = E * q.totient := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  calc _ = |(r (Nat.mod a q) - (X : ℝ) / q.totient)
          - ((∑ c ∈ C, r c) / (q.totient : ℝ) - (X : ℝ) / q.totient)| := by congr 1; simp only [r, C]; ring
    _ ≤ |r (Nat.mod a q) - (X : ℝ) / q.totient|
          + |(∑ c ∈ C, r c) / (q.totient : ℝ) - (X : ℝ) / q.totient| := abs_sub _ _
    _ ≤ 2 * E := by linarith

/-- Centered worst-class Bombieri--Vinogradov below the square-root level. -/
theorem centered_subHalf (σ : ℝ) (hσ : σ < 1/2) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ σ⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 →
        |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with Nat.mod x12 x8 = Nat.mod x10 x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12
          - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧
        ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ σ⌋₊, x7 x8
          ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1 := by
  intro A hA
  obtain ⟨M, hM, hev⟩ := roughFifthBVSubHalf σ A hσ hA
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp
    (hev.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨2 * M, ⌈x0⌉₊, by positivity, ?_⟩
  intro X hX
  have hXr : x0 ≤ (X : ℝ) := le_trans (Nat.le_ceil x0) (by exact_mod_cast hX)
  obtain ⟨hsum, h3⟩ := hx0 X hXr
  refine ⟨fun q => 2 * (endpointError (X : ℝ) q : ℝ), ?_, ?_⟩
  · intro q hq a ha
    have hq0 : 0 < q := by simp only [Finset.mem_Icc] at hq; omega
    exact centered_le_two_endpoint X q a hq0 ha
  · have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    rw [← Finset.mul_sum]
    have hneg : (Real.log (X : ℝ)) ^ (-A) = 1 / (Real.log (X : ℝ)) ^ A := by
      rw [Real.rpow_neg hlog.le, one_div]
    rw [hneg] at hsum
    have : 2 * M * (X : ℝ) / Real.log (X : ℝ) ^ A = 2 * (M * (X : ℝ) * (1 / Real.log (X : ℝ) ^ A)) := by
      ring
    rw [this]
    linarith

/-- The level-3/5 centered statement (task L-goldbach-cut-41abc43041f207f79fe32397) follows from
the same estimate on the band of moduli above X to the power sigma, for any sigma below one half. -/
theorem threeFifths_of_band (σ : ℝ) (hσ : σ < 1/2)
    (hband : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ⌊(↑x5 : ℝ) ^ σ⌋₊ < x8 →
        ∀ (x10 : ℕ), x10.Coprime x8 →
        |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with Nat.mod x12 x8 = Nat.mod x10 x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12
          - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧
        (∀ x8, 0 ≤ x7 x8) ∧
        ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊ with ⌊(↑x5 : ℝ) ^ σ⌋₊ < x8, x7 x8
          ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 →
        |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with Nat.mod x12 x8 = Nat.mod x10 x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12
          - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧
        ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8
          ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1 := by
  intro A hA
  obtain ⟨C1, N1, hC1, h1⟩ := centered_subHalf σ hσ A hA
  obtain ⟨C2, N2, hC2, h2⟩ := hband A hA
  refine ⟨C1 + C2, max N1 N2, by positivity, ?_⟩
  intro X hX
  obtain ⟨B1, hB1, hS1⟩ := h1 X (le_trans (le_max_left _ _) hX)
  obtain ⟨B2, hB2, hB2nn, hS2⟩ := h2 X (le_trans (le_max_right _ _) hX)
  set L := ⌊(X : ℝ) ^ σ⌋₊
  set U := ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊
  refine ⟨fun q => if q ≤ L then B1 q else B2 q, ?_, ?_⟩
  · intro q hq a ha
    by_cases hqL : q ≤ L
    · dsimp only; rw [if_pos hqL]
      exact hB1 q (by simp only [Finset.mem_Icc] at hq ⊢; omega) a ha
    · dsimp only; rw [if_neg hqL]
      exact hB2 q hq (by omega) a ha
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 U) (fun q => q ≤ L)]
    have hA1 : ∑ q ∈ (Finset.Icc 1 U).filter (fun q => q ≤ L), (if q ≤ L then B1 q else B2 q)
        ≤ ∑ q ∈ Finset.Icc 1 L, B1 q := by
      rw [Finset.sum_filter]
      have hsub : ∑ q ∈ Finset.Icc 1 U, (if q ≤ L then (if q ≤ L then B1 q else B2 q) else 0)
          = ∑ q ∈ Finset.Icc 1 (min U L), B1 q := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ ?_
        · ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        · intro q hq
          simp only [Finset.mem_Icc] at hq
          have hqL : q ≤ L := by omega
          rw [if_pos hqL]
      rw [hsub]
      have hnn : ∀ q ∈ Finset.Icc 1 L, 0 ≤ B1 q := by
        intro q hq
        exact le_trans (abs_nonneg _) (hB1 q hq 1 (Nat.coprime_one_left q))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc le_rfl (min_le_right _ _)) (fun q hq _ => hnn q hq)
    have hA2 : ∑ q ∈ (Finset.Icc 1 U).filter (fun q => ¬ q ≤ L), (if q ≤ L then B1 q else B2 q)
        = ∑ q ∈ Finset.Icc 1 U with L < q, B2 q := by
      refine Finset.sum_congr ?_ ?_
      · ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro q hq
        simp only [Finset.mem_filter] at hq
        have hqL : ¬ q ≤ L := by omega
        rw [if_neg hqL]
    rw [hA2]
    have : (C1 + C2) * (X : ℝ) / Real.log (X : ℝ) ^ A
        = C1 * (X : ℝ) / Real.log (X : ℝ) ^ A + C2 * (X : ℝ) / Real.log (X : ℝ) ^ A := by ring
    rw [this]
    linarith

end Conjectures.Goldbach.CenteredBVSubHalf_aux

open Conjectures.Goldbach.CenteredBVSubHalf_aux in
/-- Centered worst-class Bombieri--Vinogradov below the square-root level. -/
theorem Conjectures.Goldbach.CenteredBVSubHalf (σ : ℝ) (hσ : σ < 1/2) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ∃ (x7 : ℕ → ℝ), (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ σ⌋₊, ∀ (x10 : ℕ), x10.Coprime x8 →
        |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with Nat.mod x12 x8 = Nat.mod x10 x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12
          - (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) / (↑x8.totient : ℝ)| ≤ x7 x8) ∧
        ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ σ⌋₊, x7 x8
          ≤ x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1 :=
  centered_subHalf σ hσ
