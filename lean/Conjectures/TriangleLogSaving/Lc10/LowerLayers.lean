import Mathlib
import Conjectures.TriangleLogSaving.Lc10.LowerCertificate

namespace LCTen

open Finset

noncomputable section

private def score (a : Finset ℕ → ℝ) (T : Finset ℕ) :=
  ∑ U ∈ T.powerset, a U

private def layerMean (a : Finset ℕ → ℝ) (H : Finset ℕ) (j : ℕ) :=
  (∑ T ∈ H.powersetCard j, score a T) / (H.card.choose j : ℝ)

/-- The probability that a uniformly chosen j-subset of H contains U. -/
private theorem containment {H U : Finset ℕ} (hu : U ⊆ H) {j : ℕ}
    (hj : j ≤ H.card) :
    (((H.powersetCard j).filter fun T => U ⊆ T).card : ℝ) / (H.card.choose j : ℝ) =
      (j.choose U.card : ℝ) / (H.card.choose U.card : ℝ) := by
  by_cases h : U.card ≤ j
  · rw [card_filter_powersetCard_subset U H j hu h]
    have hj0 : (H.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    have hu0 : (H.card.choose U.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (card_le_card hu)).ne'
    apply (div_eq_div_iff hj0 hu0).mpr
    rw [mul_comm, mul_comm (j.choose U.card : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := H.card) h).symm
  · have hf : ((H.powersetCard j).filter fun T => U ⊆ T) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨hT, hUT⟩ := mem_filter.mp ht
      exact h ((card_le_card hUT).trans_eq (mem_powersetCard.mp hT).2)
    rw [hf, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

/-- Average each monomial by counting all subsets containing its support. -/
private theorem layer_expansion (a : Finset ℕ → ℝ) (H : Finset ℕ) {j : ℕ}
    (hj : j ≤ H.card) :
    layerMean a H j =
      ∑ U ∈ H.powerset, (j.choose U.card : ℝ) * (a U / (H.card.choose U.card : ℝ)) := by
  have hs : (∑ T ∈ H.powersetCard j, score a T) =
      ∑ U ∈ H.powerset, ∑ _T ∈ (H.powersetCard j).filter (fun T => U ⊆ T), a U := by
    unfold score
    apply sum_comm'
    intro T U
    simp only [mem_powersetCard, mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h, h.2.trans h.1.1⟩, fun h => h.1⟩
  rw [layerMean, hs, Finset.sum_div]
  apply sum_congr rfl
  intro U hU
  rw [sum_const, nsmul_eq_mul, mul_comm _ (a U), mul_div_assoc,
    containment (mem_powerset.mp hU) hj]
  ring

private theorem layer_bounds {a : Finset ℕ → ℝ} {H : Finset ℕ}
    (h0 : score a ∅ = 0)
    (h1 : ∀ p ∈ H, score a {p} = 1)
    (hb : ∀ T ⊆ H, score a T = 0 ∨ score a T = 1) :
    layerMean a H 0 = 0 ∧ (0 < H.card → layerMean a H 1 = 1) ∧
    ∀ j ≤ H.card, 0 ≤ layerMean a H j ∧ layerMean a H j ≤ 1 := by
  refine ⟨by simp [layerMean, h0], ?_, ?_⟩
  · intro h
    have he : ∀ T ∈ H.powersetCard 1, score a T = 1 := by
      intro T hT
      obtain ⟨ht, hcard⟩ := mem_powersetCard.mp hT
      obtain ⟨p, rfl⟩ := card_eq_one.mp hcard
      exact h1 p (ht (mem_singleton_self _))
    have hne : (H.card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [layerMean, sum_congr rfl he, sum_const, nsmul_eq_mul,
      card_powersetCard, Nat.choose_one_right, mul_one, div_self hne]
  · intro j hj
    have hjp : 0 < (H.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
    constructor
    · apply div_nonneg _ hjp.le
      apply sum_nonneg
      intro T hT
      rcases hb T (mem_powersetCard.mp hT).1 with ht | ht <;> simp [ht]
    · apply (div_le_iff₀ hjp).mpr
      have hsum := Finset.sum_le_card_nsmul (H.powersetCard j) (score a) 1 (by
        intro T hT
        rcases hb T (mem_powersetCard.mp hT).1 with ht | ht <;> simp [ht])
      simpa only [nsmul_eq_mul, mul_one, one_mul, card_powersetCard] using hsum

/-- On every 1024-element restriction a Boolean function with value zero at
the origin and one on all singletons needs a term of degree at least 42. -/
theorem layer_large_term {a : Finset ℕ → ℝ} {H : Finset ℕ}
    (hc : H.card = 1024)
    (h0 : (∑ U ∈ (∅ : Finset ℕ).powerset, a U) = 0)
    (h1 : ∀ p ∈ H, (∑ U ∈ ({p} : Finset ℕ).powerset, a U) = 1)
    (hb : ∀ T ⊆ H, (∑ U ∈ T.powerset, a U) = 0 ∨ (∑ U ∈ T.powerset, a U) = 1) :
    ∃ U ⊆ H, 42 ≤ U.card ∧ a U ≠ 0 := by
  by_contra! hdeg
  obtain ⟨hz, ho, bounds⟩ := layer_bounds (a := a) (H := H) h0 h1 hb
  obtain ⟨nodes, z, hr, hm, moments⟩ := layer_certificate
  have h1c : 1 ≤ H.card := by omega
  have identity : (∑ u ∈ nodes, (u.2 : ℝ) * layerMean a H u.1) =
      (z : ℝ) * layerMean a H 1 := by
    rw [layer_expansion a H h1c, Finset.mul_sum]
    trans ∑ u ∈ nodes, (u.2 : ℝ) *
      ∑ U ∈ H.powerset, (u.1.choose U.card : ℝ) * (a U / (H.card.choose U.card : ℝ))
    · apply sum_congr rfl
      intro u hu
      rw [layer_expansion a H ((hr u hu).trans_eq hc.symm)]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro U hu
      by_cases hk : U.card < 42
      · have eq := congrArg (fun n : ℤ => (n : ℝ)) (moments U.card hk)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at eq
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, eq]
      · have ha := hdeg U (mem_powerset.mp hu) (le_of_not_gt hk)
        simp [ha]
  have hle : (∑ u ∈ nodes, (u.2 : ℝ) * layerMean a H u.1) ≤
      ((∑ u ∈ nodes, if u.1 = 0 then 0 else max u.2 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply sum_le_sum
    intro u hu
    by_cases hj : u.1 = 0
    · simp [hj, hz]
    rw [if_neg hj]
    obtain ⟨hmin, hmax⟩ := bounds u.1 ((hr u hu).trans_eq hc.symm)
    have hzt : (u.2 : ℝ) ≤ ((max u.2 0 : ℤ) : ℝ) := by exact_mod_cast le_max_left u.2 0
    have hn : 0 ≤ ((max u.2 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right u.2 0
    exact (mul_le_mul_of_nonneg_right hzt hmin).trans (mul_le_of_le_one_right hn hmax)
  rw [identity, ho (by omega), mul_one] at hle
  exact hm.not_ge (by exact_mod_cast hle)

end

end LCTen
