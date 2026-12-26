import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from PrimeGaps186, revision 61340d0b74163003b32756bb16e91d9209a5e330.
https://github.com/openai/PrimeGaps186
The following positive smooth cutoff and its scale cover adapt 
PrimeGap186Conditional.SeparatedSums. The endpoint conversions use the
outer and inner radii as real numbers throughout.
-/
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
namespace PrimeGap186
open scoped ContDiff
theorem stad_positive_cutoff :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      Function.support ψ ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) ∧
      (∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, ψ t = 1) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖iteratedDeriv r ψ t‖ ≤ C := by
  let f : ContDiffBump (3 / 2 : ℝ) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  refine ⟨f, hs, ?_, fun _ => ⟨f.nonneg, f.le_one⟩, ?_, ?_⟩
  · rw [f.support_eq, Real.ball_eq_Ioo]
    change Set.Ioo ((3 : ℝ) / 2 - 1) (3 / 2 + 1) ⊆ _
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
      show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num]
    exact Set.Ioo_subset_Icc_self
  · intro t ht
    apply f.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    change t ∈ Set.Icc ((3 : ℝ) / 2 - 1 / 2) (3 / 2 + 1 / 2)
    rw [show (3 : ℝ) / 2 - 1 / 2 = 1 by norm_num,
      show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num]
    exact ht
  · intro r
    have hc : HasCompactSupport (iteratedDeriv r (f : ℝ → ℝ)) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (f.hasCompactSupport.iteratedFDeriv r).comp_left (map_zero _)
    simpa using (hc.isCompact_range
      (hs.continuous_iteratedDeriv r (by simp))).isBounded.exists_pos_norm_le


theorem stad_scale_positive_short_cover :
    ∃ ψ : ℝ → ℝ, ∃ B : ℕ → ℝ,
      ContDiff ℝ ∞ ψ ∧
      Function.support ψ ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) ∧
      (∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2, ψ t = 1) ∧
      (∀ j : ℕ, 0 < B j) ∧
      (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ B j) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∀ Δ : ℝ, 0 < Δ →
          let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
          let C : Finset ℕ := Finset.range (⌈Δ / Δ₁⌉₊ + 1)
          let center : ℕ → ℝ := fun i => Δ - Δ₁ + (i : ℝ) * Δ₁
          0 < Δ₁ ∧ 2 * Δ₁ ≤ Δ ∧ Δ / Δ₁ = x ^ (5 * ε) ∧
            C.Nonempty ∧ (C.card : ℝ) ≤ x ^ (5 * ε) + 2 ∧
            (C.card : ℝ) ≤ 3 * x ^ (5 * ε) ∧
            (∀ i ∈ C, Δ / 2 ≤ center i ∧ center i ≤ 2 * Δ) ∧
            (∀ t ∈ Set.Icc Δ (2 * Δ), ∃ i ∈ C,
              Δ₁ ≤ t - center i ∧ t - center i ≤ 2 * Δ₁) ∧
            (∀ t ∈ Set.Icc Δ (2 * Δ),
              1 ≤ ∑ i ∈ C, ψ ((t - center i) / Δ₁)) ∧
            ∀ i ∈ C,
              Function.support (fun t : ℝ => ψ ((t - center i) / Δ₁)) ⊆
                Set.Icc (center i + Δ₁ / 2) (center i + (5 / 2 : ℝ) * Δ₁) ∧
              ContDiff ℝ ∞ (fun t : ℝ => ψ ((t - center i) / Δ₁)) ∧
              (∀ t ∈ Set.Icc (center i + Δ₁) (center i + 2 * Δ₁),
                ψ ((t - center i) / Δ₁) = 1) ∧
              ∀ (j : ℕ) (t : ℝ),
                ‖iteratedDeriv j (fun z : ℝ => ψ ((z - center i) / Δ₁)) t‖ ≤
                  B j / Δ₁ ^ j := by
  obtain ⟨ψ, hψ, hsψ, hψbounds, hψone, hderiv⟩ := stad_positive_cutoff
  choose B hBpos hBbound using hderiv
  refine ⟨ψ, B, hψ, hsψ, hψbounds, hψone, hBpos, hBbound, ?_⟩
  intro ε hε
  have hεpos : 0 < 5 * ε := by positivity
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-(5 * ε)) ≤ (1 / 2 : ℝ) :=
    (tendsto_rpow_neg_atTop hεpos).eventually_le_const (by norm_num)
  obtain ⟨X₀, hX₀⟩ := hsmall.exists_forall_of_atTop
  refine ⟨max 1 X₀, le_max_left _ _, ?_⟩
  intro x hx Δ hΔ
  have hxone : 1 ≤ x := (le_max_left 1 X₀).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hxsmall : x ^ (-5 * ε) ≤ (1 / 2 : ℝ) := by
    simpa only [neg_mul] using hX₀ x ((le_max_right 1 X₀).trans hx)
  intro Δ₁ C center
  have hΔ₁ : 0 < Δ₁ := mul_pos (Real.rpow_pos_of_pos hxpos _) hΔ
  have hshort : 2 * Δ₁ ≤ Δ := by
    dsimp only [Δ₁]
    nlinarith [mul_le_mul_of_nonneg_right hxsmall hΔ.le]
  have hratio : Δ / Δ₁ = x ^ (5 * ε) := by
    dsimp only [Δ₁]
    rw [div_mul_cancel_right₀ hΔ.ne', neg_mul, Real.rpow_neg hxpos.le, inv_inv]
  obtain ⟨hC, hcard, hcenter, hcover, hmajor⟩ :=
    source_positive_short_cover Δ Δ₁ hΔ₁ hshort
  have hcard' : (C.card : ℝ) ≤ x ^ (5 * ε) + 2 :=
    hcard.trans_eq (congrArg (· + 2) hratio)
  refine ⟨hΔ₁, hshort, hratio, hC, hcard', ?_, hcenter, hcover, ?_, ?_⟩
  · linarith [Real.one_le_rpow hxone hεpos.le]
  · exact hmajor ψ (fun t => (hψbounds t).1)
      (fun t ht => (hψone t ht).ge)
  · intro i _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have hlo := (le_div_iff₀ hΔ₁).mp (hsψ ht).1
      have hhi := (div_le_iff₀ hΔ₁).mp (hsψ ht).2
      constructor <;> linarith
    · exact hψ.comp (by fun_prop)
    · intro t ht
      apply hψone
      exact ⟨(one_le_div hΔ₁).mpr (by linarith [ht.1]),
        (div_le_iff₀ hΔ₁).mpr (by linarith [ht.2])⟩
    · intro j t
      have hψj : ContDiff ℝ j ψ := hψ.of_le (by simp)
      have hscaled :
          iteratedDeriv j (fun z : ℝ => ψ ((z - center i) / Δ₁)) t =
            Δ₁⁻¹ ^ j * iteratedDeriv j ψ ((t - center i) / Δ₁) := by
        simpa only [div_eq_mul_inv, mul_comm] using
          (congrFun (iteratedDeriv_comp_sub_const j
            (fun y : ℝ => ψ (Δ₁⁻¹ * y)) (center i)) t).trans
              (congrFun (iteratedDeriv_comp_const_mul hψj Δ₁⁻¹) (t - center i))
      have hfactor : 0 ≤ Δ₁⁻¹ ^ j := by positivity
      rw [hscaled, norm_mul, Real.norm_of_nonneg hfactor]
      simpa only [inv_pow, div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left (hBbound j ((t - center i) / Δ₁)) hfactor
end PrimeGap186
