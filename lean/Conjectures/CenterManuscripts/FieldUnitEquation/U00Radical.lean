import Mathlib
import Conjectures.PaperProblems.SerreTorsionUniform.S57SlopeTwo

/-
SPDX-License-Identifier: Apache-2.0
Effective unit solutions via lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Luke Sernau after Alpöge et al.
with Claude, Copyright 2026 Anthropic, PBC. The shared height and radical
results are used through the verified Merel and Serre modules.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The entry file contains the full Apache 2.0 license and notices.
-/

namespace EffectiveUnits

open IsDedekindDomain NumberField Real Module

variable {K : Type} [Field K] [NumberField K]

def Localized (b x : K) : Prop :=
  x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ (b ^ n * x)) ∧ ∃ n : ℕ, IsIntegral ℤ (b ^ n * x⁻¹)

omit [NumberField K] in
theorem enlarge {b x : K} {m : ℕ} (hb : b ≠ 0) (hi : IsIntegral ℤ ((m : K) / b))
    (hx : Localized b x) : Localized (m : K) x := by
  have inc (t : K) (ht : ∃ k : ℕ, IsIntegral ℤ (b ^ k * t)) :
      ∃ k : ℕ, IsIntegral ℤ ((m : K) ^ k * t) := by
    obtain ⟨k, hk⟩ := ht
    have step := (hi.pow k).mul hk
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hb)] at step
    exact ⟨k, step⟩
  exact ⟨hx.1, inc _ hx.2.1, inc _ hx.2.2⟩

theorem value_eq {m : ℕ} {x : K} (hx : Localized (m : K) x)
    (v : HeightOneSpectrum (𝓞 K)) (off : ¬ v.p ∣ m) : v.valuation K x = 1 := by
  have hm : v.valuation K (m : K) = 1 := v.valuation_natCast_eq_one_iff.mpr off
  have le (t : K) (ht : ∃ n : ℕ, IsIntegral ℤ ((m : K) ^ n * t)) : v.valuation K t ≤ 1 := by
    obtain ⟨n, hn⟩ := ht
    have h : v.valuation K ((m : K) ^ n * t) ≤ 1 := v.valuation_le_one (K := K)
      (⟨_, hn⟩ : 𝓞 K)
    simpa only [map_mul, map_pow, hm, one_pow, one_mul] using h
  apply le_antisymm (le x hx.2.1)
  have l := mul_le_mul_right (le x⁻¹ hx.2.2) (v.valuation K x)
  rwa [← map_mul, mul_inv_cancel₀ hx.1, map_one, mul_one] at l

theorem radical_le {m : ℕ} (hm : 0 < m) {x : K} (hx : Localized (m : K) x)
    (hy : Localized (m : K) (1 - x)) : logRadical x ≤ log m := by
  refine truncatedCount_le_log_of_p_dvd hm.ne' fun v h ↦ ?_
  by_contra off
  have e : v.valuation K (x - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]
    exact value_eq hy v off
  exact (not_and_or.2 h) ⟨value_eq hx v off, e⟩

end EffectiveUnits
