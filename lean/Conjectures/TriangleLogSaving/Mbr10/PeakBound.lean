import Conjectures.TriangleLogSaving.Mbr10.Peaks

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR.Band

def GoodCount (K : ℕ) := ∀ (ι : Type) (s : Finset ι) (z : ι → ℝ) (r : ℝ),
  Spaced z s (2*r) → (∀ i ∈ s, z i ∈ Set.Icc (ht K+r) (2*ht K-r)) →
  ∀ w : V (Axis K), (∀ i ∈ s, Peak (fun x => ⟪w,moment K x⟫) r (z i)) →
    (s.card:ℝ) ≤ 52/100 * mass (ht K)

theorem count_price (K : ℕ) (hK : 2 ≤ K) :
    2*(2*(K:ℝ))*π + 2*(log K+1)*(ht K+2) + 2*π ≤
    2*π*mass (ht K) + 40*ht K := by
  rw [mass_id]
  have hT := ht_gt hK
  have hk' := ht_ge (by omega : 1 ≤ K)
  have hlog := log_le_self (by positivity : 0 ≤ (K:ℝ))
  rw [show ht K*log (ht K) = ht K*(2*log K) by rw [log_ht]]
  nlinarith [pi_lt_four,show 0 < (K:ℝ) by exact_mod_cast (show 0 < K by omega)]

theorem good_eventually : ∀ᶠ K : ℕ in atTop, GoodCount K := by
  filter_upwards [eventually_ge_atTop 2, ht_tend.eventually
    (mass_dominates 40 (by norm_num : (0:ℝ) < 1/100))] with K hK hm
  have hp := mass_pos (ht_gt hK)
  intro ι s z r hsp hb w hw
  rcases s.eq_empty_or_nonempty with hs|hs
  · rw [hs,card_empty,Nat.cast_zero]; positivity
  obtain ⟨c,hc⟩ := moment_line w
  simp only [hc] at hw
  obtain ⟨hn,t,ht₁,ht₂⟩ := many_roots (line_deriv c) (line_cont (delta c)) s z hs hsp hb hw
  have hu := line_roots hK (delta c) hn t ht₂
  have hreal : 2*(s.card:ℝ) ≤ (t.card:ℝ)+1 := by exact_mod_cast ht₁
  have hh : 4*π*s.card ≤ 2*π*mass (ht K) + 40*ht K := by
    linarith [mul_le_mul_of_nonneg_left hreal pi_pos.le,count_price K hK]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*π)
  linarith [mul_le_mul_of_nonneg_right pi_gt_three.le hp.le]

end MBR.Band
end
