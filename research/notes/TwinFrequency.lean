import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith

open Filter Finset

namespace GoldbachResearch.TwinFrequency

/-- Lower members of twin-prime pairs, counted by their smaller prime. -/
def twinPrimesLE (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p => (p + 2).Prime)

/-- Count the possible choices of the twin member and its prime partner. -/
theorem represented_card_le (N : ℕ) (S : Finset ℕ)
    (h : ∀ n ∈ S, n ≤ N ∧ ∃ p q : ℕ, p.Prime ∧ (p+2).Prime ∧ q.Prime ∧ p+q = n) :
    S.card ≤ (twinPrimesLE N).card * Nat.primeCounting N := by
  have hsub : S ⊆ ((twinPrimesLE N) ×ˢ Nat.primesLE N).image (fun u => u.1 + u.2) := by
    intro n hn
    obtain ⟨hN,p,q,hp,ht,hq,he⟩ := h n hn
    apply mem_image.mpr
    refine ⟨(p,q), mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,ht⟩,
      Nat.mem_primesLE.mpr ⟨?_,hq⟩⟩, he⟩ <;> omega
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product, Nat.primesLE_card_eq_primeCounting]

/-- A positive proportion of targets up to N with one twin-prime summand forces
at least a constant times log N distinct lower members of twin-prime pairs. -/
theorem many_twins_of_positive_density :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (c : ℝ),
      (∀ n ∈ S, n ≤ N ∧ ∃ p q : ℕ, p.Prime ∧ (p+2).Prime ∧ q.Prime ∧ p+q = n) →
      c * N ≤ (S.card : ℝ) → c * Real.log N ≤ K * (twinPrimesLE N).card := by
  obtain ⟨K, hK, hπ⟩ := Nat.isEquivalent_primeCounting.isBigO.exists_pos
  refine ⟨K, hK, ?_⟩
  have hn := tendsto_natCast_atTop_atTop.eventually hπ.bound
  filter_upwards [hn, eventually_gt_atTop 1] with N hN hlarge
  have hn_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hlarge)
  have hπN : (Nat.primeCounting N : ℝ) ≤ K * ((N : ℝ) / Real.log N) := by
    simpa [Real.norm_eq_abs, abs_of_pos hlog] using hN
  intro S c h hmass
  have hcount : (S.card : ℝ) ≤ ((twinPrimesLE N).card : ℝ) * Nat.primeCounting N := by
    exact_mod_cast represented_card_le N S h
  have htotal := hmass.trans (hcount.trans (mul_le_mul_of_nonneg_left hπN (Nat.cast_nonneg _)))
  have hmul : (c * (N : ℝ)) * Real.log N ≤ ((twinPrimesLE N).card : ℝ) * K * N := by
    apply (le_div_iff₀ hlog).mp
    convert htotal using 1
    ring
  apply (mul_le_mul_iff_left₀ hn_pos).mp
  linarith only [hmul]

end GoldbachResearch.TwinFrequency
