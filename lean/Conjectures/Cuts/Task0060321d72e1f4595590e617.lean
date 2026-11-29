import Mathlib

namespace Conjectures.Cuts.Task0060321d72e1f4595590e617_aux

/-- Weight attached to a natural number: `log k` on primes, `0` elsewhere. -/
noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

lemma w_pos {p : ℕ} (hp : Nat.Prime p) : 0 < w p := by
  have hone : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  simpa [w, hp] using Real.log_pos hone

lemma w_nonneg (p : ℕ) : 0 ≤ w p := by
  by_cases hp : Nat.Prime p
  · exact (w_pos hp).le
  · simp [w, hp]

/-- A positive term of a nonneg sum of weights forces both entries to be prime. -/
lemma prime_pair_of_term_pos {n p : ℕ} (h : 0 < w p * w (n - p)) :
    Nat.Prime p ∧ Nat.Prime (n - p) := by
  have hp : Nat.Prime p := by
    by_contra hp
    simpa [w, hp] using h
  have hq : Nat.Prime (n - p) := by
    by_contra hq
    simpa [w, hq] using h
  exact ⟨hp, hq⟩

end Conjectures.Cuts.Task0060321d72e1f4595590e617_aux

/-- Extraction interface: positivity of the weighted sum yields a positive prime-pair count.
Adapted from `Conjectures.Goldbach.LogCorrelationIff`. -/
theorem Conjectures.Cuts.Task0060321d72e1f4595590e617 :
∀ (x1 : ℕ), ((0 : ℝ) < ∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x2, (if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ)) * if Nat.Prime (x1 - x2) then Real.log ↑(x1 - x2) else (0 : ℝ)) → (0 : ℕ) < {x3 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x1 - x3)}.card := by
  intro x1 hsum
  open Conjectures.Cuts.Task0060321d72e1f4595590e617_aux in
  have hsum' : (0 : ℝ) <
      ∑ x2 ∈ (Finset.range (x1 + 1)).filter Nat.Prime, w x2 * w (x1 - x2) := by
    simpa [w] using hsum
  have hterm : ∀ x2 ∈ (Finset.range (x1 + 1)).filter Nat.Prime,
      0 ≤ w x2 * w (x1 - x2) :=
    fun x2 _ => mul_nonneg (w_nonneg x2) (w_nonneg (x1 - x2))
  obtain ⟨p, hmem, hpos⟩ := (Finset.sum_pos_iff_of_nonneg hterm).mp hsum'
  have hpmem : p ∈ Finset.range (x1 + 1) := Finset.mem_filter.mp hmem |>.1
  obtain ⟨hp, hq⟩ := prime_pair_of_term_pos hpos
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpmem, ⟨hp, hq⟩⟩⟩
