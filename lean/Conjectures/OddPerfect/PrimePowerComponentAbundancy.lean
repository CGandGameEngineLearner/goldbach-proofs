import Mathlib

theorem Conjectures.OddPerfect.PrimePowerComponentAbundancy : (∀ p a : ℕ, p.Prime → Odd p → 1 ≤ a → p ^ a < ∑ i ∈ Finset.range (a + 1), p ^ i ∧ (∑ i ∈ Finset.range (a + 1), p ^ i) < 2 * p ^ a ∧ (p - 1) * (∑ i ∈ Finset.range (a + 1), p ^ i) + 1 = p ^ (a + 1)) := by
  intro p a hp hodd ha
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have h2 := hp.two_le
    omega
  obtain ⟨r, hr⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
  subst hr
  have key : ∀ a : ℕ, (r + 2) * (∑ i ∈ Finset.range (a + 1), (r + 3) ^ i) + 1
      = (r + 3) ^ (a + 1) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have hpow : (r + 3) ^ (a + 1 + 1) = (r + 3) * (r + 3) ^ (a + 1) := by
        rw [pow_succ]
        ring
      nlinarith [ih, hpow, pow_pos (show 0 < r + 3 by omega) (a + 1)]
  have hident := key a
  have hsum : (∑ i ∈ Finset.range (a + 1), (r + 3) ^ i)
      = (∑ i ∈ Finset.range a, (r + 3) ^ i) + (r + 3) ^ a :=
    Finset.sum_range_succ _ _
  have hpos : 0 < ∑ i ∈ Finset.range a, (r + 3) ^ i :=
    Finset.sum_pos (fun i _ => pow_pos (by omega) i)
      ⟨0, Finset.mem_range.mpr ha⟩
  have hpowpos : 0 < (r + 3) ^ a := pow_pos (by omega) a
  have hpow : (r + 3) ^ (a + 1) = (r + 3) * (r + 3) ^ a := by
    rw [pow_succ]
    ring
  refine ⟨by omega, ?_, by simpa using hident⟩
  by_contra hle
  push_neg at hle
  have hmul := Nat.mul_le_mul_left (r + 2) hle
  nlinarith [hident, hpow, hmul, hpowpos]
