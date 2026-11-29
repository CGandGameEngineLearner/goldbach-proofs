import Mathlib

namespace Conjectures.Cuts.Task2effa942ccc7cc39de69597b_aux

/-- In a column of a 0/1 matrix, one of the two value classes holds at least half the rows. -/
private lemma exists_majority {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ (R : Finset (Fin n)) (b : ℝ), (b = 0 ∨ b = 1) ∧ (∀ i ∈ R, f i = b) ∧ n ≤ 2 * R.card := by
  classical
  set s : Finset (Fin n) := Finset.univ.filter (fun i => f i = 1) with hs
  set t : Finset (Fin n) := Finset.univ.filter (fun i => ¬ f i = 1) with ht
  have hsum : s.card + t.card = n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => f i = 1)
    simpa [hs, ht, Fintype.card_fin] using h
  have htz : ∀ i ∈ t, f i = 0 := by
    intro i hi
    have hni : ¬ f i = 1 := (Finset.mem_filter.mp hi).2
    rcases hf i with h0 | h1
    · exact h0
    · exact absurd h1 hni
  rcases le_total n (2 * s.card) with h | h
  · refine ⟨s, 1, Or.inr rfl, ?_, h⟩
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  · refine ⟨t, 0, Or.inl rfl, htz, ?_⟩
    omega

end Conjectures.Cuts.Task2effa942ccc7cc39de69597b_aux

-- adapted from the accepted proof of L-log-rank-cut-8749c018722085a6b3c5c6e5
theorem Conjectures.Cuts.Task2effa942ccc7cc39de69597b :
    ∀ (x1 : ℝ), (11 : ℝ) ≤ x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (0 : ℕ) < x4 → x4 ≤ (1000 : ℕ) → (∀ (x9 : Fin x3) (x10 : Fin x4), x5 x9 x10 = (0 : ℝ) ∨ x5 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → ∃ (x11 : Finset (Fin x3)) (x12 : Finset (Fin x4)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x5 x14 x16 = x13) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  intro x1 hx1 x3 x4 x5 _ hx4 hx4le hb hr
  classical
  open Conjectures.Cuts.Task2effa942ccc7cc39de69597b_aux in
  obtain ⟨j0⟩ : Nonempty (Fin x4) := ⟨⟨0, hx4⟩⟩
  obtain ⟨R, b, _hb01, hRmem, hR2⟩ :=
    exists_majority (fun i : Fin x3 => x5 i j0) (fun i => hb i j0)
  refine ⟨R, {j0}, b, ?_, ?_⟩
  · intro i hi j hj
    have hjeq : j = j0 := Finset.mem_singleton.mp hj
    rw [hjeq]
    exact hRmem i hi
  · have hRr : (x3 : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast hR2
    have hx4r : (x4 : ℝ) ≤ 1000 := by exact_mod_cast hx4le
    have hr1 : (1 : ℝ) ≤ (x5.rank : ℝ) := by exact_mod_cast hr
    have hp : (1 : ℝ) ≤ (x5.rank : ℝ).rpow (49999 / 100000) :=
      Real.one_le_rpow hr1 (by norm_num)
    have he : (11 : ℝ) ≤ x1 * (x5.rank : ℝ).rpow (49999 / 100000) := by
      have h := mul_le_mul hx1 hp (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ x1)
      linarith
    have h2e : Real.rpow (2 : ℝ) 11 ≤ Real.rpow (2 : ℝ) (x1 * (x5.rank : ℝ).rpow (49999 / 100000)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    have h211 : Real.rpow (2 : ℝ) 11 = 2048 := by norm_num [Real.rpow_natCast]
    have h2000 : (2000 : ℝ) ≤ Real.rpow (2 : ℝ) (x1 * (x5.rank : ℝ).rpow (49999 / 100000)) := by
      linarith [h2e, h211]
    have hcard : (({j0} : Finset (Fin x4)).card : ℝ) = 1 := by simp
    have hstep1 : (x3 : ℝ) * (x4 : ℝ) ≤ (2 * (R.card : ℝ)) * 1000 :=
      mul_le_mul hRr hx4r (by positivity) (by positivity)
    have hstep2 : (2 * (R.card : ℝ)) * 1000 ≤
        (R.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (x5.rank : ℝ).rpow (49999 / 100000)) := by
      have h2 : (2 * (R.card : ℝ)) * 1000 = (R.card : ℝ) * 2000 := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h2000 (Nat.cast_nonneg _)
    calc (x3 : ℝ) * (x4 : ℝ)
        ≤ (2 * (R.card : ℝ)) * 1000 := hstep1
      _ ≤ (R.card : ℝ) *
            Real.rpow (2 : ℝ) (x1 * (x5.rank : ℝ).rpow (49999 / 100000)) := hstep2
      _ = (R.card : ℝ) * (({j0} : Finset (Fin x4)).card : ℝ) *
            Real.rpow (2 : ℝ) (x1 * (x5.rank : ℝ).rpow (49999 / 100000)) := by rw [hcard]; ring
