import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepAverage : (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ m Nn : ℕ, 0 < Nn → (∃ i : ℕ, i < Nn ∧ Nn * (s (m + i + 1) \ s (m + i)).card ≤ (s (m + Nn)).card - (s m).card ∧ ∀ j : ℕ, j < Nn → (s (m + i + 1) \ s (m + i)).card ≤ (s (m + j + 1) \ s (m + j)).card) ∧ (∃ i : ℕ, i < Nn ∧ (s (m + Nn)).card - (s m).card ≤ Nn * (s (m + i + 1) \ s (m + i)).card ∧ ∀ j : ℕ, j < Nn → (s (m + j + 1) \ s (m + j)).card ≤ (s (m + i + 1) \ s (m + i)).card) ∧ (s (m + Nn)).card = (s m).card + ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card) := by
  intro s B' N _ Y h m Nn hN
  have hmono : ∀ i : ℕ, s (m + i) ⊆ s (m + i + 1) := by
    intro i
    simpa [Nat.add_assoc] using h.mono (m + i)
  have htel : ∀ n : ℕ, (s (m + n)).card = (s m).card +
      ∑ i ∈ Finset.range n, (s (m + i + 1) \ s (m + i)).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : s (m + n) ⊆ s (m + n + 1) := hmono n
      have hcard : (s (m + n + 1) \ s (m + n)).card + (s (m + n)).card =
          (s (m + n + 1)).card := by
        have h := Finset.card_sdiff_add_card_eq_card hsub
        simpa [Nat.add_comm] using h
      have hstep : (s (m + (n + 1))).card =
          (s (m + n)).card + (s (m + n + 1) \ s (m + n)).card := by
        have h1 : (s (m + n + 1)).card =
            (s (m + n + 1) \ s (m + n)).card + (s (m + n)).card := by omega
        have h2 : m + (n + 1) = m + n + 1 := by omega
        rw [h2, h1, Nat.add_comm]
      rw [hstep, ih, Finset.sum_range_succ]
      ring
  have hsum : (s (m + Nn)).card - (s m).card =
      ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
    rw [htel Nn]
    omega
  have hne : (Finset.range Nn).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hN)
  let f : ℕ → ℕ := fun i => (s (m + i + 1) \ s (m + i)).card
  obtain ⟨imin, himin_mem, himin⟩ := Finset.exists_min_image (Finset.range Nn) f hne
  obtain ⟨imax, himax_mem, himax⟩ := Finset.exists_max_image (Finset.range Nn) f hne
  have himin_lt : imin < Nn := Finset.mem_range.mp himin_mem
  have himax_lt : imax < Nn := Finset.mem_range.mp himax_mem
  have hmin_le : Nn * f imin ≤ ∑ i ∈ Finset.range Nn, f i := by
    calc Nn * f imin = ∑ i ∈ Finset.range Nn, f imin := by
          rw [Finset.sum_const, Finset.card_range]; simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Finset.range Nn, f i := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact himin j (Finset.mem_range.mpr (Finset.mem_range.mp hj))
  have hmax_ge : ∑ i ∈ Finset.range Nn, f i ≤ Nn * f imax := by
    calc ∑ i ∈ Finset.range Nn, f i ≤ ∑ i ∈ Finset.range Nn, f imax := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact himax j (Finset.mem_range.mpr (Finset.mem_range.mp hj))
      _ = Nn * f imax := by rw [Finset.sum_const, Finset.card_range]; simp [Nat.mul_comm]
  refine ⟨⟨imin, himin_lt, ?_, ?_⟩, ⟨imax, himax_lt, ?_, ?_⟩, htel Nn⟩
  · rw [hsum]
    exact hmin_le
  · intro j hj
    exact himin j (Finset.mem_range.mpr hj)
  · rw [hsum]
    exact hmax_ge
  · intro j hj
    exact himax j (Finset.mem_range.mpr hj)
