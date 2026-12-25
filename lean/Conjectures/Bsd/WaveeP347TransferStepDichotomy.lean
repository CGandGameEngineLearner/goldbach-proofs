import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepDichotomy :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ k : ℕ, s (n + k) = s n) ∨ (∀ K : ℕ, ∃ n : ℕ, K < (s n).card)) := by
  intro s B' N _ Y h
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 from by omega]
      exact ih.trans (h.mono (m + k))
  by_cases hex : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → s (n + 1) = s n
  · obtain ⟨N0, hN0⟩ := hex
    left
    refine ⟨N0, ?_⟩
    intro n hn k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 from by omega,
        hN0 (n + k) (by omega), ih]
  · right
    push_neg at hex
    have hstep : ∀ N0 : ℕ, ∃ n : ℕ, N0 ≤ n ∧ (s n).card < (s (n + 1)).card := by
      intro N0
      obtain ⟨n, hn, hne⟩ := hex N0
      refine ⟨n, hn, ?_⟩
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨h.mono n, fun he => hne he.symm⟩
    intro K
    induction K with
    | zero =>
      obtain ⟨n, _, hn⟩ := hstep 0
      exact ⟨n + 1, by omega⟩
    | succ K ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, hlt⟩ := hstep n
      have hcard : (s n).card ≤ (s m).card :=
        Finset.card_le_card (hmono n m hm)
      exact ⟨m + 1, by omega⟩
