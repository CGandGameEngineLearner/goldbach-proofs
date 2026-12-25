import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepEventualBounded :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n = s N) ↔ (∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B)) ∧ ((∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B) → ∃ N : ℕ, (∀ n : ℕ, N ≤ n → s n = s N) ∧ (∀ n : ℕ, s n ⊆ s N) ∧ ∀ x : ℕ, (∃ n : ℕ, x ∈ s n) ↔ x ∈ s N)) := by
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
  have key : ∀ k m : ℕ, (∀ n : ℕ, (s n).card ≤ (s m).card + k) →
      ∃ N0 : ℕ, m ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → s n = s N0 := by
    intro k
    induction k with
    | zero =>
      intro m hk
      refine ⟨m, le_rfl, fun n hn => ?_⟩
      have hle : (s n).card ≤ (s m).card := by
        have := hk n
        omega
      exact (Finset.eq_of_subset_of_card_le (hmono m n hn) hle).symm
    | succ k ih =>
      intro m hk
      by_cases hex : ∃ n : ℕ, m ≤ n ∧ s n ≠ s m
      · obtain ⟨n, hmn, hne⟩ := hex
        have hlt : (s m).card < (s n).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hmono m n hmn, fun heq => hne heq.symm⟩)
        obtain ⟨N0, hN0, hconst⟩ := ih n (fun n' => by
          have := hk n'
          omega)
        exact ⟨N0, hmn.trans hN0, hconst⟩
      · push_neg at hex
        exact ⟨m, le_rfl, fun n hn => hex n hn⟩
  have hbounded : (∃ B : ℕ, ∀ n : ℕ, (s n).card ≤ B) →
      ∃ N0 : ℕ, (∀ n : ℕ, N0 ≤ n → s n = s N0) ∧
        (∀ n : ℕ, s n ⊆ s N0) ∧
        ∀ x : ℕ, (∃ n : ℕ, x ∈ s n) ↔ x ∈ s N0 := by
    rintro ⟨B, hB⟩
    obtain ⟨N0, -, hconst⟩ := key B 0 (fun n => by
      have := hB n
      omega)
    refine ⟨N0, hconst, fun n => ?_, fun x => ?_⟩
    · rcases le_total n N0 with hn | hn
      · exact hmono n N0 hn
      · rw [hconst n hn]
    · constructor
      · rintro ⟨n, hx⟩
        rcases le_total n N0 with hn | hn
        · exact hmono n N0 hn hx
        · rwa [hconst n hn] at hx
      · intro hx
        exact ⟨N0, hx⟩
  refine ⟨⟨fun hEv => ?_, fun hBd => ?_⟩, hbounded⟩
  · obtain ⟨N0, hconst⟩ := hEv
    refine ⟨(s N0).card, fun n => ?_⟩
    rcases le_total n N0 with hn | hn
    · exact Finset.card_le_card (hmono n N0 hn)
    · rw [hconst n hn]
  · obtain ⟨N0, hconst, -, -⟩ := hbounded hBd
    exact ⟨N0, hconst⟩
