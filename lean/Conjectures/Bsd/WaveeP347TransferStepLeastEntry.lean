import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepLeastEntry :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ x : ℕ, (∃ n : ℕ, x ∈ s n) → ∃! n : ℕ, x ∈ s n ∧ (∀ m : ℕ, m < n → x ∉ s m) ∧ ∀ m : ℕ, n ≤ m → x ∈ s m) ∧ (∀ t : Finset ℕ, (∃ n : ℕ, t ⊆ s n) → ∃! n : ℕ, t ⊆ s n ∧ (∀ m : ℕ, m < n → ¬ t ⊆ s m) ∧ ∀ m : ℕ, n ≤ m → t ⊆ s m) ∧ ∀ t u : Finset ℕ, t ⊆ u → ∀ n m : ℕ, (t ⊆ s n ∧ ∀ k : ℕ, k < n → ¬ t ⊆ s k) → (u ⊆ s m ∧ ∀ k : ℕ, k < m → ¬ u ⊆ s k) → n ≤ m) := by
  classical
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
  have hleast : ∀ P : ℕ → Prop,
      (∀ n : ℕ, P n → ∀ m : ℕ, n ≤ m → P m) → (∃ n : ℕ, P n) →
      ∃! n : ℕ, P n ∧ (∀ m : ℕ, m < n → ¬ P m) ∧
        ∀ m : ℕ, n ≤ m → P m := by
    intro P hP hex
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex,
      fun m hm hPm => absurd (Nat.find_min' hex hPm) (not_le.mpr hm),
      fun m hm => hP _ (Nat.find_spec hex) m hm⟩, ?_⟩
    rintro m ⟨hm, hmin, -⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (Nat.find_min' hex hm) (not_le.mpr hlt)
    · exact hmin _ hgt (Nat.find_spec hex)
  refine ⟨fun x hx => hleast (fun n => x ∈ s n)
      (fun n hn m hnm => hmono n m hnm hn) hx,
    fun t ht => hleast (fun n => t ⊆ s n)
      (fun n hn m hnm => hn.trans (hmono n m hnm)) ht, ?_⟩
  intro t u htu n m hn hm
  by_contra hlt
  push_neg at hlt
  exact hn.2 m hlt ((htu.trans hm.1))
