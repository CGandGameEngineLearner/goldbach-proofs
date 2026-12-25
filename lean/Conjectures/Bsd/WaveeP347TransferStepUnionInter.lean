import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepUnionInter :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ N : ℕ, (Finset.range N).biUnion s = if N = 0 then ∅ else s (N - 1)) ∧ (∀ N : ℕ, (Finset.Icc 0 N).biUnion s = s N) ∧ (∀ x : ℕ, x ∈ ⋃ n : ℕ, (s n : Set ℕ) ↔ ∃ n : ℕ, x ∈ s n) ∧ (∀ x : ℕ, x ∈ ⋂ n : ℕ, (s n : Set ℕ) ↔ x ∈ s 0) ∧ (∀ m : ℕ, (⋃ n : ℕ, (s (m + n) : Set ℕ)) = ⋃ n : ℕ, (s n : Set ℕ))) := by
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
  refine ⟨fun Nn => ?_, fun Nn => ?_, fun x => ?_, fun x => ?_,
    fun m => ?_⟩
  · cases Nn with
    | zero => simp
    | succ Nn =>
      rw [if_neg (by omega : ¬ (Nn + 1 = 0)), Nat.add_sub_cancel]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hmono i Nn (by
          have := Finset.mem_range.mp hi
          omega) hxi
      · intro hx
        exact Finset.mem_biUnion.mpr
          ⟨Nn, Finset.mem_range.mpr (by omega), hx⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hmono i Nn (Finset.mem_Icc.mp hi).2 hxi
    · intro hx
      exact Finset.mem_biUnion.mpr
        ⟨Nn, Finset.mem_Icc.mpr ⟨Nat.zero_le Nn, le_rfl⟩, hx⟩
  · simp only [Set.mem_iUnion, Finset.mem_coe]
  · simp only [Set.mem_iInter, Finset.mem_coe]
    constructor
    · intro hx
      exact hx 0
    · intro hx n
      exact hmono 0 n (Nat.zero_le n) hx
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨n, hx⟩
      exact ⟨m + n, hx⟩
    · rintro ⟨n, hx⟩
      rcases le_total m n with hmn | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact ⟨k, hx⟩
      · exact ⟨0, by
          simp only [Nat.add_zero]
          exact hmono n m hmn hx⟩
