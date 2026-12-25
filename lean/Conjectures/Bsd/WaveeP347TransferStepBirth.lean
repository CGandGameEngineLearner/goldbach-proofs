import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepBirth :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ x n : ℕ, x ∈ s n → x ∉ s 0 → ∃! i : ℕ, i < n ∧ x ∈ s (i + 1) \ s i ∧ (∀ m : ℕ, m ≤ i → x ∉ s m) ∧ (∀ m : ℕ, i < m → x ∈ s m)) := by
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
  intro x n hx hx0
  have hex : ∀ n : ℕ, x ∈ s n → ∃ i : ℕ, i < n ∧ x ∈ s (i + 1) \ s i ∧
      ∀ m : ℕ, m ≤ i → x ∉ s m := by
    intro n
    induction n with
    | zero => intro hx; exact absurd hx hx0
    | succ n ih =>
      intro hx
      by_cases hxn : x ∈ s n
      · obtain ⟨i, hi, hmem, hmin⟩ := ih hxn
        exact ⟨i, by omega, hmem, hmin⟩
      · exact ⟨n, by omega, Finset.mem_sdiff.mpr ⟨hx, hxn⟩,
          fun m hm hxm => hxn (hmono m n hm hxm)⟩
  obtain ⟨i, hi, hmem, hmin⟩ := hex n hx
  refine ⟨i, ⟨hi, hmem, hmin, fun m hm =>
    hmono (i + 1) m hm (Finset.mem_sdiff.mp hmem).1⟩, ?_⟩
  intro j hj
  obtain ⟨_, hjmem, hjmin, _⟩ := hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmin (j + 1) hlt (Finset.mem_sdiff.mp hjmem).1
  · exact hjmin (i + 1) hlt (Finset.mem_sdiff.mp hmem).1
