import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepGeometry : (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ n : ℕ, Disjoint (s n) (s (n + 1) \ s n)) ∧ (∀ n : ℕ, (s (n + 1)).card = (s n).card + (s (n + 1) \ s n).card) ∧ (∀ n i j : ℕ, i ≠ j → B' n i j = 0) ∧ (∀ n : ℕ, s (n + 1) = s n → s (n + 1) \ s n = ∅) ∧ (∀ n : ℕ, (s (n + 1) \ s n).Nonempty → (s n).card < (s (n + 1)).card)) := by
  intro s B' N _ Y h
  have h1 : ∀ n : ℕ, Disjoint (s n) (s (n + 1) \ s n) := by
    intro n
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have h2 : ∀ n : ℕ, (s (n + 1)).card = (s n).card + (s (n + 1) \ s n).card := by
    intro n
    have hsub := h.mono n
    have hunion : s (n + 1) = s n ∪ (s (n + 1) \ s n) := by
      ext x
      constructor
      · intro hx
        by_cases hx' : x ∈ s n
        · exact Finset.mem_union.mpr (Or.inl hx')
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hx'⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hsub hx
        · exact (Finset.mem_sdiff.mp hx).1
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint (h1 n)]
  have h3 : ∀ n i j : ℕ, i ≠ j → B' n i j = 0 := by
    intro n i j hij
    exact h.diag n hij
  have h4 : ∀ n : ℕ, s (n + 1) = s n → s (n + 1) \ s n = ∅ := by
    intro n hn
    rw [hn, Finset.sdiff_self]
  have h5 : ∀ n : ℕ, (s (n + 1) \ s n).Nonempty → (s n).card < (s (n + 1)).card := by
    intro n hne
    have hc := h2 n
    have hp : 0 < (s (n + 1) \ s n).card := Finset.card_pos.mpr hne
    omega
  exact ⟨h1, h2, h3, h4, h5⟩

