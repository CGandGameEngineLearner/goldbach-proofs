import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepActiveCount :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ m Nn : ℕ, ((Finset.range Nn).filter (fun i => (s (m + i + 1) \ s (m + i)).Nonempty)).card ≤ (s (m + Nn)).card - (s m).card ∧ ((s (m + Nn)).card = (s m).card ↔ ∀ i : ℕ, i < Nn → s (m + i + 1) = s (m + i))) := by
  classical
  intro s B' N _ Y h m Nn
  have hsum : (s (m + Nn)).card = (s m).card +
      ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      rw [show m + (Nn + 1) = m + Nn + 1 from by omega,
        Finset.sum_range_succ]
      have hc := Finset.card_sdiff_add_card (s (m + Nn + 1)) (s (m + Nn))
      rw [Finset.union_eq_left.mpr (h.mono (m + Nn))] at hc
      omega
  constructor
  · have hle : ((Finset.range Nn).filter
        (fun i => (s (m + i + 1) \ s (m + i)).Nonempty)).card ≤
        ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (s (m + i + 1) \ s (m + i)).Nonempty
      · rw [if_pos hi]
        exact Finset.card_pos.mpr hi
      · rw [if_neg hi]
        exact Nat.zero_le _
    omega
  · constructor
    · intro heq i hi
      have hsum0 : (∑ i ∈ Finset.range Nn,
          (s (m + i + 1) \ s (m + i)).card) = 0 := by omega
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Nat.zero_le _)).mp hsum0 i (Finset.mem_range.mpr hi)
      have hempty : s (m + i + 1) \ s (m + i) = ∅ :=
        Finset.card_eq_zero.mp hterm
      apply Finset.Subset.antisymm _ (h.mono (m + i))
      intro x hx
      by_contra hxnot
      have hmem : x ∈ s (m + i + 1) \ s (m + i) :=
        Finset.mem_sdiff.mpr ⟨hx, hxnot⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · intro hall
      have hsum0 : (∑ i ∈ Finset.range Nn,
          (s (m + i + 1) \ s (m + i)).card) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hall i (Finset.mem_range.mp hi)]
        simp
      omega
