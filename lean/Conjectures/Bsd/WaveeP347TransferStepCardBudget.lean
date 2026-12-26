import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepCardBudget :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → (∀ m N C : ℕ, (∀ i : ℕ, i < N → (s (m + i + 1) \ s (m + i)).card ≤ C) → (s (m + N)).card ≤ (s m).card + N * C) ∧ (∀ m N c : ℕ, (∀ i : ℕ, i < N → c ≤ (s (m + i + 1) \ s (m + i)).card) → (s m).card + N * c ≤ (s (m + N)).card) ∧ (∀ m N : ℕ, (∀ i : ℕ, i < N → (s (m + i + 1) \ s (m + i)).card = 0) → s (m + N) = s m) ∧ ∀ m N C : ℕ, (∀ i : ℕ, i < N → (s (m + i + 1) \ s (m + i)).card ≤ C) → (s (m + N)).card - (s m).card ≤ N * C) := by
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
  have hsum : ∀ m Nn : ℕ, (s (m + Nn)).card = (s m).card +
      ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card := by
    intro m Nn
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      rw [show m + (Nn + 1) = m + Nn + 1 from by omega,
        Finset.sum_range_succ]
      have hc := Finset.card_sdiff_add_card (s (m + Nn + 1)) (s (m + Nn))
      rw [Finset.union_eq_left.mpr (h.mono (m + Nn))] at hc
      omega
  have hupper : ∀ m Nn C : ℕ,
      (∀ i : ℕ, i < Nn → (s (m + i + 1) \ s (m + i)).card ≤ C) →
      (s (m + Nn)).card ≤ (s m).card + Nn * C := by
    intro m Nn C hC
    have hle : (∑ i ∈ Finset.range Nn,
        (s (m + i + 1) \ s (m + i)).card) ≤ Nn * C := by
      calc (∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card)
          ≤ ∑ _i ∈ Finset.range Nn, C :=
            Finset.sum_le_sum (fun i hi =>
              hC i (Finset.mem_range.mp hi))
        _ = Nn * C := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have := hsum m Nn
    omega
  refine ⟨hupper, ?_, ?_, fun m Nn C hC => by
    have := hupper m Nn C hC
    omega⟩
  · intro m Nn c hc
    have hge : Nn * c ≤ ∑ i ∈ Finset.range Nn,
        (s (m + i + 1) \ s (m + i)).card := by
      calc Nn * c = ∑ _i ∈ Finset.range Nn, c := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range Nn, (s (m + i + 1) \ s (m + i)).card :=
            Finset.sum_le_sum (fun i hi =>
              hc i (Finset.mem_range.mp hi))
    have := hsum m Nn
    omega
  · intro m Nn hzero
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      have hstep : s (m + Nn + 1) = s (m + Nn) := by
        apply Finset.Subset.antisymm _ (h.mono (m + Nn))
        intro x hx
        by_contra hxnot
        have hmem : x ∈ s (m + Nn + 1) \ s (m + Nn) :=
          Finset.mem_sdiff.mpr ⟨hx, hxnot⟩
        have hempty : s (m + Nn + 1) \ s (m + Nn) = ∅ :=
          Finset.card_eq_zero.mp (hzero Nn (Nat.lt_succ_self Nn))
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem
      have ih' := ih (fun i hi => hzero i (Nat.lt_succ_of_lt hi))
      rw [show m + (Nn + 1) = m + Nn + 1 from by omega, hstep, ih']
