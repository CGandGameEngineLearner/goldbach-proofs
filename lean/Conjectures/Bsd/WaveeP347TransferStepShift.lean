import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepShift :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ k : ℕ, Conjectures.Bsd.LowerWaveEV1.TransferStepData (fun n => s (n + k)) (fun n => B' (n + k)) N (fun n => Y (n + k)) ∧ (fun n => s (n + 0)) = s ∧ (fun n => B' (n + 0)) = B' ∧ (fun n => Y (n + 0)) = Y ∧ (∀ l : ℕ, (fun n => s (n + (k + l))) = (fun n => (fun m => s (m + l)) (n + k))) ∧ (∀ m Nn : ℕ, (∏ n ∈ Finset.Ico m (m + Nn), (Y (n + k)).rk) = ∏ n ∈ Finset.Ico (m + k) (m + k + Nn), (Y n).rk) ∧ (∀ m Nn : ℕ, (∏ n ∈ Finset.Ico m (m + Nn), ((B' (n + k)).restr (s (n + 1 + k) \ s (n + k))).detP) = ∏ n ∈ Finset.Ico (m + k) (m + k + Nn), ((B' n).restr (s (n + 1) \ s n)).detP) ∧ ∀ m Nn : ℕ, (s (m + Nn + k)).card = (s (m + k)).card + ∑ n ∈ Finset.Ico m (m + Nn), (s (n + 1 + k) \ s (n + k)).card) := by
  classical
  intro s B' N _ Y h k
  have hshift : Conjectures.Bsd.LowerWaveEV1.TransferStepData
      (fun n => s (n + k)) (fun n => B' (n + k)) N (fun n => Y (n + k)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have hm := h.mono (n + k)
      rwa [show n + k + 1 = n + 1 + k from by omega] at hm
    · intro n
      have hv := h.valid (n + k)
      rwa [show n + k + 1 = n + 1 + k from by omega] at hv
    · intro n
      have hp := h.posDef (n + k)
      rwa [show n + k + 1 = n + 1 + k from by omega] at hp
    · intro n
      exact h.diag (n + k)
    · intro n
      have hn := h.norm (n + k)
      rwa [show n + k + 1 = n + 1 + k from by omega] at hn
  have hprod : ∀ (f : ℕ → ℝ) (m Nn : ℕ),
      (∏ n ∈ Finset.Ico m (m + Nn), f (n + k)) =
        ∏ n ∈ Finset.Ico (m + k) (m + k + Nn), f n := by
    intro f m Nn
    rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
    have h1 : m + Nn - m = Nn := by omega
    have h2 : m + k + Nn - (m + k) = Nn := by omega
    rw [h1, h2]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    omega
  have hmono : ∀ m n : ℕ, m ≤ n → s m ⊆ s n := by
    intro m n hmn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show m + (t + 1) = m + t + 1 from by omega]
      exact ih.trans (h.mono (m + t))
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
  refine ⟨hshift, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext n; simp
  · funext n; simp
  · funext n; simp
  · intro l
    funext n
    congr 1
    omega
  · intro m Nn
    exact hprod (fun n => (Y n).rk) m Nn
  · intro m Nn
    have heq : (∏ n ∈ Finset.Ico m (m + Nn),
        ((B' (n + k)).restr (s (n + 1 + k) \ s (n + k))).detP) =
        ∏ n ∈ Finset.Ico m (m + Nn),
          ((B' (n + k)).restr (s (n + k + 1) \ s (n + k))).detP := by
      apply Finset.prod_congr rfl
      intro n _
      rw [show n + 1 + k = n + k + 1 from by omega]
    rw [heq]
    exact hprod (fun n => ((B' n).restr (s (n + 1) \ s n)).detP) m Nn
  · intro m Nn
    have h1 := hsum (m + k) Nn
    rw [Finset.sum_Ico_eq_sum_range]
    have h2 : m + Nn - m = Nn := by omega
    rw [h2]
    have h3 : m + Nn + k = m + k + Nn := by omega
    rw [h3, h1]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show m + k + i + 1 = m + i + 1 + k from by omega,
      show m + k + i = m + i + k from by omega]
