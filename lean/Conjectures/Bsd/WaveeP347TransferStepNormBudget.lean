import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferStepNormBudget :
    (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ m N : ℕ, 0 < ∏ n ∈ Finset.Ico m (m + N), (Y n).rk ∧ 0 < ∏ n ∈ Finset.Ico m (m + N), ((B' n).restr (s (n + 1) \ s n)).detP ∧ (∏ n ∈ Finset.Ico m (m + N), (Y n).rk) = (∏ n ∈ Finset.Ico m (m + N), ((B' n).restr (s (n + 1) \ s n)).detP)⁻¹ ∧ ((∀ n ∈ Finset.Ico m (m + N), (Y n).rk ≤ 1) → ∏ n ∈ Finset.Ico m (m + N), (Y n).rk ≤ 1) ∧ ((∀ n ∈ Finset.Ico m (m + N), 1 ≤ ((B' n).restr (s (n + 1) \ s n)).detP) → ∏ n ∈ Finset.Ico m (m + N), (Y n).rk ≤ 1) ∧ ((∀ n ∈ Finset.Ico m (m + N), 1 ≤ (Y n).rk) → 1 ≤ ∏ n ∈ Finset.Ico m (m + N), (Y n).rk ∧ ∏ n ∈ Finset.Ico m (m + N), ((B' n).restr (s (n + 1) \ s n)).detP ≤ 1)) := by
  classical
  intro s B' N _ Y h m Nn
  have hrkpos : ∀ n : ℕ, 0 < (Y n).rk := by
    intro n
    apply lt_of_le_of_ne (Conjectures.Bsd.SeedC03.Sheet.Ob.rk_nonneg _)
    intro hrk
    have hnorm := h.norm n
    rw [← hrk, mul_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have hdetpos : ∀ n : ℕ,
      0 < ((B' n).restr (s (n + 1) \ s n)).detP := by
    intro n
    have hnorm := h.norm n
    have hrk := hrkpos n
    nlinarith [hnorm, hrk]
  have hprod : (∏ n ∈ Finset.Ico m (m + Nn),
        ((B' n).restr (s (n + 1) \ s n)).detP) *
      (∏ n ∈ Finset.Ico m (m + Nn), (Y n).rk) = 1 := by
    induction Nn with
    | zero => simp
    | succ Nn ih =>
      rw [show m + (Nn + 1) = (m + Nn) + 1 from by omega,
        Finset.prod_Ico_succ_top (Nat.le_add_right m Nn),
        Finset.prod_Ico_succ_top (Nat.le_add_right m Nn)]
      calc ((∏ n ∈ Finset.Ico m (m + Nn),
              ((B' n).restr (s (n + 1) \ s n)).detP) *
            ((B' (m + Nn)).restr (s (m + Nn + 1) \ s (m + Nn))).detP) *
            ((∏ n ∈ Finset.Ico m (m + Nn), (Y n).rk) * (Y (m + Nn)).rk)
          = ((∏ n ∈ Finset.Ico m (m + Nn),
              ((B' n).restr (s (n + 1) \ s n)).detP) *
            (∏ n ∈ Finset.Ico m (m + Nn), (Y n).rk)) *
            (((B' (m + Nn)).restr (s (m + Nn + 1) \ s (m + Nn))).detP *
            (Y (m + Nn)).rk) := by ring
        _ = 1 := by rw [ih, h.norm (m + Nn), mul_one]
  have hrkprod_pos : 0 < ∏ n ∈ Finset.Ico m (m + Nn), (Y n).rk :=
    Finset.prod_pos (fun n _ => hrkpos n)
  have hdetprod_pos : 0 < ∏ n ∈ Finset.Ico m (m + Nn),
      ((B' n).restr (s (n + 1) \ s n)).detP :=
    Finset.prod_pos (fun n _ => hdetpos n)
  have hinv : (∏ n ∈ Finset.Ico m (m + Nn), (Y n).rk) =
      (∏ n ∈ Finset.Ico m (m + Nn),
        ((B' n).restr (s (n + 1) \ s n)).detP)⁻¹ := by
    have hne : (∏ n ∈ Finset.Ico m (m + Nn),
        ((B' n).restr (s (n + 1) \ s n)).detP) ≠ 0 :=
      ne_of_gt hdetprod_pos
    have hmul := congrArg (fun x : ℝ =>
      (∏ n ∈ Finset.Ico m (m + Nn),
        ((B' n).restr (s (n + 1) \ s n)).detP)⁻¹ * x) hprod
    simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_one] at hmul
    exact hmul
  have hprod_le_one : ∀ (t : Finset ℕ) (f : ℕ → ℝ),
      (∀ n ∈ t, 0 ≤ f n) → (∀ n ∈ t, f n ≤ 1) →
      ∏ n ∈ t, f n ≤ 1 := by
    intro t f hf0 hf1
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have ih' := ih (fun n hn => hf0 n (Finset.mem_insert_of_mem hn))
        (fun n hn => hf1 n (Finset.mem_insert_of_mem hn))
      have hprodnn : 0 ≤ ∏ n ∈ t, f n :=
        Finset.prod_nonneg (fun n hn =>
          hf0 n (Finset.mem_insert_of_mem hn))
      have hmul := mul_le_mul (hf1 a (Finset.mem_insert_self a t)) ih'
        hprodnn (by norm_num : (0 : ℝ) ≤ 1)
      simpa using hmul
  have hone_le_prod : ∀ (t : Finset ℕ) (f : ℕ → ℝ),
      (∀ n ∈ t, 1 ≤ f n) → 1 ≤ ∏ n ∈ t, f n := by
    intro t f hf
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have ih' := ih (fun n hn => hf n (Finset.mem_insert_of_mem hn))
      have ha1 := hf a (Finset.mem_insert_self a t)
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ f a * ∏ n ∈ t, f n :=
            mul_le_mul ha1 ih' (by norm_num) (le_trans (by norm_num) ha1)
  refine ⟨hrkprod_pos, hdetprod_pos, hinv, ?_, ?_, ?_⟩
  · intro hle
    exact hprod_le_one _ _ (fun n _ => le_of_lt (hrkpos n)) hle
  · intro hge
    apply hprod_le_one _ _ (fun n _ => le_of_lt (hrkpos n))
    intro n hn
    have hnorm := h.norm n
    have hle : (Y n).rk ≤
        ((B' n).restr (s (n + 1) \ s n)).detP * (Y n).rk :=
      le_mul_of_one_le_left (le_of_lt (hrkpos n)) (hge n hn)
    rw [hnorm] at hle
    exact hle
  · intro hge
    refine ⟨hone_le_prod _ _ hge, ?_⟩
    apply hprod_le_one _ _ (fun n _ => le_of_lt (hdetpos n))
    intro n hn
    have hnorm := h.norm n
    have hle : ((B' n).restr (s (n + 1) \ s n)).detP ≤
        ((B' n).restr (s (n + 1) \ s n)).detP * (Y n).rk :=
      le_mul_of_one_le_right (le_of_lt (hdetpos n)) (hge n hn)
    rw [hnorm] at hle
    exact hle
