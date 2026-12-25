import Mathlib
import Conjectures.Bsd.ClosureShaAvSfRestV1

theorem Conjectures.Bsd.ShaAvSfActivationBandLedge : (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.SfActivationBandLedge) := by
  have hcard : ∀ (j k : ℕ), Nat.card (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k) ≤ k := by
    intro j k
    let f : Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k → Fin k :=
      fun i => ⟨j - i.1.val, i.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : j - a.1.val = j - b.1.val := congrArg Fin.val hab
      have ha : a.1.val < j := a.1.isLt
      have hb : b.1.val < j := b.1.isLt
      exact Subtype.ext (Fin.ext (by omega))
    calc
      Nat.card (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k)
          ≤ Nat.card (Fin k) := Nat.card_le_card_of_injective f hf
      _ = k := Nat.card_fin k
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro r0 k N x y d hr0 hk _ hxy
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul : r0 * (x.val : ℝ) ≤ r0 * ((y.val : ℝ) + d * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hxy hr0.le
    have hdiv : r0 * (x.val : ℝ) / (k : ℝ) ≤ r0 * ((y.val : ℝ) + d * (k : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_right hmul hk'.le
    have hrhs : r0 * ((y.val : ℝ) + d * (k : ℝ)) / (k : ℝ) =
        r0 * (y.val : ℝ) / (k : ℝ) + r0 * d := by
      field_simp [hk'.ne']
    linarith
  · intro k j L _ hj hkj
    have hj' : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hc : (Nat.card (Conjectures.Bsd.ShaAvSfRestV1.ArchAct.tailIdx j k) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (hcard j k)
    exact le_trans (div_le_div_of_nonneg_right hc hj'.le) hkj
  · intro L C0 tail dSq hL hC0 _ htail hdSq hC0L
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : tail * (2 * C0) ^ 2 ≤ (2 / L ^ 3) * (2 * C0) ^ 2 :=
      mul_le_mul_of_nonneg_right htail (sq_nonneg _)
    have h2 : (2 / L ^ 3) * (2 * C0) ^ 2 = (8 * C0 ^ 2) / L ^ 3 := by ring
    have h3 : (8 * C0 ^ 2) / L ^ 3 ≤ L / L ^ 3 :=
      div_le_div_of_nonneg_right hC0L (pow_nonneg hL.le 3)
    have h4 : L / L ^ 3 = (1 / L) ^ 2 := by
      field_simp [hL.ne']
    linarith
