import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeWeighted : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ} (w : Fin u.d → ℤ), Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → |(∑ i, w i * e i)| ≤ ∑ i, |w i| ∧ |(∑ i, w i * e i)| ≤ ∑ i, |w i| * |e i| ∧ (∑ i, w i * (e i) ^ 2) = ∑ i, w i * |e i| ∧ |(∑ i, w i * (e i) ^ 2)| ≤ ∑ i, |w i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ} (w : Fin u.d → ℤ), Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 0 ≤ w i) → |(∑ i, w i * e i)| ≤ ∑ i, w i ∧ (∑ i, w i * |e i|) ≤ ∑ i, w i ∧ -(∑ i, w i) ≤ ∑ i, w i * e i ∧ (∑ i, w i * e i) ≤ ∑ i, w i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ} (w : Fin u.d → ℤ) (c : ℤ), Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, (c * w i) * e i) = c * (∑ i, w i * e i) ∧ |(∑ i, (c * w i) * e i)| ≤ |c| * (∑ i, |w i|) ∧ (∑ i, w i * (-e) i) = -(∑ i, w i * e i) ∧ |(∑ i, w i * (-e) i)| = |(∑ i, w i * e i)|)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hbound : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ} (w : Fin u.d → ℤ), IsEdgeV e →
      |(∑ i, w i * e i)| ≤ ∑ i, |w i| := by
    intro u e w he
    calc |(∑ i, w i * e i)| ≤ ∑ i, |w i * e i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| := by
          apply Finset.sum_le_sum
          intro i _
          rcases hcoord he i with h | h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro u e w he
    have hsq : (∑ i, w i * (e i) ^ 2) = ∑ i, w i * |e i| := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
    refine ⟨hbound w he, ?_, hsq, ?_⟩
    · calc |(∑ i, w i * e i)| ≤ ∑ i, |w i * e i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |w i| * |e i| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul]
    · rw [hsq]
      calc |(∑ i, w i * |e i|)| ≤ ∑ i, |(w i * |e i|)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |w i| := by
            apply Finset.sum_le_sum
            intro i _
            rcases hcoord he i with h | h | h <;> rw [h] <;> simp
  · intro u e w he hw
    have habs : (∑ i, |w i|) = ∑ i, w i := by
      apply Finset.sum_congr rfl
      intro i _
      exact abs_of_nonneg (hw i)
    have h1 : |(∑ i, w i * e i)| ≤ ∑ i, w i := by
      rw [← habs]
      exact hbound w he
    have h2 : (∑ i, w i * |e i|) ≤ ∑ i, w i := by
      apply Finset.sum_le_sum
      intro i _
      rcases hcoord he i with h | h | h <;> rw [h] <;> simp [hw i]
    have h3 := abs_le.mp h1
    exact ⟨h1, h2, h3.1, h3.2⟩
  · intro u e w c he
    have hscale : (∑ i, (c * w i) * e i) = c * (∑ i, w i * e i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hneg : (∑ i, w i * (-e) i) = -(∑ i, w i * e i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.neg_apply, mul_neg]
    refine ⟨hscale, ?_, hneg, by rw [hneg, abs_neg]⟩
    rw [hscale, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound w he) (abs_nonneg c)
