import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeMoment : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, (e i) ^ 2) = ∑ i, |e i| ∧ 1 ≤ (∑ i, (e i) ^ 2) ∧ (∑ i, (e i) ^ 2) ≤ (u.d : ℤ) ∧ (∑ i, (e i) ^ 3) = ∑ i, e i ∧ (∑ i, (e i) ^ 4) = ∑ i, |e i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, ((e - f) i) ^ 2) + 2 * (∑ i, e i * f i) = (∑ i, |e i|) + (∑ i, |f i|) ∧ (∑ i, ((e + f) i) ^ 2) = (∑ i, |e i|) + (∑ i, |f i|) + 2 * (∑ i, e i * f i) ∧ (∑ i, ((e - f) i) ^ 2) + (∑ i, ((e + f) i) ^ 2) = 2 * ((∑ i, |e i|) + (∑ i, |f i|))) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i, e i) ^ 2 ≤ (∑ i, |e i|) ^ 2 ∧ (∑ i, |e i|) ^ 2 ≤ (u.d : ℤ) ^ 2 ∧ (∑ i, e i) ^ 2 ≤ (u.d : ℤ) ^ 2 ∧ (∑ i, (e i) ^ 2) ≤ (u.d : ℤ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hsq : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, (e i) ^ 2) = ∑ i, |e i| := by
    intro u e he
    apply Finset.sum_congr rfl
    intro i _
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u e he
    obtain ⟨h1, h2, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    have hcube : (∑ i, (e i) ^ 3) = ∑ i, e i := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
    have hfour : (∑ i, (e i) ^ 4) = ∑ i, |e i| := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
    exact ⟨hsq he, by rw [hsq he]; exact h1, by rw [hsq he]; exact h2,
      hcube, hfour⟩
  · intro u e f he hf
    have hsub : (∑ i, ((e - f) i) ^ 2) + 2 * (∑ i, e i * f i) =
        (∑ i, |e i|) + (∑ i, |f i|) := by
      have hpt : (∑ i, (((e - f) i) ^ 2 + 2 * (e i * f i))) =
          ∑ i, (|e i| + |f i|) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.sub_apply]
        rcases hcoord he i with h | h | h <;>
          rcases hcoord hf i with h' | h' | h' <;>
          rw [h, h'] <;> norm_num
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using hpt
    have hadd : (∑ i, ((e + f) i) ^ 2) =
        (∑ i, |e i|) + (∑ i, |f i|) + 2 * (∑ i, e i * f i) := by
      have hpt : (∑ i, ((e + f) i) ^ 2) =
          ∑ i, (|e i| + |f i| + 2 * (e i * f i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply]
        rcases hcoord he i with h | h | h <;>
          rcases hcoord hf i with h' | h' | h' <;>
          rw [h, h'] <;> norm_num
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using hpt
    exact ⟨hsub, hadd, by linarith [hsub, hadd]⟩
  · intro u e he
    obtain ⟨h1, h2, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    have habs : |(∑ i, e i)| ≤ ∑ i, |e i| :=
      Finset.abs_sum_le_sum_abs e Finset.univ
    have hS0 : (0 : ℤ) ≤ ∑ i, |e i| := by linarith [h1]
    have hd0 : (0 : ℤ) ≤ (u.d : ℤ) := Int.natCast_nonneg u.d
    have hsq1 : (∑ i, e i) ^ 2 ≤ (∑ i, |e i|) ^ 2 := by
      have hle := abs_le.mp habs
      nlinarith [sq_nonneg ((∑ i, |e i|) - (∑ i, e i)),
        sq_nonneg ((∑ i, |e i|) + (∑ i, e i)), hle.1, hle.2, hS0]
    have hsq2 : (∑ i, |e i|) ^ 2 ≤ (u.d : ℤ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2)
        (show (0 : ℤ) ≤ (u.d : ℤ) + (∑ i, |e i|) by linarith [hd0, hS0])]
    refine ⟨hsq1, hsq2, le_trans hsq1 hsq2, ?_⟩
    rw [hsq he]
    nlinarith [h1, h2, hsq2, hd0]
