import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeGram : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → 0 ≤ (∑ i, |e i|) * (∑ i, |f i|) - (∑ i, e i * f i) ^ 2 ∧ (∑ i, |e i|) * (∑ i, |f i|) - (∑ i, e i * f i) ^ 2 ≤ (∑ i, |e i|) * (∑ i, |f i|) ∧ (∑ i, e i * f i) ^ 2 ≤ (∑ i, |e i|) * (∑ i, |f i|) ∧ |∑ i, e i * f i| ≤ (u.d : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, e i * f i) = ∑ i, f i * e i ∧ (f = e → (∑ i, |e i|) * (∑ i, |f i|) - (∑ i, e i * f i) ^ 2 = 0 ∧ (∑ i, e i * f i) = ∑ i, |e i|) ∧ (f = (fun i => -e i) → (∑ i, |e i|) * (∑ i, |f i|) - (∑ i, e i * f i) ^ 2 = 0 ∧ (∑ i, e i * f i) = -∑ i, |e i|)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, e i * f i) ^ 2 + (∑ i, f i * g i) ^ 2 + (∑ i, g i * e i) ^ 2 ≤ (∑ i, |e i|) * (∑ i, |f i|) + (∑ i, |f i|) * (∑ i, |g i|) + (∑ i, |g i|) * (∑ i, |e i|) ∧ |∑ i, e i * f i| ≤ (u.d : ℤ) ∧ |∑ i, f i * g i| ≤ (u.d : ℤ) ∧ |∑ i, g i * e i| ≤ (u.d : ℤ))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hsqabs : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, (e i) ^ 2) = ∑ i, |e i| := by
    intro u e he
    apply Finset.sum_congr rfl
    intro i _
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  have hdle : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, |e i|) ≤ (u.d : ℤ) := by
    intro u e he
    obtain ⟨-, h, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    exact h
  have hcau : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e f : Fin u.d → ℤ}, IsEdgeV e → IsEdgeV f →
      (∑ i, e i * f i) ^ 2 ≤ (∑ i, |e i|) * (∑ i, |f i|) ∧
      |∑ i, e i * f i| ≤ (u.d : ℤ) := by
    intro u e f he hf
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e f
    rw [hsqabs he, hsqabs hf] at h
    have habs : |∑ i, e i * f i| ≤ ∑ i, |e i| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum
      intro i _
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rw [hh, hh'] <;> norm_num
    exact ⟨h, le_trans habs (hdle he)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u e f he hf
    obtain ⟨h1, h2⟩ := hcau he hf
    have hnn : (0 : ℤ) ≤ (∑ i, e i * f i) ^ 2 := sq_nonneg _
    exact ⟨by linarith [h1], by linarith [hnn], h1, h2⟩
  · intro u e f he hf
    have hsym : (∑ i, e i * f i) = ∑ i, f i * e i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨hsym, fun hh => ?_, fun hh => ?_⟩
    · rw [hh]
      have hsum : (∑ i, e i * e i) = ∑ i, |e i| := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
      refine ⟨by rw [hsum]; ring, hsum⟩
    · have hsum : (∑ i, e i * f i) = -∑ i, |e i| := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hfi : f i = -e i := by rw [hh]
        rw [hfi]
        rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
      have hfab : (∑ i, |f i|) = ∑ i, |e i| := by
        apply Finset.sum_congr rfl
        intro i _
        have hfi : f i = -e i := by rw [hh]
        rw [hfi, abs_neg]
      exact ⟨by rw [hsum, hfab]; ring, hsum⟩
  · intro u e f g he hf hg
    obtain ⟨h1, a1⟩ := hcau he hf
    obtain ⟨h2, a2⟩ := hcau hf hg
    obtain ⟨h3, a3⟩ := hcau hg he
    exact ⟨by linarith [h1, h2, h3], a1, a2, a3⟩
