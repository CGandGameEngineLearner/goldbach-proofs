import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeTriple : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → ∀ i, (e i * f i * g i = -1 ∨ e i * f i * g i = 0 ∨ e i * f i * g i = 1) ∧ (e i * f i * g i) ^ 2 = |e i * f i * g i| ∧ (e i * f i * g i ≠ 0 ↔ e i ≠ 0 ∧ f i ≠ 0 ∧ g i ≠ 0) ∧ e i * f i * g i = g i * e i * f i) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, (e i * f i * g i) ^ 2) = ∑ i, |e i * f i * g i| ∧ |∑ i, e i * f i * g i| ≤ ∑ i, |e i * f i * g i| ∧ |∑ i, e i * f i * g i| ≤ ∑ i, |e i| ∧ |∑ i, e i * f i * g i| ≤ (u.d : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, e i * f i * g i) ^ 2 ≤ (∑ i, |e i|) * (∑ i, |f i * g i|) ∧ (∃ k : ℤ, (∑ i, |e i * f i * g i|) = (∑ i, e i * f i * g i) + 2 * k) ∧ (∑ i, e i * f i * g i) = ∑ i, g i * e i * f i)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hsqabs : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, (e i) ^ 2) = ∑ i, |e i| := by
    intro u e he
    apply Finset.sum_congr rfl
    intro i _
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u e f g he hf hg i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rcases hcoord hg i with h'' | h'' | h'' <;>
      rw [h, h', h''] <;> norm_num
  · intro u e f g he hf hg
    have h1 : (∑ i, (e i * f i * g i) ^ 2) = ∑ i, |e i * f i * g i| := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rcases hcoord hg i with h'' | h'' | h'' <;>
        rw [h, h', h''] <;> norm_num
    have habs : |∑ i, e i * f i * g i| ≤ ∑ i, |e i * f i * g i| :=
      Finset.abs_sum_le_sum_abs _ _
    have hle_e : (∑ i, |e i * f i * g i|) ≤ ∑ i, |e i| := by
      apply Finset.sum_le_sum
      intro i _
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rcases hcoord hg i with h'' | h'' | h'' <;>
        rw [h, h', h''] <;> norm_num
    obtain ⟨-, hd_e, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    exact ⟨h1, habs, le_trans habs hle_e,
      le_trans (le_trans habs hle_e) hd_e⟩
  · intro u e f g he hf hg
    have hcau := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e
      (fun i => f i * g i)
    have hfg : (∑ i, (f i * g i) ^ 2) = ∑ i, |f i * g i| := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord hf i with h | h | h <;>
        rcases hcoord hg i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    rw [hsqabs he, hfg] at hcau
    have heven : Even ((∑ i, |e i * f i * g i|) -
        ∑ i, e i * f i * g i) := by
      have h : (∑ i, |e i * f i * g i|) - ∑ i, e i * f i * g i =
          ∑ i, (|e i * f i * g i| - e i * f i * g i) := by
        rw [Finset.sum_sub_distrib]
      rw [h]
      apply Finset.even_sum
      intro i _
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rcases hcoord hg i with hh'' | hh'' | hh'' <;>
        rw [hh, hh', hh''] <;> decide
    obtain ⟨k, hk⟩ := heven
    refine ⟨?_, ⟨k, by linarith [hk]⟩, ?_⟩
    · have hsum : (∑ i, e i * (f i * g i)) = ∑ i, e i * f i * g i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum] at hcau
      exact hcau
    · apply Finset.sum_congr rfl
      intro i _
      ring
