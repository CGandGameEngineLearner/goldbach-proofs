import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeOrthogonal : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, e i * f i) = 0 → (∑ i, (e i + f i) ^ 2) = (∑ i, |e i|) + ∑ i, |f i| ∧ (∑ i, (e i - f i) ^ 2) = (∑ i, |e i|) + ∑ i, |f i| ∧ (∑ i, (e i + f i) ^ 2) = ∑ i, (e i - f i) ^ 2) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, e i * f i) = 0 → (∑ i, |e i|) * (∑ i, |f i|) - (∑ i, e i * f i) ^ 2 = (∑ i, |e i|) * (∑ i, |f i|) ∧ (∑ i, |e i + f i|) + (∑ i, |e i - f i|) = 2 * ((∑ i, |e i|) + (∑ i, |f i|) - ∑ i, |e i * f i|) ∧ (∑ i, |e i|) + (∑ i, |f i|) ≤ 2 * (u.d : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, e i * f i) = 0 → (∑ i, f i * g i) = 0 → (∑ i, g i * e i) = 0 → (∑ i, (e i + f i + g i) ^ 2) = (∑ i, |e i|) + (∑ i, |f i|) + ∑ i, |g i| ∧ (∑ i, (e i + f i + g i) ^ 2) ≤ 3 * (u.d : ℤ) ∧ (∑ i, |e i|) + (∑ i, |f i|) + (∑ i, |g i|) ≤ 3 * (u.d : ℤ))) := by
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
  have hexp : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e f : Fin u.d → ℤ}, IsEdgeV e → IsEdgeV f →
      (∑ i, (e i + f i) ^ 2) =
      (∑ i, |e i|) + (∑ i, |f i|) + 2 * ∑ i, e i * f i ∧
      (∑ i, (e i - f i) ^ 2) =
      (∑ i, |e i|) + (∑ i, |f i|) - 2 * ∑ i, e i * f i := by
    intro u e f he hf
    have h1 : (∑ i, (e i + f i) ^ 2) =
        ∑ i, (|e i| + |f i| + 2 * (e i * f i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    have h2 : (∑ i, (e i - f i) ^ 2) =
        ∑ i, (|e i| + |f i| - 2 * (e i * f i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    constructor
    · rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    · rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro u e f he hf horth
    obtain ⟨h1, h2⟩ := hexp he hf
    rw [horth] at h1 h2
    exact ⟨by linarith [h1], by linarith [h2], by linarith [h1, h2]⟩
  · intro u e f he hf horth
    have hpoint : ∀ i, |e i + f i| + |e i - f i| =
        2 * (|e i| + |f i| - |e i * f i|) := by
      intro i
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    have hsum : (∑ i, |e i + f i|) + (∑ i, |e i - f i|) =
        2 * ((∑ i, |e i|) + (∑ i, |f i|) - ∑ i, |e i * f i|) := by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun i _ => hpoint i), ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact ⟨by rw [horth]; ring, hsum,
      by linarith [hdle he, hdle hf]⟩
  · intro u e f g he hf hg h1 h2 h3
    have hpoint : (∑ i, (e i + f i + g i) ^ 2) =
        ∑ i, (|e i| + |f i| + |g i| +
          2 * (e i * f i + f i * g i + g i * e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with a | a | a <;>
        rcases hcoord hf i with b | b | b <;>
        rcases hcoord hg i with c | c | c <;>
        rw [a, b, c] <;> norm_num
    have hsum : (∑ i, (e i + f i + g i) ^ 2) =
        (∑ i, |e i|) + (∑ i, |f i|) + (∑ i, |g i|) := by
      rw [hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]
      ring
    exact ⟨hsum, by linarith [hsum, hdle he, hdle hf, hdle hg],
      by linarith [hdle he, hdle hf, hdle hg]⟩
