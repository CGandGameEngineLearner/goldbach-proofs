import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeHammingTriangle : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → ∀ i, |e i - f i| ≤ |e i - g i| + |g i - f i| ∧ |e i - f i| ≤ 2 ∧ |e i - f i| ≤ (e i - f i) ^ 2 ∧ (e i - f i) ^ 2 ≤ 2 * |e i - f i| ∧ Even (|e i - f i| + |f i - g i| + |g i - e i|) ∧ |e i - f i| + |f i - g i| + |g i - e i| ≤ 4) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, |e i - f i|) ≤ (∑ i, |e i - g i|) + ∑ i, |g i - f i| ∧ (∑ i, |f i - g i|) ≤ (∑ i, |f i - e i|) + ∑ i, |e i - g i| ∧ (∑ i, |e i - f i|) = ∑ i, |f i - e i| ∧ (∑ i, |e i - e i|) = 0 ∧ (∑ i, |e i - f i|) ≤ 2 * (u.d : ℤ)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → Even ((∑ i, |e i - f i|) + (∑ i, |f i - g i|) + ∑ i, |g i - e i|) ∧ ((∑ i, |e i - f i|) + (∑ i, |f i - g i|) + ∑ i, |g i - e i|) ≤ 4 * (u.d : ℤ) ∧ (∑ i, |e i - f i|) ≤ ∑ i, (e i - f i) ^ 2 ∧ (∑ i, (e i - f i) ^ 2) ≤ 2 * ∑ i, |e i - f i|)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hpoint : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e f g : Fin u.d → ℤ}, IsEdgeV e → IsEdgeV f → IsEdgeV g → ∀ i,
      |e i - f i| ≤ |e i - g i| + |g i - f i| ∧ |e i - f i| ≤ 2 ∧
      |e i - f i| ≤ (e i - f i) ^ 2 ∧ (e i - f i) ^ 2 ≤ 2 * |e i - f i| ∧
      Even (|e i - f i| + |f i - g i| + |g i - e i|) ∧
      |e i - f i| + |f i - g i| + |g i - e i| ≤ 4 := by
    intro u e f g he hf hg i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rcases hcoord hg i with h'' | h'' | h'' <;>
      rw [h, h', h''] <;> decide
  refine ⟨fun he hf hg i => hpoint he hf hg i, ?_, ?_⟩
  · intro u e f g he hf hg
    have htri : (∑ i, |e i - f i|) ≤
        (∑ i, |e i - g i|) + ∑ i, |g i - f i| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint he hf hg i).1
    have htri2 : (∑ i, |f i - g i|) ≤
        (∑ i, |f i - e i|) + ∑ i, |e i - g i| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint hf hg he i).1
    have hsym : (∑ i, |e i - f i|) = ∑ i, |f i - e i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_sub_comm]
    have hself : (∑ i, |e i - e i|) = 0 := by simp
    have hbound : (∑ i, |e i - f i|) ≤ 2 * (u.d : ℤ) := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (f := fun i => |e i - f i|) (g := fun _ => (2 : ℤ))
        (fun i _ => (hpoint he hf hg i).2.1)
      simp [Finset.sum_const, Finset.card_univ] at h
      linarith [h]
    exact ⟨htri, htri2, hsym, hself, hbound⟩
  · intro u e f g he hf hg
    have heven : Even ((∑ i, |e i - f i|) + (∑ i, |f i - g i|) +
        ∑ i, |g i - e i|) := by
      have h : (∑ i, |e i - f i|) + (∑ i, |f i - g i|) +
          ∑ i, |g i - e i| =
          ∑ i, (|e i - f i| + |f i - g i| + |g i - e i|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [h]
      apply Finset.even_sum
      intro i _
      exact (hpoint he hf hg i).2.2.2.2.1
    have hbound : ((∑ i, |e i - f i|) + (∑ i, |f i - g i|) +
        ∑ i, |g i - e i|) ≤ 4 * (u.d : ℤ) := by
      have hsum : (∑ i, (|e i - f i| + |f i - g i| + |g i - e i|)) ≤
          ∑ _i : Fin u.d, (4 : ℤ) :=
        Finset.sum_le_sum (fun i _ => (hpoint he hf hg i).2.2.2.2.2)
      have h : (∑ i, |e i - f i|) + (∑ i, |f i - g i|) +
          ∑ i, |g i - e i| =
          ∑ i, (|e i - f i| + |f i - g i| + |g i - e i|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [h]
      simp [Finset.sum_const, Finset.card_univ] at hsum
      linarith [hsum]
    have hle1 : (∑ i, |e i - f i|) ≤ ∑ i, (e i - f i) ^ 2 :=
      Finset.sum_le_sum (fun i _ => (hpoint he hf hg i).2.2.1)
    have hle2 : (∑ i, (e i - f i) ^ 2) ≤ 2 * ∑ i, |e i - f i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => (hpoint he hf hg i).2.2.2.1)
    exact ⟨heven, hbound, hle1, hle2⟩
