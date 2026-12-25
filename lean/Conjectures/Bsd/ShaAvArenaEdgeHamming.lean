import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeHamming : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, |(e - f) i|) ≤ ∑ i, ((e - f) i) ^ 2 ∧ (∑ i, ((e - f) i) ^ 2) ≤ 2 * (∑ i, |(e - f) i|) ∧ (∑ i, |(e + f) i|) ≤ ∑ i, ((e + f) i) ^ 2 ∧ (∑ i, ((e + f) i) ^ 2) ≤ 2 * (∑ i, |(e + f) i|)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ((∑ i, |(e - f) i|) = 0 ↔ e = f) ∧ ((∑ i, |(e + f) i|) = 0 ↔ e = -f) ∧ (e ≠ f → 1 ≤ ∑ i, |(e - f) i|) ∧ (e ≠ -f → 1 ≤ ∑ i, |(e + f) i|)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, |(e - f) i|) + (∑ i, |(e + f) i|) = 2 * (∑ i, max |e i| |f i|) ∧ (∑ i, max |e i| |f i|) ≤ (∑ i, |e i|) + (∑ i, |f i|) ∧ (∑ i, |e i|) ≤ ∑ i, max |e i| |f i| ∧ (∑ i, |f i|) ≤ ∑ i, max |e i| |f i|)) := by
  classical
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro u e f he hf
    have hle1 : ∀ i, |(e - f) i| ≤ ((e - f) i) ^ 2 := by
      intro i
      simp only [Pi.sub_apply]
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    have hle2 : ∀ i, ((e - f) i) ^ 2 ≤ 2 * |(e - f) i| := by
      intro i
      simp only [Pi.sub_apply]
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    have hle3 : ∀ i, |(e + f) i| ≤ ((e + f) i) ^ 2 := by
      intro i
      simp only [Pi.add_apply]
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    have hle4 : ∀ i, ((e + f) i) ^ 2 ≤ 2 * |(e + f) i| := by
      intro i
      simp only [Pi.add_apply]
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    refine ⟨Finset.sum_le_sum fun i _ => hle1 i, ?_,
      Finset.sum_le_sum fun i _ => hle3 i, ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hle2 i
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hle4 i
  · intro u e f he hf
    have hiff1 : (∑ i, |(e - f) i|) = 0 ↔ e = f := by
      constructor
      · intro hsum
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => abs_nonneg ((e - f) i))).mp hsum
        funext i
        have hi := h i (Finset.mem_univ i)
        rw [abs_eq_zero] at hi
        simp only [Pi.sub_apply, sub_eq_zero] at hi
        exact hi
      · intro h
        rw [h]
        simp
    have hiff2 : (∑ i, |(e + f) i|) = 0 ↔ e = -f := by
      constructor
      · intro hsum
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => abs_nonneg ((e + f) i))).mp hsum
        funext i
        have hi := h i (Finset.mem_univ i)
        rw [abs_eq_zero] at hi
        simp only [Pi.add_apply] at hi
        simp only [Pi.neg_apply]
        exact eq_neg_of_add_eq_zero_left hi
      · intro h
        rw [h]
        simp
    refine ⟨hiff1, hiff2, ?_, ?_⟩
    · intro hne
      by_contra hlt
      push_neg at hlt
      have h0 : (0 : ℤ) ≤ ∑ i, |(e - f) i| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      have hzero : (∑ i, |(e - f) i|) = 0 := by omega
      exact hne (hiff1.mp hzero)
    · intro hne
      by_contra hlt
      push_neg at hlt
      have h0 : (0 : ℤ) ≤ ∑ i, |(e + f) i| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      have hzero : (∑ i, |(e + f) i|) = 0 := by omega
      exact hne (hiff2.mp hzero)
  · intro u e f he hf
    have hmax : (∑ i, |(e - f) i|) + (∑ i, |(e + f) i|) =
        2 * (∑ i, max |e i| |f i|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, Pi.add_apply]
      rcases hcoord he i with h | h | h <;>
        rcases hcoord hf i with h' | h' | h' <;>
        rw [h, h'] <;> norm_num
    refine ⟨hmax, ?_, ?_, ?_⟩
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    · apply Finset.sum_le_sum
      intro i _
      exact le_max_left _ _
    · apply Finset.sum_le_sum
      intro i _
      exact le_max_right _ _
