import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgePair : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ∀ i, ((e + f) i = -2 ∨ (e + f) i = -1 ∨ (e + f) i = 0 ∨ (e + f) i = 1 ∨ (e + f) i = 2) ∧ |(e + f) i| ≤ 2 ∧ |(e - f) i| ≤ 2 ∧ (e i * f i = -1 ∨ e i * f i = 0 ∨ e i * f i = 1)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, |(e + f) i|) ≤ (∑ i, |e i|) + (∑ i, |f i|) ∧ (∑ i, |(e - f) i|) ≤ (∑ i, |e i|) + (∑ i, |f i|) ∧ |(∑ i, e i * f i)| ≤ (∑ i, |e i|) ∧ |(∑ i, e i * f i)| ≤ (u.d : ℤ) ∧ (∑ i, (e + f) i) = (∑ i, e i) + (∑ i, f i) ∧ (∑ i, (e - f) i) = (∑ i, e i) - (∑ i, f i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ((∀ i, e i = 0 ∨ f i = 0) → (∑ i, |(e + f) i|) = (∑ i, |e i|) + (∑ i, |f i|) ∧ (∑ i, e i * f i) = 0) ∧ (e + f = 0 → f = -e ∧ (∑ i, |(e - f) i|) = 2 * (∑ i, |e i|)) ∧ (e = f → (∑ i, e i * f i) = (∑ i, |e i|)))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro u e f he hf i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      simp [Pi.add_apply, Pi.sub_apply, h, h']
  · intro u e f he hf
    have hinner : |(∑ i, e i * f i)| ≤ (∑ i, |e i|) := by
      calc |(∑ i, e i * f i)| ≤ ∑ i, |e i * f i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |e i| := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            calc |e i| * |f i| ≤ |e i| * 1 :=
                  mul_le_mul_of_nonneg_left (hf.1 i) (abs_nonneg _)
              _ = |e i| := mul_one _
    refine ⟨?_, ?_, hinner, ?_, ?_, ?_⟩
    · calc (∑ i, |(e + f) i|) ≤ ∑ i, (|e i| + |f i|) := by
            apply Finset.sum_le_sum
            intro i _
            simp only [Pi.add_apply]
            exact abs_add_le _ _
        _ = (∑ i, |e i|) + (∑ i, |f i|) := Finset.sum_add_distrib
    · calc (∑ i, |(e - f) i|) ≤ ∑ i, (|e i| + |f i|) := by
            apply Finset.sum_le_sum
            intro i _
            simp only [Pi.sub_apply]
            exact abs_sub _ _
        _ = (∑ i, |e i|) + (∑ i, |f i|) := Finset.sum_add_distrib
    · exact le_trans hinner (Conjectures.Bsd.ShaAvArenaEdgeSum.1 he).2.1
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.add_apply]
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.sub_apply]
  · intro u e f he hf
    refine ⟨?_, ?_, ?_⟩
    · intro hdisj
      constructor
      · rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rcases hdisj i with h | h <;> simp [Pi.add_apply, h]
      · apply Finset.sum_eq_zero
        intro i _
        rcases hdisj i with h | h <;> simp [h]
    · intro hsum
      have hfe : f = -e := by
        have h := congrArg (fun g => g - e) hsum
        have e1 : e + f - e = f := by abel
        rw [e1] at h
        rw [h, zero_sub]
      refine ⟨hfe, ?_⟩
      rw [hfe, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.sub_apply, Pi.neg_apply, ← two_mul, abs_mul]
    · intro hef
      subst hef
      apply Finset.sum_congr rfl
      intro i _
      rcases hcoord he i with h | h | h <;> simp [h]
