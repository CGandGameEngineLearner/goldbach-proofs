import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeMetric : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, |(e - f) i|) = ∑ i, |(f - e) i| ∧ (∑ i, |(e - f) i|) ≤ (∑ i, |(e - g) i|) + (∑ i, |(g - f) i|) ∧ (0 : ℤ) ≤ ∑ i, |(e - f) i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∃ k : ℤ, (∑ i, |e i|) + (∑ i, |f i|) = (∑ i, |(e - f) i|) + 2 * k) ∧ (∃ k : ℤ, (∑ i, |(e - f) i|) + (∑ i, |(e + f) i|) = 2 * k) ∧ (∑ i, |(e - f) i|) + (∑ i, (e i * f i + |e i * f i|)) = (∑ i, |e i|) + (∑ i, |f i|) ∧ (∑ i, |(e + f) i|) + (∑ i, (|e i * f i| - e i * f i)) = (∑ i, |e i|) + (∑ i, |f i|)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, |(e - f) i|) ≤ (∑ i, |e i|) + (∑ i, |f i|) ∧ |(∑ i, |e i|) - (∑ i, |f i|)| ≤ ∑ i, |(e - f) i| ∧ (∑ i, |(e - f) i|) ≤ 2 * (u.d : ℤ))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro u e f g he hf hg
    have hsym : (∑ i, |(e - f) i|) = ∑ i, |(f - e) i| := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      rw [← abs_neg (e i - f i)]
      congr 1
      ring
    have htri : (∑ i, |(e - f) i|) ≤
        (∑ i, |(e - g) i|) + (∑ i, |(g - f) i|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [Pi.sub_apply]
      have h : e i - f i = (e i - g i) + (g i - f i) := by ring
      rw [h]
      exact abs_add_le _ _
    exact ⟨hsym, htri, Finset.sum_nonneg fun i _ => abs_nonneg _⟩
  · intro u e f he hf
    have hid1 : (∑ i, |(e - f) i|) +
        (∑ i, (e i * f i + |e i * f i|)) =
        (∑ i, |e i|) + (∑ i, |f i|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rw [hh, hh'] <;> norm_num
    have hid2 : (∑ i, |(e + f) i|) +
        (∑ i, (|e i * f i| - e i * f i)) =
        (∑ i, |e i|) + (∑ i, |f i|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply]
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rw [hh, hh'] <;> norm_num
    have heven1 : Even ((∑ i, |e i|) + (∑ i, |f i|) -
        ∑ i, |(e - f) i|) := by
      have h : (∑ i, |e i|) + (∑ i, |f i|) - ∑ i, |(e - f) i| =
          ∑ i, (e i * f i + |e i * f i|) := by linarith [hid1]
      rw [h]
      apply Finset.even_sum
      intro i _
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rw [hh, hh'] <;> decide
    obtain ⟨k1, hk1⟩ := heven1
    have heven2 : Even ((∑ i, |(e - f) i|) + ∑ i, |(e + f) i|) := by
      have h : (∑ i, |(e - f) i|) + ∑ i, |(e + f) i| =
          ∑ i, (|(e - f) i| + |(e + f) i|) := by
        rw [Finset.sum_add_distrib]
      rw [h]
      apply Finset.even_sum
      intro i _
      simp only [Pi.sub_apply, Pi.add_apply]
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rw [hh, hh'] <;> decide
    obtain ⟨k2, hk2⟩ := heven2
    exact ⟨⟨k1, by linarith [hk1]⟩, ⟨k2, by linarith [hk2]⟩, hid1, hid2⟩
  · intro u e f he hf
    have hle : (∑ i, |(e - f) i|) ≤ (∑ i, |e i|) + (∑ i, |f i|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [Pi.sub_apply]
      exact abs_sub (e i) (f i)
    have hrev : |(∑ i, |e i|) - (∑ i, |f i|)| ≤
        ∑ i, |(e - f) i| := by
      have h1 : (∑ i, |e i|) - (∑ i, |f i|) ≤ ∑ i, |(e - f) i| := by
        have h : (∑ i, |e i|) - (∑ i, |f i|) =
            ∑ i, (|e i| - |f i|) := by
          rw [Finset.sum_sub_distrib]
        rw [h]
        apply Finset.sum_le_sum
        intro i _
        simp only [Pi.sub_apply]
        have := abs_sub_abs_le_abs_sub (e i) (f i)
        linarith [le_abs_self (|e i| - |f i|), this]
      have h2 : -((∑ i, |e i|) - (∑ i, |f i|)) ≤
          ∑ i, |(e - f) i| := by
        have h : -((∑ i, |e i|) - (∑ i, |f i|)) =
            ∑ i, (|f i| - |e i|) := by
          rw [Finset.sum_sub_distrib]
          ring
        rw [h]
        apply Finset.sum_le_sum
        intro i _
        simp only [Pi.sub_apply]
        have h3 := abs_sub_abs_le_abs_sub (f i) (e i)
        have h4 : |f i - e i| = |e i - f i| := by
          rw [← abs_neg (f i - e i)]
          congr 1
          ring
        linarith [le_abs_self (|f i| - |e i|), h3, h4.le]
      exact abs_le.mpr ⟨by linarith [h2], h1⟩
    obtain ⟨-, hd_e, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 he
    obtain ⟨-, hd_f, -, -⟩ := Conjectures.Bsd.ShaAvArenaEdgeSum.1 hf
    exact ⟨hle, hrev, by linarith [hle, hd_e, hd_f]⟩
