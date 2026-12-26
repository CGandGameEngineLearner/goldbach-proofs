import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeRestriction : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ} (s : Finset (Fin u.d)), Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∑ i ∈ s, |e i|) + (∑ i ∈ sᶜ, |e i|) = ∑ i, |e i| ∧ (∑ i ∈ s, |e i|) ≤ ∑ i, |e i| ∧ (∑ i ∈ s, |e i|) ≤ (s.card : ℤ) ∧ (∑ i ∈ s, (e i) ^ 2) = ∑ i ∈ s, |e i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ} (s : Finset (Fin u.d)), Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i ∈ s, e i * f i) ^ 2 ≤ (∑ i ∈ s, |e i|) * (∑ i ∈ s, |f i|) ∧ |∑ i ∈ s, e i * f i| ≤ (s.card : ℤ) ∧ |∑ i ∈ s, e i * f i| ≤ ∑ i ∈ s, |e i|) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ} (s : Finset (Fin u.d)), Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i ∈ s, e i * f i) + (∑ i ∈ sᶜ, e i * f i) = ∑ i, e i * f i ∧ (∑ i ∈ s, e i) + (∑ i ∈ sᶜ, e i) = ∑ i, e i ∧ (s = ∅ → (∑ i ∈ s, |e i|) = 0 ∧ (∑ i ∈ s, e i * f i) = 0) ∧ (s = Finset.univ → (∑ i ∈ s, |e i|) = ∑ i, |e i|))) := by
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
  have hsq_s : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ} (s : Finset (Fin u.d)), IsEdgeV e →
      (∑ i ∈ s, (e i) ^ 2) = ∑ i ∈ s, |e i| := by
    intro u e s he
    apply Finset.sum_congr rfl
    intro i _
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u e s he
    have hcard : (∑ i ∈ s, |e i|) ≤ (s.card : ℤ) := by
      have h := Finset.sum_le_sum (s := s)
        (f := fun i => |e i|) (g := fun _ => (1 : ℤ))
        (fun i _ => by
          rcases hcoord he i with hh | hh | hh <;> rw [hh] <;> norm_num)
      rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact ⟨Finset.sum_add_sum_compl s (fun i => |e i|),
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => abs_nonneg (e i)), hcard, hsq_s s he⟩
  · intro u e f s he hf
    have hcau : (∑ i ∈ s, e i * f i) ^ 2 ≤
        (∑ i ∈ s, |e i|) * (∑ i ∈ s, |f i|) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s e f
      rwa [hsq_s s he, hsq_s s hf] at h
    have habs1 : |∑ i ∈ s, e i * f i| ≤ (s.card : ℤ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h := Finset.sum_le_sum (s := s)
        (f := fun i => |e i * f i|) (g := fun _ => (1 : ℤ))
        (fun i _ => by
          rcases hcoord he i with hh | hh | hh <;>
            rcases hcoord hf i with hh' | hh' | hh' <;>
            rw [hh, hh'] <;> norm_num)
      rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have habs2 : |∑ i ∈ s, e i * f i| ≤ ∑ i ∈ s, |e i| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      apply Finset.sum_le_sum
      intro i _
      rcases hcoord he i with hh | hh | hh <;>
        rcases hcoord hf i with hh' | hh' | hh' <;>
        rw [hh, hh'] <;> norm_num
    exact ⟨hcau, habs1, habs2⟩
  · intro u e f s he hf
    exact ⟨Finset.sum_add_sum_compl s (fun i => e i * f i),
      Finset.sum_add_sum_compl s (fun i => e i),
      fun hs => by rw [hs]; simp,
      fun hs => by rw [hs]⟩
