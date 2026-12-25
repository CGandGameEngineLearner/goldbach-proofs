import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagHoriz
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeSum : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → 1 ≤ (∑ i, |e i|) ∧ (∑ i, |e i|) ≤ (u.d : ℤ) ∧ (∃ i, e i = 1 ∨ e i = -1) ∧ (∑ i, |(-e) i|) = (∑ i, |e i|)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → ((Finset.univ.filter (fun i => e i ≠ 0)).card : ℤ) = (∑ i, |e i|)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → |(∑ i, e i)| ≤ (∑ i, |e i|) ∧ (∑ i, e i) ≤ (u.d : ℤ) ∧ -(u.d : ℤ) ≤ (∑ i, e i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q (e + e) x z b = Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b + (∑ i, ((b : ℤ) * e i) • q i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q₁ q₂ : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u), Conjectures.Bsd.ShaAvArenaV2.horizV (q₁ - q₂) x = Conjectures.Bsd.ShaAvArenaV2.horizV q₁ x - Conjectures.Bsd.ShaAvArenaV2.horizV q₂ x ∧ ∀ (e : Fin u.d → ℤ) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), ((b : ℤ) = 0 → Conjectures.Bsd.ShaAvArenaV2.tagV q₁ e x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q₁ x + z))) := by
  classical
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hsumle : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → (∑ i, |e i|) ≤ (u.d : ℤ) :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u e he
    obtain ⟨i, hi⟩ :=
      (Conjectures.Bsd.ShaAvArenaTagHoriz.2.2.2.2 he).2
    have habs1 : |e i| = 1 := by
      rcases hcoord he i with h | h | h
      · rw [h]; norm_num
      · exact absurd h hi
      · rw [h]; norm_num
    refine ⟨?_, hsumle he, ?_, ?_⟩
    · calc (1 : ℤ) = |e i| := habs1.symm
        _ ≤ ∑ j, |e j| :=
            Finset.single_le_sum (fun j _ => abs_nonneg (e j))
              (Finset.mem_univ i)
    · rcases hcoord he i with h | h | h
      · exact ⟨i, Or.inr h⟩
      · exact absurd h hi
      · exact ⟨i, Or.inl h⟩
    · apply Finset.sum_congr rfl
      intro j _
      simp
  · intro u e he
    have h1 : (∑ i, |e i|) =
        ∑ i ∈ Finset.univ.filter (fun i => e i ≠ 0), |e i| := by
      apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hi
      simp [hi]
    rw [h1]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i => e i ≠ 0), |e i|) =
        ∑ _i ∈ Finset.univ.filter (fun i => e i ≠ 0), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hcoord he i with h | h | h
      · rw [h]; norm_num
      · exact absurd h hi
      · rw [h]; norm_num
    rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  · intro u e he
    have habs : |(∑ i, e i)| ≤ ∑ i, |e i| :=
      Finset.abs_sum_le_sum_abs e Finset.univ
    refine ⟨habs, le_trans (le_abs_self _) (le_trans habs (hsumle he)), ?_⟩
    have hneg : -(∑ i, e i) ≤ |(∑ i, e i)| := neg_le_abs _
    linarith [hsumle he]
  · intro u q e x z b
    rw [Conjectures.Bsd.ShaAvArenaTagHoriz.1 q (e + e) x z b,
      Conjectures.Bsd.ShaAvArenaTagHoriz.1 q e x z b]
    have hsum : (∑ i, ((b : ℤ) * (e + e) i) • q i) =
        (∑ i, ((b : ℤ) * e i) • q i) + (∑ i, ((b : ℤ) * e i) • q i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.add_apply, mul_add, add_smul]
    rw [hsum]
    abel
  · intro u q₁ q₂ x
    constructor
    · have hsub : q₁ - q₂ = q₁ + (-q₂) := sub_eq_add_neg q₁ q₂
      rw [hsub, Conjectures.Bsd.ShaAvArenaTagHoriz.2.1 q₁ (-q₂) x,
        (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.1 q₂ x).1]
      abel
    · intro e z b hb
      rw [Conjectures.Bsd.ShaAvArenaTagHoriz.1 q₁ e x z b]
      simp [hb]
