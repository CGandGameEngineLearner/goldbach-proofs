import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeLattice : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ∀ i, (max (e i) (f i) = -1 ∨ max (e i) (f i) = 0 ∨ max (e i) (f i) = 1) ∧ (min (e i) (f i) = -1 ∨ min (e i) (f i) = 0 ∨ min (e i) (f i) = 1) ∧ max (e i) (f i) + min (e i) (f i) = e i + f i ∧ max (e i) (f i) - min (e i) (f i) = |e i - f i| ∧ min (e i) (f i) ≤ e i ∧ e i ≤ max (e i) (f i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, max (e i) (f i)) + (∑ i, min (e i) (f i)) = (∑ i, e i) + (∑ i, f i) ∧ (∑ i, max (e i) (f i)) - (∑ i, min (e i) (f i)) = ∑ i, |e i - f i| ∧ |∑ i, max (e i) (f i)| ≤ (u.d : ℤ) ∧ |∑ i, min (e i) (f i)| ≤ (u.d : ℤ) ∧ (∑ i, |max (e i) (f i)|) ≤ (∑ i, |e i|) + (∑ i, |f i|) ∧ (∑ i, min (e i) (f i)) ≤ ∑ i, e i ∧ (∑ i, e i) ≤ ∑ i, max (e i) (f i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ((∀ i, e i ≤ f i) ↔ (fun i => max (e i) (f i)) = f) ∧ ((∀ i, e i ≤ f i) ↔ (fun i => min (e i) (f i)) = e) ∧ ((∀ i, e i ≤ f i) ∧ (∀ i, f i ≤ e i) ↔ e = f) ∧ ((∑ i, max (e i) (f i)) = ∑ i, f i → ∀ i, e i ≤ f i))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hpoint : ∀ a b : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) →
      (b = -1 ∨ b = 0 ∨ b = 1) →
      (max a b = -1 ∨ max a b = 0 ∨ max a b = 1) ∧
      (min a b = -1 ∨ min a b = 0 ∨ min a b = 1) ∧
      max a b + min a b = a + b ∧ max a b - min a b = |a - b| ∧
      min a b ≤ a ∧ a ≤ max a b ∧ min a b ≤ b ∧ b ≤ max a b ∧
      |max a b| ≤ 1 ∧ |min a b| ≤ 1 ∧ |max a b| ≤ |a| + |b| := by
    intro a b ha hb
    rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;>
      rw [h, h'] <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro u e f he hf i
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -, -⟩ :=
      hpoint (e i) (f i) (hcoord he i) (hcoord hf i)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro u e f he hf
    have hsum : (∑ i, max (e i) (f i)) + (∑ i, min (e i) (f i)) =
        (∑ i, e i) + (∑ i, f i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (hpoint (e i) (f i) (hcoord he i) (hcoord hf i)).2.2.1
    have hdiff : (∑ i, max (e i) (f i)) - (∑ i, min (e i) (f i)) =
        ∑ i, |e i - f i| := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (hpoint (e i) (f i) (hcoord he i) (hcoord hf i)).2.2.2.1
    have hbound_max : |∑ i, max (e i) (f i)| ≤ (u.d : ℤ) := by
      calc |∑ i, max (e i) (f i)| ≤ ∑ i, |max (e i) (f i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin u.d, (1 : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            exact (hpoint (e i) (f i) (hcoord he i)
              (hcoord hf i)).2.2.2.2.2.2.2.2.1
        _ = (u.d : ℤ) := by simp
    have hbound_min : |∑ i, min (e i) (f i)| ≤ (u.d : ℤ) := by
      calc |∑ i, min (e i) (f i)| ≤ ∑ i, |min (e i) (f i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin u.d, (1 : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            exact (hpoint (e i) (f i) (hcoord he i)
              (hcoord hf i)).2.2.2.2.2.2.2.2.2.1
        _ = (u.d : ℤ) := by simp
    have habs : (∑ i, |max (e i) (f i)|) ≤
        (∑ i, |e i|) + (∑ i, |f i|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint (e i) (f i) (hcoord he i)
        (hcoord hf i)).2.2.2.2.2.2.2.2.2.2
    have hle1 : (∑ i, min (e i) (f i)) ≤ ∑ i, e i := by
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint (e i) (f i) (hcoord he i) (hcoord hf i)).2.2.2.2.1
    have hle2 : (∑ i, e i) ≤ ∑ i, max (e i) (f i) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint (e i) (f i) (hcoord he i) (hcoord hf i)).2.2.2.2.2.1
    exact ⟨hsum, hdiff, hbound_max, hbound_min, habs, hle1, hle2⟩
  · intro u e f he hf
    have hmax_iff : (∀ i, e i ≤ f i) ↔ (fun i => max (e i) (f i)) = f := by
      constructor
      · intro h
        funext i
        exact max_eq_right (h i)
      · intro h i
        have h' : max (e i) (f i) = f i := congrFun h i
        have hle := le_max_left (e i) (f i)
        rw [h'] at hle
        exact hle
    have hmin_iff : (∀ i, e i ≤ f i) ↔ (fun i => min (e i) (f i)) = e := by
      constructor
      · intro h
        funext i
        exact min_eq_left (h i)
      · intro h i
        have h' : min (e i) (f i) = e i := congrFun h i
        have hle := min_le_right (e i) (f i)
        rw [h'] at hle
        exact hle
    have hantisym : (∀ i, e i ≤ f i) ∧ (∀ i, f i ≤ e i) ↔ e = f := by
      constructor
      · intro h
        funext i
        exact le_antisymm (h.1 i) (h.2 i)
      · intro h
        subst h
        exact ⟨fun i => le_refl _, fun i => le_refl _⟩
    refine ⟨hmax_iff, hmin_iff, hantisym, ?_⟩
    intro hsum i
    have hzero : (∑ i, (max (e i) (f i) - f i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [hsum]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => max (e i) (f i) - f i)
      (fun i _ => sub_nonneg.mpr (le_max_right (e i) (f i)))).mp hzero
    have hi := hall i (Finset.mem_univ i)
    have hle := le_max_left (e i) (f i)
    linarith [hi, hle]
