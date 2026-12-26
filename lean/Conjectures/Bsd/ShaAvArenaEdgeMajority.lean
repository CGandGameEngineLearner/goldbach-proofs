import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeMajority : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → ∀ i, (max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = -1 ∨ max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = 0 ∨ max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = 1) ∧ min (min (e i) (f i)) (g i) ≤ max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) ∧ max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) ≤ max (max (e i) (f i)) (g i) ∧ (e i = f i → max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = e i) ∧ (e i = g i → max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = e i) ∧ (f i = g i → max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = f i) ∧ max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = max (min (e i) (g i)) (min (max (e i) (g i)) (f i))) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∑ i, max (min (e i) (f i)) (min (max (e i) (f i)) (g i))) + (∑ i, min (min (e i) (f i)) (g i)) + (∑ i, max (max (e i) (f i)) (g i)) = (∑ i, e i) + (∑ i, f i) + (∑ i, g i) ∧ |∑ i, max (min (e i) (f i)) (min (max (e i) (f i)) (g i))| ≤ (u.d : ℤ) ∧ (∑ i, |max (min (e i) (f i)) (min (max (e i) (f i)) (g i))|) ≤ (u.d : ℤ) ∧ (∑ i, min (min (e i) (f i)) (g i)) ≤ ∑ i, max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) ∧ (∑ i, max (min (e i) (f i)) (min (max (e i) (f i)) (g i))) ≤ ∑ i, max (max (e i) (f i)) (g i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → ∀ i, (2 ≤ e i + f i + g i → max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = 1) ∧ (e i + f i + g i ≤ -2 → max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = -1) ∧ (max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = 1 → 1 ≤ e i + f i + g i) ∧ (max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = -1 → e i + f i + g i ≤ -1) ∧ (e i + f i + g i = 0 → max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = 0) ∧ (max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) = 0 → -1 ≤ e i + f i + g i ∧ e i + f i + g i ≤ 1))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have hpoint : ∀ a b c : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) →
      (b = -1 ∨ b = 0 ∨ b = 1) → (c = -1 ∨ c = 0 ∨ c = 1) →
      (max (min a b) (min (max a b) c) = -1 ∨
        max (min a b) (min (max a b) c) = 0 ∨
        max (min a b) (min (max a b) c) = 1) ∧
      min (min a b) c ≤ max (min a b) (min (max a b) c) ∧
      max (min a b) (min (max a b) c) ≤ max (max a b) c ∧
      (a = b → max (min a b) (min (max a b) c) = a) ∧
      (a = c → max (min a b) (min (max a b) c) = a) ∧
      (b = c → max (min a b) (min (max a b) c) = b) ∧
      max (min a b) (min (max a b) c) =
        max (min a c) (min (max a c) b) ∧
      max (min a b) (min (max a b) c) + min (min a b) c +
        max (max a b) c = a + b + c ∧
      |max (min a b) (min (max a b) c)| ≤ 1 ∧
      (2 ≤ a + b + c → max (min a b) (min (max a b) c) = 1) ∧
      (a + b + c ≤ -2 → max (min a b) (min (max a b) c) = -1) ∧
      (max (min a b) (min (max a b) c) = 1 → 1 ≤ a + b + c) ∧
      (max (min a b) (min (max a b) c) = -1 → a + b + c ≤ -1) ∧
      (a + b + c = 0 → max (min a b) (min (max a b) c) = 0) ∧
      (max (min a b) (min (max a b) c) = 0 →
        -1 ≤ a + b + c ∧ a + b + c ≤ 1) := by
    intro a b c ha hb hc
    rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;>
      rcases hc with h'' | h'' | h'' <;> rw [h, h', h''] <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro u e f g he hf hg i
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -, -, -, -⟩ :=
      hpoint (e i) (f i) (g i) (hcoord he i) (hcoord hf i) (hcoord hg i)
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro u e f g he hf hg
    have hsum : (∑ i, max (min (e i) (f i)) (min (max (e i) (f i)) (g i))) +
        (∑ i, min (min (e i) (f i)) (g i)) +
        (∑ i, max (max (e i) (f i)) (g i)) =
        (∑ i, e i) + (∑ i, f i) + (∑ i, g i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact (hpoint (e i) (f i) (g i) (hcoord he i) (hcoord hf i)
        (hcoord hg i)).2.2.2.2.2.2.2.1
    have habs_sum : (∑ i, |max (min (e i) (f i))
        (min (max (e i) (f i)) (g i))|) ≤ (u.d : ℤ) := by
      calc (∑ i, |max (min (e i) (f i)) (min (max (e i) (f i)) (g i))|) ≤
            ∑ _i : Fin u.d, (1 : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            exact (hpoint (e i) (f i) (g i) (hcoord he i) (hcoord hf i)
              (hcoord hg i)).2.2.2.2.2.2.2.2.1
        _ = (u.d : ℤ) := by simp
    have hbound : |∑ i, max (min (e i) (f i))
        (min (max (e i) (f i)) (g i))| ≤ (u.d : ℤ) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) habs_sum
    have hle1 : (∑ i, min (min (e i) (f i)) (g i)) ≤
        ∑ i, max (min (e i) (f i)) (min (max (e i) (f i)) (g i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint (e i) (f i) (g i) (hcoord he i) (hcoord hf i)
        (hcoord hg i)).2.1
    have hle2 : (∑ i, max (min (e i) (f i))
        (min (max (e i) (f i)) (g i))) ≤
        ∑ i, max (max (e i) (f i)) (g i) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hpoint (e i) (f i) (g i) (hcoord he i) (hcoord hf i)
        (hcoord hg i)).2.2.1
    exact ⟨hsum, hbound, habs_sum, hle1, hle2⟩
  · intro u e f g he hf hg i
    obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6⟩ :=
      hpoint (e i) (f i) (g i) (hcoord he i) (hcoord hf i) (hcoord hg i)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
