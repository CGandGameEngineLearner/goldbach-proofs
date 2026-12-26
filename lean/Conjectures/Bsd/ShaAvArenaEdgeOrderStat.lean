import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeOrderStat : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → (∀ i, min (e i) (min (f i) (g i)) ≤ e i + f i + g i - min (e i) (min (f i) (g i)) - max (e i) (max (f i) (g i)) ∧ e i + f i + g i - min (e i) (min (f i) (g i)) - max (e i) (max (f i) (g i)) ≤ max (e i) (max (f i) (g i)) ∧ min (e i) (min (f i) (g i)) + (e i + f i + g i - min (e i) (min (f i) (g i)) - max (e i) (max (f i) (g i))) + max (e i) (max (f i) (g i)) = e i + f i + g i) ∧ (∑ i, (e i + f i + g i - min (e i) (min (f i) (g i)) - max (e i) (max (f i) (g i)))) = (∑ i, e i) + (∑ i, f i) + (∑ i, g i) - (∑ i, min (e i) (min (f i) (g i))) - (∑ i, max (e i) (max (f i) (g i)))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e f g he hf hg
  have hpoint : ∀ i, min (e i) (min (f i) (g i)) ≤
        e i + f i + g i - min (e i) (min (f i) (g i)) -
          max (e i) (max (f i) (g i)) ∧
      e i + f i + g i - min (e i) (min (f i) (g i)) -
          max (e i) (max (f i) (g i)) ≤ max (e i) (max (f i) (g i)) ∧
      min (e i) (min (f i) (g i)) +
          (e i + f i + g i - min (e i) (min (f i) (g i)) -
            max (e i) (max (f i) (g i))) +
          max (e i) (max (f i) (g i)) = e i + f i + g i := by
    intro i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rcases hcoord hg i with h'' | h'' | h'' <;>
      rw [h, h', h''] <;> decide
  refine ⟨hpoint, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
