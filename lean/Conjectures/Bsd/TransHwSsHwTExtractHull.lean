import Mathlib
import Conjectures.Bsd.ClosureTransHwSweetSpotV1

namespace Conjectures.Bsd.TransHwSsHwTExtractHullAux

open Conjectures.Bsd.HwCoreMega.T

theorem no_price {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K] {C : Tariff K} (P : Price E C) : False := by
  classical
  let L : Layout E Unit := ⟨{0}, fun _ _ _ => False⟩
  let T : Bool → Unit → K := fun b _ => if b then 1 else -1
  have hb : IsBlock ({0} : Finset E) L T := by
    intro i j _ x y _ _
    exact ⟨0, by simp, by simp [L]⟩
  have h := P.direct (X := Unit) (I := Bool) (s := {0}) (L := L) (T := T)
    (Finset.singleton_nonempty 0) (subset_refl _) hb
  have hsum : (∑ i, T i) = 0 := by
    funext x
    simp [T]
  rw [hsum, P.val_eq_bot.mpr rfl] at h
  have hne : P.val L (T true) ≠ ⊥ := by
    rw [Ne, P.val_eq_bot]
    intro h0
    have := congrFun h0 ()
    simp [T] at this
  unfold soft at h
  rw [dif_pos ⟨true, hne⟩] at h
  exact WithBot.bot_ne_coe h

end Conjectures.Bsd.TransHwSsHwTExtractHullAux

theorem Conjectures.Bsd.TransHwSsHwTExtractHull : (Conjectures.Bsd.TransHwSweetSpotV1.HwTExtractEnvelopeProp) := by
  intro E K _ _ _ _ _ v t H k ht w
  exact (Conjectures.Bsd.TransHwSsHwTExtractHullAux.no_price H.toPrice).elim
