import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

open Conjectures.Bsd.UpperAirSqVfV1.SqCore

theorem Conjectures.Bsd.UpperSvSqPenaltyToll :
    (Conjectures.Bsd.UpperAirSqVfV1.SqCore.SvSqPenaltyToll) := by
  intro V _ S c A M
  have hleak : ∀ X Y : V, 0 ≤ leak S X Y := by
    intro X Y
    unfold leak
    have h := S.dim_mono (X ⊓ Y) X inf_le_left
    linarith
  have hts : ∀ X : V, toll S c X M + score S c X M = S.dim X := by
    intro X
    unfold toll score leak
    rw [inf_comm M X]
    ring
  refine ⟨?_, ?_, ?_, hts A, ?_, ?_⟩
  · unfold toll leak
    rw [inf_comm M A]
    ring
  · intro hc
    unfold toll
    exact add_nonneg (hleak A M) (mul_nonneg hc (S.dim_nonneg M))
  · intro hc hc1
    have h1 : 0 ≤ (1 - c) * leak S A M :=
      mul_nonneg (by linarith) (hleak A M)
    have h2 : 0 ≤ c * leak S M A := mul_nonneg hc (hleak M A)
    have hgap : toll S c A M =
        c * S.dim A + (1 - c) * leak S A M + c * leak S M A := by
      unfold toll leak
      rw [inf_comm M A]
      ring
    linarith
  · intro B h
    unfold toll
    linarith
  · intro I _ _ F
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hts (F i))
