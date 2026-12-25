import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1

theorem Conjectures.Bsd.WavebCompareHitCriterion : (Conjectures.Bsd.LowerAccelV1.WaveBSplit.CompareHitCriterion) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Iff.rfl
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS h
    subst hS
    exact h
  · intro _ _ _ _ _ _ _ _ _ _ _ hcomp n hn
    obtain ⟨ρ, hρ, hρle, hev⟩ := hcomp n hn
    refine ⟨ρ, hρ, hρle, fun {s} hs => ?_⟩
    have hnot : ∀ᶠ (q : Nat.Primes) in Filter.cofinite, q ∉ s :=
      Filter.eventually_cofinite.mpr (by simpa using hs)
    exact hnot.and hev
  · intro _ _ _ _ _ _ _ _ _ _ _ hcomp n hn
    exact hcomp n hn
