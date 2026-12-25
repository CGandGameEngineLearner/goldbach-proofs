import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

theorem Conjectures.Bsd.UpperPorColdHotTable : (Conjectures.Bsd.UpperPorEchoV1.Por.PePorColdHotMotion) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e₁ e₂ P Q R
    refine ⟨⟨trivial, fun _ a => a⟩, ?_⟩
    intro h g
    exact ⟨⟨h.epi, g.epi⟩, fun x hx => g.seen x (h.seen x hx)⟩
  · intro slow cold hot step h
    refine h.mono fun ξ hξ => hξ.mono fun ε hε => ?_
    obtain ⟨m, hm⟩ := hε
    exact ⟨m, hm, step ξ ε m hm⟩
  · intro x v
    simp
