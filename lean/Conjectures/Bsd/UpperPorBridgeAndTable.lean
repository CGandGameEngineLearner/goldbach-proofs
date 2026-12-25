import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5

theorem Conjectures.Bsd.UpperPorBridgeAndTable : (Conjectures.Bsd.UpperAssemblyBalletV5.Pillars.PorBridgeTable) := by
  refine ⟨fun h see => ⟨h, see h⟩, fun cold hot => ⟨⟨cold, hot⟩⟩, ?_⟩
  intro α slow Cold Hot Take cold hot h
  refine h.mono fun ξ hξ => hξ.mono fun ε hε => ?_
  obtain ⟨t⟩ := hε
  exact ⟨⟨cold ξ ε t, hot ξ ε t⟩⟩
