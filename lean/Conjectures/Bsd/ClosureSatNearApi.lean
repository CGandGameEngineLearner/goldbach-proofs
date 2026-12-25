import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureSatNearApi : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Strict], (∀ p : Conjectures.Bsd.RadcomC06Faithful.Pin W, ∀ᶠ F in Conjectures.Bsd.RadcomC06Faithful.near W, Conjectures.Bsd.RadcomC06Faithful.Fix W F p) ∧ (∀ {ι : Type} [Small.{0} ι] {P : _ → ι → Prop}, (∀ i, ∀ᶠ F in Conjectures.Bsd.RadcomC06Faithful.near W, P F i) → ∀ᶠ F in Conjectures.Bsd.RadcomC06Faithful.near W, ∀ i, P F i)) := by
  intro W _
  constructor
  · intro p
    exact ⟨{p}, inferInstance, fun _ h => h p rfl⟩
  · intro ι _ P h
    change ∀ i, ∃ s : Set (Conjectures.Bsd.RadcomC06Faithful.Pin W), Small.{0} s ∧
      ∀ F, (∀ p ∈ s, Conjectures.Bsd.RadcomC06Faithful.Fix W F p) → P F i at h
    choose s hs h using h
    exact ⟨⋃ i, s i, inferInstance, fun F hF i =>
      h i F (fun p hp => hF p (Set.mem_iUnion.mpr ⟨i, hp⟩))⟩
