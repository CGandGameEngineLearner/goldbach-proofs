import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5
import Conjectures.Bsd.UpperAbCabAirbudgetSink

noncomputable section

open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.UpperAsmCabAirbudgetStitch :
    (Conjectures.Bsd.UpperAssemblyBalletV5.Pillars.AsmCabAirBudgetStitch) := by
  intro e α Slow PorOk hne hpor hclut
  haveI : Slow.NeBot := hne
  obtain ⟨ξ, hξ⟩ := Filter.Eventually.exists (f := Slow) hpor
  obtain ⟨ε, hε⟩ := Filter.Eventually.exists (f := Slow) hξ
  have fam : AirClutchFamily e := by
    refine ⟨fun G => ?_⟩
    obtain ⟨R, fuel, overhead, K, hf, hu, ccl, cfl⟩ := hclut G ξ ε hε
    refine ⟨R, fuel, overhead, K, hf, hu, ?_⟩
    intro I E _ _ L hL
    exact ⟨ccl.ledger L hL (fun _ => rfl), fun hd => cfl.ledger L hL hd⟩
  exact Conjectures.Bsd.UpperAbCabAirbudgetSink.2.1 e fam
