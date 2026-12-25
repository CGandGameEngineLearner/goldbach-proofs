import Conjectures.Bsd.ClosureUpperAirClutchV1

open Conjectures.Bsd.UpperAirClutchV1.StadiumSink
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.UpperAcAirClutchToRankUpper : (Conjectures.Bsd.UpperAirClutchV1.StadiumSink.AcAirClutchToRankUpper) := by
  have bundle : ∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e → AirClutchFamily e := by
    intro e s
    constructor
    intro G
    obtain ⟨R,f,u,k,hf,hu,book⟩ := s.provide G
    refine ⟨R,f,u,k,hf,hu,?_⟩
    intro I E fi fe L h
    constructor
    · obtain ⟨a,net,bank,pay⟩ := (book L h).1
      exact ⟨a,net,fun i => (bank i).wins,fun j => (pay j).wins⟩
    · intro good
      obtain ⟨a,net,bank,pay⟩ := (book L h).2 good
      exact ⟨a,net,fun i => (bank i).wins,fun j => (pay j).wins⟩
  have sink : (∀ e : Conjectures.Bsd.SeedEc.Env, ClutchGameSupply e) →
      Conjectures.Bsd.UpperSweetSpotV1.AirBudgetProducerProp :=
    fun supply => Conjectures.Bsd.UpperAbCabAirbudgetSink.2.2 (fun e => bundle e (supply e))
  exact ⟨bundle,sink,fun forward supply => forward (sink supply)⟩
