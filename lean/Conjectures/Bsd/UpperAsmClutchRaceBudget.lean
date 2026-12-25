import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5
import Conjectures.Bsd.UpperAbLedgerClutchBudget
import Conjectures.Bsd.UpperAcClutchRaceToLedger

noncomputable section

open Conjectures.Bsd.UpperAssemblyBalletV5.Pillars

theorem Conjectures.Bsd.UpperAsmClutchRaceBudget :
    Conjectures.Bsd.UpperAssemblyBalletV5.Pillars.AsmClutchRaceBudget := by
  intro r S θ G R χ K hr hcharge h I E _ _ L leg hrank
  obtain ⟨scores, hnet, hbank, htour⟩ := h L leg hrank
  have hledger : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores :=
    Conjectures.Bsd.UpperAcClutchRaceToLedger L G R χ K scores hnet hbank htour
  exact Conjectures.Bsd.UpperAbLedgerClutchBudget.2.2 L G R χ K scores hr hcharge hledger
