import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureStCosetService.CheapProof

/- The local construction of the coset service by hengbote (66864b19b)
   supplies both estimates. Translation and nonnegative truncation of the
   scale factor act on different arguments of a profile, so translating
   before scaling gives the same function. The two choices of the limiting
   window measure use exactly the same predicate. -/

open Conjectures.Bsd.ClosureStCosetService.LocalAux

theorem Conjectures.Bsd.ClosureStCheapService : (∀ [Conjectures.Bsd.SeedC04.EvalTheory] [Conjectures.Bsd.RadcomMegaC04C06.SlotTheory] [Conjectures.Bsd.RadcomProviders2.PhaseRF.KernelTheory] [Conjectures.Bsd.RadcomProviders2.PhaseRF.PrSlotTheory], Conjectures.Bsd.RadcomMegaC04C06.CheapService) := by
  intro eval slots kernels primes
  letI : SlotTheory := slotTheory
  letI : LocalTheory := localTheory
  letI : KernelTheory := kernelTheory
  letI : PrSlotTheory := prSlotTheory
  letI : CheapService := cheapProof
  constructor
  · intro W _ S G F R h U hu w hw
    exact CheapService.cheap h hu hw
  · intro W _ S G F R h w hw
    exact CheapService.negativeSep h hw
