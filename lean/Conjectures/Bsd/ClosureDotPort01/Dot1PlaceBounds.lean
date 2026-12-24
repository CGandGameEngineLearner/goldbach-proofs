import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
import Conjectures.Goldbach.BsdClosurePlaceApiDifflog
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Hartley
namespace DOT1.PlaceBounds
open NumberField Module
open OAI.NumberTheory.RankCircuits
open scoped BigOperators
theorem diff_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) : diffLog K p ≤ Real.log p.val - Real.log ‖(finrank ℚ K : Cp p)‖ :=
  Conjectures.Goldbach.BsdClosurePlaceApiDifflog.{0,0}.1 K p
theorem rd_le (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes) (hs : ∀ p, p ∉ s → Unram K p) :
    rdLog K ≤ Real.log (finrank ℚ K) + ∑ p ∈ s, Real.log p.val :=
  Conjectures.Goldbach.BsdClosurePlaceApiDifflog.{0,0}.2 K s hs
theorem unram_norm {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (h : Unram K p) (v : FinEmb K p) {x : K}
    (hx : ‖v x‖ < 1) : ‖v x‖ ≤ (p.val : ℝ)⁻¹ :=
  Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP h v hx
end DOT1.PlaceBounds
