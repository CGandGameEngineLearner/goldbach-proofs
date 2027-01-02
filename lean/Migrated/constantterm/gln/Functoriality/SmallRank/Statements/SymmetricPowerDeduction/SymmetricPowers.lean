-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.Conclusions
namespace SymmetricPowerDeduction
open Loc AutomorphicData
def SymmetricPowerIsobaricLift (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π omegaSym : W.Cusp K), W.rank π = 2 → W.rank omegaSym = 1 →
  W.tw (W.dual π) omegaSym = π → ∃ V : ℕ → W.IsobaricSumRealShifts K, (∀ k, Unitary (V k) ∧ isobaricRank (V k) = k + 1) ∧
    isobaricParameter (V 0) = W.par (W.one K) ∧ isobaricParameter (V 1) = W.par π ∧
    ∀ k, tensorFamily₂ (W.par π) (isobaricParameter (V (k + 1))) = isobaricParameter (V (k + 2)) + tensorFamily₂ (isobaricParameter (V k)) (W.par omegaSym)
end SymmetricPowerDeduction
