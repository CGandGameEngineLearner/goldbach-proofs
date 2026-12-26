import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.RemainingPart01
import Conjectures.TriangleLogSaving.Og04.SmallEnd

/- Specialization of JD04, Complete (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04
open Wide

theorem eliminate_tests {f : ℕ → ℕ} {L : Block} {H : Family} (g : TestState f L H) : False :=
  reduceParents_tests g (smallBandFalse_tests g) archive archives probes_correct Scan.passed

end TapeRigidity.JD04
end
