import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine

/-!
Faithful plain signature export for `PhaseRF.InputThm`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/BSD/RADCOM/C07/E/Input.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.RadcomC08Spine

def phaseKernel {W : Coh} {S : GoodSet} {G : QGroup}
    (F : PhaseRF W S G) (w : ℝ) : Kernel W G where
  obj := F.fam.T w
  ker := F.ker w
  width := max w 0
  ρ := F.fam.ρ

class InputThm [EvalTheory] : Prop where
  input {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) (w : ℝ) : (phaseKernel F w).Input (rotor R)

end Conjectures.Bsd.RadcomMegaC07C08
