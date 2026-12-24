import Conjectures.Bsd.ClosureP15RBalancedSub
import Conjectures.Bsd.ClosureP15RRightNeutral
import Conjectures.Bsd.ClosureP15RSlotDegreeRigidity

/-! Private conditional adapter. Explicit SlotTheory, SlotAffine and RPack
hypotheses are not solved here. No use of vacuous BookKeep theorem.
NEED-PC1: provider chain includes C04Full3 carrier; audit dependency/axioms. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04

theorem rTheoryOfPackR495 [SlotTheory] [SlotAffine]
    (pack : ∀ (W : Coh) [W.Here] (P : GoodSet) [W.KD P],
      Nonempty (W.RPack P)) : Coh.RTheory where
  regular := by
    intro W here P kd
    letI : W.Here := here
    letI : W.KD P := kd
    refine { toKD := kd, sd := ?_, balanced := ?_, right := ?_, pack := @pack W here P kd }
    · intro F G hf hg i
      exact Conjectures.Bsd.ClosureP15RSlotDegreeRigidity hf hg i
    · intro F U hf hu
      exact Conjectures.Bsd.ClosureP15RBalancedSub hf hu
    · intro F A hf ha
      exact Conjectures.Bsd.ClosureP15RRightNeutral hf ha
end Dot3Private
