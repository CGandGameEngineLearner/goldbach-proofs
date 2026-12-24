import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful
import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureC04RTheory.EngineAndPNT
import Conjectures.Bsd.ClosureC04RTheory.RightNeutral
import Conjectures.Bsd.ClosureC04RTheory.KernelBalanced
import Conjectures.Bsd.ClosureC04RTheory.SatimBalanced
import Conjectures.Bsd.ClosureC04RTheory.TestTransport
import Conjectures.Bsd.ClosureC04RTheory.BalancedSub
import Conjectures.Bsd.ClosureC04RTheory.SlotDegreeRigidity
import Conjectures.Bsd.ClosureC04RTheory.RTheoryImpl
import Conjectures.Bsd.ClosureC04RTheory.SlotAffine
import Conjectures.Bsd.ClosureC04RTheory.MaxRank

/-!
Unconditional proof of `Conjectures.Bsd.RadcomC06Faithful.RTheory` (`L-bsd-closure-c04-r-theory`).

Adapted from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/C04/Exact/Proof/Service.lean:23` (`rTheory`),
`C04/Exact/Proof/{Regular,Morphism,Balanced,Pack,Degree,Frame,Stage,Tests}.lean`,
`C04/Slot/{Ops/Plus,Ops/Tensor,MaxRank,Pay,Split,Flow,BoxPartition}.lean`,
`C04/First/{Engine,EngineProof}.lean`, and `ST/PNT.lean`.
-/

theorem Conjectures.Bsd.ClosureC04RTheory :
    Conjectures.Bsd.RadcomC06Faithful.RTheory := by
  letI : Conjectures.Bsd.C04RTheoryCompat.SlotTheory :=
    Conjectures.Bsd.C04RTheoryMaxRank.provideSlotTheory
  letI : Conjectures.Bsd.C04RTheoryCompat.SlotAffine :=
    Conjectures.Bsd.C04RTheorySlotAffine.provideSlotAffine
  exact Conjectures.Bsd.C04RTheoryImpl_RTheory
