module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SizeBound

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
open SubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem subForallCongrGt (S : ∀ i, (M i).Sub Unit) : productSubmodulesSub (fun i => (S i).pow ι) = (productSubmodulesSub S).pow ι :=
  Sub.ext fun _ => iffSubmoduleMemIInf_2.trans <| (forall_congr' fun _ => Sub.aevalMemSubmodule_3).trans <| forall_comm.trans <|
    (Sub.aevalMemSubmodule_3.trans (forall_congr' fun _ => iffSubmoduleMemIInf_2)).symm

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
