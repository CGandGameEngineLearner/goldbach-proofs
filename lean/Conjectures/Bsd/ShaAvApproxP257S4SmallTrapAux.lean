import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.M01Small
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.M02Aux
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.M03TrapC

theorem Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux :
    (Conjectures.Bsd.ShaAvApproxBaseV1.BlockS4SmallTrapAux) := by
  intro _ _ _ _ _ _ _
  have hSmall : Conjectures.Bsd.ShaAvApproxBaseV1.SeedSmall.Theory :=
    Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.SmallMod.seedSmallTheory_proof
  have hTrap : Conjectures.Bsd.ShaAvApproxBaseV1.Trap.Theory :=
    @Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod.trapTheory_proof _ _ _ _ _ _ _ hSmall
  have hAux : Conjectures.Bsd.ShaAvApproxBaseV1.Auxiliary.Theory :=
    @Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.AuxMod.auxiliaryTheory_proof _ _ _ _ _ _ _ hSmall hTrap
  exact ⟨hSmall, hTrap, hAux⟩
