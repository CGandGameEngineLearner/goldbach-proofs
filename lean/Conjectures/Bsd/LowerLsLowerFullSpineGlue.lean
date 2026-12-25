import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

theorem Conjectures.Bsd.LowerLsLowerFullSpineGlue :
    (Conjectures.Bsd.LowerSeedBridgeV1.Glue.LsLowerFullSpineGlue) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ b
    exact ⟨b.ecMrp.toSeedEc, b.c06LinearR.linearR, b.curvePoint.map_indep⟩
  · intro a b h k data hStage hPt
    obtain ⟨T, hLaws, hLev, hBr, hTE, W, hCo, hTor, hSc, Ps, hReg, gs, hd, bm, M, hCore, hEn, hTr, hTl, hFin⟩ :=
      data.exists_final
    exact hPt.map_indep T.E hTE
      (@Conjectures.Bsd.MegaC14C15.C15.Stage.points hStage T hLaws hLev hBr W hCo hTor hSc Ps hReg k gs hd bm M hCore hEn hTr hTl hFin)
  · intro upper _ E _ L hL
    obtain ⟨_, k, hk, hle⟩ := upper E L hL
    refine ⟨k, hk, hle, fun m hm => ?_⟩
    rw [hk] at hm
    exact_mod_cast hm
