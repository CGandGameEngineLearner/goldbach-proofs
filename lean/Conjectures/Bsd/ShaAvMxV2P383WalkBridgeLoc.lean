import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2
import Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.M01Walk
import Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.M02Bridge
import Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.M03LocB

theorem Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc :
    (Conjectures.Bsd.ShaAvMxV2.WalkBridgeLocV2) := by
  intro _ _ _ _ _ _ _ _ _
  exact ⟨
    Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.WalkMod.walkKit_proof,
    Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.BridgeMod.bridgeKit_proof,
    Conjectures.Bsd.ShaAvMxV2P383WalkBridgeLoc.LocMod.localizationKit_proof
  ⟩
