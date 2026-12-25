import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M11bBridgeNoSimpleBad

/-!
Proof of `L-bsd-sha-av-arena-v2-bridge-no-simple-bad`
(`Conjectures.Bsd.ShaAvArenaV2.BlockBridgeToNoSimpleBad`).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad :
    Conjectures.Bsd.ShaAvArenaV2.BlockBridgeToNoSimpleBad :=
  Conjectures.Bsd.ShaAvBridgeV1.Bridge.bridge_no_simple_bad
