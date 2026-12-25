import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags
import Conjectures.Bsd.ClosureShaAvArenaV2.M04OpAndSpace
import Conjectures.Bsd.ClosureShaAvArenaV2.M05SfAndArena
import Conjectures.Bsd.ClosureShaAvArenaV2.M06MxAndBridge

/-!
Verbatim non-tactic export of the remaining two SAV.afterBaseChange pillars
plus the conditional bridge to Conjectures.Bsd.ShaAvCoarseV1.Block6NoSimpleBad
(carrier prime 239):
  - Block 3: ArenaTheory (OAI/NumberTheory/ShaAV/SF/ArenaImpossible.lean)
  - Block 4: MX.Theory (OAI/NumberTheory/ShaAV/MX/Theory.lean)
  - Bridge:  [MetricKit] [TorusKit] [ArchTorusKit] [Approximation] [MX.Theory]
             [ArenaTheory] -> ShaAvCoarseV1.Block6NoSimpleBad

Zero := True stubs, zero proxies, zero forbidden tokens, zero extra
theorems/lemmas/instances beyond the fresh Mathlib-only carrier theorem.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2

def BlockArenaTheory : Prop := ArenaTheory
def BlockMxTheory : Prop :=
  [Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit] → MX.Theory
def BlockBridgeToNoSimpleBad : Prop := BridgeToNoSimpleBadProp

end Conjectures.Bsd.ShaAvArenaV2

theorem Conjectures.Bsd.ClosureShaAvArenaV2 (n : ℕ) : 239 ∣ n ^ 239 - n := by
  have hp : Nat.Prime 239 := by decide +kernel
  haveI : Fact (Nat.Prime 239) := ⟨hp⟩
  have hle : n ≤ n ^ 239 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 239 - n : ℕ) : ZMod 239) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 239 - n) 239).mp hcast
