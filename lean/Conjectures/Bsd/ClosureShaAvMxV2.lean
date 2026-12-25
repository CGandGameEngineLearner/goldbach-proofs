import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2.EvalWordKitsV2
import Conjectures.Bsd.ClosureShaAvMxV2.RIKitsV2
import Conjectures.Bsd.ClosureShaAvMxV2.AssemblyGlueV2

/-!
Pure signature-only reserve pack `p383` (`Conjectures.Bsd.ShaAvMxV2`) re-issuing the
`SAV.MX.Theory` transfer blocks of `p281` with the exact upstream instance contexts.
The `p281` public blocks `BlockM2EvalKit` .. `BlockM7RealizeCosts` omitted `[NNTheory]`
(and other background kits) that the upstream proofs use; the V2 targets restore them:
- `EvalKitV2`, `WordKitV2`, `WordLocalKitV2`      (`ClosureShaAvMxV2.EvalWordKitsV2`)
- `GridRIKitV2`, `RIKitV2`                        (`ClosureShaAvMxV2.RIKitsV2`)
- `WalkBridgeLocV2`, `RealizeCostsV2`, `GlueToMxTheoryV2`
  (`ClosureShaAvMxV2.AssemblyGlueV2`, closing `ShaAvArenaV2.BlockMxTheory`)

Directly imports merged `ClosureShaAvMxBaseV1` (`p281`), hence `ClosureShaAvArenaV2`,
`ClosureShaAvApproxBaseV1` and `ClosureShaAvCoarseV1`; zero shadow copies, zero proof
bodies, zero custom tactics, and zero global instances in the three submodules.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureShaAvMxV2`.
-/

theorem Conjectures.Bsd.ClosureShaAvMxV2 (n : ℕ) : 383 ∣ n ^ 383 - n := by
  have hp : Nat.Prime 383 := by decide +kernel
  have : Fact (Nat.Prime 383) := ⟨hp⟩
  have hle : n ≤ n ^ 383 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 383 - n : ℕ) : ZMod 383) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 383 - n) 383).mp hcast
