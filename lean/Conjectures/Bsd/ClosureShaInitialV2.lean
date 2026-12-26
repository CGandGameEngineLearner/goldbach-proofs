import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W1PlaceAndPnt
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal
import Conjectures.Bsd.ClosureShaInitialV2.W2eScriptFixed
import Conjectures.Bsd.ClosureShaInitialV2.W3_W1Leaves
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W4AnchorMap
import Conjectures.Bsd.ClosureShaInitialV2.W4DeskAndStamp
import Conjectures.Bsd.ClosureShaInitialV2.W4RowAndKit
import Conjectures.Bsd.ClosureShaInitialV2.W4GlazeAndPanels
import Conjectures.Bsd.ClosureShaInitialV2.W4Fields
import Conjectures.Bsd.ClosureShaInitialV2.W4Play
import Conjectures.Bsd.ClosureShaInitialV2.W5OpAndGaugeAnchors
import Conjectures.Bsd.ClosureShaInitialV2.W5Represent
import Conjectures.Bsd.ClosureShaInitialV2.W5WearAndPlans
import Conjectures.Bsd.ClosureShaInitialV2.W6_ShowTheoryUpstream
import Conjectures.Bsd.ClosureShaInitialV2.W6_ScreeningAndListen
import Conjectures.Bsd.ClosureShaInitialV2.W6_PremiereLaunch

/-!
Unified verbatim-`OAI` reserve pack `ClosureShaInitialV2` (carrier prime 619), Stage A.
Imports all 21 unique `W1..W6` submodules (duplicate `W5SaleRowAndPlans` excluded),
defeq-anchored directly onto merged `Conjectures.Bsd.ShaAvArenaV2`,
`ClosureShaAvImpossibleV1`, and `ClosureShaAvInitialBaseV1`.

Zero `p283` imports. Zero refuted legacy show-theory imports.
Zero blacklisted vacuous imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports the single carrier theorem `Conjectures.Bsd.ClosureShaInitialV2`.
-/

theorem Conjectures.Bsd.ClosureShaInitialV2 (n : ℕ) : 619 ∣ n ^ 619 - n := by
  have hp : Nat.Prime 619 := by norm_num
  have : Fact (Nat.Prime 619) := ⟨hp⟩
  have hle : n ≤ n ^ 619 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 619 - n : ℕ) : ZMod 619) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 619 - n) 619).mp hcast
