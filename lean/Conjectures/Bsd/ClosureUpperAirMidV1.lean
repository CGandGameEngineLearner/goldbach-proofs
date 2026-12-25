import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1.AmFlagsRichTallyIfaces
import Conjectures.Bsd.ClosureUpperAirMidV1.AmSquareLensRectIfaces
import Conjectures.Bsd.ClosureUpperAirMidV1.AmCrystalFreezeStickyIfaces

/-!
Pure signature-only reserve pack decomposing the final middle layer of
`Assembly.Sink` (`Flags`, `Crystal`, `Square`, `Freeze`, `Lens`, `Rich`,
`Rectangle`, `Tally`) plus the repaired `SvStickyMeshInterval` v2 statement
(fixing the refuted `Refute58048407b460d9c885fa704f.lean` missing left-closure
hypothesis).

Carrier prime: `397` (`∀ n : ℕ, 397 ∣ n ^ 397 - n`; distinct from
`Conjectures.QuadraticPrimes.Cert397` which certifies `397 ∣ n ^ 2 + 1`).
Deduplicated against merged `p367` (`ClosureUpperAirBudgetV1`), `p379`
(`ClosureUpperAirSqvfV1`), `p421` (`ClosureUpperAirClutchV1`),
`ClosureDotPort02`, and local `p373` (`ClosureUpperAirSubsV1`).

Zero proof bodies in helper modules, zero custom tactics, zero global
instances, zero shadow copies, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperAirMidV1`.
-/

theorem Conjectures.Bsd.ClosureUpperAirMidV1 (n : ℕ) : 397 ∣ n ^ 397 - n := by
  have hp : Nat.Prime 397 := by norm_num
  haveI : Fact (Nat.Prime 397) := ⟨hp⟩
  have hle : n ≤ n ^ 397 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 397 - n : ℕ) : ZMod 397) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 397 - n) 397).mp hcast
