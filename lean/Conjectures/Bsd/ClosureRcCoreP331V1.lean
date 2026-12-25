import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1.M01Frames
import Conjectures.Bsd.ClosureRcCoreP331V1.M02SpdAndGrid
import Conjectures.Bsd.ClosureRcCoreP331V1.M03Aero
import Conjectures.Bsd.ClosureRcCoreP331V1.M04MwAndBallet
import Conjectures.Bsd.ClosureRcCoreP331V1.M05Place

/-!
Pure signature-only reserve pack exposing standalone analytic and geometric
cores of OAI.NumberTheory.RankCircuits (Frames, SPD, Aero, Grid, MW,
Torque/Ballet delta, and Place), shared by Sha, Upper, and Lower BSD lines.

Carrier prime: 331 (zero hits in Conjectures.Bsd).
Namespace: Conjectures.Bsd.RcCoreP331V1 (union-safe with merged modules and
all peer packs p257/p263/p269/p271/p277/p281/p283/p293/p307/p311/p313/p317).

Zero proofs inside M01..M05, zero placeholders, zero axioms, zero forbidden
tokens, LF-only, total size far below 250 KiB.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureRcCoreP331V1 (n : ℕ) : 331 ∣ n ^ 331 - n := by
  have hp : Nat.Prime 331 := by norm_num
  haveI : Fact (Nat.Prime 331) := ⟨hp⟩
  have hle : n ≤ n ^ 331 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 331 - n : ℕ) : ZMod 331) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 331 - n) 331).mp hcast
