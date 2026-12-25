import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1.StarEuclidIfaces

/-!
Pure signature-only reserve pack decomposing `L-bsd-sha-av-init-p269-star-euclidean`
(`342 pt`) and `L-bsd-sha-av-init-p269-star-goal` (`444 pt`) into 6 independent
`≤ 100 pt` tasks (carrier prime 491, zero hits in `Conjectures.Bsd` at `1c6cddd4d`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureShaStarEuclidGoalV1`.
-/

theorem Conjectures.Bsd.ClosureShaStarEuclidGoalV1 (n : ℕ) : 491 ∣ n ^ 491 - n := by
  have hp : Nat.Prime 491 := by norm_num
  have : Fact (Nat.Prime 491) := ⟨hp⟩
  have hle : n ≤ n ^ 491 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 491 - n : ℕ) : ZMod 491) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 491 - n) 491).mp hcast
