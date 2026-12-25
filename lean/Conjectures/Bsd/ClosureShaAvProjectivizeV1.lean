import Conjectures.Bsd.ClosureShaAvProjectivizeV1.M04ConstructAndFinish

/-!
# Target 1: HasProjectiveModel (direct OAI v4.34.1 -> v4.36.0 port, p241)

Directly imports `Conjectures.Bsd.ClosureShaAvCoarseV1` (reusing its `SAV.PV`,
`SAV.AV`, and `SAV.HasProjectiveModel` verbatim — zero duplicate structures,
zero adapter gap to `Conjectures.Bsd.ShaAvCoarseV1.GlueToShaFinite`).

Exports:
- `Conjectures.Bsd.ShaAvProjectivizeV1.hasProjectiveModel :
   Conjectures.Bsd.ShaAvCoarseV1.SAV.HasProjectiveModel`
- Carrier: `Conjectures.Bsd.ClosureShaAvProjectivizeV1 (n : ℕ) : 241 ∣ n ^ 241 - n`

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ShaAvProjectivizeV1.hasProjectiveModel :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.HasProjectiveModel :=
  Conjectures.Bsd.ShaAvProjectivizeV1.SAV.Projectivize.hasProjectiveModelProof

theorem Conjectures.Bsd.ClosureShaAvProjectivizeV1 (n : ℕ) : 241 ∣ n ^ 241 - n := by
  have hp : Nat.Prime 241 := by decide +kernel
  haveI : Fact (Nat.Prime 241) := ⟨hp⟩
  have hle : n ≤ n ^ 241 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 241 - n : ℕ) : ZMod 241) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 241 - n) 241).mp hcast
