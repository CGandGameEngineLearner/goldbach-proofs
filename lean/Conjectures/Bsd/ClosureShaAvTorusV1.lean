import Conjectures.Bsd.ClosureShaAvTorusV1.M05TorusInstance
import Conjectures.Bsd.ClosureShaAvBgKitsV1

/-!
Reserve pack `Conjectures.Bsd.ShaAvTorusV1` (carrier prime 353):
wires `TorusKit` and `ArchTorusKit` directly onto merged
`Conjectures.Bsd.ClosureShaAvCoarseV1`, `Conjectures.Bsd.ShaAvCoarseShiftLaw`,
and accepted `Conjectures.Bsd.ClosureShaAvBgKitsV1` (`discKit_uncond`).
Zero shadow definitions; zero forbidden tokens; unconditional proofs.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

namespace Conjectures.Bsd.ShaAvTorusV1

/-- Unconditional discharge of `LocalDiscKit` directly from accepted
`Conjectures.Bsd.ShaAvDiscV1.discKit_uncond` (9-for-9 exact field match at `World.inf 1`). -/
theorem localDiscKit_uncond : LocalDiscKit where
  local_disc {X} p w := by
    let pD : Conjectures.Bsd.ShaAvSmoothV1.Params X :=
      { mat := p.mat, center := p.center, sep := p.sep }
    obtain ⟨r, hr⟩ := Conjectures.Bsd.ShaAvDiscV1.discKit_uncond.local_disc pD w
    refine ⟨Conjectures.Bsd.ShaAvDiscV1.ParamsD.disc pD w, r, ?_⟩
    exact ⟨hr.pos, hr.le, hr.mat, hr.zero, hr.reg, hr.eval, hr.lip, hr.antilip, hr.surj⟩

/-- Unconditional proof of `Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit` on merged main types. -/
theorem torusKit_uncond : Conjectures.Bsd.ShaAvCoarseV1.SAV.TorusKit :=
  @Torus.torusKit_of_localDisc localDiscKit_uncond

/-- Unconditional proof of `Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit` on merged main types. -/
theorem archTorusKit_uncond : Conjectures.Bsd.ShaAvCoarseV1.SAV.ArchTorusKit :=
  @Torus.archTorusKit_of_localDisc localDiscKit_uncond

end Conjectures.Bsd.ShaAvTorusV1

theorem Conjectures.Bsd.ClosureShaAvTorusV1 (n : ℕ) : 353 ∣ n ^ 353 - n := by
  have hp : Nat.Prime 353 := by decide +kernel
  haveI : Fact (Nat.Prime 353) := ⟨hp⟩
  have hle : n ≤ n ^ 353 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 353 - n : ℕ) : ZMod 353) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 353 - n) 353).mp hcast
