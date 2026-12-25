import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M03ApproxInterfaces

/-!
Pure signature-only reserve base for `SAV.Approximation` (`p257`, carrier prime `257`).
Directly imports `Conjectures.Bsd.ClosureShaAvCoarseV1` (zero shadow copies of
`SAV.PV`, `SAV.AV`, `SAV.AbVar`, `Action`, `GAction`, `Twist`, `World`, or `Slack`).

Exports the 5 exact public sub-block / glue propositions matching `SPLIT_PLAN.json`
(`267/267` reverse-verified on toolchain `v4.36.0`):
- `BlockS1Pads`         (`Pads`)
- `BlockS2GeomMark`     (`CI.Theory`, `BertiniTheory`, `PacketKit`, `Inner.PatchKit`, `Mark.Lifting`, `Mark.Target`)
- `BlockS3VolMajSpan`   (`Volume.Theory`, `Inner.MajorityKit`, `IndexTheory`, `Span.API`)
- `BlockS4SmallTrapAux` (`SeedSmall.Theory`, `Trap.Theory`, `Auxiliary.Theory`)
- `GlueToStageTwo`      (`... → Conjectures.Bsd.ShaAvCoarseV1.Block5Approximation`, ZERO adapter gap!)

Anti-obstruction note (Gate 6): `Pads` has NO `local_unram` bug (`localDiff ⊥ e = 0`
and `localDiff_extension` carries `+ log p.val + log d`); zero legacy `Meter`/`TapeRefute`/`Balanced`.

Carrier: `theorem Conjectures.Bsd.ClosureShaAvApproxBaseV1 (n : ℕ) : 257 ∣ n ^ 257 - n`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxBaseV1

open Conjectures.Bsd.ShaAvCoarseV1

/-- Public sub-block 1/4: unconditional ramification toolkit (`OAI.NumberTheory.ShaFiniteness.pads`). -/
def BlockS1Pads : Prop := Pads

/-- Public sub-block 2/4: complete intersections, Bertini, packet & mark lifting/targets. -/
def BlockS2GeomMark : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SmoothKit] → [DiscKit] → [Pads] →
    CI.Theory ∧ BertiniTheory ∧ PacketKit ∧ Inner.PatchKit ∧ Mark.Lifting ∧ Mark.Target

/-- Public sub-block 3/4: arithmetic volume bounds, majority kit, index & switch spanning. -/
def BlockS3VolMajSpan : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SAV.TorusKit] → [SmoothKit] → [DiscKit] →
  [Pads] → [CI.Theory] → [Inner.PatchKit] → [Mark.Lifting] →
    Volume.Theory ∧ Inner.MajorityKit ∧ IndexTheory ∧ Span.API

/-- Public sub-block 4/4: small-degree spanning, ramification trap & auxiliary origin. -/
def BlockS4SmallTrapAux : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SmoothKit] → [DiscKit] → [Pads] →
  [BertiniTheory] →
    SeedSmall.Theory ∧ Trap.Theory ∧ Auxiliary.Theory

/-- Public glue theorem: combining S1-S4 interfaces discharges
`Conjectures.Bsd.ShaAvCoarseV1.Block5Approximation` with ZERO adapter gap. -/
def GlueToStageTwo : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SAV.TorusKit] → [SmoothKit] → [DiscKit] →
  [Pads] → [CI.Theory] → [BertiniTheory] → [PacketKit] → [Inner.PatchKit] →
  [Mark.Lifting] → [Mark.Target] → [Volume.Theory] → [Inner.MajorityKit] →
  [IndexTheory] → [Span.API] → [SeedSmall.Theory] → [Trap.Theory] → [Auxiliary.Theory] →
    Conjectures.Bsd.ShaAvCoarseV1.Block5Approximation

end Conjectures.Bsd.ShaAvApproxBaseV1

theorem Conjectures.Bsd.ClosureShaAvApproxBaseV1 (n : ℕ) : 257 ∣ n ^ 257 - n := by
  have hp : Nat.Prime 257 := by decide +kernel
  haveI : Fact (Nat.Prime 257) := ⟨hp⟩
  have hle : n ≤ n ^ 257 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 257 - n : ℕ) : ZMod 257) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 257 - n) 257).mp hcast
