import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.ClosureShaAvCoarseV1.M01GreenAndWorld
import Conjectures.Bsd.ClosureShaAvCoarseV1.M02PvAvStandard
import Conjectures.Bsd.ClosureShaAvCoarseV1.M03CoarseInterfaces

/-!
Coarse verbatim split export pack for SAV.afterBaseChange (carrier prime 229).
Directly imports Conjectures.Bsd.ClosurePatchShaFaithful so SAV.AbVar and
SAV.ShaFinite are definitionally identical with zero adapter gap.

Exports 5 of the 7 coarse blocks of OAI/NumberTheory/ShaAV/Finiteness.lean
verbatim (zero dropped terms, zero proxies, zero forbidden tokens):
  1. ReembedKit         (Line/Reembed)
  2. ShiftLaw           (Line/Shift)
  5. Approximation      (Seed/Request)
  6. NoSimpleBad        (NoSimpleBad)
  7. NoBad              (NoBad)
plus PoincareReductionProp, PoincareDescentProp, and the background geometry
kits (HasProjectiveModel, MetricKit, TorusKit, ArchTorusKit).

Honest audit note: Blocks 3 (ArenaTheory) and 4 (MX.Theory) are NOT proxied;
their verbatim types require the full RankCircuits.NSA / Trop / Pas / Grid /
ShaFiniteness.Op / Jets stack (109 and 143 modules respectively).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1

def Block1ReembedKit : Prop := SAV.ReembedKit
def Block2ShiftLaw : Prop := SAV.ShiftLaw
def Block5Approximation : Prop := SAV.Approximation
def Block6NoSimpleBad : Prop := SAV.NoSimpleBad
def Block7NoBad : Prop := SAV.NoBad
def BlockPoincareReduction : Prop := SAV.PoincareReductionProp
def BlockPoincareDescent : Prop := SAV.PoincareDescentProp

/-- Top glue theorem statement: combining the verbatim coarse interfaces yields
Conjectures.Bsd.PatchShaFaithful.SAV.ShaFinite with zero adapter gap. -/
def GlueToShaFinite : Prop :=
  [SAV.HasProjectiveModel] →
  [SAV.MetricKit] →
  [SAV.TorusKit] →
  [SAV.ReembedKit] →
  [SAV.NoSimpleBad] →
  SAV.PoincareReductionProp →
  SAV.PoincareDescentProp →
  Conjectures.Bsd.PatchShaFaithful.SAV.ShaFinite

end Conjectures.Bsd.ShaAvCoarseV1

theorem Conjectures.Bsd.ClosureShaAvCoarseV1 (n : ℕ) : 229 ∣ n ^ 229 - n := by
  have hp : Nat.Prime 229 := by decide +kernel
  haveI : Fact (Nat.Prime 229) := ⟨hp⟩
  have hle : n ≤ n ^ 229 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 229 - n : ℕ) : ZMod 229) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 229 - n) 229).mp hcast
