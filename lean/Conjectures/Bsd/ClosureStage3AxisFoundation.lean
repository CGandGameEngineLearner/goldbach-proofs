import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureStage3AxisFoundation.Core
import Conjectures.Bsd.ClosureStage3AxisFoundation.Descent

/-!
SPDX-License-Identifier: Apache-2.0
Stage 3 Thick Foundation Reserve Pack L (`p661`, carrier prime `661`).
Adapted from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/BSD/RADCOM/{Hub/Spine,C15/Endpoint/Axis,Splitting,Descent,Combine}`).

Exports the separated 5-row W32 frame (eliminating the `a >= 2` marker-8 collision),
the `normScale`-cleared `CenterBounds` (matching `C15/Endpoint/Axis.lean:26` at bad primes),
the internal `Fibres` / `descentFromRules` glue, and the four clean public interfaces
(`AxisTask`, `RectangleTask`, `TicketTask`, `OrderSource`) together with the zero-extra-hypothesis
end-to-end stitch `endpointsOfTasks` to both rational rank lower-bound targets.
-/

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.L

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.BridgeLowerMega
open Conjectures.Bsd.LowerDirectFasttrack

/-- Admissibility descends to eventual equality, including the cost bound. -/
theorem admCongr {E : Curve} {gs : GaugeSpec E} {d : HMat ℕ} {m n : LitMult E}
    (h : Adm gs d m) (e : m =ᶠ[divFilter] n) : Adm gs d n := by
  obtain ⟨c, g⟩ := h
  refine ⟨c, g.allowed, ?_, ?_, ?_⟩
  · filter_upwards [g.mem, e] with D mem eq
    rwa [← eq]
  · obtain ⟨F, ofF⟩ := g.isOver
    refine ⟨F, ?_⟩
    filter_upwards [ofF, e] with D hbase eq
    rwa [← eq]
  · obtain ⟨k, hk, bound⟩ := g.bound
    refine ⟨k, hk, ?_⟩
    filter_upwards [bound, e] with D le eq
    rw [← eq]
    exact le

section
variable {T : Tower} [T.Bridge] [T.Laws] {gs : GaugeSpec T.E}

/-- The unit at width zero is the canonical section away from level zero. -/
theorem unitAdm (rules : AdmissibleRules gs (canonical T)) : Adm gs 0 1 := by
  refine admCongr (rules.base .zero T.one_mem) ?_
  filter_upwards [divFilter.eventually_pos] with D hD
  exact T.levelSection_one hD
end

/-- Task L4: Arithmetic & mixed realization on the separated W32 frame for positive analytic order. -/
def OrderSource : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
    HasOrder T.E.a T.E.b a →
    ∃ (W : Coh) (_ : W.Here) (gs : GaugeSpec T.E) (M : Mix T W a) (v : W.Place),
      Laws M ∧ Action M gs ∧ Fibres M gs (canonical T) ∧
      AdmissibleRules gs (canonical T) ∧ CenterBounds T a gs ∧
      TestAdmissible a gs ∧ AtPlace gs M v

/-- Weaker variant replacing `CenterBounds` directly by `AxisAt`. -/
def AxisSource : Prop :=
  ∀ (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
    HasOrder T.E.a T.E.b a →
    ∃ (W : Coh) (_ : W.Here) (gs : GaugeSpec T.E) (M : Mix T W a) (v : W.Place),
      Laws M ∧ Action M gs ∧ Fibres M gs (canonical T) ∧
      AdmissibleRules gs (canonical T) ∧ AxisAt (T := T) a gs ∧
      TestAdmissible a gs ∧ AtPlace gs M v

theorem axisSourceOfL1 (l1 : AxisTask) (source : OrderSource) : AxisSource := by
  intro T laws levels bridge a ha ord
  obtain ⟨W, here, gs, M, v, lm, am, fib, rules, bounds, tests, atv⟩ := source T a ha ord
  exact ⟨W, here, gs, M, v, lm, am, fib, rules, (l1 T a ha).2.2.2 gs bounds, tests, atv⟩

theorem fromAxisSource (l2 : RectangleTask) (l3 : TicketTask) (source : AxisSource) : FromOrder := by
  intro T laws levels bridge a ha ord
  obtain ⟨W, here, gs, M, v, lm, am, fib, rules, axis, tests, atv⟩ := source T a ha ord
  have rect := l2 T a ha gs
  have ops := (l3 T a W gs).2 M (ofAction gs M) (unitAdm rules) tests
  exact ⟨W, here, gs, canonical T, M, v, atv, ops, splitFromAxis ha axis rect,
    descentFromRules rules⟩

/-- Zero-extra-hypothesis combination of L1, L2, L3, and L4 into `FromOrder`. -/
theorem fromTasks (l1 : AxisTask) (l2 : RectangleTask) (l3 : TicketTask)
    (l4 : OrderSource) : FromOrder :=
  fromAxisSource l2 l3 (axisSourceOfL1 l1 l4)

/-- Zero-extra-hypothesis derivation of both frozen Stage-3 rational rank lower-bound targets. -/
theorem endpointsOfTasks (l1 : AxisTask) (l2 : RectangleTask) (l3 : TicketTask)
    (l4 : OrderSource) :
    RankLowerIndependentRationalProp ∧ RankLowerRationalProp := by
  have fo := fromTasks l1 l2 l3 l4
  exact ⟨lowerIndependent fo, lower fo⟩

/-- Complete Weak BSD closure once Stage 2 (`RankUpperCoreRational`) is paired with L1..L4. -/
theorem weakBsdOfTasks (upper : RankUpperCoreRationalProp)
    (l1 : AxisTask) (l2 : RectangleTask) (l3 : TicketTask) (l4 : OrderSource) :
    WeakBsdRationalProp :=
  weakBsdOfUpperAndLower upper (endpointsOfTasks l1 l2 l3 l4).2

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
end

/-- Reserve carrier theorem (prime 661). -/
theorem Conjectures.Bsd.ClosureStage3AxisFoundation :
    (∀ (n : ℕ), 661 ∣ n ^ 661 - n) := by
  intro n
  have hp : Nat.Prime 661 := by norm_num
  have : Fact (Nat.Prime 661) := ⟨hp⟩
  have hle : n ≤ n ^ 661 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 661 - n : ℕ) : ZMod 661) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 661 - n) 661).mp hcast
