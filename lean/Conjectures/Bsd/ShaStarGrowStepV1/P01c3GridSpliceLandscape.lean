import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Joint_Exterior
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Joint_Cut
import Conjectures.Bsd.ShaStarGrowStepV1.P01c1bQPriceOps

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Part 1c-3 of `p617` / `L-bsd-sha-star-grow-step-v1`: verbatim `PriceGeometry`
`{Grid, Cut, Slant, Splice, Controls, Landscape}` reusing `ClosureOaiPort02` and
`ClosureOaiPort07` (`Price.Joint.{Exterior, Cut}`) directly.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/PriceGeometry/{Grid,Cut,Slant,Splice,Controls,Landscape}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.Geo

open Filter Topology Real
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore.QPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open scoped Classical

/-! ## 1. `PriceGeometry/Grid.lean` -/

inductive Knot
  | L | R | M
  deriving DecidableEq

instance : Fintype Knot where
  elems := {Knot.L, Knot.R, Knot.M}
  complete x := by cases x <;> simp

open Knot

def coord (t : ℝ) : Knot → ℝ
  | L => 0
  | R => 1
  | M => t

lemma coord_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : Knot) : coord t k ∈ Set.Icc 0 1 := by
  cases k
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ht

abbrev Grid (J : Type) := J → Knot

def shave {J : Type} (t : ℝ) (f : Grid J → ℝ) (j : J) (c : ℝ) (k : Knot) (z : Grid J) : ℝ :=
  min (f z) (f (Function.update z j k) + (coord t (z j) - coord t k) * c)

private def pt {J : Type} (s : Finset J) (k : Knot) (j : J) : Knot := if j ∈ s then k else M

private def avg {J : Type} (t : ℝ) (s : Finset J) (f : Grid J → ℝ) : ℝ :=
  (1 - t) * f (pt s L) + t * f (pt s R)

private lemma choose_shave {J : Type} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (s : Finset J) (j : J) (hj : j ∉ s) (f : Grid J → ℝ) :
    ∃ c, avg t s (shave t f j c L) ≤ (avg t s f + avg t (insert j s) f) / 2 ∧
      avg t s (shave t f j c R) ≤ (avg t s f + avg t (insert j s) f) / 2 := by
  have a := ht.1
  have b := sub_pos.mpr ht.2
  let h := (avg t s f - avg t (insert j s) f) / 2
  let c := ((1 - t) * (f (pt s L) - f (pt (insert j s) L)) - h) / ((1 - t) * t)
  have eqn : c * ((1 - t) * t) = _ := div_mul_cancel₀ _ (mul_pos b a).ne'
  dsimp only [h, avg] at eqn
  have l k : shave t f j c k (pt s k) ≤ f (pt (insert j s) k) + (t - coord t k) * c := by
    have e : Function.update (pt s k) j k = pt (insert j s) k := by
      funext i
      by_cases hi : i = j
      · subst i; simp [pt]
      simp [pt, hi]
    rw [shave, e, show coord t (pt s k j) = t by simp [pt, hj, coord]]
    exact min_le_right ..
  have r k z : shave t f j c k z ≤ f z := min_le_left ..
  refine ⟨c, ?_, ?_⟩
  · unfold avg
    have l' := l L
    rw [coord] at l'
    linarith only [eqn, mul_le_mul_of_nonneg_left l' b.le,
      mul_le_mul_of_nonneg_left (r L (pt s R)) a.le]
  · unfold avg
    have l' := l R
    rw [coord] at l'
    linarith only [eqn, mul_le_mul_of_nonneg_left l' a.le,
      mul_le_mul_of_nonneg_left (r R (pt s L)) b.le]

lemma bootstrap {J : Type} {t b : ℝ} [Fintype J] (ht : t ∈ Set.Ioo 0 1)
    (Good : (Grid J → ℝ) → Prop)
    (base : ∀ f, f (fun _ => M) < b → Good f)
    (split : ∀ f j c, Good (shave t f j c L) → Good (shave t f j c R) → Good f)
    (f : Grid J → ℝ)
    (hf : (1 - t) * f (fun _ => L) + t * f (fun _ => R) < b) :
    Good f := by
  suffices aux : ∀ s f, ¬Good f → b ≤ avg t s f by
    by_contra hd
    refine hf.not_ge ?_
    have p (k) : pt Finset.univ k = (fun _ : J => k) := by ext; simp [pt]
    simpa only [avg, p] using aux Finset.univ f hd
  clear hf f
  intro s
  induction s using Finset.induction with
  | empty =>
    intro f hf
    have p (k) : pt ∅ k = (fun _ : J => M) := by ext; simp [pt]
    simpa [avg, p, ← add_mul] using le_of_not_gt (mt (base f) hf)
  | @insert j s hj ih =>
    intro f hf
    let A := avg t s '' {g | ¬ Good g ∧ g ≤ f}
    have hn : A.Nonempty := ⟨_, f, ⟨hf, le_rfl⟩, rfl⟩
    have low : ∀ x ∈ A, b ≤ x := by rintro _ ⟨g, hg, rfl⟩; exact ih g hg.1
    suffices 2 * sInf A - avg t (insert j s) f ≤ sInf A by
      linarith [le_csInf hn low]
    apply le_csInf hn
    rintro _ ⟨g, ⟨ng, hg⟩, rfl⟩
    obtain ⟨c, hL, hR⟩ := choose_shave ht s j hj g
    have bound (k) (nk : ¬Good (shave t g j c k)) : sInf A ≤ avg t s (shave t g j c k) :=
      csInf_le ⟨b, fun _ => low _⟩ ⟨_, ⟨nk, fun z => le_trans (min_le_left ..) (hg z)⟩, rfl⟩
    have mono : avg t (insert j s) g ≤ avg t (insert j s) f := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hg _) (sub_nonneg.mpr ht.2.le))
        (mul_le_mul_of_nonneg_left (hg _) ht.1.le)
    by_cases h : Good (shave t g j c L)
    · linarith only [hR, mono, bound R (mt (split g j c h) ng)]
    · linarith only [hL, mono, bound L h]

/-! ## 2. `PriceGeometry/Cut.lean` -/

abbrev vol (X : Type) : ℝ := log (Nat.card X)
abbrev Quad (X Y : Type) := (X × X) × (Y × Y)

def flipY {X Y : Type} (q : Quad X Y) : Quad X Y := (q.1, q.2.swap)

structure Cut {K : Type} [Field K] (v : AbsoluteValue K ℝ) (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K
  vle_left : ∀ i s r, v (left i s r) ≤ 1
  vle_right : ∀ i s r, v (right i s r) ≤ 1

def Cut.eval {K X Y R : Type} [Field K] {v : AbsoluteValue K ℝ} [Fintype R]
    (f : Cut v X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def charge {S : Type} (d : S → S → ℝ) (x y z w a b : S) (t u s : ℝ) : ℝ :=
  t * (d x a + d y b) + u * (d z a + d w b) + s * d a b

lemma estimate {S K X Y R : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Fintype Y] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty R]
    (f : Cut v X Y R) (x y z w a b : S) :
    p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) f.eval ≤
      ↑(charge p.dist x y z w a b (vol X) (vol Y) (vol R)) := by
  rw [charge, mul_comm (vol X), mul_comm (vol Y), mul_comm (vol R), add_mul, add_mul]
  unfold vol
  simp only [WithBot.coe_add, ← p.val_wire, ← p.val_tmul]
  let A := X × Y × R
  refine p.val_le_of_pull_contract (Layout.wire a b A)
    (fun (q, s, t) =>
      ((((q.1.1, s.1), (q.1.2, t.1)), ((q.2.1, s.2.1), (q.2.2, t.2.1))), s.2.2, t.2.2))
    (fun h => f.left h.2.1.1 h.2.1.2.1 h.2.1.2.2 * f.right h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (fun _ _ _ h => ⟨⟨⟨⟨h.1.1.1, fun e => congrArg Prod.fst (h.2.1 e)⟩,
      h.1.1.2, fun e => congrArg Prod.fst (h.2.2 e)⟩,
      ⟨h.1.2.1, fun e => congrArg (fun s : A => s.2.1) (h.2.1 e)⟩,
      h.1.2.2, fun e => congrArg (fun s : A => s.2.1) (h.2.2 e)⟩,
      fun e => congrArg (fun s : A => s.2.2) (h.2.1 e),
      fun e => congrArg (fun s : A => s.2.2) (h.2.2 e)⟩)
    ?_ ?_ ?_ ?_
  · refine Function.LeftInverse.injective (g := fun ((((i, r), (j, s)), (k, t), (l, u)), α, β) =>
        (((i, j), (k, l)), (r, t, α), s, u, β)) (fun _ => rfl)
  · refine Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := b) ?_)
    · intro _ _ e; dsimp only; rw [e.2.1 rfl]
    · intro _ _ e; dsimp only; rw [e.2.2 rfl]
  · intro i; rw [map_mul]
    calc v (f.left _ _ _) * v (f.right _ _ _)
        ≤ 1 * 1 := mul_le_mul (f.vle_left ..) (f.vle_right ..) (v.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro q
    simp [A, Fintype.sum_prod_type, wire, Cut.eval, Finset.sum_ite_irrel]

lemma estimate_flip {S K X Y R : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Fintype Y] [Fintype R]
    [Nonempty X] [Nonempty Y] [Nonempty R]
    (f : Cut v X Y R) (x y z w a b : S) :
    p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) (f.eval ∘ flipY) ≤
      ↑(charge p.dist x y w z a b (vol X) (vol Y) (vol R)) := by
  refine le_trans ?_ (estimate p f x y w z a b)
  exact p.val_pull_le _ (f := flipY) (fun _ _ _ h => ⟨h.1, h.2.2, h.2.1⟩)
    (Function.LeftInverse.injective (g := flipY) (fun _ => rfl))

def join {K X Y I : Type} [Field K] [Fintype X]
    (T : X × I → K) (V : Quad X Y → K) (r : (X × I) × Y × Y) : K :=
  ∑ j, T (j, r.1.2) * V ((r.1.1, j), r.2)

lemma join_add {K X Y I : Type} [Field K] [Fintype X]
    {V V' : Quad X Y → K} (T : X × I → K)
    (h : V + V' = tmul (wire X K) (wire Y K)) :
    join T V + join T V' = tmul T (wire Y K) := by
  funext r
  simp only [Pi.add_apply, join, ← Finset.sum_add_distrib, ← mul_add]
  simp only [← Pi.add_apply, h]
  simp [wire]

lemma val_join {S K X Y I : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Fintype Y] [Finite I]
    (L : Layout S I) (T : X × I → K) (V : Quad X Y → K) (x y z w : S) :
    p.val (((Layout.atom x X).prod L).prod (Layout.wire z w Y)) (join T V) ≤
      p.val ((Layout.atom y X).prod L) T +
      p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) V := by
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom y X)
    (fun (r, j) => ((j, r.1.2), (r.1.1, j), r.2)) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2, h.1.1.2⟩, ⟨h.1.1.1, h.2⟩, h.1.2⟩)
    (Function.LeftInverse.injective (g := fun ((j, i), (k, _), s) => (((k, i), s), j)) (fun _ => rfl))
    (Layout.pure_const ..) (by simp) (by simp [join])

/-! ## 3. `PriceGeometry/Slant.lean` -/

lemma vol_nonneg (X : Type) [Finite X] [Nonempty X] : 0 ≤ vol X :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α := X))

private lemma level_bound {Q b : ℕ} (hb : b + 1 ≤ Q) {s : ℝ}
    (h : vol (Level Q b) - vol (Level Q (b + 1)) ≤ -s) :
    vol (Level Q (b + 1)) ≤ exp (log Q - s) * log Q := by
  simp only [vol, Nat.card_eq_fintype_card, card_level] at h ⊢
  have hp : (0 : ℝ) < Q.choose (b + 1) := by exact_mod_cast Nat.choose_pos hb
  have hp' : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ Q)
  refine (log_le_log hp (show _ ≤ (Q : ℝ) ^ (b + 1) from by exact_mod_cast Nat.choose_le_pow ..)).trans ?_
  rw [log_pow]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast show 1 ≤ Q by omega))
  apply (log_le_iff_le_exp (by positivity)).mp
  have he : (Q.choose (b + 1) : ℝ) * (b + 1 : ℕ) ≤ (Q.choose b : ℝ) * Q := by
    exact_mod_cast (Nat.choose_succ_right_eq Q b).le.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hh := log_le_log (mul_pos hp (by positivity)) he
  rw [log_mul hp.ne' (by positivity), log_mul hp'.ne' (by exact_mod_cast show Q ≠ 0 by omega)] at hh
  linarith only [h, hh]

lemma slant {K X : Type} [Field K] (v : AbsoluteValue K ℝ) [Finite X] [Nonempty X]
    {s : ℝ} (h : |s| < vol X) :
    ∃ (Y R R' : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : Fintype R) (_ : Nonempty R) (_ : Fintype R') (_ : Nonempty R')
      (f : Cut v X Y R) (g : Cut v X Y R'),
      vol Y ≤ exp (vol X - |s|) * vol X ∧
      vol R ≤ vol Y + s ∧ vol R' ≤ vol Y - s ∧
      f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K) := by
  let Q := Nat.card X
  let e : X ≃ Fin Q := Finite.equivFin X
  obtain ⟨b, hb, hp, hm⟩ := exists_level Q Nat.card_pos
    (show abs |s| < 1 * log Q from by rw [abs_abs, one_mul]; exact h)
  let Y := Level Q (b + 1)
  let R := Level Q (b + 2)
  let R' := Level Q b
  rw [one_mul] at hp hm
  have hv : vol Y ≤ exp (vol X - |s|) * vol X := level_bound (by omega) hm
  change vol R - vol Y ≤ _ at hp
  change vol R' - vol Y ≤ _ at hm
  have : Nonempty Y := nonempty_Level (by omega)
  have : Nonempty R := nonempty_Level hb
  have : Nonempty R' := nonempty_Level (by omega)
  let f : Cut v X Y R := ⟨fun i r k => create K (e i) k r,
    fun j t k => contract K (e j) t k,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩
  let g : Cut v X Y R' := ⟨fun i t k => create K (e i) t k,
    fun j r k => contract K (e j) k r,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩
  have he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K) := by
    funext ⟨⟨i, j⟩, r, t⟩
    change (∑ k : R, create K (e i) k r * contract K (e j) t k) +
        (create (b := b) K (e i) * contract (b := b) K (e j)) t r = _
    simp_rw [mul_comm (create K (e i) _ r)]
    rw [← Matrix.mul_apply, ← Matrix.add_apply, anticommutator]
    by_cases hij : i = j
    · simp [hij, Matrix.one_apply, wire, eq_comm]
    · simp [hij, wire]
  rcases abs_choice s with hs | hs
  · exact ⟨Y, R, R', inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, f, g, hv, by linarith only [hp, hs], by linarith only [hm, hs], he⟩
  · refine ⟨Y, R', R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g, f, hv, by linarith only [hm, hs], by linarith only [hp, hs], ?_⟩
    funext ⟨q, r, t⟩
    rw [Pi.add_apply, add_comm]
    simpa [flipY, wire, eq_comm] using congrFun he (q, t, r)

/-! ## 4. `PriceGeometry/Splice.lean` -/

def Near {S : Type} (d : S → S → ℝ) (site : Knot → S) (t length h η : ℝ) : Prop :=
  ∀ i j, |d (site i) (site j) - |coord t i - coord t j| * length| *
    (1 + |h|) ≤ η

private lemma Near.err {S : Type} {d : S → S → ℝ} {site : Knot → S} {t length h η : ℝ}
    (hn : Near d site t length h η)
    {A v : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ v) (hb : v ≤ A * (1 + |h|))
    (i j : Knot) :
    |v * d (site i) (site j) - v * (|coord t i - coord t j| * length)| ≤ A * η := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  refine le_trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) ?_
  rw [mul_assoc, mul_comm (1 + |h|)]
  exact mul_le_mul_of_nonneg_left (hn i j) ha

def Routes {S K X Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Fintype Y]
    (V : Quad X Y → K) (site : Knot → S) (t s e : ℝ) (q : Knot) : Prop :=
  ∀ (i j : Knot), j = i ∨ j = q →
    p.val ((Layout.wire (site i) (site j) X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(p.dist (site R) (site L) * vol Y + (coord t i - coord t j) * s + e)

private lemma abs_LR {t : ℝ} (ht : t ∈ Set.Icc 0 1) (i : Knot) :
    |coord t L - coord t i| = coord t i ∧ |coord t R - coord t i| = 1 - coord t i := by
  simpa [coord, Set.mem_Icc] using coord_mem ht i

private lemma ideal {t length s r u : ℝ} (ht : t ∈ Set.Icc 0 1) {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r - u) * length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r - u) * length ≤ -s))
    (i j : Knot) (hj : j = i ∨ j = q) :
    u * (|coord t q' - coord t i| * length + |coord t q - coord t j| * length) +
        r * (|coord t i - coord t j| * length) ≤
      length * u + (coord t i - coord t j) * s := by
  rw [abs_sub_comm (coord t i)]
  rcases hj with rfl | rfl
  · rcases hq with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, sub_self, abs_zero] <;> exact le_of_eq (by ring)
  · rw [sub_self, abs_zero]
    rcases hq with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, coord]
    · linarith only [mul_le_mul_of_nonneg_right h (coord_mem ht i).1]
    · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (coord_mem ht i).2)]

private lemma by_charge {S K X Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t length s r : ℝ} (ht : t ∈ Set.Icc 0 1) {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r - vol Y) * length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r - vol Y) * length ≤ -s))
    {site : Knot → S} {h η : ℝ} (hn : Near p.dist site t length h η)
    {A : ℝ} (ha : 0 ≤ A) (hx : vol X ≤ A * (1 + |h|)) (hy : vol Y ≤ A * (1 + |h|))
    (hr0 : 0 ≤ r) (hr : r ≤ A * (1 + |h|))
    {V : Quad X Y → K}
    (hv : ∀ x y, p.val ((Layout.wire x y X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(charge p.dist x y (site q') (site q) x y (vol X) (vol Y) r)) :
    Routes p V site t s (6 * A * η) q := by
  intro i j hj
  refine (hv _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have xe (k) := le_of_abs_le (hn.err ha (vol_nonneg _) hx k k)
  simp only [sub_self, abs_zero, zero_mul, mul_zero, sub_zero] at xe
  have ye := hn.err ha (vol_nonneg _) hy
  have rl := (abs_le.mp (ye R L)).1
  rw [coord, coord, sub_zero, abs_one, one_mul] at rl
  unfold charge
  linarith only [ideal ht hq i j hj, xe i, xe j, le_of_abs_le (ye q' i),
    le_of_abs_le (ye q j), rl, le_of_abs_le (hn.err ha hr0 hr i j)]

private lemma routes_zero {S K X Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Fintype Y]
    (site : Knot → S) (t s e : ℝ) (q : Knot) :
    Routes p (0 : Quad X Y → K) site t s e q := by
  intros i j _
  rw [p.val_zero]
  exact bot_le

private lemma routes_id {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) [Fintype X] [Nonempty X]
    {t length s : ℝ} (ht : t ∈ Set.Icc 0 1) {q : Knot}
    (hq : (q = L ∧ vol X * length ≤ s) ∨ (q = R ∧ vol X * length ≤ -s))
    {site : Knot → S} {h η : ℝ} (hn : Near p.dist site t length h η)
    {A : ℝ} (ha : 0 ≤ A) (hx : vol X ≤ A * (1 + |h|)) :
    Routes p (tmul (wire X K) (wire Unit K)) site t s (6 * A * η) q := by
  have hu : vol Unit = 0 := by simp [vol]
  apply by_charge p ht (r := vol X) (q' := if q = L then R else L) _ hn ha hx
    (by rw [hu]; positivity) (vol_nonneg _) hx
  · intro x y
    rw [p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_add, WithBot.coe_le_coe]
    unfold charge
    change p.dist _ _ * vol X + _ * vol Unit ≤ _
    rw [hu]
    linarith only [mul_nonneg (vol_nonneg X) (add_nonneg (p.dist_nonneg x x) (p.dist_nonneg y y))]
  · rcases hq with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [hu, h]

lemma splice {t length C : ℝ} (ht : t ∈ Set.Icc 0 1) (hl : 0 ≤ length) (hc : 0 ≤ C) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
      {na : Bool} {k : ℝ} (p : QPrice S v na k) [Fintype X] [Nonempty X]
      {site : Knot → S} {h η : ℝ}, Near p.dist site t length h η → vol X ≤ C + |h| →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V site t (length * h + c) (D * η) L ∧
        Routes p V' site t (length * h + c) (D * η) R := by
  let b := c / length
  let A := (1 + exp (C + |b|)) * (C + 1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨6 * A, by positivity, ?_⟩
  intro S K X _ v na k p _ _ site h η hn hx
  have hb : vol X + exp (C + |b|) * vol X ≤ A * (1 + |h|) := by
    rw [← one_add_mul]
    unfold A
    rw [mul_assoc _ (C + 1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hx, mul_nonneg hc (abs_nonneg h)]
  have hX : vol X ≤ A * (1 + |h|) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (vol_nonneg X))) hb
  rcases le_or_gt (vol X * length) (length * h + c) with he | he
  · exact ⟨Unit, inferInstance, inferInstance, _, 0, add_zero _,
      routes_id p ht (.inl ⟨rfl, he⟩) hn ha hX, routes_zero p _ _ _ _ _⟩
  rcases le_or_gt (vol X * length) (-(length * h + c)) with he' | he'
  · exact ⟨Unit, inferInstance, inferInstance, 0, _, zero_add _, routes_zero p _ _ _ _ _,
      routes_id p ht (.inr ⟨rfl, he'⟩) hn ha hX⟩
  have hpos : 0 < length :=
    hl.lt_of_ne (by intro h0; rw [← h0] at he he'; linarith only [he, he'])
  have heq : (h + b) * length = length * h + c := by
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', mul_comm h]
  rw [← heq] at he he' ⊢
  rw [← neg_mul] at he'
  have hs := lt_of_mul_lt_mul_right he hl
  have hs' := lt_of_mul_lt_mul_right he' hl
  obtain ⟨Y, I, J, _, _, _, _, _, _, f, g, hy, hi, hj, he⟩ := slant v (max_lt hs hs')
  have hfee : vol X + vol Y ≤ A * (1 + |h|) := by
    refine le_trans (add_le_add le_rfl (le_trans hy (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (vol_nonneg _)))) hb
    have ht' : |h| ≤ |h + b| + |b| := by simpa using abs_add_le (h + b) (-b)
    linarith only [hx, ht']
  have hY : vol Y ≤ A * (1 + |h|) :=
    le_trans (le_add_of_nonneg_left (vol_nonneg _)) hfee
  refine ⟨Y, inferInstance, inferInstance, _, _, he, ?_, ?_⟩
  · apply by_charge p ht (r := vol I) (.inl ⟨rfl, rfl, ?_⟩) hn ha hX hY
      (vol_nonneg _) (by linarith only [hi, hfee, hs]) (fun x y => estimate p f ..)
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [hi]
  · apply by_charge p ht (r := vol J) (.inr ⟨rfl, rfl, ?_⟩) hn ha hX hY
      (vol_nonneg _) (by linarith only [hj, hfee, hs']) (fun x y => estimate_flip p g ..)
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [hj]

/-! ## 5. `PriceGeometry/Controls.lean` -/

lemma leg_vol_le {S A X : Type} [Finite A] [Nonempty A] [Finite X]
    (M : Layout S A) (s : S) (g : A → X)
    (h : ∀ a b, g a = g b → M.rel s a b) :
    vol (M.Leg s) ≤ vol X := by
  apply log_le_log (by exact_mod_cast Nat.card_pos)
  norm_cast
  refine Nat.card_le_card_of_injective (fun x => g x.out) ?_
  intro x y e
  simpa only [M.coord_out] using (M.coord_eq_iff ..).mpr (h _ _ e)

def place {J S : Type} (site : J → Knot → S) (z : Grid J) : J → S := fun j => site j (z j)

def sched {J S : Type} (site : J → Knot → S) (z : Grid J) : J ⊕ S → S := Sum.elim (place site z) id

def Controls {J S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) (site : J → Knot → S)
    (cap : J → ℝ) (F : Grid J → ℝ) (B : ℝ) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (M' : Layout (J ⊕ S) A),
    (∀ j, vol (M'.Leg (.inl j)) ≤ cap j) → ∀ (T : A → K) (r : ℝ),
    (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z)) →
    p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r + B)

lemma Controls.mono {J S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    {p : QPrice S v na k} {site : J → Knot → S} {cap : J → ℝ} {F : Grid J → ℝ} {B B' : ℝ}
    (h : Controls p site cap F B) (le : B ≤ B') :
    Controls p site cap F B' := by
  intro A _ _ N hN T r hT
  exact (h N hN T r hT).trans (WithBot.coe_le_coe.mpr (by gcongr))

private lemma focus {J S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    {p : QPrice S v na k} {site : J → Knot → S} {cap : J → ℝ} {F : Grid J → ℝ} {B : ℝ}
    (j : J)
    (h : ∀ {X I : Type} [Fintype X] [Nonempty X] [Finite I] [Nonempty I]
      (N : Layout (J ⊕ S) I) (_ : Sum.inl j ∉ N.supp),
      let M' := (Layout.atom (.inl j) X).prod N
      vol X ≤ cap j →
      (∀ l, vol (M'.Leg (.inl l)) ≤ cap l) →
      ∀ (T : X × I → K) (r : ℝ),
      (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z)) →
      p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r + B)) :
    Controls p site cap F B := by
  intro A _ _ M' hM T r hT
  obtain ⟨X, I, _, _, _, N, e, hcard, hj, rfl⟩ := PriceCore.layout_exists_split M' (.inl j)
  have : Nonempty I := ⟨(e Classical.ofNonempty).2⟩
  let := Fintype.ofFinite X
  simp_rw [Layout.map_comap] at hT ⊢
  rw [show T = (T ∘ e.symm) ∘ e by ext; simp] at hT ⊢
  simp_rw [p.val_comap] at hT ⊢
  refine h N hj ?_ ?_ _ _ hT
  · simpa only [vol, hcard] using hM j
  · intro l
    let N' := (Layout.atom (.inl j) X).prod N
    refine le_trans (leg_vol_le _ _ ((N'.comap e).coord (.inl l) ∘ e.symm) ?_) (hM l)
    intro x y he
    have a := ((N'.comap e).coord_eq_iff _ _ _).mp he
    change N'.rel _ (e _) (e _) at a
    simpa only [Equiv.apply_symm_apply] using a

private lemma sched_update {J S I : Type} {site : J → Knot → S} (N : Layout (J ⊕ S) I)
    (j : J) (hj : Sum.inl j ∉ N.supp) (z : Grid J) (q : Knot) :
    N.map (sched site (Function.update z j q)) = N.map (sched site z) := by
  apply N.map_congr
  rintro (l | s) hs
  · change site l _ = site l (z l)
    have ne : l ≠ j := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]
  · rfl

private abbrev child {J S A : Type} (M' : Layout (J ⊕ S) A) (site : J → Knot → S)
    (j : J) (Y : Type) :=
  M'.prod (Layout.wire (.inr (site j R)) (.inr (site j L)) Y)

private lemma child_val {J S A : Type} {site : J → Knot → S} (N : Layout (J ⊕ S) A)
    (j : J) (z : Grid J) (Y : Type) :
    (child N site j Y).map (sched site z) =
      (N.map (sched site z)).prod (Layout.wire (site j R) (site j L) Y) := by
  simp only [child, Layout.wire, Layout.map_prod, Layout.map_atom]
  rfl

private lemma on_branch {J S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    {p : QPrice S v na k} {site : J → Knot → S} {cap : J → ℝ} {F : Grid J → ℝ} {B : ℝ}
    (j : J) {t s e : ℝ} {q : Knot}
    (hq : Controls p site cap (shave t F j s q) B)
    {X Y I : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Finite I] [Nonempty I]
    (N : Layout (J ⊕ S) I) (hj : Sum.inl j ∉ N.supp)
    (T : X × I → K) (r : ℝ)
    (V : Quad X Y → K) (hV : Routes p V (site j) t s e q) :
    let N' := (Layout.atom (.inl j) X).prod N
    (∀ l, vol (N'.Leg (.inl l)) ≤ cap l) →
    (∀ z, p.val (N'.map (sched site z)) T ≤ ↑(r + F z)) →
    p.val ((child N' site j Y).map (sched site (fun _ => M))) (join T V) ≤
      ↑(r + e + p.dist (site j R) (site j L) * vol Y + B) := by
  intro N' hN hT
  refine hq _ ?_ _ _ ?_
  · intro l
    refine le_trans (leg_vol_le _ _ (N'.coord (.inl l) ∘ Prod.fst) ?_) (hN l)
    intro x y he
    exact ⟨(N'.coord_eq_iff ..).mp he, by simp [Layout.wire]⟩
  · intro z
    rw [child_val]
    have split (z) : N'.map (sched site z) =
        (Layout.atom (site j (z j)) X).prod (N.map (sched site z)) := by
      rw [show N' = (Layout.atom (.inl j) X).prod N from rfl, Layout.map_prod, Layout.map_atom]
      rfl
    simp_rw [split] at hT ⊢
    unfold shave
    rcases min_choice (F z) (F (Function.update z j q) + (coord t (z j) - coord t q) * s) with hl | hr
    · rw [hl]
      refine (val_join p _ T V _ _ _ _).trans ((add_le_add (hT z) (hV _ _ (.inl rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)
    · rw [hr]
      have hl := hT (Function.update z j q)
      rw [sched_update N j hj, Function.update_self] at hl
      refine (val_join p _ T V _ _ _ _).trans ((add_le_add hl (hV _ _ (.inr rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)

def toll {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    [Fintype S] (p : QPrice S v na k) : ℝ :=
  p.width Finset.univ * log 2

lemma toll_nonneg {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    [Fintype S] (p : QPrice S v na k) : 0 ≤ toll p :=
  mul_nonneg (p.width_nonneg _) (log_nonneg (by norm_num))

lemma Controls.split {J S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    [Fintype S] {p : QPrice S v na k} {site : J → Knot → S} {cap : J → ℝ} {F : Grid J → ℝ} {B : ℝ}
    {t s e : ℝ} {j : J}
    (hL : Controls p site cap (shave t F j s L) B)
    (hR : Controls p site cap (shave t F j s R) B)
    (h : ∀ {X : Type} [Fintype X] [Nonempty X], vol X ≤ cap j →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V (site j) t s e L ∧ Routes p V' (site j) t s e R) :
    Controls p site cap F (B + e + toll p) := by
  have : Nonempty S := ⟨site j M⟩
  apply focus j
  intro X I _ _ _ _ N hj N' hx hN T r hT
  obtain ⟨Y, _, _, V, V', he, hv, hv'⟩ := h hx
  have both := max_le (on_branch j hL N hj T r V hv hN hT)
    (on_branch j hR N hj T r V' hv' hN hT)
  have u := le_trans (p.val_add_le Finset.univ_nonempty (by simp) _ _) (add_le_add both le_rfl)
  rw [join_add T he, child_val, p.val_tmul, p.val_wire, ← WithBot.coe_add] at u
  refine WithBot.le_of_add_le_add_right (by simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true]) (u.trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  unfold toll vol
  exact le_of_eq (by ring)

/-! ## 6. `PriceGeometry/Landscape.lean` -/

def Drift {J : Type} (t : ℝ) (length h : J → ℝ) (bias : Grid J → ℝ) : Prop :=
  ∀ z j i, bias z = bias (Function.update z j i) +
    (coord t (z j) - coord t i) * (length j * h j)

lemma Drift.zero {J : Type} (t : ℝ) (length : J → ℝ) : Drift t length 0 0 := by
  simp [Drift]

private lemma Drift.shave_eq {J : Type} {t : ℝ} {length h : J → ℝ} {bias : Grid J → ℝ}
    (hb : Drift t length h bias) {m : ℝ} (hm : 0 ≤ m) (f : Grid J → ℝ) (j : J) (c : ℝ) (i : Knot) :
    shave t (fun z => m * (bias z + f z)) j (length j * (m * h j) + m * c) i =
      fun z => m * (bias z + shave t f j c i z) := by
  funext z
  unfold shave
  rw [← min_add_add_left, mul_min_of_nonneg _ _ hm]
  congr 1
  rw [hb z j i]
  ring

private def Proof {J : Type} (t : ℝ) (length : J → ℝ) (b : ℝ) (f : Grid J → ℝ) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ m : ℝ, 1 ≤ m → ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {S K : Type} [Fintype S] [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
        (p : QPrice S v na k) (site : J → Knot → S)
        (η : ℝ) (h : J → ℝ) (bias : Grid J → ℝ), 0 ≤ η →
        (∀ j, Near p.dist (site j) t (length j) (h j) η) →
        Drift t length h bias →
        Controls p site (fun j => m * (C + |h j|))
          (fun z => m * (bias z + f z))
          (m * (bias (fun _ => M) + b) + N * toll p + D * η)

private lemma near_mul {S : Type} {d : S → S → ℝ} {site : Knot → S}
    {t ℓ x η m : ℝ} (hn : Near d site t ℓ x η) (hm : 1 ≤ m) :
    Near d site t ℓ (m * x) (m * η) := by
  intro i j
  have m0 := zero_le_one.trans hm
  rw [abs_mul m, abs_of_nonneg m0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn i j) m0)
  rw [mul_left_comm m, mul_add m, mul_one]
  gcongr

private lemma proof_start {J : Type} {t b : ℝ} {length : J → ℝ} {f : Grid J → ℝ}
    (hf : f (fun _ => M) < b) : Proof t length b f := by
  refine ⟨0, le_rfl, fun m hm _ _ => ⟨0, le_rfl, ?_⟩⟩
  intro S K _ _ v na k p site η h bias _ _ _ A _ _ N _ T r hT
  refine (hT _).trans (WithBot.coe_le_coe.mpr ?_)
  simp only [zero_mul, add_zero]
  have := zero_le_one.trans hm
  gcongr

private lemma proof_step {J : Type} {t b : ℝ} {length : J → ℝ} {f : Grid J → ℝ}
    (ht : t ∈ Set.Icc 0 1) (hl : ∀ j, 0 ≤ length j) {j : J} {c : ℝ}
    (hL : Proof t length b (shave t f j c L))
    (hR : Proof t length b (shave t f j c R)) :
    Proof t length b f := by
  obtain ⟨NL, nL, hL⟩ := hL
  obtain ⟨NR, nR, hR⟩ := hR
  refine ⟨max NL NR + 1, by positivity, ?_⟩
  intro m hm C hc
  obtain ⟨DL, dL, hL⟩ := hL m hm C hc
  obtain ⟨DR, dR, hR⟩ := hR m hm C hc
  have m0 := zero_le_one.trans hm
  obtain ⟨D, dd, hd⟩ := splice ht (hl j) (mul_nonneg m0 hc) (m * c)
  refine ⟨max DL DR + D * m, by positivity, ?_⟩
  intro S K _ _ v na k p site η h bias hη hn hb
  have toll0 := toll_nonneg p
  rw [show m * (bias (fun _ => M) + b) + (max NL NR + 1) * toll p +
          (max DL DR + D * m) * η =
        (m * (bias (fun _ => M) + b) + max NL NR * toll p + max DL DR * η)
          + D * (m * η) + toll p by ring]
  apply Controls.split (t := t) (s := length j * (m * h j) + m * c) (j := j)
  · rw [hb.shave_eq m0]
    exact Controls.mono (hL p site η h bias hη hn hb) (by gcongr <;> exact le_max_left ..)
  · rw [hb.shave_eq m0]
    exact Controls.mono (hR p site η h bias hη hn hb) (by gcongr <;> exact le_max_right ..)
  · intro X _ _ hx
    exact hd p (near_mul (hn j) hm)
      (by rwa [abs_mul, abs_of_nonneg m0, ← mul_add])

private lemma lift_vol {J S X : Type} [Finite X] [Nonempty X] (N : Layout J X) (j : J) (n : ℕ) :
    vol (((N.pow n).map (Sum.inl : J → J ⊕ S)).Leg (.inl j)) ≤ n * vol (N.Leg j) := by
  refine le_trans (leg_vol_le _ _ (fun x i => N.coord j (x i)) ?_) ?_
  · intro x y e l el
    have : l = j := Sum.inl.inj el
    subst l
    exact fun i => (N.coord_eq_iff ..).mp (congrFun e i)
  · simp [vol, Nat.card_fun, log_pow]

private lemma lift_amplify {J S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) (site : J → Knot → S) [Finite X] [Nonempty X]
    {n : ℕ} (hn : 0 < n) {cap : J → ℝ} {f : Grid J → ℝ} {b : ℝ}
    (hh : Controls p site (fun j => n * cap j) (fun z => n * f z) (n * b))
    (N : Layout J X) (T : X → K)
    (hcap : ∀ j, vol (N.Leg j) ≤ cap j)
    (hf : ∀ z, p.val (N.map (place site z)) T ≤ ↑(f z)) :
    p.val (N.map (place site (fun _ => M))) T ≤ ↑b := by
  have e (z) : (((N.pow n).map Sum.inl).map (sched site z)) =
      (N.map (place site z)).pow n := by
    rw [← Layout.map_comp, Layout.pow, Layout.map_pi]
    rfl
  have aux := hh ((N.pow n).map Sum.inl)
    (fun j => (lift_vol N j n).trans (mul_le_mul_of_nonneg_left (hcap j) (by positivity)))
    (tpow T n) 0 (by
      intro z
      dsimp only
      rw [e, p.val_tpow, zero_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (hf z) n)
  rw [e, p.val_tpow, zero_add] at aux
  revert aux
  generalize p.val _ T = x
  induction x
  · exact fun _ => bot_le
  rw [← WithBot.coe_nsmul, nsmul_eq_mul, WithBot.coe_le_coe, WithBot.coe_le_coe]
  exact fun h => le_of_mul_le_mul_right (by rwa [mul_comm _ (n : ℝ), mul_comm b]) (by positivity)

lemma landscape {J : Type} [Fintype J] {t b C : ℝ} {length : J → ℝ} {f : Grid J → ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hl : ∀ j, 0 ≤ length j)
    (hf : (1 - t) * f (fun _ => L) + t * f (fun _ => R) < b) (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
      (p : QPrice S v na k) (site : J → Knot → S) (a : S),
    p.dist a a ≤ C → (∀ j i, p.dist a (site j i) ≤ C) →
    ∀ (h : J → ℝ), (∀ j, Near p.dist (site j) t (length j) (h j) η) →
    ∀ (bias : Grid J → ℝ), Drift t length h bias →
    ∀ [Finite X] [Nonempty X] (N : Layout J X) (T : X → K),
      (∀ j, vol (N.Leg j) ≤ C + |h j|) →
      (∀ z, p.val (N.map (place site z)) T ≤ ↑(bias z + f z)) →
      p.val (N.map (place site (fun _ => M))) T ≤ ↑(bias (fun _ => M) + b) := by
  obtain ⟨b', hf', hb'⟩ := exists_between hf
  obtain ⟨A, hA, hP⟩ := bootstrap ht (Proof t length b')
    (fun _ => proof_start)
    (fun _ _ _ => proof_step ⟨ht.1.le, ht.2.le⟩ hl)
    f hf'
  let S' := Option (J × Knot)
  let T₀ := (C + ∑ _ : S', C) * log 2
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((A * T₀ + 1) / (b - b')))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hb')] at hn
  have hn' : 0 < n := by exact_mod_cast hn.1
  obtain ⟨D, hD, hB⟩ := hP n (by exact_mod_cast hn') C hc
  obtain ⟨η, hη, hD'⟩ : ∃ η : ℝ, 0 < η ∧ D * η ≤ 1 :=
    ⟨1 / (D + 1), by positivity, by rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]; linarith⟩
  refine ⟨η, hη, ?_⟩
  intro S K X _ v na k p site a ha hsite h hnear bias hb _ _ N T hcap hp
  let g : S' → S := fun x => Option.elim x a (fun z => site z.1 z.2)
  let q := p.pull g
  let site' (j : J) (i : Knot) : S' := some (j, i)
  have htoll : toll q ≤ T₀ := by
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    have hd (x) : q.dist none x ≤ C := by
      rw [show q = p.pull g from rfl, pull_dist]
      cases x
      · exact ha
      · exact hsite _ _
    exact (q.width_le_star none _).trans (add_le_add (hd _) (Finset.sum_le_sum (fun _ _ => hd _)))
  have eq (z) : p.val (N.map (place site z)) T = q.val (N.map (place site' z)) T := by
    unfold q; rw [pull_val, ← Layout.map_comp]; rfl
  simp_rw [eq] at hp ⊢
  refine lift_amplify q site' hn' ?_ N T hcap hp
  refine Controls.mono (hB q site' η h bias hη.le ?_ hb) ?_
  · intro j i l
    rw [show q = p.pull g from rfl, pull_dist]
    exact hnear j i l
  · linarith only [hn.2, hD', mul_le_mul_of_nonneg_left htoll hA]

end Conjectures.Bsd.ShaStarGrowStepV1.Geo
