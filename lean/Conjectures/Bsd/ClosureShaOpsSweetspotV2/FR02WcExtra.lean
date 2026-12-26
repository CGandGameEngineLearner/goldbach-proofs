import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0aContinuity
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0bSpec

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`fs_fee_rebuild_proof`).
Source: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2`
(`OAI/NumberTheory/ShaFiniteness/Bundle/WC/{Grade,Modify,Neutral,Interval,Ortho,PiOps,Quote}.lean`
+ `OAI/NumberTheory/ShaFiniteness/Bundle/Stage/More.lean` `Ortho`).

Directly anchored on `ClosureShaAvImpossibleV1.WC` + `RcBundleBuild.{W0aContinuity,W0bSpec}`.
Zero `p283`, zero blacklisted imports, complete proofs.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Filter
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-! ## 1. Orthogonal Projectors (`Bundle/Stage/More.lean`) -/

namespace Stage.Obj.Hom

variable {C : Stage} {X : C.Obj} {f : Stage.Obj.Hom X X}

theorem projector_apply (hf : f * f = f) {x} (hx : x ∈ f.range) : f x = x := by
  obtain ⟨y, rfl⟩ := mem_range.mp hx
  rw [← mul_apply, hf]

theorem projector_map_eq (hf : f * f = f) {U} (h : U ≤ f.range) : f.map U = U :=
  le_antisymm (map_le.mpr fun _ hx => by rw [projector_apply hf (h hx)]; exact hx)
    (fun _ hx => mem_map.mpr ⟨_, hx, projector_apply hf (h hx)⟩)

theorem projector_disjoint (hf : f * f = f) : f.range ⊓ f.ker = ⊥ :=
  bot_unique fun _ hx =>
    (projector_apply hf hx.1).symm.trans hx.2

theorem projector_split (hf : f * f = f) {U} (h : f.Stable U) :
    U ⊓ f.ker ⊔ f.map U = U := by
  refine (sup_le inf_le_left h).antisymm ?_
  intro x hx
  have m := f.map_mem hx
  refine Cut.mem_sup.mpr ⟨x - f x, ⟨U.sub_mem hx (h m), ?_⟩, _, m, sub_add_cancel ..⟩
  change f _ = 0
  rw [map_sub, ← mul_apply, hf, sub_self]

theorem map_inf_proj (hf : f * f = f) {U V} (hu : f.Stable U) (hv : f.Stable V) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  rw [map_eq_inf hf (Stable.inf hu hv), map_eq_inf hf hu, map_eq_inf hf hv]
  apply Cut.ext; intro x; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩

end Stage.Obj.Hom

structure StageOrtho {C : Stage} {X : C.Obj} {ι : Type*} (p : ι → Stage.Obj.Hom X X) : Prop where
  sq (i : ι) : p i * p i = p i
  mul {i j : ι} : i ≠ j → p i * p j = 0

namespace StageOrtho

variable {C : Stage} {X : C.Obj} {ι : Type*} {p : ι → Stage.Obj.Hom X X}

theorem stable_map (hp : StageOrtho p) (U : X.Cut) (i j : ι) : (p i).Stable ((p j).map U) := by
  rcases eq_or_ne i j with rfl | hne
  · change (p i).map ((p i).map U) ≤ (p i).map U
    rw [← Stage.Obj.Hom.mul_map, hp.sq i]
  · change (p i).map ((p j).map U) ≤ (p j).map U
    rw [← Stage.Obj.Hom.mul_map, hp.mul hne, Stage.Obj.Hom.zero_map]
    exact bot_le

theorem le_of_map_le [Fintype ι] (h1 : ∑ i, p i = 1) {U V : X.Cut}
    (h : ∀ i, (p i).map U ≤ V) : U ≤ V := by
  intro x hx
  have hx' : x = (∑ i, p i) x := by rw [h1]; rfl
  rw [hx', Stage.Obj.Hom.sum_apply]
  exact V.sg.sum_mem fun i _ => h i (Stage.Obj.Hom.mem_map.mpr ⟨x, hx, rfl⟩)

theorem iSup_map [Fintype ι] [C.Full] (h1 : ∑ i, p i = 1) {U : X.Cut}
    (hs : ∀ i, (p i).Stable U) : (⨆ i, (p i).map U) = U :=
  le_antisymm (iSup_le hs) (le_of_map_le h1 fun i => le_iSup (fun j => (p j).map U) i)

theorem map_iSup_map (hp : StageOrtho p) [Fintype ι] [C.Full] (U : ι → X.Cut) (i : ι) :
    (p i).map (⨆ j, (p j).map (U j)) = (p i).map (U i) := by
  rw [Stage.Obj.Hom.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rcases eq_or_ne i j with rfl | hne
    · rw [← Stage.Obj.Hom.mul_map, hp.sq i]
    · rw [← Stage.Obj.Hom.mul_map, hp.mul hne, Stage.Obj.Hom.zero_map]; exact bot_le
  · refine le_trans ?_ (le_iSup (fun j => (p i).map ((p j).map (U j))) i)
    rw [← Stage.Obj.Hom.mul_map, hp.sq i]

end StageOrtho

/-! ## 2. `WC.Bundle` Grading, Basic, Modify, Neutral, Ortho, PiOps, Quote -/

namespace WC.Bundle

open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem price_top (A : W.Bundle) : A.price ⊤ = A.mass := rfl

theorem deg_bot' (A : W.Bundle) : A.deg ⊥ = 0 := Sound.deg_bot A
theorem good_bot' (A : W.Bundle) : A.Good ⊥ := by simp [Good, deg_bot']
theorem price_bot' (A : W.Bundle) : A.price ⊥ = 0 := price_eq A (show A.deg ⊥ = ((0 : ℝ) : WithBot ℝ) from deg_bot' A)
theorem neutral_bot' (A : W.Bundle) : A.Neutral ⊥ := deg_bot' A
theorem good_top' (A : W.Bundle) : A.Good ⊤ := Sound.good_top A
theorem deg_top' (A : W.Bundle) : A.deg ⊤ = ↑A.mass := (good_top' A).price

theorem Semistable.mass_zero {A : W.Bundle} (h : A.Semistable) : A.mass = 0 :=
  price_eq A h.top

theorem Neutral.good {A : W.Bundle} {X : A.obj.Cut} (h : A.Neutral X) : A.Good X := by
  rw [Good, h]; exact WithBot.coe_ne_bot

theorem Neutral.price {A : W.Bundle} {X : A.obj.Cut} (h : A.Neutral X) : A.price X = 0 :=
  price_eq A (show A.deg X = ((0 : ℝ) : WithBot ℝ) from h)

theorem Fee.mono' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj} {k t : ℝ}
    (h : A.Fee B f k) (hle : k ≤ t) : A.Fee B f t :=
  le_trans h (add_le_add_right (WithBot.coe_le_coe.mpr hle) _)

theorem Fee.rational' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ}
    (h : A.Fee B f k) : A.Rational B f := ⟨k, h⟩

theorem Fee.grade' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ}
    (h : A.Fee B f k) (X : A.obj.Cut) (Y : B.obj.Cut) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  simpa using Sound.rebate h X Y ∅ 0 (by simp)

theorem Integral.grade' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Integral B f) (X : A.obj.Cut) (Y : B.obj.Cut) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) := by
  simpa using Fee.grade' h X Y

theorem Fee.map' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ}
    (h : A.Fee B f k) (X : A.obj.Cut) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) + ↑k := by
  have := Fee.grade' h X ⊥; rw [deg_bot' B, add_zero, sup_bot_eq] at this; exact this

theorem Integral.map' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Integral B f) (X : A.obj.Cut) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) := by
  have := Integral.grade' h X ⊥; rw [deg_bot' B, add_zero, sup_bot_eq] at this; exact this

theorem Integral.map_inj' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Integral B f) (hf : Function.Injective f) (X : A.obj.Cut) :
    A.deg X ≤ B.deg (f.map X) := by
  have := Integral.map' h X; rw [Stage.Obj.Hom.ker_eq_bot.mpr hf, inf_bot_eq, deg_bot' A, zero_add] at this; exact this

theorem supermod' (A : W.Bundle) (X Y : A.obj.Cut) :
    A.deg X + A.deg Y ≤ A.deg (X ⊓ Y) + A.deg (X ⊔ Y) := by
  have := Integral.grade' (Sound.integral_id A) X Y; rwa [Stage.Obj.Hom.id_comap, Stage.Obj.Hom.id_map] at this

theorem Rational.grade' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Good X) (hy : B.Good Y) :
    A.Good (X ⊓ f.comap Y) ∧ B.Good (f.map X ⊔ Y) := by
  obtain ⟨k, h⟩ := h
  have t := Fee.grade' h X Y
  rw [hx.price, hy.price, ← WithBot.coe_add] at t
  have hne : A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k ≠ ⊥ :=
    ((WithBot.bot_lt_coe _).trans_le t).ne'
  simp only [ne_eq, WithBot.add_eq_bot, not_or] at hne
  exact ⟨hne.1.1, hne.1.2⟩

theorem Rational.map' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {X : A.obj.Cut} (hx : A.Good X) : B.Good (f.map X) := by
  have := (Rational.grade' h hx (good_bot' B)).2; rwa [sup_bot_eq] at this

theorem Rational.comap' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {Y : B.obj.Cut} (hy : B.Good Y) : A.Good (f.comap Y) := by
  have := (Rational.grade' h (good_top' A) hy).1; rwa [top_inf_eq] at this

theorem Rational.ker' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Rational B f) : A.Good f.ker := Rational.comap' h (good_bot' B)

theorem Good.inf' {A : W.Bundle} {X Y : A.obj.Cut} (hx : A.Good X) (hy : A.Good Y) :
    A.Good (X ⊓ Y) := by
  have := (Rational.grade' (Fee.rational' (Sound.integral_id A)) hx hy).1; rwa [Stage.Obj.Hom.id_comap] at this

theorem Good.sup' {A : W.Bundle} {X Y : A.obj.Cut} (hx : A.Good X) (hy : A.Good Y) :
    A.Good (X ⊔ Y) := by
  have := (Rational.grade' (Fee.rational' (Sound.integral_id A)) hx hy).2; rwa [Stage.Obj.Hom.id_map] at this

theorem deg_sub' (A : W.Bundle) (U : A.obj.Cut) (h : A.Good U) (X : U.sub.Cut) :
    (A.sub U h).deg X = A.deg (U.incl.map X) := Sound.deg_sub A U h X

theorem deg_quot' (A : W.Bundle) (U : A.obj.Cut) (h : A.Good U) (X : U.quot.Cut) :
    (A.quot U h).deg X = A.deg (U.proj.comap X) + ↑(-A.price U) := Sound.deg_quot A U h X

theorem mass_sub' (A : W.Bundle) (U : A.obj.Cut) (h : A.Good U) :
    (A.sub U h).mass = A.price U := by
  apply price_eq
  have he : U.incl.map ⊤ = U := by apply Cut.ext; intro x; exact ⟨fun hx => let ⟨y, _, hy⟩ := Stage.Obj.Hom.mem_map.mp hx; hy ▸ y.property, fun hx => Stage.Obj.Hom.mem_map.mpr ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  have h1 := Sound.deg_sub A U h ⊤; rw [he, h.price] at h1; exact h1

theorem mass_quot' (A : W.Bundle) (U : A.obj.Cut) (h : A.Good U) :
    (A.quot U h).mass = A.mass - A.price U := by
  apply price_eq
  have he : U.proj.comap ⊤ = ⊤ := by apply Cut.ext; intro x; exact ⟨fun _ => trivial, fun _ => trivial⟩
  have h1 := Sound.deg_quot A U h ⊤; rw [he, deg_top' A, ← WithBot.coe_add, ← sub_eq_add_neg] at h1; exact h1

theorem good_sub' (A : W.Bundle) (U : A.obj.Cut) (h : A.Good U) (X : U.sub.Cut) :
    (A.sub U h).Good X ↔ A.Good (U.incl.map X) := by
  simp [Good, deg_sub']

theorem deg_prod' (A B : W.Bundle) (X : A.obj.Cut) (Y : B.obj.Cut) :
    (A.prod B).deg (X.prod Y) = A.deg X + B.deg Y := Sound.deg_prod A B X Y

theorem mass_prod' (A B : W.Bundle) : (A.prod B).mass = A.mass + B.mass := by
  apply price_eq
  have ht : (⊤ : (A.prod B).obj.Cut) = (⊤ : A.obj.Cut).prod ⊤ := by
    apply Cut.ext; rintro ⟨x, y⟩; exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  have hp := Sound.deg_prod A B (⊤ : A.obj.Cut) (⊤ : B.obj.Cut)
  rw [deg_top' A, deg_top' B, ← WithBot.coe_add] at hp
  exact (congrArg (A.prod B).deg ht).trans hp

theorem Fee.comp' {A B C : W.Bundle} {f : Stage.Obj.Hom B.obj C.obj}
    {f' : Stage.Obj.Hom A.obj B.obj} {k k' : ℝ}
    (h : B.Fee C f k) (h' : A.Fee B f' k') : A.Fee C (f.comp f') (k + k') :=
  Sound.compFee h h'

theorem Fee.add' {A B : W.Bundle} {f f' : Stage.Obj.Hom A.obj B.obj} {k k' : ℝ}
    (h : A.Fee B f k) (h' : A.Fee B f' k') : A.Fee B (f + f') (k + k') :=
  Sound.addFee h h'

theorem Fee.neg' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ}
    (h : A.Fee B f k) : A.Fee B (-f) k := Sound.negFee h

theorem Integral.comp' {A B C : W.Bundle} {f : Stage.Obj.Hom B.obj C.obj}
    {f' : Stage.Obj.Hom A.obj B.obj} (h : B.Integral C f) (h' : A.Integral B f') :
    A.Integral C (f.comp f') := by
  simpa using Fee.comp' h h'

theorem Integral.add' {A B : W.Bundle} {f f' : Stage.Obj.Hom A.obj B.obj}
    (h : A.Integral B f) (h' : A.Integral B f') : A.Integral B (f + f') := by
  simpa using Fee.add' h h'

theorem Integral.neg' {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (h : A.Integral B f) : A.Integral B (-f) := Fee.neg' h

theorem Fee.sub' {A B : W.Bundle} {f f' : Stage.Obj.Hom A.obj B.obj} {k k' : ℝ}
    (h : A.Fee B f k) (h' : A.Fee B f' k') : A.Fee B (f - f') (k + k') := by
  rw [sub_eq_add_neg]; exact Fee.add' h (Fee.neg' h')

/-! ### `Modify.lean` -/

omit [W.Sound] in
theorem deg_modify (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (X : A.obj.Cut) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.base v)) := by
  have hf (M N : A.Bases) (e : ∀ᶠ v in cofinite, M v = N v) :
      Function.HasFiniteSupport (fun v => wt v * (A.red v X).idx (M v) (N v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      e.mono (fun v t => by rw [t, Tower.Sub.idx_self, mul_zero])
  change W.d A.coat.label X + ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.coat.origin v)) = _
  rw [deg, add_assoc, ← WithBot.coe_add,
    ← finsum_add_distrib (hf _ _ A.coat.near) (hf _ _ h)]
  refine congrArg (_ + ·) (congrArg _ (finsum_congr fun v => ?_))
  rw [← mul_add, add_comm, Tower.Sub.idx_add]

theorem mass_modify (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v) :
    (A.modify L h).mass =
      A.mass + ∑ᶠ v, wt v * (L v).idx (A.base v) := by
  apply price_eq
  have h1 := deg_modify A L h (⊤ : A.obj.Cut)
  rw [deg_top' A] at h1
  exact h1.trans (by rw [← WithBot.coe_add]; exact congrArg (fun r : ℝ => ((A.mass + r : ℝ) : WithBot ℝ)) (finsum_congr fun v => congrArg (wt v * ·) (by rw [Sound.red_top A v, Tower.Sub.idx_top])))

omit [W.Sound] in
theorem deg_modify_sum (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (s : Finset V) (hs : ∀ v ∉ s, L v = A.base v) (X : A.obj.Cut) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ v ∈ s, wt v * (A.red v X).idx (L v) (A.base v)) := by
  rw [deg_modify A L h X, finsum_eq_sum_of_support_subset _ (s := s)]
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hn
  rw [hs v hn, Tower.Sub.idx_self, mul_zero] at hv
  exact hv rfl

theorem mass_modify_sum (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (s : Finset V) (hs : ∀ v ∉ s, L v = A.base v) :
    (A.modify L h).mass =
      A.mass + ∑ v ∈ s, wt v * (L v).idx (A.base v) := by
  apply price_eq
  have h1 := deg_modify_sum A L h s hs (⊤ : A.obj.Cut)
  rw [deg_top' A] at h1
  exact h1.trans (by rw [← WithBot.coe_add]; exact congrArg (fun r : ℝ => ((A.mass + r : ℝ) : WithBot ℝ)) (Finset.sum_congr rfl fun v _ => congrArg (wt v * ·) (by rw [Sound.red_top A v, Tower.Sub.idx_top])))

omit [W.Sound] in
theorem Spec.modify {A B : W.Bundle} (L : A.Bases) (K : B.Bases)
    (h : ∀ᶠ v in cofinite, L v = A.base v) (i : ∀ᶠ v in cofinite, K v = B.base v)
    {f : Stage.Obj.Hom A.obj B.obj} {v : V} {g : Tower.Hom (A.loc v) (B.loc v)}
    (q : A.Spec B f v g) (hg : g.Sends (L v) (K v)) :
    (A.modify L h).Spec (B.modify K i) f v g := ⟨q.sync, hg⟩

theorem fee_modify_iff {A B : W.Bundle} (L : A.Bases) (K : B.Bases)
    (h : ∀ᶠ v in cofinite, L v = A.base v) (i : ∀ᶠ v in cofinite, K v = B.base v)
    {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ}
    (q : ∀ v, (L v = A.base v ∧ K v = B.base v) ∨
      ∃ g, A.Spec B f v g ∧ g.Sends (L v) (K v)) :
    (A.modify L h).Fee (B.modify K i) f k ↔ A.Fee B f k := by
  let P : (A.prod B).Bases := fun v => (L v).prod (K v)
  have p : ∀ᶠ v in cofinite, P v = (A.prod B).base v :=
    (h.and i).mono fun _ hv => congrArg₂ Tower.Lat.prod hv.1 hv.2
  have e (v : V) :
      ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v) =
        (A.red v ⊤).idx (L v) (A.base v) := by
    rcases q v with ⟨u, t⟩ | ⟨g, s, sg⟩
    · unfold P
      rw [u, t, Tower.Sub.idx_self]
      exact Tower.Sub.idx_self _ _
    · rw [s.sync.graph, Sound.red_top, Tower.Sub.idx_top]
      exact Tower.Hom.idx_graph sg s.sends
  unfold Fee
  have h1 := deg_modify A L h ⊤
  have h2 := deg_modify (A.prod B) P p f.graph
  have heq : (∑ᶠ v, wt v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) =
      ∑ᶠ v, wt v * (A.red v ⊤).idx (L v) (A.base v) := finsum_congr fun v => congrArg (wt v * ·) (e v)
  rw [heq] at h2
  have h2' : ((A.modify L h).prod (B.modify K i)).deg (Stage.Obj.Hom.graph (X := (A.modify L h).obj) (Y := (B.modify K i).obj) f) =
      (A.prod B).deg f.graph + ↑(∑ᶠ v, wt v * (A.red v ⊤).idx (L v) (A.base v)) := h2
  have h1' : (A.modify L h).deg (⊤ : (A.modify L h).obj.Cut) = A.deg ⊤ + ↑(∑ᶠ v, wt v * (A.red v ⊤).idx (L v) (A.base v)) := h1
  have h_le : (A.modify L h).deg ⊤ ≤ ((A.modify L h).prod (B.modify K i)).deg (Stage.Obj.Hom.graph (X := (A.modify L h).obj) (Y := (B.modify K i).obj) f) + ↑k ↔
      A.deg ⊤ + ↑(∑ᶠ v, wt v * (A.red v ⊤).idx (L v) (A.base v)) ≤ (A.prod B).deg f.graph + ↑(∑ᶠ v, wt v * (A.red v ⊤).idx (L v) (A.base v)) + ↑k := by
    rw [h1', h2']
  exact h_le.trans (by rw [add_right_comm _ _ (k : WithBot ℝ), WithBot.add_le_add_iff_right WithBot.coe_ne_bot])

theorem Fee.modify {A B : W.Bundle} (L : A.Bases) (K : B.Bases)
    (h : ∀ᶠ v in cofinite, L v = A.base v) (i : ∀ᶠ v in cofinite, K v = B.base v)
    {f : Stage.Obj.Hom A.obj B.obj} {k : ℝ} (hf : A.Fee B f k)
    (q : ∀ v, ∃ g, A.Spec B f v g ∧ g.Sends (L v) (K v)) :
    (A.modify L h).Fee (B.modify K i) f k :=
  (fee_modify_iff L K h i (fun v => Or.inr (q v))).mpr hf

theorem Integral.modify {A B : W.Bundle} (L : A.Bases) (K : B.Bases)
    (h : ∀ᶠ v in cofinite, L v = A.base v) (i : ∀ᶠ v in cofinite, K v = B.base v)
    {f : Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    (q : ∀ v, (A.hot B f v).Sends (L v) (K v)) :
    (A.modify L h).Integral (B.modify K i) f :=
  Fee.modify L K h i hf (fun v => ⟨_, Sound.specialize hf v, q v⟩)

theorem Integral.modify_left {A B : W.Bundle} (L : A.Bases)
    (h : ∀ᶠ v in cofinite, L v = A.base v) {f : Stage.Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (q : ∀ v, (A.hot B f v).Sends (L v) (B.base v)) :
    (A.modify L h).Integral B f :=
  Integral.modify L B.base h (Eventually.of_forall fun _ => rfl) hf q

theorem Integral.modify_right {A B : W.Bundle} (K : B.Bases)
    (i : ∀ᶠ v in cofinite, K v = B.base v) {f : Stage.Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (q : ∀ v, (A.hot B f v).Sends (A.base v) (K v)) :
    A.Integral (B.modify K i) f :=
  Integral.modify A.base K (Eventually.of_forall fun _ => rfl) i hf q

theorem integral_enlarge (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (hle : ∀ v, A.base v ≤ L v) :
    A.Integral (A.modify L h) A.obj.id :=
  Integral.modify_right L h (Sound.integral_id A)
    (fun v => by rw [(Sound.spec_id A v).hot]; exact hle v)

theorem integral_shrink (A : W.Bundle) (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (hle : ∀ v, L v ≤ A.base v) :
    (A.modify L h).Integral A A.obj.id :=
  Integral.modify_left L h (Sound.integral_id A)
    (fun v => by rw [(Sound.spec_id A v).hot]; exact hle v)

/-! ### `Neutral.lean` -/

theorem deg_le_split (A B : W.Bundle) (Z : (A.obj.prod B.obj).Cut) :
    (A.prod B).deg Z ≤
      A.deg ((A.obj.inl B.obj).comap Z) + B.deg ((A.obj.snd B.obj).map Z) := by
  have e : Z ⊓ (A.obj.snd B.obj).ker = ((A.obj.inl B.obj).comap Z).prod (⊥ : B.obj.Cut) := by
    apply Cut.ext; rintro ⟨x, y⟩
    change ((x, y) ∈ Z ∧ y = 0) ↔ ((x, 0) ∈ Z ∧ y = 0)
    constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩
  have t := Integral.map' (Sound.integral_snd A B) Z
  calc (A.prod B).deg Z
      ≤ (A.prod B).deg (Z ⊓ (A.obj.snd B.obj).ker) + B.deg ((A.obj.snd B.obj).map Z) := t
    _ = (A.prod B).deg (((A.obj.inl B.obj).comap Z).prod ⊥) + B.deg ((A.obj.snd B.obj).map Z) :=
        congrArg (fun u => (A.prod B).deg u + _) e
    _ = A.deg ((A.obj.inl B.obj).comap Z) + B.deg ((A.obj.snd B.obj).map Z) := by
        refine congrArg (· + B.deg ((A.obj.snd B.obj).map Z)) ?_
        have hp := Sound.deg_prod A B ((A.obj.inl B.obj).comap Z) (⊥ : B.obj.Cut)
        rw [deg_bot' B, add_zero] at hp
        exact hp

theorem Semistable.prod {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable) :
    (A.prod B).Semistable where
  top := by change (A.prod B).deg ⊤ = 0; rw [deg_top' (A.prod B), mass_prod', ha.mass_zero, hb.mass_zero, add_zero, WithBot.coe_zero]
  le Z := (deg_le_split A B Z).trans ((add_le_add (ha.le _) (hb.le _)).trans (add_zero _).le)

theorem Neutral.prod {A B : W.Bundle} {X : A.obj.Cut} {Y : B.obj.Cut}
    (hx : A.Neutral X) (hy : B.Neutral Y) :
    (A.prod B).Neutral (X.prod Y) := by
  change (A.prod B).deg (X.prod Y) = 0
  rw [Sound.deg_prod, hx, hy, add_zero]

theorem Semistable.sub {A : W.Bundle} (ha : A.Semistable) {X : A.obj.Cut} (hx : A.Neutral X) :
    (A.sub X hx.good).Semistable where
  top := by rw [Neutral, deg_top', mass_sub', hx.price, WithBot.coe_zero]
  le X' := by rw [Sound.deg_sub A X hx.good X']; exact ha.le _

theorem Semistable.quot {A : W.Bundle} (ha : A.Semistable) {X : A.obj.Cut} (hx : A.Neutral X) :
    (A.quot X hx.good).Semistable where
  top := by rw [Neutral, deg_top', mass_quot', ha.mass_zero, hx.price, sub_zero, WithBot.coe_zero]
  le X' := by rw [Sound.deg_quot A X hx.good X', hx.price, neg_zero, WithBot.coe_zero, add_zero]; exact ha.le _

theorem Semistable.grade {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := Integral.grade' hf X Y
  rw [hx, hy, add_zero] at t
  exact ⟨le_antisymm (ha.le _) (t.trans (add_le_of_nonpos_right (hb.le _))),
         le_antisymm (hb.le _) (t.trans (add_le_of_nonpos_left (ha.le _)))⟩

theorem Semistable.map_neutral {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {X : A.obj.Cut} (hx : A.Neutral X) : B.Neutral (f.map X) := by
  simpa using (Semistable.grade ha hb hf hx (neutral_bot' B)).2

theorem Semistable.comap_neutral {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f)
    {Y : B.obj.Cut} (hy : B.Neutral Y) : A.Neutral (f.comap Y) := by
  simpa using (Semistable.grade ha hb hf ha.top hy).1

/-! ### `Ortho.lean` -/

theorem Integral.deg_sup {A : W.Bundle} {f : Stage.Obj.Hom A.obj A.obj}
    (h : A.Integral A f) (hf : f * f = f) {X Y : A.obj.Cut}
    (hx : X ≤ f.ker) (hy : Y ≤ f.range) :
    A.deg (X ⊔ Y) = A.deg X + A.deg Y := by
  have k : Y ⊓ f.ker = ⊥ :=
    bot_unique ((inf_le_inf hy le_rfl).trans (Stage.Obj.Hom.projector_disjoint hf).le)
  apply le_antisymm
  · have p := Integral.map' h (X ⊔ Y)
    have mx : f.map X = ⊥ := bot_unique ((f.gc ..).mpr hx)
    rwa [sup_inf_assoc_of_le _ hx, k, sup_bot_eq, Stage.Obj.Hom.map_sup, mx,
      Stage.Obj.Hom.projector_map_eq hf hy, bot_sup_eq] at p
  · have p := supermod' A X Y
    have : X ⊓ Y = ⊥ :=
      bot_unique ((le_inf inf_le_right (inf_le_left.trans hx)).trans k.le)
    rwa [this, deg_bot', zero_add] at p

theorem Integral.deg_split {A : W.Bundle} {f : Stage.Obj.Hom A.obj A.obj}
    (h : A.Integral A f) (hf : f * f = f) {X : A.obj.Cut} (hs : f.Stable X) :
    A.deg X = A.deg (X ⊓ f.ker) + A.deg (f.map X) := by
  rw [← Integral.deg_sup h hf inf_le_right (f.map_le_range _),
      Stage.Obj.Hom.projector_split hf hs]

theorem Integral.price_split {A : W.Bundle} {f : Stage.Obj.Hom A.obj A.obj}
    (h : A.Integral A f) (hf : f * f = f) {X : A.obj.Cut} (hx : A.Good X) (hs : f.Stable X) :
    A.price X = A.price (X ⊓ f.ker) + A.price (f.map X) := by
  have hr := Fee.rational' h
  apply price_eq
  rw [Integral.deg_split h hf hs, (Good.inf' hx (Rational.ker' hr)).price,
      (Rational.map' hr hx).price, WithBot.coe_add]

theorem ortho_deg_iSup {A : W.Bundle} {ι : Type*} [Fintype ι]
    {p : ι → Stage.Obj.Hom A.obj A.obj} (hp : StageOrtho p)
    (hint : ∀ i, A.Integral A (p i)) {X : ι → A.obj.Cut} (hx : ∀ i, X i ≤ (p i).range) :
    A.deg (⨆ i, X i) = ∑ i, A.deg (X i) := by
  classical
  suffices ∀ s : Finset ι, A.deg (s.sup X) = ∑ i ∈ s, A.deg (X i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [deg_bot']
  | insert i s hi ih =>
    have hk : s.sup X ≤ (p i).ker := by
      refine Finset.sup_le fun j hj => (hx j).trans ?_
      rintro x he
      obtain ⟨y, rfl⟩ := Stage.Obj.Hom.mem_range.mp he
      rw [Stage.Obj.Hom.mem_ker, ← Stage.Obj.Hom.mul_apply,
          hp.mul (ne_of_mem_of_not_mem hj hi).symm, Stage.Obj.Hom.zero_apply]
    rw [Finset.sup_insert, sup_comm, Integral.deg_sup (hint i) (hp.sq i) hk (hx i), ih,
        Finset.sum_insert hi, add_comm]

theorem ortho_price_iSup {A : W.Bundle} {ι : Type*} [Fintype ι]
    {p : ι → Stage.Obj.Hom A.obj A.obj} (hp : StageOrtho p)
    (hint : ∀ i, A.Integral A (p i)) {X : ι → A.obj.Cut}
    (hx : ∀ i, X i ≤ (p i).range) (hg : ∀ i, A.Good (X i)) :
    A.price (⨆ i, X i) = ∑ i, A.price (X i) := by
  apply price_eq
  rw [ortho_deg_iSup hp hint hx]
  simp only [fun i => (hg i).price]
  exact (map_sum WithBot.addHom (fun i => A.price (X i)) _).symm

/-! ### `Quote.lean` -/

structure Quote (A : W.Bundle) (X : A.obj.Cut) (c : ℝ) (err : ℝ := 0) : Prop where
  good : A.Good X
  le {Y : A.obj.Cut} : Y ≤ X → A.Good Y → c * (len X - len Y) - err ≤ A.price X - A.price Y

omit [W.Sound] in
theorem Semistable.quote_err {A : W.Bundle} (h : A.Semistable) {X : A.obj.Cut} (hx : A.Good X) :
    Quote A X 0 (-A.price X) := by
  refine ⟨hx, fun {Y} _ hy => ?_⟩
  have hY := h.le Y
  rw [hy.price, ← WithBot.coe_zero, WithBot.coe_le_coe] at hY
  linarith

namespace Quote

omit [W.Sound] in
theorem mono_err {A : W.Bundle} {X : A.obj.Cut} {c e e' : ℝ}
    (h : Quote A X c e) (he : e ≤ e') : Quote A X c e' :=
  ⟨h.good, fun h₁ h₂ => (sub_le_sub_left he _).trans (h.le h₁ h₂)⟩

omit [W.Sound] in
theorem mono {A : W.Bundle} {X : A.obj.Cut} {c c' e : ℝ}
    (h : Quote A X c e) (hc : c' ≤ c) : Quote A X c' e :=
  ⟨h.good, fun h₁ h₂ => (sub_le_sub_right (mul_le_mul_of_nonneg_right hc
    (sub_nonneg.mpr (len_mono h₁))) _).trans (h.le h₁ h₂)⟩

theorem price {A : W.Bundle} {X : A.obj.Cut} {c e : ℝ} (h : Quote A X c e) :
    c * len X - e ≤ A.price X := by
  simpa [price_bot', len_bot] using h.le bot_le (good_bot' A)

omit [W.Sound] in
theorem err_nonneg {A : W.Bundle} {X : A.obj.Cut} {c e : ℝ} (h : Quote A X c e) : 0 ≤ e := by
  simpa using h.le le_rfl h.good

theorem add_le {A : W.Bundle} {X Y : A.obj.Cut} {c e : ℝ}
    (h : Quote A X c e) (hy : A.Good Y) :
    c * (len (Y ⊔ X) - len Y) - e ≤ A.price (Y ⊔ X) - A.price Y := by
  have k := supermod' A Y X
  rw [hy.price, h.good.price, (Good.inf' hy h.good).price, (Good.sup' hy h.good).price,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at k
  rw [show len (Y ⊔ X) - len Y = len X - len (Y ⊓ X) by linarith [len_val Y X]]
  exact (h.le inf_le_right (Good.inf' hy h.good)).trans (by linarith)

theorem sup_err {A : W.Bundle} {X Y : A.obj.Cut} {c e e' : ℝ}
    (h : Quote A X c e) (k : Quote A Y c e') : Quote A (X ⊔ Y) c (e + e') := by
  refine ⟨Good.sup' h.good k.good, fun {Z} hz hg => ?_⟩
  have i := Quote.add_le k (Good.sup' hg h.good)
  rw [sup_assoc, sup_eq_right.mpr hz] at i
  linarith [Quote.add_le h hg]

theorem map_fee {A B : W.Bundle} {X : A.obj.Cut} {c e k : ℝ}
    (h : Quote A X c e) {f : Stage.Obj.Hom A.obj B.obj} (hf : A.Fee B f k) :
    Quote B (f.map X) c (e + k) := by
  refine ⟨Rational.map' (Fee.rational' hf) h.good, fun {U} hu hg => ?_⟩
  obtain ⟨hs, hp⟩ := Rational.grade' (Fee.rational' hf) h.good hg
  have i := Fee.grade' hf X U
  rw [h.good.price, hg.price, hs.price, hp.price, sup_eq_left.mpr hu,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at i
  have r := f.len_grade X U
  rw [sup_eq_left.mpr hu] at r
  rw [show len (f.map X) - len U = len X - len (X ⊓ f.comap U) by linarith]
  linarith [h.le inf_le_left hs]

theorem map {A B : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    (h : Quote A X c e) {f : Stage.Obj.Hom A.obj B.obj} (hf : A.Integral B f) :
    Quote B (f.map X) c e := by
  simpa using Quote.map_fee h hf

theorem restore {A : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    {L : A.Bases} {hl : ∀ᶠ v in cofinite, L v = A.base v}
    (h : Quote (A.modify L hl) X c e)
    (F : Finset V) (hz : ∀ v ∉ F, L v = A.base v)
    (d : V → ℝ) (hd : ∀ v ∈ F, L v ≤ (A.base v).down (d v)) :
    Quote A X (c + ∑ v ∈ F, wt v * d v) e := by
  have hx := (good_modify A).mp h.good
  refine ⟨hx, fun {Y} hle hy => ?_⟩
  have p {U : A.obj.Cut} (hu : A.Good U) :
      (A.modify L hl).price U = A.price U +
        ∑ v ∈ F, wt v * (A.red v U).idx (L v) (A.base v) := by
    apply price_eq
    rw [deg_modify_sum A L hl F hz, hu.price, WithBot.coe_add]
  have i := h.le hle ((good_modify A).mpr hy)
  rw [p hx, p hy] at i
  have k : (∑ v ∈ F, wt v * d v) * (len X - len Y) ≤
        (∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) -
        (∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← mul_sub, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (W.pos v).le
    have m := Sub.idx_mono (A.red_mono v hle) (hd v hv)
    have eU (U : A.obj.Cut) :
        (A.red v U).idx (L v) (A.base v) =
          -(A.red v U).idx ((A.base v).down (d v)) (L v) - len U * d v := by
      rw [Sub.idx_comm, ← (A.red v U).idx_add _ ((A.base v).down (d v)),
          Sub.idx_down, Sound.rank_red]
      ring
    rw [eU, eU]
    linarith
  have hik := add_le_add i k
  have h1 : (c + ∑ v ∈ F, wt v * d v) * (len X - len Y) - e =
      c * (len X - len Y) - e + (∑ v ∈ F, wt v * d v) * (len X - len Y) := by ring
  have h2 : A.price X + ∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v) -
        (A.price Y + ∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) +
      (∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v) - ∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v)) =
      A.price X - A.price Y := by ring
  calc (c + ∑ v ∈ F, wt v * d v) * (len X - len Y) - e
      = c * (len X - len Y) - e + (∑ v ∈ F, wt v * d v) * (len X - len Y) := h1
    _ ≤ A.price X + ∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v) -
          (A.price Y + ∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) +
        (∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v) - ∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v)) := hik
    _ = A.price X - A.price Y := h2

end Quote

/-! ### `PiOps.lean` (Finite Sums) -/

theorem Fee.sum' {A B : W.Bundle} {ι : Type*} {s : Finset ι}
    {f : ι → Stage.Obj.Hom A.obj B.obj} {k : ι → ℝ}
    (h : ∀ i ∈ s, A.Fee B (f i) (k i)) :
    A.Fee B (∑ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sound.integral_zero A B
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Fee.add' h.1 (ih h.2)

theorem Integral.sum' {A B : W.Bundle} {ι : Type*} {s : Finset ι}
    {f : ι → Stage.Obj.Hom A.obj B.obj}
    (h : ∀ i ∈ s, A.Integral B (f i)) :
    A.Integral B (∑ i ∈ s, f i) := by
  simpa using Fee.sum' (k := fun _ => 0) h

theorem Sync.sum' {A B : W.Bundle} {v : V} {ι : Type*} {s : Finset ι}
    {f : ι → Stage.Obj.Hom A.obj B.obj}
    {k : ι → Tower.Hom (A.loc v) (B.loc v)}
    (h : ∀ i ∈ s, A.Sync B (f i) v (k i)) :
    A.Sync B (∑ i ∈ s, f i) v (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Sound.spec_zero A B v).sync
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Sound.addSync h.1 (ih h.2)

end WC.Bundle

end Conjectures.Bsd.ShaAvImpossibleV1
