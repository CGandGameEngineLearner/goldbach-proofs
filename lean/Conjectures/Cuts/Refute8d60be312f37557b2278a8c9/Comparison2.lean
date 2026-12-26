import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Comparison

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.T.Gets.Dense -/
noncomputable section FromHWTGetsDense

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K R X Y : Type} [Field K] [Finite R] [Finite X] [Finite Y]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {c : ℝ}
variable {u : X → ℝ}

namespace Ctx

def kit (L : Layout Plane X) (u : X → ℝ) (hu : L.view.Score u) (T : Matrix R X K) :
    Gen K R where
  X := X
  view := L.view
  sep := fun _ _ h => L.separate h
  s := u
  hs := hu
  T := T

def inside (L : Layout Plane X) (s : Finset Plane) : Prop :=
  L.supp ⊆ ((insert 0 s : Finset Plane) : Set Plane)

abbrev Scope (s : Finset Plane) := ↥(insert 0 s)

variable {L : Layout Plane X} {M : Layout Plane Y}

def coords [Nonempty X] (hL : inside L s) : X ≃ ∀ a : Scope s, L.Leg a :=
  L.legEquivOn _ hL

omit [Finite X] in
lemma coords_rel [Nonempty X] (hL : inside L s) (a : Plane) (x y : X) :
    L.rel a x y ↔ ∀ b : Scope s, a = b → coords hL x b = coords hL y b := by
  refine ⟨?_, fun h => ?_⟩
  · rintro k b rfl; exact (L.coord_eq_iff ..).mpr k
  · by_contra n
    exact n ((L.coord_eq_iff ..).mp (h ⟨a, hL ⟨_, _, n⟩⟩ rfl))

lemma partialScore [Nonempty X] (hL : inside L s) (hu : L.view.Score u) :
    ∃ p : ∀ a : Scope s, L.Leg a → ℝ, ∀ x, u x = ∑ a, p a (coords hL x a) := by
  obtain ⟨f, hf, eqw⟩ := hu.split (Finset.insert_nonempty ..) hL
  have hf' (a) : L.At a (f a) := hf a
  refine ⟨fun a => (hf' a).lift, fun x => ?_⟩
  rw [← eqw, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun a _ => ((hf' a).lift_coord x).symm

omit [Finite X] [Finite Y] in
lemma partialMatrix [Nonempty X] [Nonempty Y] (hL : inside L s) (hM : inside M s)
    {A : Matrix Y X K} (h : IsLocal L M A) :
    ∃ B : ∀ a : Scope s, Matrix (M.Leg a) (L.Leg a) K, ∀ y x,
      A y x = ∏ a, B a (coords hM y a) (coords hL x a) := by
  obtain ⟨f, hf, get⟩ := h.raw.factor_nonempty _ (Finset.insert_nonempty ..)
    ((M.supp_prod L).trans (Set.union_subset hM hL))
  refine ⟨fun a => Matrix.of fun y x => f a (y.out, x.out), fun y x => ?_⟩
  refine (get (y, x)).trans ?_
  rw [← Finset.prod_attach]
  exact Finset.prod_congr rfl fun a _ => hf a _ _
    ⟨(M.coord_eq_iff ..).mp (M.coord_out ..).symm,
      (L.coord_eq_iff ..).mp (L.coord_out ..).symm⟩

omit [Field K] [Finite R] in
lemma kitIn (hL : inside L s) (hu : L.view.Score u) (T : Matrix R X K) :
    (kit L u hu T).In s := fun _ h => Finset.mem_insert.mp (hL h)

lemma realShares {I : Type} [Fintype I] {f : I → WithBot ℝ}
    (h : ∑ i, f i ≤ ↑c) (ne : ∑ i, f i ≠ ⊥) :
    ∃ w : I → ℝ, (∀ i, f i ≤ ↑(w i)) ∧ ∑ i, w i ≤ c := by
  have g (i) : ∃ x : ℝ, f i = ↑x := by
    cases e : f i with
    | coe x => exact ⟨x, rfl⟩
    | bot => rw [Fintype.sum_eq_add_sum_subtype_ne f i, e, WithBot.bot_add] at ne; contradiction
  choose w eq using g
  refine ⟨w, fun i => (eq i).le, ?_⟩
  simp only [eq, ← WithBot.coe_sum, WithBot.coe_le_coe] at h; exact h

end Ctx

open Ctx

namespace Gets

variable {L : Layout Plane X} {M : Layout Plane Y}
variable {v : Y → ℝ} {A : Matrix Y X K}

lemma k_leaf [DecidableEq X] {a} (ha : a ∈ live s)
    (hc : C.toll u v A ≤ ↑c) :
    Gets C r s c (atom a v A.transpose) (atom a u (1 : Matrix X X K)) := by
  let := Fintype.ofFinite X
  exact k_atom ha hc (by simp [mv_apply, Matrix.one_apply])

lemma k_port [DecidableEq X]
    (hL : inside L s) (hM : inside M s) (hu : L.view.Score u) (hv : M.view.Score v)
    (h : IsLocal L M A) (hc : C.toll u v A ≤ ↑c) :
    Gets C r s c (kit M v hv A.transpose) (kit L u hu (1 : Matrix X X K)) := by
  by_cases hz : A = 0
  · subst A
    exact k_zero (kitIn hM ..) (kitIn hL ..) rfl c
  have : Nonempty X := by by_contra! hz'; exact hz (by ext _ x; exact isEmptyElim x)
  have : Nonempty Y := by by_contra! hz'; exact hz (by ext y; exact isEmptyElim y)
  obtain ⟨p, hp⟩ := partialScore hL hu
  obtain ⟨q, hq⟩ := partialScore hM hv
  obtain ⟨B, eq⟩ := partialMatrix hL hM h
  have toll : ∑ a, C.toll (p a) (q a) (B a) = C.toll u v A := by
    rw [← C.toll_pi, ← C.toll_reindex (coords hL) (coords hM)]
    congr 1
    · ext; exact (hp _).symm
    · ext; exact (hq _).symm
    · ext; exact (eq ..).symm
  obtain ⟨w, hw, le⟩ := realShares (toll.trans_le hc)
    (toll.trans_ne (mt (C.toll_eq_bot).mp hz))
  refine (((k_pi (fun a : Scope s =>
    k_leaf (C := C) (s := s) (r := r) (a := a) (Finset.mem_insert.mp a.prop) (hw a))).k_rows
      (coords hL)).k_mono le).k_recog (coords (X := Y) hM) (coords (X := X) hL) ?_ ?_
  · exact ⟨coords_rel hM, hq, fun x y => eq y x⟩
  · refine ⟨coords_rel hL, hp, fun x y => ?_⟩
    change (1 : Matrix X X K) x y =
      ∏ a, (1 : Matrix _ _ K) (coords hL x a) (coords hL y a)
    change X at y
    simp only [Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
    simp [← funext_iff]

lemma k_dense (hL : inside L s) (hM : inside M s)
    (hu : L.view.Score u) (hv : M.view.Score v)
    (h : IsLocal L M A) (hc : C.toll u v A ≤ ↑c)
    {T : Matrix R X K} {U : Matrix R Y K}
    (get : ∀ i, U i = mv A (T i)) :
    Gets C r s c (kit M v hv U) (kit L u hu T) := by
  let := Fintype.ofFinite X
  have eq : U = T * A.transpose := by
    ext
    rw [get, mv_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [eq]
  nth_rw 2 [← Matrix.mul_one T]
  exact (k_port hL hM hu hv h hc).k_left T

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsDense

/- HW.T.Gets.Erase -/
noncomputable section FromHWTGetsErase

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R}

open Ctx

namespace Gets

lemma k_clip {a} (ha : a ∈ live s) (f : R → X) :
    Gets C r s (C.c * Real.log (Nat.card X)) (atom a 0 (Matrix.of fun _ (_ : Unit) => 1))
      (atom a 0 (Matrix.of fun i x => if f i = x then 1 else 0)) := by
  let := Fintype.ofFinite X
  refine k_atom ha (M := Matrix.of fun _ _ => 1) ?_ ?_
  · rw [← C.feeOp_eq]
    refine (C.feeOp_bound _).trans ?_
    cases isEmpty_or_nonempty X <;>
      simp [Tariff.mass_eq, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]
  · simp [mv_apply]

lemma k_erase (hg : g.In s) (hh : h.In s)
    (e : h.X → g.X) (f : h.X → X)
    (rel : ∀ a i j, h.view.rel a i j ↔ g.view.rel a (e i) (e j) ∧
      (a ∈ live s → f i = f j))
    (w : ∀ i, g.s (e i) = h.s i)
    (get : ∀ j, g.T j = View.push e (h.T j)) :
    Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card X)) g h := by
  let := Fintype.ofFinite h.X
  let A := ↥(insert 0 s)
  let k : Gen K h.X := {g with T := Matrix.of fun i x => if e i = x then 1 else 0}
  let L (a : A) : Gen K h.X := atom a 0 (Matrix.of fun _ (_ : Unit) => 1)
  let H (a : A) : Gen K h.X := atom a 0 (Matrix.of fun i x => if f i = x then 1 else 0)
  let join (m : A → Gen K h.X) :=
    ((k.prod (kpi m)).rows (fun i => (i, fun _ => i))).left h.T
  have atomStep (a : A) :
      Gets C r s (C.c * Real.log (Nat.card X)) (L a) (H a) :=
    k_clip (Finset.mem_insert.mp a.prop) f
  have q : Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card X)) (join L) (join H) := by
    have p := k_pi atomStep
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      A, Fintype.card_coe, ← mul_assoc] at p
    exact ((k_prodR (g := k) hg p).k_rows _).k_left _
  let embed : h.X → (join H).X := fun i => (e i, fun _ => f i)
  have hrel (a i j) :
      (join H).view.rel a (embed i) (embed j) ↔ h.view.rel a i j := by
    rw [rel]
    apply and_congr Iff.rfl
    exact ⟨fun p ha => p ⟨a, by simpa [live] using ha⟩ rfl,
      by rintro p b rfl; exact p (Finset.mem_insert.mp b.prop)⟩
  have inj : Function.Injective embed :=
    fun _ _ h' => h.sep fun a => (hrel ..).mp (by rw [h']; exact View.refl ..)
  have row (j) : (join H).T j = View.push embed (h.T j) := by
    let M := ((k.prod (kpi H)).rows (fun i => (i, fun _ => i))).T
    funext z
    change (h.T * M) j z = View.push embed (h.T j) z
    erw [Matrix.mul_apply, View.push_apply embed (h.T j) z]
    obtain ⟨x, y⟩ := z
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ex : e i = x
    · simp [M, Gen.prod, Gen.rows, kpi, k, H, atom, embed, ex, Finset.prod_boole]
      change h.T j i * (if ∀ a : A, f i = y a then 1 else 0) =
        (if (x, fun _ : A => f i) = (x, (y : A → X)) then h.T j i else 0)
      simp only [mul_ite, mul_one, mul_zero]
      by_cases hxy : ∀ a : A, f i = y a
      · rw [if_pos hxy]
        exact (if_pos (congrArg (Prod.mk x) (funext hxy))).symm
      · rw [if_neg hxy]
        exact (if_neg (fun h => hxy (congrFun (congrArg Prod.snd h)))).symm
    · simp [M, Gen.prod, Gen.rows, kpi, k, H, atom, embed, ex]
      exact (if_neg (fun hxy => ex (congrArg Prod.fst hxy))).symm
  refine k_through (k_then ?_ q) ?_
  · refine k_fwd hg q.outIn (fun x => (x, fun _ => ())) ?_ ?_ ?_ ?_
    · exact fun _ _ _ => (and_iff_left (by exact fun _ _ => rfl)).symm
    · simp [join, Gen.left, Gen.prod, Gen.rows, kpi, k, L, atom]
    · simp [join, Gen.left, Gen.prod, Gen.rows, kpi, k, L, atom, get, View.push_apply, Matrix.mul_apply]
    · exact fun _ i _ => ⟨i.1, rfl⟩
  · refine k_rev q.inIn hh embed hrel ?_ ?_ ?_
    · simp [join, Gen.left, Gen.prod, Gen.rows, kpi, k, H, atom, embed, w]
    · intro; rw [row]; exact View.push_injective _ inj _
    · intro j i ne; rw [row] at ne
      obtain ⟨x, hx, _⟩ := View.push_apply_ne_zero ne
      exact ⟨x, hx⟩

lemma k_trim {I : Type} [Finite I] {g : I → Gen K R} (p : ∀ i, (g i).In s)
    (ht : t ⊆ s) :
    Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card I)) (Gen.concat t g) (Gen.concat s g) := by
  have h := in_concat p ht
  have k := in_concat p (t := s) le_rfl
  refine k_erase h k id Sigma.fst ?_ (fun _ => rfl) ?_
  · rintro a ⟨i, x⟩ ⟨j, y⟩
    by_cases ha : a ∈ live s
    · constructor
      · intro e
        have : i = j := sumView_has g (by rw [tags_eq p]; exact ha) e
        subst j
        exact ⟨(rel_sumView ..).mpr ((rel_sumView ..).mp e), fun _ => rfl⟩
      · rintro ⟨e, l⟩
        have : i = j := l ha; subst j
        exact (rel_sumView ..).mpr ((rel_sumView ..).mp e)
    · exact iff_of_true (by_contra fun n => ha (k ⟨_, _, n⟩))
        ⟨by_contra (fun n => ha (h ⟨_, _, n⟩)), fun b => (ha b).elim⟩
  · exact fun _ => (View.push_id _).symm

lemma k_merge (hg : g.In s) {I : Type} [Fintype I] (T : I → Matrix R g.X K)
    (he : g.T = ∑ i, T i) :
    Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card I))
      g (Gen.concat s fun i => g.set (T i)) := by
  let h i := g.set (T i)
  have p (i) : (h i).In s := hg
  have k := in_concat p (t := s) le_rfl
  change Gets _ _ _ _ _ (Gen.concat s h)
  refine k_erase hg k (fun x => x.2) Sigma.fst ?_ (fun _ => rfl) ?_
  · rintro a ⟨i, x⟩ ⟨j, y⟩
    by_cases ha : a ∈ live s
    · constructor
      · intro e
        have : i = j := sumView_has h (by rw [tags_eq p]; exact ha) e
        subst j
        exact ⟨(rel_sumView ..).mp e, fun _ => rfl⟩
      · rintro ⟨e, l⟩
        have : i = j := l ha; subst j
        exact (rel_sumView ..).mpr e
    · exact iff_of_true (by_contra fun n => ha (k ⟨_, _, n⟩))
        ⟨by_contra (fun n => ha (hg ⟨_, _, n⟩)), fun b => (ha b).elim⟩
  · intro j
    let := Fintype.ofFinite g.X
    ext x
    simp [Gen.concat, h, set, View.push_apply, he, Matrix.sum_apply, Fintype.sum_sigma]

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsErase

/- HW.T.Gets.Concat -/
noncomputable section FromHWTGetsConcat

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c : ℝ}
variable {V : View Site X} {u : X → ℝ}

namespace Ctx

def hole (s : Finset Plane) (g : Gen K R) (hg : g.In s) : Gen K R where
  X := Option g.X
  view := opt s g.view
  sep := opt_sep hg
  s x := x.elim 0 g.s
  hs := opt_score hg g.hs
  T := Matrix.of fun j x => x.elim 0 (g.T j)

omit [Finite R] in
lemma holeIn (hg : g.In s) : (hole s g hg).In s := by
  rintro a ⟨x, y, k⟩
  by_contra h; exact k (opt_rel.mpr fun ha => (h ha).elim)

def slot {Y : Type} (A : Matrix X R K) : Matrix (X × Option (Option Y)) R K :=
  Matrix.of fun i j => if i.2 = some none then A i.1 j else 0

def splitTest (P : Price Site C) (r : ℝ) (s t : Finset Plane)
    (V : View Site X) u A B (a : ℝ) (g h : Gen K R) (hh : h.In s) :=
  test P r s (vw r t V (hole s h hh)) (wgt u (hole s h hh) a)
    (slot A) (arr A B (hole s h hh)) g 0

lemma split (P : Price Site C) (r : ℝ) (ht : s ⊆ t)
    (hv : V.Separates) (u : X → ℝ) (A : Matrix X R K) B (a : ℝ) {k : Gen K R}
    (hk : k.In s) (hg : g.In s) (hh : h.In s)
    (e : g.X ⊕ h.X → k.X) (cover : Function.Surjective e)
    (relL : ∀ b x y, k.view.rel b (e (.inl x)) (e (.inl y)) ↔ g.view.rel b x y)
    (relR : ∀ b x y, k.view.rel b (e (.inr x)) (e (.inr y)) ↔ h.view.rel b x y)
    (cross : ∀ b ∈ live s, ∀ x y, ¬ k.view.rel b (e (.inl x)) (e (.inr y)))
    (eqw : ∀ x, k.s (e x) = Sum.elim g.s h.s x)
    (get : ∀ j x, k.T j (e x) = Sum.elim (g.T j) (h.T j) x) :
    test P r t V u A B k a = splitTest P r s t V u A B a g h hh := by
  let L := hole s h hh
  have hL : L.In t := (holeIn hh).mono ht
  let D := Option (g.X ⊕ h.X)
  let f : g.X ⊕ h.X → L.X := Sum.elim (fun _ => none) some
  let l (x : D) := x.elim none (Sum.elim some (fun _ => none))
  have cross' (b x y) : k.view.rel b (e (.inl x)) (e (.inr y)) ↔ b ∉ live s :=
    ⟨fun r hb => cross b hb x y r, fun hb => by_contra fun n => hb (hk ⟨_, _, n⟩)⟩
  have cross'' (b x y) : k.view.rel b (e (.inr y)) (e (.inl x)) ↔ b ∉ live s :=
    (Iff.intro k.view.symm k.view.symm).trans (cross' ..)
  have rel (b) (x y : D) :
      (opt t k.view).rel b (x.map e) (y.map e) ↔
        (opt t L.view).rel b (x.map f) (y.map f) ∧ (opt s g.view).rel b (l x) (l y) := by
    cases x <;> cases y
    · simp [l]
    · rw [opt_rel, opt_rel, opt_rel]
      change (b ∉ live t) ↔ (b ∉ live t) ∧ _
      exact (and_iff_left_of_imp fun n hb => (n (live_mono ht hb)).elim).symm
    · rw [opt_rel, opt_rel, opt_rel]
      change (b ∉ live t) ↔ (b ∉ live t) ∧ _
      exact (and_iff_left_of_imp fun n hb => (n (live_mono ht hb)).elim).symm
    · rw [Option.map_some, Option.map_some, Option.map_some, Option.map_some,
        some_rel (hk.mono ht), some_rel hL]
      rename_i x y
      cases x <;> cases y
      · simp [relL, l, f, some_rel hg]
        exact fun _ => View.refl ..
      · simp [cross', l, f, L, hole, opt_rel, opRel]
      · simp [cross'', l, f, L, hole, opt_rel, opRel]
      · simp [relR, l, f, L, hole, some_rel hh]
  rw [splitTest, test_eq]
  erw [test_eq P r s (vw r t V L)]
  refine P.sc_match_sep (sep hv (hk.mono ht) _) (sep (sep hv hL _) hg _)
    (fun i : X × D => (i.1, i.2.map e)) (fun i => ((i.1, i.2.map f), l i.2))
    (by simp [vw, rel, forall_and, and_assoc, L]) ?_ ?_ ?_ ?_
  · rintro ⟨_, _ | z⟩ _
    · exact ⟨(_, none), rfl⟩
    obtain ⟨z, rfl⟩ := cover z
    exact ⟨(_, some z), rfl⟩
  · rintro ⟨⟨z, _ | (_ | x)⟩, _ | y⟩ hz
    · exact ⟨(_, none), rfl⟩
    · exfalso
      apply hz
      change ∑ᶠ j, (0 : K) * g.T j y = 0
      simp
    · exfalso
      apply hz
      change ∑ᶠ j, A z j * (0 : K) = 0
      simp
    · exact ⟨(_, some (.inl y)), rfl⟩
    · exact ⟨(_, some (.inr x)), rfl⟩
    · exfalso
      apply hz
      change ∑ᶠ j, (0 : K) * g.T j y = 0
      simp
  · rintro ⟨_, _ | (_ | _)⟩ <;> simp [wgt, D, f, l, L, hole, eqw]
    ring
  · rintro ⟨_, _ | (_ | _)⟩ <;> simp [arr, D, f, l, L, hole, get, slot]

lemma split_le (p : Gets C r s 0 g h) (P : Price Site C) (ht : s ⊆ t)
    (hv : V.Separates) (hu : V.Score u) A B a
    {k l : Gen K R} (hk : k.In s) (hl : l.In s) (e : k = l) :
    splitTest P r s t V u A B a g k hk ≤ splitTest P r s t V u A B a h l hl := by
  subst l
  have j := (holeIn hk).mono ht
  have z := p.bound P (sep hv j r) (hwgt hu j r a)
  rw [splitTest, splitTest]
  simpa only [sub_zero] using z (slot A) (arr A B (hole s k hk)) le_rfl 0

variable {I : Type} [Finite I]

omit [Finite R] in
lemma hasConcat {g : I → Gen K R} (hg : ∀ i, (g i).In s) {a} (ha : a ∈ live s) :
    (Gen.concat s g).view.Has a Sigma.fst :=
  sumView_has g (by rw [tags_eq hg]; exact ha)

lemma split_concat {g : I → Gen K R} (hg : ∀ i, (g i).In s) (i : I)
    (P : Price Site C) (r : ℝ) (ht : s ⊆ t)
    (hv : V.Separates) u A B a :
    test P r t V u A B (Gen.concat s g) a =
    splitTest P r s t V u A B a (g i)
      (Gen.concat s (fun j : {j // j ≠ i} => g j)) (in_concat (fun j => hg j) le_rfl) := by
  let h := fun j : {j // j ≠ i} => g j
  have hh (j) : (h j).In s := hg _
  refine split P r ht hv u A B a (k := Gen.concat s g) (in_concat hg le_rfl)
    (hg i) (in_concat hh le_rfl)
    (Sum.elim (fun x => ⟨i, x⟩) (fun y => ⟨y.1.1, y.2⟩))
    ?_ (fun _ _ _ => rel_sumView ..) ?_ ?_ (by rintro (_ | _) <;> rfl)
    (by rintro _ (_ | _) <;> rfl)
  · rintro ⟨j, x⟩
    by_cases e : j = i
    · subst j; exact ⟨.inl x, rfl⟩
    · exact ⟨.inr ⟨⟨j, e⟩, x⟩, rfl⟩
  · rintro a ⟨j, x⟩ ⟨k, y⟩
    by_cases e : j = k
    · subst k; exact (rel_sumView ..).trans (rel_sumView s h a j x y).symm
    by_cases ha : a ∈ live s
    · exact iff_of_false (fun r => e (Subtype.ext (hasConcat hg ha r)))
        (fun r => e (hasConcat hh ha r))
    · exact iff_of_true (by_contra fun z => ha (in_concat hg le_rfl ⟨_, _, z⟩))
        (by_contra fun z => ha (in_concat hh le_rfl ⟨_, _, z⟩))
  · rintro a ha x ⟨j, y⟩ r
    exact j.property (hasConcat hg ha r).symm

end Ctx

open Ctx

namespace Gets

variable {I : Type} [Finite I]

lemma k_change {g h : I → Gen K R} (hg : ∀ i, (g i).In s) (hh : ∀ i, (h i).In s) (i : I)
    (p : Gets C r s 0 (g i) (h i)) (e : ∀ j, j ≠ i → g j = h j) :
    Gets C r s 0 (Gen.concat s g) (Gen.concat s h) := by
  refine ⟨in_concat hg le_rfl, in_concat hh le_rfl, ?_⟩
  intro P X _ V u hv hu A B t ht a
  rw [sub_zero, split_concat hg i P r ht hv, split_concat hh i P r ht hv]
  exact split_le p P ht hv hu _ _ _ _ _ (congrArg _ (funext fun j => e j j.property))

lemma k_concat0 {g h : I → Gen K R} (p : ∀ i, Gets C r s 0 (g i) (h i)) :
    Gets C r s 0 (Gen.concat s g) (Gen.concat s h) := by
  let f (u : Finset I) i := if i ∈ u then g i else h i
  have hf (u i) : (f u i).In s := by
    unfold f; split
    · exact (p i).outIn
    · exact (p i).inIn
  have z (u) : Gets C r s 0 (Gen.concat s (f u)) (Gen.concat s (f ∅)) := by
    induction u using Finset.induction_on with
    | empty => exact k_refl (in_concat (hf _) le_rfl)
    | insert i u hi ih =>
        refine (k_change (hf _) (hf _) i ?_ ?_).k_then ih
        · simpa [f, hi] using p i
        · intro j hj; simp [f, hj]
  let := Fintype.ofFinite I
  simpa [f] using z Finset.univ

lemma k_pay (p : Gets C r s c g h) : Gets C r s 0 g (h.shift c) := by
  refine ⟨p.outIn, p.inIn.shift c, ?_⟩
  intro P X _ V u hv hu A B t ht a
  rw [test_shift]
  simpa [add_comm c a] using p.bound P hv hu A B ht (c + a)

lemma k_paid (hh : h.In s) (c : ℝ) : Gets C r s c (h.shift c) h := by
  refine ⟨hh.shift c, hh, ?_⟩
  intro P X _ V u hv hu A B t ht a
  rw [test_shift, add_comm c, sub_add_cancel]

lemma k_concat {g h : I → Gen K R} (p : ∀ i, Gets C r s c (g i) (h i)) :
    Gets C r s c (Gen.concat s g) (Gen.concat s h) :=
  (k_concat0 fun i => (p i).k_pay).k_then
    (k_paid (in_concat (fun i => (p i).inIn) le_rfl) c)

lemma k_of_branch {g : I → Gen K R} (p : ∀ i, (g i).In s) (i : I) (ht : t ⊆ s) :
    Gets C r s 0 (g i) (Gen.concat t g) := by
  refine k_piece1 (p i) (in_concat p ht) id (fun x => ⟨i, x⟩)
    (fun _ _ _ => (rel_sumView ..).symm) (fun _ _ _ => le_of_eq (add_zero _).symm)
    (fun _ _ => rfl) (fun _ x _ => ⟨x, rfl⟩) ?_
  rintro _ ⟨j, x⟩ _ k
  obtain ⟨_, e⟩ := k 0
  have : j = i := sumView_has g (.inl rfl) e
  subst j; exact ⟨x, rfl⟩

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsConcat

/- HW.T.Gets.Supply -/
noncomputable section FromHWTGetsSupply

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter Topology
open scoped Classical

namespace Parcel

variable (I : Type) [Fintype I]

abbrev Pile (n : ℕ) := Σ i : Fin n, Fin i.val → I

variable {I} {n : ℕ}

def pack (l : Option I) (p : Pile I n) : Pile I (n + 1) :=
  l.elim ⟨p.1.castSucc, p.2⟩ fun i => ⟨p.1.succ, Fin.cons i p.2⟩

omit [Fintype I] in
lemma inj {l k : Option I} (e : l.isSome = k.isSome) (p q : Pile I n) :
    pack l p = pack k q ↔ l = k ∧ p = q := by
  refine ⟨?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨i, p⟩ := p; obtain ⟨j, q⟩ := q
  cases l <;> cases k <;> try contradiction
  · intro h
    have he : i = j := Fin.castSucc_inj.mp (Sigma.mk.inj h).1
    subst j
    have : p = q := eq_of_heq (Sigma.mk.inj h).2
    subst q; exact ⟨rfl, rfl⟩
  · intro h
    have he : i = j := Fin.succ_inj.mp (Sigma.mk.inj h).1
    subst j
    have := eq_of_heq (Sigma.mk.inj h).2
    simp at this
    grind

def wt (w : ℝ) (p : Pile I n) :=
  -(p.1.val : ℝ) * (w * Real.log (Nat.card I))

lemma value [Nonempty I] (hn : 0 < n) (w : ℝ) :
    soft w (fun p : Pile I n => (wt w p : WithBot ℝ)) = ↑(w * Real.log n) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
  trans soft w (fun _ : Fin n => 0)
  · refine soft_congr fun i => ?_
    simp only [wt, Nat.card_eq_fintype_card]
    rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, ← WithBot.coe_add, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Real.log_pow, ← WithBot.coe_zero]
    congr 1; ring
  · simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const]

lemma trim {w : ℝ} {x y : WithBot ℝ}
    (h : ∀ n : ℕ, 0 < n → x + ↑(w * Real.log n) ≤ y + ↑(w * Real.log ↑(n + 1 : ℕ))) :
    x ≤ y := by
  cases x with
  | bot => exact bot_le
  | coe x =>
    cases y with
    | bot => simpa using h 1 (by decide)
    | coe y =>
      have lim : Tendsto (fun n : ℕ => w * Real.log ((n + 1 : ℝ) / n)) atTop (𝓝 0) := by
        have e : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        have := (e.log (by norm_num)).const_mul w
        simp only [add_zero, Real.log_one, mul_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [add_div, div_self (by positivity), one_div]
      rw [WithBot.coe_le_coe, ← sub_nonpos]
      refine ge_of_tendsto lim ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      specialize h n hn
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe,
        Nat.cast_add, Nat.cast_one] at h
      rw [Real.log_div (by positivity) (by positivity)]
      linarith

end Parcel

section

open Parcel
variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y I : Type} [Finite X] [Finite Y] [Finite I]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

lemma sc_offer [Nonempty I] {u : Finset E} (hu : u.Nonempty)
    (hv : V.Separates) (hw : W.Separates) (hs : V.Score s) (ht : W.Score t)
    (f : X → Y) (l : X → Option I)
    (flag : ∀ a ∈ u, ∀ x y, W.rel a (f x) (f y) → (l x).isSome = (l y).isSome)
    (cover : ∀ y, ∃ x, f x = y)
    (fill : ∀ x (k : Option I), (l x).isSome = k.isSome → ∃ x', f x' = f x ∧ l x' = k)
    (rel : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y) ∧ (a ∈ u → l x = l y))
    (cost : ∀ x, s x = t (f x) -
      (l x).elim 0 (fun _ => (width u + C.c) * Real.log (Nat.card I)))
    (get : ∀ x, T x = U (f x)) :
    P.score V s T ≤ P.score W t U := by
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := hu
  let w := width u + C.c
  let G n := ghzView u (Pile I n)
  have sep (n) : (G n).Separates := fun _ _ h => h a ha
  have mark (n) : (G n).Score (wt w) :=
    .site a fun _ _ h => congrArg _ (show _ = _ from h ha)
  have prize (n) (hn : 0 < n) : P.score (G n) (wt w) 1 = ↑(w * Real.log n) := by
    unfold G
    rw [P.ghz_score ⟨a, ha⟩]
    simpa using value (I := I) hn w
  refine trim (w := w) fun n hn => ?_
  rw [← prize n hn, ← prize (n + 1) (by omega),
    ← P.sc_prod hs (mark _), ← P.sc_prod ht (mark _)]
  refine P.sc_submatch (hv.prod (sep _)) (hw.prod (sep _))
    (hs.prod (mark _)) (ht.prod (mark _))
    id (fun i => (f i.1, pack (l i.1) i.2)) ?_ ?_ ?_
    (fun i _ => ⟨i, rfl⟩) ?_
  · rintro b ⟨x, p⟩ ⟨y, q⟩
    change (V.rel b x y ∧ (b ∈ u → p = q)) ↔
      W.rel b (f x) (f y) ∧ (b ∈ u → pack (l x) p = pack (l y) q)
    rw [rel, and_assoc]
    refine and_congr_right fun h => ?_
    rw [← forall_and]
    exact forall_congr' fun hb => (inj (flag b hb x y h) p q).symm
  · rintro ⟨x, p⟩ _
    simp only [id_eq, cost]; apply le_of_eq
    cases l x <;> simp [pack, wt, w]
    ring
  · simp [get]
  · rintro ⟨y, q⟩ _ k
    obtain ⟨x, rfl⟩ := cover y
    obtain ⟨⟨z, p⟩, r, h⟩ := k a
    obtain ⟨x', e, e'⟩ := fill x (l z) (flag a ha x z r)
    exact ⟨(x', p), Prod.ext e ((congrArg (fun i => pack i p) e').trans (h ha).symm)⟩

end Price
end

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g : Gen K R}

open Ctx

def Ctx.zone (r : ℝ) (s : Finset Plane) := (insert 0 s).image (cloud r)

lemma Ctx.zone_ne (r : ℝ) (s : Finset Plane) : (zone r s).Nonempty :=
  (Finset.insert_nonempty _ _).image _

namespace Gets

lemma k_supply (hg : g.In s) (I : Type) [Finite I] :
    Gets C r s ((width (zone r s) + C.c) * Real.log (Nat.card I))
      (Gen.concat s (fun _ : I => g)) g := by
  let H := fun _ : I => g
  have k := in_concat (g := H) (fun _ => hg) (t := s) le_rfl
  rcases isEmpty_or_nonempty I with hem | hne
  · refine k_zero k hg ?_ _
    ext j x; exact isEmptyElim x.1
  refine ⟨k, hg, ?_⟩
  intro P X _ V u hv hu A B t ht a
  let f := Option.map (show (Gen.concat s H).X → g.X from fun i => i.2)
  let l := Option.map (fun i : (Gen.concat s H).X => i.1)
  have here (b x y) :
      (opt t (Gen.concat s H).view).rel b x y ↔
        (opt t g.view).rel b (f x) (f y) ∧ (b ∈ insert 0 s → l x = l y) := by
    cases x <;> cases y
    · simp
    · exact ⟨fun n => ⟨n, fun hb =>
        False.elim (n (Finset.insert_subset_insert _ ht hb))⟩, fun h => h.1⟩
    · exact ⟨fun n => ⟨n, fun hb =>
        False.elim (n (Finset.insert_subset_insert _ ht hb))⟩, fun h => h.1⟩
    · rename_i x y
      obtain ⟨i, x⟩ := x
      obtain ⟨j, y⟩ := y
      change (opt t (Gen.concat s H).view).rel b (some ⟨i, x⟩) (some ⟨j, y⟩) ↔
        (opt t g.view).rel b (some x) (some y) ∧ (b ∈ insert 0 s → some i = some j)
      erw [some_rel (k.mono ht), some_rel (hg.mono ht)]
      simp only [Finset.mem_insert, Option.some.injEq]
      change _ ↔ _ ∧ (b ∈ live s → i = j)
      by_cases hb : b ∈ live s
      · constructor
        · intro e
          have z : i = j := hasConcat (g := H) (fun _ => hg) hb e
          subst j; exact ⟨(rel_sumView ..).mp e, fun _ => rfl⟩
        · rintro ⟨e, z⟩; cases z hb; exact (rel_sumView ..).mpr e
      · exact iff_of_true (by_contra fun n => hb (k ⟨_, _, n⟩))
          ⟨by_contra (fun n => hb (hg ⟨_, _, n⟩)), fun z => (hb z).elim⟩
  rw [test_eq, test_eq]
  refine P.sc_offer (zone_ne r s) (Ctx.sep hv (k.mono ht) _) (Ctx.sep hv (hg.mono ht) _)
    (hwgt hu (k.mono ht) ..) (hwgt hu (hg.mono ht) ..)
    (fun i => (i.1, f i.2)) (fun i => l i.2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro b hb i j h
    obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.mp hb
    have z := h.2 b rfl (Finset.insert_subset_insert _ ht hbs)
    rcases i with ⟨_, _ | _⟩ <;> rcases j with ⟨_, _ | _⟩ <;> first | rfl | contradiction
  · rintro ⟨z, _ | x⟩
    · exact ⟨(z, none), rfl⟩
    · exact ⟨(z, some ⟨hne.some, x⟩), rfl⟩
  · rintro ⟨z, _ | ⟨_, x⟩⟩ (_ | j) e <;> try contradiction
    · exact ⟨(z, none), rfl, rfl⟩
    · exact ⟨(z, some ⟨j, x⟩), rfl, rfl⟩
  · simp [H, vw, here, zone, forall_and, and_assoc, -Finset.image_insert, -Finset.mem_insert]
    grind
  · rintro ⟨z, _ | ⟨i, x⟩⟩ <;> simp [wgt, H, f, l, Gen.concat]
    ring
  · rintro ⟨z, _ | ⟨i, x⟩⟩ <;> rfl

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsSupply

/- HW.T.Gets.Sum -/
noncomputable section FromHWTGetsSum

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c : ℝ}

open Ctx

lemma zone_bill (C : Tariff K) (r : ℝ) (s : Finset Plane) :
    width (zone r s) + C.c + (insert 0 s).card * C.c ≤ C.unit r s := by
  rw [zone, Width.cloud_rule, Tariff.unit, tariffUnit]
  have h : ((insert 0 s).card : ℝ) ≤ s.card + 1 := by
    exact_mod_cast Finset.card_insert_le ..
  nlinarith [C.c_nonneg]

namespace Gets

lemma k_branches {I : Type} [Finite I] {g : I → Gen K R} (hh : h.In s)
    (p : ∀ i, Gets C r s c (g i) h) {k}
    (q : Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card I)) k (Gen.concat s g)) :
    Gets C r s (c + C.unit r s * Real.log (Nat.card I)) k h := by
  refine (q.k_trans ((k_concat p).k_trans (k_supply hh I))).k_mono ?_
  rw [add_comm, add_assoc, ← add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (zone_bill ..) (Real.log_natCast_nonneg _))

lemma k_fork {I : Type} [Finite I] {g : I → Gen K R} (hh : h.In s)
    (p : ∀ i, Gets C r s c (g i) h) (ht : t ⊆ s) :
    Gets C r s (c + C.unit r s * Real.log (Nat.card I)) (Gen.concat t g) h :=
  k_branches hh p (k_trim (fun i => (p i).outIn) ht)

lemma k_sum (hg : g.In s) (hh : h.In s)
    {I : Type} [Fintype I] (T : I → Matrix R g.X K) (he : g.T = ∑ i, T i)
    (p : ∀ i, Gets C r s c (g.set (T i)) h) :
    Gets C r s (c + C.unit r s * Real.log (Nat.card I)) g h :=
  k_branches hh p (k_merge hg T he)

lemma k_double (k : ℕ) (p : Gets C r s (c + C.unit r s * Real.log k) g h) :
    Gets C r s (c + 2 * C.unit r s * Real.log k) g h :=
  p.k_mono (by nlinarith [Real.log_natCast_nonneg k, C.unit_nonneg r s])

end Gets
end Gen

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTGetsSum

/- HW.T.Comparison -/
noncomputable section FromHWTComparison

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Ctx

omit [Field K] [Finite R] in
lemma inside_g (hg : g.In s) : inside g.view.layout s := by
  intro a ha
  exact Finset.mem_insert.mpr (hg (by simpa using! ha))

variable {w : g.view.Space → ℝ}

def packed (hw : g.Extends w) := kit g.view.layout w hw.1 g.dense

lemma pack_pair (hg : g.In s) (hw : g.Extends w) :
    Gets C r s 0 g (packed hw) ∧ Gets C r s 0 (packed hw) g := by
  have p : (packed hw).In s := kitIn (inside_g hg) hw.1 _
  have rel (a x y) : g.view.rel a x y ↔
      (packed hw).view.rel a (g.view.encode x) (g.view.encode y) := by
    simp [packed, kit]
  have cov (j i) (h : (packed hw).T j i ≠ 0) : ∃ x, g.view.encode x = i := by
    by_contra n
    exact h (g.view.expand_of_notMem (g.T j) n)
  exact ⟨Gets.k_fwd hg p _ rel (fun x => (congrFun hw.2 x).symm)
    (fun j x => (g.sep.expand_encode ..).symm) cov,
    Gets.k_rev p hg _ (fun _ _ _ => (rel ..).symm) (fun x => congrFun hw.2 x)
      (fun j x => g.sep.expand_encode ..) cov⟩

end Ctx

open Ctx

namespace Gets

lemma k_step (hg : g.In s) (hh : h.In s) {k : ℕ} (p : Step C k c g h) :
    Gets C r s (c + C.unit r s * Real.log k) g h := by
  obtain ⟨v, u, hv, hu, A, ha, e⟩ := p
  let T (i : Fin k) : Matrix R g.view.Space K := Matrix.of fun j => mv (A i) (h.dense j)
  have z (i) : Gets C r s c ((packed hv).set (T i)) (packed hu) :=
    k_dense (inside_g hh) (inside_g hg) hu.1 hv.1 (ha i).1 (ha i).2 (fun _ => rfl)
  have gv := (pack_pair (C := C) (r := r) hg hv).1
  have uh := (pack_pair (C := C) (r := r) hh hu).2
  refine gv.k_then (k_through ?_ uh)
  have eq : g.dense = ∑ i, T i := by
    let := Fintype.ofFinite h.view.Space
    ext j y
    simp only [Matrix.of_apply, e, T, Matrix.sum_apply, mv_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simpa using k_sum gv.inIn uh.outIn T eq z

end Gets

end Gen

open Gen

instance : GetsAPI where
  getsRules := {
    refl := Gets.k_refl
    mono := Gets.k_mono
    weaken p _ h := Gets.k_weaken p h
    trans := Gets.k_trans
    shift := Gets.k_shift
    prod p _ _ _ _ _ q := Gets.k_prod p q
    rows p _ _ f := Gets.k_rows p f
    left p _ _ _ A := Gets.k_left p A
    piece hg hh _ x y a _ e c g h b := Gets.k_piece hg hh x y a e c g h b
    iso hg _ he := Gets.k_iso hg he
    restrict hg _ _ f hf := Gets.k_restrict hg f hf
    scale hg a _ hc := Gets.k_scale hg a hc
    zero := Gets.k_zero
    rescore hg _ hw _ hc := Gets.k_rescore hg hw hc
    face hg _ hw hn _ ht := Gets.k_face hg hw hn ht
    of_step hg hh _ _ p := Gets.k_step hg hh p
    concat := Gets.k_concat
    fork hh _ p _ ht := Gets.k_double _ (Gets.k_fork hh p ht)
    of_branch p i _ ht := Gets.k_of_branch p i ht
    of_sum hg hh _ _ T e _ p := Gets.k_double _ (Gets.k_sum hg hh T e p)
    hub := Gets.k_hub
    full := Gets.k_full }

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTComparison
