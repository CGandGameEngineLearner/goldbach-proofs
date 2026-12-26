import Mathlib

/-!
A para-Lindelöf Dowker space

Problem 502, Open Problems in Topology II, Chapter 27, as formalized
by The Formal Conjectures Authors, Apache-2.0
(google-deepmind/formal-conjectures, 3bc39c3ca064f803f3c959ece04039846e6b3b33).
See also https://topologybyexample.com/problems/tbe-op-0379.html.

The discrete levels and finite binary tests follow the method of
Z. Balogh, A small Dowker space in ZFC, Proc. Amer. Math. Soc.
124 (1996), 2555–2560. The layered separation and diagonal arguments
were informed by Topology by Example, David R. MacIver and contributors
(source code under Apache-2.0), particularly
https://topologybyexample.com/lean/Spaces/BaloghLayers.html and
https://topologybyexample.com/lean/Theorems/BaloghSymmetricDiagonal.html.

We add countable sets of possible owners. Local upper bounds on those
sets give locally countable refinements. A well-order of the tests
lets us define the owners using only earlier conditions. The main
combinatorial argument proves that the diagonal obstruction survives.
Finite games reserve the additional tests and points needed by each
representative. A single countable schedule plays the games together.
-/

namespace ParaLayers

open Set Function Cardinal

structure Tag where
  val : Set ℝ

abbrev Pt := ℝ × ℕ

structure Cmd where
  keys : Finset Tag
  ask : Finset (Tag × Pt)
  avoid : Finset ℝ

abbrev Setting := Option Prop × {S : Set Pt // S.Countable}

abbrev Codes := ℝ → Tag → Setting

def Universal (u : Codes) : Prop :=
  ∀ (M : Set Tag), M.Countable → ∀ r : Tag → Setting, ∀ Z : Set ℝ, Z.Countable →
    ∃ b : ℝ, b ∉ Z ∧ ∀ p ∈ M, u b p = r p

private def blank : Setting := (none, ⟨∅, Set.countable_empty⟩)

lemma codeProd {α β : Type} (ha : Cardinal.mk α ≤ 𝔠) (hb : Cardinal.mk β ≤ 𝔠) : Cardinal.mk (α × β) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hb).trans_eq (mul_eq_self aleph0_le_continuum)

lemma codeMap {α β : Type} [Countable α] (hb : Cardinal.mk β ≤ 𝔠) : Cardinal.mk (α → β) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id]
  exact ((power_le_power_right hb).trans
    (power_le_power_left continuum_ne_zero mk_le_aleph0)).trans_eq continuum_power_aleph0

lemma tiny {α : Type} [Countable α] : Cardinal.mk α ≤ 𝔠 :=
  mk_le_aleph0.trans aleph0_le_continuum

lemma pt_bound : Cardinal.mk Pt ≤ 𝔠 := codeProd mk_real.le tiny

lemma setting_bound : Cardinal.mk Setting ≤ 𝔠 := by
  classical
  let enum (s : {s : Set Pt // s.Countable}) : Option (ℕ → Pt) :=
    if h : s.val.Nonempty then some (s.property.exists_eq_range h).choose else none
  have recover (s : {s : Set Pt // s.Countable}) :
      (enum s).elim (∅ : Set Pt) Set.range = s.val := by
    unfold enum
    split
    · next h => exact (s.property.exists_eq_range h).choose_spec.symm
    · next h => exact (Set.not_nonempty_iff_eq_empty.mp h).symm
  have hi : Injective enum := fun a b he => Subtype.ext (by rw [← recover a, he, recover])
  refine codeProd tiny ((mk_le_of_injective hi).trans ?_)
  rw [mk_option]
  exact (add_le_add (codeMap pt_bound) (one_le_aleph0.trans aleph0_le_continuum)).trans_eq
    (add_eq_self aleph0_le_continuum)

def readAt (p : Tag) (s : ℝ) : Prop := s ∈ p.val

lemma readAt_ext {p q : Tag} (h : ∀ s, readAt p s ↔ readAt q s) : p = q := by
  rcases p with ⟨a⟩
  rcases q with ⟨b⟩
  exact congrArg Tag.mk (Set.ext h)

structure Table where
  point : ℕ × ℕ → ℝ
  row : ℕ → (Set (ℕ × ℕ) × Setting)

def Table.trace (u : Table) (p : Tag) : Set (ℕ × ℕ) :=
  {i | readAt p (u.point i)}

open Classical in
noncomputable def Table.run (u : Table) (p : Tag) : Setting :=
  if h : ∃ k, (u.row k).1 = u.trace p then (u.row h.choose).2 else blank

lemma tableSmall : Cardinal.mk Table ≤ 𝔠 := by
  let f (u : Table) := (u.point, u.row)
  have hi : Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa [f] using e
  refine (mk_le_of_injective hi).trans (codeProd (codeMap ?_) (codeMap (codeProd ?_ setting_bound)))
  · exact mk_real.le
  · rw [mk_set]
    exact power_le_power_left (by norm_num : (2 : Cardinal.{0}) ≠ 0) mk_le_aleph0

lemma canStore (S : Set Tag) (hS : S.Countable) (r : Tag → Setting) :
    ∃ u : Table, ∀ p ∈ S, u.run p = r p := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hS.exists_eq_range hs
    have sep (i : ℕ × ℕ) : ∃ s, (readAt (p i.1) s ↔ readAt (p i.2) s) → p i.1 = p i.2 := by
      by_contra! hf
      exact (hf 0).2 (readAt_ext fun s => (hf s).1)
    choose z hz using sep
    let t (q : Tag) : Set (ℕ × ℕ) := {i | readAt q (z i)}
    let u : Table := ⟨z, fun k => (t (p k),r (p k))⟩
    refine ⟨u, ?_⟩
    rw [hp]
    rintro _ ⟨i,rfl⟩
    have h : ∃ k, (u.row k).1 = u.trace (p i) := ⟨i,rfl⟩
    have e : t (p h.choose) = t (p i) := h.choose_spec
    have e' : p h.choose = p i := hz (h.choose,i) (Set.ext_iff.mp e (h.choose,i))
    rw [Table.run,dite_eq_left h]
    exact congrArg r e'
  · exact ⟨⟨fun _ => 0,fun _ => (∅,blank)⟩,fun p hp => (hs ⟨p,hp⟩).elim⟩

lemma universal_exists : ∃ u, Universal u := by
  classical
  have : Nonempty Table := ⟨⟨fun _ => 0, fun _ => (∅,blank)⟩⟩
  obtain ⟨e⟩ := (Cardinal.le_def (Table × ℝ) ℝ).mp
    ((codeProd tableSmall mk_real.le).trans_eq mk_real.symm)
  refine ⟨fun b => (invFun e b).1.run, fun S hS r Z hZ => ?_⟩
  obtain ⟨t,ht⟩ := canStore S hS r
  have fresh : ∃ a : ℝ, e (t,a) ∉ Z := by
    by_contra! h
    let f (a : ℝ) : Z := ⟨e (t,a),h a⟩
    have hf : Injective f := fun _ _ he =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val he))
    have : Countable Z := hZ.to_subtype
    exact aleph0_lt_continuum.not_ge (mk_real.symm.le.trans
      ((mk_le_of_injective hf).trans mk_le_aleph0))
  obtain ⟨a,ha⟩ := fresh
  refine ⟨e (t,a),ha,?_⟩
  simpa only [leftInverse_invFun e.injective (t,a)] using ht

lemma sizeTag : Cardinal.mk Tag = 2 ^ 𝔠 := by
  let e : Tag ≃ Set ℝ := ⟨Tag.val,Tag.mk,fun _ => rfl,fun _ => rfl⟩
  rw [mk_congr e, mk_set, mk_real]

lemma largeTag : 𝔠 < Cardinal.mk Tag := by rw [sizeTag]; exact Cardinal.cantor _

lemma infTag : ℵ₀ ≤ Cardinal.mk Tag := aleph0_le_continuum.trans largeTag.le

lemma prodTag {α β : Type} (ha : Cardinal.mk α ≤ Cardinal.mk Tag)
    (hb : Cardinal.mk β ≤ Cardinal.mk Tag) : Cardinal.mk (α × β) ≤ Cardinal.mk Tag := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hb).trans_eq (mul_eq_self infTag)

lemma task_size : Cardinal.mk (Pt → Cmd) ≤ Cardinal.mk Tag := by
  have : Infinite Tag := aleph0_le_mk_iff.mp infTag
  have small : Cardinal.mk Cmd ≤ Cardinal.mk Tag := by
    let f (x : Cmd) := (x.keys, x.ask, x.avoid)
    have hi : Injective f := by
      rintro ⟨a,b,c⟩ ⟨d,e,i⟩ h
      simpa [f] using h
    refine (mk_le_of_injective hi).trans (prodTag ?_ (prodTag ?_ ?_))
    · rw [mk_finset_of_infinite]
    · rw [mk_finset_of_infinite]
      exact prodTag le_rfl (pt_bound.trans largeTag.le)
    · rw [mk_finset_of_infinite, mk_real]
      exact largeTag.le
  rw [mk_arrow, lift_id, lift_id]
  refine (power_le_power_right small).trans ((power_le_power_left
    (aleph0_pos.trans_le infTag).ne' pt_bound).trans_eq ?_)
  rw [sizeTag, ← Cardinal.power_mul, mul_eq_self aleph0_le_continuum]

lemma allKeys (g : Pt → Cmd) : Cardinal.mk ↥(⋃ x, ((g x).keys : Set Tag)) ≤ 𝔠 := by
  refine (mk_iUnion_le _).trans ((mul_le_mul' pt_bound ?_).trans_eq
    (mul_eq_self aleph0_le_continuum))
  exact ciSup_le' fun _ => tiny

/-- The cofinality of the initial order on the tags is greater than continuum.
Thus even a family of continuum many requests has a common strict upper bound. -/
lemma evade {A : Type} [LinearOrder A] [WellFoundedLT A]
    (sizeA : Cardinal.mk A = 2 ^ 𝔠)
    (ho : (Cardinal.mk A).ord = Ordinal.type (fun x y : A => x < y))
    (S : Set A) (hs : Cardinal.mk S ≤ 𝔠)
    (e : A → A) (he : Injective e) : ∃ b, ∀ s ∈ S, s < e b := by
  have largeA : 𝔠 < Cardinal.mk A := by rw [sizeA]; exact Cardinal.cantor _
  have infA := aleph0_le_continuum.trans largeA.le
  have cof : Cardinal.mk S < (Cardinal.mk A).ord.cof := by
    rw [sizeA]
    exact hs.trans_lt (lt_cof_ord_power aleph0_le_continuum (by norm_num))
  let f (s : S) := Iic s.val
  have bound : Cardinal.mk ↥(⋃ s : S, f s) < Cardinal.mk A := by
    exact (mk_iUnion_le f).trans_lt (mul_lt_of_lt infA (hs.trans_lt largeA)
      (Cardinal.iSup_lt_of_lt_cof_ord cof fun s => mk_Iic_lt s.val ho infA))
  by_contra! hn
  have sub : range e ⊆ ⋃ s : S, f s := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨s,hs',h⟩ := hn b
    exact mem_iUnion.mpr ⟨⟨s,hs'⟩,h⟩
  have hle := mk_le_mk_of_subset sub
  rw [Cardinal.mk_range_eq e he] at hle
  exact bound.not_ge hle

lemma enumeration_exists :
    ∃ (_ : LinearOrder Tag) (_ : WellFoundedLT Tag) (f : Tag → Pt → Cmd),
      (∀ t x s, s ∈ (f t x).keys → s < t) ∧ ∀ g : Pt → Cmd, ∃ t, f t = g := by
  classical
  obtain ⟨o,w,ho⟩ := exists_ord_eq_type_lt Tag
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (prodTag task_size (le_refl (Cardinal.mk Tag)))
  let empty : Cmd := ⟨∅,∅,∅⟩
  have : Nonempty ((Pt → Cmd) × Tag) := ⟨fun _ => empty,⟨∅⟩⟩
  let F (t : Tag) := (invFun e t).1
  let ok (t : Tag) := ∀ x s, s ∈ (F t x).keys → s < t
  refine ⟨o,w,fun t => if ok t then F t else fun _ => empty, ?_, ?_⟩
  · intro t
    dsimp only
    split
    · next hx => exact hx
    · simp [empty]
  intro g
  obtain ⟨b,hb⟩ := evade sizeTag ho _ (allKeys g) (fun i => e (g,i))
    (fun _ _ h => congrArg Prod.snd (e.injective h))
  have hf : F (e (g,b)) = g := by unfold F; rw [leftInverse_invFun e.injective]
  have hk : ok (e (g,b)) := by
    intro x s h
    rw [hf] at h
    exact hb s (mem_iUnion.mpr ⟨x,h⟩)
  exact ⟨e (g,b), (ite_eq_left hk).trans hf⟩

end ParaLayers

namespace ParaLayers

open Function Set

abbrev Owners := Tag → Pt → Set Pt

def Pass (u : Codes) (R : Owners) (g : Cmd) (x y : Pt) : Prop :=
  y.1 ∉ g.avoid ∧ ∀ t ∈ g.keys, (((u y.1 t).1.getD (y.1 ∈ t.val)) ↔ x.1 ∈ t.val) ∧
    R t y ⊆ R t x ∧ ∀ j ∈ R t x, (t,j) ∈ g.ask → j ∈ R t y

def Next (u : Codes) (R : Owners) (g : Cmd) (x y : Pt) : Prop :=
  x.2 = y.2 + 1 ∧ Pass u R g x y

def Covering (u : Codes) (R : Owners) : Prop :=
  ∀ g : Pt → Pt → Cmd, ∃ t : Tag, ∀ x : Pt, ∃ j ∈ R t x,
    Relation.ReflTransGen (fun z y => Next u R (g j z) z y) j x

def Diagonal (u : Codes) (R : Owners) : Prop :=
  ∀ (c k : ℝ → ℕ) (g : ℝ → Cmd), ∃ a b : ℝ,
    c a = c b ∧ k a = k b ∧ Pass u R (g a) (a,k a+1) (b,k a)

end ParaLayers

namespace ParaLayers

open Function Set
open scoped Classical

noncomputable section

abbrev Book := Tag → Pt → Pt → Cmd

section Coding

lemma bookExists :
    ∃ (_ : LinearOrder Tag) (_ : WellFoundedLT Tag) (A : Book),
      (∀ t j x s, s ∈ (A t j x).keys → s < t) ∧
      ∀ g : Pt → Pt → Cmd, ∃ t, A t = g := by
  obtain ⟨o,w,f,hf,hs⟩ := enumeration_exists
  have hp : Cardinal.mk Pt ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact codeProd Cardinal.mk_real.le (Cardinal.mk_nat.le.trans Cardinal.aleph0_le_continuum)
  have hi : Cardinal.mk (Pt × Pt) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_real] at hp ⊢
    exact codeProd hp hp
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hi
  refine ⟨o,w,fun t j x => f t (e (j,x),0),fun t j x s => hf t _ s,?_⟩
  intro g
  let F (y : Pt) := Function.uncurry g (invFun e y.1)
  obtain ⟨t,ht⟩ := hs F
  refine ⟨t,?_⟩
  funext j x
  simp only [ht,F,leftInverse_invFun e.injective _,uncurry_apply_pair]

end Coding

def route (u : Codes) (A : Book) (R : Owners) (t : Tag) (j x : Pt) : Prop :=
  Relation.ReflTransGen (fun z y => Next u R (A t j z) z y) j x

def proposal (u : Codes) (t : Tag) (x : Pt) := (u x.1 t).2.val

def assign (u : Codes) (A : Book) (R : Owners) (t : Tag) (x : Pt) : Set Pt :=
  if ∃ j ∈ proposal u t x, route u A R t j x then proposal u t x else {x}

local instance tagOrder : LinearOrder Tag := bookExists.choose

local instance tagWF : WellFoundedLT Tag := bookExists.choose_spec.choose

def theBook : Book := bookExists.choose_spec.choose_spec.choose

def Earlier (A : Book) : Prop :=
  ∀ t j x s, s ∈ (A t j x).keys → s < t

lemma route_eq (u : Codes) {A : Book} (hA : Earlier A) (t : Tag)
    (R S : Owners) (he : ∀ s, s < t → R s = S s) : route u A R t = route u A S t := by
  funext j x
  have hrel : (fun z y => Next u R (A t j z) z y) =
      (fun z y => Next u S (A t j z) z y) := by
    funext z y
    unfold Next Pass
    congr 2
    apply propext
    refine forall_congr' (fun s => forall_congr' (fun hs => ?_))
    rw [he s (hA t j z s hs)]
  unfold route
  rw [hrel]

/-- A proposal is retained if it contains an owner with a route to x.
Otherwise x serves as its own owner. -/
lemma ownersExist (u : Codes) {A : Book} (hA : Earlier A) :
    ∃ R : Owners, ∀ t, R t = assign u A R t := by
  let step (t : Tag) (f : ∀ s, s < t → Pt → Set Pt) :=
    assign u A (fun s => if h : s < t then f s h else fun _ => ∅) t
  let R : Owners := wellFounded_lt.fix step
  refine ⟨R,fun t => ?_⟩
  have h : R t = step t (fun s _ => R s) := wellFounded_lt.fix_eq step t
  rw [h]
  let S : Owners := fun s => if _ : s < t then R s else fun _ => ∅
  change assign u A S t = _
  have he : ∀ s, s < t → S s = R s := by
    intro s hs
    simp [S,hs]
  funext x
  unfold assign
  rw [route_eq u hA t S R he]

structure Data where
  u : Codes
  A : Book
  R : Owners
  early : Earlier A
  good : Universal u
  eqn : ∀ t, R t = assign u A R t

variable (d : Data)

lemma Data.countable (t : Tag) (x : Pt) : (d.R t x).Countable := by
  rw [d.eqn t]
  unfold assign
  split
  · exact (d.u x.1 t).2.property
  · exact countable_singleton _

lemma Data.witness (t : Tag) (x : Pt) : ∃ j ∈ d.R t x, route d.u d.A d.R t j x := by
  have he : d.R t x = assign d.u d.A d.R t x := congrFun (d.eqn t) x
  rw [he]
  unfold assign
  split
  · assumption
  · exact ⟨x,mem_singleton _,Relation.ReflTransGen.refl⟩

def Data.prep (t : Tag) (x : Pt) : Cmd :=
  d.A t (d.witness t x).choose x

lemma Data.keep {t : Tag} {x y : Pt}
    (hp : proposal d.u t y = d.R t x)
    (hn : Next d.u d.R (d.prep t x) x y) :
    d.R t y = d.R t x := by
  let j := (d.witness t x).choose
  have he : d.R t y = assign d.u d.A d.R t y := congrFun (d.eqn t) y
  have ho : ∃ k ∈ proposal d.u t y, route d.u d.A d.R t k y := by
    rw [hp]
    exact ⟨j,(d.witness t x).choose_spec.1,
      Relation.ReflTransGen.tail (d.witness t x).choose_spec.2 hn⟩
  rw [he,assign,ite_eq_left ho,hp]

def contained (g h : Cmd) : Prop :=
  g.keys ⊆ h.keys ∧ g.ask ⊆ h.ask ∧ g.avoid ⊆ h.avoid

lemma contained.refl (g : Cmd) : contained g g := ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩

lemma contained.trans {g h k : Cmd} (hg : contained g h) (hh : contained h k) :
    contained g k := ⟨fun _ e => hh.1 (hg.1 e),fun _ e => hh.2.1 (hg.2.1 e),
      fun _ e => hh.2.2 (hg.2.2 e)⟩

def closedCmd (x : Pt) (g : Cmd) : Prop :=
  ∀ s ∈ g.keys, contained (d.prep s x) g

abbrev Stage := WithTop Tag

def before (j : Stage) (g : Cmd) : Prop :=
  ∀ s ∈ g.keys, (s : Stage) < j

def mergeCmd (f g : Cmd) : Cmd :=
  ⟨f.keys ∪ g.keys,f.ask ∪ g.ask,f.avoid ∪ g.avoid⟩

lemma mergeLeft (f g : Cmd) : contained f (mergeCmd f g) :=
  ⟨Finset.subset_union_left,Finset.subset_union_left,Finset.subset_union_left⟩

lemma mergeRight (f g : Cmd) : contained g (mergeCmd f g) :=
  ⟨Finset.subset_union_right,Finset.subset_union_right,Finset.subset_union_right⟩

lemma saturated (j : Stage) (x : Pt) (f : Cmd) (h : before j f) :
    ∃ g, contained f g ∧ closedCmd d x g ∧ before j g := by
  induction j using WellFoundedLT.induction generalizing f with
  | ind j ih =>
    have sub (s : Tag) (hs : s ∈ f.keys) :
        ∃ g, contained (d.prep s x) g ∧ closedCmd d x g ∧ before j g := by
      have hk : before s (d.prep s x) :=
        fun t ht => WithTop.coe_lt_coe.mpr (d.early s _ x t ht)
      obtain ⟨g,hg,hg',hgj⟩ := ih s (h s hs) _ hk
      exact ⟨g,hg,hg',fun t ht => (hgj t ht).trans (h s hs)⟩
    have aux (S : Finset Tag) (hs : S ⊆ f.keys) :
        ∃ g, before j g ∧ closedCmd d x g ∧
          ∀ s ∈ S, contained (d.prep s x) g := by
      induction S using Finset.induction_on with
      | empty =>
        exact ⟨⟨∅,∅,∅⟩,by simp [before],by simp [closedCmd],by simp⟩
      | @insert t S ht ih' =>
        obtain ⟨g,hg,hg',hp⟩ := ih' (fun _ ha => hs (Finset.mem_insert_of_mem ha))
        obtain ⟨k,hk,hk',hb⟩ := sub t (hs (Finset.mem_insert_self _ _))
        refine ⟨mergeCmd g k,?_,?_,?_⟩
        · intro s hq
          exact (Finset.mem_union.mp hq).elim (hg s) (hb s)
        · intro s hq
          exact (Finset.mem_union.mp hq).elim
            (fun h' => (hg' s h').trans (mergeLeft g k))
            (fun h' => (hk' s h').trans (mergeRight g k))
        · intro s hq
          rcases Finset.mem_insert.mp hq with rfl|hf
          · exact hk.trans (mergeRight g k)
          · exact (hp _ hf).trans (mergeLeft g k)
    obtain ⟨g,hg,hg',hp⟩ := aux f.keys (fun _ e => e)
    refine ⟨mergeCmd f g,mergeLeft _ _,?_,?_⟩
    · intro s hs
      exact ((Finset.mem_union.mp hs).elim (hp s) (hg' s)).trans (mergeRight _ _)
    · intro s hs
      exact (Finset.mem_union.mp hs).elim (h s) (hg s)

/-- The top job addresses a proposed point-finite refinement.
Each earlier job secures an owner for a given lower position. -/
structure Work extends Data where
  terminal : ℝ → Cmd
  color : ℝ → ℕ × ℕ

variable (w : Work)

def Work.start (j : Stage) (x : Pt) : Cmd :=
  WithTop.recTopCoe (w.terminal x.1) (fun t => w.A t x x) j

lemma Work.earlyStart (j : Stage) (x : Pt) : before j (w.start j x) := by
  induction j using WithTop.recTopCoe with
  | top => exact fun s _ => WithTop.coe_lt_top s
  | coe t => exact fun s h => WithTop.coe_lt_coe.mpr (w.early t _ _ s h)

abbrev upper (n : ℕ) (a : ℝ) : Pt := (a,n+1)

def Work.cmd (j : Stage) (n : ℕ) (a : ℝ) :=
  (saturated w.toData j (upper n a) _ (w.earlyStart j (upper n a))).choose

lemma Work.cmdSpec (j : Stage) (n : ℕ) (a : ℝ) :
    contained (w.start j (upper n a)) (w.cmd j n a) ∧
    closedCmd w.toData (upper n a) (w.cmd j n a) ∧ before j (w.cmd j n a) :=
  (saturated w.toData j (upper n a) _ (w.earlyStart j (upper n a))).choose_spec

def Work.demand (j : Stage) (n : ℕ) (a : ℝ) (t : Tag) : Finset Pt :=
  ((w.cmd j n a).ask.image Prod.snd).filter
    (fun y => y ∈ w.R t (upper n a) ∧ (t,y) ∈ (w.cmd j n a).ask)

/-! A finite game for one representative -/

abbrev Small (α : Type) := {S : Set α // S.Countable}

structure Query where
  job : Stage
  n : ℕ
  roots : Finset Tag
  allowed : Set ℝ
  fixed : Finset Tag

structure Gift where
  tags : Finset Tag
  points : Finset Pt

def quiet : Gift := ⟨∅,∅⟩

abbrev Threat := Stage → Small Tag
abbrev Limit := Tag → Small Pt
abbrev Strategy := Threat → Limit → Stage → Gift

def Query.active (q : Query) (s : Stage) : Prop :=
  s = q.job ∨ ∃ t ∈ q.roots, (t : Stage) = s

def Query.ordered (q : Query) : Prop :=
  ∀ t ∈ q.roots, (t : Stage) < q.job

def Causal (q : Query) (f : Strategy) : Prop :=
  ∀ s, q.active s → ∀ Z L Z' L',
    (∀ r ≤ s, Z r = Z' r) → (∀ t : Tag, (t : Stage) < s → L t = L' t) →
      f Z L s = f Z' L' s

def success (q : Query) (L : Limit) (g : Stage → Gift) (a : ℝ) : Prop :=
  a ∈ q.allowed ∧ upper q.n a ∈ (g q.job).points ∧
    (∀ p ∈ (w.cmd q.job q.n a).keys, p ∈ q.fixed ∨ ∃ s, q.active s ∧ p ∈ (g s).tags) ∧
    ∀ t ∈ q.roots, (L t).val ⊆ w.R t (upper q.n a) ∧
      w.demand q.job q.n a t ⊆ (g t).points

def Wins (q : Query) : Prop :=
  ∃ f : Strategy, Causal q f ∧ ∀ Z L,
    (∀ s, q.active s → ∀ t ∈ (f Z L s).tags, t ∉ (Z s).val) ∧
    ∃ a, success w q L (f Z L) a

def restrictQuery (q : Query) (t : Tag) (A : Gift) (L : Small Pt) : Query where
  job := q.job
  n := q.n
  roots := q.roots.erase t
  allowed := {a ∈ q.allowed | L.val ⊆ w.R t (upper q.n a) ∧
    w.demand q.job q.n a t ⊆ A.points}
  fixed := q.fixed ∪ A.tags

def terminalMove (q : Query) (Z : Small Tag) : Prop :=
  ∃ a ∈ q.allowed, ∀ p ∈ (w.cmd q.job q.n a).keys, p ∈ Z.val → p ∈ q.fixed

def firstMove (q : Query) (t : Tag) (Z : Small Tag) : Prop :=
  ∃ A : Gift, (∀ e ∈ A.tags, e ∉ Z.val) ∧
    ∀ B : Small Pt, Wins w (restrictQuery w q t A B)

lemma terminalWins (q : Query) (he : q.roots = ∅)
    (h : ∀ Z, terminalMove w q Z) : Wins w q := by
  unfold terminalMove at h
  choose a ha hz using h
  let g (Z : Small Tag) : Gift :=
    ⟨(w.cmd q.job q.n (a Z)).keys \ q.fixed,{upper q.n (a Z)}⟩
  let f : Strategy := fun Z _ s => g (Z s)
  refine ⟨f,?_,?_⟩
  · intro s _ Z L Y K hZ _
    exact congrArg g (hZ s le_rfl)
  intro Z L
  refine ⟨?_,a (Z q.job),ha _,Finset.mem_singleton_self _,?_,?_⟩
  · intro s _ e he' hZ
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp he'
    exact hn (hz _ e hm hZ)
  · intro p hp
    by_cases hq : p ∈ q.fixed
    · exact Or.inl hq
    · exact Or.inr ⟨q.job,Or.inl rfl,Finset.mem_sdiff.mpr ⟨hp,hq⟩⟩
  · simp [he]

lemma firstWins (q : Query) (ho : q.ordered) (t : Tag) (ht : t ∈ q.roots)
    (hmin : ∀ s ∈ q.roots, t ≤ s)
    (h : ∀ Z, firstMove w q t Z) : Wins w q := by
  unfold firstMove at h
  choose A ha hA using h
  let q' (Z : Small Tag) (L : Small Pt) := restrictQuery w q t (A Z) L
  have hwin (Z : Small Tag) (L : Small Pt) : Wins w (q' Z L) := hA Z L
  unfold Wins at hwin
  choose f hf hpass using hwin
  let g : Strategy := fun Z L s =>
    if s = (t : Stage) then A (Z t) else f (Z t) (L t) Z L s
  have ht' : q.active t := Or.inr ⟨t,ht,rfl⟩
  have older {s : Stage} (hs : q.active s) (hn : s ≠ t) : (t : Stage) < s := by
    rcases hs with rfl|⟨r,hr,rfl⟩
    · exact ho _ ht
    · exact lt_of_le_of_ne (WithTop.coe_le_coe.mpr (hmin _ hr)) (Ne.symm hn)
  have active {s : Stage} (hs : q.active s) (hn : s ≠ t)
      (Z : Small Tag) (L : Small Pt) : (q' Z L).active s := by
    rcases hs with e|⟨r,hr,rfl⟩
    · exact Or.inl e
    · exact Or.inr ⟨r,Finset.mem_erase.mpr
        ⟨fun e => hn (congrArg (fun p : Tag => (p : Stage)) e),hr⟩,rfl⟩
  have old {s : Stage} {Z : Small Tag} {L : Small Pt} (hs : (q' Z L).active s) :
      q.active s ∧ s ≠ t := by
    rcases hs with e|⟨r,hr,rfl⟩
    · exact ⟨Or.inl e,e ▸ (ho _ ht).ne'⟩
    · obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hr
      exact ⟨Or.inr ⟨r,hr,rfl⟩,fun e => hn (WithTop.coe_eq_coe.mp e)⟩
  refine ⟨g,?_,?_⟩
  · intro s hs Z L Y K hz hl
    by_cases e : s = (t : Stage)
    · subst s
      simp only [g,ite_true,hz t le_rfl]
    · have lt := older hs e
      simp only [g,ite_eq_right e,hz t lt.le,hl t lt]
      exact hf _ _ s (active hs e _ _) Z L Y K hz hl
  intro Z L
  obtain ⟨hz,a,⟨ham,hsub,hneed⟩,howner,hcover,hdem⟩ := hpass (Z t) (L t) Z L
  refine ⟨?_,a,ham,?_,?_,?_⟩
  · intro s hs
    by_cases e : s = (t : Stage)
    · subst s
      simpa only [g,ite_true] using ha (Z t)
    · simpa only [g,ite_eq_right e] using hz s (active hs e _ _)
  · simpa only [g,ite_eq_right (ho _ ht).ne',q',restrictQuery] using howner
  · intro p hp
    rcases hcover p hp with hp'|⟨s,hs,he⟩
    · rcases Finset.mem_union.mp hp' with hq|hq
      · exact Or.inl hq
      · exact Or.inr ⟨t,ht',by simpa only [g,ite_true] using hq⟩
    · exact Or.inr ⟨s,(old hs).1,by simpa only [g,ite_eq_right (old hs).2] using he⟩
  · intro r hr
    by_cases e : r = t
    · subst r
      exact ⟨hsub,by simpa only [g,ite_true] using hneed⟩
    have ne : (r : Stage) ≠ t := fun he => e (WithTop.coe_eq_coe.mp he)
    simpa only [g,ite_eq_right ne,q',restrictQuery] using
      hdem r (Finset.mem_erase.mpr ⟨e,hr⟩)

/-! Countable closure of the parameters

A query about a given finite list can be tested using one countable
obstruction. We close the ground set under such obstructions. Later
sets also include the points promised at earlier stages.
-/

abbrev Atom := Tag ⊕ Pt
abbrev Pool := Set Atom

def tags (M : Pool) : Set Tag := Sum.inl ⁻¹' M
def points (M : Pool) : Set Pt := Sum.inr ⁻¹' M

def stages (M : Pool) : Set Stage :=
  insert ⊤ ((fun t : Tag => (t : Stage)) '' tags M)

lemma tagCount {M : Pool} (h : M.Countable) : (tags M).Countable :=
  h.preimage Sum.inl_injective

lemma pointCount {M : Pool} (h : M.Countable) : (points M).Countable :=
  h.preimage Sum.inr_injective

lemma stageCount {M : Pool} (h : M.Countable) : (stages M).Countable :=
  ((tagCount h).image _).insert _

lemma stageKey {M : Pool} {t : Tag} : (t : Stage) ∈ stages M ↔ t ∈ tags M := by
  simp [stages]

lemma stageMono {M N : Pool} (h : M ⊆ N) : stages M ⊆ stages N := by
  exact insert_subset_insert (image_mono (preimage_mono h))

def inside (M : Pool) (q : Query) : Prop :=
  q.job ∈ stages M ∧ (∀ t ∈ q.roots, t ∈ tags M) ∧
    (∀ t ∈ q.fixed, t ∈ tags M) ∧ Tag.mk q.allowed ∈ tags M

def supplied (M : Pool) (g : Gift) : Prop :=
  (∀ t ∈ g.tags, t ∈ tags M) ∧ (∀ p ∈ g.points, p ∈ points M)

lemma finiteOptions {α : Type} {M : Set α} (h : M.Countable) :
    {F : Finset α | ∀ a ∈ F, a ∈ M}.Countable := by
  refine ((countable_ofPred_finite_subset h).preimage
    (f := fun F : Finset α => (F : Set α)) Finset.coe_injective).mono ?_
  exact fun F hF => ⟨F.finite_toSet,fun _ h => hF _ h⟩

lemma insideCount {M : Pool} (h : M.Countable) : {q | inside M q}.Countable := by
  let f (q : Query) := (q.job,q.n,q.roots,q.fixed,Tag.mk q.allowed)
  have hi : Injective f := by
    rintro ⟨j,n,r,a,p⟩ ⟨j',n',r',a',p'⟩ he
    simp only [f,Prod.mk.injEq,Tag.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl
  have hT := tagCount h
  refine (((stageCount h).prod ((countable_univ : (univ : Set ℕ).Countable).prod
    ((finiteOptions hT).prod ((finiteOptions hT).prod hT)))).preimage hi).mono ?_
  exact fun _ hq => ⟨hq.1,mem_univ _,hq.2⟩

lemma suppliedCount {M : Pool} (h : M.Countable) : {g | supplied M g}.Countable := by
  let f (g : Gift) := (g.tags,g.points)
  have hi : Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa [f] using e
  exact (((finiteOptions (tagCount h)).prod
    (finiteOptions (pointCount h))).preimage hi)

def initialSet (j : Stage) (n : ℕ) (c : ℕ × ℕ) (H S : Finset Tag) : Set ℝ :=
  {a | w.color a = c ∧ H ⊆ (w.cmd j n a).keys ∧
    ∀ p ∈ H, (a ∈ p.val ↔ p ∈ S)}

instance smallInhabited {α : Type} : Inhabited (Small α) := ⟨⟨∅,countable_empty⟩⟩

def challenge {α : Type} (p : Small α → Prop) : Small α :=
  if h : ∃ z, ¬ p z then h.choose else default

lemma challenge_suffices {α : Type} (p : Small α → Prop) (h : p (challenge p)) :
    ∀ z, p z := by
  by_contra! hn
  unfold challenge at h
  rw [dite_eq_left hn] at h
  exact hn.choose_spec h

def advance (q : Query) (t : Tag) (A : Gift) (L : Small Pt) :=
  Wins w (restrictQuery w q t A L)

abbrev Ticket := Query × Tag × Gift × (ℕ × ℕ)

def permitted (M : Pool) (r : Ticket) : Prop :=
  inside M r.1 ∧ r.2.1 ∈ tags M ∧ supplied M r.2.2.1

def output (r : Ticket) : Pool :=
  let q := r.1
  let t := r.2.1
  let G := r.2.2.1
  let c := r.2.2.2
  let L := challenge (advance w q t G)
  {Sum.inl ⟨initialSet w q.job q.n c q.roots q.fixed⟩,
   Sum.inl ⟨(restrictQuery w q t G L).allowed⟩} ∪
    Sum.inl '' (challenge (terminalMove w q)).val ∪
    Sum.inl '' (challenge (firstMove w q t)).val ∪ Sum.inr '' L.val

def ClosedPool (M : Pool) : Prop :=
  ∀ r : Ticket, permitted M r → output w r ⊆ M

def enrich (M : Pool) : Pool :=
  M ∪ ⋃ r ∈ {r | permitted M r}, output w r

lemma enrichCount {M : Pool} (h : M.Countable) : (enrich w M).Countable := by
  have ht : {r | permitted M r}.Countable :=
    by
      have hd := (insideCount h).prod ((tagCount h).prod ((suppliedCount h).prod
        (countable_univ : (univ : Set (ℕ × ℕ)).Countable)))
      apply Set.Countable.mono _ hd
      exact fun r hr => ⟨hr.1,hr.2.1,hr.2.2,mem_univ _⟩
  refine h.union (ht.biUnion fun r _ => ?_)
  exact ((((countable_singleton _).insert _).union
    ((challenge (terminalMove w r.1)).property.image _)).union
      ((challenge (firstMove w r.1 r.2.1)).property.image _)).union
        ((challenge (advance w r.1 r.2.1 r.2.2.1)).property.image _)

lemma permitMono {M N : Pool} {r : Ticket} (h : M ⊆ N) (hr : permitted M r) :
    permitted N r :=
  ⟨⟨stageMono h hr.1.1,fun _ he => h (hr.1.2.1 _ he),
      fun _ he => h (hr.1.2.2.1 _ he),h hr.1.2.2.2⟩,
    h hr.2.1,fun _ he => h (hr.2.2.1 _ he),fun _ he => h (hr.2.2.2 _ he)⟩

lemma enrichMono : Monotone (enrich w) := by
  intro M N h
  rintro x (hx|hx)
  · exact Or.inl (h hx)
  obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp hx
  exact Or.inr (mem_iUnion₂.mpr ⟨r,permitMono h hr,hx⟩)

def hull (M : Pool) := ⋃ n : ℕ, (enrich w)^[n] M

lemma subHull (M : Pool) : M ⊆ hull w M :=
  fun _ h => mem_iUnion.mpr ⟨0,h⟩

lemma monoHull : Monotone (hull w) :=
  fun _ _ h => iUnion_mono fun n => ((enrichMono w).iterate n) h

lemma countHull {M : Pool} (h : M.Countable) : (hull w M).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact enrichCount w ih

lemma closedHull (M : Pool) : ClosedPool w (hull w M) := by
  let L (n : ℕ) := (enrich w)^[n] M
  have hL : Monotone L := monotone_nat_of_le_succ fun n => by
    unfold L
    rw [iterate_succ_apply']
    exact subset_union_left
  intro r hr
  have hf : ∃ S : Pool, S.Finite ∧ S ⊆ hull w M ∧ permitted S r := by
    let q := r.1
    let A := r.2.2.1
    obtain ⟨U,hu,hs,hj⟩ : ∃ U : Pool, U.Finite ∧ U ⊆ hull w M ∧ q.job ∈ stages U := by
      rcases hr.1.1 with hj|⟨t,ht,hj⟩
      · exact ⟨∅,finite_empty,empty_subset _,Or.inl hj⟩
      · exact ⟨{Sum.inl t},finite_singleton _,singleton_subset_iff.mpr ht,
          Or.inr ⟨t,mem_singleton _,hj⟩⟩
    let V := ({Tag.mk q.allowed,r.2.1} : Set Tag) ∪ ↑q.roots ∪ ↑q.fixed ∪ ↑A.tags
    let S := U ∪ Sum.inl '' V ∪ Sum.inr '' (A.points : Set Pt)
    have hv : V.Finite := (((finite_singleton _).insert _).union q.roots.finite_toSet
      |>.union q.fixed.finite_toSet).union A.tags.finite_toSet
    refine ⟨S,(hu.union (hv.image _)).union (A.points.finite_toSet.image _),?_,?_⟩
    · rintro _ ((h|⟨t,ht,rfl⟩)|⟨p,hp,rfl⟩)
      · exact hs h
      · rcases ht with ((((e|e)|h)|h)|h)
        · exact e ▸ hr.1.2.2.2
        · have he : t = r.2.1 := e
          exact he.symm ▸ hr.2.1
        · exact hr.1.2.1 t h
        · exact hr.1.2.2.1 t h
        · exact hr.2.2.1 t h
      · exact hr.2.2.2 p hp
    · have ui : U ⊆ S := fun _ h => Or.inl (Or.inl h)
      have vi : V ⊆ tags S :=
        fun t h => Or.inl (Or.inr (mem_image_of_mem Sum.inl h))
      exact ⟨⟨stageMono ui hj,fun _ h => vi (Or.inl (Or.inl (Or.inr h))),
        fun _ h => vi (Or.inl (Or.inr h)),vi (by simp [V,q])⟩,vi (by simp [V]),
        fun _ h => vi (Or.inr h),fun _ h => Or.inr (mem_image_of_mem Sum.inr h)⟩
  obtain ⟨S,hS,hs,hp⟩ := hf
  obtain ⟨I,hI,hi⟩ := finite_subset_iUnion hS (show S ⊆ ⋃ n, L n from hs)
  obtain ⟨N,hN⟩ := hI.bddAbove
  have hsub : S ⊆ L N := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hi hx)
    exact hL (hN hj) hx
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨N+1,?_⟩
  rw [iterate_succ_apply']
  exact Or.inr (mem_iUnion₂.mpr ⟨r,permitMono hsub hp,hx⟩)

lemma ClosedPool.terminal {M : Pool} (h : ClosedPool w M)
    {q : Query} (hq : inside M q) :
    (challenge (terminalMove w q)).val ⊆ tags M := by
  let r : Ticket := (q,⟨q.allowed⟩,quiet,(0,0))
  have hr : permitted M r := ⟨hq,hq.2.2.2,by simp [r,quiet,supplied]⟩
  exact fun _ hx => h r hr (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hx))))

lemma ClosedPool.first {M : Pool} (h : ClosedPool w M)
    {q : Query} (hq : inside M q) {t : Tag} (ht : t ∈ tags M) :
    (challenge (firstMove w q t)).val ⊆ tags M := by
  let r : Ticket := (q,t,quiet,(0,0))
  have hr : permitted M r := ⟨hq,ht,by simp [r,quiet,supplied]⟩
  exact fun _ hx => h r hr (Or.inl (Or.inr (mem_image_of_mem _ hx)))

lemma ClosedPool.move {M : Pool} (hc : ClosedPool w M)
    {q : Query} (hq : inside M q) {t : Tag} (ht : t ∈ tags M)
    {A : Gift} (ha : supplied M A) :
    (challenge (advance w q t A)).val ⊆ points M ∧
    inside M (restrictQuery w q t A (challenge (advance w q t A))) := by
  let r : Ticket := (q,t,A,(0,0))
  have hr : permitted M r := ⟨hq,ht,ha⟩
  refine ⟨fun _ hx => hc r hr (Or.inr (mem_image_of_mem _ hx)),hq.1,?_,?_,?_⟩
  · exact fun s hs => hq.2.1 _ (Finset.mem_erase.mp hs).2
  · exact fun s hs => (Finset.mem_union.mp hs).elim (hq.2.2.1 s) (ha.1 s)
  · exact hc r hr (Or.inl (Or.inl (Or.inl (Or.inr (mem_singleton _)))))

/-- Increasing countable pools.  The pool at a tag may be much larger
than the ground pool, allowing all earlier promises to be kept. -/
structure Tower (w : Work) (M : Pool) where
  atTag : Tag → Pool
  mono : Monotone atTag
  base : ∀ t, M ⊆ atTag t
  small : ∀ t, (atTag t).Countable
  closed : ∀ t, ClosedPool w (atTag t)

variable {M : Pool}

lemma inside_mono {N : Pool} (h : M ⊆ N) {q : Query} (hq : inside M q) :
    inside N q :=
  ⟨stageMono h hq.1,fun _ hs => h (hq.2.1 _ hs),
    fun _ hs => h (hq.2.2.1 _ hs),h hq.2.2.2⟩

/-- If a column realizes the successive pools, the query determined by
its own signs admits a strategy. At each step only finitely many new
tests and requests of that column have to be protected. -/
lemma reflectWins (T : Tower w M) (b : ℝ) (N : Pool) (q : Query)
    (hc : ClosedPool w N) (hq : inside N q) (ho : q.ordered)
    (hb : b ∈ q.allowed)
    (hp : ∀ p ∈ (w.cmd q.job q.n b).keys, p ∈ tags N → p ∈ q.fixed)
    (he : ∀ t ∈ q.roots, N ⊆ T.atTag t ∧ w.R t (upper q.n b) = points (T.atTag t)) :
    Wins w q := by
  induction q using WellFounded.induction
      (measure (fun q : Query => q.roots.card)).wf generalizing N with
  | h q ih =>
    by_cases h : q.roots.Nonempty
    · let t := q.roots.min' h
      have ht : t ∈ q.roots := q.roots.min'_mem h
      have hm : ∀ r ∈ q.roots, t ≤ r := fun _ h => Finset.min'_le _ _ h
      have htN := hq.2.1 t ht
      obtain ⟨sub,eq⟩ := he t ht
      refine firstWins w q ho t ht hm (challenge_suffices _ ?_)
      let E := (w.cmd q.job q.n b).keys.filter
        (fun p => p ∈ tags (T.atTag t) ∧ p ∉ q.fixed)
      let G : Gift := ⟨E,w.demand q.job q.n b t⟩
      have hs : supplied (T.atTag t) G := by
        refine ⟨fun _ hz => (Finset.mem_filter.mp hz).2.1,?_⟩
        intro j hj
        rw [← eq]
        exact (Finset.mem_filter.mp hj).2.1
      refine ⟨G,?_,?_⟩
      · intro p hE hz
        obtain ⟨hkey,_,hne⟩ := Finset.mem_filter.mp hE
        exact hne (hp p hkey (ClosedPool.first w hc hq htN hz))
      apply challenge_suffices (advance w q t G)
      let L := challenge (advance w q t G)
      obtain ⟨hsL,hsq⟩ := ClosedPool.move w (T.closed t) (inside_mono sub hq)
        (show t ∈ tags (T.atTag t) from sub htN) hs
      let q' := restrictQuery w q t G L
      have lt : q'.roots.card < q.roots.card := Finset.card_erase_lt_of_mem ht
      refine ih q' lt (T.atTag t) (T.closed t) hsq ?_ ?_ ?_ ?_
      · exact fun s hz => ho _ (Finset.mem_erase.mp hz).2
      · exact ⟨hb,hsL.trans eq.ge,fun _ h => h⟩
      · intro p hk hp'
        by_cases hm : p ∈ q.fixed
        · exact Finset.mem_union.mpr (Or.inl hm)
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hk,hp',hm⟩))
      · intro s hz
        have hsr := (Finset.mem_erase.mp hz).2
        exact ⟨T.mono (hm s hsr),(he s hsr).2⟩
    · refine terminalWins w q (Finset.not_nonempty_iff_eq_empty.mp h)
        (challenge_suffices _ ?_)
      exact ⟨b,hb,fun p hkey hz => hp p hkey (ClosedPool.terminal w hc hq hz)⟩

def rootQuery (j : Stage) (n : ℕ) (c : ℕ × ℕ) (H S : Finset Tag) : Query :=
  ⟨j,n,H,initialSet w j n c H S,H⟩

lemma rootInside (hc : ClosedPool w M) (he : Tag.mk ∅ ∈ tags M)
    {j : Stage} (hj : j ∈ stages M) (n : ℕ) (c : ℕ × ℕ)
    {H S : Finset Tag} (hH : ∀ t ∈ H, t ∈ tags M) (hS : ∀ t ∈ S, t ∈ tags M) :
    inside M (rootQuery w j n c H S) := by
  let r : Ticket := (⟨j,n,H,∅,S⟩,⟨∅⟩,quiet,c)
  have hr : permitted M r :=
    ⟨⟨hj,hH,hS,he⟩,he,by simp [r,quiet,supplied]⟩
  exact ⟨hj,hH,hH,hc r hr (Or.inl (Or.inl (Or.inl (Or.inl rfl))))⟩

/-! Simultaneous choice of representatives

Run the countable set of winning strategies in lexicographic order
of stage and query number. Tests are reserved one query at a time.
The set of points revealed at a stage is shared by every later move.
-/

abbrev Clock := Lex (Stage × ℕ)

lemma feedback {β : Type} (stamp : β → Clock)
    (F : (β → Gift) → β → Gift)
    (hf : ∀ p a b, (∀ r, stamp r < stamp p → a r = b r) → F a p = F b p) :
    ∃ a, ∀ p, a p = F a p := by
  let r (x y : β) := stamp x < stamp y
  have hw : WellFounded r := InvImage.wf stamp wellFounded_lt
  let step (p : β) (rec : ∀ x, r x p → Gift) :=
    F (fun x => if h : r x p then rec x h else quiet) p
  let a := hw.fix (C := fun _ => Gift) step
  refine ⟨a,fun p => ?_⟩
  have he : a p = step p (fun x _ => a x) := hw.fix_eq step p
  rw [he]
  exact hf p _ _ (fun x h => dite_eq_left (show r x p from h))

section Schedule

variable {ι : Type} [Countable ι]

abbrev Entry (ι : Type) := Stage × ι
abbrev Record (ι : Type) := Entry ι → Gift

def stamp (code : ι ↪ ℕ) (e : Entry ι) : Clock := toLex (e.1,code e.2)

omit [Countable ι] in
lemma stamp_inj (code : ι ↪ ℕ) : Injective (stamp code) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have e : (s,code i) = (t,code j) := congrArg ofLex h
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  exact Prod.ext e₁ (code.injective e₂)

def bank (M : Pool) (a : Record ι) (t : Tag) : Pool :=
  M ∪ ⋃ e ∈ {e : Entry ι | e.1 ∈ stages M ∧ e.1 ≤ (t : Stage)},
    (Sum.inl '' (↑(a e).tags : Set Tag) ∪ Sum.inr '' (↑(a e).points : Set Pt))

def avoidAt (M : Pool) (a : Record ι) (code : ι ↪ ℕ) (n : Clock) : Set Tag :=
  tags M ∪ ⋃ e ∈ {e : Entry ι | e.1 ∈ stages M ∧ stamp code e < n},
    (↑(a e).tags : Set Tag)

lemma entryCount (hM : M.Countable) (p : Entry ι → Prop) :
    {e : Entry ι | e.1 ∈ stages M ∧ p e}.Countable := by
  apply Set.Countable.mono _ ((stageCount hM).prod (countable_univ : (univ : Set ι).Countable))
  exact fun e he => ⟨he.1,mem_univ _⟩

lemma bankCount (hM : M.Countable) (a : Record ι) (t : Tag) :
    (bank M a t).Countable :=
  hM.union ((entryCount hM _).biUnion fun e _ =>
    ((a e).tags.countable_toSet.image _).union ((a e).points.countable_toSet.image _))

lemma avoidCount (hM : M.Countable) (a : Record ι) (code : ι ↪ ℕ) (n : Clock) :
    (avoidAt M a code n).Countable :=
  (tagCount hM).union ((entryCount hM _).biUnion fun e _ => (a e).tags.countable_toSet)

def scheduleTower (hM : M.Countable) (a : Record ι) : Tower w M where
  atTag t := hull w (bank M a t)
  mono := by
    intro s t h
    apply monoHull
    rintro p (hp|hp)
    · exact Or.inl hp
    obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
    exact Or.inr (mem_iUnion₂.mpr ⟨e,⟨he.1,he.2.trans (WithTop.coe_le_coe.mpr h)⟩,hp⟩)
  base t := fun _ h => subHull _ _ (Or.inl h)
  small t := countHull _ (bankCount hM _ _)
  closed _ := closedHull _ _

def threats (hM : M.Countable) (a : Record ι) (code : ι ↪ ℕ) (i : ι) : Threat :=
  fun s => ⟨_,avoidCount hM a code (stamp code (s,i))⟩

def limits (hM : M.Countable) (a : Record ι) : Limit :=
  fun t => ⟨_,pointCount ((scheduleTower w hM a).small t)⟩

lemma sync (hM : M.Countable) (code : ι ↪ ℕ) (q : ι → Query) (f : ι → Strategy)
    (hc : ∀ i, Causal (q i) (f i)) :
    ∃ a : Record ι, ∀ i s, (q i).active s →
      a (s,i) = f i (threats hM a code i) (limits w hM a) s := by
  let F (a : Record ι) (e : Entry ι) :=
    if (q e.2).active e.1 then
      f e.2 (threats hM a code e.2) (limits w hM a) e.1 else quiet
  have causal (p : Entry ι) (a b : Record ι)
      (he : ∀ r, stamp code r < stamp code p → a r = b r) : F a p = F b p := by
    unfold F
    split
    · next hs =>
      apply hc p.2 p.1 hs
      · intro s h
        apply Subtype.ext
        unfold threats
        dsimp only
        unfold avoidAt
        congr 1
        apply iUnion_congr
        intro e
        apply iUnion_congr
        intro hm
        have le : stamp code (s,p.2) ≤ stamp code p :=
          Prod.Lex.toLex_le_toLex.mpr (h.lt_or_eq.imp_right fun h' => ⟨h',le_rfl⟩)
        rw [he _ (hm.2.trans_le le)]
      · intro t h
        have hb : bank M a t = bank M b t := by
          unfold bank
          congr 1
          apply iUnion_congr
          intro e
          apply iUnion_congr
          intro hm
          have lt : stamp code e < stamp code p :=
            Prod.Lex.lt_iff.mpr (Or.inl (hm.2.trans_lt h))
          rw [he _ lt]
        apply Subtype.ext
        change points (hull w (bank M a t)) = points (hull w (bank M b t))
        rw [hb]
    · rfl
  obtain ⟨a,ha⟩ := feedback (stamp code) F causal
  refine ⟨a,fun i s hs => ?_⟩
  exact (ha (s,i)).trans (ite_eq_left hs)

def extras (q : Query) (a : ℝ) : Set Tag :=
  {p | p ∈ (w.cmd q.job q.n a).keys ∧ p ∉ q.fixed}

def represented (T : Tower w M) (q : Query) (a : ℝ) : Prop :=
  a ∈ q.allowed ∧
    (∀ t : Tag, q.job = t → upper q.n a ∈ points (T.atTag t)) ∧
    (∀ t ∈ q.roots, points (T.atTag t) ⊆ w.R t (upper q.n a) ∧
      ∀ p ∈ w.demand q.job q.n a t, p ∈ points (T.atTag t)) ∧
    ∀ s ∈ extras w q a, s ∉ tags M

lemma actMem {q : Query} (hq : inside M q) {s : Stage} (hs : q.active s) :
    s ∈ stages M := by
  rcases hs with rfl|⟨t,ht,rfl⟩
  · exact hq.1
  · exact stageKey.mpr (hq.2.1 t ht)

lemma paid (hM : M.Countable) (a : Record ι) (i : ι) (t : Tag) (ht : t ∈ tags M) :
    ∀ p ∈ (a (↑t,i)).points, p ∈ points ((scheduleTower w hM a).atTag t) := by
  intro p hp
  exact subHull w _ (Or.inr (mem_iUnion₂.mpr
    ⟨(↑t,i),⟨stageKey.mpr ht,le_rfl⟩,Or.inr (mem_image_of_mem _ hp)⟩))

lemma chooseReps (hM : M.Countable) (q : ι → Query)
    (hi : ∀ i, inside M (q i)) (hw : ∀ i, Wins w (q i)) :
    ∃ T : Tower w M, ∃ p : ι → ℝ, (∀ i, represented w T (q i) (p i)) ∧
      ∀ i j s, s ∈ extras w (q i) (p i) → s ∈ extras w (q j) (p j) → i = j := by
  obtain ⟨num,hinj⟩ := Countable.exists_injective_nat ι
  let code : ι ↪ ℕ := ⟨num,hinj⟩
  unfold Wins at hw
  choose f hf ht using hw
  obtain ⟨a,ha⟩ := sync w hM code q f hf
  let T := scheduleTower w hM a
  let A (i : ι) := f i (threats hM a code i) (limits w hM a)
  have win (i : ι) : ∃ p, success w (q i) (limits w hM a) (A i) p :=
    (ht i _ _).2
  choose p hp using win
  have reserved (i : ι) (s : Tag) (hs : s ∈ extras w (q i) (p i)) :
      ∃ r, r ∈ stages M ∧ s ∈ (a (r,i)).tags ∧ s ∉ avoidAt M a code (stamp code (r,i)) := by
    obtain ⟨r,hr,hk⟩ := ((hp i).2.2.1 s hs.1).resolve_left hs.2
    refine ⟨r,actMem (hi i) hr,?_,(ht i _ _).1 r hr s hk⟩
    rw [ha _ _ hr]
    exact hk
  have cmp (i j : ι) (s : Tag) (hs : s ∈ extras w (q i) (p i))
      (hs' : s ∈ extras w (q j) (p j)) : i = j := by
    obtain ⟨r,hr,hk,hz⟩ := reserved i s hs
    obtain ⟨t,ht,hl,hy⟩ := reserved j s hs'
    rcases lt_trichotomy (stamp code (r,i)) (stamp code (t,j)) with h|h|h
    · exact (hy (Or.inr (mem_iUnion₂.mpr ⟨(r,i),⟨hr,h⟩,hk⟩))).elim
    · exact congrArg Prod.snd (stamp_inj code h)
    · exact (hz (Or.inr (mem_iUnion₂.mpr ⟨(t,j),⟨ht,h⟩,hl⟩))).elim
  refine ⟨T,p,?_,cmp⟩
  intro i
  refine ⟨(hp i).1,?_,?_,?_⟩
  · intro t he
    have hs : (t : Stage) ∈ stages M := he ▸ (hi i).1
    have h0 : (q i).active t := Or.inl he.symm
    apply paid w hM a i t (stageKey.mp hs)
    rw [ha _ _ h0]
    have hb := (hp i).2.1
    rw [he] at hb
    exact hb
  · intro t ht
    have h0 : (q i).active t := Or.inr ⟨t,ht,rfl⟩
    obtain ⟨hs,hb⟩ := (hp i).2.2.2 t ht
    refine ⟨hs,fun r hr => ?_⟩
    apply paid w hM a i t ((hi i).2.1 t ht)
    rw [ha _ _ h0]
    exact hb hr
  · intro s hs hm
    obtain ⟨r,_,_,hn⟩ := reserved i s hs
    exact hn (Or.inl hm)

end Schedule

abbrev Actor (w : Work) (M : Pool) :=
  {q : Query // inside M q ∧ Wins w q ∧ q.fixed = q.roots}

lemma actorCount (hM : M.Countable) : Countable (Actor w M) := by
  exact ((insideCount hM).mono (fun _ h => h.1) :
    {q | inside M q ∧ Wins w q ∧ q.fixed = q.roots}.Countable).to_subtype

/-- Instructions paid for by a representative on each of its extra tests. -/
def special (q : Query) (a : ℝ) (t : Tag) : Setting :=
  (some (a ∈ t.val),⟨_,w.toData.countable t (upper q.n a)⟩)

lemma getColumn (hM : M.Countable) (T : Tower w M) (p : Actor w M → ℝ)
    (hr : ∀ i, represented w T i.val (p i))
    (hu : ∀ i j t, t ∈ extras w i.val (p i) → t ∈ extras w j.val (p j) → i = j) :
    ∃ b : ℝ, (∀ t ∈ tags M, (w.u b t).1 = none ∧ (w.u b t).2.val = points (T.atTag t)) ∧
      (∀ i, b ∉ (w.cmd i.val.job i.val.n (p i)).avoid) ∧
      ∀ i t, t ∈ extras w i.val (p i) → w.u b t = special w i.val (p i) t := by
  have := actorCount w hM
  let B (t : Tag) : Setting := (none,⟨_,pointCount (T.small t)⟩)
  let ex (t : Tag) := ∃ i, t ∈ extras w i.val (p i)
  let config (t : Tag) : Setting :=
    if h : ex t then special w h.choose.val (p h.choose) t else B t
  let S := tags M ∪ ⋃ i, extras w i.val (p i)
  let Z := ⋃ i, (↑(w.cmd i.val.job i.val.n (p i)).avoid : Set ℝ)
  have hs : S.Countable := (tagCount hM).union (countable_iUnion fun i =>
    (w.cmd i.val.job i.val.n (p i)).keys.countable_toSet.mono fun _ h => h.1)
  have hz : Z.Countable := countable_iUnion fun i => Finset.countable_toSet _
  obtain ⟨b,hb,hc⟩ := w.good S hs config Z hz
  refine ⟨b,?_,fun i he => hb (mem_iUnion.mpr ⟨i,he⟩),?_⟩
  · intro t ht
    have hn : ¬ ex t := fun ⟨i,h⟩ => (hr i).2.2.2 t h ht
    rw [hc t (Or.inl ht),show config t = B t from dite_eq_right hn]
    exact ⟨rfl,rfl⟩
  · intro i t ht
    have h : ex t := ⟨i,ht⟩
    rw [hc t (Or.inr (mem_iUnion.mpr ⟨i,ht⟩))]
    unfold config
    rw [dite_eq_left h]
    rw [hu _ _ _ h.choose_spec ht]

/-- A saturated command can be checked one test at a time.
For a new test the exact upper owner set has been proposed.
Its preferred owner still has a route, by the earlier tests. -/
lemma honor (j : Stage) (n : ℕ) (a b : ℝ)
    (hb : b ∉ (w.cmd j n a).avoid)
    (hs : ∀ t ∈ (w.cmd j n a).keys,
      ((w.u b t).1.getD (b ∈ t.val) ↔ a ∈ t.val) ∧
        ((w.u b t).2.val = w.R t (upper n a) ∨
          (w.R t (b,n) ⊆ w.R t (upper n a) ∧
            ∀ p ∈ w.demand j n a t, p ∈ w.R t (b,n)))) :
    Next w.u w.R (w.start j (upper n a)) (upper n a) (b,n) := by
  let g := w.cmd j n a
  let x := upper n a
  let y : Pt := (b,n)
  let ok (t : Tag) :=
    w.R t y ⊆ w.R t x ∧ ∀ p ∈ w.demand j n a t, p ∈ w.R t y
  have pass (f : Cmd) (hf : contained f g) (ha : ∀ t ∈ f.keys, ok t) :
      Next w.u w.R f x y := by
    refine ⟨rfl,fun h => hb (hf.2.2 h),fun t ht => ⟨(hs t (hf.1 ht)).1,(ha t ht).1,?_⟩⟩
    intro p hp hq
    apply (ha t ht).2 p
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(t,p),hf.2.1 hq,rfl⟩,hp,hf.2.1 hq⟩
  have all (t : Tag) (ht : t ∈ g.keys) : ok t := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      rcases (hs t ht).2 with he|ho
      · have hn : Next w.u w.R (w.toData.prep t x) x y := by
          have hsub := (w.cmdSpec j n a).2.1 t ht
          refine pass _ hsub (fun r hr => ih r ?_ (hsub.1 hr))
          exact w.early t _ _ _ hr
        have eq : w.R t y = w.R t x := w.toData.keep he hn
        exact ⟨eq.le,fun p hp => eq.symm ▸ (Finset.mem_filter.mp hp).2.1⟩
      · exact ho
  have hsub := (w.cmdSpec j n a).1
  exact pass _ hsub (fun t ht => all t (hsub.1 ht))

structure Scenario (w : Work) (M : Pool) where
  T : Tower w M
  closed : ClosedPool w M
  seed : Tag.mk ∅ ∈ tags M
  r : Actor w M → ℝ
  paidRep : ∀ i, represented w T i.val (r i)
  b : ℝ
  copies : ∀ t ∈ tags M, (w.u b t).1 = none ∧ (w.u b t).2.val = points (T.atTag t)
  avoids : ∀ i, b ∉ (w.cmd i.val.job i.val.n (r i)).avoid
  forces : ∀ i t, t ∈ extras w i.val (r i) → w.u b t = special w i.val (r i) t

lemma runJob (D : Scenario w M) (j : Stage) (hj : j ∈ stages M)
    (n : ℕ) (prev : ∀ t ∈ tags M, (t : Stage) < j →
      w.R t (upper n D.b) = points (D.T.atTag t) ∧
      w.R t (D.b,n) = points (D.T.atTag t)) :
    ∃ a, w.color a = w.color D.b ∧
      Next w.u w.R (w.start j (upper n a)) (upper n a) (D.b,n) ∧
      ∀ t : Tag, j = t → upper n a ∈ points (D.T.atTag t) := by
  let g := w.cmd j n D.b
  let H := g.keys.filter fun t => t ∈ tags M
  let S := H.filter fun t => D.b ∈ t.val
  have hH (t : Tag) (ht : t ∈ H) : t ∈ tags M := (Finset.mem_filter.mp ht).2
  have beforeH (t : Tag) (ht : t ∈ H) : (t : Stage) < j :=
    (w.cmdSpec j n D.b).2.2 t (Finset.mem_filter.mp ht).1
  let q := rootQuery w j n (w.color D.b) H S
  have hq : inside M q := rootInside w D.closed D.seed hj _ _ hH
    (fun t h => hH t (Finset.mem_filter.mp h).1)
  have ready : D.b ∈ q.allowed := by
    refine ⟨rfl,Finset.filter_subset _ _,fun t ht => ?_⟩
    exact ⟨fun h => Finset.mem_filter.mpr ⟨ht,h⟩,fun h => (Finset.mem_filter.mp h).2⟩
  have win : Wins w q :=
    reflectWins w D.T D.b M q D.closed hq beforeH ready
      (fun _ hk hm => Finset.mem_filter.mpr ⟨hk,hm⟩)
      (fun t ht => ⟨D.T.base _,(prev t (hH t ht) (beforeH t ht)).1⟩)
  let i : Actor w M := ⟨q,hq,win,rfl⟩
  let a := D.r i
  obtain ⟨ha,hr,hw,_⟩ := D.paidRep i
  have hsign : ∀ t ∈ H, a ∈ t.val ↔ t ∈ S := ha.2.2
  refine ⟨a,ha.1,honor w j n a D.b (D.avoids i) ?_,hr⟩
  intro t ht
  by_cases h : t ∈ H
  · obtain ⟨hc,_⟩ := D.copies t (hH t h)
    have eq := (prev t (hH t h) (beforeH t h)).2
    obtain ⟨hsub,hd⟩ := hw t h
    refine ⟨?_,Or.inr ⟨eq.le.trans hsub,fun p hp => eq.ge (hd p hp)⟩⟩
    rw [hc]
    exact ready.2.2 t h |>.trans (hsign t h).symm
  · have he : t ∈ extras w i.val (D.r i) := ⟨ht,h⟩
    rw [D.forces i t he]
    exact ⟨Iff.rfl,Or.inl rfl⟩

lemma realized (D : Scenario w M) (t : Tag) (ht : t ∈ tags M) (n : ℕ) :
    w.R t (D.b,n) = points (D.T.atTag t) := by
  induction t using WellFoundedLT.induction generalizing n with
  | ind t ih =>
    obtain ⟨a,_,hn,ha⟩ := runJob w D t (stageKey.mpr ht) n
      (fun s hs h =>
        ⟨ih s (WithTop.coe_lt_coe.mp h) hs (n+1),ih s (WithTop.coe_lt_coe.mp h) hs n⟩)
    let y : Pt := (D.b,n)
    have he : proposal w.u t y = points (D.T.atTag t) := (D.copies _ ht).2
    have h : ∃ j ∈ proposal w.u t y, route w.u w.A w.R t j y := by
      rw [he]
      exact ⟨upper n a,ha t rfl,Relation.ReflTransGen.single hn⟩
    have eq : w.R t y = assign w.u w.A w.R t y := congrFun (w.eqn t) y
    exact eq.trans ((ite_eq_left h).trans he)

lemma solveWork :
    ∃ b, ∀ n, ∃ a, w.color a = w.color b ∧
      Pass w.u w.R (w.terminal a) (upper n a) (b,n) := by
  let M := hull w {Sum.inl ⟨∅⟩}
  have hM : M.Countable := countHull w (countable_singleton _)
  have hc : ClosedPool w M := closedHull _ _
  have seed : Tag.mk ∅ ∈ tags M := subHull w _ (mem_singleton _)
  have := actorCount w hM
  obtain ⟨T,r,hr,hu⟩ := chooseReps w hM (fun i : Actor w M => i.val)
    (fun i => i.2.1) (fun i => i.2.2.1)
  obtain ⟨b,hb,hd,hf⟩ := getColumn w hM T r hr hu
  let D : Scenario w M := ⟨T,hc,seed,r,hr,b,hb,hd,hf⟩
  refine ⟨b,fun n => ?_⟩
  obtain ⟨a,ha,hp,_⟩ := runJob w D ⊤ (Or.inl rfl) n
    (fun t ht _ => ⟨realized w D t ht (n+1),realized w D t ht n⟩)
  exact ⟨a,ha,hp.2⟩

lemma diagonalData (e : Data) : Diagonal e.u e.R := by
  intro c k g
  let w : Work := ⟨e,g,fun a => (c a,k a)⟩
  obtain ⟨b,hb⟩ := solveWork w
  obtain ⟨a,ha,hp⟩ := hb (k b)
  obtain ⟨hc,hk⟩ := Prod.mk.inj (show (c a,k a) = (c b,k b) from ha)
  refine ⟨a,b,hc,hk,?_⟩
  rw [hk]
  exact hp

lemma getData :
    ∃ (u : Codes) (R : Owners), (∀ t x, (R t x).Countable) ∧ Covering u R ∧ Diagonal u R := by
  obtain ⟨u,hu⟩ := universal_exists
  have hA : Earlier theBook := bookExists.choose_spec.choose_spec.choose_spec.1
  obtain ⟨R,hr⟩ := ownersExist u hA
  let d : Data := ⟨u,theBook,R,hA,hu,hr⟩
  refine ⟨u,R,d.countable,?_,diagonalData d⟩
  intro g
  obtain ⟨t,ht⟩ := bookExists.choose_spec.choose_spec.choose_spec.2 g
  have eq : theBook t = g := ht
  rw [← eq]
  exact ⟨t,d.witness t⟩

end

end ParaLayers

namespace DowkerTail

open Filter Topology

lemma badProduct {X : Type} [TopologicalSpace X] (h : X → ℕ)
    (ho : ∀ n : ℕ, IsOpen {x | h x < n})
    (hd : ∀ G : ℕ → Set X, (∀ n, IsOpen (G n)) →
      (∀ n x, n ≤ h x → x ∈ G n) → ∃ x, ∀ n, x ∈ G n) :
    ¬ NormalSpace (X × unitInterval) := by
  intro normal
  let a : ℕ → unitInterval := fun n =>
    ⟨1 / ((n : ℝ) + 1), by
      refine ⟨by positivity, ?_⟩
      exact (div_le_one (by positivity)).mpr (by simp)⟩
  have pos (n : ℕ) : 0 < a n := by
    change (0 : ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have anti : Antitone a := by
    intro n m le
    change 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have lim : Tendsto a atTop (𝓝 0) :=
    tendsto_subtype_rng.mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let A : Set (X × unitInterval) := {p | p.2 = 0}
  let O : Set (X × unitInterval) := ⋃ n, {x | h x < n} ×ˢ Set.Iio (a n)
  have closed : IsClosed A := isClosed_eq continuous_snd continuous_const
  have opened : IsOpen O := isOpen_iUnion fun n => (ho n).prod isOpen_Iio
  have sub : A ⊆ O := by
    intro p hp
    change p.2 = 0 at hp
    exact Set.mem_iUnion.mpr ⟨h p.1 + 1, Nat.lt_succ_self _, hp.trans_lt (pos _)⟩
  obtain ⟨U, hu, au, uo⟩ := normal_exists_closure_subset closed opened sub
  let G : ℕ → Set X := fun n => (fun x => (x, a n)) ⁻¹' (closure U)ᶜ
  have go (n : ℕ) : IsOpen (G n) :=
    isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  have tail (n : ℕ) (x : X) (hn : n ≤ h x) : x ∈ G n := by
    intro hx
    obtain ⟨m, hm, lt⟩ := Set.mem_iUnion.mp (uo hx)
    change h x < m at hm
    change a n < a m at lt
    exact lt.not_ge (anti (hn.trans hm.le))
  obtain ⟨x, hx⟩ := hd G go tail
  have conv : Tendsto (fun n => (x, a n)) atTop (𝓝 (x, 0)) :=
    tendsto_const_nhds.prodMk_nhds lim
  obtain ⟨n, hn⟩ := (conv.eventually (hu.eventually_mem (au (show (x, 0) ∈ A from rfl)))).exists
  exact hx n (subset_closure hn)

end DowkerTail

namespace ParaLayers

open Set Function

namespace Geometry

variable {u : Codes} {R : Owners}

def Receives (u : Codes) (R : Owners) (U : Set Pt) :=
  ∀ x ∈ U, ∃ g : Cmd, ∀ y, Next u R g x y → y ∈ U

private lemma mono {x y : Pt} {g h : Cmd} (k : g.keys ⊆ h.keys)
    (q : g.ask ⊆ h.ask) (a : g.avoid ⊆ h.avoid) (hy : Next u R h x y) :
    Next u R g x y := by
  refine ⟨hy.1,fun z => hy.2.1 (a z),?_⟩
  intro t ht
  obtain ⟨hf,hb,hp⟩ := hy.2.2 t (k ht)
  exact ⟨hf,hb,fun j hj he => hp j hj (q he)⟩

abbrev topology (u : Codes) (R : Owners) : TopologicalSpace Pt where
  IsOpen := Receives u R
  isOpen_univ := fun _ _ => ⟨⟨∅,∅,∅⟩,fun _ _ => mem_univ _⟩
  isOpen_inter U V hu hv := by
    classical
    intro x hx
    obtain ⟨g,hg⟩ := hu x hx.1
    obtain ⟨h,hh⟩ := hv x hx.2
    refine ⟨⟨g.keys ∪ h.keys,g.ask ∪ h.ask,g.avoid ∪ h.avoid⟩, fun y hy => ?_⟩
    exact ⟨hg y (mono Finset.subset_union_left Finset.subset_union_left
      Finset.subset_union_left hy), hh y (mono Finset.subset_union_right
      Finset.subset_union_right Finset.subset_union_right hy)⟩
  isOpen_sUnion C h := by
    intro x hx
    obtain ⟨U,hu,hx⟩ := mem_sUnion.mp hx
    obtain ⟨g,hg⟩ := h U hu x hx
    exact ⟨g,fun y hy => mem_sUnion.mpr ⟨U,hu,hg y hy⟩⟩

def paint (u : Codes) (D : Set ℝ) : ℕ → Set ℝ
  | 0 => D
  | n+1 => {b | (u b ⟨paint u D n⟩).1.getD (b ∈ paint u D n)}

def gate (u : Codes) (H : Set Pt) (n : ℕ) : Set Pt :=
  {x | x.2 ≤ n ∧ x.1 ∈ paint u {a | (a,n) ∈ H} (n - x.2)}

lemma gate_level {x : Pt} {H : Set Pt} {n : ℕ} (hx : x.2 = n) :
    x ∈ gate u H n ↔ x ∈ H := by
  subst n
  simp [gate,paint]

private lemma paint_step (x : Pt) (H : Set Pt) (n : ℕ) (hx : x.2 ≤ n) :
    ∃ g : Cmd, ∀ y, Next u R g x y → (y ∈ gate u H n ↔ x ∈ gate u H n) := by
  let t : Tag := ⟨paint u {a | (a,n) ∈ H} (n-x.2)⟩
  refine ⟨⟨{t},∅,∅⟩, fun y hy => ?_⟩
  have h : x.2 = y.2 + 1 := hy.1
  have e : n - y.2 = n - x.2 + 1 := by omega
  have k : y.2 ≤ n := by omega
  simp only [gate, mem_ofPred_eq, k, hx, true_and, e, paint]
  exact (hy.2.2 t (Finset.mem_singleton_self t)).1

section
variable {τ : TopologicalSpace Pt}
variable (op : ∀ U : Set Pt, IsOpen U ↔ Receives u R U)
include op

lemma t1 : T1Space Pt where
  t1 x := by
    rw [← isOpen_compl_iff,op]
    refine fun _ _ => ⟨⟨∅,∅,{x.1}⟩, fun y hy he => ?_⟩
    rw [mem_singleton_iff.mp he] at hy
    exact hy.2.1 (Finset.mem_singleton_self _)

lemma separate_level {H K : Set Pt} (h : IsClosed H) (hd : Disjoint H K) (n : ℕ) :
    ∃ U V : Set Pt, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      (∀ x ∈ H, x.2 = n → x ∈ U) ∧ (∀ x ∈ K, n ≤ x.2 → x ∈ V) := by
  let V : Set Pt := {x | x ∉ gate u H n ∧ (n < x.2 → x ∉ H)}
  refine ⟨gate u H n,V,(op _).mpr ?_,(op _).mpr ?_, disjoint_left.mpr
    (fun _ a b => b.1 a), fun x hx e => (gate_level e).mpr hx, ?_⟩
  · intro x hx
    obtain ⟨g,hg⟩ := paint_step (u := u) (R := R) x H n hx.1
    exact ⟨g,fun y hy => (hg y hy).mpr hx⟩
  · intro x hx
    by_cases e : x.2 ≤ n
    · obtain ⟨g,hg⟩ := paint_step (u := u) (R := R) x H n e
      refine ⟨g, fun y hy => ⟨fun h' => hx.1 ((hg y hy).mp h'),?_⟩⟩
      have lev := hy.1
      omega
    obtain ⟨g,hg⟩ := (op _).mp h.isOpen_compl x (hx.2 (lt_of_not_ge e))
    refine ⟨g, fun y hy => ⟨?_,fun _ => hg y hy⟩⟩
    intro h'
    have lev := hy.1
    have le : y.2 ≤ n := h'.1
    exact hg y hy ((gate_level (by omega)).mp h')
  · intro x hx e
    have ne := disjoint_right.mp hd hx
    refine ⟨fun h' => ne ((gate_level (le_antisymm h'.1 e)).mp h'),fun _ => ne⟩

lemma normal : NormalSpace Pt where
  normal H K hH hK hd := by
    choose P Q hP hQ hPQ hs ht using separate_level op hH hd
    choose R S hR hS hRS hf hg using separate_level op hK hd.symm
    let U (n : ℕ) := P n ∩ ⋂ j ∈ Finset.range (n+1), S j
    let V (n : ℕ) := R n ∩ ⋂ j ∈ Finset.range (n+1), Q j
    have hu (n : ℕ) : IsOpen (U n) :=
      (hP n).inter (isOpen_biInter_finset fun j _ => hS j)
    have hv (n : ℕ) : IsOpen (V n) :=
      (hR n).inter (isOpen_biInter_finset fun j _ => hQ j)
    refine ⟨⋃ n, U n, ⋃ n, V n, isOpen_iUnion hu, isOpen_iUnion hv, ?_,?_,?_⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨x.2,hs _ _ hx rfl,
        mem_iInter₂.mpr fun j hj => hg _ _ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨x.2,hf _ _ hx rfl,
        mem_iInter₂.mpr fun j hj => ht _ _ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨n,hx⟩ := mem_iUnion.mp hx
      obtain ⟨m,hy⟩ := mem_iUnion.mp hy
      rcases le_total m n with h|h
      · exact Set.disjoint_left.mp (hRS m) hy.1
          (mem_iInter₂.mp hx.2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      · exact Set.disjoint_left.mp (hPQ n) hx.1
          (mem_iInter₂.mp hy.2 n (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

lemma product (hd : Diagonal u R) : ¬ NormalSpace (Pt × unitInterval) := by
  classical
  apply DowkerTail.badProduct Prod.snd
  · intro n
    refine (op _).mpr fun x hx => ⟨⟨∅,∅,∅⟩, fun y hy => ?_⟩
    change x.2 < n at hx
    change y.2 < n
    have e := hy.1
    omega
  intro G hG ht
  by_contra! h
  choose c hc using fun a : ℝ => h (a,0)
  let miss (a : ℝ) (n : ℕ) := (a,n) ∉ G (c a)
  let k (a : ℝ) := Nat.findGreatest (miss a) (c a)
  have hk (a : ℝ) : (a,k a) ∉ G (c a) :=
    Nat.findGreatest_spec (P := miss a) (Nat.zero_le _) (hc a)
  have up (a : ℝ) : (a,k a+1) ∈ G (c a) := by
    by_cases he : c a ≤ k a + 1
    · exact ht _ _ he
    exact not_not.mp (Nat.findGreatest_is_greatest (P := miss a)
      (Nat.lt_succ_self (k a)) (le_of_not_ge he))
  choose g hg using fun a : ℝ => (op _).mp (hG (c a)) (a,k a+1) (up a)
  obtain ⟨a,b,ec,ek,pass⟩ := hd c k g
  have hit : (b,k a) ∈ G (c a) := hg a _ ⟨rfl,pass⟩
  rw [ec, ek] at hit
  exact hk b hit

lemma refinement (hc : ∀ t x, (R t x).Countable) (ho : Covering u R)
    (U : Set (Set Pt)) (hu : ∀ u ∈ U, IsOpen u) (hcov : ⋃₀ U = Set.univ) :
    ∃ V : Set (Set Pt), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
      ∀ x : Pt, ∃ W : Set Pt, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable := by
  classical
  choose O hoU hoX using fun j : Pt =>
    mem_sUnion.mp (show j ∈ ⋃₀ U from hcov.symm ▸ mem_univ j)
  have pick (j z : Pt) : ∃ g : Cmd, z ∈ O j → ∀ y, Next u R g z y → y ∈ O j := by
    by_cases hz : z ∈ O j
    · obtain ⟨g,hg⟩ := (op _).mp (hu _ (hoU j)) z hz
      exact ⟨g,fun _ => hg⟩
    · exact ⟨⟨∅,∅,∅⟩,fun h => (hz h).elim⟩
  choose g hg using pick
  obtain ⟨t,hs⟩ := ho g
  let V (j : Pt) : Set Pt := O j ∩ {x | j ∈ R t x}
  refine ⟨range V,?_,eq_univ_of_forall ?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    refine ⟨(hu _ (hoU j)).inter ((op _).mpr ?_),O j,hoU j,inter_subset_left⟩
    intro x hx
    refine ⟨⟨{t},{(t,j)},∅⟩, fun y hy => ?_⟩
    exact (hy.2.2 t (Finset.mem_singleton_self _)).2.2 j hx (Finset.mem_singleton_self _)
  · intro x
    obtain ⟨j,hj,way⟩ := hs x
    have follow (y : Pt) (path : Relation.ReflTransGen (fun z y => Next u R (g j z) z y) j y) :
        y ∈ O j := by
      induction path with
      | refl => exact hoX j
      | tail _ he ih => exact hg j _ ih _ he
    exact mem_sUnion.mpr ⟨V j,mem_range_self _,follow x way,hj⟩
  · intro x
    let W : Set Pt := {y | R t y ⊆ R t x}
    refine ⟨W,(op _).mpr ?_,Subset.rfl,((hc t x).image V).mono ?_⟩
    · intro y hy
      exact ⟨⟨{t},∅,∅⟩, fun z hz => Subset.trans
        (hz.2.2 t (Finset.mem_singleton_self _)).2.1 hy⟩
    · rintro v ⟨⟨j,rfl⟩,y,hy,hw⟩
      exact ⟨j,hw hy.2,rfl⟩

end
end Geometry

lemma finishPara (u : Codes) (R : Owners) (hc : ∀ t x, (R t x).Countable)
    (ho : Covering u R) (hd : Diagonal u R) :
    ∃ (X : Type) (_ : TopologicalSpace X), (T4Space (X) ∧ ¬ NormalSpace ((X) × unitInterval)) ∧
          ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
            ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
              ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable := by
  let _ : TopologicalSpace Pt := Geometry.topology u R
  have op : ∀ U : Set Pt, IsOpen U ↔ Geometry.Receives u R U := fun _ => Iff.rfl
  let _ : NormalSpace Pt := Geometry.normal op
  let _ : T1Space Pt := Geometry.t1 op
  exact ⟨Pt, inferInstance, ⟨inferInstance, Geometry.product op hd⟩, Geometry.refinement op hc ho⟩

end ParaLayers

theorem Conjectures.BookProblems.BookProblem502 : (by
  classical
  exact
    ∃ (X : Type) (_ : TopologicalSpace X), (T4Space (X) ∧ ¬ NormalSpace ((X) × unitInterval)) ∧
          ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
            ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
              ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable) := by
  obtain ⟨u,R,hc,ho,hd⟩ := ParaLayers.getData
  exact ParaLayers.finishPara u R hc ho hd
