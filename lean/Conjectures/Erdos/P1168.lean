import Mathlib
import Conjectures.Erdos.P1168.CardinalLadders

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/d759dd1bcc5ccac64dcada901b3787aae550484f/proofs/Erdos1168.erdos_1168.lean
-- SPDX-License-Identifier: Apache-2.0
-- Port to 4.36.0 with updated lemmas and explicit natural number recursors.
-- This version uses only Mathlib, supplies the countable colouring predicate
-- with the order of arguments of the frozen statement, and specializes the
-- universe-polymorphic negative partition theorem to universe zero.
-- Source: https://github.com/tokengr1nder/Erdos1168/tree/b4d96b6b55bfcd3bbf798eb72dad67c7bd564210
-- Credit: tokengr1nder (tokengr1nder/Erdos1168), licence Apache-2.0
-- The mathematics and the formal proof are by the author of that repository (Tokengrinder); see its CREDITS.md for the earlier work it uses.
-- Portions: Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0,
-- https://www.apache.org/licenses/LICENSE-2.0 (on an AS IS basis, without warranties or conditions of any kind).
-- Adaptation in open-math-agents: comments and catalogue tags removed, wrapped in one namespace, the variant and the tests omitted, and the final line added.

namespace ErdosCountablePartition1168
noncomputable section

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

structure Ladder (δ τ : Cardinal.{0}) where
  top : Pt τ
  points : Set (Pt τ)
  below : ∀ x ∈ points, x < top
  high : ∀ S : Set (Pt τ), #S < δ → S ⊆ Set.Iio top →
    ∃ t ∈ points, ∀ x ∈ S, x < t

theorem extract (hd : δ.IsRegular) (ht : τ.IsRegular) (lt : δ < τ)
    (X : Set (Pt τ)) (big : δ ≤ #X) :
    ∃ L : Ladder δ τ, L.points ⊆ X := by
  have le : typeLT (Pt δ) ≤ typeLT X := by
    rw [type_toType]
    exact (ord_le_ord.mpr big).trans (ord_le_type _)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp le
  let f (i : Pt δ) := (e i).val
  have mono : StrictMono f := fun _ _ h => e.map_rel_iff.mpr h
  let T := {d | ∀ i, f i < d}
  obtain ⟨t,h⟩ := small_initial_segment ht (Set.range f)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt))
  have hn : T.Nonempty := ⟨t,fun i => h _ ⟨i,rfl⟩⟩
  let d := wellFounded_lt.min T hn
  have below : ∀ i, f i < d := wellFounded_lt.min_mem T hn
  have co (a) (ha : a < d) : ∃ i, a ≤ f i := by
    by_contra! no
    exact wellFounded_lt.not_lt_min T (show a ∈ T from no) ha
  refine ⟨⟨d,Set.range f,?_,?_⟩,Set.range_subset_iff.mpr (fun i => (e i).property)⟩
  · rintro _ ⟨i,rfl⟩
    exact below i
  intro S small sub
  choose g hg using fun x : S => co x.val (sub x.property)
  obtain ⟨i,hi⟩ := small_initial_segment hd (Set.range g) (mk_range_le.trans_lt small)
  exact ⟨f i,Set.mem_range_self i,fun x hx =>
    (hg ⟨x,hx⟩).trans_lt (mono (hi _ (Set.mem_range_self _)))⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

theorem union_le {α : Type} {X Y : Set α} (inf : ℵ₀ ≤ ρ)
    (hx : #X ≤ ρ) (hy : #Y ≤ ρ) : #(X ∪ Y : Set α) ≤ ρ :=
  (mk_union_le _ _).trans ((add_le_add hx hy).trans_eq (add_eq_self inf))

variable (L : Pt τ → Ladder δ τ)

def data (B : ListAt ρ τ) : Set (Pt τ) :=
  B.val ∪ (fun q => (L q).top) '' B.val

theorem data_size (inf : ℵ₀ ≤ ρ) (B : ListAt ρ τ) : #(data L B) ≤ ρ :=
  union_le inf B.property (mk_image_le.trans B.property)

structure Heights (L : Pt τ → Ladder δ τ) (ρ : Cardinal.{0}) where
  ht : ListAt ρ τ → Pt τ
  above : ∀ B, ∀ x ∈ data L B, x < ht B

theorem heights (inf : ℵ₀ ≤ ρ) (ht : τ.IsRegular) (lt : ρ < τ) :
    Nonempty (Heights L ρ) := by
  choose h hh using fun B => small_initial_segment ht (data L B)
    ((data_size L inf B).trans_lt lt)
  exact ⟨⟨h,hh⟩⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

def Cofinal (X : Set (ListAt ρ τ)) : Prop := ∀ R, ∃ A ∈ X, R ≤ A

variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    {X : Set (ListAt ρ τ)}

def Witness (R : ListAt ρ τ) (t : Pt τ) (A : ListAt ρ τ) : Prop :=
  R ≤ A ∧ t < H.ht A ∧ t ∉ A.val

def bad (X : Set (ListAt ρ τ)) (R : ListAt ρ τ) : Set (Pt τ) :=
  {t | ¬ ∃ A ∈ X, Witness H R t A}

theorem few (inf : ℵ₀ ≤ ρ) (ht : τ.IsRegular) (room : Order.succ ρ < τ)
    (cof : Cofinal X) (R : ListAt ρ τ) : #(bad H X R) ≤ ρ := by
  by_contra! big
  have le : #(Pt (Order.succ ρ)) ≤ #(bad H X R) :=
    (mk_ord_toType _).trans_le (Order.succ_le_iff.mpr big)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
  let f (i : Pt (Order.succ ρ)) := (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have size : #(Set.range f) = Order.succ ρ :=
    (mk_range_eq _ inj).trans (mk_ord_toType _)
  obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range f) (size.trans_lt room)
  let D : ListAt ρ τ := ⟨R.val ∪ {b},union_le inf R.property
    ((mk_singleton _).trans_le (one_le_aleph0.trans inf))⟩
  obtain ⟨A,hA,sub⟩ := cof D
  have high := H.above A b (.inl (sub (.inr rfl)))
  have incl : Set.range f ⊆ A.val := by
    rintro _ ⟨i,rfl⟩
    by_contra miss
    exact (e i).property ⟨A,hA,fun _ hx => sub (.inl hx),
      (hb _ (Set.mem_range_self i)).trans high,miss⟩
  exact (Order.lt_succ ρ).not_ge
    (size.symm.trans_le ((mk_le_mk_of_subset incl).trans A.property))

theorem avoid (inf : ℵ₀ ≤ ρ) (ht : τ.IsRegular) (room : Order.succ ρ < τ)
    (cof : Cofinal X) (Z : Set (ListAt ρ τ)) (small : #Z < τ) :
    ∃ b, ∀ t, b < t → ∀ R ∈ Z, ∃ A ∈ X, Witness H R t A := by
  let U := ⋃ r : Z, bad H X r.val
  have sm : #U < τ := small_union ht small _ (fun r =>
    (few H inf ht room cof r.val).trans_lt ((Order.lt_succ _).trans room))
  obtain ⟨b,hb⟩ := small_initial_segment ht U sm
  refine ⟨b,fun t h R hr => ?_⟩
  by_contra no
  exact h.asymm (hb t (Set.mem_iUnion.mpr ⟨⟨R,hr⟩,no⟩))

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

def LocalBase (ρ τ : Cardinal.{0}) : Prop :=
  ∀ b : Pt τ, ∃ Z : Set (ListAt ρ τ), #Z < τ ∧
    ∀ R : ListAt ρ τ, R.val ⊆ Set.Iio b → ∃ D ∈ Z, R ≤ D

variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    {X : Set (ListAt ρ τ)}

theorem limit (ht : τ.IsRegular) (t : Pt τ) (Z : Set (ListAt ρ τ)) (small : #Z < τ) :
    ∃ b, ∀ R ∈ Z, (∃ A ∈ X, Witness H R t A) →
      ∃ A ∈ X, Witness H R t A ∧ H.ht A < b := by
  let Y := Z ∩ {R | ∃ A ∈ X, Witness H R t A}
  choose A hA ok using fun r : Y => r.property.2
  obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range (H.ht ∘ A))
    (mk_range_le.trans_lt ((mk_le_mk_of_subset Set.inter_subset_left).trans_lt small))
  refine ⟨b,fun R hr h => ?_⟩
  let r : Y := ⟨R,hr,h⟩
  exact ⟨A r,hA r,ok r,hb _ (Set.mem_range_self r)⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}

def row (S : Set (Area η ρ τ)) (i : Pt η) : Set (ListAt ρ τ) := {A | (i,A) ∈ S}

theorem later (he : η.IsRegular) (le : η ≤ ρ)
    {S : Set (Area η ρ τ)} (cof : ∀ p, ∃ x ∈ S, p ≤ x) (j : Pt η) :
    ∃ i, j < i ∧ Cofinal (row S i) := by
  by_contra hn
  have missed (i : Set.Ioi j) : ∃ R, ∀ A ∈ row S i.val, ¬ R ≤ A := by
    by_contra! h
    exact hn ⟨i.val,i.property,h⟩
  choose R miss using missed
  let U := ⋃ i, (R i).val
  have small : #U ≤ ρ := bounded_union (he.aleph0_le.trans le)
    ((mk_set_le _).trans ((mk_ord_toType _).trans_le le)) _ (fun i => (R i).property)
  obtain ⟨v,hv⟩ := small_initial_segment he _ (closed_initial_lt he.aleph0_le j)
  obtain ⟨⟨i,A⟩,hA,vi,ha⟩ := cof (v,⟨U,small⟩)
  let r : Set.Ioi j := ⟨i,(hv j (Set.mem_Iic.mpr le_rfl)).trans_le vi⟩
  exact miss r A hA (fun _ h => ha (Set.mem_iUnion.mpr ⟨r,h⟩))

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Omission
open ListColumns
variable {η ρ δ τ : Cardinal.{0}}
open Windows Widths
universe u

theorem finite_local {k n : ℕ} (kn : k ≤ n) :
    LocalBase (level k) (level (n+1)) := by
  intro b
  obtain ⟨Y,hY⟩ := finite_base kn
  obtain ⟨p,q,back⟩ := Down.one n b
  let W (v : Letter n) : ListAt (level k) (level (n+1)) :=
    ⟨q '' (Y v).val,mk_image_le.trans (Y v).property⟩
  have lt : level n < level (n+1) := (Order.lt_succ _).trans_eq (level_succ n).symm
  refine ⟨Set.range W,mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt),?_⟩
  intro R sub
  let z : ListAt (level k) (level n) := ⟨p '' R.val,mk_image_le.trans R.property⟩
  obtain ⟨a,ha⟩ := hY z
  refine ⟨W a,Set.mem_range_self a,?_⟩
  intro x hx
  exact ⟨p x,ha (Set.mem_image_of_mem _ hx),back x (sub hx)⟩

end Erdos1168.Omission
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}

theorem stationary_part {I : Type} (ht : τ.IsRegular) (small : #I < τ)
    {S : Set (Pt τ)} (stat : stationary S)
    (F : I → Set (Pt τ)) (a : Pt τ) (cover : ∀ b ∈ S, a < b → ∃ i, b ∈ F i) :
    ∃ i, stationary (F i) := by
  by_contra! no
  unfold stationary at no
  push Not at no
  choose u b avoid using no
  obtain ⟨z,hz⟩ := small_initial_segment ht (Set.range b) (mk_range_le.trans_lt small)
  choose v hv using fun t => small_initial_segment ht (Set.range fun i => u i t)
    (mk_range_le.trans_lt small)
  obtain ⟨d,hd,lt,cl⟩ := stat v (max a z)
  obtain ⟨i,hi⟩ := cover d hd (max_lt_iff.mp lt).1
  exact avoid i d hi ((hz _ (Set.mem_range_self i)).trans (max_lt_iff.mp lt).2)
    (fun t h => (hv t _ (Set.mem_range_self i)).trans (cl t h))

theorem large_part {I : Type} (ht : τ.IsRegular) (small : #I < τ) (f : Pt τ → I) :
    ∃ i, τ ≤ #{a | f a = i} := by
  by_contra! no
  let S (i) := {a | f a = i}
  have eq : (⋃ i, S i) = Set.univ := Set.eq_univ_iff_forall.mpr
    (fun a => Set.mem_iUnion.mpr ⟨f a,rfl⟩)
  have sm := small_union ht small S no
  rw [eq,mk_univ,mk_ord_toType] at sm
  exact lt_irrefl _ sm

structure Assignment (η δ τ : Cardinal.{0}) where
  tag : Pt τ → Pt η → Pt η → Prop
  unique : ∀ ⦃c i j k l⦄, tag c i j → tag c k l → i = k ∧ j = l
  many : ∀ i j, stationary {c | Depth c δ ∧ tag c i j}

theorem split {n : ℕ} (he : ℵ₀ ≤ η) (le : η ≤ level n) (hd : δ.IsRegular)
    (lt : δ < level (n+1)) : Nonempty (Assignment η δ (level (n+1))) := by
  let ht := reg_level_succ n
  have sm : #(Letter n) < level (n+1) := (mk_ord_toType _).trans_lt
    ((Order.lt_succ _).trans_eq (level_succ n).symm)
  choose p q back using Down.one n
  have cells (a : Letter (n+1)) :
      ∃ t, stationary {c | Depth c δ ∧ q c t = a} := by
    apply stationary_part ht sm (depth_stationary ht hd lt) _ a
    exact fun b hb ab => ⟨p b a,hb,back b a ab⟩
  choose f hf using cells
  obtain ⟨t,big⟩ := large_part ht sm f
  obtain ⟨e⟩ := (Cardinal.le_def (Pt η × Pt η) {a | f a = t}).mp (by
    simp only [mk_prod,mk_ord_toType,Cardinal.lift_id,mul_eq_self he]
    exact le.trans (((mk_ord_toType _).symm.trans_lt sm).le.trans big))
  refine ⟨⟨fun c i j => q c t = (e (i,j)).val,?_,?_⟩⟩
  · intro c i j k l h h'
    exact Prod.mk.inj (e.injective (Subtype.ext (h.symm.trans h')))
  intro i j
  have h := hf (e (i,j)).val
  rw [show f (e (i,j)).val = t from (e (i,j)).property] at h
  exact h

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}

structure Lines (δ τ : Cardinal.{0}) where
  line : Pt τ → Set (Pt τ)
  short : ∀ ⦃c p⦄, c < p → #(line p ∩ Set.Iio c : Set (Pt τ)) < δ
  high : ∀ ⦃p⦄, Depth p δ → ∀ a < p, ∃ t ∈ line p, a < t ∧ t < p

theorem lines (hd : δ.IsRegular) (τ : Cardinal.{0}) : Nonempty (Lines δ τ) := by
  have pick (p : Pt τ) :
      ∃ S : Set (Pt τ), (∀ c < p, #(S ∩ Set.Iio c : Set (Pt τ)) < δ) ∧
        (Depth p δ → ∀ a < p, ∃ t ∈ S, a < t ∧ t < p) := by
    by_cases h : Depth p δ
    · obtain ⟨f,inc,below,co⟩ := h
      refine ⟨Set.range f,?_,?_⟩
      · intro c cp
        obtain ⟨i,hi⟩ := co c cp
        have sub : Set.range f ∩ Set.Iio c ⊆ f '' Set.Iio i := by
          rintro _ ⟨⟨j,rfl⟩,hj⟩
          exact ⟨j,inc.lt_iff_lt.mp ((show f j < c from hj).trans hi),rfl⟩
        exact (mk_le_mk_of_subset sub).trans_lt (mk_image_le.trans_lt (initial_lt i))
      intro _ a ap
      obtain ⟨i,hi⟩ := co a ap
      exact ⟨_,Set.mem_range_self i,hi,below i⟩
    exact ⟨∅,fun _ _ => by simp [hd.pos],fun h' => (h h').elim⟩
  choose F sm high using pick
  exact ⟨⟨F,fun _ p h => sm p _ h,fun p => high p⟩⟩

variable (F : Lines δ τ)

def needs (B : ListAt ρ τ) (c : Pt τ) : Set (Pt τ) :=
  (B.val ∩ Set.Iio c) ∪
    ⋃ p : (B.val ∩ Set.Ioi c : Set (Pt τ)), F.line p.val ∩ Set.Iio c

theorem needs_low (B : ListAt ρ τ) (c : Pt τ) : needs F B c ⊆ Set.Iio c := by
  rintro x (h | h)
  · exact h.2
  obtain ⟨_,hx⟩ := Set.mem_iUnion.mp h
  exact hx.2

theorem needs_small (inf : ℵ₀ ≤ ρ) (eq : δ = Order.succ ρ)
    (B : ListAt ρ τ) (c : Pt τ) : #(needs F B c) ≤ ρ := by
  apply Omission.union_le inf ((mk_le_mk_of_subset Set.inter_subset_left).trans B.property)
  apply bounded_union inf ((mk_le_mk_of_subset Set.inter_subset_left).trans B.property)
  exact fun p => Order.lt_succ_iff.mp ((F.short (show c < p.val from p.property.2)).trans_eq eq)

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Omission
variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    (D : Assignment η δ τ) (F : Lines δ τ)

def arrow (x y : Area η ρ τ) : Prop :=
  y.1 < x.1 ∧ ∃ c ∈ y.2.val, D.tag c x.1 y.1 ∧ H.ht x.2 < c ∧
    needs F y.2 c ⊆ x.2.val ∧ ∃ t ∈ F.line c, t < H.ht x.2 ∧ t ∉ x.2.val

theorem triangle {x y z : Area η ρ τ}
    (a : arrow H D F x y) (b : arrow H D F y z) (d : arrow H D F x z) : False := by
  obtain ⟨ji,r,hr,ar,xr,carry,_⟩ := a
  obtain ⟨kj,q,hq,aq,yq,into,_⟩ := b
  obtain ⟨_,p,hp,ap,xp,under,t,ht,tx,miss⟩ := d
  have inc := xr.trans (H.above y.2 r (.inl hr))
  have pq : p < q := by
    rcases lt_trichotomy p q with h|rfl|h
    · exact h
    · exact (ji.ne (D.unique aq ap).1).elim
    exact (yq.asymm ((H.above x.2 q (.inl (under (.inl ⟨hq,h⟩)))).trans inc)).elim
  have py : p ∈ y.2.val := into (.inl ⟨hp,pq⟩)
  rcases lt_trichotomy p r with h|rfl|h
  · exact xp.asymm (H.above x.2 p (.inl (carry (.inl ⟨py,h⟩))))
  · exact kj.ne (D.unique ap ar).2
  exact miss (carry (.inr (Set.mem_iUnion.mpr ⟨⟨p,py,h⟩,ht,tx.trans xr⟩)))

def graph : Graphs (Area η ρ τ) where
  edge _ a b := arrow H D F a b ∨ arrow H D F b a
  symm _ _ _ h := Or.symm h
  safe _ _ _ _ h k l := by
    rcases h with h|h <;> rcases k with k|k <;> rcases l with l|l
    · exact triangle H D F h k l
    · exact (k.1.trans h.1).asymm l.1
    · exact triangle H D F l k h
    · exact triangle H D F l h k
    · exact triangle H D F h l k
    · exact triangle H D F k l h
    · exact (h.1.trans k.1).asymm l.1
    · exact triangle H D F k h l

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Omission
variable {L : Pt τ → Ladder δ τ} (H : Heights L ρ)
    (F : Lines δ τ) {X : Set (ListAt ρ τ)}

def Ready (X : Set (ListAt ρ τ)) (u : Pt τ → Pt τ) : Prop :=
  ∀ c, Depth c δ → ClubTests.ClosedAt u c →
    ∀ R : ListAt ρ τ, R.val ⊆ Set.Iio c →
      ∃ t ∈ F.line c, ∃ A ∈ X, Witness H R t A ∧ H.ht A < c

theorem ready (inf : ℵ₀ ≤ ρ) (lt : ρ < δ) (hd : δ.IsRegular) (ht : τ.IsRegular)
    (dt : δ < τ) (base : LocalBase ρ τ) (cof : Cofinal X) : ∃ u, Ready H F X u := by
  choose Z sm cover using base
  have room := (Order.succ_le_iff.mpr lt).trans_lt dt
  choose f avoid' using fun b => avoid H inf ht room cof (Z b) (sm b)
  let Y (t : Pt τ) := ⋃ b : Set.Iio t, Z b.val
  choose g low using fun t => Omission.limit H (X := X) ht t (Y t)
    (small_union ht (initial_lt t) _ (fun b => sm b.val))
  refine ⟨fun b => max (f b) (g b),?_⟩
  intro c deep cl R sub
  obtain ⟨b,bc,hb⟩ := deep.bounds hd (R.property.trans_lt lt)
    Subtype.val (fun x => sub x.property)
  obtain ⟨D,hD,le⟩ := cover b R (fun x hx => hb ⟨x,hx⟩)
  obtain ⟨t,ht',high,tc⟩ := F.high deep (max b (f b))
    (max_lt bc (max_lt_iff.mp (cl b bc)).1)
  obtain ⟨bt,ft⟩ := max_lt_iff.mp high
  obtain ⟨A,hA,⟨incl,high,miss⟩,bound⟩ :=
    low t D (Set.mem_iUnion.mpr ⟨⟨b,bt⟩,hD⟩) (avoid' b t ft D hD)
  exact ⟨t,ht',A,hA,⟨le.trans incl,high,miss⟩,
    bound.trans (max_lt_iff.mp (cl t tc)).2⟩

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Omission

theorem hits (he : η.IsRegular) (le : η ≤ ρ) (eq : δ = Order.succ ρ)
    (hd : δ.IsRegular) (ht : τ.IsRegular) (dt : δ < τ) (base : LocalBase ρ τ)
    {L : Pt τ → Ladder δ τ} (H : Heights L ρ) (D : Assignment η δ τ) (F : Lines δ τ) :
    ¬ (graph H D F).CofinalFree := by
  rintro ⟨S,free,cof⟩
  have inf := he.aleph0_le.trans le
  have lt := (Order.lt_succ _).trans_eq eq.symm
  obtain ⟨a⟩ := pt_nonempty he.aleph0_le
  obtain ⟨j,_,hj⟩ := Omission.later he le cof a
  obtain ⟨i,ji,hi⟩ := Omission.later he le cof j
  obtain ⟨u,hu⟩ := ready H F inf lt hd ht dt base hi
  obtain ⟨b⟩ := pt_nonempty ht.aleph0_le
  obtain ⟨c,⟨deep,tag⟩,_,cl⟩ := D.many i j u b
  let Q : ListAt ρ τ := ⟨{c},(mk_singleton _).trans_le (one_le_aleph0.trans inf)⟩
  obtain ⟨B,hB,incl⟩ := hj Q
  let R : ListAt ρ τ := ⟨needs F B c,needs_small F inf eq B c⟩
  obtain ⟨t,ht',A,hA,⟨carry,lower,miss⟩,upper⟩ := hu c deep cl R (needs_low F B c)
  exact free (i,A) hA (j,B) hB 0 (.inl ⟨ji,c,incl rfl,tag,upper,carry,t,ht',lower,miss⟩)

theorem negative (he : η.IsRegular) (le : η ≤ ρ) (eq : δ = Order.succ ρ)
    (hd : δ.IsRegular) (ht : τ.IsRegular) (dt : δ < τ) (base : LocalBase ρ τ)
    (D : Assignment η δ τ) : ¬ CofinalRamsey (Area η ρ τ) := by
  have lt := (Order.lt_succ _).trans_eq eq.symm
  obtain ⟨P,_⟩ := Omission.extract hd ht dt Set.univ
    (by rw [mk_univ,mk_ord_toType]; exact dt.le)
  obtain ⟨H⟩ := heights (fun _ => P) (he.aleph0_le.trans le) ht (lt.trans dt)
  obtain ⟨F⟩ := lines hd τ
  exact fun yes => hits he le eq hd ht dt base H D F (yes _)

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.InitialParts
open ListColumns RowTests
variable {η ρ δ τ : Cardinal.{0}}
open Windows Widths Combinatorics Erdos1168.Base.EHR
universe u

theorem finite_negative {j i : ℕ} (ji : j < i) :
    ¬ CofinalRamsey (Area (FiniteFactors j) (level i) (level (i+2))) := by
  have dt : level (i+1) < level (i+2) :=
    (Order.lt_succ _).trans_eq (level_succ (i+1)).symm
  have le : level (j+1) ≤ level i := level_mono ji
  obtain ⟨D⟩ := split (level_infinite _) (le.trans (level_mono (Nat.le_succ i)))
    (reg_level_succ i) dt
  exact negative (reg_level_succ j) le (level_succ i) (reg_level_succ i)
    (reg_level_succ (i+1)) dt (Omission.finite_local (Nat.le_succ i)) D

theorem isolated {B : Set ℕ} (h : IsSupport FiniteFactors B)
    (hp : CardinalCountableColorRamsey theta) :
    ∃ m, ∀ i ≥ m, i ∈ B → i+1 ∉ B := by
  obtain ⟨m,hm⟩ := separated_products h hp
  obtain ⟨j,hj,mj⟩ := h.unbounded (lt_of_not_ge fun e => under_continuum e hp) m
  refine ⟨j+1,?_⟩
  intro i ji bi bn
  have all : Through B i (i+2) := by
    intro k ik ki
    rcases show k = i ∨ k = i+1 by omega with rfl|rfl
    · exact bi
    exact bn
  exact finite_negative ji (hm j mj hj i ji _ all)

end Erdos1168.InitialParts
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}

def Tall (γ : Cardinal.{0}) (p : Pt τ) : Prop := γ ≤ Order.cof (Set.Iio p)

structure Nets (ρ γ τ : Cardinal.{0}) where
  step : Pt τ → Set (Pt τ)
  small : ∀ q, #(step q) ≤ ρ
  lower : ∀ ⦃q p⦄, ¬ Tall γ q → p < q → ∃ b ∈ step q, p ≤ b ∧ b < q

theorem nets (eq : γ = Order.succ ρ) (τ : Cardinal.{0}) :
    Nonempty (Nets ρ γ τ) := by
  have pick (q : Pt τ) : ∃ C : Set (Pt τ), #C ≤ ρ ∧
      ∀ p, ¬ Tall γ q → p < q → ∃ b ∈ C, p ≤ b ∧ b < q := by
    by_cases h : Tall γ q
    · exact ⟨∅,by simp,fun _ bad => (bad h).elim⟩
    obtain ⟨S,co,sz⟩ := Order.exists_cof_eq (Set.Iio q)
    refine ⟨Subtype.val '' S,mk_image_le.trans (sz.trans_le
      (Order.lt_succ_iff.mp ((lt_of_not_ge h).trans_eq eq))),?_⟩
    intro p _ pq
    obtain ⟨a,ha,le⟩ := co ⟨p,pq⟩
    exact ⟨_,Set.mem_image_of_mem _ ha,le,a.property⟩
  choose F small lower using pick
  exact ⟨⟨F,small,fun _ p => lower _ p⟩⟩

variable (N : Nets ρ γ τ) (d : Pt τ → Pt τ)

def Nets.layer (N : Nets ρ γ τ) (d : Pt τ → Pt τ) (b : Pt τ) : ℕ → Set (Pt τ) :=
  Nat.rec (motive := fun _ => Set (Pt τ)) {b} (fun _ prev => ⋃ a : prev, N.step (d a.val))

theorem Nets.layer_zero (b : Pt τ) : N.layer d b 0 = {b} := rfl

theorem Nets.layer_succ (b : Pt τ) (n : ℕ) :
    N.layer d b (n+1) = ⋃ a : N.layer d b n, N.step (d a.val) := rfl

def Nets.stops (b : Pt τ) : Set (Pt τ) :=
  {q ∈ d '' (⋃ n, N.layer d b n) | Tall γ q}

theorem Nets.size (inf : ℵ₀ ≤ ρ) (b : Pt τ) : #(N.stops d b) ≤ ρ := by
  have sm (n) : #(N.layer d b n) ≤ ρ := by
    induction n with
    | zero => exact (mk_singleton _).trans_le (one_le_aleph0.trans inf)
    | succ n ih =>
      rw [Nets.layer_succ]
      exact bounded_union inf ih _ (fun a => N.small _)
  exact (mk_le_mk_of_subset (Set.sep_subset _ _)).trans
    (mk_image_le.trans (bounded_union inf (mk_nat.trans_le inf) _ sm))

theorem Nets.first {b : Pt τ} (h : Tall γ (d b)) : d b ∈ N.stops d b :=
  ⟨⟨b,Set.mem_iUnion.mpr ⟨0,Set.mem_singleton b⟩,rfl⟩,h⟩

theorem Nets.next {b a q : Pt τ} (ha : a ∈ N.step (d b))
    (hit : q ∈ N.stops d a) : q ∈ N.stops d b := by
  have sub (n) : N.layer d a n ⊆ N.layer d b (n+1) := by
    induction n with
    | zero =>
      rw [Nets.layer_zero,Nets.layer_succ]
      exact Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨⟨b,Set.mem_singleton b⟩,ha⟩)
    | succ n ih =>
      rw [Nets.layer_succ,Nets.layer_succ]
      intro x hx
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨v.val,ih v.property⟩,hv⟩
  obtain ⟨⟨u,hu,eq⟩,high⟩ := hit
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
  exact ⟨⟨u,Set.mem_iUnion.mpr ⟨n+1,sub n hn⟩,eq⟩,high⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open Erdos1168.Base.EHR.Club
variable {I : Type} [LinearOrder I] [Nonempty I] [NoMaxOrder I]

theorem descend (N : Nets ρ γ τ) (U : I → Pt τ → Pt τ)
    {p : Pt τ} (high : Tall γ p) (cl : ∀ i, ClubTests.ClosedAt (U i) p) (b : Pt τ)
    (le : p ≤ b) :
    ∃ i, ∀ j ≥ i, ∃ q ∈ N.stops (past U j) b, p ≤ q ∧ ClubTests.ClosedAt (U j) q := by
  induction b using (wellFounded_lt (α := Pt τ)).induction with
  | h b ih =>
    obtain ⟨i,hi⟩ := settles U b
    let q := past U i b
    have pq : p ≤ q := le_project i (fun t => U t.val) le (fun t => cl t.val)
    by_cases hq : Tall γ q
    · refine ⟨i,fun j ij => ⟨q,?_,pq,?_⟩⟩
      · have h : Tall γ (past U j b) := (hi j ij).symm ▸ hq
        simpa only [hi j ij] using N.first (past U j) h
      obtain ⟨k,jk⟩ := exists_gt j
      rw [show q = past U k b from (hi k (ij.trans jk.le)).symm]
      exact past_closed U jk _
    obtain ⟨a,ha,pa,lt⟩ := N.lower hq (lt_of_le_of_ne pq (fun e => hq (e ▸ high)))
    obtain ⟨k,hk⟩ := ih a (lt.trans_le (past_le U i b)) pa
    refine ⟨max i k,fun j hj => ?_⟩
    obtain ⟨ij,kj⟩ := max_le_iff.mp hj
    obtain ⟨v,hv,low,good⟩ := hk j kj
    exact ⟨v,N.next (past U j) (by rw [hi j ij]; exact ha) hv,low,good⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
open Erdos1168.Base.EHR.Club

abbrev Rules (T : ℕ → Cardinal.{0}) := ∀ n, Pt (T n) → Pt (T n)

abbrev Stage := Pt (Order.succ ℵ₀)

theorem common (hg : γ.IsRegular) (ht : τ.IsRegular) (big : Order.succ ℵ₀ ≤ γ) (gt : γ < τ)
    (U : Stage → Pt τ → Pt τ) :
    ∃ p, Tall γ p ∧ ∀ i, ClubTests.ClosedAt (U i) p := by
  have small : #Stage < τ := (mk_ord_toType _).trans_lt
    (big.trans_lt gt)
  choose v hv using fun t => small_initial_segment ht (Set.range fun i => U i t)
    (mk_range_le.trans_lt small)
  obtain ⟨p,co,cl⟩ := Ladders.inside hg ht gt v
  exact ⟨p,co.ge,fun i a ha => (hv _ _ (Set.mem_range_self i)).trans (cl a ha)⟩

theorem schedule (ht : ∀ n, (T n).IsRegular) (hg : ∀ n, (G n).IsRegular)
    (big : ∀ n, Order.succ ℵ₀ ≤ G n) (gt : ∀ n, G n < T n)
    (N : ∀ n, Nets (R n) (G n) (T n))
    {f : Label → VectorOn T} (hf : TailCofinal f) (U : Stage → Rules T) :
    ∃ i x m, ∀ n ≥ m,
      ∃ q ∈ (N n).stops (past (fun j => U j n) i) (f x n), ClubTests.ClosedAt (U i n) q := by
  let _ : Nonempty Stage := pt_nonempty (Order.lt_succ ℵ₀).le
  let _ : NoMaxOrder Stage := ⟨fun i => by
    obtain ⟨v,hv⟩ := small_initial_segment (isRegular_succ (le_refl ℵ₀)) _
      (closed_initial_lt (Order.lt_succ ℵ₀).le i)
    exact ⟨v,hv i (Set.mem_Iic.mpr le_rfl)⟩⟩
  choose p high inside using fun n => common (hg n) (ht n) (big n) (gt n) (fun i => U i n)
  obtain ⟨y,hy⟩ := hf p
  obtain ⟨x,_,yx⟩ := above_on_row theta_regular.aleph0_le
    (S := Set.univ) (mk_univ.trans (mk_ord_toType _)) y
  obtain ⟨m,hm⟩ := hy x yx
  choose k hk using fun n : Set.Ici m => descend (N n.val) (fun i => U i n.val)
    (high n.val) (inside n.val) (f x n.val) (hm n.val n.property)
  obtain ⟨i,hi⟩ := small_initial_segment (isRegular_succ (le_refl ℵ₀)) (Set.range k)
    (mk_range_le.trans_lt ((mk_set_le _).trans_lt (mk_nat.trans_lt (Order.lt_succ _))))
  refine ⟨i,x,m,fun n hn => ?_⟩
  let t : Set.Ici m := ⟨n,hn⟩
  obtain ⟨q,hq,_,ok⟩ := hk t i (hi _ (Set.mem_range_self t)).le
  exact ⟨q,hq,ok⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
open Erdos1168.Base.EHR.Club

structure Lists (R G T : ℕ → Cardinal.{0}) where
  atLevel : Label → ∀ n, Set (Pt (T n))
  small : ∀ x n, #(atLevel x n) ≤ R n
  tall : ∀ x n, ∀ p ∈ atLevel x n, Tall (G n) p

def Meets (W : Lists R G T) (u : Rules T) : Prop :=
  ∃ x m, ∀ n ≥ m, ∃ p ∈ W.atLevel x n, ClubTests.ClosedAt (u n) p

def Guesses (W : Lists R G T) : Prop := ∀ u : Rules T, Meets W u

theorem guesses (ht : ∀ n, (T n).IsRegular) (inf : ∀ n, ℵ₀ ≤ R n)
    (eq : ∀ n, G n = Order.succ (R n)) (gt : ∀ n, G n < T n)
    {f : Label → VectorOn T} (hf : TailCofinal f) :
    ∃ W : Lists R G T, Guesses W := by
  classical
  let N (n) := Classical.choice (nets (eq n) (T n))
  let W (i : Stage) (r : Set.Iio i → Rules T) : Lists R G T :=
    ⟨fun x n => (N n).stops (project i (fun t => r t n)) (f x n),
     fun x n => (N n).size _ (inf n) _,fun _ _ _ h => h.2⟩
  by_contra hn
  have step (i : Stage) (r : Set.Iio i → Rules T) :
      ∃ u, ¬ Meets (W i r) u := by
    by_contra! h
    exact hn ⟨_,h⟩
  choose F hF using step
  let U := wellFounded_lt.fix (C := fun _ : Stage => Rules T)
    (fun i g => F i (fun j => g j.val j.property))
  have hg (n) : (G n).IsRegular := eq n ▸ isRegular_succ (inf n)
  have big (n) : Order.succ ℵ₀ ≤ G n := by
    rw [eq n]
    exact Order.succ_le_succ (inf n)
  obtain ⟨i,x,m,hm⟩ := schedule ht hg big gt N hf U
  have fixed : U i = F i (fun j => U j.val) := WellFounded.fix_eq _ _ _
  apply hF i (fun j => U j.val)
  rw [← fixed]
  exact ⟨x,m,hm⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns

def cut (P : ListAt ρ τ) (b : Pt τ) : ListAt ρ τ :=
  ⟨P.val ∩ Set.Iio b, (mk_le_mk_of_subset Set.inter_subset_left).trans P.property⟩

theorem cuts (inf : ℵ₀ ≤ ρ) (P : ListAt ρ τ) : #(Set.range (cut P)) ≤ ρ := by
  let Z := Set.range fun a : P.val => cut P a.val
  have sub : Set.range (cut P) ⊆ {P} ∪ Z := by
    rintro _ ⟨b,rfl⟩
    by_cases h : P.val ⊆ Set.Iio b
    · exact .inl (Subtype.ext (Set.inter_eq_left.mpr h))
    right
    let S := P.val ∩ Set.Ici b
    have ne : S.Nonempty := by
      by_contra bad
      exact h (fun x hx => show x < b from lt_of_not_ge fun bx => bad ⟨x,hx,bx⟩)
    let a := wellFounded_lt.min S ne
    have ha : a ∈ S := wellFounded_lt.min_mem _ _
    refine ⟨⟨a,ha.1⟩,Subtype.ext (Set.ext fun x => ?_)⟩
    change (x ∈ P.val ∧ x < a) ↔ x ∈ P.val ∧ x < b
    exact ⟨fun e => ⟨e.1,lt_of_not_ge fun bx =>
      e.2.not_ge (WellFoundedLT.min_le (show x ∈ S from ⟨e.1,bx⟩))⟩,
      fun e => ⟨e.1,e.2.trans_le ha.2⟩⟩
  exact (mk_le_mk_of_subset sub).trans (Omission.union_le inf
    ((mk_singleton _).trans_le (one_le_aleph0.trans inf)) (mk_range_le.trans P.property))

structure Stamps (ρ τ : Cardinal.{0}) where
  menu : Pt τ → Set (ListAt ρ τ)
  short : ∀ b, #(menu b) < τ
  stamp : ListAt ρ τ → ListAt ρ τ
  covers : ∀ P, P ≤ stamp P
  listed : ∀ P b, stamp (cut P b) ∈ menu b

theorem stamps (ht : τ.IsRegular) (lt : ρ < τ) (base : Omission.LocalBase ρ τ) :
    Nonempty (Stamps ρ τ) := by
  choose Z sm cover using base
  let S (P : ListAt ρ τ) := {a | P.val ⊆ Set.Iio a}
  have ne (P) : (S P).Nonempty := small_initial_segment ht _ (P.property.trans_lt lt)
  let d (P) := wellFounded_lt.min (S P) (ne P)
  choose F mem incl using fun P => cover (d P) P (wellFounded_lt.min_mem (S P) (ne P))
  let M (b : Pt τ) := ⋃ a : Set.Iic b, Z a.val
  refine ⟨⟨M,fun b => small_union ht (closed_initial_lt ht.aleph0_le b) _
    (fun a => sm a.val),F,incl,?_⟩⟩
  intro P b
  have db : d (cut P b) ≤ b := WellFoundedLT.min_le
    (show b ∈ S (cut P b) from Set.inter_subset_right)
  exact Set.mem_iUnion.mpr ⟨⟨_,db⟩,mem _⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns

def Stamps.expand (D : Stamps ρ τ) (P : ListAt ρ τ) : Set (Pt τ) :=
  P.val ∪ ⋃ a : Set.range (cut P), (D.stamp a.val).val

theorem Stamps.size (D : Stamps ρ τ) (inf : ℵ₀ ≤ ρ) (P : ListAt ρ τ) :
    #(D.expand P) ≤ ρ :=
  Omission.union_le inf P.property (bounded_union inf (cuts inf P) _
    (fun a => (D.stamp a.val).property))

theorem Stamps.sub (D : Stamps ρ τ) (P : ListAt ρ τ) (b : Pt τ) :
    (D.stamp (cut P b)).val ⊆ D.expand P :=
  fun _ hx => .inr (Set.mem_iUnion.mpr ⟨⟨_,Set.mem_range_self b⟩,hx⟩)

theorem Tall.above {p : Pt τ} (h : Tall γ p) {A : Set (Pt τ)} (sm : #A < γ) :
    ∃ d < p, ∀ x ∈ A, x < p → x < d := by
  let f (x : (A ∩ Set.Iio p : Set (Pt τ))) : Set.Iio p := ⟨x.val,x.property.2⟩
  obtain ⟨d,hd⟩ := above_image f (((mk_le_mk_of_subset Set.inter_subset_left).trans_lt
    sm).trans_le h)
  exact ⟨d.val,d.property,fun x hx xp => hd ⟨x,hx,xp⟩⟩

structure Ticks (γ τ : Cardinal.{0}) where
  code : Pt τ → Pt τ → Pt γ
  bound : Pt τ → Pt γ → Pt τ
  below : ∀ p i, Tall γ p → bound p i < p
  above : ∀ p i, Tall γ p → ∀ x < p, code p x < i → x < bound p i

theorem ticks (j : ℕ) : Nonempty (Ticks (level j) (level (j+1))) := by
  choose u v back using Down.one j
  have pick (p : Pt (level (j+1))) (i : Pt (level j)) :
      ∃ d, ¬ Tall (level j) p ∨ d < p ∧ ∀ x < p, u p x < i → x < d := by
    by_cases h : Tall (level j) p
    · obtain ⟨d,dp,ok⟩ := h.above (A := v p '' Set.Iio i) (mk_image_le.trans_lt (initial_lt i))
      exact ⟨d,.inr ⟨dp,fun x xp l => ok x ⟨_,l,back p x xp⟩ xp⟩⟩
    exact ⟨p,.inl h⟩
  choose d hd using pick
  exact ⟨⟨u,d,fun p i h => ((hd p i).resolve_left (not_not.mpr h)).1,
    fun p i h => ((hd p i).resolve_left (not_not.mpr h)).2⟩⟩

def Clears (P : Set (Pt τ)) (d : Pt τ → Pt τ) (A : Set (Pt τ)) : Prop :=
  ∀ p ∈ P, ∀ x ∈ A, x < p → x < d p

theorem Ticks.enough (D : Ticks γ τ) (inf : ℵ₀ ≤ ρ)
    (hg : γ.IsRegular) (lt : ρ < γ) (P : ListAt ρ τ) (high : ∀ p ∈ P.val, Tall γ p)
    (A : Set (Pt τ)) (small : #A ≤ ρ) :
    ∃ a, ∀ i > a, Clears P.val (fun p => D.bound p i) A := by
  have sm : #(⋃ p : P.val, D.code p.val '' A) ≤ ρ :=
    bounded_union inf P.property _ (fun _ => mk_image_le.trans small)
  obtain ⟨a,ha⟩ := small_initial_segment hg _ (sm.trans_lt lt)
  exact ⟨a,fun i ai p hp x hx xp => D.above p i (high p hp) x xp
    ((ha _ (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,Set.mem_image_of_mem _ hx⟩)).trans ai)⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns (ListAt)
variable {R G T : ℕ → Cardinal.{0}}

structure Setting (R G T : ℕ → Cardinal.{0}) where
  width : ∀ n, level n ≤ R n
  hg : ∀ n, (G n).IsRegular
  ht : ∀ n, (T n).IsRegular
  rg : ∀ n, R n < G n
  gt : ∀ n, G n < T n
  ctl : Control G Set.univ
  D : ∀ n, Stamps (R n) (T n)
  U : ∀ n, Ticks (G n) (T n)
  f : Label → VectorOn T
  hf : TailCofinal f

theorem Setting.inf (E : Setting R G T) (n) : ℵ₀ ≤ R n :=
  (level_infinite n).trans (E.width n)

theorem activate (E : Setting R G T) (W : Lists R G T) :
    ∃ P : Label → ∀ n, ListAt (R n) (T n),
      (∀ x n, ∀ p ∈ (P x n).val, Tall (G n) p) ∧
      ∀ z y, z < y → ∃ m, ∀ n ≥ m, W.atLevel z n ⊆ (P y n).val := by
  obtain ⟨L,_⟩ := roster_exists
  let P (x : Label) (n : ℕ) : ListAt (R n) (T n) :=
    ⟨⋃ i : L.earlier n x, W.atLevel i.val n,
     bounded_union (E.inf n) ((L.small n x).trans (E.width n)) _ (fun i => W.small _ _)⟩
  refine ⟨P,fun x n p hp => ?_,fun z y zy => ?_⟩
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact W.tall i.val n p hi
  obtain ⟨m,hm⟩ := L.ready z y zy
  exact ⟨m,fun n hn _ hp => Set.mem_iUnion.mpr ⟨⟨_,hm n hn⟩,hp⟩⟩

theorem Setting.bounds (E : Setting R G T) (P : Label → ∀ n, ListAt (R n) (T n))
    (high : ∀ x n, ∀ p ∈ (P x n).val, Tall (G n) p) :
    ∃ d : Label → ∀ n, Pt (T n) → Pt (T n),
      (∀ y n, ∀ p ∈ (P y n).val, d y n p < p) ∧
      ∀ y x, ∃ m, ∀ n ≥ m, Clears (P y n).val (d y n) ((E.D n).expand (P x n)) := by
  choose a ok using fun y x n => (E.U n).enough (E.inf n) (E.hg n) (E.rg n) (P y n)
    (high y n) _ ((E.D n).size (E.inf n) (P x n))
  choose b hb using fun y => E.ctl (a y)
  refine ⟨fun y n p => (E.U n).bound p (b y n),
    fun y n p hp => (E.U n).below p _ (high y n p hp),fun y x => ?_⟩
  obtain ⟨m,hm⟩ := hb y x
  exact ⟨m,fun n hn => ok y x n _ (hm n hn (Set.mem_univ n))⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns (ListAt)
variable {R G T : ℕ → Cardinal.{0}}

structure Sheet (ρ γ τ : Cardinal.{0}) where
  D : Stamps ρ τ
  P : Label → ListAt ρ τ
  high : ∀ y, ∀ p ∈ (P y).val, Tall γ p
  h : Label → Pt τ
  above : ∀ y, ∀ p ∈ (P y).val, p < h y
  d : Label → Pt τ → Pt τ
  below : ∀ y, ∀ p ∈ (P y).val, d y p < p

def Sheet.fits (S : Sheet ρ γ τ) (x y : Label) : Prop :=
  Clears (S.P y).val (S.d y) (S.D.expand (S.P x))

structure Prepared (W : Lists R G T) where
  S : ∀ n, Sheet (R n) (G n) (T n)
  cofinal : TailCofinal (fun x n => (S n).h x)
  ready : ∀ z y, z < y → ∃ m, ∀ n ≥ m, W.atLevel z n ⊆ ((S n).P y).val
  checks : ∀ x y, ∃ m, ∀ n ≥ m, (S n).fits x y ∧ (S n).fits y x

theorem prepare (E : Setting R G T) (W : Lists R G T) : Nonempty (Prepared W) := by
  obtain ⟨P,high,ready⟩ := activate E W
  obtain ⟨d,low,ok⟩ := E.bounds P high
  choose H hH using fun y n => small_initial_segment (E.ht n) (P y n).val
    ((P y n).property.trans_lt ((E.rg n).trans (E.gt n)))
  let S (n) : Sheet (R n) (G n) (T n) :=
    ⟨E.D n,fun y => P y n,fun y => high y n,fun x => max (H x n) (E.f x n),
     fun y p hp => (hH y n p hp).trans_le (le_max_left _ _),
     fun y => d y n,fun y => low y n⟩
  refine ⟨⟨S,?_,ready,?_⟩⟩
  · intro v
    obtain ⟨t,ht⟩ := E.hf v
    refine ⟨t,fun x tx => ?_⟩
    obtain ⟨m,hm⟩ := ht x tx
    exact ⟨m,fun n hn => (hm n hn).trans (le_max_right _ _)⟩
  intro x y
  obtain ⟨m,hm⟩ := ok y x
  obtain ⟨l,hl⟩ := ok x y
  exact ⟨max m l,fun n hn => ⟨hm n (max_le_iff.mp hn).1,hl n (max_le_iff.mp hn).2⟩⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {η : Cardinal.{0}}
variable (S : Sheet ρ γ τ)

def Sheet.test (x y : Label) (c : Pt τ) : Prop :=
  S.d y c < S.h x ∧ S.h x < c ∧
    ∀ p ∈ (S.P y).val, p < c → p < S.h x ∧
      (∀ r ∈ (S.P x).val, r < p → r < S.d y p) ∧
      (∀ r ∈ (S.P x).val, p < r → p < S.d x r)

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
open ListColumns (ListAt)

theorem collect {I : Type} (ht : τ.IsRegular) (sm : #I < τ)
    (h : Label → Pt τ) (T : I → Label → Prop) :
    ∃ a, ∀ i, (∃ x, T i x) → ∃ x, T i x ∧ h x < a := by
  let Y := {i | ∃ x, T i x}
  choose w hw using fun i : Y => i.property
  obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range (h ∘ w))
    (mk_range_le.trans_lt ((mk_set_le _).trans_lt sm))
  exact ⟨b,fun i e => ⟨w ⟨i,e⟩,hw ⟨i,e⟩,hb _ (Set.mem_range_self (⟨i,e⟩ : Y))⟩⟩

variable (S : Sheet ρ γ τ) (X : Set Label)

def Request (b : Pt τ) (C D : ListAt ρ τ) (x : Label) : Prop :=
  x ∈ X ∧ b < S.h x ∧ cut (S.P x) b ≤ C ∧ Clears (S.P x).val (S.d x) D.val

def Closed (u : Pt τ → Pt τ) : Prop :=
  ∀ b, ∀ C ∈ S.D.menu b, ∀ D ∈ S.D.menu b, (∃ x, Request S X b C D x) →
    ∃ x, Request S X b C D x ∧ S.h x < u b

theorem close (ht : τ.IsRegular) : ∃ u, Closed S X u := by
  choose v hv using fun b (C : S.D.menu b) =>
    collect ht (S.D.short b) S.h (fun D => Request S X b C.val D.val)
  choose u hu using fun b => small_initial_segment ht (Set.range (v b))
    (mk_range_le.trans_lt (S.D.short b))
  refine ⟨u,fun b C hc D hd ok => ?_⟩
  obtain ⟨x,hx,lt⟩ := hv b ⟨C,hc⟩ ⟨D,hd⟩ ok
  exact ⟨x,hx,lt.trans (hu b _ (Set.mem_range_self _))⟩

def Plenty (y : Label) : Prop :=
  ∀ b, ∃ x ∈ X, b < S.h x ∧ S.fits x y ∧ S.fits y x

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {η : Cardinal.{0}}
variable {W : Lists R G T}

abbrev Region (T : ℕ → Cardinal.{0}) := ∀ n, Set (Pt (T n))

theorem plenty (ht : ∀ n, (T n).IsRegular) (B : Prepared W)
    {X : Set Label} (full : #X = theta) (y : Label) :
    ∃ m, ∀ n ≥ m, Plenty (B.S n) X y := by
  obtain ⟨A,sub,big,m,ok⟩ := uniform_start
    (D := fun x n => (B.S n).fits x y ∧ (B.S n).fits y x)
    full (fun x _ => B.checks x y)
  obtain ⟨k,hk⟩ := B.cofinal.projections big
  refine ⟨max m k,fun n hn b => ?_⟩
  obtain ⟨mn,kn⟩ := max_le_iff.mp hn
  obtain ⟨t,bt⟩ := Windows.later_point (ht n).aleph0_le b
  obtain ⟨x,hx,le⟩ := mk_ne_zero_iff.mp (theta_regular.pos.trans_eq (hk n kn t).symm).ne'
  exact ⟨x,sub hx,bt.trans_le le,ok n mn _ hx⟩

def sectionAt (X : Set Label) (v : Label → Pt η) (i : Pt η) := {x ∈ X | v x = i}

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {η : Cardinal.{0}}
variable {W : Lists R G T}

theorem higher (small : η < theta) {X : Set Label} {v : Label → Pt η}
    (many : ∀ b, #{x ∈ X | b ≤ v x} = theta) (b : Pt η) :
    ∃ i ≥ b, #(sectionAt X v i) = theta := by
  by_contra! none
  let U (i : Set.Ici b) := sectionAt X v i.val
  have sm (i) : #(U i) < theta := lt_of_le_of_ne
    ((mk_set_le _).trans_eq (mk_ord_toType _)) (none _ i.property)
  have sub : {x ∈ X | b ≤ v x} ⊆ ⋃ i, U i :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨v x,hx.2⟩,hx.1,rfl⟩
  exact (many b).not_lt ((mk_le_mk_of_subset sub).trans_lt
    (small_union theta_regular ((mk_set_le _).trans_lt ((mk_ord_toType _).trans_lt small)) _ sm))

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {B : Set ℕ} {J : ℕ → ℕ}

noncomputable abbrev Lower (J : ℕ → ℕ) (n : ℕ) := level (J n)

noncomputable abbrev Middle (J : ℕ → ℕ) (n : ℕ) := level (J n + 1)

noncomputable abbrev Upper (J : ℕ → ℕ) (n : ℕ) := level (J n + 2)

theorem sequence (h : IsSupport FiniteFactors B) (hp : CardinalCountableColorRamsey theta) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ (∀ n, J n ∉ B) ∧ ∀ n, J n + 1 ∈ B := by
  obtain ⟨m,hm⟩ := InitialParts.isolated h hp
  let p (i) := m ≤ i ∧ i + 1 ∈ B
  have inf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨a,ha⟩
    obtain ⟨i,hi,large⟩ := h.unbounded (lt_of_not_ge fun e => under_continuum e hp) (m+a+2)
    have mem : i-1 ∈ Set.ofPred p := by
      change m ≤ i-1 ∧ i-1+1 ∈ B
      exact ⟨by omega,by rwa [show i-1+1=i by omega]⟩
    have := ha mem
    omega
  have hj (n) : p (Nat.nth p n) := Nat.nth_mem_of_infinite inf n
  exact ⟨Nat.nth p,Nat.nth_strictMono inf,fun n e =>
    hm _ (hj n).1 e (hj n).2,fun n => (hj n).2⟩

theorem setting (h : IsSupport FiniteFactors B) (hj : StrictMono J)
    (off : ∀ n, J n ∉ B) (onB : ∀ n, J n + 1 ∈ B) :
    Nonempty (Setting (Lower J) (Middle J) (Upper J)) := by
  have inc : StrictMono (fun n => J n + 1) := fun _ _ lt => Nat.succ_lt_succ (hj lt)
  obtain ⟨f,hf⟩ := (h.subsequence inc).mpr ⟨0,fun n _ => onB n⟩
  have rg (n) : Lower J n < Middle J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n)).symm
  have gt (n) : Middle J n < Upper J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n + 1)).symm
  have ht (n) : (Upper J n).IsRegular := reg_level_succ _
  have base (n) : Nonempty (Stamps (Lower J n) (Upper J n)) :=
    stamps (ht n) ((rg n).trans (gt n)) (Omission.finite_local (Nat.le_succ _))
  refine ⟨⟨fun n => level_mono (hj.id_le n),fun n => reg_level_succ _,ht,rg,gt,
    ?_,fun n => Classical.choice (base n),fun n => Classical.choice (ticks (J n + 1)),f,hf⟩⟩
  intro v
  obtain ⟨d,hd⟩ := h.2.precomp (fun _ => level_infinite _) hj v
  refine ⟨d,fun x => ?_⟩
  obtain ⟨k,hk⟩ := hd x
  exact ⟨k,fun n hn _ => hk n hn (off n)⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.High
variable {ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {η : Cardinal.{0}}
variable {W : Lists R G T}

theorem combine {I : Type} (ht : ∀ n, (T n).IsRegular)
    {k : ℕ} (sm : ∀ n ≥ k, #I < T n) (u : I → Rules T) :
    ∃ v : Rules T, ∀ n ≥ k, ∀ c, ClubTests.ClosedAt (v n) c →
      ∀ i, ClubTests.ClosedAt (u i n) c := by
  have step (n) (c : Pt (T n)) : ∃ b, ∀ i, k ≤ n → u i n c < b := by
    by_cases h : k ≤ n
    · obtain ⟨b,hb⟩ := small_initial_segment (ht n) (Set.range fun i => u i n c)
        (mk_range_le.trans_lt (sm n h))
      exact ⟨b,fun i _ => hb _ (Set.mem_range_self i)⟩
    exact ⟨c,fun _ e => (h e).elim⟩
  choose v hv using step
  exact ⟨v,fun n hn _ cl i a ha => (hv n a i hn).trans (cl a ha)⟩

end Erdos1168.High
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}

abbrev Shade (η τ : Cardinal.{0}) := Pt τ → Pt τ → Pt η × Pt η

variable (S : Sheet ρ γ τ) (F : Shade η τ) (v : Label → Pt η)
end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}

structure Lines (ρ τ : Cardinal.{0}) where
  C : Pt τ → Set (Pt τ)
  enough : ∀ p, ∀ a < p, ∃ r ∈ C p, a ≤ r ∧ r < p
  short : ∀ p, ∀ a < p, #(C p ∩ Set.Iic a : Set (Pt τ)) ≤ ρ

theorem lines (hg : γ.IsRegular) (eq : γ = Order.succ ρ) (U : Ticks γ τ) :
    Nonempty (Lines ρ τ) := by
  obtain ⟨N⟩ := nets eq τ
  have ex (p : Pt τ) : ∃ C : Set (Pt τ),
      (∀ a < p, ∃ r ∈ C, a ≤ r ∧ r < p) ∧
      ∀ a < p, #(C ∩ Set.Iic a : Set (Pt τ)) ≤ ρ := by
    by_cases h : Tall γ p
    · refine ⟨Set.range (U.bound p),?_,?_⟩
      · intro a ap
        obtain ⟨i,hi⟩ := Windows.later_point hg.aleph0_le (U.code p a)
        exact ⟨_,Set.mem_range_self i,(U.above p i h a ap hi).le,U.below p i h⟩
      intro a ap
      have sub : Set.range (U.bound p) ∩ Set.Iic a ⊆
          U.bound p '' Set.Iic (U.code p a) := by
        rintro _ ⟨⟨i,rfl⟩,hi⟩
        exact ⟨i,show i ≤ U.code p a from le_of_not_gt fun lt =>
          (U.above p i h a ap lt).not_ge hi,rfl⟩
      exact (mk_le_mk_of_subset sub).trans (mk_image_le.trans
        (Order.lt_succ_iff.mp ((closed_initial_lt hg.aleph0_le _).trans_eq eq)))
    exact ⟨N.step p,fun _ ap => N.lower h ap,fun _ _ =>
      (mk_le_mk_of_subset Set.inter_subset_left).trans (N.small _)⟩
  choose C enough sm using ex
  exact ⟨⟨C,enough,sm⟩⟩

structure Route (ρ τ : Cardinal.{0}) extends Lines ρ τ where
  go : Pt τ → Pt τ → Pt τ
  mem : ∀ p, ∀ a ≤ p, go p a ∈ C p ∨ go p a = p
  up : ∀ p, ∀ a ≤ p, a ≤ go p a
  down : ∀ p, ∀ a < p, go p a < p
  first : ∀ p a x, a ≤ x → (x ∈ C p ∨ x = p) → go p a ≤ x

theorem route (L : Lines ρ τ) : Nonempty (Route ρ τ) := by
  have pick (p a : Pt τ) : ∃ v,
      (a ≤ p → (v ∈ L.C p ∨ v = p) ∧ a ≤ v) ∧
      (a < p → v < p) ∧ ∀ x, a ≤ x → (x ∈ L.C p ∨ x = p) → v ≤ x := by
    let S := {x | a ≤ x ∧ (x ∈ L.C p ∨ x = p)}
    by_cases h : S.Nonempty
    · let b := wellFounded_lt.min S h
      have hb : b ∈ S := wellFounded_lt.min_mem _ _
      refine ⟨b,fun _ => ⟨hb.2,hb.1⟩,?_,fun x ax hx =>
        WellFoundedLT.min_le (show x ∈ S from ⟨ax,hx⟩)⟩
      intro ap
      obtain ⟨r,hr,ar,rp⟩ := L.enough p a ap
      exact (WellFoundedLT.min_le (show r ∈ S from ⟨ar,.inl hr⟩)).trans_lt rp
    exact ⟨a,fun ap => (h ⟨p,ap,.inr rfl⟩).elim,fun ap => ap,fun _ ax _ => ax⟩
  choose f hf using pick
  exact ⟨⟨L,f,fun p a h => ((hf p a).1 h).1,fun p a h => ((hf p a).1 h).2,
    fun p a => (hf p a).2.1,fun p a => (hf p a).2.2⟩⟩

end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}
open RowTests
variable (L : Route ρ τ)

theorem Route.same (reg : γ.IsRegular) (lt : ρ < γ) {δ p : Pt τ} (deep : Depth δ γ)
    (dp : δ < p) :
    ∃ a < δ, ∀ t, a < t → t < δ → L.go p t = L.go p δ := by
  have sm : #(L.C p ∩ Set.Iio δ : Set (Pt τ)) < γ := by
    have sub : L.C p ∩ Set.Iio δ ⊆ L.C p ∩ Set.Iic δ :=
      fun _ h => ⟨h.1,(Set.mem_Iio.mp h.2).le⟩
    exact (mk_le_mk_of_subset sub).trans_lt ((L.short p δ dp).trans_lt lt)
  obtain ⟨a,ad,ha⟩ := deep.bounds reg sm Subtype.val (fun x => x.property.2)
  refine ⟨a,ad,fun t at' td => ?_⟩
  have tp := td.trans dp
  have hr := L.mem p t tp.le
  have le : δ ≤ L.go p t := by
    by_contra! bad
    have h : L.go p t ∈ L.C p := hr.resolve_right (L.down p t tp).ne
    exact at'.asymm ((L.up p t tp.le).trans_lt
      (ha ⟨L.go p t,h,bad⟩))
  exact le_antisymm (L.first p t _ (td.le.trans (L.up p δ dp.le)) (L.mem p δ dp.le))
    (L.first p δ _ le hr)

variable (A : Pt τ → Pt η × Pt η)

def read (L : Route ρ τ) (A : Pt τ → Pt η × Pt η) : ℕ → Shade η τ :=
  Nat.rec (motive := fun _ => Shade η τ) (fun p _ => A p)
    (fun _ prev p t => prev (L.go p t) t)

theorem visits (reg : γ.IsRegular) (lt : ρ < γ) {δ : Pt τ} (deep : Depth δ γ)
    (p : Pt τ) (dp : δ ≤ p) :
    ∃ k b, b < δ ∧ ∀ t, b < t → t < δ → read L A k p t = A δ := by
  induction p using (wellFounded_lt (α := Pt τ)).induction with
  | h p ih =>
    rcases dp.eq_or_lt with rfl|less
    · obtain ⟨f,_,lo,_⟩ := deep
      obtain ⟨i⟩ := pt_nonempty reg.aleph0_le
      exact ⟨0,_,lo i,fun _ _ _ => rfl⟩
    obtain ⟨a,ad,ha⟩ := L.same reg lt deep less
    obtain ⟨k,b,bd,hb⟩ := ih _ (L.down p δ less) (L.up p δ less.le)
    refine ⟨k+1,max a b,max_lt ad bd,fun t ht td => ?_⟩
    change read L A k (L.go p t) t = A δ
    rw [ha t (max_lt_iff.mp ht).1 td]
    exact hb t (max_lt_iff.mp ht).2 td

theorem labelling (he : ℵ₀ ≤ η) (D : InitialParts.Assignment η γ τ) :
    ∃ a : Pt τ → Pt η × Pt η, ∀ i j, stationary {d | Depth d γ ∧ a d = (i,j)} := by
  classical
  obtain ⟨i₀⟩ := pt_nonempty he
  have ex (d) : ∃ p : Pt η × Pt η, ∀ i j, D.tag d i j → p = (i,j) := by
    by_cases h : ∃ i j, D.tag d i j
    · obtain ⟨i,j,h⟩ := h
      exact ⟨(i,j),fun k l hk => Prod.ext (D.unique h hk).1 (D.unique h hk).2⟩
    exact ⟨(i₀,i₀),fun i j e => (h ⟨i,j,e⟩).elim⟩
  choose f hf using ex
  refine ⟨f,fun i j u a => ?_⟩
  obtain ⟨d,⟨hd,tag⟩,up,closed⟩ := D.many i j u a
  exact ⟨d,⟨hd,hf _ _ _ tag⟩,up,closed⟩

end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Paint
open High
open ListColumns (ListAt)
variable {η ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T}

theorem common {I : Type} [Countable I] [Nonempty I]
    (hp : CardinalCountableColorRamsey theta) (F : I → Graphs Label) :
    ∃ X : Set Label, #X = theta ∧ ∀ i, (F i).Free X := by
  classical
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat I
  let G (n) := F (Function.invFun e n)
  obtain ⟨X,_,big,free⟩ := graph_products (X := fun _ => Label) hp G (fun x _ => x)
    (A := Set.univ) (mk_univ.trans (mk_ord_toType _))
  refine ⟨X,big,fun i => ?_⟩
  have eq : F i = G (e i) := congrArg F (Function.leftInverse_invFun inj i).symm
  rw [eq]
  exact fun x hx y hy => free _ x ⟨x,hx,rfl⟩ y ⟨y,hy,rfl⟩

end Erdos1168.Paint
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LocalRows
open High RowTests
variable {η ρ γ τ : Cardinal.{0}}

abbrev Reading (η τ : Cardinal.{0}) := ℕ → Pt τ → Pt τ → Pt η

def Lands (F : Reading η τ) : Prop :=
  ∀ (u : Pt τ → Pt τ) j a, ∃ δ, a < δ ∧ ClubTests.ClosedAt u δ ∧
    ∀ p > δ, ∃ k b, b < δ ∧ ∀ t, b < t → t < δ → F k p t = j

theorem land (he : ℵ₀ ≤ η) (hg : γ.IsRegular) (lt : ρ < γ)
    (D : InitialParts.Assignment η γ τ) (L : Paint.Route ρ τ) :
    ∃ F : Reading η τ, Lands F := by
  obtain ⟨A,hA⟩ := Paint.labelling he D
  refine ⟨fun k p t => (Paint.read L A k p t).2,fun u j a => ?_⟩
  obtain ⟨d,⟨deep,eq⟩,ad,cl⟩ := hA j j u a
  refine ⟨d,ad,cl,fun p dp => ?_⟩
  obtain ⟨k,b,bd,ok⟩ := Paint.visits L A hg lt deep p dp.le
  exact ⟨k,b,bd,fun t bt td => congrArg Prod.snd ((ok t bt td).trans eq)⟩

theorem at_level {J : ℕ → ℕ} (hj : StrictMono J) {m n : ℕ} (mn : m < n) :
    ∃ F : Reading (Upper J m) (Upper J n), Lands F := by
  have le : Upper J m ≤ Middle J n := level_mono (Nat.succ_le_succ (hj mn))
  have lt : Lower J n < Middle J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n)).symm
  have gt : Middle J n < Upper J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n+1)).symm
  obtain ⟨D⟩ := InitialParts.split (level_infinite _) le (reg_level_succ (J n)) gt
  obtain ⟨U⟩ := ticks (J n+1)
  obtain ⟨C⟩ := Paint.lines (reg_level_succ _) (level_succ _) U
  obtain ⟨L⟩ := Paint.route C
  exact land (level_infinite _) (reg_level_succ _) lt D L

end Erdos1168.LocalRows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LocalRows
open High RowTests
variable {η ρ γ τ : Cardinal.{0}}
variable (S : Sheet ρ γ τ) (X : Set Label) (F : Reading η τ)

def Ready (j : Pt η) (v : Pt τ → Pt τ) : Prop :=
  ∀ y, Plenty S X y → ∀ c ∈ (S.P y).val, ClubTests.ClosedAt v c →
    ∃ x ∈ X, ∃ k, F k c (S.h x) = j ∧ S.test x y c

theorem ready (ht : τ.IsRegular) (rg : ρ < γ) (L : Lands F) (j : Pt η) :
    ∃ v, Ready S X F j v := by
  obtain ⟨u,hu⟩ := High.close S X ht
  choose v farther closed visit using L u j
  refine ⟨v,fun y ok c hc good => ?_⟩
  obtain ⟨a,ac,above⟩ := (S.high y c hc).above ((S.P y).property.trans_lt rg)
  let t := max a (S.d y c)
  have tc : t < c := max_lt ac (S.below y c hc)
  have dp := good t tc
  obtain ⟨k,s,sd,okF⟩ := visit t c dp
  let b := max t s
  have bd : b < v t := max_lt (farther t) sd
  have cd := closed t
  obtain ⟨x,hx,bx,hxy,hyx⟩ := ok b
  let C := S.D.stamp (cut (S.P x) b)
  let D := S.D.stamp (cut (S.P y) b)
  have req : Request S X b C D x := ⟨hx,bx,S.D.covers _,
    fun r hr p hp => hyx r hr p (S.D.sub _ _ hp)⟩
  obtain ⟨w,⟨hw,bw,inc,clear⟩,low⟩ :=
    hu b C (S.D.listed _ _) D (S.D.listed _ _) ⟨x,req⟩
  have wd := low.trans (cd b bd)
  have wc := wd.trans dp
  refine ⟨w,hw,k,okF _ ((le_max_right _ _).trans_lt bw) wd,
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt bw),wc,?_⟩
  intro p hp pc
  have pb : p < b := (above p hp pc).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨pb.trans bw,fun r hr rp => hxy p hp r (S.D.sub _ _
      (inc (show r ∈ (cut (S.P w) b).val from ⟨hr,rp.trans pb⟩))) rp,
    fun r hr pr => clear r hr p (S.D.covers (cut (S.P y) b) ⟨hp,pb⟩) pr⟩

end Erdos1168.LocalRows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LocalRows
open High RowTests
variable {η ρ γ τ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T}
variable (B : Prepared W)
variable (m : ℕ) (F : ∀ n, m < n → Reading η (T n))

theorem rules (E : Setting R G T) (L : ∀ n h, Lands (F n h))
    (X : Set Label) (j : Pt η) :
    ∃ u : Rules T, ∀ n, ∀ h : m < n, Ready (B.S n) X (F n h) j (u n) := by
  have step (n) : ∃ v, ∀ h : m < n, Ready (B.S n) X (F n h) j v := by
    by_cases h : m < n
    · obtain ⟨v,hv⟩ := ready (B.S n) X (F n h) (E.ht n) (E.rg n) (L n h) j
      exact ⟨v,fun _ => hv⟩
    exact ⟨id,fun e => (h e).elim⟩
  exact Classical.skolem.mp step

end Erdos1168.LocalRows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Pt χ → VectorOn T} {d : VectorOn T}

def Below (x y : VectorOn T) : Prop := ∃ m, ∀ n ≥ m, x n < y n

theorem Below.trans {x y z : VectorOn T} (h : Below x y) (k : Below y z) :
    Below x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨max i j,fun n hn => (hi n (le_of_max_le_left hn)).trans
    (hj n (le_of_max_le_right hn))⟩

def Rising (f : Pt χ → VectorOn T) : Prop :=
  ∀ ⦃x y⦄, x < y → Below (f x) (f y)

def Roof (f : Pt χ → VectorOn T) (d : VectorOn T) : Prop :=
  ∀ x, Below (f x) d

def Exact (f : Pt χ → VectorOn T) (d : VectorOn T) : Prop :=
  Roof f d ∧ ∀ b, Below b d → ∃ x, Below b (f x)

theorem repeated {I : Type} (reg : χ.IsRegular) (sm : #I < χ) (s : Pt χ → I) :
    ∃ x, ∀ y, ∃ z, y < z ∧ s z = s x := by
  obtain ⟨i,hi⟩ := InitialParts.large_part reg sm s
  have eq := hi.antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
  obtain ⟨w⟩ := pt_nonempty reg.aleph0_le
  obtain ⟨x,hx,_⟩ := above_on_row reg.aleph0_le eq.symm w
  refine ⟨x,fun y => ?_⟩
  obtain ⟨z,hz,yz⟩ := above_on_row reg.aleph0_le eq.symm y
  exact ⟨z,yz,(show s z = i from hz).trans (show s x = i from hx).symm⟩

theorem round (reg : χ.IsRegular) (sm : #(ℕ → Stage) < χ) (inc : Rising f)
    (w : Stage → VectorOn T) (hw : ∃ j, Roof f (w j)) :
    ∃ g, Roof f g ∧ ∃ x, ∀ n j, f x n < w j n → g n ≤ w j n := by
  obtain ⟨j,hj⟩ := hw
  have pick (x) (n) : ∃ k, ∀ l, f x n < w l n →
      f x n < w k n ∧ w k n ≤ w l n := by
    by_cases h : ∃ l, f x n < w l n
    · obtain ⟨k,hk,least⟩ := least_above (fun l => w l n) _ h
      exact ⟨k,fun l hl => ⟨hk,least l hl⟩⟩
    exact ⟨j,fun l hl => (h ⟨l,hl⟩).elim⟩
  choose s hs using pick
  obtain ⟨x,hx⟩ := repeated reg sm s
  refine ⟨fun n => w (s x n) n,fun y => ?_,x,fun n l h => (hs x n l h).2⟩
  obtain ⟨z,yz,hz⟩ := hx y
  obtain ⟨m,hm⟩ := inc yz
  obtain ⟨k,hk⟩ := hj z
  refine ⟨max m k,fun n hn => (hm n (le_of_max_le_left hn)).trans ?_⟩
  rw [← hz]
  exact (hs z n j (hk n (le_of_max_le_right hn))).1

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Pt χ → VectorOn T} {a : VectorOn T}

theorem least_stabilises (b : Stage → VectorOn T) (v : VectorOn T) :
    ∃ j, ∀ i, v i < b j i → ∃ k < j, v i < b k i ∧ b k i ≤ b j i := by
  have ne : Nonempty Stage := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne (reg_level_succ 0).pos.ne')
  have least (i) : ∃ k, ∀ l, v i < b l i → v i < b k i ∧ b k i ≤ b l i := by
    by_cases h : ∃ l, v i < b l i
    · obtain ⟨k,hk,hh⟩ := least_above (fun l => b l i) _ h
      exact ⟨k,fun l hl => ⟨hk,hh l hl⟩⟩
    exact ⟨Classical.choice ne,fun l hl => (h ⟨l,hl⟩).elim⟩
  choose k hk using least
  have hi : ℵ₀ < level 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨j,hj⟩ := small_initial_segment (reg_level_succ 0) (Set.range k)
    (mk_range_le.trans_lt (mk_nat.trans_lt hi))
  exact ⟨j,fun i he => ⟨k i,hj _ (Set.mem_range_self i),hk i j he⟩⟩

theorem exact_bound (reg : χ.IsRegular) (size : #Stage < χ)
    (sm : #(ℕ → Stage) < χ) (inc : Rising f) (roof : Roof f a) : ∃ g, Exact f g := by
  classical
  by_contra h
  have step (j : Stage) (p : ∀ k, k < j → Pt χ × VectorOn T) :
      ∃ d : Pt χ × VectorOn T,
        (∀ x m, ∃ i ≥ m, f x i ≤ d.2 i) ∧
        ∃ m, ∀ i ≥ m, ∀ k (e : k < j),
          f d.1 i < (p k e).2 i → d.2 i < (p k e).2 i := by
    let w (k : Stage) : VectorOn T := if e : k < j then (p k e).2 else a
    have top : ∃ k, Roof f (w k) := ⟨j,by simpa [w] using roof⟩
    obtain ⟨g,hg,x,hx⟩ := round reg sm inc w top
    have bad : ¬ Exact f g := fun e => h ⟨g,e⟩
    unfold Exact at bad
    have no := mt (And.intro hg) bad
    unfold Below at no
    push Not at no
    obtain ⟨b,⟨m,hm⟩,hb⟩ := no
    refine ⟨(x,b),hb,m,fun i hi k e he => (hm i hi).trans_le ?_⟩
    have r := hx i k
    rw [show w k = (p k e).2 from dite_eq_left e] at r
    exact r he
  choose G hG using step
  let d := wellFounded_lt.fix (C := fun _ : Stage => Pt χ × VectorOn T) G
  have good (j : Stage) : (∀ x m, ∃ i ≥ m, f x i ≤ (d j).2 i) ∧
      ∃ m, ∀ i ≥ m, ∀ k < j, f (d j).1 i < (d k).2 i →
        (d j).2 i < (d k).2 i := by
    rw [show d j = G j (fun k _ => d k) from WellFounded.fix_eq _ _ _]
    exact hG j _
  obtain ⟨z,hz⟩ := small_initial_segment reg (Set.range fun j => (d j).1)
    (mk_range_le.trans_lt size)
  obtain ⟨y,_,hy⟩ := above_on_row reg.aleph0_le (S := Set.univ) (mk_univ.trans (mk_ord_toType _)) z
  obtain ⟨j,hj⟩ := least_stabilises (fun j => (d j).2) (f z)
  obtain ⟨m,hm⟩ := (good j).2
  obtain ⟨n,hn⟩ := inc (hz _ (Set.mem_range_self (f := fun k => (d k).1) j))
  obtain ⟨l,hl⟩ := inc hy
  obtain ⟨i,hi,he⟩ := (good j).1 y (max m (max n l))
  obtain ⟨hmi,hni,hli⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hi)
  obtain ⟨k,hk,h1,h2⟩ := hj i ((hl i hli).trans_le he)
  exact (hm i hmi k hk ((hn i hni).trans h1)).not_ge h2

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

theorem bound_power (n : ℕ) (le : level (n+1) ≤ σ) (hρ : ρ < level (n+1)) (h : level n ^ ρ ≤ σ) :
    level (n+1) ^ ρ ≤ σ := by
  let V := Pt (level (n+1))
  let I := Pt ρ
  let U (b : V) := {f : I → V | ∀ i, f i < b}
  have each (b : V) : #(U b) ≤ σ := by
    let g (f : U b) (i : I) : Set.Iio b := ⟨f.val i,f.property i⟩
    have inj : Function.Injective g := by
      intro f f' eq
      exact Subtype.ext (funext fun i =>
        congrArg (fun x : Set.Iio b => x.val) (congrFun eq i))
    refine (mk_le_of_injective inj).trans ?_
    have hb : #(Set.Iio b) ≤ level n :=
      Order.lt_succ_iff.mp ((initial_lt b).trans_eq (level_succ n))
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (power_le_power_right hb).trans h
  have full : (⋃ b, U b) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr ?_
    apply above_image f
    rw [cof_toType,(reg_level_succ n).cof_ord,mk_ord_toType]
    exact hρ
  have bound := bounded_union ((level_infinite _).trans le)
    ((mk_ord_toType _).trans_le le) U each
  rw [full,mk_univ,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,
    mk_ord_toType,mk_ord_toType] at bound
  exact bound

theorem strings (hc : 𝔠 ≤ σ) {n : ℕ} (le : level n ≤ σ) :
    level n ^ ℵ₀ ≤ σ := by
  induction n with
  | zero =>
    have h : level 0 ≤ 2 ^ ℵ₀ := by
      simpa only [level,Nat.cast_zero,aleph_zero] using (cantor ℵ₀).le
    refine (power_le_power_right h).trans ?_
    rw [← power_mul,mul_eq_self le_rfl,two_power_aleph0]
    exact hc
  | succ n ih =>
    have lt : level n < level (n+1) :=
      (Order.lt_succ _).trans_eq (level_succ n).symm
    exact bound_power n le ((level_infinite _).trans_lt lt) (ih (lt.le.trans le))

theorem count {n k : ℕ} (hc : 𝔠 ≤ level n) (le : k ≤ n) :
    #(ℕ → Pt (level k)) < level (n+1) := by
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType,level_succ n]
  exact Order.lt_succ_iff.mpr (strings hc (level_mono le))

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Pt χ → VectorOn T} {d : VectorOn T}

theorem lower (reg : χ.IsRegular) (inf : ℵ₀ ≤ σ)
    (sm : #(ℕ → Pt σ) < χ) (inc : Rising f) (h : Exact f d) :
    ∃ k, ∀ n ≥ k, σ < Order.cof (Set.Iio (d n)) := by
  classical
  let _ := pt_nonempty inf
  choose p hp using fun n => short_net (I := Pt σ) (d n)
  choose s hs using fun x n => hp n (f x n)
  obtain ⟨x,hx⟩ := repeated reg sm s
  let b (n) := if Order.cof (Set.Iio (d n)) ≤ σ then p n (s x n) else f x n
  obtain ⟨a,ha⟩ := h.1 x
  have lo : Below b d := by
    refine ⟨a,fun n hn => ?_⟩
    dsimp only [b]
    split
    · rename_i e
      exact (hs x n (e.trans_eq (mk_ord_toType _).symm) (ha n hn)).2
    exact ha n hn
  obtain ⟨y,hy⟩ := h.2 b lo
  obtain ⟨z,yz,eq⟩ := hx y
  obtain ⟨k,hk⟩ := hy.trans (inc yz)
  obtain ⟨l,hl⟩ := h.1 z
  refine ⟨max k l,fun n hn => lt_of_not_ge fun e => ?_⟩
  have up := hk n (le_of_max_le_left hn)
  dsimp only [b] at up
  rw [ite_eq_left e,← eq] at up
  exact up.not_ge (hs z n (e.trans_eq (mk_ord_toType _).symm)
    (hl n (le_of_max_le_right hn))).1

theorem upper (reg : χ.IsRegular) (h : Exact f d) :
    ∃ k, ∀ n ≥ k, Order.cof (Set.Iio (d n)) ≤ χ := by
  classical
  obtain ⟨x⟩ := pt_nonempty reg.aleph0_le
  obtain ⟨k,hk⟩ := h.1 x
  have pick (n) : ∃ b : Pt (T n), (k ≤ n → b < d n) ∧
      (χ < Order.cof (Set.Iio (d n)) → ∀ i, f i n < d n → f i n < b) := by
    by_cases e : χ < Order.cof (Set.Iio (d n))
    · have tall : High.Tall (Order.succ χ) (d n) := Order.succ_le_of_lt e
      obtain ⟨b,bd,hb⟩ := tall.above (A := Set.range fun i => f i n)
        (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt (Order.lt_succ _)))
      exact ⟨b,fun _ => bd,fun _ i => hb _ (Set.mem_range_self i)⟩
    exact ⟨_,hk n,fun h => (e h).elim⟩
  choose b lo up using pick
  obtain ⟨i,l,hl⟩ := h.2 b ⟨k,lo⟩
  obtain ⟨m,hm⟩ := h.1 i
  exact ⟨max l m,fun n hn => le_of_not_gt fun e =>
    (hl n (le_of_max_le_left hn)).asymm (up n e i (hm n (le_of_max_le_right hn)))⟩

theorem ranks {k : ℕ} {f : Pt (level (k+1)) → VectorOn T} (hc : 𝔠 ≤ level k)
    (inc : Rising f) (h : Exact f d) :
    ∃ l, ∀ n ≥ l, Order.cof (Set.Iio (d n)) = level (k+1) := by
  obtain ⟨l,hl⟩ := lower (reg_level_succ _) (level_infinite _) (count hc le_rfl) inc h
  obtain ⟨m,hm⟩ := upper (reg_level_succ _) h
  refine ⟨max l m,fun n hn => le_antisymm (hm n (le_of_max_le_right hn)) ?_⟩
  exact (level_succ k).trans_le (Order.succ_le_of_lt (hl n (le_of_max_le_left hn)))

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

theorem depth {p : Pt τ} (reg : χ.IsRegular)
    (eq : Order.cof (Set.Iio p) = χ) : Depth p χ := by
  obtain ⟨S,co,sz⟩ := Order.exists_cof_eq (Set.Iio p)
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType χ).trans (sz.trans eq).symm)
  have step (i : Pt χ) (v : ∀ j, j < i → Set.Iio p) :
      ∃ d : Set.Iio p, (e i).val < d ∧ ∀ j (h : j < i), v j h < d := by
    let A := Set.range (fun j : Set.Iio i => v j.val j.property)
    have sm : #({(e i).val} ∪ A : Set (Set.Iio p)) < χ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le
        ((mk_singleton _).trans_lt (one_lt_aleph0.trans_le reg.aleph0_le))
        (mk_range_le.trans_lt (initial_lt i)))
    obtain ⟨d,hd⟩ := above_image (fun j : ({(e i).val} ∪ A : Set (Set.Iio p)) => j.val)
      (sm.trans_eq eq.symm)
    exact ⟨d,hd ⟨_,.inl rfl⟩,fun j h => hd ⟨_,.inr (Set.mem_range_self ⟨j,h⟩)⟩⟩
  choose G hG using step
  let v := wellFounded_lt.fix (C := fun _ : Pt χ => Set.Iio p) G
  have hv (i) : (e i).val < v i ∧ ∀ j < i, v j < v i := by
    rw [show v i = G i (fun j _ => v j) from WellFounded.fix_eq _ _ _]
    exact hG i _
  refine ⟨fun i => (v i).val,fun i j h => (hv j).2 i h,fun i => (v i).property,?_⟩
  intro a ha
  obtain ⟨x,hx,le⟩ := co ⟨a,ha⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have lt := (hv i).1
  rw [hi] at lt
  exact ⟨i,le.trans_lt lt⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
variable {f : Label → VectorOn T}

theorem strict (ht : ∀ n, (T n).IsRegular) (cof : TailCofinal f) :
    ∃ g : Label → VectorOn T, Rising g ∧ TailCofinal g := by
  choose hi up using fun x n => Windows.later_point (ht n).aleph0_le (f x n)
  choose t ht using fun x => cof (hi x)
  obtain ⟨p,mono,skip⟩ := Assignments.skipping t
  refine ⟨f ∘ p,fun x y xy => ?_,fun d => ?_⟩
  · obtain ⟨m,hm⟩ := ht (p x) (p y) (skip x y xy)
    exact ⟨m,fun n hn => (up _ n).trans_le (hm n hn)⟩
  obtain ⟨z,hz⟩ := cof d
  exact ⟨z,fun x hx => hz (p x) (hx.trans_le (mono.id_le x))⟩

structure Limit (f : Label → VectorOn T) (δ : Label) (χ : Cardinal.{0})
    (d : VectorOn T) : Prop where
  up : ∀ x < δ, Below (f x) d
  reaches : ∀ b, Below b d → ∃ x < δ, Below b (f x)
  deep : ∃ l, ∀ n ≥ l, Depth (d n) χ

theorem limits {k : ℕ} (hc : 𝔠 ≤ level k) (one : 1 ≤ k)
    (inc : Rising f) {δ : Label} (eq : Order.cof (Set.Iio δ) = level (k+1)) :
    ∃ d, Limit f δ (level (k+1)) d := by
  obtain ⟨a,mono,lo,co⟩ := depth (reg_level_succ _) eq
  let g := f ∘ a
  have rise : Rising g := fun _ _ xy => inc (mono xy)
  have roof : Roof g (f δ) := fun x => inc (lo x)
  have sm : #Stage < level (k+1) := (mk_ord_toType _).trans_lt
    ((level_mono one).trans_lt ((Order.lt_succ _).trans_eq (level_succ _).symm))
  obtain ⟨d,h⟩ := exact_bound (reg_level_succ k) sm (count hc one) rise roof
  obtain ⟨l,hl⟩ := ranks hc rise h
  refine ⟨d,fun x hx => ?_,fun b hb => ?_,l,fun n hn => depth (reg_level_succ _) (hl n hn)⟩
  · obtain ⟨i,hi⟩ := co x hx
    exact (inc hi).trans (h.1 i)
  obtain ⟨i,hi⟩ := h.2 b hb
  exact ⟨a i,lo i,hi⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High
variable {R G : ℕ → Cardinal.{0}} {W : High.Lists R G T}
variable {f : Label → VectorOn T} {δ : Label} {d : VectorOn T}

def Rich (W : High.Lists R G T) (u : Rules T) (δ : Label) (d : VectorOn T) : Prop :=
  ∀ g, Below g d → ∃ t < δ, ∃ l, ∀ n ≥ l, ∃ p ∈ W.atLevel t n,
    ClubTests.ClosedAt (u n) p ∧ g n < p ∧ p < d n

theorem between (E : Setting R G T) (cof : TailCofinal f) (hw : Guesses W)
    (u : Rules T) (x : Label) :
    ∃ t y l, ∀ n ≥ l, ∃ p ∈ W.atLevel t n,
      ClubTests.ClosedAt (u n) p ∧ f x n < p ∧ p < f y n := by
  obtain ⟨t,k,hk⟩ := hw (fun n p => max (u n p) (f x n))
  choose b hb using fun n => small_initial_segment (E.ht n) _ ((W.small t n).trans_lt
    ((E.rg n).trans (E.gt n)))
  obtain ⟨a,ha⟩ := cof b
  obtain ⟨y,ay⟩ := Windows.later_point theta_regular.aleph0_le a
  obtain ⟨j,hj⟩ := ha y ay
  refine ⟨t,y,max k j,fun n hn => ?_⟩
  obtain ⟨p,hp,h⟩ := hk n (le_of_max_le_left hn)
  obtain ⟨c,cp,_⟩ := (W.tall t n p hp).above (A := ∅) (by simp [(E.hg n).pos])
  exact ⟨p,hp,fun a ap => (max_lt_iff.mp (h a ap)).1,(max_lt_iff.mp (h c cp)).2,
    (hb n p hp).trans_le (hj n (le_of_max_le_right hn))⟩

theorem rich (E : Setting R G T) (cof : TailCofinal f) (hw : Guesses W)
    (u : Rules T) :
    ∃ c : Label → Label, ∀ ⦃δ χ d⦄, ClubTests.ClosedAt c δ → Limit f δ χ d →
      Rich W u δ d := by
  choose t y k hk using between E cof hw u
  refine ⟨fun x => max (t x) (y x),fun δ χ d cl hd g hg => ?_⟩
  obtain ⟨x,hx,j,hj⟩ := hd.reaches g hg
  obtain ⟨tx,yx⟩ := max_lt_iff.mp (cl x hx)
  obtain ⟨l,hl⟩ := hd.up _ yx
  refine ⟨_,tx,max (k x) (max j l),fun n hn => ?_⟩
  obtain ⟨kn,jn,ln⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hn)
  obtain ⟨p,hp,ok,lt,up⟩ := hk x n kn
  exact ⟨p,hp,ok,(hj n jn).trans lt,up.trans (hl n ln)⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

def At (A : Set (Pt τ)) (l : Pt τ → Pt τ) (p : Pt τ) : Set (Pt τ) :=
  {d ∈ A | l d < p ∧ p < d}

theorem finite {A : Set (Pt τ)} {l : Pt τ → Pt τ}
    (u : Pt τ → Pt χ) (inj : Set.InjOn u A)
    (cut : ∀ a ∈ A, ∀ d ∈ A, a < d → u a < u d → a < l d) (p : Pt τ) :
    #(At A l p) < ℵ₀ := by
  by_contra! big
  have le : typeLT (Pt ℵ₀) ≤ typeLT (At A l p) := by
    rw [type_toType]
    exact (ord_le_ord.mpr big).trans (ord_le_type _)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp le
  let v (i : Pt ℵ₀) := (e i).val
  obtain ⟨i⟩ := pt_nonempty (le_refl ℵ₀)
  obtain ⟨_,⟨x,rfl⟩,low⟩ := wellFounded_lt.has_min (Set.range fun j => u (v j))
    ⟨_,Set.mem_range_self i⟩
  obtain ⟨y,xy⟩ := Windows.later_point (le_refl ℵ₀) x
  have lt : v x < v y := e.map_rel_iff.mpr xy
  obtain ⟨hx,_,px⟩ := (e x).property
  obtain ⟨hy,yp,_⟩ := (e y).property
  have uv : u (v x) < u (v y) :=
    lt_of_le_of_ne (le_of_not_gt (low _ (Set.mem_range_self y))) fun eq =>
      lt.ne (inj hx hy eq)
  exact px.asymm ((cut _ hx _ hy lt uv).trans yp)

structure Bands (A : Set (Pt τ)) where
  l : Pt τ → Pt τ
  below : ∀ d ∈ A, l d < d
  few : ∀ p, #(At A l p) < ℵ₀

theorem bands (reg : χ.IsRegular) {A : Set (Pt τ)}
    (size : #A ≤ χ) (deep : ∀ d ∈ A, Depth d χ) : Nonempty (Bands A) := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ Pt χ) := size.trans_eq (mk_ord_toType χ).symm
  obtain ⟨i⟩ := pt_nonempty reg.aleph0_le
  let u (d : Pt τ) : Pt χ := if h : d ∈ A then e ⟨d,h⟩ else i
  have inj : Set.InjOn u A := by
    intro a ha b hb eq
    simp only [u,dite_eq_left ha,dite_eq_left hb] at eq
    exact congrArg Subtype.val (e.injective eq)
  have pick (d) : ∃ t, d ∉ A ∨ t < d ∧ ∀ a ∈ A, a < d → u a < u d → a < t := by
    by_cases h : d ∈ A
    · let B := {a ∈ A | a < d ∧ u a < u d}
      let w (a : B) : Set.Iio (u d) := ⟨_,a.property.2.2⟩
      have iw : Function.Injective w := fun a b eq =>
        Subtype.ext (inj a.property.1 b.property.1 (congrArg Subtype.val eq))
      obtain ⟨t,td,up⟩ := (deep d h).bounds reg
        ((mk_le_of_injective iw).trans_lt (initial_lt (u d))) Subtype.val
          (fun a => a.property.2.1)
      exact ⟨t,.inr ⟨td,fun a ha ad au => up ⟨a,ha,ad,au⟩⟩⟩
    exact ⟨d,.inl h⟩
  choose l h using pick
  have hl := fun d (hd : d ∈ A) => (h d).resolve_left (not_not.mpr hd)
  exact ⟨⟨l,fun d h => (hl d h).1,
    finite u inj (fun a ha d hd => (hl d hd).2 a ha)⟩⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High LocalRows

def Reads (F : Reading η χ) : Prop :=
  ∀ (r : Pt χ → Pt χ) i, ∃ e, ∀ a : ℕ → Pt χ, (∀ n, e < a n) →
    ∃ b, r b < e ∧ ∀ t, b ≤ t → t ≤ r b → ∀ n, ∃ k, F k (a n) t = i

theorem reads (he : ℵ₀ ≤ η) (hg : γ.IsRegular) (lt : ρ < γ) (unc : ℵ₀ < γ)
    (inf : ℵ₀ ≤ χ)
    (D : InitialParts.Assignment η γ χ) (L : Paint.Route ρ χ) :
    ∃ F : Reading η χ, Reads F := by
  obtain ⟨A,hA⟩ := Paint.labelling he D
  obtain ⟨w⟩ := pt_nonempty inf
  refine ⟨fun k p t => (Paint.read L A k p t).2,fun r i => ?_⟩
  obtain ⟨e,⟨deep,eq⟩,_,cl⟩ := hA i i r w
  refine ⟨e,fun a ha => ?_⟩
  choose k b bd ok using fun n => Paint.visits L A hg lt deep (a n) (ha n).le
  obtain ⟨c,ce,bc⟩ := deep.bounds hg (mk_nat.trans_lt unc) b bd
  refine ⟨c,cl _ ce,fun t ct tc n => ⟨k n,?_⟩⟩
  exact congrArg Prod.snd ((ok n t ((bc n).trans_le ct)
    (tc.trans_lt (cl _ ce))).trans eq)

theorem readings {J : ℕ → ℕ} (hj : StrictMono J) {m n : ℕ} (mn : m < n) :
    ∃ F : Reading (Upper J m) (Upper J n), Reads F := by
  have le : Upper J m ≤ Middle J n := level_mono (Nat.succ_le_succ (hj mn))
  have lt : Lower J n < Middle J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n)).symm
  have gt : Middle J n < Upper J n :=
    (Order.lt_succ _).trans_eq (level_succ (J n+1)).symm
  obtain ⟨D⟩ := InitialParts.split (level_infinite _) le (reg_level_succ (J n)) gt
  obtain ⟨U⟩ := ticks (J n+1)
  obtain ⟨C⟩ := Paint.lines (reg_level_succ _) (level_succ _) U
  obtain ⟨L⟩ := Paint.route C
  exact reads (level_infinite _) (reg_level_succ _) lt ((level_infinite _).trans_lt lt)
    (level_infinite _) D L

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

structure Degrees (χ τ : Cardinal.{0}) where
  step : Pt τ → Pt χ → Pt τ
  index : Pt τ → Pt τ → Pt χ
  low : ∀ d, Depth d χ → ∀ a, step d a < d
  up : ∀ d, Depth d χ → ∀ p < d, ∀ a, index d p ≤ a → p < step d a

theorem degrees (reg : χ.IsRegular) : Nonempty (Degrees χ τ) := by
  classical
  obtain ⟨w⟩ := pt_nonempty reg.aleph0_le
  have ex (d : Pt τ) : ∃ (v : Pt χ → Pt τ) (c : Pt τ → Pt χ),
      (Depth d χ → ∀ i, v i < d) ∧
      (Depth d χ → ∀ p < d, ∀ i, c p ≤ i → p < v i) := by
    by_cases h : Depth d χ
    · obtain ⟨a,inc,low,rise⟩ := h
      choose s hs using rise
      refine ⟨a,fun p => if e : p < d then s p e else w,fun _ => low,fun _ p hp i hi => ?_⟩
      simp only [dite_eq_left hp] at hi
      exact (hs p hp).trans_le (inc.monotone hi)
    exact ⟨fun _ => d,fun _ => w,fun e => (h e).elim,fun e => (h e).elim⟩
  choose v c low up using ex
  exact ⟨⟨v,c,low,up⟩⟩

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}

structure Lists (T : ℕ → Cardinal.{0}) where
  points : Label → ℕ → Set Label
  size : ∀ z j, #(points z j) ≤ T j
  cofinality : ∀ z j, ∀ δ ∈ points z j, Order.cof (Set.Iio δ) = T j

def Predict (D : Lists T) : Prop :=
  ∀ c : Label → Label, ∃ z, ∀ l, ∃ j ≥ l, ∃ δ ∈ D.points z j, ClubTests.ClosedAt c δ

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High
variable {R G : ℕ → Cardinal.{0}} {W : High.Lists R G T}
variable {f : Label → VectorOn T} {δ : Label} {d : VectorOn T}

theorem list {S : Set (Pt η)} (inf : ℵ₀ ≤ η) (size : #S ≤ ℵ₀) :
    ∃ r : ℕ → Pt η, ∀ i ∈ S, ∃ k, r k = i := by
  obtain ⟨a⟩ := pt_nonempty inf
  obtain ⟨e⟩ : Nonempty (S ↪ ℕ) := size.trans_eq mk_nat.symm
  refine ⟨Function.extend e Subtype.val (fun _ => a),fun i hi => ⟨e ⟨i,hi⟩,?_⟩⟩
  exact e.injective.extend_apply _ _ _

end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.LabelTest
open RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {T : ℕ → Cardinal.{0}}
open High
variable {J : ℕ → ℕ}

def Guessing (T : ℕ → Cardinal.{0}) : Prop := ∃ D : Lists T, Predict D

universe u
end Erdos1168.LabelTest
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

noncomputable abbrev size (s : ℕ) := level (s+2)

theorem increasing (hj : StrictMono J) : StrictMono (Upper J) := by
  intro j n jn
  have low : J j + 2 ≤ J n + 1 := Nat.succ_le_succ (hj jn)
  exact (level_mono low).trans_lt ((Order.lt_succ _).trans_eq (level_succ (J n+1)).symm)

theorem grow : StrictMono size := increasing (J := id) strictMono_id

theorem regular (s : ℕ) : (size s).IsRegular := reg_level_succ _

theorem uncountable (s : ℕ) : ℵ₀ < size s :=
  (level_infinite (s+1)).trans_lt ((Order.lt_succ _).trans_eq (level_succ _).symm)

theorem below_mu (δ : Label) : Order.cof (Set.Iio δ) < mu := by
  have co : IsCofinal (Set.univ : Set (Set.Iio δ)) :=
    fun a => ⟨a,Set.mem_univ _,le_rfl⟩
  have lt : Order.cof (Set.Iio δ) < theta :=
    (Order.cof_le co).trans_lt (mk_univ.trans_lt (initial_lt δ))
  have le : Order.cof (Set.Iio δ) ≤ mu := Order.lt_succ_iff.mp (lt.trans_eq theta_eq)
  apply lt_of_le_of_ne le
  intro eq
  have key := cof_ord_cof (typeLT (Set.Iio δ))
  rw [cof_type,eq] at key
  have low : mu.ord.cof = ℵ₀ := by
    rw [mu,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0]
  exact ((uncountable 0).trans (level_lt_mu 2)).ne (low.symm.trans key)

theorem place {δ : Label} {a : ℕ} (high : Tall (size a) δ) :
    ∃ s ≥ a, Order.cof (Set.Iio δ) = size s := by
  obtain ⟨i,hi⟩ := finite_index ((uncountable a).trans_le high) (below_mu δ)
  cases i with
  | zero =>
    have gt : level 1 < size a :=
      (level_mono (Nat.le_add_left 1 a)).trans_lt
        ((Order.lt_succ _).trans_eq (level_succ (a+1)).symm)
    exact (gt.not_ge (le_trans high hi.le)).elim
  | succ s =>
    have eq : Order.cof (Set.Iio δ) = size s := hi
    exact ⟨s,le_of_not_gt fun h => (grow h).not_ge (le_trans high eq.le),eq⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

theorem constant_cofinal :
    TailCofinal (show Label → VectorOn (fun _ => theta) from fun x _ => x) := by
  intro v
  obtain ⟨b,hb⟩ := countable_above theta_regular (mu_infinite.trans_lt mu_lt_theta) v
  exact ⟨b,fun y by' => ⟨0,fun n _ => (hb n).le.trans by'.le⟩⟩

theorem guess : LabelTest.Guessing size := by
  obtain ⟨W,hw⟩ := High.guesses (R := fun n => level (n+1)) (G := size)
    (T := fun _ => theta) (fun _ => theta_regular) (fun _ => level_infinite _)
    (fun n => level_succ (n+1)) (fun _ => (level_lt_mu _).trans mu_lt_theta)
    constant_cofinal
  let U (z : Label) (s : ℕ) := ⋃ a : Set.Iic s, W.atLevel z a.val
  let P (z s) := {δ ∈ U z s | Order.cof (Set.Iio δ) = size s}
  have sm (z s) : #(P z s) ≤ size s := by
    apply (mk_le_mk_of_subset (Set.sep_subset _ _)).trans
    refine bounded_union (uncountable s).le
      ((mk_set_le _).trans (mk_nat.trans_le (uncountable s).le)) _ (fun a => ?_)
    exact (W.small z a.val).trans
      (level_mono (Nat.succ_le_succ (Nat.le_succ_of_le a.property)))
  refine ⟨⟨P,sm,fun _ _ _ h => h.2⟩,fun u => ?_⟩
  obtain ⟨z,m,hm⟩ := hw (fun _ => u)
  refine ⟨z,fun l => ?_⟩
  obtain ⟨δ,hd,cl⟩ := hm _ (le_max_left m l)
  obtain ⟨s,hs,eq⟩ := place (W.tall _ _ _ hd)
  exact ⟨s,(le_max_right _ _).trans hs,δ,
    ⟨Set.mem_iUnion.mpr ⟨⟨_,hs⟩,hd⟩,eq⟩,cl⟩

theorem available {D : LabelTest.Lists size} (ok : LabelTest.Predict D) (L : Roster)
    (c : Label → Label) {Y : Set Label} (big : #Y = theta) (k : ℕ) :
    ∃ y ∈ Y, ∃ s ≥ k, ∃ z ∈ L.earlier s y, ∃ δ ∈ D.points z s,
      δ < y ∧ ClubTests.ClosedAt c δ := by
  obtain ⟨z,hz⟩ := ok c
  have sm : #(⋃ s, D.points z s) ≤ mu :=
    bounded_union mu_infinite (mk_nat.trans_le mu_infinite) _
      (fun s => (D.size z s).trans (level_lt_mu _).le)
  obtain ⟨a,ha⟩ := small_initial_segment theta_regular _ (sm.trans_lt mu_lt_theta)
  obtain ⟨y,hy,lt⟩ := above_full big (max z a)
  obtain ⟨zy,ay⟩ := max_lt_iff.mp lt
  obtain ⟨l,hl⟩ := L.ready z y zy
  obtain ⟨s,hs,δ,hd,cl⟩ := hz (max k l)
  exact ⟨y,hy,s,le_of_max_le_left hs,z,hl s (le_of_max_le_right hs),δ,hd,
    (ha δ (Set.mem_iUnion.mpr ⟨s,hd⟩)).trans ay,cl⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Tag (η τ : Cardinal.{0}) := Pt τ → Pt τ → Pt η

def Pass (S : Sheet ρ γ τ) (F : Tag η τ) (x y : Label) (p : Pt τ) (j : Pt η) : Prop :=
  p ∈ (S.P y).val ∧ F p (S.h x) = j ∧ S.test x y p

theorem same {S : Sheet ρ γ τ} {F : Tag η τ} {x y z : Label}
    {j k : Pt η} {r q p : Pt τ} (kj : k < j)
    (a : Pass S F x y r j) (b : Pass S F y z q k) (e : Pass S F x z p k) : p = q := by
  obtain ⟨hr,ar,dr,xr,_⟩ := a
  obtain ⟨hq,_,_,yq,onY⟩ := b
  obtain ⟨hp,ap,dp,xp,onX⟩ := e
  rcases lt_trichotomy p q with pq|eq|qp
  · obtain ⟨_,small,big⟩ := onY p hp pq
    rcases lt_trichotomy r p with lt|rfl|lt
    · exact (xr.asymm ((small r hr lt).trans dp)).elim
    · exact (kj.ne (ap.symm.trans ar)).elim
    exact (xp.asymm ((big r hr lt).trans dr)).elim
  · exact eq
  exact (yq.asymm (((onX q hq qp).1.trans xr).trans (S.above y r hr))).elim

variable {ρ' γ' τ' : Cardinal.{0}}
variable (A : Sheet ρ γ τ) (B : Sheet ρ' γ' τ')
variable (F : Tag η τ) (H : Tag η τ')
variable (I : Label → Pt τ → Pt τ' → Pt η) (v : Label → Pt η)

def arrow (x y : Label) : Prop :=
  v y < v x ∧ ∃ p q, Pass A F x y p (v y) ∧ Pass B H x y q (v y) ∧ I y p q = v x

theorem triangle {x y z : Label} (a : arrow A B F H I v x y)
    (b : arrow A B F H I v y z) (e : arrow A B F H I v x z) : False := by
  obtain ⟨ji,_,_,a₁,a₂,_⟩ := a
  obtain ⟨kj,_,_,b₁,b₂,by'⟩ := b
  obtain ⟨_,_,_,e₁,e₂,ex⟩ := e
  rw [same kj a₁ b₁ e₁,same kj a₂ b₂ e₂] at ex
  exact ji.ne (by'.symm.trans ex)

def graph : Graphs Label where
  edge _ x y := arrow A B F H I v x y ∨ arrow A B F H I v y x
  symm _ _ _ h := Or.symm h
  safe _ _ _ _ h k l := by
    rcases h with h|h <;> rcases k with k|k <;> rcases l with l|l
    · exact triangle A B F H I v h k l
    · exact (k.1.trans h.1).asymm l.1
    · exact triangle A B F H I v l k h
    · exact triangle A B F H I v l h k
    · exact triangle A B F H I v h l k
    · exact triangle A B F H I v k l h
    · exact (h.1.trans k.1).asymm l.1
    · exact triangle A B F H I v k h l

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open ListColumns (ListAt)
variable (S : Sheet ρ γ τ) (X : Set Label)

def part (b : Pt τ) (C D : ListAt ρ τ) (t : Pt τ) : Set Label :=
  {x | Request S X b C D x ∧ S.h x = t}

def pool : Set (Set Label) :=
  ⋃ b, ⋃ C : S.D.menu b, ⋃ D : S.D.menu b, Set.range (part S X b C.val D.val)

theorem pool_size (ht : τ.IsRegular) : #(pool S X) ≤ τ := by
  refine bounded_union ht.aleph0_le (mk_ord_toType _).le _ (fun b =>
    bounded_union ht.aleph0_le (S.D.short b).le _ (fun _ =>
      bounded_union ht.aleph0_le (S.D.short b).le _ (fun _ => ?_)))
  exact mk_range_le.trans_eq (mk_ord_toType _)

theorem in_pool {b : Pt τ} {C D : ListAt ρ τ}
    (hC : C ∈ S.D.menu b) (hD : D ∈ S.D.menu b) (t : Pt τ) :
    part S X b C D t ∈ pool S X :=
  Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨⟨C,hC⟩,Set.mem_iUnion.mpr
    ⟨⟨D,hD⟩,Set.mem_range_self t⟩⟩⟩

def Closed (u : Pt τ → Pt τ) : Prop :=
  ∀ b, ∀ C ∈ S.D.menu b, ∀ D ∈ S.D.menu b, (∃ t, #(part S X b C D t) = theta) →
    ∃ t, #(part S X b C D t) = theta ∧ t < u b

theorem close (ht : τ.IsRegular) : ∃ u, Closed S X u := by
  choose v hv using fun b (C : S.D.menu b) =>
    collect ht (S.D.short b) S.h (fun D => fun x => #(part S X b C.val D.val (S.h x)) = theta)
  choose u hu using fun b => small_initial_segment ht (Set.range (v b))
    (mk_range_le.trans_lt (S.D.short b))
  refine ⟨u,fun b C hc D hd ok => ?_⟩
  obtain ⟨t,big⟩ := ok
  obtain ⟨x,_,eq⟩ := mk_ne_zero_iff.mp (theta_regular.pos.trans_eq big.symm).ne'
  obtain ⟨z,hz,lt⟩ := hv b ⟨C,hc⟩ ⟨D,hd⟩ ⟨x,eq.symm ▸ big⟩
  exact ⟨_,hz,lt.trans (hu b _ (Set.mem_range_self _))⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open ListColumns (ListAt)
variable (S : Sheet ρ γ τ) (X : Set Label)

def original (y : Label) (b : Pt τ) : Set Label :=
  {x ∈ X | b < S.h x ∧ S.fits x y ∧ S.fits y x}

def Many (y : Label) : Prop := ∀ b, #(original S X y b) = theta

theorem many (ht : ∀ n, (T n).IsRegular) (B : Prepared W)
    {X : Set Label} (full : #X = theta) (y : Label) :
    ∃ m, ∀ n ≥ m, Many (B.S n) X y := by
  obtain ⟨A,sub,big,m,ok⟩ := uniform_start
    (D := fun x n => (B.S n).fits x y ∧ (B.S n).fits y x)
    full (fun x _ => B.checks x y)
  obtain ⟨k,hk⟩ := B.cofinal.projections big
  refine ⟨max m k,fun n hn b => ?_⟩
  obtain ⟨mn,kn⟩ := max_le_iff.mp hn
  obtain ⟨t,bt⟩ := Windows.later_point (ht n).aleph0_le b
  apply le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _))
  exact (hk n kn t).symm.trans_le (mk_le_mk_of_subset
    (fun x h => ⟨sub h.1,bt.trans_le h.2,ok n mn x h.1⟩))

theorem request (lt : τ < theta) {y : Label} (ok : Many S X y) (b : Pt τ) :
    ∃ x ∈ original S X y b, ∃ t,
      #(part S X b (S.D.stamp (cut (S.P x) b)) (S.D.stamp (cut (S.P y) b)) t) = theta := by
  let C (x) : S.D.menu b := ⟨S.D.stamp (cut (S.P x) b),S.D.listed _ _⟩
  obtain ⟨c,hc⟩ := Holes.full_fibre (ok b) C ((S.D.short b).trans lt)
  obtain ⟨t,ht⟩ := Holes.full_fibre hc S.h ((mk_ord_toType _).trans_lt lt)
  obtain ⟨x,⟨hx,xe⟩,_⟩ := mk_ne_zero_iff.mp (theta_regular.pos.trans_eq ht.symm).ne'
  refine ⟨x,hx,t,le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _)) ?_⟩
  apply ht.symm.trans_le
  apply mk_le_mk_of_subset
  rintro w ⟨⟨⟨hw,bw,_,fit⟩,we⟩,eq⟩
  have same : S.D.stamp (cut (S.P x) b) = S.D.stamp (cut (S.P w) b) :=
    congrArg Subtype.val (xe.trans we.symm)
  rw [same]
  exact ⟨⟨hw,bw,S.D.covers _,fun r hr p hp => fit r hr p (S.D.sub _ _ hp)⟩,eq⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open ListColumns (ListAt)
variable (S : Sheet ρ γ τ) (X : Set Label)
variable (F : LocalRows.Reading η τ)

def Ready (j : Pt η) (v : Pt τ → Pt τ) : Prop :=
  ∀ y, Many S X y → ∀ c ∈ (S.P y).val, ClubTests.ClosedAt v c →
    ∃ A ∈ pool S X, #A = theta ∧ ∀ x ∈ A, x ∈ X ∧ ∃ k, Pass S (F k) x y c j

theorem ready (ht : τ.IsRegular) (lt : τ < theta) (rg : ρ < γ)
    (L : LocalRows.Lands F) (j : Pt η) : ∃ v, Ready S X F j v := by
  obtain ⟨u,hu⟩ := close S X ht
  choose v farther closed visit using L u j
  refine ⟨v,fun y ok c hc good => ?_⟩
  obtain ⟨a,ac,above⟩ := (S.high y c hc).above ((S.P y).property.trans_lt rg)
  let t := max a (S.d y c)
  have tc : t < c := max_lt ac (S.below y c hc)
  have dp := good t tc
  obtain ⟨k,s,sd,okF⟩ := visit t c dp
  let b := max t s
  have bd : b < v t := max_lt (farther t) sd
  obtain ⟨x,⟨_,_,hxy,_⟩,big⟩ := request S X lt ok b
  let C := S.D.stamp (cut (S.P x) b)
  let D := S.D.stamp (cut (S.P y) b)
  have hC : C ∈ S.D.menu b := S.D.listed _ _
  have hD : D ∈ S.D.menu b := S.D.listed _ _
  obtain ⟨w,full,low⟩ := hu b C hC D hD big
  refine ⟨_,in_pool S X hC hD w,full,?_⟩
  rintro z ⟨⟨hz,bz,inc,clear⟩,eq⟩
  have zd := (eq.trans_lt low).trans (closed t b bd)
  refine ⟨hz,k,hc,okF _ ((le_max_right _ _).trans_lt bz) zd,
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt bz),zd.trans dp,?_⟩
  intro p hp pc
  have pb : p < b := (above p hp pc).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨pb.trans bz,fun r hr rp => hxy p hp r (S.D.sub _ _
      (inc (show r ∈ (cut (S.P z) b).val from ⟨hr,rp.trans pb⟩))) rp,
    fun r hr pr => clear r hr p (S.D.covers (cut (S.P y) b) ⟨hp,pb⟩) pr⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
variable (B : Prepared W) (m : ℕ)
variable (F : ∀ n, m < n → LocalRows.Reading η (T n))

def Joint (X : Set Label) (j : Pt η) (u : Rules T) : Prop :=
  ∀ n (mn : m < n) y, Many (B.S n) X y →
    ∀ p ∈ ((B.S n).P y).val, ClubTests.ClosedAt (u n) p →
    ∃ A ∈ pool (B.S n) X, #A = theta ∧
      (∀ x ∈ A, x ∈ X ∧ ∃ k, Pass (B.S n) (F n mn k) x y p j) ∧
      ∀ r (nr : n < r), Plenty (B.S r) A y →
        ∀ q ∈ ((B.S r).P y).val, ClubTests.ClosedAt (u r) q →
          ∃ x ∈ A, ∃ k, Pass (B.S r) (F r (mn.trans nr) k) x y q j

theorem clubs (E : Setting R G T) (inc : StrictMono T) (small : ∀ n, T n < theta)
    (land : ∀ n h, LocalRows.Lands (F n h)) (X : Set Label) (j : Pt η) :
    ∃ u, Joint B m F X j u := by
  have step (n) : ∃ u, ∀ h : m < n, Ready (B.S n) X (F n h) j u := by
    by_cases h : m < n
    · obtain ⟨v,hv⟩ := ready (B.S n) X (F n h) (E.ht n) (small n) (E.rg n) (land n h) j
      exact ⟨v,fun _ => hv⟩
    exact ⟨id,fun e => (h e).elim⟩
  choose v hv using step
  choose w hw using fun A => LocalRows.rules B m F E land A j
  choose a ha using fun n => High.combine (k := n+1) E.ht
    (fun r nr => (pool_size (B.S n) X (E.ht n)).trans_lt (inc nr))
    (fun A => w A.val)
  obtain ⟨b,hb⟩ := High.combine (k := 0) E.ht
    (fun r _ => mk_nat.trans_lt ((E.inf r).trans_lt ((E.rg r).trans (E.gt r)))) a
  refine ⟨fun n p => max (v n p) (b n p),fun n mn y ok p hp cp => ?_⟩
  obtain ⟨A,hA,big,passes⟩ := hv n mn y ok p hp
    (fun t ht => (max_lt_iff.mp (cp t ht)).1)
  refine ⟨A,hA,big,passes,fun r nr enough q hq cq => ?_⟩
  have cb : ClubTests.ClosedAt (b r) q := fun t ht => (max_lt_iff.mp (cq t ht)).2
  have cw := ha n r nr q (hb r (Nat.zero_le _) q cb n) ⟨A,hA⟩
  obtain ⟨x,hx,k,col,tests⟩ := hw A r (mn.trans nr) y enough q hq cw
  exact ⟨x,hx,k,hq,col,tests⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Link (T : ℕ → Cardinal.{0}) :=
  ∀ n r, Pt (T n) → Pt (T r) → Prop

def Linked (A : Region T) (Q : Link T) : Prop :=
  ∃ l, ∀ n ≥ l, ∀ p ∈ A n, ∃ a, ∀ r ≥ a, ∀ q ∈ A r, Q n r p q

def good (B : Prepared W) (u : Rules T) (y : Label) : Region T :=
  fun n => {p ∈ ((B.S n).P y).val | ClubTests.ClosedAt (u n) p}

variable (B : Prepared W) (m : ℕ)
variable (F : ∀ n, m < n → LocalRows.Reading η (T n))

def both (X : Set Label) (j : Pt η) (y : Label) : Link T :=
  fun n r p q => ∃ (mn : m < n) (nr : n < r), ∃ x ∈ X, ∃ k l,
    Pass (B.S n) (F n mn k) x y p j ∧ Pass (B.S r) (F r (mn.trans nr) l) x y q j

theorem linked (ht : ∀ n, (T n).IsRegular) {X : Set Label} (big : #X = theta)
    {j : Pt η} {u : Rules T} (joint : Joint B m F X j u) (y : Label) :
    Linked (good B u y) (both B m F X j y) := by
  obtain ⟨l,hl⟩ := many ht B big y
  refine ⟨max (m+1) l,fun n hn p hp => ?_⟩
  have mn : m < n := Nat.succ_le_iff.mp (le_of_max_le_left hn)
  obtain ⟨A,_,full,left,right⟩ :=
    joint n mn y (hl n (le_of_max_le_right hn)) p hp.1 hp.2
  obtain ⟨a,ha⟩ := plenty ht B full y
  refine ⟨max (n+1) a,fun r hr q hq => ?_⟩
  have nr : n < r := Nat.succ_le_iff.mp (le_of_max_le_left hr)
  obtain ⟨x,hx,t,pass⟩ := right r nr (ha r (le_of_max_le_right hr)) q hq.1 hq.2
  obtain ⟨mem,k,first⟩ := left x hx
  exact ⟨mn,nr,x,mem,k,t,first,pass⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

def Unbounded (A : Region T) (w : ∀ n, Pt (T n) → Pt χ) : Prop :=
  ∃ l, ∀ n ≥ l, ∀ b, ∃ p ∈ A n, b ≤ w n p

theorem pair {A S : Region T} {Q : Link T} {w : ∀ n, Pt (T n) → Pt χ}
    {F : LocalRows.Reading η χ} (read : LabelTest.Reads F)
    (reg : χ.IsRegular) (unc : ℵ₀ < χ) (links : Linked S Q)
    (sub : ∀ n, A n ⊆ S n) (big : Unbounded A w) (i : Pt η) :
    ∃ n r, ∃ p ∈ A n, ∃ q ∈ A r, Q n r p q ∧ ∃ k, F k (w r q) (w n p) = i := by
  obtain ⟨l,hl⟩ := links
  obtain ⟨d,hd⟩ := big
  let n := max l d
  choose p hp ge using hd n (le_max_right _ _)
  choose a ha using fun b => hl n (le_max_left _ _) (p b) (sub _ (hp b))
  obtain ⟨z,hz⟩ := LabelTest.repeated reg (mk_nat.trans_lt unc) a
  choose t high eq using hz
  let r := max d (a z)
  let s (b) := w n (p (t b))
  obtain ⟨e,he⟩ := read s i
  obtain ⟨v,ev⟩ := Windows.later_point reg.aleph0_le e
  obtain ⟨q,hq,vq⟩ := hd r (le_max_left _ _) v
  obtain ⟨b,_,hits⟩ := he (fun _ => w r q) (fun _ => ev.trans_le vq)
  have lt : a (t b) ≤ r := (eq b).trans_le (le_max_right _ _)
  exact ⟨n,r,p (t b),hp _,q,hq,ha _ r lt q (sub r hq),
    hits (s b) ((high b).le.trans (ge _)) le_rfl 0⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open LabelTest
variable {A : Region T}
variable (H : ∀ n, Degrees χ (T n)) (C : ∀ n, LabelTest.Bands (A n))

def eligible (S : Region T) (d : VectorOn T) : Region T :=
  fun n => {p ∈ S n | d n ∈ At (A n) (C n).l p}

theorem indices {u : Rules T} {d : VectorOn T} {δ y : Label}
    (B : Prepared W) (inf : ℵ₀ ≤ χ) (dy : δ < y)
    (points : LabelTest.Rich W u δ d)
    (active : ∃ l, ∀ n ≥ l, d n ∈ A n ∧ Depth (d n) χ) :
    Unbounded (eligible C (good B u y) d) (fun n => (H n).index (d n)) := by
  obtain ⟨l,hl⟩ := active
  let S := eligible C (good B u y) d
  let hit (n : ℕ) (b : Pt χ) := ∃ p ∈ S n, b ≤ (H n).index (d n) p
  obtain ⟨a⟩ := pt_nonempty inf
  have pick (n) : ∃ b, (∀ c, hit n c) ∨ ¬ hit n b := by
    by_cases h : ∀ c, hit n c
    · exact ⟨a,.inl h⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,.inr hb⟩
  choose b hb using pick
  let g (n) := max ((C n).l (d n)) ((H n).step (d n) (b n))
  have low : Below g d := ⟨l,fun n hn => max_lt ((C n).below _ (hl n hn).1)
    ((H n).low _ (hl n hn).2 _)⟩
  obtain ⟨t,td,k,hk⟩ := points g low
  obtain ⟨m,hm⟩ := B.ready t y (td.trans dy)
  refine ⟨max l (max k m),fun n hn => (hb n).resolve_right (not_not.mpr ?_)⟩
  obtain ⟨ln,kn,mn⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hn)
  obtain ⟨p,hp,cl,lo,up⟩ := hk n kn
  obtain ⟨cut,above⟩ := max_lt_iff.mp lo
  exact ⟨p,⟨⟨hm n mn hp,cl⟩,(hl n ln).1,cut,up⟩,le_of_not_gt fun h =>
    above.asymm ((H n).up _ (hl n ln).2 _ up _ h.le)⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
open LabelTest
variable {A : Region T}
variable (H : ∀ n, Degrees χ (T n)) (C : ∀ n, LabelTest.Bands (A n))

def offer (F : LocalRows.Reading η χ)
    (n r : ℕ) (p : Pt (T n)) (q : Pt (T r)) : Set (Pt η) :=
  ⋃ a : At (A n) (C n).l p, ⋃ b : At (A r) (C r).l q,
    Set.range fun k => F k ((H r).index b.val q) ((H n).index a.val p)

theorem few (F : LocalRows.Reading η χ)
    (n r : ℕ) (p : Pt (T n)) (q : Pt (T r)) :
    #(offer H C F n r p q) ≤ ℵ₀ :=
  bounded_union le_rfl ((C n).few p).le _ (fun _ =>
    bounded_union le_rfl ((C r).few q).le _ (fun _ => mk_range_le.trans_eq mk_nat))

theorem read {u : Rules T} {d : VectorOn T} {δ y : Label}
    {F : LocalRows.Reading η χ} {Q : Link T}
    (B : Prepared W) (reg : χ.IsRegular) (unc : ℵ₀ < χ)
    (reads : Reads F) (dy : δ < y) (points : LabelTest.Rich W u δ d)
    (active : ∃ l, ∀ n ≥ l, d n ∈ A n ∧ Depth (d n) χ)
    (links : Linked (good B u y) Q) (i : Pt η) :
    ∃ n r p q, Q n r p q ∧ i ∈ offer H C F n r p q := by
  have sub (n) : eligible C (good B u y) d n ⊆ good B u y n := fun _ h => h.1
  obtain ⟨n,r,p,hp,q,hq,both,k,hk⟩ :=
    pair reads reg unc links sub (indices H C B reg.aleph0_le dy points active) i
  exact ⟨n,r,p,q,both,Set.mem_iUnion.mpr ⟨⟨d n,hp.2⟩,
    Set.mem_iUnion.mpr ⟨⟨d r,hq.2⟩,k,hk⟩⟩⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Offers (η : Cardinal.{0}) (T : ℕ → Cardinal.{0}) :=
  Label → ∀ n r, Pt (T n) → Pt (T r) → Set (Pt η)

def Cheap (O : Offers η T) : Prop :=
  ∀ y n r p q, #(O y n r p q) ≤ ℵ₀

def Covers (B : Prepared W) (D : LabelTest.Lists size) (L : Roster)
    (c : Rules T → Label → Label) (s : ℕ) (O : Offers η T) : Prop :=
  ∀ u y, ∀ z ∈ L.earlier s y, ∀ δ ∈ D.points z s,
    δ < y → ClubTests.ClosedAt (c u) δ →
    ∀ Q, Linked (good B u y) Q → ∀ i, ∃ n r p q, Q n r p q ∧ i ∈ O y n r p q

theorem assemble (B : Prepared W) (D : LabelTest.Lists size) (L : Roster)
    {c : Rules T → Label → Label} (s : ℕ)
    (valid : ∀ δ, Order.cof (Set.Iio δ) = size s →
      ∃ d : VectorOn T, (∃ m, ∀ n ≥ m, Depth (d n) (size s)) ∧
        ∀ u, ClubTests.ClosedAt (c u) δ → LabelTest.Rich W u δ d)
    {F : LocalRows.Reading η (size s)} (reads : LabelTest.Reads F) :
    ∃ O : Offers η T, Cheap O ∧ Covers B D L c s O := by
  classical
  choose d deep high using valid
  let P (y : Label) := ⋃ z : L.earlier s y, D.points z.val s
  have sm (y) : #(P y) ≤ size s :=
    bounded_union (uncountable s).le ((L.small s y).trans (level_mono (Nat.le_add_right _ _)))
      _ (fun z => D.size _ _)
  let Z (y) := {δ ∈ P y | Order.cof (Set.Iio δ) = size s}
  let w (y) (n) (z : Z y) := d z.val z.property.2 n
  let A (y) (n) := {p ∈ Set.range (w y n) | Depth p (size s)}
  have small (y n) : #(A y n) ≤ size s :=
    (mk_le_mk_of_subset (Set.sep_subset _ _)).trans (mk_range_le.trans
      ((mk_le_mk_of_subset (Set.sep_subset _ _)).trans (sm y)))
  let C (y n) := Classical.choice (LabelTest.bands (regular s) (small y n) (fun _ h => h.2))
  let H (n) := Classical.choice (LabelTest.degrees (τ := T n) (regular s))
  refine ⟨fun y => offer H (C y) F,fun y => few H (C y) F,
    fun u y z hz δ hd dy cl Q link i => ?_⟩
  have eq := D.cofinality _ _ _ hd
  have mem : δ ∈ P y := Set.mem_iUnion.mpr ⟨⟨z,hz⟩,hd⟩
  apply read H (C y) B (regular s) (uncountable s) reads dy (high δ eq u cl) _ link i
  obtain ⟨m,hm⟩ := deep δ eq
  exact ⟨m,fun n hn => ⟨⟨⟨⟨δ,mem,eq⟩,rfl⟩,hm n hn⟩,hm n hn⟩⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

abbrev Select (η : Cardinal.{0}) (T : ℕ → Cardinal.{0}) :=
  ℕ → Label → ∀ n r, Pt (T n) → Pt (T r) → Pt η

theorem number (inf : ℵ₀ ≤ η) (O : ℕ → Offers η T) (small : ∀ s, Cheap (O s)) :
    ∃ I : Select η T, ∀ s y n r p q, ∀ i ∈ O s y n r p q, ∃ a, I a y n r p q = i := by
  have sm (y n r p q) : #(⋃ s, O s y n r p q) ≤ ℵ₀ :=
    bounded_union le_rfl mk_nat.le _ (fun s => small s y n r p q)
  choose f hf using fun y n r p q => LabelTest.list inf (sm y n r p q)
  exact ⟨fun a y n r p q => f y n r p q a,fun s y n r p q i hi =>
    hf y n r p q i (Set.mem_iUnion.mpr ⟨s,hi⟩)⟩

def Complete (B : Prepared W) (I : Select η T) : Prop :=
  ∀ (u : Rules T) (Y : Set Label), #Y = theta → ∀ Q : Label → Link T,
    (∀ y ∈ Y, Linked (good B u y) (Q y)) →
    ∀ i, ∃ y ∈ Y, ∃ n r p q, Q y n r p q ∧ ∃ a, I a y n r p q = i

theorem select {B : Prepared W} {D : LabelTest.Lists size} {L : Roster}
    {c : Rules T → Label → Label} (inf : ℵ₀ ≤ η) (pred : LabelTest.Predict D)
    (ok : ∃ l, ∀ s ≥ l, ∃ O : Offers η T, Cheap O ∧ Covers B D L c s O) :
    ∃ I : Select η T, Complete B I := by
  obtain ⟨l,hl⟩ := ok
  have step (s) : ∃ O : Offers η T, Cheap O ∧ (l ≤ s → Covers B D L c s O) := by
    by_cases h : l ≤ s
    · obtain ⟨O,sm,cov⟩ := hl s h
      exact ⟨O,sm,fun _ => cov⟩
    exact ⟨fun _ _ _ _ _ => ∅,by simp [Cheap],fun e => (h e).elim⟩
  choose O sm cov using step
  obtain ⟨I,hI⟩ := number inf O sm
  refine ⟨I,fun u Y big Q links i => ?_⟩
  obtain ⟨y,hy,s,ls,z,hz,δ,hd,dy,cl⟩ := available pred L (c u) big l
  obtain ⟨n,r,p,q,h,hit⟩ := cov s ls u y z hz δ hd dy cl (Q y) (links y hy) i
  exact ⟨y,hy,n,r,p,q,h,hI s y n r p q i hit⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

theorem menus (E : Setting R G T) (hc : 𝔠 < mu)
    {f : Label → VectorOn T} (inc : LabelTest.Rising f)
    (cof : TailCofinal f) (hw : Guesses W) (B : Prepared W) (m : ℕ) :
    ∃ I : Select (size m) T, Complete B I := by
  obtain ⟨D,pred⟩ := guess
  obtain ⟨L,_⟩ := roster_exists
  choose c spec using LabelTest.rich E cof hw
  refine select (B := B) (L := L) (c := c) (regular m).aleph0_le pred ?_
  obtain ⟨k,hk⟩ := exists_level hc
  refine ⟨max (m+1) k,fun s hs => ?_⟩
  obtain ⟨ms,ks⟩ := max_le_iff.mp hs
  obtain ⟨F,hF⟩ := LabelTest.readings (J := id) strictMono_id (Nat.succ_le_iff.mp ms)
  refine assemble B D L s ?_ hF
  intro δ eq
  have le : 𝔠 ≤ level (s+1) := hk.trans (level_mono (ks.trans (Nat.le_succ _)))
  obtain ⟨d,hd⟩ := LabelTest.limits le (Nat.succ_pos _) inc eq
  exact ⟨d,hd.deep,fun u cl => spec u cl hd⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}
variable (B : Prepared W) (m : ℕ)
variable (F : ∀ n, m < n → LocalRows.Reading η (T n))
variable (I : Select η T) (v : Label → Pt η)

def family (n r : ℕ) (mn : m < n) (nr : n < r) (a k l : ℕ) : Graphs Label :=
  graph (B.S n) (B.S r) (F n mn k) (F r (mn.trans nr) l)
    (fun y => I a y n r) v

theorem hit (E : Setting R G T) (inc : StrictMono T) (small : ∀ n, T n < theta)
    (land : ∀ n h, LocalRows.Lands (F n h)) (complete : Complete B I)
    {X : Set Label} {i j : Pt η} (ji : j < i)
    (hi : #(sectionAt X v i) = theta) (hj : #(sectionAt X v j) = theta) :
    ∃ n r, ∃ (mn : m < n) (nr : n < r), ∃ a k l, ¬ (family B m F I v n r mn nr a k l).Free X := by
  obtain ⟨u,hu⟩ := clubs B m F E inc small land (sectionAt X v i) j
  have all := linked B m F E.ht hi hu
  obtain ⟨y,⟨hy,vy⟩,n,r,p,q,⟨mn,nr,x,⟨hx,vx⟩,k,l,hp,hq⟩,a,eq⟩ :=
    complete u _ hj (both B m F (sectionAt X v i) j) (fun y _ => all y) i
  refine ⟨n,r,mn,nr,a,k,l,fun free => free x hx y hy 0 (.inl ?_)⟩
  change v y = j at vy
  change v x = i at vx
  exact ⟨vy.trans_lt (ji.trans_eq vx.symm),p,q,vy.symm ▸ hp,vy.symm ▸ hq,eq.trans vx.symm⟩

end Erdos1168.TwoLevels
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.TwoLevels
open High RowTests
variable {η ρ γ τ χ σ : Cardinal.{0}}
variable {R G T : ℕ → Cardinal.{0}}
variable {W : High.Lists R G T} {J : ℕ → ℕ}

theorem negative (hj : StrictMono J) (E : Setting (Lower J) (Middle J) (Upper J))
    (hc : 𝔠 < mu) : ¬ CardinalCountableColorRamsey theta := by
  intro hp
  obtain ⟨f,inc,cof⟩ := LabelTest.strict E.ht E.hf
  obtain ⟨W,hw⟩ := High.guesses E.ht E.inf (fun n => level_succ (J n)) E.gt cof
  obtain ⟨B⟩ := prepare E W
  have ok (m) : ∃ I : Select (Upper J m) (Upper J), Complete B I :=
    menus E hc inc cof hw B (J m)
  choose I goodI using ok
  have existsF (m n) (h : m < n) :
      ∃ F : LocalRows.Reading (Upper J m) (Upper J n), LocalRows.Lands F :=
    LocalRows.at_level hj h
  choose F lands using existsF
  let v (m) (x : Label) := E.f x m
  let K := {t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) // t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2}
  let _ : Nonempty K := ⟨⟨((0,1,2),(0,0,0)),Nat.zero_lt_one,Nat.lt_succ_self _⟩⟩
  let graphs (t : K) :=
    family B t.val.1.1 (F t.val.1.1) (I t.val.1.1) (v t.val.1.1) t.val.1.2.1 t.val.1.2.2
      t.property.1 t.property.2 t.val.2.1 t.val.2.2.1 t.val.2.2.2
  obtain ⟨X,big,free⟩ := Paint.common hp graphs
  obtain ⟨m,hm⟩ := E.hf.projections big
  have sm : ∀ n, Upper J n < theta := fun _ => (level_lt_mu _).trans mu_lt_theta
  have rows := High.higher (sm m) (hm m le_rfl)
  obtain ⟨b⟩ := pt_nonempty (E.ht m).aleph0_le
  obtain ⟨j,_,hY⟩ := rows b
  obtain ⟨a,ja⟩ := Windows.later_point (E.ht m).aleph0_le j
  obtain ⟨i,ai,hX⟩ := rows a
  obtain ⟨n,r,mn,nr,d,k,l,bad⟩ := hit B m (F m) (I m) (v m) E (increasing hj)
    sm (lands m) (goodI m) (ja.trans_le ai) hX hY
  exact bad (free ⟨((m,n,r),(d,k,l)),mn,nr⟩)

end Erdos1168.TwoLevels
end

open Cardinal Ordinal SimpleGraph Erdos1168.Base

namespace Erdos1168

theorem erdos_1168 : ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1)) := by
  apply transfer_negative
  intro hp
  have hc := continuum_small hp
  rw [mk_set,mk_nat,two_power_aleph0] at hc
  obtain ⟨B,h,_⟩ := all_factors (hc.trans mu_lt_theta)
  obtain ⟨J,hj,off,onB⟩ := High.sequence h hp
  obtain ⟨E⟩ := High.setting h hj off onB
  exact TwoLevels.negative hj E hc hp

end Erdos1168

end
end ErdosCountablePartition1168

theorem Conjectures.Erdos.P1168 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open Cardinal Ordinal in
open scoped Cardinal Ordinal in
let CardinalCountableColorRamsey (κ : Cardinal.{0}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧ #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1);
¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))
)) := by
  exact ErdosCountablePartition1168.Erdos1168.erdos_1168.{0}
