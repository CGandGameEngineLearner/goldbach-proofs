import Mathlib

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

open Cardinal Ordinal in
open scoped Cardinal Ordinal in
def CardinalCountableColorRamsey.{u} (κ : Cardinal.{u}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧ #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1)


section
open Cardinal Ordinal
namespace Erdos1168.Base

abbrev Pt (κ : Cardinal.{0}) := κ.ord.ToType

variable {κ θ : Cardinal.{0}}

theorem pt_ord : (#(Pt κ)).ord = typeLT (Pt κ) := by
  rw [type_toType, mk_ord_toType]

theorem initial_lt (x : Pt κ) : #(Set.Iio x) < κ :=
  (mk_Iio_lt x pt_ord).trans_eq (mk_ord_toType κ)

theorem closed_initial_lt (hκ : ℵ₀ ≤ κ) (x : Pt κ) : #(Set.Iic x) < κ :=
  (mk_Iic_lt x pt_ord (hκ.trans_eq (mk_ord_toType κ).symm)).trans_eq (mk_ord_toType κ)

theorem above_small {A : Type} [LinearOrder A] {S : Set A}
    (h : #S < Order.cof A) : ∃ a : A, ∀ b ∈ S, b < a := by
  by_contra! h'
  exact h.not_ge (Order.cof_le (s := S) h')

theorem above_image {A I : Type} [LinearOrder A] (f : I → A)
    (h : #I < Order.cof A) : ∃ a : A, ∀ i, f i < a := by
  obtain ⟨a, ha⟩ := above_small (mk_range_le (f := f) |>.trans_lt h)
  exact ⟨a, fun i => ha _ ⟨i, rfl⟩⟩

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base
variable {θ : Cardinal.{0}} {A : Type}

theorem small_union {I : Type} (hθ : θ.IsRegular) (hI : #I < θ)
    (F : I → Set A) (hF : ∀ i, #(F i) < θ) : #(⋃ i, F i) < θ := by
  have hib : #I < θ.ord.cof := hI.trans_eq hθ.cof_ord.symm
  exact (mk_iUnion_le F).trans_lt
    (mul_lt_of_lt hθ.aleph0_le hI (iSup_lt_of_lt_cof_ord hib hF))

theorem small_initial_segment (hθ : θ.IsRegular) (T : Set (Pt θ)) (hT : #T < θ) :
    ∃ b : Pt θ, ∀ a ∈ T, a < b := by
  apply above_small
  rwa [cof_toType, hθ.cof_ord]

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base

noncomputable abbrev theta : Cardinal.{0} := ℵ_ (ω + 1)

theorem theta_regular : theta.IsRegular := by
  rw [theta, ← succ_aleph]
  exact isRegular_succ (aleph0_le_aleph _)

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base
variable {A B I V : Type} {ν : Cardinal.{0}}

theorem bounded_union (hν : ℵ₀ ≤ ν) (hI : #I ≤ ν)
    (S : I → Set V) (hS : ∀ i, #(S i) ≤ ν) : #(⋃ i, S i) ≤ ν := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    exact (mk_iUnion_le S).trans ((mul_le_mul' hI (ciSup_le hS)).trans_eq (mul_eq_self hν))

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

noncomputable abbrev mu : Cardinal.{0} := ℵ_ ω

noncomputable abbrev level (n : ℕ) : Cardinal.{0} := ℵ_ (n : Ordinal)

theorem theta_eq : theta = Order.succ mu := (succ_aleph _).symm

theorem mu_infinite : ℵ₀ ≤ mu := aleph0_le_aleph _

theorem level_infinite (n : ℕ) : ℵ₀ ≤ level n := aleph0_le_aleph _

theorem level_mono : Monotone level := fun _ _ h =>
  aleph_le_aleph.mpr (Nat.cast_le.mpr h)

theorem level_lt_mu (n : ℕ) : level n < mu :=
  aleph_lt_aleph.mpr (natCast_lt_omega0 _)

theorem mu_le {c : Cardinal.{0}} (h : ∀ n, level n ≤ c) : mu ≤ c := by
  rw [mu, aleph_limit isSuccLimit_omega0]
  let _ : Nonempty (Set.Iio (ω : Ordinal.{0})) := ⟨⟨0, omega0_pos⟩⟩
  apply ciSup_le
  intro a
  obtain ⟨n, hn⟩ := lt_omega0.mp a.property
  rw [hn]
  exact h n

theorem exists_level {c : Cardinal.{0}} (h : c < mu) : ∃ n, c ≤ level n := by
  by_contra! hn
  exact h.not_ge (mu_le fun n => (hn n).le)

abbrev Slot := Σ n : ℕ, Pt (level n)

theorem slot_size : mu ≤ #Slot := by
  rw [mk_sigma]
  apply mu_le
  intro n
  exact (mk_ord_toType _).symm.trans_le (Cardinal.le_sum _ n)

def slots (n : ℕ) : Set Slot := {s | s.1 ≤ n}

theorem slots_le (n : ℕ) : #(slots n) ≤ level n := by
  let S := fun i : Set.Iic n => Set.range (fun x : Pt (level i.val) => (⟨i.val, x⟩ : Slot))
  have hsub : slots n ⊆ ⋃ i, S i := by
    rintro ⟨i, a⟩ hi
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, a, rfl⟩
  apply (mk_le_mk_of_subset hsub).trans
  have hi : #(Set.Iic n) ≤ level n :=
    (mk_set_le _).trans (mk_nat.trans_le (level_infinite _))
  apply bounded_union (level_infinite n) hi
  intro i
  exact mk_range_le.trans ((mk_ord_toType _).trans_le (level_mono i.property))

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

abbrev Label := Pt theta

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

theorem mu_lt_theta : mu < theta := (Order.lt_succ _).trans_eq theta_eq.symm

theorem pt_nonempty {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) : Nonempty (Pt κ) := by
  apply mk_ne_zero_iff.mp
  rw [mk_ord_toType]
  exact (aleph0_pos.trans_le h).ne'

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base

theorem slice_sets {U : Set Label} (h : #U ≤ mu) :
    ∃ T : ℕ → Set Label, Monotone T ∧ (∀ n, #(T n) ≤ level n) ∧ (⋃ n, T n) = U := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (h.trans slot_size)
  let T (n : ℕ) := (Subtype.val : U → Label) '' (e ⁻¹' slots n)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro m n hmn
    rintro x ⟨i, hi, rfl⟩
    exact ⟨i, (show (e i).1 ≤ m from hi).trans hmn, rfl⟩
  · intro n
    exact mk_image_le.trans ((mk_preimage_of_injective e _ e.injective).trans (slots_le n))
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, i, _, rfl⟩
      exact i.property
    · intro hx
      let i : U := ⟨x, hx⟩
      exact ⟨(e i).1, i, show (e i).1 ≤ (e i).1 from le_rfl, rfl⟩

end Erdos1168.Base
end

section
open Cardinal Ordinal Combinatorics
namespace Erdos1168.Base

theorem level_succ (n : ℕ) : level (n + 1) = Order.succ (level n) := by
  rw [level, level, Nat.cast_succ, succ_aleph]

theorem reg_level_succ (n : ℕ) : (level (n + 1)).IsRegular := by
  rw [level_succ]
  exact isRegular_succ (level_infinite n)

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base

structure Roster where
  earlier : ℕ → Label → Set Label
  small : ∀ j c, #(earlier j c) ≤ level j
  below : ∀ j c, earlier j c ⊆ Set.Iio c
  ready : ∀ a c, a < c → ∃ m, ∀ j, m ≤ j → a ∈ earlier j c

def Roster.Transitive (L : Roster) :=
  ∀ j c, ∀ b ∈ L.earlier j c, L.earlier j b ⊆ L.earlier j c

theorem roster_exists : ∃ L : Roster, L.Transitive := by
  have aux (c : Label) := slice_sets (Order.lt_succ_iff.mp ((initial_lt c).trans_eq theta_eq))
  choose A hA ha he using aux
  let Small (j : ℕ) (c : Label) := {S : Set Label // S ⊆ Set.Iio c ∧ #S ≤ level j}
  have sub (c : Label) (j : ℕ) : A c j ⊆ Set.Iio c := by
    intro x hx
    rw [← he c]
    exact Set.mem_iUnion.mpr ⟨j,hx⟩
  let step (j : ℕ) (c : Label) (f : ∀ b, b < c → Small j b) : Small j c :=
    ⟨A c j ∪ ⋃ b : A c j, (f b (sub c j b.property)).val, by
      constructor
      · intro x hx
        rcases hx with hx | hx
        · exact sub c j hx
        obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
        have hbc : b.val < c := sub c j b.property
        exact lt_trans ((f b hbc).property.1 hb) hbc
      · apply (mk_union_le _ _).trans
        exact (add_le_add (ha c j)
          (bounded_union (level_infinite j) (ha c j) _
            (fun b => (f b (sub c j b.property)).property.2))).trans_eq
              (add_eq_self (level_infinite j))⟩
  let S := fun j => wellFounded_lt.fix (C := Small j) (step j)
  let U (j : ℕ) (c : Label) := (S j c).val
  have eq (j c) : U j c = A c j ∪ ⋃ b : A c j, U j b.val := by
    have e : S j c = step j c (fun b _ => S j b) := WellFounded.fix_eq _ _ c
    exact congrArg Subtype.val e
  have ready (a c) (h : a < c) : ∃ m, ∀ j, m ≤ j → a ∈ U j c := by
    have hv : a ∈ ⋃ j, A c j := by rwa [he]
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hv
    refine ⟨m, fun j hj => ?_⟩
    rw [eq]
    exact .inl (hA c hj hm)
  refine ⟨⟨U,fun j c => (S j c).property.2,fun j c => (S j c).property.1,ready⟩,?_⟩
  intro j
  change ∀ c, ∀ b ∈ U j c, U j b ⊆ U j c
  intro c
  refine (wellFounded_lt (α := Label)).induction
    (C := fun d : Label => ∀ b ∈ U j d, U j b ⊆ U j d) c ?_
  · intro c ih b hb x hx
    rw [eq] at hb ⊢
    right
    rcases hb with hb | hb
    · exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hb
    have hdc : d.val < c := sub c j d.property
    exact Set.mem_iUnion.mpr ⟨d,ih d.val hdc _ hd hx⟩

end Erdos1168.Base
end

section
open Cardinal Ordinal
namespace Erdos1168.Base.EHR

def ClosedAt {V : Type} [LinearOrder V] (u : V → V) (d : V) : Prop :=
  ∀ x, x < d → u x < d

end Erdos1168.Base.EHR
end

section
open Cardinal Ordinal
namespace Erdos1168.Base.EHR.Club
variable {V I : Type} [LinearOrder V] [WellFoundedLT V]

theorem exists_floor (u : I → V → V) (x : V) :
    ∃ y ≤ x, (∀ i, ClosedAt (u i) y) ∧
      ∀ z ≤ x, (∀ i, ClosedAt (u i) z) → z ≤ y := by
  let B := {b | ∀ z ≤ x, (∀ i, ClosedAt (u i) z) → z ≤ b}
  have hn : B.Nonempty := ⟨x,fun _ h _ => h⟩
  let y := wellFounded_lt.min B hn
  refine ⟨y,le_of_not_gt (wellFounded_lt.not_lt_min B (show x ∈ B from fun _ h _ => h)),
    ?_,wellFounded_lt.min_mem B hn⟩
  intro i a ha
  have nh : a ∉ B := fun h => wellFounded_lt.not_lt_min B h ha
  change ¬ ∀ z ≤ x, (∀ i, ClosedAt (u i) z) → z ≤ a at nh
  push Not at nh
  obtain ⟨z,hz,hu,haz⟩ := nh
  have hy : y ∈ B := wellFounded_lt.min_mem B hn
  exact (hu i a haz).trans_le (hy z hz hu)

variable [LinearOrder I]

noncomputable def project (i : I) (u : Set.Iio i → V → V) (x : V) : V :=
  (exists_floor u x).choose

theorem project_le (i : I) (u : Set.Iio i → V → V) (x : V) :
    project i u x ≤ x := (exists_floor u x).choose_spec.1

theorem project_closed (i : I) (u : Set.Iio i → V → V) (x : V) :
    ∀ j, ClosedAt (u j) (project i u x) := (exists_floor u x).choose_spec.2.1

theorem le_project {x z : V} (i : I) (u : Set.Iio i → V → V)
    (hz : z ≤ x) (hc : ∀ j, ClosedAt (u j) z) :
    z ≤ project i u x := (exists_floor u x).choose_spec.2.2 z hz hc

noncomputable def past (u : I → V → V) (i : I) (x : V) : V :=
  project i (fun j => u j.val) x

theorem past_le (u : I → V → V) (i : I) (x : V) : past u i x ≤ x :=
  project_le _ _ _

theorem past_closed (u : I → V → V) {i j : I} (h : j < i) (x : V) :
    ClosedAt (u j) (past u i x) := project_closed i (fun k => u k.val) x ⟨j,h⟩

theorem past_anti (u : I → V → V) (x : V) : Antitone fun i => past u i x :=
  fun i j hij => le_project i (fun k => u k.val) (past_le u j x)
    (fun k => past_closed u (k.property.trans_le hij) x)

theorem settles [Nonempty I] (u : I → V → V) (x : V) :
    ∃ i, ∀ j, i ≤ j → past u j x = past u i x := by
  let B := Set.range fun i => past u i x
  have hn : B.Nonempty := Set.range_nonempty _
  have hb : wellFounded_lt.min B hn ∈ B := wellFounded_lt.min_mem B hn
  obtain ⟨i,hi⟩ := hb
  exact ⟨i,fun j hij => le_antisymm (past_anti u x hij)
    (hi.trans_le (WellFoundedLT.min_le (show past u j x ∈ B from ⟨j,rfl⟩)))⟩

end Erdos1168.Base.EHR.Club
end

section
open Cardinal Ordinal
namespace Erdos1168
universe u

abbrev Points (κ : Cardinal.{u}) := κ.ord.ToType

variable {V : Type u} [LinearOrder V]

structure Layers (V : Type u) [LinearOrder V] where
  edge : ℕ → V → V → Prop
  lt : ∀ ⦃i x y⦄, edge i x y → x < y
  safe : ∀ ⦃i x y z⦄, edge i x y → edge i y z → edge i x z → False

namespace Layers
variable (P : Layers V)

def Hits : Prop :=
  ∀ A : Set V, #A = #V → ∃ x ∈ A, ∃ y ∈ A, ∃ i, P.edge i x y

def joined (x y : V) (i : ℕ) : Prop := P.edge i x y ∨ P.edge i y x

noncomputable def first (r : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ i, r i then Nat.find h + 1 else 0

noncomputable def colour : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => first (P.joined x y), by
    intro x y
    exact congrArg first (funext fun _ => propext or_comm)⟩

theorem nonzero {i x y} (h : P.edge i x y) : P.colour s(x, y) ≠ 0 := by
  classical
  change first (P.joined x y) ≠ 0
  rw [first, dite_eq_left (show ∃ j, P.joined x y j from ⟨i, .inl h⟩)]
  exact Nat.succ_ne_zero _

theorem of_colour {i x y} (h : P.colour s(x, y) = i + 1) : P.joined x y i := by
  classical
  change first (P.joined x y) = i + 1 at h
  unfold first at h
  split at h
  · rename_i he
    rw [← Nat.succ.inj h]
    exact Nat.find_spec he
  · exact (Nat.succ_ne_zero _ h.symm).elim

theorem no_triangle {i x y z} (hxy : P.joined x y i)
    (hxz : P.joined x z i) (hyz : P.joined y z i) : False := by
  rcases hxy with a | a <;> rcases hxz with b | b <;> rcases hyz with c | c
  · exact P.safe a c b
  · exact P.safe b c a
  · exact lt_asymm (P.lt a) ((P.lt c).trans (P.lt b))
  · exact P.safe b a c
  · exact P.safe a b c
  · exact lt_asymm (P.lt b) ((P.lt c).trans (P.lt a))
  · exact P.safe c b a
  · exact P.safe c a b

theorem negative {κ : Cardinal.{u}} {Q : Layers (Points κ)} (h : Q.Hits) :
    ¬ CardinalCountableColorRamsey κ := by
  intro hr
  rcases hr Q.colour with ⟨A, hA, hc⟩ | ⟨i, x, y, z, _, _, _, hxy, hxz, hyz⟩
  · obtain ⟨x, hx, y, hy, i, he⟩ := h A (hc.trans (mk_ord_toType κ).symm)
    exact Q.nonzero he (hA x hx y hy (Q.lt he).ne)
  · exact Q.no_triangle (Q.of_colour hxy) (Q.of_colour hxz) (Q.of_colour hyz)

end Layers
end Erdos1168
end

section
open Cardinal Ordinal
namespace Erdos1168
universe u v

theorem ramsey_transfer {κ : Cardinal.{u}} {θ : Cardinal.{v}}
    (h : Cardinal.lift.{v} κ = Cardinal.lift.{u} θ) (hκ : CardinalCountableColorRamsey κ) :
    CardinalCountableColorRamsey θ := by
  obtain ⟨e⟩ := (Cardinal.lift_mk_eq' (α := Points κ) (β := Points θ)).mp (by
    unfold Points
    rwa [mk_ord_toType, mk_ord_toType])
  intro col
  rcases hκ (col ∘ Sym2.map e) with ⟨A, hA, hcard⟩ |
    ⟨i, x, y, z, hxy, hxz, hyz, a, b, c⟩
  · refine .inl ⟨e '' A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hA x hx y hy (fun he => hne (congrArg e he))
    · have he := Cardinal.lift_mk_eq'.mpr ⟨Equiv.Set.image e A e.injective⟩
      rw [hcard, h] at he
      exact Cardinal.lift_inj.mp he.symm
  · exact .inr ⟨i, e x, e y, e z, e.injective.ne hxy, e.injective.ne hxz,
      e.injective.ne hyz, a, b, c⟩

theorem transfer_negative
    (h : ¬ CardinalCountableColorRamsey.{0} (ℵ_ (ω + 1))) :
    ¬ CardinalCountableColorRamsey.{u} (ℵ_ (ω + 1)) := by
  intro hr
  apply h
  refine ramsey_transfer ?_ hr
  simp only [lift_aleph, Ordinal.lift_add, Ordinal.lift_one, Ordinal.lift_omega0]

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

abbrev Digit (i : ℕ) := Pt (level (i + 1))

structure Rows where
  val : Label → ∀ i, Digit i
  tail : ∀ ⦃x z⦄, x < z → ∃ m, ∀ i ≥ m, val x i < val z i

theorem rows_exist : Nonempty Rows := by
  classical
  obtain ⟨L, _⟩ := roster_exists
  let R := ∀ i, Digit i
  have step (z : Label) (p : ∀ x, x < z → R) (i : ℕ) :
      ∃ d : Digit i, ∀ x : L.earlier i z, p x.val (L.below i z x.property) i < d := by
    apply above_image
    change #(L.earlier i z) < Order.cof (level (i + 1)).ord.ToType
    rw [cof_toType, (reg_level_succ i).cof_ord, level_succ]
    exact (L.small i z).trans_lt (Order.lt_succ _)
  choose f hf using step
  let v := wellFounded_lt.fix (C := fun _ : Label => R) f
  refine ⟨v, ?_⟩
  intro x z hx
  obtain ⟨m, hm⟩ := L.ready x z hx
  refine ⟨m, fun i hi => ?_⟩
  have eqn : v z = f z (fun y _ => v y) := WellFounded.fix_eq _ _ _
  rw [eqn]
  exact hf z (fun y _ => v y) i ⟨x, hm i hi⟩

namespace Rows
variable (F : Rows)
end Rows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

theorem above_full {A : Set Label} (h : #A = theta) (z : Label) : ∃ y ∈ A, z < y := by
  by_contra! hno
  exact (closed_initial_lt theta_regular.aleph0_le z).not_ge
    (h.symm.trans_le (mk_le_mk_of_subset (fun x hx => hno x hx)))

namespace Rows
variable (F : Rows)
end Rows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u

def bitLayers {V : Type} [LinearOrder V] (f : V → ℕ → Bool) : Layers V where
  edge i x y := x < y ∧ f x i ≠ f y i
  lt _ _ _ h := h.1
  safe i x y z a b c := by
    have hx := a.2
    have hy := b.2
    have hz := c.2
    cases ex : f x i <;> cases ey : f y i <;> cases ez : f z i <;>
      simp_all

theorem under_continuum (hc : theta ≤ 𝔠) :
    ¬ CardinalCountableColorRamsey.{u} (ℵ_ (ω + 1)) := by
  apply transfer_negative
  have hle : #Label ≤ #(ℕ → Bool) := by
    rw [mk_ord_toType, mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat, mk_bool]
    exact hc
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  apply Layers.negative (Q := bitLayers f)
  intro A hA
  have ha : #A = theta := hA.trans (mk_ord_toType _)
  obtain ⟨x, hx⟩ := mk_ne_zero_iff.mp
    ((aleph0_pos.trans_le theta_regular.aleph0_le).trans_eq ha.symm).ne'
  obtain ⟨y, hy, hxy⟩ := above_full ha x
  have hn : ∃ i, f x i ≠ f y i := by
    by_contra! hn
    exact hxy.ne (f.injective (funext hn))
  obtain ⟨i, hi⟩ := hn
  exact ⟨x, hx, y, hy, i, hxy, hi⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V : Type} [LinearOrder V]

theorem Layers.thin (P : Layers V) (hr : CardinalCountableColorRamsey theta)
    (hV : #V = theta) :
    ∃ C : Set V, #C = theta ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ i, ¬ P.edge i x y := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType theta).trans hV.symm)
  rcases hr (P.colour ∘ Sym2.map e) with ⟨A, ha, hA⟩ |
      ⟨i, x, y, z, _, _, _, hxy, hxz, hyz⟩
  · refine ⟨e '' A, (Cardinal.mk_image_eq e.injective).trans hA, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ i he
    exact P.nonzero he (ha x hx y hy (fun h => (P.lt he).ne (congrArg e h)))
  · exact (P.no_triangle (P.of_colour hxy) (P.of_colour hxz) (P.of_colour hyz)).elim

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {I : Type} {P : I → Type} {C : Set Label}

theorem past_small_fibres (hi : #I ≤ mu) (hp : ∀ i, #(P i) ≤ mu)
    (f : Label → ∀ i, P i) (C : Set Label) :
    ∃ t, ∀ z ∈ C, t < z → ∀ i, #{v ∈ C | f v i = f z i} = theta := by
  classical
  let T (i) (a : P i) := {v ∈ C | f v i = a}
  let B (i) (a : P i) := if #(T i a) ≤ mu then T i a else ∅
  have bound (i) (a : P i) : #(B i a) ≤ mu := by
    unfold B
    split
    · assumption
    simp
  let U := ⋃ i, ⋃ a, B i a
  have small : #U ≤ mu := bounded_union mu_infinite hi _
    (fun i => bounded_union mu_infinite (hp i) _ (bound i))
  obtain ⟨t,ht⟩ := small_initial_segment theta_regular U (small.trans_lt mu_lt_theta)
  refine ⟨t,fun z hz htz i => le_antisymm ((mk_set_le _).trans_eq (mk_ord_toType _)) ?_⟩
  by_contra! h
  have h' : #(T i (f z i)) ≤ mu := Order.lt_succ_iff.mp
    (h.trans_eq theta_eq)
  have hz' : z ∈ B i (f z i) := by
    rw [show B i (f z i) = _ from ite_eq_left h']
    exact ⟨hz,rfl⟩
  exact htz.asymm (ht _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨_,hz'⟩⟩))

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {ρ : Cardinal.{0}}

theorem bounded_power (n : ℕ) (hρ : ρ < level (n+1)) (h : level n ^ ρ ≤ mu) :
    level (n+1) ^ ρ ≤ mu := by
  let V := Pt (level (n+1))
  let I := Pt ρ
  let U (b : V) := {f : I → V | ∀ i, f i < b}
  have each (b : V) : #(U b) ≤ mu := by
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
  have bound := bounded_union mu_infinite
    ((mk_ord_toType _).trans_le (level_lt_mu (n+1)).le) U each
  rw [full,mk_univ,mk_arrow,Cardinal.lift_id,Cardinal.lift_id,
    mk_ord_toType,mk_ord_toType] at bound
  exact bound

theorem finite_power (hρ : ℵ₀ ≤ ρ) (hw : (2 : Cardinal.{0}) ^ ρ < theta)
    (n : ℕ) : level n ^ ρ ≤ mu := by
  have small {c : Cardinal.{0}} (hc : c ≤ ρ) : c ^ ρ ≤ mu := by
    refine (power_le_power_right (hc.trans (cantor ρ).le)).trans ?_
    rw [← power_mul,mul_eq_self hρ]
    exact Order.lt_succ_iff.mp (hw.trans_eq theta_eq)
  induction n with
  | zero =>
    apply small
    simpa only [level,Nat.cast_zero,aleph_zero] using hρ
  | succ n ih =>
    rcases le_or_gt (level (n+1)) ρ with hn|hn
    · exact small hn
    exact bounded_power n hn ih

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V I : Type} [LinearOrder V] [Countable I] {A : Set V}

theorem pair_transfer (hr : CardinalCountableColorRamsey theta) (ha : #A = theta)
    (P Q R : I → V → V → Prop)
    (join : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z →
      P i x y → Q i y z → R i x z) :
    ∃ C ⊆ A, #C = theta ∧ ∀ x ∈ C, ∀ z ∈ C, x < z →
      ∀ i, P i x z → Q i x z → R i x z := by
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat I
  let fail (n : ℕ) (x y : A) :=
    x < y ∧ ∃ i, code i = n ∧ P i x y ∧ Q i x y ∧ ¬ R i x y
  have safe (n) (x y z : A) (h : fail n x y) (k : fail n y z) (l : fail n x z) :
      False := by
    obtain ⟨hxy,i,hi,hp,_⟩ := h
    obtain ⟨hyz,j,hj,_,hq,_⟩ := k
    obtain ⟨_,t,ht,_,_,hn⟩ := l
    obtain rfl := hcode (hj.trans hi.symm)
    obtain rfl := hcode (ht.trans hi.symm)
    exact hn (join _ _ x.property _ y.property _ z.property hxy hyz hp hq)
  let L : Layers A := ⟨fail,fun _ _ _ h => h.1,fun _ _ _ _ => safe _ _ _ _⟩
  obtain ⟨B,hb,h⟩ := L.thin hr ha
  refine ⟨Subtype.val '' B,Set.image_subset_iff.mpr (fun x _ => x.property),
    (mk_image_eq Subtype.val_injective).trans hb,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ hxz i hp hq
  by_contra hn
  exact h x hx z hz (code i) ⟨hxz,i,rfl,hp,hq,hn⟩

variable {T : Type} [Countable T] {U : Type}
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u

structure Graphs (V : Type) where
  edge : ℕ → V → V → Prop
  symm : ∀ ⦃i x y⦄, edge i x y → edge i y x
  safe : ∀ ⦃i x y z⦄, edge i x y → edge i y z → edge i x z → False

variable {V : Type} {X : ℕ → Type}

def Graphs.Free (G : Graphs V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, ¬ G.edge i x y

theorem graph_products (hr : CardinalCountableColorRamsey theta)
    (G : ∀ n, Graphs (X n)) (f : Label → ∀ n, X n)
    {A : Set Label} (ha : #A = theta) :
    ∃ C ⊆ A, #C = theta ∧ ∀ n, (G n).Free ((fun x => f x n) '' C) := by
  let T (p : ℕ × ℕ) (x y : Label) := (G p.1).edge p.2 (f x p.1) (f y p.1)
  obtain ⟨C,hsub,hc,h⟩ := pair_transfer hr ha T T (fun i x y => ¬ T i x y)
    (fun i _ _ _ _ _ _ _ _ h k => (G i.1).safe h k)
  refine ⟨C,hsub,hc,fun n => ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ i he
  rcases lt_trichotomy x y with ht | rfl | ht
  · exact h x hx y hy ht (n,i) he he he
  · exact (G n).safe he he he
  have e := (G n).symm he
  exact h y hy x hx ht (n,i) e e e

variable [∀ n, Preorder (X n)]

def TailCofinal (f : Label → ∀ n, X n) : Prop :=
  ∀ b : ∀ n, X n, ∃ t, ∀ x, t < x → ∃ m, ∀ n ≥ m, b n ≤ f x n

theorem TailCofinal.projections {f : Label → ∀ n, X n} (hf : TailCofinal f)
    {A : Set Label} (ha : #A = theta) :
    ∃ m, ∀ n ≥ m, ∀ b : X n, #{x ∈ A | b ≤ f x n} = theta := by
  classical
  by_contra! hn
  have bad (n) : ∃ b : X n,
      ∀ d : X n, #{x ∈ A | d ≤ f x n} ≠ theta → #{x ∈ A | b ≤ f x n} < theta := by
    by_cases h : ∃ d : X n, #{x ∈ A | d ≤ f x n} ≠ theta
    · obtain ⟨b,hb⟩ := h
      exact ⟨b,fun _ _ => lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType _)) hb⟩
    obtain ⟨z⟩ := mk_ne_zero_iff.mp ((mk_ord_toType theta).trans_ne theta_regular.pos.ne')
    exact ⟨f z n,fun d e => (h ⟨d,e⟩).elim⟩
  choose b hb using bad
  obtain ⟨t,ht⟩ := hf b
  let I := {n | #{x ∈ A | b n ≤ f x n} < theta}
  have hI : #I ≤ mu := (mk_set_le _).trans (mk_nat.trans_le mu_infinite)
  have hs : #(⋃ n : I, {x ∈ A | b n.val ≤ f x n.val}) ≤ mu := by
    apply bounded_union mu_infinite hI
    intro n
    exact Order.lt_succ_iff.mp (theta_eq ▸ n.property)
  obtain ⟨w,hw⟩ := small_initial_segment theta_regular _ (hs.trans_lt mu_lt_theta)
  obtain ⟨x,hx,hx'⟩ := above_full ha (max t w)
  obtain ⟨htx,hwx⟩ := max_lt_iff.mp hx'
  obtain ⟨m,hm⟩ := ht x htx
  obtain ⟨n,hn,d,hd⟩ := hn m
  have hi : n ∈ I := hb n d hd
  exact hwx.asymm (hw x (Set.mem_iUnion.mpr ⟨⟨n,hi⟩,hx,hm n hn⟩))

def Graphs.CofinalFree [Preorder V] (G : Graphs V) : Prop :=
  ∃ S, G.Free S ∧ ∀ b, ∃ x ∈ S, b ≤ x

theorem eventually_free (hr : CardinalCountableColorRamsey theta)
    (G : ∀ n, Graphs (X n)) {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ n ≥ m, (G n).CofinalFree := by
  obtain ⟨C,_,hc,h⟩ := graph_products hr G f
    (A := Set.univ) (mk_univ.trans (mk_ord_toType theta))
  obtain ⟨m,hm⟩ := hf.projections hc
  refine ⟨m,fun n hn => ⟨_,h n,fun b => ?_⟩⟩
  have hp := theta_regular.pos.trans_eq (hm n hn b).symm
  obtain ⟨x,hx,hb⟩ := mk_ne_zero_iff.mp hp.ne'
  exact ⟨_,⟨x,hx,rfl⟩,hb⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V W : Type} {σ τ : Cardinal.{0}}

def Graphs.pull (G : Graphs V) (f : W → V) : Graphs W where
  edge i a b := G.edge i (f a) (f b)
  symm _ _ _ h := G.symm h
  safe _ _ _ _ a b c := G.safe a b c

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {σ τ : Cardinal.{0}}

abbrev GridOrder (σ τ : Cardinal.{0}) := Pt τ ×ₗ Pt σ

theorem grid_small (ht : τ.IsRegular) (hlt : σ < τ) (v : GridOrder σ τ) :
    #(Set.Iio v) < τ := by
  have le (w : Set.Iio v) : (ofLex w.val).1 ≤ (ofLex v).1 := by
    rcases Prod.Lex.lt_iff.mp w.property with h | h
    · exact h.le
    exact h.1.le
  let f (w : Set.Iio v) : Set.Iic (ofLex v).1 × Pt σ :=
    (⟨(ofLex w.val).1,le w⟩,(ofLex w.val).2)
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply ofLex.injective
    have h := congrArg Prod.snd e
    exact Prod.ext (congrArg (fun w => w.1.val) e) h
  apply lt_of_le_of_lt (mk_le_of_injective inj)
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
  exact mul_lt_of_lt ht.aleph0_le (closed_initial_lt ht.aleph0_le _) hlt

theorem grid_choice (ht : τ.IsRegular) (hlt : σ < τ)
    (S : Pt σ → Set (Pt τ)) (unbounded : ∀ i b, ∃ c ∈ S i, b < c)
    (q : Pt σ → Pt τ → Pt τ) :
    ∃ f : Pt σ → Pt τ → Pt τ, (∀ i a, f i a ∈ S i ∧ a ≤ f i a) ∧
      ∀ i a j b, a < b ∨ (a = b ∧ i < j) → q i (f i a) < f j b := by
  have step (v : GridOrder σ τ) (g : ∀ w, w < v → Pt τ) :
      ∃ c ∈ S (ofLex v).2, (ofLex v).1 ≤ c ∧
        ∀ w (h : w < v), q (ofLex w).2 (g w h) < c := by
    let p (w : Set.Iio v) := q (ofLex w.val).2 (g w.val w.property)
    obtain ⟨b,hb⟩ := small_initial_segment ht (Set.range p)
      (mk_range_le.trans_lt (grid_small ht hlt v))
    obtain ⟨c,hc,h⟩ := unbounded (ofLex v).2 (max (ofLex v).1 b)
    obtain ⟨ha,hb'⟩ := max_lt_iff.mp h
    exact ⟨c,hc,ha.le,fun w hw => (hb _ (Set.mem_range_self (f := p) ⟨w,hw⟩)).trans hb'⟩
  choose F hF using step
  let f := wellFounded_lt.fix (C := fun _ : GridOrder σ τ => Pt τ) F
  have good (v : GridOrder σ τ) : f v ∈ S (ofLex v).2 ∧ (ofLex v).1 ≤ f v ∧
      ∀ w, w < v → q (ofLex w).2 (f w) < f v := by
    rw [show f v = F v (fun b _ => f b) from WellFounded.fix_eq _ _ _]
    exact hF v _
  refine ⟨fun i a => f (toLex (a,i)),fun i a => ?_,fun i a j b h => ?_⟩
  · exact ⟨(good (toLex (a,i))).1,(good (toLex (a,i))).2.1⟩
  exact (good (toLex (b,j))).2.2 (toLex (a,i)) (Prod.Lex.lt_iff.mpr h)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {σ τ : Cardinal.{0}}

theorem above_on_row (hs : ℵ₀ ≤ σ) {S : Set (Pt σ)} (h : #S = σ) (a : Pt σ) :
    ∃ b ∈ S, a < b := by
  by_contra! no
  exact (closed_initial_lt hs a).not_ge
    (h.symm.trans_le (mk_le_mk_of_subset (fun b hb => no b hb)))

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

def CofinalRamsey (V : Type) [Preorder V] : Prop := ∀ G : Graphs V, G.CofinalFree

abbrev TailBox (X : ℕ → Type) (m : ℕ) := ∀ i : Set.Ici m, X i.val

variable {X : ℕ → Type} [∀ n, Preorder (X n)]

theorem eventually_ramsey (hr : CardinalCountableColorRamsey theta)
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ n ≥ m, CofinalRamsey (X n) := by
  classical
  let emptyG (n) : Graphs (X n) :=
    ⟨fun _ _ _ => False,fun _ _ _ e => e,fun _ _ _ _ e => e.elim⟩
  have sel (n) : ∃ G : Graphs (X n), ¬ G.CofinalFree ∨ CofinalRamsey (X n) := by
    by_cases h : CofinalRamsey (X n)
    · exact ⟨emptyG n,.inr h⟩
    unfold CofinalRamsey at h
    push Not at h
    obtain ⟨G,hG⟩ := h
    exact ⟨G,.inl hG⟩
  choose G hG using sel
  obtain ⟨m,hm⟩ := eventually_free hr G hf
  exact ⟨m,fun n hn => (hG n).resolve_left (not_not.mpr (hm n hn))⟩

def onTail (f : Label → ∀ n, X n) (a : Label) (n : ℕ) : TailBox X n :=
  fun i => f a i.val

theorem TailCofinal.boxes [∀ n, IsDirectedOrder (X n)]
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    TailCofinal (onTail f) := by
  intro b
  have bound (k : ℕ) : ∃ x : X k, ∀ n, ∀ h : n ≤ k, b n ⟨k,h⟩ ≤ x := by
    let _ : Nonempty (X k) := ⟨b k ⟨k,Set.mem_Ici.mpr le_rfl⟩⟩
    let s (n : Set.Iic k) : X k := b n.val ⟨k,n.property⟩
    obtain ⟨v,hv⟩ := (Set.finite_range s).bddAbove
    exact ⟨v,fun n h => hv (Set.mem_range_self (f := s) ⟨n,h⟩)⟩
  choose g hg using bound
  obtain ⟨t,ht⟩ := hf g
  refine ⟨t,fun x hx => ?_⟩
  obtain ⟨m,hm⟩ := ht x hx
  exact ⟨m,fun n hn i => (hg _ _ i.property).trans (hm i.val (hn.trans i.property))⟩

theorem eventually_boxes [∀ n, IsDirectedOrder (X n)]
    (hr : CardinalCountableColorRamsey theta)
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ n ≥ m, CofinalRamsey (TailBox X n) :=
  eventually_ramsey hr hf.boxes

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {V W : Type} [Preorder V] [Preorder W]
    {X : ℕ → Type} [∀ n, Preorder (X n)]

theorem CofinalRamsey.map (h : CofinalRamsey V) (q : V → W)
    (large : ∀ a, ∃ b, ∀ x, b ≤ x → a ≤ q x) : CofinalRamsey W := by
  intro G
  obtain ⟨S,free,cof⟩ := h (G.pull q)
  refine ⟨q '' S,?_,fun a => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact free x hx y hy
  obtain ⟨b,hb⟩ := large a
  obtain ⟨x,hx,h⟩ := cof b
  exact ⟨q x,Set.mem_image_of_mem _ hx,hb x h⟩

theorem TailCofinal.labelled {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    TailCofinal (X := fun n => X n × Label) (fun a n => (f a n,a)) := by
  intro b
  obtain ⟨t,ht⟩ := hf (fun n => (b n).1)
  obtain ⟨u,hu⟩ := small_initial_segment theta_regular (Set.range fun n => (b n).2)
    (mk_range_le.trans_lt (mk_nat.trans_lt (mu_infinite.trans_lt mu_lt_theta)))
  refine ⟨max t u,fun x hx => ?_⟩
  obtain ⟨htx,hux⟩ := max_lt_iff.mp hx
  obtain ⟨m,hm⟩ := ht x htx
  exact ⟨m,fun n hn => ⟨hm n hn,
    ((hu _ (Set.mem_range_self (f := fun n => (b n).2) n)).trans hux).le⟩⟩

theorem late_pairs [∀ n, IsDirectedOrder (X n)]
    (hr : CardinalCountableColorRamsey theta)
    {f : Label → ∀ n, X n} (hf : TailCofinal f) :
    ∃ m, ∀ i ≥ m, CofinalRamsey (X i × Label) ∧
      ∀ j > i, CofinalRamsey (X i × X j) := by
  obtain ⟨m,hm⟩ := eventually_ramsey hr hf.labelled
  obtain ⟨n,hn⟩ := eventually_boxes hr hf
  refine ⟨max m n,fun i hi => ⟨hm i ((le_max_left _ _).trans hi),fun j hj => ?_⟩⟩
  have hi' : n ≤ i := (le_max_right _ _).trans hi
  let u : Set.Ici n := ⟨i,hi'⟩
  let v : Set.Ici n := ⟨j,hi'.trans hj.le⟩
  have ne : v ≠ u := fun e => hj.ne (congrArg Subtype.val e.symm)
  apply (hn n le_rfl).map (fun b => (b u,b v))
  obtain ⟨a⟩ := mk_ne_zero_iff.mp ((mk_ord_toType theta).trans_ne theta_regular.pos.ne')
  intro b
  let g := Function.update (Function.update (onTail f a n) v b.2) u b.1
  refine ⟨g,fun x hx => ⟨?_,?_⟩⟩
  · simpa [g] using hx u
  simpa [g,ne] using hx v

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}}

abbrev VectorOn (K : ℕ → Cardinal.{0}) := ∀ n, Pt (K n)

variable {f : Label → VectorOn K} {A : Set Label} {m : ℕ}
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

abbrev Stage := Pt (level 1)

abbrev Cap (i : ℕ) := WithTop (Digit i)

abbrev Caps := ∀ i, Cap i

theorem many_equal {Y : Type} (hy : #Y ≤ mu) (g : Label → Y) :
    ∃ x, #{y : Label | g y = g x} = theta := by
  obtain ⟨t,ht⟩ := past_small_fibres (mk_nat.trans_le mu_infinite) (P := fun _ : ℕ => Y)
    (fun _ => hy) (fun x _ => g x) Set.univ
  obtain ⟨x,hx,he⟩ := above_full (A := Set.univ) (mk_univ.trans (mk_ord_toType _)) t
  exact ⟨x,by simpa using ht x hx he 0⟩

theorem least_above {V I : Type} [LinearOrder V] [WellFoundedLT V] (w : I → V)
    (v : V) (h : ∃ j, v < w j) :
    ∃ j, v < w j ∧ ∀ k, v < w k → w j ≤ w k := by
  obtain ⟨j,hj⟩ := h
  let S := {u : V | v < u ∧ u ∈ Set.range w}
  obtain ⟨_,⟨hv,k,rfl⟩,ht⟩ := wellFounded_lt.has_min S ⟨w j,hj,Set.mem_range_self j⟩
  exact ⟨k,hv,fun i hi => le_of_not_gt (ht _ ⟨hi,Set.mem_range_self i⟩)⟩

namespace Rows
variable (F : Rows)

def atCap (x : Label) (i : ℕ) : Cap i := ↑(F.val x i)

def Upper (g : Caps) : Prop :=
  ∀ x, ∃ m, ∀ i ≥ m, F.atCap x i < g i

def Exact (g : Caps) : Prop :=
  F.Upper g ∧ ∀ b : Caps, (∃ m, ∀ i ≥ m, b i < g i) →
    ∃ x, ∃ m, ∀ i ≥ m, b i < F.atCap x i

theorem tail_cap {x z : Label} (hx : x < z) :
    ∃ m, ∀ i ≥ m, F.atCap x i < F.atCap z i := by
  obtain ⟨m,hm⟩ := F.tail hx
  exact ⟨m,fun i hi => WithTop.coe_lt_coe.mpr (hm i hi)⟩

theorem rounding (hc : 𝔠 < theta) (w : Stage → Caps) (hw : ∃ j, ∀ i, w j i = ⊤) :
    ∃ g : Caps, F.Upper g ∧ ∃ x, ∀ i j, F.atCap x i < w j i → g i ≤ w j i := by
  obtain ⟨j,hj⟩ := hw
  have up (x : Label) (i : ℕ) : ∃ k, F.atCap x i < w k i :=
    ⟨j,by rw [hj]; exact WithTop.coe_lt_top _⟩
  choose s above least using fun x i => least_above (fun k => w k i) _ (up x i)
  have sm : #(ℕ → Stage) ≤ mu := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType]
    exact finite_power le_rfl (two_power_aleph0.trans_lt hc) 1
  obtain ⟨x,hx⟩ := many_equal sm s
  refine ⟨fun i => w (s x i) i,fun y => ?_,x,least x⟩
  obtain ⟨z,hz,hy⟩ := above_full hx y
  obtain ⟨m,hm⟩ := F.tail_cap hy
  refine ⟨m,fun i hi => (hm i hi).trans ?_⟩
  change s z = s x at hz
  rw [← hz]
  exact above z i

end Rows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Rows
variable (F : Rows)

theorem least_stabilises (b : Stage → Caps) (v : Caps) :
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

theorem exact_bound (hc : 𝔠 < theta) : ∃ g, F.Exact g := by
  classical
  by_contra h
  have step (j : Stage) (p : ∀ k, k < j → Label × Caps) :
      ∃ d : Label × Caps,
        (∀ x m, ∃ i ≥ m, F.atCap x i ≤ d.2 i) ∧
        ∃ m, ∀ i ≥ m, ∀ k (e : k < j),
          F.atCap d.1 i < (p k e).2 i → d.2 i < (p k e).2 i := by
    let w (k : Stage) : Caps := if e : k < j then (p k e).2 else fun _ => ⊤
    have top : ∃ k, ∀ i, w k i = ⊤ := ⟨j,fun i => by simp [w]⟩
    obtain ⟨g,hg,x,hx⟩ := F.rounding hc w top
    have bad : ¬ F.Exact g := fun e => h ⟨g,e⟩
    unfold Exact at bad
    have no := mt (And.intro hg) bad
    push Not at no
    obtain ⟨b,⟨m,hm⟩,hb⟩ := no
    refine ⟨(x,b),hb,m,fun i hi k e he => (hm i hi).trans_le ?_⟩
    have r := hx i k
    rw [show w k = (p k e).2 from dite_eq_left e] at r
    exact r he
  choose G hG using step
  let d := wellFounded_lt.fix (C := fun _ : Stage => Label × Caps) G
  have good (j : Stage) : (∀ x m, ∃ i ≥ m, F.atCap x i ≤ (d j).2 i) ∧
      ∃ m, ∀ i ≥ m, ∀ k < j, F.atCap (d j).1 i < (d k).2 i →
        (d j).2 i < (d k).2 i := by
    rw [show d j = G j (fun k _ => d k) from WellFounded.fix_eq _ _ _]
    exact hG j _
  obtain ⟨z,hz⟩ := small_initial_segment theta_regular (Set.range fun j => (d j).1)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt ((level_lt_mu 1).trans mu_lt_theta)))
  obtain ⟨y,_,hy⟩ := above_full (A := Set.univ) (mk_univ.trans (mk_ord_toType _)) z
  obtain ⟨j,hj⟩ := least_stabilises (fun j => (d j).2) (F.atCap z)
  obtain ⟨m,hm⟩ := (good j).2
  obtain ⟨n,hn⟩ := F.tail_cap (hz _ (Set.mem_range_self (f := fun k => (d k).1) j))
  obtain ⟨l,hl⟩ := F.tail_cap hy
  obtain ⟨i,hi,he⟩ := (good j).1 y (max m (max n l))
  obtain ⟨hmi,hni,hli⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp hi)
  obtain ⟨k,hk,h1,h2⟩ := hj i ((hl i hli).trans_le he)
  exact (hm i hmi k hk ((hn i hni).trans h1)).not_ge h2

end Erdos1168.Rows
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

noncomputable def ranks (g : Caps) (i : ℕ) := Order.cof (Set.Iio (g i))

theorem ranks_le (g : Caps) (i : ℕ) : ranks g i ≤ level (i+1) := by
  apply (Order.cof_le_cardinalMk _).trans
  apply (mk_set_le _).trans
  change #(Option (Digit i)) ≤ _
  rw [mk_option,mk_ord_toType,add_one_eq (level_infinite _)]

def CoversAt {V I : Type} [LinearOrder V] (u : V) (p : I → V) (v : V) (j : I) : Prop :=
  Order.cof (Set.Iio u) ≤ #I → v < u → v ≤ p j ∧ p j < u

theorem short_net {V I : Type} [LinearOrder V] [Nonempty I] (u : V) :
    ∃ p : I → V, ∀ v, ∃ j, CoversAt u p v j := by
  classical
  by_cases sm : Order.cof (Set.Iio u) ≤ #I
  · obtain ⟨S,cof,hS⟩ := Order.exists_cof_eq (Set.Iio u)
    obtain ⟨e⟩ := (Cardinal.le_def S I).mp (hS.trans_le sm)
    let b (x : S) := x.val.val
    let p := Function.extend e b (fun _ => u)
    refine ⟨p,fun v => ?_⟩
    by_cases hv : v < u
    · obtain ⟨y,hy,h⟩ := cof ⟨v,hv⟩
      refine ⟨e ⟨y,hy⟩,fun _ _ => ?_⟩
      dsimp only [p]
      rw [e.injective.extend_apply]
      exact ⟨h,y.property⟩
    exact ⟨Classical.arbitrary _,fun _ h => (hv h).elim⟩
  exact ⟨fun _ => u,fun _ => ⟨Classical.arbitrary _,fun h => (sm h).elim⟩⟩

theorem Rows.Exact.grows {F : Rows} {g : Caps} (h : F.Exact g)
    (hc : 𝔠 < theta) (k : ℕ) : ∃ m, ∀ i ≥ m, level k < ranks g i := by
  classical
  let I := Pt (level k)
  have ne : Nonempty I := mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne
    (aleph0_pos.trans_le (level_infinite k)).ne')
  choose p hp using fun i => short_net (I := I) (g i)
  choose s hs using fun x i => hp i (F.atCap x i)
  have sm : #(ℕ → I) ≤ mu := by
    rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id,mk_nat,mk_ord_toType]
    exact finite_power le_rfl (two_power_aleph0.trans_lt hc) k
  obtain ⟨x,hx⟩ := many_equal sm s
  let b (i : ℕ) : Cap i :=
    if ranks g i ≤ level k then p i (s x i) else F.atCap x i
  obtain ⟨a,ha⟩ := h.1 x
  have lower : ∃ m, ∀ i ≥ m, b i < g i := by
    refine ⟨a,fun i hi => ?_⟩
    dsimp only [b]
    split
    · rename_i e
      exact (hs x i (e.trans_eq (mk_ord_toType _).symm) (ha i hi)).2
    exact ha i hi
  obtain ⟨y,c,hc'⟩ := h.2 b lower
  obtain ⟨z,hz,hy⟩ := above_full hx y
  obtain ⟨d,hd⟩ := h.1 z
  obtain ⟨l,hl⟩ := F.tail_cap hy
  refine ⟨max (max c d) l,fun i hi => lt_of_not_ge fun e => ?_⟩
  obtain ⟨hcd,hli⟩ := max_le_iff.mp hi
  obtain ⟨hci,hdi⟩ := max_le_iff.mp hcd
  have up := (hc' i hci).trans (hl i hli)
  change s z = s x at hz
  dsimp only [b] at up
  rw [ite_eq_left e,← hz] at up
  exact up.not_ge (hs z i (e.trans_eq (mk_ord_toType _).symm) (hd i hdi)).1

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

theorem cofinal_rank {V : Type} [LinearOrder V] (u : V)
    (h : ℵ₀ ≤ Order.cof (Set.Iio u)) :
    ∃ q : V → Pt (Order.cof (Set.Iio u)),
      ∀ a, ∃ b < u, ∀ v, b < v → v < u → a < q v := by
  classical
  let I := Pt (Order.cof (Set.Iio u))
  have ne : Nonempty I := mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne
    (aleph0_pos.trans_le h).ne')
  obtain ⟨p,hp⟩ := short_net (I := I) u
  choose q hq using hp
  refine ⟨q,fun a => ?_⟩
  let S := {v : Set.Iio u | ∃ i ≤ a, p i = v.val}
  have sm : #S < Order.cof (Set.Iio u) := by
    have inj : Function.Injective (fun v : S => v.val.val) :=
      fun _ _ e => Subtype.ext (Subtype.ext e)
    have sub : Set.range (fun v : S => v.val.val) ⊆ p '' Set.Iic a := by
      rintro _ ⟨v,rfl⟩
      exact v.property
    exact (mk_range_eq _ inj).symm.trans_lt
      (((mk_le_mk_of_subset sub).trans mk_image_le).trans_lt (closed_initial_lt h a))
  obtain ⟨b,hb⟩ := above_small sm
  refine ⟨b.val,b.property,fun v hv hu => lt_of_not_ge fun ha => ?_⟩
  obtain ⟨h1,h2⟩ := hq v (mk_ord_toType _).ge hu
  exact (hb ⟨p (q v),h2⟩ ⟨q v,ha,rfl⟩).not_ge (hv.le.trans h1)

theorem high_regular {c : Cardinal.{0}} (large : ℵ₀ < c)
    (i : ℕ) (hi : c ≤ level (i+1)) : c.IsRegular := by
  induction i with
  | zero =>
    have h0 : level 0 < c := by simpa only [level,Nat.cast_zero,aleph_zero] using large
    have e := hi.antisymm ((level_succ 0).trans_le (Order.succ_le_iff.mpr h0))
    exact e.symm ▸ reg_level_succ 0
  | succ i ih =>
    rcases le_or_gt c (level (i+1)) with h | h
    · exact ih h
    have e := hi.antisymm ((level_succ _).trans_le (Order.succ_le_iff.mpr h))
    exact e.symm ▸ reg_level_succ (i+1)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {F : Rows} {g : Caps}

theorem Rows.Exact.project (h : F.Exact g) {J : ℕ → ℕ} (hj : StrictMono J)
    (large : ∀ n, ℵ₀ < ranks g (J n)) :
    ∃ f : Label → VectorOn (ranks g ∘ J), TailCofinal f := by
  classical
  choose q hq using fun n => cofinal_rank (g (J n)) (large n).le
  refine ⟨fun x n => q n (F.atCap x (J n)),fun d => ?_⟩
  choose b hb hq' using fun n => hq n (d n)
  obtain ⟨w⟩ := mk_ne_zero_iff.mp ((mk_ord_toType theta).trans_ne theta_regular.pos.ne')
  obtain ⟨m,hm⟩ := h.1 w
  have ext (i : ℕ) : ∃ a : Cap i, (i ≥ m → a < g i) ∧
      ∀ n (e : J n = i), (e ▸ b n) = a := by
    by_cases hi : ∃ n, J n = i
    · obtain ⟨n,rfl⟩ := hi
      refine ⟨b n,fun _ => hb n,fun l e => ?_⟩
      cases hj.injective e
      rfl
    exact ⟨F.atCap w i,hm i,fun n e => (hi ⟨n,e⟩).elim⟩
  choose a ha he using ext
  obtain ⟨t,l,hl⟩ := h.2 a ⟨m,ha⟩
  refine ⟨t,fun x hx => ?_⟩
  obtain ⟨p,hp⟩ := F.tail_cap hx
  obtain ⟨r,hr⟩ := h.1 x
  refine ⟨max l (max p r),fun n hn => ?_⟩
  have hi := hn.trans (hj.id_le n)
  obtain ⟨hli,hpr⟩ := max_le_iff.mp hi
  obtain ⟨hpi,hri⟩ := max_le_iff.mp hpr
  refine (hq' n _ ?_ (hr _ hri)).le
  rw [show b n = a (J n) from he _ n rfl]
  exact (hl _ hli).trans (hp _ hpi)

theorem rank_subsequence (R : ℕ → Cardinal.{0}) (hle : ∀ i, R i ≤ level (i+1))
    (hg : ∀ k, ∃ m, ∀ i ≥ m, level k < R i) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ (∀ n, ℵ₀ < R (J n)) ∧ StrictMono (R ∘ J) := by
  choose b hb using hg
  let J : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (b 0) (fun _ j => max (j+1) (b (j+1)))
  have hstep (i : ℕ) : J (i+1) = max (J i+1) (b (J i+1)) := rfl
  have hj : StrictMono J := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [hstep]
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hi : StrictMono (R ∘ J) := by
    apply strictMono_nat_of_lt_succ
    intro i
    simp only [Function.comp_apply,hstep]
    exact (hle (J i)).trans_lt (hb (J i+1) _ (le_max_right _ _))
  have first : ℵ₀ < R (J 0) := (level_infinite 0).trans_lt (hb 0 (b 0) le_rfl)
  exact ⟨J,hj,fun n => first.trans_le (hi.monotone (Nat.zero_le n)),hi⟩

theorem factors_exist (hc : 𝔠 < theta) :
    ∃ K : ℕ → Cardinal.{0}, StrictMono K ∧ (∀ i, ℵ₀ < K i) ∧ (∀ i, K i < mu) ∧
      (∀ i, (K i).IsRegular) ∧ ∃ f : Label → VectorOn K, TailCofinal f := by
  obtain ⟨F⟩ := rows_exist
  obtain ⟨g,h⟩ := F.exact_bound hc
  obtain ⟨J,hj,large,hi⟩ := rank_subsequence (ranks g) (ranks_le g) (h.grows hc)
  exact ⟨_,hi,large,fun i => (ranks_le g (J i)).trans_lt (level_lt_mu _),
    fun i => high_regular (large i) _ (ranks_le g (J i)),h.project hj large⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u

def RegularList (K : ℕ → Cardinal.{0}) : Prop :=
  StrictMono K ∧ (∀ i, ℵ₀ < K i) ∧ (∀ i, K i < mu) ∧ ∀ i, (K i).IsRegular

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {X : ℕ → Type} [∀ n, Preorder (X n)]

def Growing (X : ℕ → Type) [∀ n, Preorder (X n)] : Prop :=
  ∀ n, ∀ S : Set (X n), #S ≤ level n → ∃ b, ∀ x ∈ S, x ≤ b

theorem Growing.raise (hg : Growing X) (v : Label → ∀ n, X n) :
    ∃ w : Label → ∀ n, X n, ∀ x z, x < z → ∃ m, ∀ n ≥ m, v x n ≤ w z n := by
  obtain ⟨L,_⟩ := roster_exists
  choose w hw using fun z n =>
    hg n ((fun x => v x n) '' L.earlier n z) (mk_image_le.trans (L.small n z))
  refine ⟨w,fun x z hx => ?_⟩
  obtain ⟨m,hm⟩ := L.ready x z hx
  exact ⟨m,fun n hn => hw z n _ (Set.mem_image_of_mem _ (hm n hn))⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K : ℕ → Cardinal.{0}}

theorem growing_points (hr : ∀ n, (K n).IsRegular)
    (large : ∀ n, level n < K n) : Growing (fun n => Pt (K n)) := by
  intro n S hS
  obtain ⟨b,hb⟩ := small_initial_segment (hr n) S (hS.trans_lt (large n))
  exact ⟨b,fun x hx => (hb x hx).le⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K L : ℕ → Cardinal.{0}} {σ τ : Cardinal.{0}}
namespace Windows

theorem later_point (h : ℵ₀ ≤ σ) (a : Pt σ) : ∃ b, a < b := by
  obtain ⟨b,_,hb⟩ := above_on_row h (S := Set.univ)
    (mk_univ.trans (mk_ord_toType σ)) a
  exact ⟨b,hb⟩

end Windows
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {ρ : Cardinal.{0}} {I : Type} [Countable I]

theorem countable_small (I : Type) [Countable I] (hr : ℵ₀ < ρ) : #I < ρ := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  exact (mk_le_of_injective he).trans_lt (mk_nat.trans_lt hr)

theorem countable_above (hr : ρ.IsRegular) (big : ℵ₀ < ρ) (w : I → Pt ρ) :
    ∃ t, ∀ i, w i < t := by
  apply above_image
  rw [cof_toType,hr.cof_ord]
  exact countable_small I big

theorem countable_bound (hr : ρ.IsRegular) (big : ℵ₀ < ρ) (w : I → Pt ρ → Pt ρ) :
    ∃ H : Pt ρ → Pt ρ, Monotone H ∧ (∀ x, x < H x) ∧ ∀ i x, w i x < H x := by
  let U (x : Pt ρ) := {b | x < b ∧ ∀ y ≤ x, ∀ i, w i y < b}
  have ex (x : Pt ρ) : (U x).Nonempty := by
    choose g hg using fun y => countable_above hr big (fun i => w i y)
    obtain ⟨b,hb⟩ := small_initial_segment hr (g '' Set.Iic x)
      (mk_image_le.trans_lt (closed_initial_lt hr.aleph0_le x))
    obtain ⟨c,hc⟩ := small_initial_segment hr _ (closed_initial_lt hr.aleph0_le x)
    refine ⟨max b c,(hc x (Set.mem_Iic.mpr le_rfl)).trans_le (le_max_right _ _),fun y hy i => ?_⟩
    exact ((hg y i).trans (hb _ (Set.mem_image_of_mem _ hy))).trans_le (le_max_left _ _)
  let H x := wellFounded_lt.min (U x) (ex x)
  have good (x : Pt ρ) : H x ∈ U x := wellFounded_lt.min_mem _ (ex x)
  refine ⟨H,?_,fun x => (good x).1,fun i x => (good x).2 x le_rfl i⟩
  intro x y h
  have mem : H y ∈ U x := ⟨h.trans_lt (good y).1,fun z hz => (good y).2 z (hz.trans h)⟩
  exact le_of_not_gt (wellFounded_lt.not_lt_min (U x) mem)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K}
  {R : VectorOn K → Label} {A : Set Label}

theorem uniform_start {D : Label → ℕ → Prop} {S : Set Label}
    (full : #S = theta) (h : ∀ x ∈ S, ∃ m, ∀ n ≥ m, D x n) :
    ∃ B ⊆ S, #B = theta ∧ ∃ m, ∀ n ≥ m, ∀ x ∈ B, D x n := by
  let B (m : ℕ) := {x ∈ S | ∀ n ≥ m, D x n}
  suffices ∃ i, #(B i) = theta by
    obtain ⟨i,hi⟩ := this
    exact ⟨B i,fun _ hx => hx.1,hi,i,fun n hn _ hx => hx.2 n hn⟩
  by_contra! no
  have sm (i) : #(B i) < theta :=
    lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType _)) (no i)
  have sub : S ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  exact full.not_lt ((mk_le_mk_of_subset sub).trans_lt (small_union theta_regular
    (mk_nat.trans_lt (mu_infinite.trans_lt mu_lt_theta)) _ sm))

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K}
  {A : Set Label} {D : Filter ℕ}

def CofinalAlong (D : Filter ℕ) (f : Label → VectorOn K) : Prop :=
  ∀ b : VectorOn K, ∃ t, ∀ x, t < x → ∀ᶠ n in D, b n ≤ f x n

theorem continuum_small (hp : CardinalCountableColorRamsey theta) :
    #(Set ℕ) < mu := by
  rw [mk_set,mk_nat,two_power_aleph0]
  have h : 𝔠 < theta := lt_of_not_ge fun e => under_continuum e hp
  refine lt_of_le_of_ne (Order.lt_succ_iff.mp (h.trans_eq theta_eq)) ?_
  intro eq
  have e : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
    lt_cof_ord_power le_rfl one_lt_two
  rw [two_power_aleph0,eq,mu,ord_aleph,cof_omega isSuccLimit_omega0,cof_omega0] at e
  exact lt_irrefl _ e

theorem TailCofinal.along (hf : TailCofinal f) (fd : D ≤ atTop) :
    CofinalAlong D f := by
  intro b
  obtain ⟨t,ht⟩ := hf b
  exact ⟨t,fun x hx => (eventually_atTop.mpr (ht x hx)).filter_mono fd⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
universe u
variable {K L : ℕ → Cardinal.{0}} {S : Set ℕ}

def Control (K : ℕ → Cardinal.{0}) (S : Set ℕ) : Prop :=
  ∀ v : Label → VectorOn K, ∃ b : VectorOn K, ∀ x, ∃ m, ∀ n ≥ m,
    n ∈ S → v x n < b n

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

noncomputable def FiniteFactors (n : ℕ) := level (n + 1)

def BoundedOn {K : ℕ → Cardinal.{0}} (v : Label → VectorOn K) (S : Set ℕ) : Prop :=
  ∃ b : VectorOn K, ∀ x, ∃ m, ∀ n ≥ m, n ∈ S → v x n < b n

variable {K : ℕ → Cardinal.{0}}

theorem universal_family (hc : 𝔠 < theta) (hs : ∀ n, ℵ₀ ≤ K n) :
    ∃ v : Label → VectorOn K, ∀ S, BoundedOn v S → Control K S := by
  classical
  let I := {S : Set ℕ | ¬ Control K S}
  have bad (s : I) : ∃ w : Label → VectorOn K, ¬ BoundedOn w s.val :=
    not_forall.mp s.property
  choose w hw using bad
  have size : #I ≤ theta := (mk_set_le _).trans (by
    rw [mk_set,mk_nat,two_power_aleph0]
    exact hc.le)
  obtain ⟨e⟩ := (Cardinal.le_def (I × Label) Label).mp (by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
    exact (mul_le_mul_left size theta).trans_eq (mul_eq_self theta_regular.aleph0_le))
  let d : VectorOn K := fun n => Classical.choice (pt_nonempty (hs n))
  let v := Function.extend e (fun p => w p.1 p.2) (fun _ => d)
  refine ⟨v,fun S h => ?_⟩
  by_contra no
  let i : I := ⟨S,no⟩
  apply hw i
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun x => ?_⟩
  have eq : v (e (i,x)) = w i x := e.injective.extend_apply _ _ _
  simpa only [eq] using hb (e (i,x))

theorem rows_above (u : Label → VectorOn FiniteFactors) :
    ∃ F : Rows, ∀ x n, u x n ≤ F.val x n := by
  classical
  obtain ⟨L,_⟩ := roster_exists
  let R := ∀ i, Digit i
  have step (z : Label) (p : ∀ x, x < z → R) (i : ℕ) :
      ∃ d : Digit i, u z i ≤ d ∧ ∀ x : L.earlier i z,
        p x.val (L.below i z x.property) i < d := by
    obtain ⟨a,ha⟩ := above_image (fun x : L.earlier i z => p x.val
      (L.below i z x.property) i) (by
        change #(L.earlier i z) < Order.cof (level (i+1)).ord.ToType
        rw [cof_toType,(reg_level_succ i).cof_ord,level_succ]
        exact (L.small i z).trans_lt (Order.lt_succ _))
    exact ⟨max (u z i) a,le_max_left _ _,fun x => (ha x).trans_le (le_max_right _ _)⟩
  choose f low high using step
  let v := wellFounded_lt.fix (C := fun _ : Label => R) f
  have eq (z) : v z = f z (fun y _ => v y) := WellFounded.fix_eq _ _ _
  refine ⟨⟨v,?_⟩,?_⟩
  · intro x z hx
    obtain ⟨m,hm⟩ := L.ready x z hx
    refine ⟨m,fun i hi => ?_⟩
    rw [eq z]
    exact high z (fun y _ => v y) i ⟨x,hm i hi⟩
  intro x n
  change u x n ≤ v x n
  rw [eq x]
  exact low x (fun y _ => v y) n

theorem universal_rows (hc : 𝔠 < theta) :
    ∃ F : Rows, ∀ S, BoundedOn (K := FiniteFactors) F.val S → Control FiniteFactors S := by
  obtain ⟨u,hu⟩ := universal_family (K := FiniteFactors) hc (fun _ => level_infinite _)
  obtain ⟨F,le⟩ := rows_above u
  refine ⟨F,fun S h => hu S ?_⟩
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun x => ?_⟩
  obtain ⟨m,hm⟩ := hb x
  exact ⟨m,fun n hn e => (le x n).trans_lt (hm n hn e)⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {F : Rows} {g : Caps}

def CoversOn (f : Label → VectorOn K) (S : Set ℕ) : Prop :=
  ∀ v : VectorOn K, ∃ x m, ∀ n ≥ m, n ∈ S → v n < f x n

def IsSupport (K : ℕ → Cardinal.{0}) (B : Set ℕ) : Prop :=
  (∃ f : Label → VectorOn K, CoversOn f B) ∧ Control K Bᶜ

theorem Rows.Exact.covers_top (h : F.Exact g) :
    CoversOn (K := FiniteFactors) F.val {n | g n = ⊤} := by
  classical
  intro v
  obtain ⟨a⟩ := pt_nonempty theta_regular.aleph0_le
  let V : ∀ n, Digit n := v
  let b (n) : Cap n := if g n = ⊤ then ↑(V n) else F.atCap a n
  obtain ⟨m,hm⟩ := h.1 a
  have small (n) (hn : m ≤ n) : b n < g n := by
    by_cases e : g n = ⊤
    · rw [show b n = ↑(V n) from ite_eq_left e,e]
      exact WithTop.coe_lt_top _
    rw [show b n = F.atCap a n from ite_eq_right e]
    exact hm n hn
  obtain ⟨x,l,hl⟩ := h.2 b ⟨m,small⟩
  refine ⟨x,l,fun n hn e => ?_⟩
  have eq : b n = ↑(V n) := ite_eq_left e
  exact WithTop.coe_lt_coe.mp (eq ▸ hl n hn : (↑(V n) : Cap n) < F.atCap x n)

theorem Rows.bounded_below_top (h : F.Upper g) :
    BoundedOn (K := FiniteFactors) F.val {n | g n = ⊤}ᶜ := by
  have ex (n) : ∃ d : Digit n, ∀ x, g n ≠ ⊤ → F.atCap x n < g n → F.val x n < d := by
    cases g n with
    | none =>
      obtain ⟨d⟩ := pt_nonempty (level_infinite (n+1))
      exact ⟨d,fun _ e => (e rfl).elim⟩
    | some d => exact ⟨d,fun _ _ lt => WithTop.coe_lt_coe.mp lt⟩
  choose d hd using ex
  refine ⟨d,fun x => ?_⟩
  obtain ⟨m,hm⟩ := h x
  exact ⟨m,fun n hn e => hd n x e (hm n hn)⟩

theorem level_support (hc : 𝔠 < theta) :
    ∃ (B : Set ℕ) (F : Rows), CoversOn (K := FiniteFactors) F.val B ∧
      Control FiniteFactors Bᶜ := by
  obtain ⟨F,hF⟩ := universal_rows hc
  obtain ⟨g,hg⟩ := F.exact_bound hc
  exact ⟨_,F,hg.covers_top,hF _ (Rows.bounded_below_top hg.1)⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K} {S B T : Set ℕ}

theorem IsSupport.filter_mem (h : IsSupport K B) {D : Filter ℕ}
    (fd : D ≤ Filter.atTop) :
    (∃ f : Label → VectorOn K, CofinalAlong D f) → B ∈ D := by
  rintro ⟨g,hg⟩
  obtain ⟨b,hb⟩ := h.2 g
  obtain ⟨t,ht⟩ := hg b
  obtain ⟨x,lt⟩ := Windows.later_point theta_regular.aleph0_le t
  obtain ⟨m,hm⟩ := hb x
  exact ((ht x lt).and ((Filter.eventually_ge_atTop m).filter_mono fd)).mono
    fun n hn => Classical.byContradiction fun e => (hm n hn.2 e).not_ge hn.1

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168
variable {K : ℕ → Cardinal.{0}} {f : Label → VectorOn K}
  {B : Set ℕ} {D : Filter ℕ} {J : ℕ → ℕ}

theorem lift_vector (hs : ∀ n, ℵ₀ ≤ K n) (hj : StrictMono J)
    (b : VectorOn (K ∘ J)) : ∃ v : VectorOn K, ∀ i, b i = v (J i) := by
  have ext (k : ℕ) : ∃ v : Pt (K k), ∀ i (e : J i = k), (e ▸ (b i : Pt (K (J i)))) = v := by
    by_cases h : ∃ i, J i = k
    · obtain ⟨i,rfl⟩ := h
      refine ⟨b i,fun j e => ?_⟩
      cases hj.injective e
      rfl
    obtain ⟨a⟩ := pt_nonempty (hs k)
    exact ⟨a,fun i e => (h ⟨i,e⟩).elim⟩
  choose v hv using ext
  exact ⟨v,fun i => hv _ i rfl⟩

theorem CoversOn.precomp (h : CoversOn f B) (hs : ∀ n, ℵ₀ ≤ K n)
    (hj : StrictMono J) :
    CoversOn (K := K ∘ J) (fun x i => f x (J i)) (J ⁻¹' B) := by
  intro v
  obtain ⟨w,hw⟩ := lift_vector hs hj v
  obtain ⟨x,m,hm⟩ := h w
  exact ⟨x,m,fun n hn e => (hw n).trans_lt (hm _ (hn.trans (hj.id_le n)) e)⟩

theorem Control.precomp (h : Control K B) (hs : ∀ n, ℵ₀ ≤ K n)
    (hj : StrictMono J) : Control (K ∘ J) (J ⁻¹' B) := by
  intro v
  choose w hw using fun x => lift_vector hs hj (v x)
  obtain ⟨b,hb⟩ := h w
  refine ⟨fun i => b (J i),fun x => ?_⟩
  obtain ⟨m,hm⟩ := hb x
  exact ⟨m,fun n hn e => (hw x n).trans_lt (hm _ (hn.trans (hj.id_le n)) e)⟩

theorem IsSupport.precomp (h : IsSupport K B) (hs : ∀ n, ℵ₀ ≤ K n)
    (hj : StrictMono J) : IsSupport (K ∘ J) (J ⁻¹' B) := by
  obtain ⟨⟨f,hf⟩,ctl⟩ := h
  exact ⟨⟨_,hf.precomp hs hj⟩,ctl.precomp hs hj⟩

theorem IsSupport.filter_iff (h : IsSupport K B) (hg : Growing (fun n => Pt (K n)))
    (fd : D ≤ atTop) : (∃ f : Label → VectorOn K, CofinalAlong D f) ↔ B ∈ D := by
  refine ⟨h.filter_mem fd,fun e => ?_⟩
  obtain ⟨f,hf⟩ := h.1
  obtain ⟨g,hg'⟩ := hg.raise f
  refine ⟨g,fun b => ?_⟩
  obtain ⟨x,m,hm⟩ := hf b
  refine ⟨x,fun z xz => ?_⟩
  obtain ⟨l,hl⟩ := hg' x z xz
  filter_upwards [e,(eventually_ge_atTop (max m l)).filter_mono fd] with n en hn
  obtain ⟨mn,ln⟩ := max_le_iff.mp hn
  exact (hm n mn en).le.trans (hl n ln)

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168
variable {B : Set ℕ} {K : ℕ → Cardinal.{0}} {J : ℕ → ℕ}

theorem finite_index {c : Cardinal.{0}} (large : ℵ₀ < c) (small : c < mu) :
    ∃ i, c = FiniteFactors i := by
  obtain ⟨m,hm⟩ := exists_level small
  have h0 : level 0 < c := by simpa only [level,Nat.cast_zero,aleph_zero] using large
  clear small
  induction m with
  | zero => exact (h0.not_ge hm).elim
  | succ i ih =>
    rcases le_or_gt c (level i) with h | h
    · exact ih h
    exact ⟨i,hm.antisymm ((level_succ _).trans_le (Order.succ_le_iff.mpr h))⟩

theorem RegularList.indices (reg : RegularList K) :
    ∃ J : ℕ → ℕ, StrictMono J ∧ K = FiniteFactors ∘ J := by
  choose J hJ using fun n => finite_index (reg.2.1 n) (reg.2.2.1 n)
  refine ⟨J,fun i j ij => lt_of_not_ge fun e => (reg.1 ij).not_ge ?_,funext hJ⟩
  rw [hJ,hJ]
  exact level_mono (Nat.add_le_add_right e 1)

theorem IsSupport.subsequence (h : IsSupport FiniteFactors B) (hj : StrictMono J) :
    (∃ f : Label → VectorOn (FiniteFactors ∘ J), TailCofinal f) ↔
      ∃ m, ∀ n ≥ m, J n ∈ B := by
  have sub := h.precomp (fun _ => level_infinite _) hj
  have hg : Growing (fun n => Pt ((FiniteFactors ∘ J) n)) :=
    growing_points (fun n => reg_level_succ _)
      (fun n => (level_mono (hj.id_le n)).trans_lt
        ((Order.lt_succ _).trans_eq (level_succ _).symm))
  constructor
  · rintro ⟨f,hf⟩
    have mem := sub.filter_mem (D := atTop) le_rfl ⟨f,hf.along le_rfl⟩
    exact eventually_atTop.mp (show ∀ᶠ n in atTop, J n ∈ B from mem)
  intro he
  have mem : J ⁻¹' B ∈ (atTop : Filter ℕ) := eventually_atTop.mpr he
  obtain ⟨f,hf⟩ := (sub.filter_iff hg le_rfl).mpr mem
  refine ⟨f,fun b => ?_⟩
  obtain ⟨t,ht⟩ := hf b
  exact ⟨t,fun x tx => eventually_atTop.mp (ht x tx)⟩

theorem IsSupport.unbounded (h : IsSupport FiniteFactors B) (hc : 𝔠 < theta) :
    ∀ t, ∃ n ∈ B, t ≤ n := by
  obtain ⟨K,inc,large,small,reg,hf⟩ := factors_exist hc
  have hr : RegularList K := ⟨inc,large,small,reg⟩
  obtain ⟨J,hj,rfl⟩ := hr.indices
  obtain ⟨m,hm⟩ := (h.subsequence hj).mp hf
  exact fun t => ⟨_,hm (max m t) (le_max_left _ _),
    (le_max_right _ _).trans (hj.id_le _)⟩

theorem all_factors (hc : 𝔠 < theta) :
    ∃ B, IsSupport FiniteFactors B ∧ (∀ t, ∃ n ∈ B, t ≤ n) ∧
      ∀ J : ℕ → ℕ, StrictMono J →
        ((∃ f : Label → VectorOn (FiniteFactors ∘ J), TailCofinal f) ↔
          ∃ m, ∀ n ≥ m, J n ∈ B) := by
  obtain ⟨B,F,cof,ctl⟩ := level_support hc
  have h : IsSupport FiniteFactors B := ⟨⟨_,cof⟩,ctl⟩
  exact ⟨B,h,h.unbounded hc,fun _ => h.subsequence⟩

end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168

abbrev Letter (n : ℕ) := Pt (level n)

abbrev WordsAtLevels := ∀ n, Set (Letter n)

namespace Down

structure Codes where
  put : Label → ∀ n, Letter (n+1) → Letter n
  get : Label → ∀ n, Letter n → Letter (n+1)

theorem one (n : ℕ) (d : Digit n) :
    ∃ (p : Digit n → Letter n) (q : Letter n → Digit n), ∀ a < d, q (p a) = a := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def (Set.Iio d) (Letter n)).mp
    ((Order.lt_succ_iff.mp ((initial_lt d).trans_eq (level_succ n))).trans_eq
      (mk_ord_toType _).symm)
  obtain ⟨a⟩ := pt_nonempty (level_infinite n)
  let p (t : Digit n) := if h : t < d then e ⟨t,h⟩ else a
  refine ⟨p,Function.extend e Subtype.val (fun _ => d),fun t ht => ?_⟩
  rw [show p t = e ⟨t,ht⟩ from dite_eq_left ht,e.injective.extend_apply]

end Down
end Erdos1168
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Down

theorem frequent (L : Roster) (x : Letter 1 → Label) :
    ∃ l z, ∀ i, ∃ j > i, x j ∈ L.earlier l z := by
  obtain ⟨z,hz⟩ := small_initial_segment theta_regular (Set.range x)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt ((level_lt_mu 1).trans mu_lt_theta)))
  by_contra! bad
  choose t ht using fun l => bad l z
  obtain ⟨j,hj⟩ : ∃ j, ∀ l, t l < j := by
    apply above_image t
    rw [cof_toType,(reg_level_succ 0).cof_ord,mk_nat,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨m,hm⟩ := L.ready _ _ (hz _ (Set.mem_range_self j))
  exact ht m j (hj m) (hm m le_rfl)

end Erdos1168.Down
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Down
variable {C : Codes} {m l k : ℕ} {S : Set Label}

def box (C : Codes) (m : ℕ) (S : Set Label) : WordsAtLevels :=
  Nat.rec (motive := fun i => Set (Letter i)) Set.univ
    (fun n prev => if m ≤ n then ⋃ x : S, C.get x.val n '' prev else Set.univ)

theorem box_succ (C : Codes) (m : ℕ) (S : Set Label) (n : ℕ) :
    box C m S (n+1) =
    if m ≤ n then ⋃ x : S, C.get x.val n '' box C m S n else Set.univ := rfl

theorem box_small (hS : #S ≤ level l) (n) :
    #(box C m S n) ≤ level (max m l) := by
  have full (i) (hi : i ≤ m) : #(Set.univ : Set (Letter i)) ≤ level (max m l) := by
    rw [mk_univ,mk_ord_toType]
    exact level_mono (hi.trans (le_max_left _ _))
  induction n with
  | zero => exact full 0 (Nat.zero_le _)
  | succ n ih =>
    rw [box_succ]
    split
    · exact bounded_union (level_infinite _) (hS.trans (level_mono (le_max_right _ _)))
        _ (fun _ => mk_image_le.trans ih)
    next hn => exact full _ (Nat.lt_of_not_ge hn)

end Erdos1168.Down
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ClubTests
variable {V : Type} [LinearOrder V] [WellFoundedLT V]

def ClosedAt (u : V → V) (d : V) : Prop := ∀ t < d, u t < d

theorem least_bound (S : Set V) (b : V) (h : ∀ a ∈ S, a ≤ b) :
    ∃ d ≤ b, (∀ a ∈ S, a ≤ d) ∧ ∀ t < d, ∃ a ∈ S, t < a := by
  let U := {d : V | ∀ a ∈ S, a ≤ d}
  obtain ⟨d,hd,hm⟩ := wellFounded_lt.has_min U ⟨b,h⟩
  refine ⟨d,le_of_not_gt (hm b h),hd,fun t ht => ?_⟩
  by_contra! bad
  exact hm t bad ht

variable {ρ : Cardinal.{0}}
end Erdos1168.ClubTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

abbrev Table := ℕ → WordsAtLevels

abbrev Row := VectorOn FiniteFactors

def Small (X : Table) : Prop := ∀ k j, #(X k j) ≤ level k

def Through (B : Set ℕ) (k j : ℕ) : Prop :=
  ∀ n, k ≤ n → n < j → n ∈ B

def Contains (B : Set ℕ) (Y X : Table) : Prop :=
  ∃ m, ∀ k ≥ m, ∀ j, Through B k j → X k j ⊆ Y k j

def Above (B : Set ℕ) (X : Table) (d : Row) : Prop :=
  ∃ m, ∀ n ≥ m, n ∈ B → ∀ k ≤ n, ∀ a ∈ X k (n+1), a < d n

variable {B : Set ℕ} {X : Table} {I : Type}

theorem bound (hx : Small X) :
    ∃ b : Row, ∀ n, ∀ k ≤ n, ∀ a ∈ X k (n+1), a < b n := by
  have ex (n : ℕ) : ∃ t : Digit n, ∀ k ≤ n, ∀ a ∈ X k (n+1), a < t := by
    let S (i : Set.Iic n) := X i.val (n+1)
    have sm : #(⋃ i, S i) ≤ level n :=
      bounded_union (level_infinite n) ((mk_set_le _).trans (mk_nat.trans_le
        (level_infinite n))) _ (fun i => (hx _ _).trans (level_mono i.property))
    obtain ⟨t,ht⟩ := small_initial_segment (reg_level_succ n) _ (sm.trans_lt
      ((Order.lt_succ _).trans_eq (level_succ n).symm))
    exact ⟨t,fun k kn a ha => ht a (Set.mem_iUnion.mpr ⟨⟨k,kn⟩,ha⟩)⟩
  choose b hb using ex
  exact ⟨b,hb⟩

def Available (B : Set ℕ) (I : Type) (D : Set Row) : Prop :=
  ∀ X : I → Table, (∀ i, Small (X i)) → ∃ d ∈ D, ∀ i, Above B (X i) d

theorem of_cover {f : Label → Row} (hf : CoversOn (K := FiniteFactors) f B) :
    Available B Unit (Set.range f) := by
  intro X hx
  obtain ⟨b,hb⟩ := bound (hx ())
  obtain ⟨x,m,hm⟩ := hf b
  refine ⟨_,Set.mem_range_self x,?_⟩
  rintro ⟨⟩
  exact ⟨m,fun n hn h k kn a ha => (hb n k kn a ha).trans (hm n hn h)⟩

structure Codec where
  put : ∀ n, Digit n → Letter (n+1) → Letter n
  get : ∀ n, Digit n → Letter n → Letter (n+1)
  good : ∀ n d, ∀ a < d, get n d (put n d a) = a

theorem codec : Nonempty Codec := by
  choose p q h using Down.one
  exact ⟨p,q,h⟩

def Codec.codes (C : Codec) (f : Label → Row) : Down.Codes :=
  ⟨fun x n => C.put n (f x n),fun x n => C.get n (f x n)⟩

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

structure Step (I : Type) where
  Y : I → Table
  d : Row

variable {B : Set ℕ} {I : Type} {D : Set Row} {X : I → Table}
  {C : Codec} {v : Letter 1 → Step I}

structure Chain (C : Codec) (B : Set ℕ) (X : I → Table) (v : Letter 1 → Step I) : Prop where
  covers : ∀ i u k n, X u k n ⊆ (v i).Y u k n
  above : ∀ i u, Above B ((v i).Y u) (v i).d
  passes : ∀ i j, i < j → ∀ u k n,
    C.put n ((v i).d n) '' (v i).Y u k (n+1) ⊆ (v j).Y u k n

theorem chain (h : Available B I D) (C : Codec) (hx : ∀ u, Small (X u)) :
    ∃ v : Letter 1 → Step I, (∀ i, (v i).d ∈ D) ∧ Chain C B X v := by
  classical
  let N := {s : Step I // s.d ∈ D ∧ (∀ u, Small (s.Y u)) ∧
    (∀ u, Above B (s.Y u) s.d) ∧ ∀ u k n, X u k n ⊆ s.Y u k n}
  have step (j : Letter 1) (p : ∀ i, i < j → N) :
      ∃ b : N, ∀ i (e : i < j) u k n,
        C.put n ((p i e).val.d n) '' (p i e).val.Y u k (n+1) ⊆ b.val.Y u k n := by
    let S (u : I) (k n : ℕ) (i : Set.Iio j) :=
      let r := (p i.val i.property).val
      C.put n (r.d n) '' r.Y u k (n+1)
    let Y (u : I) (k n : ℕ) := X u k n ∪ ⋃ i, S u k n i
    have size (u) : Small (Y u) := by
      intro k n
      have hi : #(Set.Iio j) ≤ level k :=
        (Order.lt_succ_iff.mp ((initial_lt j).trans_eq (level_succ 0))).trans
          (level_mono (Nat.zero_le _))
      have le := bounded_union (level_infinite k) hi (S u k n)
        (fun i => mk_image_le.trans ((p i.val i.property).property.2.1 u k (n+1)))
      exact (mk_union_le _ _).trans ((add_le_add (hx u k n) le).trans_eq
        (add_eq_self (level_infinite k)))
    obtain ⟨d,hd,ok⟩ := h Y size
    exact ⟨⟨⟨Y,d⟩,hd,size,ok,fun _ _ _ _ ha => .inl ha⟩,
      fun i e _ _ _ _ ha => .inr (Set.mem_iUnion.mpr ⟨⟨i,e⟩,ha⟩)⟩
  choose f hf using step
  let p := wellFounded_lt.fix (C := fun _ : Letter 1 => N) f
  have eq (j) : p j = f j (fun i _ => p i) := WellFounded.fix_eq _ _ _
  let v (j) := (p j).val
  refine ⟨v,fun i => (p i).property.1,fun i => (p i).property.2.2.2,
    fun i => (p i).property.2.2.1,fun i j ij => ?_⟩
  unfold v
  rw [eq j]
  exact hf j (fun k _ => p k) i ij

theorem common_delay {Q : Letter 1 → Prop} (hq : ∀ i, ∃ j > i, Q j)
    (h : Chain C B X v) (u : I) :
    ∃ m, ∀ i, ∃ j > i, Q j ∧ ∀ n ≥ m, n ∈ B → ∀ k ≤ n,
      ∀ a ∈ (v j).Y u k (n+1), a < (v j).d n := by
  by_contra! bad
  choose i hi using bad
  obtain ⟨r,hr⟩ : ∃ r, ∀ m, i m < r := by
    apply above_image i
    rw [cof_toType,(reg_level_succ 0).cof_ord,mk_nat,level_succ]
    exact (level_infinite 0).trans_lt (Order.lt_succ _)
  obtain ⟨j,hj,ok⟩ := hq r
  obtain ⟨m,hm⟩ := h.above j u
  obtain ⟨n,hn,mem,k,kn,a,ha,no⟩ := hi m j ((hr m).trans hj) ok
  exact no (hm n hn mem k kn a ha)

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths
variable {B : Set ℕ} {I : Type} {X : I → Table}
  {C : Codec} {v : Letter 1 → Step I} {f : Label → Row}

def names (L : Roster) (z : Label) (k : ℕ) :=
  ⋃ i : Set.Iic k, L.earlier i.val z

theorem names_size (L : Roster) (z : Label) (k : ℕ) :
    #(names L z k) ≤ level k :=
  bounded_union (level_infinite k) ((mk_set_le _).trans
    (mk_nat.trans_le (level_infinite k))) _
    (fun i => (L.small _ _).trans (level_mono i.property))

def read (C : Codec) (f : Label → Row) (L : Roster) (z : Label) : Table :=
  fun k => Down.box (C.codes f) k (names L z k)

theorem read_small (C : Codec) (f : Label → Row) (L : Roster) (z : Label) :
    Small (read C f L z) := by
  intro k j
  simpa only [read,max_self] using
    Down.box_small (C := C.codes f) (m := k) (names_size L z k) j

theorem Chain.read_all (h : Chain C B X v) (L : Roster)
    (lab : ∀ i, (v i).d ∈ Set.range f) :
    ∃ z, ∀ u, Contains B (read C f L z) (X u) := by
  choose x hx using lab
  obtain ⟨l,z,freq⟩ := Down.frequent L x
  refine ⟨z,fun u => ?_⟩
  obtain ⟨m,hm⟩ := common_delay freq h u
  refine ⟨max l m,fun k hk j good => ?_⟩
  obtain ⟨lk,mk⟩ := max_le_iff.mp hk
  let Good (i : Letter 1) := x i ∈ L.earlier l z ∧ ∀ n ≥ m, n ∈ B →
    ∀ s ≤ n, ∀ a ∈ (v i).Y u s (n+1), a < (v i).d n
  have step (n) (ok : Through B k n) (i) (hi : Good i) :
      (v i).Y u k n ⊆ Down.box (C.codes f) k (names L z k) n := by
    induction n generalizing i with
    | zero => exact Set.subset_univ _
    | succ n ih =>
      rw [Down.box_succ]
      split
      next ge =>
        intro a ha
        obtain ⟨r,ir,hr⟩ := hm i
        have sub : Through B k n := fun t kt tn => ok t kt (Nat.lt_succ_of_lt tn)
        have mem := h.passes i r ir u k n
          (Set.mem_image_of_mem (C.put n ((v i).d n)) ha)
        have back := C.good n ((v i).d n) a
          (hi.2 n (mk.trans ge) (ok n ge (Nat.lt_succ_self _)) k ge a ha)
        have label : x i ∈ names L z k :=
          Set.mem_iUnion.mpr ⟨⟨l,lk⟩,hi.1⟩
        refine Set.mem_iUnion.mpr ⟨⟨x i,label⟩,_,ih sub r hr mem,?_⟩
        change C.get n (f (x i) n) _ = a
        rwa [hx]
      next => exact Set.subset_univ _
  obtain ⟨i⟩ := pt_nonempty (level_infinite 1)
  obtain ⟨r,_,hr⟩ := hm i
  exact (h.covers r u k j).trans (step j good r hr)

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

def Covers (B : Set ℕ) : Prop :=
  ∃ Y : Label → Table, (∀ z, Small (Y z)) ∧
    ∀ X : Table, Small X → ∃ z, Contains B (Y z) X

variable {B : Set ℕ} {f : Label → Row}

theorem covers (h : CoversOn (K := FiniteFactors) f B) : Covers B := by
  obtain ⟨C⟩ := codec
  obtain ⟨L,_⟩ := roster_exists
  refine ⟨read C f L,read_small C f L,fun X small => ?_⟩
  obtain ⟨v,lab,hv⟩ := chain (X := fun _ => X) (of_cover h) C (fun _ => small)
  obtain ⟨z,hz⟩ := hv.read_all L lab
  exact ⟨z,hz ()⟩

theorem one_step (X : Table) (small : Small X) :
    ∃ b : Row, ∀ n, ∀ a ∈ X n (n+1), a < b n := by
  obtain ⟨b,hb⟩ := bound small
  exact ⟨b,fun n => hb n n le_rfl⟩

def singles (v : Row) : Table
  | _,0 => ∅
  | _,n+1 => {v n}

theorem singles_small (v : Row) : Small (singles v) := by
  rintro k (_|n)
  · simp [singles]
  exact (mk_singleton (v n)).trans_le (one_le_aleph0.trans (level_infinite k))

theorem through_one {n : ℕ} (h : n ∈ B) : Through B n (n+1) := by
  intro i hi lt
  exact (le_antisymm hi (Nat.le_of_lt_succ lt)) ▸ h

theorem covers_iff : Covers B ↔ ∃ f : Label → Row, CoversOn (K := FiniteFactors) f B := by
  refine ⟨?_,fun ⟨_,hf⟩ => covers hf⟩
  rintro ⟨Y,hy,hit⟩
  choose b hb using fun z => one_step _ (hy z)
  refine ⟨b,fun v => ?_⟩
  obtain ⟨z,m,hm⟩ := hit _ (singles_small v)
  exact ⟨z,m,fun n hn h => hb z n _ (hm n hn _ (through_one h) (Set.mem_singleton _))⟩

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base Filter
namespace Erdos1168.Widths
variable {I : Type} {k t : I → ℕ} {B : Set ℕ} {D : Filter I}

abbrev Entry (k t : ℕ) := {s : Set (Letter t) // #s ≤ level k}

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Widths

abbrev Part (B : Set ℕ) (k : ℕ) :=
  ∀ j : {t | Through B k t}, Entry k j.val

variable {B : Set ℕ}

def project {Y : Table} (sm : Small Y) (B : Set ℕ) (k : ℕ) : Part B k :=
  fun j => ⟨Y k j.val,sm k _⟩

theorem directed (B : Set ℕ) : Growing (Part B) := by
  intro k S h
  let U (j : {t | Through B k t}) := ⋃ y : S, (y.val j).val
  have sm (j) : #(U j) ≤ level k :=
    bounded_union (level_infinite k) h _ (fun y => (y.val j).property)
  exact ⟨fun j => ⟨_,sm j⟩,fun y hy j _ ha => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,ha⟩⟩

theorem parts_cofinal (h : Covers B) :
    ∃ w : Label → ∀ k, Part B k, TailCofinal w := by
  classical
  obtain ⟨Y,small,hit⟩ := h
  obtain ⟨w,hw⟩ := (directed B).raise (fun x => project (small x) B)
  refine ⟨w,fun X => ?_⟩
  let U (k j : ℕ) : Set (Letter j) := if e : Through B k j then (X k ⟨j,e⟩).val else ∅
  have size : Small U := by
    intro k j
    unfold U
    split
    · exact (X k _).property
    simp
  obtain ⟨x,m,hm⟩ := hit _ size
  refine ⟨x,fun z xz => ?_⟩
  obtain ⟨l,hl⟩ := hw x z xz
  refine ⟨max m l,fun k hk j => ?_⟩
  obtain ⟨mk,lk⟩ := max_le_iff.mp hk
  have sub := hm k mk j.val j.property
  unfold U at sub
  rw [dite_eq_left (show Through B k j.val from j.property)] at sub
  exact le_trans (show X k j ≤ project (small x) B k j from sub) (hl k lk j)

end Erdos1168.Widths
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.RowTests
variable {σ τ : Cardinal.{0}}

abbrev Rule (σ : Cardinal.{0}) := Pt σ → Pt σ

end Erdos1168.RowTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.RowTests
open ClubTests
variable {σ : Cardinal.{0}}

def stationary (S : Set (Pt σ)) : Prop :=
  ∀ f : Rule σ, ∀ b, ∃ s ∈ S, b < s ∧ ClosedAt f s

end Erdos1168.RowTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Holes

theorem full_fibre {I : Type} {A : Set Label} (big : #A = theta)
    (r : Label → I) (sm : #I < theta) : ∃ i, #{y ∈ A | r y = i} = theta := by
  let F (i) := {y ∈ A | r y = i}
  by_contra! no
  have bad := small_union theta_regular sm F (fun i =>
    lt_of_le_of_ne ((mk_set_le _).trans_eq (mk_ord_toType _)) (no i))
  exact big.not_lt ((mk_le_mk_of_subset
    (show A ⊆ ⋃ i, F i from fun y hy => Set.mem_iUnion.mpr ⟨r y,hy,rfl⟩)).trans_lt bad)

end Erdos1168.Holes
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Assignments

theorem skipping (t : Label → Label) :
    ∃ p : Label → Label, StrictMono p ∧ ∀ x y, x < y → t (p x) < p y := by
  have step (y : Label) (f : ∀ x, x < y → Label) :
      ∃ z, ∀ x (e : x < y), max (f x e) (t (f x e)) < z := by
    let g (x : Set.Iio y) := max (f x.val x.property) (t (f x.val x.property))
    obtain ⟨z,hz⟩ := small_initial_segment theta_regular
      (Set.range g) (mk_range_le.trans_lt (initial_lt y))
    exact ⟨z,fun x e => hz _ (Set.mem_range_self (f := g) ⟨x,e⟩)⟩
  choose g hg using step
  let p := wellFounded_lt.fix (C := fun _ : Label => Label) g
  have eq (y) : p y = g y (fun k _ => p k) := WellFounded.fix_eq _ _ _
  have both (x y : Label) (xy : x < y) : p x < p y ∧ t (p x) < p y := by
    rw [eq y]
    exact max_lt_iff.mp (hg y (fun k _ => p k) x xy)
  exact ⟨p,fun _ _ lt => (both _ _ lt).1,fun _ _ lt => (both _ _ lt).2⟩

end Erdos1168.Assignments
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Ladders
variable {ρ τ : Cardinal.{0}} {V : Type} [LinearOrder V]

structure Reaches (b : Pt ρ → V) (d : V) : Prop where
  inc : StrictMono b
  low : ∀ i, b i < d
  rise : ∀ a < d, ∃ i, a < b i

theorem next_index (hr : ρ.IsRegular) (i : Pt ρ) : ∃ j, i < j := by
  obtain ⟨j,hj⟩ := small_initial_segment hr _ (closed_initial_lt hr.aleph0_le i)
  exact ⟨j,hj i (Set.mem_Iic.mpr le_rfl)⟩

theorem endpoint (hr : ρ.IsRegular) (ht : τ.IsRegular) (lt : ρ < τ)
    {b : Pt ρ → Pt τ} (inc : StrictMono b) :
    ∃ d, Reaches b d := by
  obtain ⟨w,hw⟩ := small_initial_segment ht (Set.range b)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt))
  obtain ⟨d,_,up,top⟩ := ClubTests.least_bound (Set.range b) w (fun a ha => (hw a ha).le)
  refine ⟨d,inc,fun i => ?_,fun a ha => ?_⟩
  · obtain ⟨j,ij⟩ := next_index hr i
    exact (inc ij).trans_le (up _ (Set.mem_range_self _))
  obtain ⟨_,⟨i,rfl⟩,lt⟩ := top _ ha
  exact ⟨i,lt⟩

variable {b : Pt ρ → V} {d : V}

theorem Reaches.cof (h : Reaches b d) (hr : ρ.IsRegular) :
    Order.cof (Set.Iio d) = ρ := by
  apply le_antisymm
  · let g (i) : Set.Iio d := ⟨b i,h.low i⟩
    have co : IsCofinal (Set.range g) := by
      intro a
      obtain ⟨i,hi⟩ := h.rise a.val a.property
      exact ⟨_,Set.mem_range_self i,hi.le⟩
    exact (Order.cof_le co).trans (mk_range_le.trans_eq (mk_ord_toType _))
  obtain ⟨S,hS,sz⟩ := Order.exists_cof_eq (Set.Iio d)
  by_contra! lt
  choose g hg using fun x : S => h.rise x.val.val x.val.property
  obtain ⟨i,hi⟩ := small_initial_segment hr (Set.range g)
    (mk_range_le.trans_lt (sz.trans_lt lt))
  obtain ⟨a,ha,le⟩ := hS ⟨b i,h.low i⟩
  exact ((hg ⟨a,ha⟩).trans (h.inc (hi _ (Set.mem_range_self _)))).not_ge le

theorem Reaches.closed (h : Reaches b d) (hr : ρ.IsRegular)
    {u : V → V} (test : ∀ i j, i < j → ∀ x ≤ b i, u x < b j) :
    ClubTests.ClosedAt u d := by
  intro x hx
  obtain ⟨i,hi⟩ := h.rise x hx
  obtain ⟨j,ij⟩ := next_index hr i
  exact (test i j ij x hi.le).trans (h.low j)

end Erdos1168.Ladders
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.Ladders
variable {ρ χ : Cardinal.{0}} {I : Type}

theorem inside (hr : ρ.IsRegular) (hc : χ.IsRegular) (lt : ρ < χ)
    (u : Pt χ → Pt χ) :
    ∃ d, Order.cof (Set.Iio d) = ρ ∧ ClubTests.ClosedAt u d := by
  obtain ⟨H,mono,inc,up⟩ := countable_bound hc (hr.aleph0_le.trans_lt lt)
    (fun _ : Unit => u)
  have step (i : Pt ρ) (p : Set.Iio i → Pt χ) : ∃ b, ∀ j, H (p j) < b := by
    apply above_image
    rw [cof_toType,hc.cof_ord]
    exact (initial_lt i).trans lt
  choose F hF using step
  let b := wellFounded_lt.fix (C := fun _ : Pt ρ => Pt χ)
    (fun i r => F i (fun j => r j.val j.property))
  have next (i j) (ij : i < j) : H (b i) < b j := by
    have eq : b j = F j (fun k => b k.val) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact hF j (fun a => b a.val) ⟨i,ij⟩
  have strict : StrictMono b := fun i j ij => (inc _).trans (next i j ij)
  obtain ⟨d,hd⟩ := endpoint hr hc lt strict
  exact ⟨d,hd.cof hr,hd.closed hr (fun i j ij x hx =>
    (up () x).trans_le ((mono hx).trans (next i j ij).le))⟩

end Erdos1168.Ladders
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.RowTests
open ClubTests
variable {ρ τ : Cardinal.{0}} {b : Pt τ}

def Depth (b : Pt τ) (ρ : Cardinal.{0}) : Prop :=
  ∃ p : Pt ρ → Pt τ, StrictMono p ∧ (∀ i, p i < b) ∧ ∀ d < b, ∃ i, d < p i

theorem Depth.bounds (hr : ρ.IsRegular) (h : Depth b ρ)
    {L : Type} (sm : #L < ρ) (v : L → Pt τ) (below : ∀ x, v x < b) :
    ∃ d < b, ∀ x, v x < d := by
  obtain ⟨p,inc,lo,co⟩ := h
  choose i hi using fun x => co _ (below x)
  obtain ⟨j,hj⟩ := small_initial_segment hr (Set.range i) (mk_range_le.trans_lt sm)
  exact ⟨_,lo j,fun x => (hi x).trans (inc (hj _ (Set.mem_range_self x)))⟩

theorem depth_stationary (ht : τ.IsRegular) (hr : ρ.IsRegular) (lt : ρ < τ) :
    stationary {b : Pt τ | Depth b ρ} := by
  intro u a
  obtain ⟨H,mono,inc,big⟩ := countable_bound ht (hr.aleph0_le.trans_lt lt)
    (fun _ : Unit => u)
  obtain ⟨f,_,sep⟩ := grid_choice ht lt (fun _ => Set.univ)
    (fun _ => above_on_row ht.aleph0_le (mk_univ.trans (mk_ord_toType _)))
    (fun _ x => max a (H x))
  let p (i : Pt ρ) := f i a
  have step (i j) (h : i < j) : max a (H (p i)) < p j :=
    sep i a j a (.inr ⟨rfl,h⟩)
  have grows : StrictMono p :=
    fun _ _ h => (inc _).trans ((le_max_right _ _).trans_lt (step _ _ h))
  obtain ⟨t,ht'⟩ := small_initial_segment ht (Set.range p)
    (mk_range_le.trans_lt ((mk_ord_toType _).trans_lt lt))
  obtain ⟨b,_,ub,top⟩ := least_bound (Set.range p) t (fun _ h => (ht' _ h).le)
  have below (i) : max a (H (p i)) < b := by
    obtain ⟨j,_,ij⟩ := above_on_row hr.aleph0_le
      (S := Set.univ) (mk_univ.trans (mk_ord_toType _)) i
    exact (step i j ij).trans_le (ub _ (Set.mem_range_self j))
  obtain ⟨i⟩ := pt_nonempty hr.aleph0_le
  refine ⟨b,⟨p,grows,fun j => (inc _).trans ((le_max_right _ _).trans_lt (below j)),?_⟩,
    (le_max_left _ _).trans_lt (below i),?_⟩
  · intro d hd
    obtain ⟨_,⟨j,rfl⟩,lt'⟩ := top _ hd
    exact ⟨j,lt'⟩
  intro d hd
  obtain ⟨_,⟨j,rfl⟩,lt'⟩ := top _ hd
  exact (big () d).trans_le ((mono lt'.le).trans
    ((le_max_right _ _).trans (below j).le))

end Erdos1168.RowTests
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}

abbrev ListAt (σ τ : Cardinal.{0}) := {s : Set (Pt τ) // #s ≤ σ}

def Base (σ τ : Cardinal.{0}) : Prop :=
  ∃ Y : Pt τ → ListAt σ τ, ∀ x, ∃ b, x ≤ Y b

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}

theorem same_base (hs : ℵ₀ ≤ σ) : Base σ σ := by
  obtain ⟨z⟩ := pt_nonempty hs
  exact ⟨fun _ => ⟨Set.univ,mk_univ.trans_le (mk_ord_toType _).le⟩,fun x =>
    ⟨z,show x.val ⊆ Set.univ from Set.subset_univ _⟩⟩

theorem base_next {n : ℕ} (le : σ ≤ level n) (base : Base σ (level n)) :
    Base σ (level (n+1)) := by
  have lt : level n < level (n+1) := (Order.lt_succ _).trans_eq (level_succ n).symm
  obtain ⟨Y,hY⟩ := base
  choose p q back using Down.one n
  obtain ⟨e⟩ := (Cardinal.le_def (Letter (n+1) × Letter n) (Letter (n+1))).mp (by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType,mk_ord_toType]
    exact (mul_le_mul_right lt.le _).trans_eq (mul_eq_self (level_infinite _)))
  let W (v : Letter (n+1) × Letter n) : ListAt σ (level (n+1)) :=
    ⟨q v.1 '' (Y v.2).val,mk_image_le.trans (Y v.2).property⟩
  let F := Function.extend e W (fun _ => ⟨∅,by simp⟩)
  refine ⟨F,fun x => ?_⟩
  obtain ⟨d,hd⟩ := small_initial_segment (reg_level_succ n) x.val
    (x.property.trans_lt (le.trans_lt lt))
  let z : ListAt σ (level n) := ⟨p d '' x.val,mk_image_le.trans x.property⟩
  obtain ⟨a,ha⟩ := hY z
  refine ⟨e (d,a),?_⟩
  rw [show F (e (d,a)) = W (d,a) from e.injective.extend_apply _ _ _]
  intro b hb
  exact ⟨p d b,ha (Set.mem_image_of_mem _ hb),back d b (hd _ hb)⟩

theorem finite_base {k t : ℕ} (kt : k ≤ t) : Base (level k) (level t) := by
  induction t, kt using Nat.le_induction with
  | base => exact same_base (level_infinite _)
  | succ n kn ih => exact base_next (level_mono kn) ih

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}
variable {η : Cardinal.{0}}

abbrev Area (η ρ τ : Cardinal.{0}) := Pt η × ListAt ρ τ

end Erdos1168.ListColumns
end

section
open Cardinal Ordinal Erdos1168.Base
namespace Erdos1168.ListColumns
open Windows
variable {ρ σ τ : Cardinal.{0}}
variable {η : Cardinal.{0}}
open Widths

theorem separated_products {B : Set ℕ} (h : IsSupport FiniteFactors B)
    (hp : CardinalCountableColorRamsey theta) :
    ∃ m, ∀ j ≥ m, j ∈ B → ∀ i > j, ∀ t, Through B i t →
      CofinalRamsey (Area (FiniteFactors j) (level i) (level t)) := by
  classical
  have inst (k) : IsDirectedOrder (Part B k) := by
    constructor
    intro a b
    have sm : #({a,b} : Set (Part B k)) ≤ level k :=
      ((Set.finite_singleton b).insert a).countable.le_aleph0.trans (level_infinite _)
    obtain ⟨c,hc⟩ := directed B k _ sm
    exact ⟨c,hc _ (Set.mem_insert _ _),hc _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let _ : ∀ k, IsDirectedOrder (Part B k) := inst
  obtain ⟨w,hw⟩ := parts_cofinal (covers_iff.mpr h.1)
  obtain ⟨m,hm⟩ := late_pairs hp hw
  refine ⟨m,fun j mj hj i ji t ht => ?_⟩
  let q : {u | Through B j u} := ⟨j+1,through_one hj⟩
  let r : {u | Through B i u} := ⟨t,ht⟩
  have small (v : Part B j) : #(v q).val < level (j+1) :=
    (v q).property.trans_lt ((Order.lt_succ _).trans_eq (level_succ _).symm)
  choose a above using fun v : Part B j =>
    small_initial_segment (reg_level_succ j) (v q).val (small v)
  apply ((hm j mj).2 i ji).map (fun v => (a v.1,v.2 r))
  intro x
  let u : Entry j (j+1) := ⟨{x.1},(mk_singleton _).trans_le
    (one_le_aleph0.trans (level_infinite _))⟩
  obtain ⟨z⟩ := pt_nonempty theta_regular.aleph0_le
  let y : Part B j := Function.update (w z j) q u
  let l : Part B i := Function.update (w z i) r x.2
  have eq : y q = u := Function.update_self _ _ _
  have e : l r = x.2 := Function.update_self _ _ _
  refine ⟨(y,l),fun v hv => ⟨?_,e.symm.trans_le (hv.2 r)⟩⟩
  have sub : u.val ⊆ (v.1 q).val := eq.symm.trans_le (hv.1 q)
  exact (above v.1 x.1 (sub (Set.mem_singleton _))).le

end Erdos1168.ListColumns
end

end
end ErdosCountablePartition1168
