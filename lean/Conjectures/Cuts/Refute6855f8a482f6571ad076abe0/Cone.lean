import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Requests

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! The new point gets a decreasing sequence of neighborhoods by
taking unions of tails of old clopen sets. The old sets need not be
pairwise disjoint. The fresh coordinate makes the tails locally
finite at every old point. -/

noncomputable section
namespace CylinderSpace

open Set
open scoped Classical

structure Cone where
  r : R
  a : ℕ → ℕ
  k : ℕ
  W : ℕ → Set X

def Cone.row (c : Cone) (j : Stage) : Row where
  r := c.r
  a := c.a
  k := c.k
  B n := {x | x = Sum.inr j ∨ ∃ l ≥ n, x ∈ c.W l}

def put (A : Data) (j : Stage) (c : Cone) : Data :=
  Function.update A (Sum.inr j) (c.row j)

variable {A : Data} {j : Stage} {c : Cone}

theorem put_new : put A j c (Sum.inr j) = c.row j := by simp [put]

theorem put_old {x : X} (hx : x ∈ Before j) : put A j c x = A x := by
  unfold put
  apply Function.update_of_ne
  rintro rfl
  exact (lt_irrefl j) (right_before.mp hx)

theorem eq_old : EqOn A (put A j c) (Before j) := fun _ h => (put_old h).symm

structure Ready (A : Data) (j : Stage) (c : Cone) : Prop where
  inc : Monotone c.a
  sub : ∀ n, c.W n ⊆ Before j
  small : ∀ n, (c.W n).Countable
  oldfar : ∀ n t, (∀ z ∈ c.W n, t ≠ (A z).r) →
    ∃ m, ∀ z ∈ c.W n, ¬Near m t (A z).r
  stable : ∀ x ∈ Before j, ∀ n, Stable x (A x) (c.W n)
  near : ∀ n z, z ∈ c.W n → Near n c.r (A z).r
  levels : ∀ n z, z ∈ c.W n → ∀ i, i < n → (A z).a i ≤ n → (A z).a i = c.a i
  high : ∀ n z, z ∈ c.W n → n < (A z).a c.k
  out : ∀ n z, z ∈ c.W n → c.r ≠ (A z).r
  avoids : ∀ i < j, ∀ z ∈ (A (Sum.inr i)).B 0, c.r ≠ (A z).r
  miss : ∀ g n, Sum.inl g ∈ c.W n → Fails g c.r c.a
  target : ∀ q, Live A j q → ∀ n, ∃ m ≥ n, ∃ x ∈ hits q m, x ∈ c.W n

theorem Ready.old_sep (o : Old A j) (h : Ready A j c) (x : X) (hx : x ∈ Before j)
    (n : ℕ) : Stable x (A x) ((c.row j).B n) := by
  by_cases eq : c.r = (A x).r
  · cases x with
    | inl g =>
      exact ⟨0,fun z hz => by rw [o.single] at hz; rw [mem_singleton_iff.mp hz]⟩
    | inr i => exact False.elim (h.avoids i (right_before.mp hx) _ ((o.laws _ hx).contains 0) eq)
  obtain ⟨l,hl⟩ := apart eq
  choose f hf using h.stable x hx
  let m := max l ((Finset.range l).sup f)
  have lm : l ≤ m := le_max_left _ _
  have parts : ∀ z ∈ (A x).B m, ∀ i, z ∈ c.W i → i < l := by
    intro z hz i hi
    by_contra! g
    exact hl (((h.near i z hi).down g).trans (((o.laws _ hx).near m z hz).down lm).symm)
  have back : ∀ z ∈ (A x).B m, ∀ i < l, z ∈ c.W i ↔ x ∈ c.W i := by
    intro z hz i hi
    have p : f i ≤ m :=
      (Finset.le_sup (f:=f) (Finset.mem_range.mpr hi)).trans (le_max_right _ _)
    exact hf i z ((o.laws x hx).dec p hz)
  refine ⟨m,?_⟩
  intro z hz
  have hz' : z ∈ Before j := o.sub hx hz
  have ne : Sum.inr j ∉ Before j := by simp
  constructor
  · rintro (e|⟨i,hi,w⟩)
    · exact (ne (e ▸ hz')).elim
    · exact Or.inr ⟨i,hi,(back z hz i (parts z hz i w)).mp w⟩
  · rintro (e|⟨i,hi,w⟩)
    · exact (ne (e ▸ hx)).elim
    · exact Or.inr ⟨i,hi,(back z hz i (parts x ((o.laws x hx).contains m) i w)).mpr w⟩

end CylinderSpace
