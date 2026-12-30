import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Start

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! Perform the recursion and collect the properties of the final
neighborhood data, including the diagonal limit requirement. -/

noncomputable section
namespace CylinderSpace

open Set
open scoped Classical

private def blank : Row := ⟨fun _ => false,fun _ => 0,0,fun _ => ∅⟩

private def earlier (j : Stage) (p : ∀ i : Stage, i < j → Row) : Data :=
  assemble (fun i => if h : i < j then p i h else blank)

private def buildStep (j : Stage) (p : ∀ i : Stage, i < j → Row) : Row :=
  if h : Old (earlier j p) j then (extend h).choose else blank

def stages : Stage → Row :=
  WellFounded.fix (WellFoundedRelation.wf (α:=Stage)) buildStep

theorem all_stages (j : Stage) : Step (assemble stages) j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let p := fun i (_ : i < j) => stages i
    have e : EqOn (earlier j p) (assemble stages) (Before j) := by
      rintro (g|i) hi
      · rfl
      · change (if h : i < j then p i h else blank) = stages i
        rw [dite_eq_left (right_before.mp hi)]
    have h := (previous ih).copy e.symm
    refine (extend h).choose_spec _ e ?_
    change stages j = _
    have eq : stages j = buildStep j p := WellFounded.fix_eq _ _ _
    rw [eq]
    exact dite_eq_left h

structure Done (A : Data) : Prop where
  laws : ∀ x, Laws A x
  control : ∀ x y, Controls x (A x) (A y)
  base : ∀ g n, (A (Sum.inl g)).B n = {Sum.inl g}
  inj : Function.Injective (fun i => (A (Sum.inr i)).r)
  limit : ∀ q : Req, ¬(Bad A (hits q) q.1).Countable →
    ∃ y, ∀ n, ∃ m ≥ n, ∃ x ∈ hits q m, x ∈ (A y).B n ∧ x ≠ y

theorem complete : Done (assemble stages) := by
  refine ⟨?_,?_,left_single _,?_,?_⟩
  · rintro (g|i)
    · exact left_laws _ _
    · exact (all_stages i).laws
  · rintro (g|i) y
    · exact discrete_control _ _ _
    cases y with
    | inl p => exact (all_stages i).new _ (left_before _ _)
    | inr l =>
      rcases lt_trichotomy i l with il|eq|li
      · exact (all_stages l).old _ (right_before.mpr il)
      · subst l; exact (all_stages i).laws.self
      · exact (all_stages i).new _ (right_before.mpr li)
  · intro i j e
    rcases lt_trichotomy i j with ij|h|ji
    · exact ((all_stages j).fresh _ ij e.symm).elim
    · exact h
    · exact ((all_stages i).fresh _ ji e).elim
  · intro q h
    obtain ⟨j,reg,b⟩ := scheduled q
    refine ⟨Sum.inr j,?_⟩
    intro n
    obtain ⟨m,le,x,hx,hb⟩ := (all_stages j).catchReq q ⟨reg,b,h⟩ n
    refine ⟨m,le,x,hx,hb,?_⟩
    obtain ⟨t,rfl⟩ := hx
    exact fun e => (lt_irrefl j) (b m t j e)

end CylinderSpace
