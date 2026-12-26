import Conjectures.TriangleLogSaving.Pa05.OV.Edges
import Conjectures.TriangleLogSaving.Pa05.OV.Terminal

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset
namespace Extension

lemma fromRows {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (h : ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i) : j ∈ nbr i := by
  obtain ⟨x,hxi,hxj⟩ := not_disjoint_iff.mp h.1
  have hx := (rowOK i hi).1 hxi
  have hp : i ∈ pts x := by rw [← ptsOK x hx]; exact mem_filter.mpr ⟨hi,hxi⟩
  have hq : j ∈ pts x := by rw [← ptsOK x hx]; exact mem_filter.mpr ⟨hj,hxj⟩
  exact (covered x hx i hp j hq ij).resolve_right (not_or.mpr h.2)

def Covered (T : Finset ℕ) : Prop :=
  ∃ i ∈ I, ∃ j ∈ nbr i, ∃ k ∈ nbr i ∩ nbr j,
    i < j ∧ j < k ∧ j ∈ I ∧ k ∈ I ∧ T ⊆ {i,j,k}

lemma byTriangle {T : Finset ℕ} {i j k : ℕ} (hi : i ∈ I) (ij : j ∈ nbr i)
    (ik : k ∈ nbr i) (jk : k ∈ nbr j) (ht : T ⊆ {i,j,k}) : Covered T := by
  obtain ⟨lt,hj⟩ := ordered i hi j ij
  obtain ⟨lt',hk⟩ := ordered j hj k jk
  exact ⟨i,hi,j,ij,k,mem_inter.mpr ⟨ik,jk⟩,lt,lt',hj,hk,ht⟩

lemma byEdge {T : Finset ℕ} {i j : ℕ} (hi : i ∈ I) (ij : j ∈ nbr i)
    (ht : ∀ x ∈ T, x = i ∨ x = j) : Covered T := by
  rcases third i hi j ij with ⟨k,hk⟩ | ⟨k,ik,kj⟩ | ⟨k,ki,kj⟩
  · obtain ⟨ik,jk⟩ := mem_inter.mp hk
    refine byTriangle hi ij ik jk ?_
    intro x hx
    rcases ht x hx with rfl|rfl <;> simp
  · refine byTriangle hi ik ij kj ?_
    intro x hx
    rcases ht x hx with rfl|rfl <;> simp
  · have hk : k.val ∈ I := mem_range.mpr (lt_trans k.isLt (by decide : 28 < 181))
    refine byTriangle hk ki kj ij ?_
    intro x hx
    rcases ht x hx with rfl|rfl <;> simp

lemma byVertex {T : Finset ℕ} {i : ℕ} (hi : i ∈ I)
    (ht : ∀ x ∈ T, x = i) : Covered T := by
  rcases linked i hi with ⟨j,ij⟩ | ⟨j,ji⟩
  · exact byEdge hi ij (fun x hx => Or.inl (ht x hx))
  · have hj : j.val ∈ I := mem_range.mpr (lt_trans j.isLt (by decide : 10 < 181))
    exact byEdge hj ji (fun x hx => Or.inr (ht x hx))

end Extension

open Extension in
lemma extend {T : Finset ℕ} (ti : T ⊆ I) (ne : T.Nonempty)
    (near : ∀ i ∈ T, ∀ j ∈ T, i < j →
      ¬ Disjoint (r i) (r j) ∧ ¬ r i ⊆ r j ∧ ¬ r j ⊆ r i) :
    ∃ i ∈ I, ∃ j ∈ nbr i, ∃ k ∈ nbr i ∩ nbr j,
      i < j ∧ j < k ∧ j ∈ I ∧ k ∈ I ∧ T ⊆ {i,j,k} := by
  have edge (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ij : i < j) : j ∈ nbr i :=
    fromRows (ti hi) (ti hj) ij (near i hi j hj ij)
  let i := T.min' ne
  have hi : i ∈ T := min'_mem T ne
  let U := T.erase i
  have first (x) (hx : x ∈ U) : x ∈ nbr i := by
    obtain ⟨hne,ht⟩ := mem_erase.mp hx
    exact edge i hi x ht (lt_of_le_of_ne (min'_le T x ht) (Ne.symm hne))
  by_cases nu : U.Nonempty
  case neg =>
    apply byVertex (ti hi)
    intro x hx
    exact by_contra (fun h => nu ⟨x,mem_erase.mpr ⟨h,hx⟩⟩)
  let j := U.min' nu
  have hj : j ∈ U := min'_mem U nu
  have hjT : j ∈ T := (mem_erase.mp hj).2
  let V := U.erase j
  have second (x) (hx : x ∈ V) : x ∈ nbr i ∩ nbr j := by
    obtain ⟨hne,hu⟩ := mem_erase.mp hx
    exact mem_inter.mpr ⟨first x hu,edge j hjT x (mem_erase.mp hu).2
      (lt_of_le_of_ne (min'_le U x hu) (Ne.symm hne))⟩
  by_cases nv : V.Nonempty
  case neg =>
    apply byEdge (ti hi) (first j hj)
    intro x hx
    by_cases h : x = i
    · exact Or.inl h
    exact Or.inr (by_contra (fun h' => nv ⟨x,mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,hx⟩⟩⟩))
  let k := V.min' nv
  have hk : k ∈ V := min'_mem V nv
  have hkT : k ∈ T := (mem_erase.mp (mem_erase.mp hk).2).2
  have hkN := second k hk
  refine byTriangle (ti hi) (first j hj) (mem_inter.mp hkN).1 (mem_inter.mp hkN).2 ?_
  intro x hx
  by_contra hout
  simp only [mem_insert,mem_singleton,not_or] at hout
  have hxV : x ∈ V := mem_erase.mpr ⟨hout.2.1,mem_erase.mpr ⟨hout.1,hx⟩⟩
  have kx : k < x := lt_of_le_of_ne (min'_le V x hxV) (Ne.symm hout.2.2)
  exact disjoint_left.mp (terminal i (ti hi) j (first j hj) k hkN)
    (second x hxV) (edge k hkT x hx kx)

end XFour
