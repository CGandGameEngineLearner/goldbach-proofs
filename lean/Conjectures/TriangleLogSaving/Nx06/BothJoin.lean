import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.TriangleLogSaving.Nx06.BothGroups
/- SPDX-License-Identifier: Apache-2.0
   Clique recursion adapted from Kc05.Join in goldbach-proofs.
   For a nonempty clique use a functional isolating one group.
   If all its entries are nonzero the null equations cannot hold. -/

namespace XCut
open Finset
def picked (T : Finset ℕ) : Prop :=
  ∃ (k : ℕ) (a : V4), k ∈ T ∧ coeff a T k ≠ 0 ∧ ∀ j ∈ T, j ≠ k → coeff a T j = 0

lemma sound (l : List ℕ) (h : valid l = true) : picked l.toFinset := by
  unfold valid at h
  exact ⟨_,_,of_decide_eq_true h⟩

lemma groupExtend (k : ℕ) (l : List ℕ) (S U : Finset ℕ)
    (hsub : S ⊆ U) (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → y ∈ nbr x)
    (hc : testC k l U = true) : picked (l.toFinset ∪ S) := by
  induction k generalizing l S U with
  | zero =>
    rw [testC, Bool.and_eq_true] at hc
    have hu : U = ∅ := of_decide_eq_true hc.1
    have he : S = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty x (hu ▸ hsub hx)
    rw [he, union_empty]
    exact sound l hc.2
  | succ k ih =>
    rw [testC, Bool.and_eq_true] at hc
    by_cases hn : S.Nonempty
    · let x := S.min' hn
      have hx : x ∈ S := min'_mem S hn
      have hnext : S.erase x ⊆ U ∩ nbr x := by
        intro y hy
        obtain ⟨hne,hyt⟩ := mem_erase.mp hy
        have hlt : x < y := lt_of_le_of_ne (min'_le S y hyt) hne.symm
        exact mem_inter.mpr ⟨hsub hyt,hg x hx y hyt hlt⟩
      have hg' : ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, a < b → b ∈ nbr a :=
        fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      have hh := ih (x::l) (S.erase x) (U ∩ nbr x) hnext hg'
        ((of_decide_eq_true hc.2) x (hsub hx))
      rwa [List.toFinset_cons, insert_union, ← union_insert, insert_erase hx] at hh
    · rw [not_nonempty_iff_eq_empty.mp hn, union_empty]
      exact sound l hc.1

lemma groupRoot (T : Finset ℕ) (hi : T ⊆ I) (hne : T.Nonempty)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ nbr i)
    (hc : ∀ i ∈ I, goodRoot i = true) :
    picked T := by
  let i := T.min' hne
  have hit : i ∈ T := min'_mem T hne
  have hsub : T.erase i ⊆ nbr i := by
    intro j hj
    obtain ⟨hji,hjt⟩ := mem_erase.mp hj
    exact hg i hit j hjt (lt_of_le_of_ne (min'_le T j hjt) hji.symm)
  have hg' : ∀ a ∈ T.erase i, ∀ b ∈ T.erase i, a < b → b ∈ nbr a :=
    fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have step := groupExtend 7 [i] (T.erase i) (nbr i) hsub hg' (hc i (hi hit))
  simpa only [List.toFinset_cons,List.toFinset_nil,insert_union,empty_union,insert_erase hit] using step



lemma compressed (s : ℕ → ℝ)
    (ha : ∀ l : Fin 6, (∑ i ∈ I, (vecAt i l : ℝ) * s i) = 0) :
    ∀ k : Fin 4, (∑ i ∈ I, (moment i k : ℝ) * s i) = 0 := by
  intro k
  simp only [moment, Int.cast_add, Int.cast_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, ha, mul_zero, add_zero]

lemma impossible (T : Finset ℕ) (s : ℕ → ℝ)
    (hs : ∀ j ∈ T, rep T j ∈ T ∧ s j = s (rep T j))
    (supp : ∀ j ∈ I, j ∈ T ↔ s j ≠ 0)
    (hv : ∀ l : Fin 6, (∑ i ∈ I, (vecAt i l : ℝ)*s i) = 0)
    (sub : T ⊆ I) (hp : picked T) : False := by
  obtain ⟨k,a,hk,hn,ha⟩ := hp
  let f := fun j => (dot4 a (moment j) : ℝ)*s j
  have hh := compressed s hv
  have fall : ∑ i ∈ I, f i = 0 := by
    simp only [f,dot4,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
      hh,mul_zero,add_zero]
  rw [← sum_subset sub] at fall
  · have hr := fun (j : ℕ) (hj : j ∈ T) => (hs j hj).1
    rw [← sum_fiberwise_of_maps_to hr f] at fall
    have g (b : ℕ) :
        (∑ i ∈ T with rep T i = b, f i) = (coeff a T b : ℝ) * s b := by
      rw [coeff,Int.cast_sum,sum_mul]
      apply sum_congr rfl
      intro i hi
      unfold f
      rw [(hs i (mem_filter.mp hi).1).2,(mem_filter.mp hi).2]
    simp_rw [g] at fall
    rw [sum_eq_single_of_mem k hk] at fall
    · exact (supp k (sub hk)).mp hk ((mul_eq_zero.mp fall).resolve_left (by exact_mod_cast hn))
    · intro i hi ne
      rw [ha i hi ne, Int.cast_zero, zero_mul]
  · intro i hi out
    have h : s i = 0 := by_contra fun ne => out ((supp i hi).mpr ne)
    simp only [f,h,mul_zero]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 35000000 in
lemma belowOwner : ∀ i ∈ I, r i ⊆ r (owner i) := by decide +kernel
set_option maxRecDepth 32768 in
lemma belowCut : r 176 ⊆ r 150 := by decide +kernel

lemma repOK {T : Finset ℕ} (ti : T ⊆ I) (i : ℕ) (hi : i ∈ T) :
    rep T i ∈ T ∧ r i ⊆ r (rep T i) := by
  unfold rep
  split
  · exact ⟨by assumption,belowOwner i (ti hi)⟩
  split
  · rename_i h
    exact ⟨h.2,h.1.symm ▸ belowCut⟩
  exact ⟨hi,Subset.rfl⟩

end XCut
