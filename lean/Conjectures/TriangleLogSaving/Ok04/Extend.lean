import Mathlib
import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

open Finset
open scoped Classical

/- Each meeting pair can be extended using a third row among the first 25.
   It is enough to test the three possible positions of that row in the sorted triple. -/
private def validExtension (a b c : ℕ) : Prop :=
  a < b ∧ b < c ∧ c < 176 ∧ meets a b = true ∧ meets a c = true ∧
    meets b c = true ∧ risky a b c = false

private instance (a b c : ℕ) : Decidable (validExtension a b c) := by
  unfold validExtension
  infer_instance

private def completePair (i j : ℕ) : Bool :=
  (List.range 25).any fun k =>
    if k < i then decide (validExtension k i j)
    else if k < j then decide (validExtension i k j)
    else decide (validExtension i j k)

private def neighbour (j i : ℕ) : Bool :=
  if i < j then meets i j else decide (j < i) && meets j i

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private lemma certificates :
    (List.range 176).all (fun j =>
      (List.range 13).any (neighbour j) &&
      (List.range j).all fun i => !meets i j || completePair i j) = true := by
  decide +kernel

private def Target (F : Finset ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ c < 176 ∧ meets a b = true ∧ meets a c = true ∧
    meets b c = true ∧ F ⊆ ({a,b,c} : Finset ℕ) ∧ (risky a b c = true → F.card = 3)

private lemma covered {F : Finset ℕ} {a b c : ℕ} (ok : validExtension a b c)
    (sub : F ⊆ ({a,b,c} : Finset ℕ)) : Target F := by
  obtain ⟨ab,bc,hc,mab,mac,mbc,safe⟩ := ok
  exact ⟨a,b,c,ab,bc,hc,mab,mac,mbc,sub,by simp [safe]⟩

private lemma from_pair {F : Finset ℕ} {i j : ℕ} (ij : i < j) (hj : j < 176)
    (yes : meets i j = true) (sub : F ⊆ ({i,j} : Finset ℕ)) : Target F := by
  have ck := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp certificates j (List.mem_range.mpr hj))).2
  have ok := List.all_eq_true.mp ck i (List.mem_range.mpr ij)
  simp only [yes,Bool.not_true,Bool.false_or] at ok
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp ok
  split_ifs at hk <;>
    exact covered (of_decide_eq_true hk) (sub.trans (by simp [insert_subset_iff]))

private lemma from_point {F : Finset ℕ} {j : ℕ} (hj : j < 176)
    (sub : F ⊆ ({j} : Finset ℕ)) : Target F := by
  have ck := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp certificates j (List.mem_range.mpr hj))).1
  obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp ck
  unfold neighbour at ok
  split at ok
  · rename_i lt
    exact from_pair lt hj ok (sub.trans (by simp))
  · obtain ⟨lt,yes⟩ := Bool.and_eq_true_iff.mp ok
    exact from_pair (of_decide_eq_true lt) ((List.mem_range.mp hi).trans (by decide))
      yes (sub.trans (by simp))

theorem extend {F : Finset ℕ} (hsub : F ⊆ I) (hcard : F.card ≤ 3)
    (hp : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → meets i j = true) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < 176 ∧ meets a b = true ∧ meets a c = true ∧
      meets b c = true ∧ F ⊆ ({a,b,c} : Finset ℕ) ∧ (risky a b c = true → F.card = 3) := by
  change Target F
  have cases : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases cases with h|h|h|h
  · rw [card_eq_zero.mp h]
    exact from_point (j := 0) (by decide) (empty_subset _)
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact from_point (mem_range.mp (hsub (mem_singleton_self _))) Subset.rfl
  · let f := F.orderEmbOfFin h
    have lt : f 0 < f 1 := f.strictMono (by decide)
    have hi : f 0 ∈ F := F.orderEmbOfFin_mem h _
    have hj : f 1 ∈ F := F.orderEmbOfFin_mem h _
    apply from_pair lt (mem_range.mp (hsub hj)) (hp _ hi _ hj lt.ne)
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj])
      (by simp [h,lt.ne])).ge
  · let f := F.orderEmbOfFin h
    have ab : f 0 < f 1 := f.strictMono (by decide)
    have bc : f 1 < f 2 := f.strictMono (by decide)
    have ac := ab.trans bc
    have ha : f 0 ∈ F := F.orderEmbOfFin_mem h _
    have hb : f 1 ∈ F := F.orderEmbOfFin_mem h _
    have hc : f 2 ∈ F := F.orderEmbOfFin_mem h _
    refine ⟨f 0, f 1, f 2, ab, bc, mem_range.mp (hsub hc), hp _ ha _ hb ab.ne,
      hp _ ha _ hc ac.ne, hp _ hb _ hc bc.ne, ?_, fun _ => h⟩
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,ha,hb,hc])
      (by simp [h,ab.ne,ac.ne,bc.ne])).ge

end Summit.OK4
