import Conjectures.TriangleLogSaving.Lp01.Classify
import Mathlib.Tactic.FinCases

namespace LP01.Families
open Finset

def lS : Fin 12 → List ℕ := ![S0L, S1L, S2L, S3L, S4L, S5L, S6L, S7L, S8L, S9L, S10L, S11L]
lemma asS (i : Fin 12) : S i = (lS i).toFinset := by fin_cases i <;> rfl

def lT : Fin 12 → List ℕ := ![T0L, T1L, T2L, T3L, T4L, T5L, T6L, T7L, T8L, T9L, T10L, T11L]
lemma asT (i : Fin 12) : T i = (lT i).toFinset := by fin_cases i <;> rfl

def lCS : Fin 4 → List ℕ := ![CS0L, CS1L, CS2L, CS3L]
lemma asCS (i : Fin 4) : CS i = (lCS i).toFinset := by fin_cases i <;> rfl

def lCT : Fin 4 → List ℕ := ![CT0L, CT1L, CT2L, CT3L]
lemma asCT (i : Fin 4) : CT i = (lCT i).toFinset := by fin_cases i <;> rfl

set_option maxRecDepth 4000 in
private lemma s_ok : ∀ i : Fin 12, labelled (2*i.val) (lS i) = true := by decide +kernel

set_option maxRecDepth 4000 in
private lemma t_ok : ∀ i : Fin 12, labelled (2*i.val+1) (lT i) = true := by decide +kernel

private lemma cross_ok : ∀ i : Fin 4, allowed i.val (lCS i) = true ∧
    allowed i.val (lCT i) = true := by decide +kernel

lemma tagS {i : Fin 12} {j : ℕ} (hj : j ∈ S i) : tag j / 2 = 2*i.val := by
  rw [asS,List.mem_toFinset] at hj
  exact eq_of_beq (List.all_eq_true.mp (s_ok i) j hj)

lemma tagT {i : Fin 12} {j : ℕ} (hj : j ∈ T i) : tag j / 2 = 2*i.val+1 := by
  rw [asT,List.mem_toFinset] at hj
  exact eq_of_beq (List.all_eq_true.mp (t_ok i) j hj)

lemma tagBoth {i : Fin 12} {j : ℕ} (hj : j ∈ S i ∪ T i) : tag j / 4 = i.val := by
  rcases mem_union.mp hj with h|h
  · have := tagS h
    omega
  · have := tagT h
    omega

lemma tagCross {i : Fin 4} {j : ℕ} (hj : j ∈ CS i ∪ CT i) : canCross i.val j := by
  rw [asCS, asCT, mem_union, List.mem_toFinset, List.mem_toFinset] at hj
  rcases hj with h|h
  · exact of_decide_eq_true (List.all_eq_true.mp (cross_ok i).1 j h)
  · exact of_decide_eq_true (List.all_eq_true.mp (cross_ok i).2 j h)

lemma apart (i : Fin 12) : Disjoint (S i) (T i) := by
  apply disjoint_left.mpr
  intro j ha hb
  have := tagS ha
  have := tagT hb
  omega

lemma separate (i j : Fin 12) (h : i ≠ j) :
    Disjoint (S i ∪ T i) (S j ∪ T j) := by
  apply disjoint_left.mpr
  intro t a b
  exact h (Fin.ext ((tagBoth a).symm.trans (tagBoth b)))

end LP01.Families
