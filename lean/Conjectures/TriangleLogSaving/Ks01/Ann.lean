import Conjectures.TriangleLogSaving.Ks01.Join
import Conjectures.TriangleLogSaving.Ks01.Linear
import Mathlib.Tactic.FinCases

namespace KAO
open Finset

lemma sumBase (s : ℕ → ℝ) (f : ℕ → ℤ) :
    (∑ i ∈ J, (f i : ℝ)*sc s (r i)) = ∑ i ∈ I, (f i : ℝ)*KSD.Y s i := by
  unfold I
  rw [sum_range_succ, show KSD.Y s 175 = 0 by simp [KSD.Y],mul_zero,add_zero]
  exact sum_congr rfl fun i hi => by rw [KSD.Y,ite_eq_left (mem_range.mp hi)]

lemma memBase {i : ℕ} (hi : i ∈ J) : i ∈ I := by
  have : i < 175 := mem_range.mp hi
  exact mem_range.mpr (by omega)

lemma ann (d : ℕ → ℝ) (o : Mode)
    (last : ∑ i ∈ J, (lastEntry o i : ℝ) * sc d (r i) = 0) :
    ∀ l : Fin 5, (∑ i ∈ J, (vecAt o i l : ℝ) * sc d (r i)) = 0 := by
  have hz (i : ℕ) (hi : i < 175) (ho : i ∉ D) :
      ∑ j ∈ J, (adj i j : ℝ) * sc d (r j) = 0 := by
    rw [sumBase,KSD.onBase d i hi,ite_eq_right ho]
  intro l
  fin_cases l
  · refine Eq.trans (sum_congr rfl ?_) (hz 171 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i (memBase hi)]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 172 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i (memBase hi)]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 173 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i (memBase hi)]
    rfl
  · refine Eq.trans (sum_congr rfl ?_) (hz 174 (by decide) (by decide))
    intro i hi
    rw [vecAt,vecOK i (memBase hi)]
    rfl
  · exact last

def coherent (d : ℕ → ℝ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T,
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc d (r i) = sc d (r j) ∧
      ∀ x ∈ r j, x ∉ r i → d x = 0)

lemma spot (j : Fin 3) : point j.castSucc ∈ ({13,95,154} : Finset ℕ) := by
  fin_cases j <;> decide

lemma anchor (s : ℕ → ℝ) (u : ℕ) (hu : u ∈ D) (hz : s u = 0) :
    ∑ i ∈ J, (adj u i : ℝ)*sc s (r i) = 0 := by
  rw [sumBase,KSD.baseD s u hu,hz,mul_zero]

lemma special (d : ℕ → ℝ) (j : Fin 3) (T : Finset ℕ)
    (h : coherent d T) (hs : sc d {point j.castSucc} = 0) :
    ∑ i ∈ J, (lastEntry (mode j T) i : ℝ)*sc d (r i) = 0 := by
  have hin := (show ({13,95,154} : Finset ℕ) ⊆ D by decide) (spot j)
  have hn : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
  have hq : (∑ i ∈ J, (KSD.read (point j.castSucc) i : ℝ) * sc d (r i)) = 0 := by
    rw [sumBase,KSD.readOut d _ hin,hs,mul_zero]
  have extra : (∑ i ∈ J, ((if flag T = 2 then adj 130 i else
    if flag T = 1 then adj 1 i else 0 : ℤ) : ℝ) * sc d (r i)) = 0 := by
    by_cases h1 : 18 ∈ T ∧ 102 ∈ T
    · have z := ((h 102 h1.2 18 h1.1).2 (by decide +kernel)).2 130
        (by decide +kernel) (by decide +kernel)
      simp only [flag,ite_eq_left h1,ite_true]
      exact anchor d 130 (by decide) z
    by_cases h2 : 3 ∈ T ∧ 87 ∈ T
    · have z := ((h 87 h2.2 3 h2.1).2 (by decide +kernel)).2 1
        (by decide +kernel) (by decide +kernel)
      simp only [flag,ite_eq_right h1,ite_eq_left h2,ite_true,
        ite_eq_right (show (1 : Fin 3) ≠ 2 by decide)]
      exact anchor d 1 (by decide) z
    simp [flag,h1,h2]
  refine Eq.trans ?_ ((congrArg₂ (fun a b : ℝ => a+b) hq extra).trans (add_zero _))
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [lastEntry,ite_eq_right (show (mode j T).1 ≠ 3 from hn),Int.cast_add,add_mul]
  rfl

end KAO
