import Conjectures.TriangleLogSaving.Ks05.Join
import Conjectures.TriangleLogSaving.Ks05.Linear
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

lemma anchor (s : ℕ → ℝ) (u : ℕ) (hu : u ∈ D) (hz : s u = 0) :
    ∑ i ∈ J, (adj u i : ℝ)*sc s (r i) = 0 := by
  rw [sumBase,KSD.baseD s u hu,hz,mul_zero]

end KAO
