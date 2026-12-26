import Conjectures.TriangleLogSaving.Pa05.Meet.Cases
import Conjectures.TriangleLogSaving.Pa05.Meet.Trees0
import Conjectures.TriangleLogSaving.Pa05.Meet.Trees4

namespace CollisionSpan
open XFour Finset
namespace PairForest
theorem all_cases {q : ℕ × ℕ × ℕ} (h : q ∈ cases5) : covered q := by
  simp only [cases5,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24

end PairForest

theorem exceptional_lower (checks : ∀ k ∈ range 42, criterion k) (k l m : ℕ)
    (h : (k,l,m) ∈ cases5) :
    m ≤ Module.finrank ℝ (one k ⊔ one l : Submodule ℝ V) :=
  PairForest.sound checks k l m (PairForest.all_cases h)

end CollisionSpan
