import Conjectures.TriangleLogSaving.Or04.Lists
import Conjectures.TriangleLogSaving.Or04.Row

namespace OR04
open Finset
open scoped Classical
noncomputable section

/- Check the shape of a single test without constructing the full product. -/
private def trialOK (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide ((x < 171 ∧ y < 171 ∧ z < 171 ∧ u < 171) ∧
    ((x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)))

private lemma valid_iff (t : ℕ × ℕ × ℕ × ℕ) : trialOK t = true ↔ t ∈ tests := by
  rcases t with ⟨x,y,z,u⟩
  simp only [trialOK,decide_eq_true_eq,tests,mem_filter,mem_product,D,K.D,mem_range]

private def reads (m : ℕ) (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide (m.testBit x = true ↔ ¬ m.testBit y = true) &&
    if x = z then decide (m.testBit x = true ↔ ¬ m.testBit u = true)
    else decide (m.testBit z = true ↔ m.testBit u = true)

private lemma reads_iff (C : Finset ℕ) (t : Trial) : reads (mark C) t = true ↔ hit C t := by
  rcases t with ⟨x,y,z,u⟩
  by_cases h : x = z <;> simp only [reads,hit,h,Bool.and_eq_true,
    ↓reduceIte,decide_eq_true_eq,mem_mark]

private lemma by_code {t : Trial} {n : ℕ} (hv : trialOK t = true)
    (hc : ((I \ L).filter fun i => reads (K.code false i) t).card = n) :
    t ∈ tests ∧ count B t = n := by
  constructor
  · rw [← valid_iff t]
    exact hv
  have same : ((I \ L).filter fun i => hit (r i) t) =
      ((I \ L).filter fun i => reads (K.code false i) t) := by
    apply filter_congr
    intro i hi
    rw [← mark_row hi,reads_iff]
  rw [count,B,filter_image,same,card_image_of_injOn]
  · exact hc
  · intro i hi j hj he
    exact row_inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
private lemma checks : ∀ t ∈ T ∪ Q ∪ U, trialOK t = true ∧
    ((I \ L).filter fun i => reads (K.code false i) t).card =
      (if t = special then 0 else 1) := by decide +kernel

theorem unit_simple (S : Finset Trial) (h : S ⊆ T ∪ Q) : Simple S := by
  intro t ht
  have sp : special ∉ T ∪ Q := by decide +kernel
  have ne : t ≠ special := fun e => sp (e ▸ h ht)
  obtain ⟨a,b⟩ := checks t (mem_union_left U (h ht))
  rw [ite_eq_right ne] at b
  exact by_code a b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem mixed_simple (t : Trial) (ht : t ∈ U) :
    t ∈ tests ∧ units t + count B t ≤ 2 := by
  obtain ⟨a,b⟩ := checks t (mem_union_right _ ht)
  exact ⟨(by_code a b).1,by rw [units,(by_code a b).2]; split <;> decide⟩

end
end OR04
