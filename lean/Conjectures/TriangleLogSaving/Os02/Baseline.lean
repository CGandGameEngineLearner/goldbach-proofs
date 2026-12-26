import Conjectures.TriangleLogSaving.Os02.Trials
import Conjectures.TriangleLogSaving.Os02.Row

namespace OS02
open Finset
open scoped Classical
noncomputable section

/- Check the shape of a single test without constructing the full product. -/
private def shape (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide ((x < 171 ∧ y < 171 ∧ z < 171 ∧ u < 171) ∧
    ((x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)))

private lemma valid_iff (t : ℕ × ℕ × ℕ × ℕ) : shape t = true ↔ t ∈ tests := by
  rcases t with ⟨x,y,z,u⟩
  simp only [shape,decide_eq_true_eq,tests,mem_filter,mem_product,D,K.D,mem_range]

private def reads (m : ℕ) (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide (m.testBit x = true ↔ ¬ m.testBit y = true) &&
    if x = z then decide (m.testBit x = true ↔ ¬ m.testBit u = true)
    else decide (m.testBit z = true ↔ m.testBit u = true)

private lemma reads_iff (C : Finset ℕ) (t : Trial) : reads (mark C) t = true ↔ hit C t := by
  rcases t with ⟨x,y,z,u⟩
  by_cases h : x = z <;> simp only [reads,hit,h,Bool.and_eq_true,
    ↓reduceIte,decide_eq_true_eq,mem_mark]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma check_base : ∀ t ∈ T, shape t = true ∧
    ((I \ L).filter fun i => reads (K.code false i) t).card = 1 := by
  decide +kernel

theorem baseline : ∀ t ∈ T, t ∈ tests ∧ count B t = 1 := by
  intro t ht
  obtain ⟨hv,hc⟩ := check_base t ht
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

end
end OS02
