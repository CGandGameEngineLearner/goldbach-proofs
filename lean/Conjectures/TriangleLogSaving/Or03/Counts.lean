import Conjectures.TriangleLogSaving.Or03.Test
import Conjectures.TriangleLogSaving.Or03.Row

namespace OR03
open Finset
open scoped Classical
noncomputable section

/- Check the shape of a single test without constructing the full product. -/
private def valid (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide ((x < 171 ∧ y < 171 ∧ z < 171 ∧ u < 171) ∧
    ((x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)))

private lemma valid_iff (t : ℕ × ℕ × ℕ × ℕ) : valid t = true ↔ t ∈ tests := by
  rcases t with ⟨x,y,z,u⟩
  simp only [valid,decide_eq_true_eq,tests,mem_filter,mem_product,D,K.D,mem_range]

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
private lemma check_base : ∀ t ∈ P, valid t = true ∧
    ((I \ L).filter fun i => reads (K.code false i) t).card = 1 := by
  decide +kernel

theorem baseline : ∀ t ∈ P, t ∈ tests ∧ count B t = 1 := by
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

/- In P the first coordinate specifies which test to omit. Each listed
   family needs at most nine new cuts, hitting every remaining test. -/
private def pick (s : Trial) : Finset ℕ :=
  match s.1 with
  | 0 => {0,1,2,3,4,5,7,9,11}
  | 12 => {0,1,2,3,4,5,8,10,12}
  | 46 => {1,2,3,4,5,6,7,9,11}
  | 63 => {0,1,2,3,4,5,6,8,10}
  | 91 => {0,2,3,4,5,6,7,9,11}
  | 126 => {0,1,2,3,4,5,7,9,12}
  | 148 => {0,1,3,4,5,6,7,9,11}
  | 158 => {0,1,2,4,5,6,7,9,11}
  | 164 => {0,1,2,3,5,6,7,9,11}
  | 14 => {0,1,2,3,4,5,6,8,11}
  | 32 => {0,1,2,3,4,5,6,9,11}
  | 55 => {0,1,2,3,4,6,7,9,11}
  | 90 => {0,1,2,3,4,5,7,10,12}
  | _ => ∅

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma picks : ∀ s ∈ P, pick s ⊆ range 13 ∧ (pick s).card ≤ 9 ∧
    ∀ t ∈ P.erase s, ∃ i ∈ pick s, reads (mark (cand i)) t = true := by
  decide +kernel

theorem irredundant (admissible : ∀ {i : ℕ}, i < 13 → cand i ∈ E) :
    ∀ s ∈ P, ∃ H : Finset (Finset ℕ), H ⊆ E ∧ H.card ≤ 9 ∧
      ∀ t ∈ P.erase s, 2 ≤ count (B ∪ H) t := by
  intro s hs
  obtain ⟨sub,sz,cover⟩ := picks s hs
  have adm {i} (hi : i ∈ pick s) := admissible (mem_range.mp (sub hi))
  refine ⟨(pick s).image cand,?_,card_image_le.trans sz,?_⟩
  · intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    exact adm hi
  intro t ht
  obtain ⟨i,hi,hc⟩ := cover t ht
  have fresh : cand i ∉ B := (mem_filter.mp (adm hi)).2.1.2.1
  have pos : 0 < count B t := by rw [(baseline t (mem_erase.mp ht).2).2]; decide
  obtain ⟨U,hU⟩ := card_pos.mp pos
  obtain ⟨ub,uh⟩ := mem_filter.mp hU
  exact one_lt_card.mpr ⟨U,mem_filter.mpr ⟨mem_union_left _ ub,uh⟩,
    cand i,mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hi),(reads_iff _ _).mp hc⟩,
    fun e => fresh (e ▸ ub)⟩

end
end OR03
