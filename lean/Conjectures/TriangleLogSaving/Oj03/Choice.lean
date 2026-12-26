import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open Finset
open scoped Classical

def unOrder : List ℕ := [37,47,121,103,30,173,175]

def unRun : List ℕ → List ℕ → Bool → Bool
  | [], _, b => b
  | i :: l, used, b => (thin i).all fun q =>
      if q.all (fun x => !(used.contains x)) then
        unRun l (q ++ used) (b && decide (q.toFinset = best i))
      else true

theorem unSound (f : ℕ → Finset ℕ)
    (ho : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (f i) (f j))
    (h : ∀ i ∈ G, ∃ q ∈ thin i, f i = q.toFinset)
    {l used : List ℕ} {b : Bool} (hn : l.Nodup) (hg : ∀ i ∈ l, i ∈ G)
    (hu : ∀ i ∈ l, ∀ x ∈ f i, x ∉ used) (hr : unRun l used b = true) :
    b = true ∧ ∀ i ∈ l, f i = best i := by
  induction l generalizing used b with
  | nil => exact ⟨hr, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    have hiG := hg i (List.mem_cons_self)
    have hl : ∀ j ∈ l, j ∈ G := fun j hj => hg j (List.mem_cons_of_mem i hj)
    obtain ⟨q, hq, hfi⟩ := h i hiG
    have ha : q.all (fun x => !(used.contains x)) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      have hx' : x ∈ f i := hfi.symm ▸ (List.mem_toFinset.mpr hx : x ∈ q.toFinset)
      have hnot := hu i List.mem_cons_self x hx'
      simp [hnot]
    rw [unRun] at hr
    have hs := List.all_eq_true.mp hr q hq
    rw [ite_eq_left ha] at hs
    have hu' : ∀ j ∈ l, ∀ x ∈ f j, x ∉ q ++ used := by
      intro j hj x hx hxx
      rcases List.mem_append.mp hxx with hm | hm
      · have hne : i ≠ j := by
          intro e
          exact hi (e.symm ▸ hj)
        have hm' : x ∈ f i := by rw [hfi]; exact List.mem_toFinset.mpr hm
        exact disjoint_left.mp (ho i hiG j (hl j hj) hne) hm' hx
      · exact hu j (List.mem_cons_of_mem i hj) x hx hm
    obtain ⟨hb, he⟩ := ih hn' hl hu' hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨hb.1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hfi.trans hb.2
    · exact he j hj

theorem unique (f : ℕ → Finset ℕ)
    (ho : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (f i) (f j))
    (h : ∀ i ∈ G, ∃ q ∈ thin i, f i = q.toFinset) : ∀ i ∈ G, f i = best i := by
  have hG : unOrder.toFinset = G := by decide +kernel
  have hnd : unOrder.Nodup := by decide +kernel
  have hr : unRun unOrder [] true = true := by decide +kernel
  have hg : ∀ i ∈ unOrder, i ∈ G := by
    rw [← hG]
    exact fun _ hi => List.mem_toFinset.mpr hi
  have hgood := (unSound f ho h hnd hg (by simp) hr).2
  intro i hi
  exact hgood i (List.mem_toFinset.mp (hG.symm ▸ hi))

end J
