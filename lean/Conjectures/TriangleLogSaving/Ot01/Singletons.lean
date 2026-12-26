import Conjectures.TriangleLogSaving.Ot01.Groups
import Conjectures.TriangleLogSaving.Ot01.WDefs

namespace OT01
open Finset
open scoped Classical

variable {X : Family} {C F J : Finset ℕ} {j l h : ℕ}

lemma test_one {Y : Family} (t : Tests Y l h) (eq : Y = {C}) (i) (il : l ≤ i) (ih : i < h) :
    flag (mark C) i = true := by
  obtain ⟨Z,hz,r⟩ := t i il ih
  rw [eq,mem_singleton] at hz
  exact hz ▸ r

lemma test_pair {Y : Family} (t : Tests Y l h) (eq : Y = {C,F}) :
    coversTwo (mark C) (mark F) l h := by
  intro i il ih
  obtain ⟨Z,hz,r⟩ := t i il ih
  rw [eq,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact Or.inl r
  · exact Or.inr r

lemma test_three {Y : Family} (t : Tests Y l h) (eq : Y = {C,F,J}) :
    coversThree (mark C) (mark F) (mark J) l h := by
  intro i il ih
  obtain ⟨Z,hz,r⟩ := t i il ih
  rw [eq,mem_insert,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr r)

lemma singleton_info (e : eleven X) (a : Rules X)
    (k : j ∈ ({6,7,8} : Finset ℕ)) (n : (G X j).card = 1) (hc : C ∈ G X j) :
    total C = 0 ∧ (j = 6 → Silent (mark C) 20 35) ∧
      (j = 7 → Silent (mark C) 14 20 ∧ Silent (mark C) 25 35) ∧
      (j = 8 → flag (mark C) 26 = false) := by
  have g : G X j = {C} := by
    obtain ⟨U,eq⟩ := card_eq_one.mp n
    have hh := hc
    rw [eq,mem_singleton] at hh
    rw [eq,hh]
  have old := oldG hc
  have r := a _ old
  have sm := (e.2.1 _ old).1
  have b := keyG hc
  have form' := form r
  rw [b] at form'
  have zero : total C = 0 := by
    by_contra z
    obtain ⟨u,hu,_,_⟩ := description sm r k b z
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · have f := (tFacts hu).2.1
      have h := test_one (pre e a).1 g
      simp [h 6 (by decide) (by decide),h 7 (by decide) (by decide)] at f
    · have f := (uFacts hu).2.1
      have h := test_one (pre e a).2.1 g
      simp [h 8 (by decide) (by decide),h 9 (by decide) (by decide)] at f
    · have f := wFacts hu
      have h := test_one (pre e a).2.2 g
      simp [h 10 (by decide) (by decide),h 11 (by decide) (by decide),
        h 12 (by decide) (by decide),h 13 (by decide) (by decide)] at f
  refine ⟨zero,?_,?_,?_⟩
  · rintro rfl
    have h := test_one (pre e a).1 g
    apply silent
    simpa [shape,zero,h 6 (by decide) (by decide),h 7 (by decide) (by decide)] using form'
  · rintro rfl
    have h := test_one (pre e a).2.1 g
    have q : quiet (flag (mark C)) 14 20 = true ∧ quiet (flag (mark C)) 25 35 = true := by
      simpa [shape,zero,h 8 (by decide) (by decide),h 9 (by decide) (by decide)] using form'
    exact ⟨silent q.1,silent q.2⟩
  · rintro rfl
    have h := test_one (pre e a).2.2 g
    simpa [shape,zero,h 10 (by decide) (by decide),h 11 (by decide) (by decide),
      h 12 (by decide) (by decide),h 13 (by decide) (by decide)] using form'

lemma idle_one (e : eleven X) (a : Rules X) (k : j ∈ ({6,7,8} : Finset ℕ))
    (n : (G X j).card = 1) : 1 ≤ (idle X j).card := by
  obtain ⟨C,hc⟩ := card_pos.mp (by omega : 0 < (G X j).card)
  have z := (singleton_info e a k n hc).1
  apply card_pos.mpr
  refine ⟨C,mem_sdiff.mpr ⟨hc,fun h => ?_⟩⟩
  exact (live_iff (e.2.1 _ (oldG hc)).1.1).mp (mem_filter.mp h).2 z

lemma upper_four (e : eleven X) (a : Rules X) : (act X).card ≤ 4 := by
  obtain ⟨u,v,w⟩ := counts e a
  obtain ⟨p,q⟩ := limited e a
  have i := idle_one e a (j := 6) (by decide)
  have j := idle_one e a (j := 7) (by decide)
  have k := idle_one e a (j := 8) (by decide)
  by_cases t : (G X 6).card = 1
  · have := i t
    omega
  by_cases t' : (G X 7).card = 1
  · have := j t'
    omega
  have := k (by omega)
  omega

end OT01
