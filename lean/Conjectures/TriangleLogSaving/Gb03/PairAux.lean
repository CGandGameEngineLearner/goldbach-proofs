import Conjectures.TriangleLogSaving.Gb03.Scatter

open Finset
open scoped Classical
noncomputable section
namespace TideB.PairAux

variable {N m : ℕ} {v : V} {U : USet} {t : Picks}

theorem inWide {Z : Finset ℤ} {y : ℤ} :
    y ∈ wide v Z ↔ y-B v ∈ Z ∨ y+B v ∈ Z := by
  constructor
  · intro hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    simp only [wings,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact Or.inl (by simpa using hx)
    · exact Or.inr (by simpa using hx)
  · rintro (hx|hx)
    · exact mem_biUnion.mpr ⟨_,hx,mem_image.mpr ⟨B v,by simp [wings],by omega⟩⟩
    · exact mem_biUnion.mpr ⟨_,hx,mem_image.mpr ⟨-B v,by simp [wings],by omega⟩⟩

theorem armTest (v : V) (hp : 0 < R v) (r : ℤ) :
    (∀ b ∈ wings v, b+r ∈ arms v) ↔ r = 1100*R v ∨ r = -1100*R v := by
  have list (z : ℤ) (hz : z ∈ arms v) :
      z = 0 ∨ z = R v ∨ z = 10*R v ∨ z = 1000*R v ∨ z = 1200*R v ∨
      z = -R v ∨ z = -10*R v ∨ z = -1000*R v ∨ z = -1200*R v := by
    rcases mem_union.mp hz with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he <;>
      fin_cases i <;> norm_num [D]
  constructor
  · intro h
    have h1 := list _ (h (B v) (by simp [wings]))
    have h2 := list _ (h (-B v) (by simp [wings]))
    unfold B at h1 h2
    omega
  · have pos (i : Fin 5) : D v i ∈ arms v :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have neg (i : Fin 5) : -D v i ∈ arms v :=
      mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    intro hr b hb
    simp only [wings,mem_insert,mem_singleton,B] at hb
    rcases hr with rfl|rfl <;> rcases hb with rfl|rfl
    · convert pos 4 using 1
      norm_num [D]; ring
    · convert pos 3 using 1
      norm_num [D]; ring
    · convert neg 3 using 1
      norm_num [D]; ring
    · convert neg 4 using 1
      norm_num [D]; ring

theorem readWide (h : Ready N m v U t) (y : ℤ) :
    let Z := board v U t
    (if y-1100*R v ∈ wide v Z then (1:ℝ) else 0) +
    (if y+1100*R v ∈ wide v Z then (1:ℝ) else 0) =
    mark Z v 3 y + mark Z v 4 y := by
  intro Z
  have one (z : ℤ) :
      (if z ∈ wide v Z then (1:ℝ) else 0) = col Z (B v) z := by
    have hn (hl : z-B v ∈ Z) (hr : z+B v ∈ Z) : False := by
      have he := ((scatter h.toDry).2.1 _ hl (B v) (by simp [wings]) _ hr (-B v)
        (by simp [wings]) (by omega)).2
      have := h.ds
      unfold B at he
      omega
    simp only [inWide,col]
    by_cases hl : z-B v ∈ Z
    · simp [hl]
      exact hn hl
    simp [hl]
  rw [one,one]
  norm_num [mark,D,col,B]
  simp only [show y-1100*R v-100*R v=y-1200*R v by ring,
      show y-1100*R v+100*R v=y-1000*R v by ring,
      show y+1100*R v-100*R v=y+1000*R v by ring,
      show y+1100*R v+100*R v=y+1200*R v by ring]
  ac_rfl

end TideB.PairAux
