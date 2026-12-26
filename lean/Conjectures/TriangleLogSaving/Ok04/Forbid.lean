import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Rank
import Conjectures.TriangleLogSaving.Oh05.Separation

namespace Summit.OK4

open Finset Summit.Gale

/- Restrict the five balance equations to the five exceptional rows.
The nonzero minor forces all five remaining readings to vanish. -/
theorem forbid {a b c x y : ℕ} {d : ℕ → ℝ}
    (ha : a < b) (hb : b < c) (hc : c < 176) (hx : x ∈ I) (hy : y ∈ I)
    (hne : x ≠ y) (xx : x ∉ ({a,b,c} : Finset ℕ)) (yy : y ∉ ({a,b,c} : Finset ℕ))
    (nz : dot (normal (g a) (g b) (g c) (g x)) (g y) ≠ 0)
    (hz : ∀ i ∈ I, i ∉ ({a,b,c,x,y} : Finset ℕ) → lin d i = 0) : ∀ i ∈ D, d i = 0 := by
  have ai : a ∈ I := mem_range.mpr (ha.trans (hb.trans hc))
  have bi : b ∈ I := mem_range.mpr (hb.trans hc)
  have ci : c ∈ I := mem_range.mpr hc
  have sub : ({a,b,c,x,y} : Finset ℕ) ⊆ I := by
    exact insert_subset ai (insert_subset bi (insert_subset ci
      (insert_subset hx (singleton_subset_iff.mpr hy))))
  simp only [mem_insert,mem_singleton,not_or] at xx yy
  have outA : a ∉ ({b,c,x,y} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton, not_or]
    exact ⟨ha.ne,(ha.trans hb).ne, Ne.symm xx.1,Ne.symm yy.1⟩
  have outB : b ∉ ({c,x,y} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨hb.ne,Ne.symm xx.2.1,Ne.symm yy.2.1⟩
  have outC : c ∉ ({x,y} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨Ne.symm xx.2.2,Ne.symm yy.2.2⟩
  have outX : x ∉ ({y} : Finset ℕ) := fun h => hne (mem_singleton.mp h)
  have key (k : Fin 5) :
      lin d a * ((g a).get k : ℝ) + lin d b * ((g b).get k : ℝ) +
      lin d c * ((g c).get k : ℝ) + lin d x * ((g x).get k : ℝ) +
      lin d y * ((g y).get k : ℝ) = 0 := by
    have h := balance d k
    rw [← sum_subset sub (fun i hi miss => by rw [hz i hi miss, zero_mul])] at h
    rw [sum_insert outA, sum_insert outB, sum_insert outC, sum_insert outX,
      sum_singleton] at h
    simp only [add_assoc]
    exact h
  obtain ⟨za,zb,zc,zx,zy⟩ := independent nz key
  apply full_rank
  intro i hi
  by_cases e : i ∈ ({a,b,c,x,y} : Finset ℕ)
  · simp only [mem_insert,mem_singleton] at e
    rcases e with rfl | rfl | rfl | rfl | rfl
    · exact za
    · exact zb
    · exact zc
    · exact zx
    · exact zy
  · exact hz i hi e

end Summit.OK4
