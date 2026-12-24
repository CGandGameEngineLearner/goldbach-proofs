import Conjectures.TriangleLogSaving.Ny04.Kernel
import Conjectures.TriangleLogSaving.Ny04.Midpoint
import Conjectures.TriangleLogSaving.Ny04.Combine
import Conjectures.TriangleLogSaving.Ny04.Edges

namespace XFour
open Finset

lemma failureFrom (p q i j k : ℕ) (hx : Witness p q i j k) :
    ∃ a b : ℕ → ℝ, hit {p,q} a b ∧ ∀ l ∈ (I \ {p,q}) \ {i,j,k}, sc a (r l) = sc b (r l) := by
  obtain ⟨pq,hq,hi,hj,hk,hd,hc⟩ := hx
  have hp : p ∈ I := mem_range.mpr (lt_trans pq (mem_range.mp hq))
  obtain ⟨ij,hjI⟩ := Extension.ordered i hi j hj
  obtain ⟨jk,hkI⟩ := Extension.ordered j hjI k (mem_inter.mp hk).2
  obtain ⟨m,mp,mi,mj,mk⟩ := midpoint i j k hi hj hk
  obtain ⟨u,v,s,t,w,hn,hr⟩ := relation_of hc
  let f (x : ℕ) : ℝ := (if x = p then u else 0) + (if x = q then v else 0) +
    (if x = i then s else 0) + (if x = j then t else 0) + (if x = k then w else 0)
  have a : p ∉ ({i,j,k} : Finset ℕ) := disjoint_left.mp hd (by simp)
  have b : q ∉ ({i,j,k} : Finset ℕ) := disjoint_left.mp hd (by simp)
  simp only [mem_insert,mem_singleton,not_or] at a b
  obtain ⟨pi,pj,pk⟩ := a
  obtain ⟨qi,qj,qk⟩ := b
  refine combine {p,q} {i,j,k} f m ?_ ?_ ?_ mp ?_
  · rcases hn with h|h|h|h|h
    · exact ⟨p,hp,by simpa [f,pq.ne,pi,pj,pk] using h⟩
    · exact ⟨q,hq,by simpa [f,pq.ne',qi,qj,qk] using h⟩
    · exact ⟨i,hi,by simpa [f,Ne.symm pi,Ne.symm qi,ij.ne,(lt_trans ij jk).ne] using h⟩
    · exact ⟨j,hjI,by simpa [f,Ne.symm pj,Ne.symm qj,ij.ne',jk.ne] using h⟩
    · exact ⟨k,hkI,by simpa [f,Ne.symm pk,Ne.symm qk,(lt_trans ij jk).ne',jk.ne'] using h⟩
  · intro l hl
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hl
    obtain ⟨⟨_,lp,lq⟩,li,lj,lk⟩ := hl
    simp [f,lp,lq,li,lj,lk]
  · intro l hl out
    have bound : l < 179 := mem_range.mp hl
    have low : ¬ l < 171 := fun h => out (mem_range.mpr h)
    have temp := hr (l-171) (mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le (le_of_not_gt low)] at temp
    simpa only [f,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
      ite_eq_left hp,ite_eq_left hq,ite_eq_left hi,ite_eq_left hjI,ite_eq_left hkI] using temp
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact mi
    · exact mj
    · exact mk

end XFour
