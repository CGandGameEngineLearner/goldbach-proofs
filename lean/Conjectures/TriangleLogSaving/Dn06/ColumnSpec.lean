import Conjectures.TriangleLogSaving.Dn06.Base

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


lemma prZero {x : ℕ} (hc : DC1429.chk (x,0) = true)
    (hp : (N-x).Prime) (hx : x.Prime) : DC1429.ok (x,0) := by
  refine ⟨hc,?_⟩
  intro p h
  change p ∈ [N-x,x] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact hp
  · exact hx

lemma prTwo {x q : ℕ} (hc : DC1429.chk (x,q) = true)
    (hn : q ≠ 0) (hp : (N-x).Prime) (hq : q.Prime) (ht : (x/q).Prime) :
    DC1429.ok (x,q) := by
  refine ⟨hc,?_⟩
  intro p h
  change p ∈ (N-x) :: (if q = 0 then [x] else [q,x/q]) at h
  simp only [hn,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hp
  · exact hq
  · exact ht

lemma prColumn (j f g l : ℕ) (hj : j < k)
    (hf : DC1429.ok (cell j 0,f)) (hg : DC1429.ok (cell j 1,g))
    (hl : DC1429.ok (cell j 2,l)) : j ∈ A := by
  refine mem_filter.mpr ⟨mem_range.mpr hj,?_⟩
  intro x hx
  have ok : ∃ p, DC1429.ok (x,p) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    interval_cases i
    · exact ⟨_,hf⟩
    · exact ⟨_,hg⟩
    · exact ⟨_,hl⟩
  obtain ⟨p,hp⟩ := ok
  obtain ⟨_,_,h1,h2,h3,h4,h5⟩ := (DC1429.rowFacts (x,p) hp).1
  change x < N/2 at h2
  exact ⟨h1,by omega,h3,h4,fun h => h5 ⟨x.sqrt,h⟩⟩

end JDN
end
