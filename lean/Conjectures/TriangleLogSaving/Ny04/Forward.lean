import Conjectures.TriangleLogSaving.Ny04.ForwardCover
import Conjectures.TriangleLogSaving.Ny04.ForwardCert
namespace XFour
open Finset

namespace Catalog

lemma matchPair {p q n : ℕ} {c : Row} {d : Coeff} (pq : p < q)
    (hc : ok n c d) (pc : endpoint n c d p) (qc : endpoint n c d q)
    (hn : 38 ≤ n) : p = d.p ∧ q = d.q := by
  have lt := hc.2.2.2.2 hn
  have ep := pc.2.2 hn
  have eq := qc.2.2 hn
  omega

lemma assemble {p q n : ℕ} {c : Row} {d : Coeff} (hq : q ∈ I) (pq : p < q)
    (hc : ok n c d) (pc : endpoint n c d p) (qc : endpoint n c d q)
    (a : p < 28 ∨ c.x ≠ 0 ∨ (38 ≤ n ∧ d.p = 31 ∧ d.q = 138)) :
    Witness p q c.i c.j c.k ∧
    (28 ≤ p → ({p,q} : Finset ℕ) ≠ {31,138} → ∃ x ∈ D, through x = target c) := by
  constructor
  · obtain ⟨hi,hj,hk⟩ := hc.1
    refine ⟨pq,hq,hi,hj,hk,?_,?_⟩
    · apply disjoint_left.mpr
      intro x hx hx'
      rcases mem_insert.mp hx with rfl|eq
      · exact pc.1 hx'
      · exact qc.1 ((mem_singleton.mp eq) ▸ hx')
    · by_cases lt : n < 38
      · refine Or.inl ⟨c.color,?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact pc.2.1 lt _ (mem_singleton_self _)
        rcases mem_insert.mp hy with rfl|hy
        · exact qc.2.1 lt _ (mem_singleton_self _)
        exact hc.2.2.1 lt y hy
      · have ge := le_of_not_gt lt
        obtain ⟨ep,eq⟩ := matchPair pq hc pc qc ge
        refine Or.inr ⟨d.u,d.v,d.s,d.t,d.w,?_⟩
        rw [ep,eq]
        exact hc.2.2.2.1 ge
  · intro h28 ne
    rcases a with l|hn|⟨ge,ct,cu⟩
    · exact False.elim ((not_lt.mpr h28) l)
    · exact ⟨c.x,hc.2.1 hn⟩
    · obtain ⟨ep,eq⟩ := matchPair pq hc pc qc ge
      exact False.elim (ne (by rw [ep,eq,ct,cu]))

end Catalog

lemma forward (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) (pq : p < q) (bad : ¬ goodPair p q) :
    ∃ i j k, Witness p q i j k ∧
      (28 ≤ p → ({p,q} : Finset ℕ) ≠ {31,138} → ∃ x ∈ D, through x = {i,j,k}) := by
  obtain ⟨n,hn,hp',hq'⟩ := Catalog.choose hp hq pq bad
  exact ⟨(Catalog.row n).i,(Catalog.row n).j,(Catalog.row n).k,
    Catalog.assemble hq pq (Catalog.rowsOK n hn) (Catalog.edgesOK n hn p hp hp'.1)
      (Catalog.edgesOK n hn q hq hq') hp'.2⟩

end XFour
