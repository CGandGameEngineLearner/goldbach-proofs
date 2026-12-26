import Conjectures.TriangleLogSaving.Or01.Denied
import Conjectures.TriangleLogSaving.Or01.Orient
import Conjectures.TriangleLogSaving.Or01.Eliminate

namespace OR01
open Finset
open scoped Classical

private lemma orthogonal {t : Trial} (ht : t ∈ residual) :
    ∀ C ∈ E, hit C t → ∀ u ∈ P, ¬ hit C u := by
  intro C hc h u hu he
  have p : P = trials.toFinset := by decide +kernel
  rw [p,List.mem_toFinset] at hu
  have hg : [t,u] ∈ groups :=
    List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
  obtain ⟨ab,ha,hr⟩ := can_lay_out (l := [t,u]) (C := C) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact h
    · exact he)
  exact denied hc (law hc) ab (enumerated ▸ (List.mem_flatMap.mpr ⟨[t,u],hg,ha⟩ :
    ab ∈ groups.flatMap layouts)) hr

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
private lemma residual_subset : ∀ t ∈ residual, t ∈ singles := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
private lemma sizes :
    residual.toFinset.card = 51 ∧
    (residual.toFinset.filter fun t => t.1 = 55).card = 46 ∧
    (residual.toFinset.filter fun t => t.1 = 148).card = 5 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem conclusion (scan : (gaps.filter fun t => t.1 = t.2.2.1 ∧ count B t = 1 ∧ t ∉ P) =
    singles.toFinset) :
    X.card = 51 ∧ (X.filter fun t => t.1 = 55).card = 46 ∧
    (X.filter fun t => t.1 = 148).card = 5 := by
  have hs (t : Trial) : t ∈ singles ↔ t ∈ gaps ∧ t.1 = t.2.2.1 ∧ count B t = 1 ∧ t ∉ P := by
    rw [← List.mem_toFinset,← scan,mem_filter]
  have eq : X = residual.toFinset := by
    ext t
    rw [X, mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hg,he,hc,hp,hh⟩
      by_contra h
      obtain ⟨C,hC,ht,u,hu,ha⟩ := eliminated (t := t) ((hs t).mpr ⟨hg,he,hc,hp⟩) h
      exact hh C hC ht u hu ha
    · intro ht
      obtain ⟨hg,he,hc,hp⟩ := (hs t).mp (residual_subset t ht)
      exact ⟨hg,he,hc,hp,orthogonal (t := t) ht⟩
  rw [eq]
  exact sizes

end OR01
