import Conjectures.TriangleLogSaving.Or04.Denied
import Conjectures.TriangleLogSaving.Or04.Lists

namespace OR04
open Finset

private lemma no_group {C : Finset ℕ} (hc : C ∈ E) (g : List Trial)
    (hg : g ∈ groups) (h : ∀ t ∈ g, hit C t) : False := by
  obtain ⟨p,hp,hv⟩ := can_lay_out h
  exact denied hc (law hc) p (enumerated ▸ (List.mem_flatMap.mpr ⟨g,hg,hp⟩ :
    p ∈ groups.flatMap layouts)) hv

theorem triple_bound : Capacity T T := by
  refine weigh (trials := triples) rfl (by decide +kernel) (Subset.refl _) ?_
  intro C hc g hg
  exact no_group hc g (List.mem_append_left _ (List.mem_append_left _ hg))

theorem quad_bound : Capacity Q V := by
  refine weigh (trials := quadsList) rfl (by decide +kernel) (by decide +kernel) ?_
  intro C hc g hg
  exact no_group hc g (List.mem_append_left _ (List.mem_append_right _ hg))

theorem mixed_bound : Capacity U W := by
  refine weigh (trials := mixed) rfl (by decide +kernel) (by decide +kernel) ?_
  intro C hc g hg
  exact no_group hc g (List.mem_append_right _ hg)

end OR04
