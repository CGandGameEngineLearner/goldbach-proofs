import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Admit

open Finset
open scoped Classical
namespace AsymG

theorem direct {n D : ℕ} (C : Finset ℕ) : flip n (keep n D C) ⊆ C ∧
    Disjoint (flip n ((keep n D C).image (· + D))) C := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2.2.2.1
  · refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hp).2.2.2.2

end AsymG
