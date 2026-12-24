import Mathlib

theorem Conjectures.CenterManuscripts.NodeOrbitObstruction : (by
  classical
  exact ∀ (G X : Type) [Group G] [MulAction G X] (S : Set X), S.Nontrivial → (∀ x ∈ S, ∀ y ∈ S, ∃ g : G, g • x = y) → ∀ x ∈ S, ¬ ∀ g : G, g • x = x) := by
  intro G X _ _ S hn h x hx hf
  have he : ∀ z ∈ S, x = z := by
    intro z hz
    obtain ⟨g,hg⟩ := h x hx z hz
    exact (hf g).symm.trans hg
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  exact hab ((he a ha).symm.trans (he b hb))
