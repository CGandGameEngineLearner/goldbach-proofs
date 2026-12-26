import Mathlib

namespace ON05
open Finset

/-- Transfer a maximum clique size along an injective encoding. Every vertex
    of a clique of size at least two is covered by the encoding because it has
    a partner. The smaller cliques use the hypothesis on n directly. -/
theorem transfer {α β : Type} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (U : Finset β) (f : α → β) (ok : Finset β → Prop) [DecidablePred ok]
    (test : α → α → Bool) (n : ℕ) (hn : 1 ≤ n)
    (inj : Set.InjOn f (↑P : Set α)) (incl : ∀ x ∈ P, f x ∈ U)
    (must : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ok {u,v} → ∃ x ∈ P, f x = u)
    (exactTest : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (test x y = true ↔ ok {f x,f y}))
    (lower : ∃ V : Finset α, V ⊆ P ∧ V.card = n ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → test x y = true)
    (upper : ∀ V : Finset α, V ⊆ P →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → test x y = true) → V.card ≤ n) :
    IsGreatest (↑((U.powerset.filter fun V => ∀ H ∈ V.powersetCard 2, ok H).image
      Finset.card) : Set ℕ) n := by
  constructor
  · obtain ⟨V, sub, sz, clique⟩ := lower
    have hf : Set.InjOn f (↑V : Set α) := fun _ hx _ hy => inj (sub hx) (sub hy)
    refine mem_image.mpr ⟨V.image f, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩,
      (card_image_of_injOn hf).trans sz⟩
    · intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      exact incl x (sub hx)
    · intro H hH
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hH
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs (mem_insert_self u {v}))
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hs (mem_insert_of_mem (mem_singleton_self v)))
      have hxy : x ≠ y := fun h => huv (congrArg f h)
      exact (exactTest x (sub hx) y (sub hy) hxy).mp (clique x hx y hy hxy)
  · intro k hk
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hk
    rcases le_or_gt V.card 1 with h | h
    · exact h.trans hn
    obtain ⟨hs, hcl⟩ := mem_filter.mp hv
    have sub := mem_powerset.mp hs
    have pair {u v : β} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) : ok {u,v} :=
      hcl _ (mem_powersetCard.mpr
        ⟨insert_subset hu (singleton_subset_iff.mpr hv), card_pair huv⟩)
    let W := P.filter fun x => f x ∈ V
    have hw : W ⊆ P := filter_subset _ _
    have imageW : W.image f = V := by
      ext u
      constructor
      · intro hu
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        exact (mem_filter.mp hx).2
      · intro hu
        obtain ⟨v,hv,hvu⟩ := exists_mem_ne h u
        obtain ⟨x,hx,he⟩ := must u (sub hu) v (sub hv) hvu.symm (pair hu hv hvu.symm)
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, he.symm ▸ hu⟩, he⟩
    rw [← imageW]
    refine card_image_le.trans (upper W hw ?_)
    intro x hx y hy hxy
    apply (exactTest x (hw hx) y (hw hy) hxy).mpr
    exact pair (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (fun he => hxy (inj (hw hx) (hw hy) he))

end ON05
