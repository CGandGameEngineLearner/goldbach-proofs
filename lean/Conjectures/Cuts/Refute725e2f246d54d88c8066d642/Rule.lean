import Conjectures.Cuts.Refute725e2f246d54d88c8066d642.Test
import Conjectures.TriangleLogSaving.Oi02.Partition

namespace EightTests
open Finset Orchard Orchard.Seeds

def free (h : ℕ → Finset ℕ) :=
  ∀ F ∈ N.powersetCard 4, ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ i ∈ F, Orchard.lin (h i) m = 0

theorem old_in : keep ⊆ N := by decide +kernel
theorem new_in : G ⊆ N := by decide +kernel
theorem separate : Disjoint keep G := by decide +kernel

theorem listed {h : ℕ → Finset ℕ} (hk : ∀ i ∈ keep, h i = r i)
    (hc : Set.InjOn h ↑N) (validRow : ∀ i ∈ G, h i ⊆ D ∧ (h i).card ≤ 85 ∧ allowed (h i))
    (hf : free h) {i k : ℕ} (hi : i ∈ G) (hu : hit (h i) k) : h i ∈ normal ∪ family := by
  classical
  obtain ⟨hd,hs,ha⟩ := validRow i hi
  apply lookup
  refine mem_filter.mpr ⟨?_,ha⟩
  have ne : (h i).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hu
    simp [hit,splitAt] at hu
  have nb : h i ∉ B := by
    intro hB
    obtain ⟨j,hj,e⟩ := mem_image.mp hB
    have eq : j = i := hc (old_in hj) (new_in hi) ((hk _ hj).trans e)
    exact disjoint_left.mp separate hj (eq.symm ▸ hi)
  refine mem_filter.mpr ⟨mem_powerset.mpr hd,ne,hs,nb,?_⟩
  rintro ⟨F,hF,m,hm,hz⟩
  obtain ⟨sub,n⟩ := mem_powersetCard.mp hF
  have hsub : insert (h i) B ⊆ N.image h := by
    apply insert_subset (mem_image_of_mem _ (new_in hi))
    intro V hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨j,old_in hj,hk j hj⟩
  let T := N.filter (fun j => h j ∈ F)
  have he : T.image h = F := by
    ext V
    constructor
    · intro hV
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hV
      exact (mem_filter.mp hj).2
    · intro hV
      obtain ⟨j,hj,e⟩ := mem_image.mp (hsub (sub hV))
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,e.symm ▸ hV⟩,e⟩
  have hT : T ⊆ N := filter_subset ..
  have ht : T.card = 4 := by
    rw [← card_image_iff.mpr (hc.mono (show (↑T : Set ℕ) ⊆ ↑N from hT)),he,n]
  exact hf T (mem_powersetCard.mpr ⟨hT,ht⟩) ⟨m,hm,fun j hj => hz (h j) (mem_filter.mp hj).2⟩

end EightTests
