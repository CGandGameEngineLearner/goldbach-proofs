import Conjectures.TriangleLogSaving.Gc06.Arena

open Finset
open scoped Classical
noncomputable section
namespace TileC

theorem witness {k : ℕ} (A : Finset ℤ) (t : Job k → ℤ)
    (s : Ix k → ℤ) (S H : ℤ) (ho : (∀ x ∈ A, ∀ i, t i < x) ∨ (∀ x ∈ A, ∀ i, x < t i))
    (hg : 2*k*(allF s).card ≤ A.card) (ha : A.Nonempty)
    (ht : ∀ T ⊆ A, A.card ≤ 2*T.card → ∀ b : ℤ, (∀ x ∈ T, passes H S (x+b)) → b ∈ rest s S) :
    ∃ f : ℤ → ℤ, ∀ b : ℤ, b ∉ allF s → ∃ x ∈ A, (b ∈ ports s S ∨ ¬ passes H S (x+b)) ∧
      ∀ y ∈ univ.image (fun j => t (Sum.inl j)), b+x-y ∉ allF s ∧ f b < f (b+x-y) := by
  have orient : ∃ f : ℤ → ℤ, ∀ x ∈ A, ∀ i b, f b < f (b+x-t i) := by
    rcases ho with h | h
    · exact ⟨fun z => z, fun x hx i b => by have := h x hx i; dsimp only; omega⟩
    · exact ⟨fun z => -z, fun x hx i b => by have := h x hx i; dsimp only; omega⟩
  obtain ⟨f,hf⟩ := orient
  refine ⟨f,?_⟩
  intro b hb
  let D := ((univ : Finset (Fin k)) ×ˢ allF s).image fun p => p.2 + t (.inl p.1) - b
  let T := A \ D
  have hd : D.card ≤ k*(allF s).card := card_image_le.trans (by simp)
  have hs : T ⊆ A := sdiff_subset
  have hc : A.card ≤ 2*T.card := by
    have hl : A.card - D.card ≤ T.card := le_card_sdiff D A
    rw [mul_assoc] at hg
    omega
  have hex : ∃ x ∈ T, b ∈ ports s S ∨ ¬ passes H S (x+b) := by
    by_cases hp : b ∈ ports s S
    · have := card_pos.mpr ha
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      exact ⟨x,hx,.inl hp⟩
    by_contra! no
    exact hp ((mem_union.mp (ht T hs hc b (fun x hx => (no x hx).2))).resolve_left hb)
  obtain ⟨x,hx,hp⟩ := hex
  refine ⟨x,hs hx,hp,?_⟩
  intro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  refine ⟨fun h => (mem_sdiff.mp hx).2 ?_,hf x (hs hx) (.inl j) b⟩
  exact mem_image.mpr ⟨(j,b+x-t (.inl j)),mem_product.mpr ⟨mem_univ _,h⟩,by dsimp; omega⟩

end TileC
