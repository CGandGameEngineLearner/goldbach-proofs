import Conjectures.TriangleLogSaving.Gu02.Defs

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

theorem noSym (n m b : ℕ) (X : Finset ℕ) (hb : n < 2*(b*m)) (hn : 100000 ≤ n)
    (hX : ∀ x ∈ X, 5*x ≤ n) (ha : asym X) :
    let Y := B m b X
    let Z := C m b X
    (∀ z : ℤ, ∀ s : ℤ, s = 1 ∨ s = -1 →
      ¬ (∀ x : ℤ, (∃ u ∈ Y, x = s*(u:ℤ) + z) ↔ ∃ c ∈ Z, x = (c:ℤ))) := by
  have hne : X.Nonempty := by
    by_contra h
    apply ha 0
    exact fun x hx => (h ⟨x,hx⟩).elim
  let a := X.min' hne
  let c := X.max' hne
  have h1 : a ∈ X := min'_mem X hne
  have h2 : c ∈ X := max'_mem X hne
  have h3 (x : ℕ) (hx : x ∈ X) : a ≤ x := min'_le _ _ hx
  have h4 (x : ℕ) (hx : x ∈ X) : x ≤ c := le_max' _ _ hx
  have h5 := hX a h1
  have h6 := hX c h2
  have h7 (x : ℕ) (hx : x ∈ B m b X) : a ≤ x := by
    simp only [B,mem_union,mem_image] at hx
    rcases hx with (h|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩
    · exact h3 _ h
    · have := h3 _ hy
      omega
    · have := h3 _ hy
      omega
  have hb1 : a ∈ B m b X := mem_union_left _ (mem_union_left _ h1)
  have hc1 : a ∈ C m b X := mem_union_left _ (mem_union_left _ h1)
  have hb2 (x : ℕ) (hx : x ∈ X) : x+420+b*m ∈ B m b X :=
    mem_union_right _ (mem_image_of_mem _ hx)
  dsimp only
  intro z s hs he
  have f (x : ℕ) (hx : x ∈ B m b X) : ∃ y ∈ C m b X, s*(x:ℤ)+z = y :=
    (he _).mp ⟨x,hx,rfl⟩
  rcases hs with rfl|rfl
  · obtain ⟨x,hx,e⟩ := (he a).mpr ⟨a,hc1,rfl⟩
    have xh := h7 _ hx
    obtain ⟨y,hy,f1⟩ := f a hb1
    have zl : z = 0 := by
      change y ∈ C m b X at hy
      simp only [C,mem_union,mem_image] at hy
      rcases hy with (h|⟨w,_,rfl⟩)|⟨w,_,rfl⟩
      · have := h3 _ h
        omega
      · omega
      · omega
    obtain ⟨w,hw,ew⟩ := f (c+210) (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h2)))
    simp only [C,mem_union,mem_image] at hw
    rcases hw with (h|⟨u,_,rfl⟩)|⟨u,_,rfl⟩
    · have := h4 _ h
      omega
    · omega
    · omega
  · obtain ⟨y,hy,ey⟩ := f a hb1
    have lim : z ≤ (a:ℤ)+c+420+↑(b*m) := by
      simp only [C,mem_union,mem_image] at hy
      rcases hy with (h|⟨w,h,rfl⟩)|⟨w,h,rfl⟩ <;> have := h4 _ h <;> omega
    apply ha (z-420-↑(b*m))
    intro x hx
    obtain ⟨v,hv,ev⟩ := f _ (hb2 x hx)
    simp only [C,mem_union,mem_image] at hv
    rcases hv with (h|⟨w,_,rfl⟩)|⟨w,_,rfl⟩
    · exact ⟨v,h,by omega⟩
    · omega
    · omega
