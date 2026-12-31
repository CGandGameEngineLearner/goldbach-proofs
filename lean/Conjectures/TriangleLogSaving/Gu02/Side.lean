import Conjectures.TriangleLogSaving.Gu02.NoSym

open Finset
namespace ShiftR

private def put (m b : ℕ) (t : Bool) (p : ℕ × Fin 3) : ℕ :=
  p.1 + 210 * p.2.val + (if p.2.val = 2 ∨ (t = true ∧ p.2.val = 1) then b*m else 0)

private def src (X : Finset ℕ) := X ×ˢ (univ : Finset (Fin 3))

private theorem srcMem {X : Finset ℕ} {p : ℕ × Fin 3} : p ∈ src X ↔ p.1 ∈ X := by
  simp [src]

private theorem im (m b : ℕ) (X : Finset ℕ) (t : Bool) :
    (src X).image (put m b t) = if t then C m b X else B m b X := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨⟨y,i⟩, hy, rfl⟩
    have h : y ∈ X := srcMem.mp hy
    cases t <;> fin_cases i <;> simp [put, B, C, h]
  · cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, B, C, mem_union, mem_image] <;>
      rintro ((hx | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩)
    · exact ⟨(x,0), srcMem.mpr hx, by simp [put]⟩
    · exact ⟨(y,1), srcMem.mpr hy, by simp [put]⟩
    · exact ⟨(y,2), srcMem.mpr hy, by simp [put]⟩
    · exact ⟨(x,0), srcMem.mpr hx, by simp [put]⟩
    · exact ⟨(y,1), srcMem.mpr hy, by simp [put]⟩
    · exact ⟨(y,2), srcMem.mpr hy, by simp [put]⟩

private theorem modP (m b : ℕ) (t : Bool) (p : ℕ × Fin 3) :
    put m b t p % m = (p.1 + 210*p.2.val) % m := by
  unfold put
  split <;> simp [Nat.add_mul_mod_self_right]

private theorem keyP (m b : ℕ) (X : Finset ℕ) (hs : Sep m X) (t : Bool)
    {p q : ℕ × Fin 3} (hp : p ∈ src X) (hq : q ∈ src X)
    (h : put m b t p % m = put m b t q % m) : p = q := by
  rw [modP, modP] at h
  obtain ⟨h₁,h₂⟩ := hs _ (srcMem.mp hp) _ (srcMem.mp hq) p.2.val (by omega)
    q.2.val (by omega) h
  exact Prod.ext h₁ (Fin.ext h₂)

private theorem injP (m b : ℕ) (X : Finset ℕ) (hs : Sep m X) (t : Bool) :
    Set.InjOn (put m b t) (src X : Set (ℕ × Fin 3)) := by
  intro p hp q hq h
  exact keyP m b X hs t hp hq (congrArg (· % m) h)

private theorem remP (m b : ℕ) (hbe : Even b) (t : Bool) (p : ℕ × Fin 3) :
    put m b t p % (2*m) = (p.1 + 210*p.2.val) % (2*m) := by
  obtain ⟨k,rfl⟩ := hbe
  unfold put
  split
  · rw [show (k+k)*m = k*(2*m) by ring, Nat.add_mul_mod_self_right]
  · simp

private theorem filtP (m b : ℕ) (X : Finset ℕ) (hs : Sep m X) (hbe : Even b)
    (t : Bool) (r : ℕ) :
    (((src X).image (put m b t)).filter fun x => x % (2*m) = r).card =
    ((src X).filter fun p => (p.1 + 210*p.2.val) % (2*m) = r).card := by
  rw [filter_image, card_image_of_injOn]
  · simp only [remP m b hbe]
  · exact (injP m b X hs t).mono (filter_subset _ _)

private theorem corP (m b : ℕ) (X : Finset ℕ) (hs : Sep m X) (t : Bool) (z : ℤ) :
    corr ((src X).image (put m b t)) ((src X).image (put m b t)) z =
    ((src X ×ˢ src X).filter fun p =>
      (put m b t p.2 : ℤ) - put m b t p.1 = z).card := by
  symm
  apply card_bij (fun p _ => (put m b t p.1, put m b t p.2))
  · intro p hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩,hz⟩
  · intro p hp q hq he
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_filter.mp hq).1
    exact Prod.ext (injP m b X hs t h₁ h₃ (Prod.mk.inj he).1)
      (injP m b X hs t h₂ h₄ (Prod.mk.inj he).2)
  · rintro ⟨x,y⟩ h
    obtain ⟨h,hz⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change x ∈ _ at hx
    change y ∈ _ at hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hz⟩,rfl⟩

private abbrev Pairs := (ℕ × Fin 3) × (ℕ × Fin 3)
private def turnP (p : Pairs) : Pairs :=
  ((p.1.1,p.2.2.rev),(p.2.1,p.1.2.rev))

private theorem turnTwice (p : Pairs) : turnP (turnP p) = p := by
  simp [turnP]

private theorem turnEq (m b : ℕ) (p : Pairs) :
    (put m b true (turnP p).2 : ℤ) - put m b true (turnP p).1 =
    (put m b false p.2 : ℤ) - put m b false p.1 := by
  rcases p with ⟨⟨x,i⟩,y,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [turnP, put, Fin.rev] <;> omega

private theorem sameP (m b : ℕ) (X : Finset ℕ) (hs : Sep m X) (z : ℤ) :
    corr ((src X).image (put m b false)) ((src X).image (put m b false)) z =
    corr ((src X).image (put m b true)) ((src X).image (put m b true)) z := by
  rw [corP m b X hs, corP m b X hs]
  have tm (p : Pairs) : turnP p ∈ src X ×ˢ src X ↔ p ∈ src X ×ˢ src X := by
    simp only [mem_product,srcMem,turnP]
  apply card_bij (fun p _ => turnP p)
  · intro p hp
    rw [mem_filter, tm, turnEq]
    exact mem_filter.mp hp
  · intro p _ q _ he
    exact (show Function.LeftInverse turnP turnP from turnTwice).injective he
  · intro p hp
    refine ⟨turnP p, ?_, turnTwice p⟩
    rw [mem_filter, tm, ← turnEq, turnTwice]
    exact mem_filter.mp hp

private theorem propP (n m b : ℕ) (l : ℝ) (X : Finset ℕ) (hme : Even m)
    (hb' : 10*(b*m) ≤ 7*n) (hn : 100000 ≤ n) (hX : ∀ x ∈ X, sw n m b l x)
    (t : Bool) (u : ℕ) (hu : u ∈ (src X).image (put m b t)) :
    l < Real.log (3*n-u).minFac ∧ u < n ∧ Odd u := by
  obtain ⟨⟨x,i⟩,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨_,hx,ho⟩,h₁,h₂,h₃,h₄⟩ := hX x (srcMem.mp hp)
  have he : Even (b*m) := hme.mul_left b
  have ho' := ho.add_even (show Even 210 by decide)
  have ho'' := (ho.add_even (show Even 420 by decide)).add_even he
  have ho''' := ho'.add_even he
  have h0 : x < n := by omega
  have h1 : x+210 < n := by omega
  have h2 : x+210+b*m < n := by omega
  have h3 : x+420+b*m < n := by omega
  cases t <;> fin_cases i
  · exact ⟨h₁,h0,ho⟩
  · exact ⟨h₂,h1,ho'⟩
  · exact ⟨h₄,h3,ho''⟩
  · exact ⟨h₁,h0,ho⟩
  · exact ⟨h₃,h2,ho'''⟩
  · exact ⟨h₄,h3,ho''⟩

theorem side (n m b : ℕ) (l : ℝ) (X : Finset ℕ) (hm : 1024 ≤ m) (hme : Even m)
    (hb : n < 2*(b*m)) (hb' : 10*(b*m) ≤ 7*n) (hbe : Even b) (hn : 100000 ≤ n)
    (hX : ∀ x ∈ X, sw n m b l x) (hs : Sep m X) (ha : asym X) :
    let Y := B m b X
    let Z := C m b X
    (∀ x ∈ Y ∪ Z, l < Real.log (3*n-x).minFac) ∧
    (Y.card = 3*X.card ∧ Z.card = 3*X.card) ∧
    (∀ W ∈ ([Y,Z] : List (Finset ℕ)), W ⊆ range n ∧ (∀ x ∈ W, Odd x) ∧ inj m W) ∧
    (∀ r ∈ range (2*m), (Y.filter fun x => x % (2*m) = r).card =
      (Z.filter fun x => x % (2*m) = r).card) ∧
    (∀ z : ℤ, corr Y Y z = corr Z Z z) ∧
    (∀ z : ℤ, ∀ s : ℤ, s = 1 ∨ s = -1 →
      ¬ (∀ x : ℤ, (∃ u ∈ Y, x = s*(u:ℤ) + z) ↔ ∃ c ∈ Z, x = (c:ℤ))) := by
  dsimp only
  have _ := hm
  have ns := noSym n m b X hb hn (fun x hx => (hX x hx).1.2.1) ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ns⟩
  all_goals
    rw [← show (src X).image (put m b false) = B m b X from im m b X false,
      ← show (src X).image (put m b true) = C m b X from im m b X true]
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact (propP n m b l X hme hb' hn hX false x h).1
    · exact (propP n m b l X hme hb' hn hX true x h).1
  · rw [card_image_of_injOn (injP m b X hs false), card_image_of_injOn (injP m b X hs true)]
    simp [src, Nat.mul_comm]
  · have aux (t : Bool) :
        let W := (src X).image (put m b t)
        W ⊆ range n ∧ (∀ x ∈ W, Odd x) ∧ inj m W := by
      have hp := propP n m b l X hme hb' hn hX t
      refine ⟨fun x hx => mem_range.mpr (hp x hx).2.1, fun x hx => (hp x hx).2.2, ?_⟩
      intro x hx y hy he
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq',rfl⟩ := mem_image.mp hy
      exact congrArg _ (keyP m b X hs t hp' hq' he)
    intro W hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact aux false
    · exact aux true
  · intro r _
    rw [filtP m b X hs hbe, filtP m b X hs hbe]
  · exact sameP m b X hs

end ShiftR
