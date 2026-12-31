import Conjectures.TriangleLogSaving.Gw08.Defs

-- Adapted from our earlier GU02 Grow, NoSym and Side arguments.
open Finset
open scoped Classical
namespace ReflectP

private def asym (X : Finset ℕ) := ∀ z : ℤ, ¬ ∀ x ∈ X, ∃ y ∈ X, (x:ℤ) + y = z

private theorem breakR (S : Finset ℕ) (h : S.Nonempty) (a b : ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (ai : a ≠ S.min' h) (aj : a ≠ S.max' h)
    (bi : b ≠ S.min' h) (bj : b ≠ S.max' h) :
    asym (S.erase a) ∨ asym (S.erase b) := by
  let c := (S.min' h : ℤ) + S.max' h
  have symmR (x : ℕ) (xi : x ≠ S.min' h) (xj : x ≠ S.max' h)
      (hn : ¬ asym (S.erase x)) :
      ∀ u ∈ S.erase x, ∃ v ∈ S.erase x, (u : ℤ) + v = c := by
    unfold asym at hn
    obtain ⟨z,hz⟩ := not_forall.mp hn
    have f := not_not.mp hz
    obtain ⟨v,hv,ev⟩ := f _ (mem_erase.mpr ⟨xi.symm, min'_mem S h⟩)
    obtain ⟨u,hu,eu⟩ := f _ (mem_erase.mpr ⟨xj.symm, max'_mem S h⟩)
    have := le_max' S v (mem_erase.mp hv).2
    have := min'_le S u (mem_erase.mp hu).2
    have ec : z = c := by unfold c; omega
    exact ec ▸ f
  by_contra! hn
  have fa := symmR a ai aj hn.1
  have fb := symmR b bi bj hn.2
  obtain ⟨u,hu,eu⟩ := fa b (mem_erase.mpr ⟨ne.symm,hb⟩)
  obtain ⟨v,hv,ev⟩ := fb a (mem_erase.mpr ⟨ne,ha⟩)
  have ub : u = b := by
    by_contra hne
    obtain ⟨w,hw,ew⟩ := fb u (mem_erase.mpr ⟨hne,(mem_erase.mp hu).2⟩)
    exact (mem_erase.mp hw).1 (by omega)
  have va : v = a := by
    by_contra hne
    obtain ⟨w,hw,ew⟩ := fa v (mem_erase.mpr ⟨hne,(mem_erase.mp hv).2⟩)
    exact (mem_erase.mp hw).1 (by omega)
  omega

private theorem eraseOne (S : Finset ℕ) (hc : 4 ≤ S.card) :
    ∃ x ∈ S, asym (S.erase x) := by
  have h : S.Nonempty := card_pos.mp (by omega)
  let J := (S.erase (S.min' h)).erase (S.max' h)
  have ci : 1 < J.card := by
    have h₁ := pred_card_le_card_erase (s := S) (a := S.min' h)
    have h₂ := pred_card_le_card_erase (s := S.erase (S.min' h)) (a := S.max' h)
    unfold J
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp ci
  simp only [J, mem_erase] at ha hb
  rcases breakR S h a b ha.2.2 hb.2.2 ne ha.2.1 ha.1 hb.2.1 hb.1 with f | f
  · exact ⟨a,ha.2.2,f⟩
  · exact ⟨b,hb.2.2,f⟩

private theorem rigid (X : Finset ℕ) (q s : ℕ) (hs : q ≤ s)
    (hw : ∀ x ∈ X, ∀ y ∈ X, x < y+q) (ha : asym X) :
    ¬ cong (X ∪ shift X (2*q+s) ∪ shift X (q+s))
      (X ∪ shift X (2*q+s) ∪ shift X q) := by
  have hne : X.Nonempty := by
    by_contra h
    exact ha 0 fun x hx => (h ⟨x,hx⟩).elim
  let a := X.min' hne
  let c := X.max' hne
  have h1 : a ∈ X := min'_mem X hne
  have h2 : c ∈ X := max'_mem X hne
  have h3 (x : ℕ) (hx : x ∈ X) : a ≤ x := min'_le _ _ hx
  have h4 (x : ℕ) (hx : x ∈ X) : x ≤ c := le_max' _ _ hx
  have width := hw c h2 a h1
  rintro ⟨z,t,ht,he⟩
  have f (x : ℕ) (hx : x ∈ X ∪ shift X (2*q+s) ∪ shift X (q+s)) :
      ∃ y ∈ X ∪ shift X (2*q+s) ∪ shift X q, z+t*(x:ℤ) = y :=
    (he _).mp ⟨x,hx,rfl⟩
  have amin (d x : ℕ) (hx : x ∈ X ∪ shift X (2*q+s) ∪ shift X d) : a ≤ x := by
    simp only [shift,mem_union,mem_image] at hx
    rcases hx with (h|⟨w,h,rfl⟩)|⟨w,h,rfl⟩ <;> have := h3 _ h <;> omega
  rcases ht with rfl|rfl
  · obtain ⟨x,hx,e⟩ := (he a).mpr ⟨a,mem_union_left _ (mem_union_left _ h1),rfl⟩
    have xl := amin _ _ hx
    obtain ⟨y,hy,ey⟩ := f a (mem_union_left _ (mem_union_left _ h1))
    have yl := amin _ _ hy
    have ez : z = 0 := by omega
    obtain ⟨v,hv,ev⟩ := f (a+(q+s)) (mem_union_right _ (mem_image_of_mem _ h1))
    simp only [shift,mem_union,mem_image] at hv
    rcases hv with (h|⟨w,h,rfl⟩)|⟨w,h,rfl⟩ <;> have := h3 _ h <;> have := h4 _ h <;> omega
  · obtain ⟨y,hy,ey⟩ := f a (mem_union_left _ (mem_union_left _ h1))
    have lim : z ≤ (a:ℤ)+c+↑(2*q+s) := by
      simp only [shift,mem_union,mem_image] at hy
      rcases hy with (h|⟨w,h,rfl⟩)|⟨w,h,rfl⟩ <;> have := h4 _ h <;> omega
    apply ha (z-↑(2*q+s))
    intro x hx
    have xl := h3 _ hx
    obtain ⟨v,hv,ev⟩ := f (x+(2*q+s))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)))
    simp only [shift,mem_union,mem_image] at hv
    rcases hv with (h|⟨w,h,rfl⟩)|⟨w,h,rfl⟩
    · exact ⟨v,h,by omega⟩
    · have := h3 _ h
      omega
    · have := h3 _ h
      omega

private theorem fourSize (X : Finset ℕ) (q s : ℕ) (hs : q ≤ s)
    (hw : ∀ x ∈ X, ∀ y ∈ X, x < y+q) :
    ((X ∪ shift X (2*q+s) ∪ shift X (q+s)) ∪
      (X ∪ shift X (2*q+s) ∪ shift X q)).card = 4*X.card := by
  have sep (i j : ℕ) (h : i + q ≤ j) : Disjoint (shift X i) (shift X j) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hz'
    have := hw x hx y hy
    omega
  have cnt (i : ℕ) : (shift X i).card = X.card :=
    card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  have eq : (X ∪ shift X (2*q+s) ∪ shift X (q+s)) ∪
      (X ∪ shift X (2*q+s) ∪ shift X q) =
      shift X 0 ∪ shift X q ∪ shift X (q+s) ∪ shift X (2*q+s) := by
    rw [show shift X 0 = X by simp [shift]]
    ext
    simp only [mem_union]
    tauto
  have h₁ := sep 0 q (by omega)
  have h₂ := disjoint_union_left.mpr ⟨sep 0 (q+s) (by omega), sep q (q+s) (by omega)⟩
  have h₃ := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨sep 0 (2*q+s) (by omega), sep q (2*q+s) (by omega)⟩, sep (q+s) (2*q+s) (by omega)⟩
  rw [eq, card_union_of_disjoint h₃, card_union_of_disjoint h₂, card_union_of_disjoint h₁]
  simp only [cnt]
  omega

theorem trim (n q s : ℕ) (h : Params n q s) (hc : 4 ≤ (clean n q s).card) :
  ∃ X : Finset ℕ, block n q s X ∧ (clean n q s).card ≤ X.card + 1 ∧
    (hits q (clean n q s)).card ≤ (A n ∩ shift X q).card + 1 := by
  obtain ⟨z,hz,ha⟩ := eraseOne _ hc
  let X := (clean n q s).erase z
  have sub : X ⊆ clean n q s := erase_subset _ _
  have good (x : ℕ) (hx : x ∈ X) := mem_filter.mp (sub hx)
  have src (x : ℕ) (hx : x ∈ X) := mem_filter.mp (good x hx).1
  have loc (x : ℕ) (hx : x ∈ X) := mem_Ico.mp (src x hx).1
  have hn := h.hn
  have hl := h.lo
  have hi := h.hi
  have sl := h.sl
  have sh := h.sh
  have hs : q ≤ s := by omega
  have width (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ X) : x < y+q := by
    have := loc x hx
    have := loc y hy
    omega
  refine ⟨X, ?_, ?_, ?_⟩
  · refine ⟨by omega, sl, by omega, h.hm, fourSize X q s hs width, ?_,
      rigid X q s hs width ha, ?_, fun x hx => (good x hx).2.2.2.2⟩
    · intro v hv
      simp only [shift, mem_union, mem_image] at hv
      rcases hv with ((h'|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)|((h'|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
      · exact (src v h').2.1
      · exact (src x hx).2.2.2.2
      · exact (src x hx).2.2.2.1
      · exact (src v h').2.1
      · exact (src x hx).2.2.2.2
      · exact (src x hx).2.2.1
    · apply disjoint_left.mpr
      intro v hv h'
      have hp := (mem_filter.mp hv).2
      simp only [shift, mem_union, mem_image] at h'
      rcases h' with (hx|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩
      · exact (good v hx).2.1 hp
      · exact (good x hx).2.2.2.1 hp
      · exact (good x hx).2.2.1 hp
  · unfold X
    rw [card_erase_of_mem hz]
    omega
  · have hm : shift ((hits q (clean n q s)).erase z) q ⊆ A n ∩ shift X q := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨ne,hx'⟩ := mem_erase.mp hx
      obtain ⟨hc',hp⟩ := mem_filter.mp hx'
      have xx : x ∈ X := mem_erase.mpr ⟨ne,hc'⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (src x xx).2.2.1).1,hp⟩,
        mem_image_of_mem _ xx⟩
    have bound := card_le_card hm
    unfold shift at bound
    rw [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)] at bound
    have := pred_card_le_card_erase (s := hits q (clean n q s)) (a := z)
    unfold shift
    omega

end ReflectP
