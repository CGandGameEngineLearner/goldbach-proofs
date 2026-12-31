import Mathlib

namespace GW
open Finset
def sh (P : Finset ℕ) (s : ℕ) := P.image (fun x => x+s)
def C (X S : Finset ℕ) (d : ℤ) :=
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
def R (S : Finset ℕ) (d : ℕ) := (S.filter fun x => x+d ∈ S).card

lemma read_eq (X : Finset ℕ) (d : ℕ) : R X d = C X X d := by
  unfold R C
  refine card_bij (fun x _ => (x,x+d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h,k⟩,by dsimp; omega⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product] at h
    have e : y = x+d := by omega
    subst y
    exact ⟨x,mem_filter.mpr h.1,rfl⟩

lemma swap (X Y : Finset ℕ) (d : ℤ) : C X Y d = C Y X (-d) := by
  unfold C
  refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product,Prod.swap_prod_mk] at *
    exact ⟨h.1.symm, by omega⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨x,y⟩ h
    refine ⟨(y,x),?_,rfl⟩
    simp only [mem_filter,mem_product] at *
    exact ⟨h.1.symm, by omega⟩

lemma cshift (P W : Finset ℕ) (s : ℕ) (d : ℤ) :
    C (sh P s) W d = C P W (d+s) := by
  symm
  unfold C
  refine card_bij (fun p _ => (p.1+s,p.2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product] at *
    exact ⟨⟨mem_image_of_mem _ h.1.1, h.1.2⟩, by omega⟩
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
    simpa using h
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product,sh,mem_image] at h
    obtain ⟨⟨⟨a,ha,rfl⟩,hy⟩,he⟩ := h
    exact ⟨(a,y),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hy⟩, by dsimp; omega⟩,rfl⟩

lemma rshift (P : Finset ℕ) (s d : ℕ) : R (sh P s) d = R P d := by
  symm
  unfold R
  refine card_bij (fun x _ => x+s) ?_ ?_ ?_
  · intro x h
    obtain ⟨hx,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,mem_image.mpr ⟨x+d,hd,by omega⟩⟩
  · exact fun _ _ _ _ e => Nat.add_right_cancel e
  · intro x h
    simp only [mem_filter,sh,mem_image] at h
    obtain ⟨⟨a,ha,rfl⟩,b,hb,he⟩ := h
    have e : a+d = b := by omega
    exact ⟨a,mem_filter.mpr ⟨ha, e.symm ▸ hb⟩,rfl⟩

lemma splitR (P W : Finset ℕ) (h : Disjoint P W) (d : ℕ) :
    R (P ∪ W) d = R P d + C P W d + (C P W (-(d:ℤ)) + R W d) := by
  rw [read_eq,read_eq,read_eq,← swap W P]
  unfold C
  rw [union_product,filter_union,card_union_of_disjoint
    (disjoint_filter_filter (disjoint_product.mpr (Or.inl h)))]
  rw [product_union,product_union,filter_union,filter_union,
    card_union_of_disjoint (disjoint_filter_filter (disjoint_product.mpr (Or.inr h))),
    card_union_of_disjoint (disjoint_filter_filter (disjoint_product.mpr (Or.inr h)))]

end GW
