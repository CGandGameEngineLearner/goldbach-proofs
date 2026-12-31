import Conjectures.TriangleLogSaving.Gu02.World

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

def repeats (R : Finset ℕ) (q : ℕ) :=
  (R ×ˢ R).filter fun p => p.1 < p.2 ∧ p.1 % q = p.2 % q

theorem keep (R : Finset ℕ) (q : ℕ) :
    R.card ≤ (R.image fun x => x % q).card + (repeats R q).card := by
  let S := (repeats R q).image Prod.fst
  have he (x y : ℕ) (hx : x ∈ R) (hy : y ∈ R) (hl : x < y) (h : x % q = y % q) : x ∈ S :=
    mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hl,h⟩,rfl⟩
  have hi : Set.InjOn (fun x => x % q) (↑(R \ S) : Set ℕ) := by
    intro x hx y hy h
    obtain ⟨hx,hs⟩ := mem_sdiff.mp hx
    obtain ⟨hy,ht⟩ := mem_sdiff.mp hy
    exact le_antisymm (le_of_not_gt fun h' => ht (he y x hy hx h' h.symm))
      (le_of_not_gt fun h' => hs (he x y hx hy h' h))
  refine (card_le_card_sdiff_add_card (s := R) (t := S)).trans (Nat.add_le_add ?_ card_image_le)
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_subset_image sdiff_subset)

theorem few (R W : Finset ℕ) (h d e : ℕ) (hd : 0 < d) (hw : W ⊆ R)
    (hg : ∀ x ∈ W, ∀ y ∈ W, x % d = y % d → x % e = y % e) :
    h*W.card ≤ d*h^2 + 2*(repeats R e).card := by
  let E := fun i => W.filter fun x => x % d = i
  let F := fun i => (E i ×ˢ E i).filter fun p => p.1 < p.2
  have hb (i : ℕ) : h*(E i).card ≤ h^2 + 2*(F i).card := by
    let U := E i ×ˢ E i
    have ht : U ⊆ (E i).image (fun x => (x,x)) ∪ F i ∪ (F i).image Prod.swap := by
      rintro ⟨x,y⟩ h'
      obtain ⟨hx,hy⟩ := mem_product.mp h'
      rcases lt_trichotomy x y with h|h|h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h',h⟩))
      · subst y
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,h⟩,rfl⟩)
    have hq : (E i).card*(E i).card ≤ (E i).card+(F i).card+(F i).card := by
      rw [← card_product]
      exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) card_image_le))
    by_cases hl : (E i).card ≤ h
    · exact (Nat.mul_le_mul_left _ hl).trans (by rw [sq]; omega)
    have hh' := Nat.mul_le_mul_left (E i).card (show h+1 ≤ (E i).card by omega)
    nlinarith
  have dis : (↑(range d) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p h1 h2
    exact hij (((mem_filter.mp (mem_product.mp (mem_filter.mp h1).1).1).2).symm.trans
      (mem_filter.mp (mem_product.mp (mem_filter.mp h2).1).1).2)
  have hsub : (range d).biUnion F ⊆ repeats R e := by
    intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨hi,hlt⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hw hx,hw hy⟩,hlt,hg _ hx _ hy (hx'.trans hy'.symm)⟩
  have he : ∑ i ∈ range d, (E i).card = W.card := by
    simpa [E] using sum_fiberwise_of_maps_to (s := W) (t := range d) (g := fun x => x % d)
      (fun x _ => mem_range.mpr (Nat.mod_lt x hd)) (fun _ => (1:ℕ))
  have hb' := sum_le_sum (s := range d) fun i _ => hb i
  rw [← mul_sum,he,sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum,← card_biUnion dis] at hb'
  exact hb'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card hsub)) _)

theorem plain (R : Finset ℕ) (n m h : ℕ) (hm : 0 < m) (hn : n = m*h)
    (hR : ∀ x ∈ R, x < n) :
    R.card ≤ (R.image fun x => x % m).card * h := by
  rw [← card_range h, ← card_product]
  refine card_le_card_of_injOn (fun x => (x % m,x/m)) ?_ ?_
  · intro x hx
    refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [hn,mul_comm] using hR x hx)
  · intro x _ y _ he
    obtain ⟨he,he'⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div x m).symm.trans (by rw [he,he',Nat.mod_add_div])
