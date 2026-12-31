import Mathlib

namespace ZDiff
open Finset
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


lemma oriented (S T : Finset ℕ) (hr : ∀ d : ℕ, 0 < d → R S d = R T d)
    {d : ℤ} (hd : d ≠ 0) : C S S d = C T T d := by
  have pos (i : ℤ) (hi : 0 < i) : C S S i = C T T i := by
    have t := hr i.toNat (by omega)
    rw [read_eq,read_eq,Int.toNat_of_nonneg hi.le] at t
    exact t
  rcases lt_or_gt_of_ne hd with h | h
  · rw [swap S S d,swap T T d]
    exact pos _ (by omega)
  · exact pos _ h

lemma diffBound (W : Finset ℕ) (M : ℕ) (hm : ∀ d : ℕ, 0 < d → R W d ≤ M)
    (d : ℤ) (hd : d ≠ 0) : C W W d ≤ M := by
  have pos (i : ℤ) (hi : 0 < i) : C W W i ≤ M := by
    have t := hm i.toNat (by omega)
    rw [read_eq,Int.toNat_of_nonneg hi.le] at t
    exact t
  rcases lt_or_gt_of_ne hd with h | h
  · rw [swap W W]
    exact pos _ (by omega)
  · exact pos _ h

lemma newPair (S T W : Finset ℕ) (hw : W = S ∩ T) (hr : ∀ d : ℕ, 0 < d → R S d = R T d)
    (a w : ℕ) (ha : a ∈ S \ T) (hw' : w ∈ W) :
    ∃ x ∈ T, ∃ y ∈ T, (y:ℤ)-x=(w:ℤ)-a ∧ (x ∉ S ∨ y ∉ S) := by
  subst W
  obtain ⟨haS,haT⟩ := mem_sdiff.mp ha
  obtain ⟨hwS,hwT⟩ := mem_inter.mp hw'
  have hne : w ≠ a := by rintro rfl; contradiction
  let D (U : Finset ℕ) := ((U ×ˢ U).filter fun p => (p.2:ℤ)-(p.1:ℤ)=(w:ℤ)-a)
  have he : (D S).card = (D T).card := oriented S T hr (by omega : (w:ℤ)-a ≠ 0)
  have notsub : ¬ D T ⊆ D S := by
    intro h
    have heq := eq_of_subset_of_card_le h he.le
    have hmem : (a,w) ∈ D S := mem_filter.mpr ⟨mem_product.mpr ⟨haS,hwS⟩,rfl⟩
    rw [← heq] at hmem
    exact haT (mem_product.mp (mem_filter.mp hmem).1).1
  obtain ⟨⟨x,y⟩,hh,hnot⟩ := Finset.not_subset.mp notsub
  simp only [D,mem_filter,mem_product] at hh hnot
  refine ⟨x, hh.1.1, y, hh.1.2, hh.2, ?_⟩
  by_cases hx : x ∈ S
  · exact .inr (fun hy => hnot ⟨⟨hx,hy⟩,hh.2⟩)
  · exact .inl hx

end ZDiff
