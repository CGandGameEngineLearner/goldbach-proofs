import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Basic

namespace GW5
open Finset

def zeroPart (Y : Finset ℕ) := Y.filter fun x => x % 3 = 0
def onePart (Y : Finset ℕ) := Y.filter fun x => x % 3 = 1
def total (Y : Finset ℕ) : ℤ := ∑ x ∈ Y, (x : ℤ)

private def lag (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma lag_pos (Y : Finset ℕ) (d : ℕ) :
    ((Y ×ˢ Y).filter fun p => lag p = (d : ℤ)).card = R Y d := by
  unfold R
  symm
  refine Finset.card_bij (fun x _ => (x+d,x)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h',h⟩, ?_⟩
    change (↑(x+d) : ℤ) - x = (d : ℤ)
    omega
  · intro x _ y _ he
    exact congrArg Prod.snd he
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy, he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change (x : ℤ) - y = d at he
    have e : y+d = x := by omega
    exact ⟨y, mem_filter.mpr ⟨hy, by rw [e]; exact hx⟩, Prod.ext e rfl⟩

private lemma lag_neg (Y : Finset ℕ) (d : ℕ) :
    ((Y ×ˢ Y).filter fun p => lag p = -(d : ℤ)).card = R Y d := by
  unfold R
  symm
  refine Finset.card_bij (fun x _ => (x,x+d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h,h'⟩, ?_⟩
    change (x : ℤ) - ↑(x+d) = -(d : ℤ)
    omega
  · intro x _ y _ he
    exact congrArg Prod.fst he
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy, he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change (x : ℤ) - y = -(d : ℤ) at he
    have e : x+d = y := by omega
    exact ⟨x, mem_filter.mpr ⟨hx, by rw [e]; exact hy⟩, Prod.ext rfl e⟩

private lemma lag_restrict {Y : Finset ℕ} (hy : ∀ y ∈ Y, y % 3 ≤ 1) (d : ℤ) :
    ((zeroPart Y ×ˢ onePart Y).filter fun p => lag p = d) =
    if d % 3 = 2 then ((Y ×ˢ Y).filter fun p => lag p = d) else ∅ := by
  apply Finset.ext
  rintro ⟨x,y⟩
  by_cases h : d % 3 = 2
  · rw [if_pos h]
    constructor
    · intro q
      obtain ⟨hp,e⟩ := mem_filter.mp q
      obtain ⟨hx,hy'⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy').1⟩,e⟩
    · intro q
      obtain ⟨hp,e⟩ := mem_filter.mp q
      obtain ⟨hx,hy'⟩ := mem_product.mp hp
      change (x : ℤ) - y = d at e
      have rx := hy x hx
      have ry := hy y hy'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,
        mem_filter.mpr ⟨hy',by omega⟩⟩,e⟩
  · rw [if_neg h]
    constructor
    · intro q
      obtain ⟨hp,e⟩ := mem_filter.mp q
      obtain ⟨hx,hy'⟩ := mem_product.mp hp
      have h₁ : x % 3 = 0 := (mem_filter.mp hx).2
      have h₂ : y % 3 = 1 := (mem_filter.mp hy').2
      change (x : ℤ) - y = d at e
      omega
    · intro q
      exact (notMem_empty _ q).elim

private lemma lag_sum (Y Z : Finset ℕ) :
    (∑ p ∈ Y ×ˢ Z, lag p) = (Z.card : ℤ) * total Y - (Y.card : ℤ) * total Z := by
  rw [Finset.sum_product]
  simp only [lag, total, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]

theorem moments {Y Z : Finset ℕ} (hy : ∀ y ∈ Y, y % 3 ≤ 1)
    (hz : ∀ z ∈ Z, z % 3 ≤ 1) (he : ∀ d : ℕ, 0 < d → R Y d = R Z d) :
    (zeroPart Y).card * (onePart Y).card = (zeroPart Z).card * (onePart Z).card ∧
    ((onePart Y).card : ℤ) * total (zeroPart Y) - ((zeroPart Y).card : ℤ) * total (onePart Y) =
    ((onePart Z).card : ℤ) * total (zeroPart Z) - ((zeroPart Z).card : ℤ) * total (onePart Z) := by
  let P := zeroPart Y ×ˢ onePart Y
  let Q := zeroPart Z ×ˢ onePart Z
  have hf (d : ℤ) : (P.filter fun p => lag p = d).card =
      (Q.filter fun p => lag p = d).card := by
    dsimp only [P,Q]
    rw [lag_restrict hy, lag_restrict hz]
    by_cases hd : d % 3 = 2
    · rw [if_pos hd, if_pos hd]
      by_cases hp : 0 < d
      · have e : d = (d.toNat : ℤ) := by omega
        have h : 0 < d.toNat := by omega
        rw [e, lag_pos, lag_pos]
        exact he _ h
      · have e : d = -((-d).toNat : ℤ) := by omega
        have h : 0 < (-d).toNat := by omega
        rw [e, lag_neg, lag_neg]
        exact he _ h
    · rw [if_neg hd, if_neg hd]
  let D := P.image lag ∪ Q.image lag
  have hp : ∀ p ∈ P, lag p ∈ D := fun p h => mem_union_left _ (mem_image_of_mem lag h)
  have hq : ∀ q ∈ Q, lag q ∈ D := fun q h => mem_union_right _ (mem_image_of_mem lag h)
  have integral (f : ℤ → ℤ) : (∑ p ∈ P, f (lag p)) = ∑ q ∈ Q, f (lag q) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hp f, ← Finset.sum_fiberwise_of_maps_to' hq f]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [sum_const, sum_const, hf d]
  constructor
  · have c : (P.card : ℤ) = Q.card := by simpa using integral (fun _ => 1)
    have e : P.card = Q.card := by exact_mod_cast c
    simpa only [P,Q,card_product] using e
  · rw [← lag_sum, ← lag_sum]
    exact integral (fun d => d)

end GW5
