import Conjectures.Collatz.FourthCapCollapse.Layers

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch
namespace CapCollapse

lemma add_odd (n x : ℕ) : K (2*n) x = K n x + K n (U n x) := by
  rw [two_mul]
  exact (FourthLift.block n n x).2

lemma mix_odd {n x y z : ℕ} (h : Mix n x y z) :
    K (2*n) z + K n y = K (2*n) y + K n x := by
  have ha : words n z = words n x := by
    unfold words
    refine filter_congr fun j hj => ?_
    rw [h.1 j (mem_range.mp hj)]
  have hb : words n (U n z) = words n (U n y) := by
    unfold words
    refine filter_congr fun j hj => ?_
    rw [← U_add,← U_add,h.2 j (mem_range.mp hj)]
  rw [add_odd,add_odd n y]
  unfold K
  rw [ha,hb]
  omega

def matched (r n : ℕ) :=
  ((sel r n) ×ˢ (sel r n)).filter (fun p => p.2 ∈ leading r n (K n p.1))

lemma exchange (r n : ℕ) :
    E n (sel r n) ≤ (lowerSet r n).card * (sel r n).card +
      (sel r n).card * (lowerSet r n).card + (matched r n).card := by
  unfold E
  rw [← card_product, ← card_product]
  refine le_trans ?_ ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨hxy,⟨z,hz,hz'⟩,⟨w,hw,hw'⟩⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  change x ∈ sel r n at hx
  change y ∈ sel r n at hy
  change Mix n x y z at hz'
  change Mix n y x w at hw'
  by_cases h1 : K (2*n) x < D r
  · exact mem_union_left _ (mem_union_left _
      (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h1⟩,hy⟩))
  by_cases h2 : K (2*n) y < D r
  · exact mem_union_left _ (mem_union_right _
      (mem_product.mpr ⟨hx,mem_filter.mpr ⟨hy,h2⟩⟩))
  have h3 : K (2*n) z ≤ D r := (wordLimits hz).2
  have h4 : K (2*n) w ≤ D r := (wordLimits hw).2
  have h5 := mix_odd hz'
  have h6 := mix_odd hw'
  exact mem_union_right _ (mem_filter.mpr ⟨hxy,
    show y ∈ leading r n (K n x) from mem_filter.mpr ⟨hy, by omega, by omega⟩⟩)

lemma matched_bound (r n t : ℕ)
    (hh : ∀ i, i ≤ D r → t * (leading r n i).card ≤ (sel r n).card) :
    t * (matched r n).card ≤ (sel r n).card ^ 2 := by
  have hm : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ)
      (↑(matched r n) : Set (ℕ × ℕ)) (↑(sel r n) : Set ℕ) := by
    intro p hp
    change p ∈ matched r n at hp
    change p.1 ∈ sel r n
    unfold matched at hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm, mul_sum]
  have aux (x : ℕ) (hx : x ∈ sel r n) :
      t * ((matched r n).filter (fun p => p.1 = x)).card ≤ (sel r n).card := by
    have hk : K (2*n) x ≤ D r := (wordLimits hx).2
    rw [add_odd] at hk
    refine le_trans (Nat.mul_le_mul_left t ?_) (hh (K n x) (by omega))
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [← he]
      exact (mem_filter.mp hp).2
    · intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  exact (sum_le_sum aux).trans_eq (by simp [pow_two])

lemma scarce (r n t : ℕ) (hl : t * (lowerSet r n).card ≤ (sel r n).card)
    (hh : ∀ i, i ≤ D r → t * (leading r n i).card ≤ (sel r n).card) :
    t * E n (sel r n) ≤ 3 * (sel r n).card ^ 2 := by
  refine (Nat.mul_le_mul_left t (exchange r n)).trans ?_
  have h := matched_bound r n t hh
  have hp : t * ((lowerSet r n).card * (sel r n).card) ≤ (sel r n).card ^ 2 := by
    rw [← mul_assoc,sq]
    exact Nat.mul_le_mul_right _ hl
  rw [mul_add,mul_add, mul_comm (sel r n).card (lowerSet r n).card]
  omega

end CapCollapse
