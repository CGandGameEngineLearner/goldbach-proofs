import Conjectures.TriangleLogSaving.Ot01.West

namespace OT01
open Finset
open scoped Classical

variable {X : Family} {j : ℕ}

lemma two_sets (n : (act X).card = 4) (k : j ≠ 8) (c : (G X j).card = 2)
    (s : G X j ⊆ act X) (w : (G X 8).card = 2) (v : G X 8 ⊆ act X)
    (f : (G X j).image mark ∈ tPairs ∪ uPairs) (q : (G X 8).image mark ∈ wPairs) :
    act X ∈ (Ico 1 41).image A := by
  have h : G X j ∪ G X 8 = act X := by
    apply eq_of_subset_of_card_le (union_subset s v)
    rw [card_union_of_disjoint (unshared k),n,c,w]
  exact fromPair (by rw [← h,image_union]) f q

lemma four_only (e : eleven X) (a : Rules X) (n : (act X).card = 4) :
    act X ∈ (Ico 1 41).image A := by
  rcases four_shape e a n with ⟨x,y,s,w,v⟩|⟨x,y,s,w,v⟩
  · have sum : (G X 6).card + (G X 7).card + (G X 8).card = 5 := by omega
    have q := chosenW e a w v (west e a sum (.inl x) (.inr s))
    have ext : Tests (G X 7) 20 25 := by
      intro i il ih
      obtain ⟨F,hf,z⟩ := need e.2.2.1.2 i (by omega)
      rw [saturate e a sum,mem_union,mem_union,mem_union] at hf
      rcases hf with f|f|f|f
      · rw [(zeroP a f).2 i (by omega) (by omega)] at z
        contradiction
      · rw [(singleton_info e a (by decide) x f).2.1 rfl i il (by omega)] at z
        contradiction
      · exact ⟨F,f,z⟩
      · rw [wSilent q f i (by omega) ih] at z
        contradiction
    refine two_sets n (by decide : 7 ≠ 8) y s w v ?_ q
    obtain ⟨C,F,_,g⟩ := card_eq_two.mp y
    obtain ⟨c,f⟩ := two_members g
    obtain ⟨r,cr,_,_⟩ := selected e a (by decide) s c
    obtain ⟨t,ft,_,_⟩ := selected e a (by decide) s f
    have ok := pair_rule e.2.1 e.2.2.1.1 (oldG c) (oldG f)
    rw [g,image_insert,image_singleton]
    exact mem_union_right _ (u_pair (p := (mark C,r)) (q := (mark F,t)) cr ft ok
      (test_pair (pre e a).2.1 g) (test_pair ext g))
  · have sum : (G X 6).card + (G X 7).card + (G X 8).card = 5 := by omega
    have q := chosenW e a w v (west e a sum (.inr s) (.inl x))
    have ext : Tests (G X 6) 14 20 := by
      intro i il ih
      obtain ⟨F,hf,z⟩ := need e.2.2.1.2 i (by omega)
      rw [saturate e a sum,mem_union,mem_union,mem_union] at hf
      rcases hf with f|f|f|f
      · rw [(zeroP a f).2 i il (by omega)] at z
        contradiction
      · exact ⟨F,f,z⟩
      · rw [((singleton_info e a (by decide) x f).2.2.1 rfl).1 i il ih] at z
        contradiction
      · rw [wSilent q f i il (by omega)] at z
        contradiction
    refine two_sets n (by decide : 6 ≠ 8) y s w v ?_ q
    obtain ⟨C,F,_,g⟩ := card_eq_two.mp y
    obtain ⟨c,f⟩ := two_members g
    obtain ⟨r,cr,_,_⟩ := selected e a (by decide) s c
    obtain ⟨t,ft,_,_⟩ := selected e a (by decide) s f
    have ok := pair_rule e.2.1 e.2.2.1.1 (oldG c) (oldG f)
    rw [g,image_insert,image_singleton]
    exact mem_union_left _ (t_pair (p := (mark C,r)) (q := (mark F,t)) cr ft ok
      (test_pair (pre e a).1 g) (test_pair ext g))

end OT01
