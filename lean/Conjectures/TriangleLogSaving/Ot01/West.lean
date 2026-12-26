import Conjectures.TriangleLogSaving.Ot01.Shape
import Conjectures.TriangleLogSaving.Ot01.Listed

namespace OT01
open Finset
open scoped Classical
variable {X : Family} {C : Finset ℕ}

lemma west (e : eleven X) (a : Rules X)
    (sum : (G X 6).card + (G X 7).card + (G X 8).card = 5)
    (t : (G X 6).card = 1 ∨ G X 6 ⊆ act X)
    (u : (G X 7).card = 1 ∨ G X 7 ⊆ act X) :
    Tests (G X 8) 25 35 := by
  intro i il ih
  obtain ⟨F,hf,z⟩ := need e.2.2.1.2 i ih
  rw [saturate e a sum,mem_union,mem_union,mem_union] at hf
  refine ⟨F,?_,z⟩
  rcases hf with f|f|f|f
  · rw [(zeroP a f).2 i (by omega) ih] at z
    contradiction
  · rcases t with one|m
    · rw [(singleton_info e a (by decide) one f).2.1 rfl i (by omega) ih] at z
      contradiction
    · rw [(mixed e a (.inl rfl) m f).2 i il ih] at z
      contradiction
  · rcases u with one|m
    · rw [((singleton_info e a (by decide) one f).2.2.1 rfl).2 i il ih] at z
      contradiction
    · rw [(mixed e a (.inr rfl) m f).2 i il ih] at z
      contradiction
  · exact f

lemma three_only (e : eleven X) (a : Rules X) (n : (act X).card = 3) :
    act X = A 0 := by
  obtain ⟨x,y,h,s⟩ := three_shape e a n
  have extras := west e a (by omega) (.inl x) (.inl y)
  have subeq := eq_of_subset_of_card_le s (by omega)
  obtain ⟨C,F,J,cf,cj,fj,g⟩ := card_eq_three.mp h
  have m : C ∈ G X 8 ∧ F ∈ G X 8 ∧ J ∈ G X 8 := by rw [g]; simp
  obtain ⟨c,f,j⟩ := m
  obtain ⟨r,cr,lr,ar⟩ := selected e a (by decide) s c
  obtain ⟨t,ft,lt,at'⟩ := selected e a (by decide) s f
  obtain ⟨u,ju,_,au⟩ := selected e a (by decide) s j
  have rt : r ≠ t := fun eq => diff_color e n (s c) (s f) cf lr ar (eq ▸ at')
  have ru : r ≠ u := fun eq => diff_color e n (s c) (s j) cj lr ar (eq ▸ au)
  have tu : t ≠ u := fun eq => diff_color e n (s f) (s j) fj lt at' (eq ▸ au)
  have pair {A B : Finset ℕ} (a : A ∈ X) (b : B ∈ X) := pair_rule e.2.1 e.2.2.1.1 a b
  have check := w_three (p := (mark C,r)) (q := (mark F,t)) (s := (mark J,u)) cr ft ju
    (pair (oldG c) (oldG f)) (pair (oldG c) (oldG j)) (pair (oldG f) (oldG j))
    rt ru tu (test_three (pre e a).2.2 g) (test_three extras g)
  apply fromTriple
  rw [← subeq,g,image_insert,image_insert,image_singleton]
  exact check

lemma chosenW (e : eleven X) (a : Rules X)
    (h : (G X 8).card = 2) (s : G X 8 ⊆ act X)
    (extras : Tests (G X 8) 25 35) : (G X 8).image mark ∈ wPairs := by
  obtain ⟨C,F,_,g⟩ := card_eq_two.mp h
  obtain ⟨c,f⟩ := two_members g
  obtain ⟨r,cr,_,_⟩ := selected e a (by decide) s c
  obtain ⟨t,ft,_,_⟩ := selected e a (by decide) s f
  have ok := pair_rule e.2.1 e.2.2.1.1 (oldG c) (oldG f)
  rw [g,image_insert,image_singleton]
  exact w_pair (p := (mark C,r)) (q := (mark F,t)) cr ft ok
    (test_pair (pre e a).2.2 g) (test_pair extras g)

set_option maxRecDepth 8192 in
private lemma silentCheck : ∀ Z ∈ wPairs, ∀ m ∈ Z, quiet (flag m) 14 25 = true := by
  decide +kernel

lemma wSilent (h : (G X 8).image mark ∈ wPairs) (m : C ∈ G X 8) :
    Silent (mark C) 14 25 :=
  silent (silentCheck _ h _ (mem_image_of_mem _ m))

end OT01
