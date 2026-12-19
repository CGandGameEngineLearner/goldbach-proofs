import SuccessorRepresentation

namespace Erdos963.Successor

private theorem sum_of_five_candidates (Z : Finset ℤ) (hZ : 5 ≤ Z.card)
    (a b c d y : ℤ) (cover : ∀ z ∈ Z, TripleValue a b c d z ∨ z = -(a+b+c+d)-y) :
    (∑ z ∈ Z, z) = 2*(a+b+c+d)-y := by
  let f : Fin 5 → ℤ := ![a+b+c, a+b+d, a+c+d, b+c+d, -(a+b+c+d)-y]
  let A := Finset.univ.image f
  have sub : Z ⊆ A := by
    intro z hz
    apply Finset.mem_image.mpr
    rcases cover z hz with (h | h | h | h) | h
    · exact ⟨0, Finset.mem_univ _, h.symm⟩
    · exact ⟨1, Finset.mem_univ _, h.symm⟩
    · exact ⟨2, Finset.mem_univ _, h.symm⟩
    · exact ⟨3, Finset.mem_univ _, h.symm⟩
    · exact ⟨4, Finset.mem_univ _, h.symm⟩
  have hA : A.card ≤ 5 := by
    simpa [A] using (Finset.card_image_le :
      ((Finset.univ : Finset (Fin 5)).image f).card ≤ Finset.univ.card)
  have he : Z = A := Finset.eq_of_subset_of_card_le sub (hA.trans hZ)
  have hcard : A.card = 5 := le_antisymm hA (hZ.trans (Finset.card_le_card sub))
  have hi : Set.InjOn f (Finset.univ : Finset (Fin 5)) := by
    apply Finset.card_image_iff.mp
    simpa [A] using hcard
  rw [he]
  change (∑ z ∈ Finset.univ.image f, z) = _
  rw [Finset.sum_image hi]
  simp [f, Fin.sum_univ_succ]
  ring

/-- One opposite residue representative puts at most four elements in the
successor class whenever the base class contains five or more elements. -/
theorem single_opposite_card_le_four {W S Z : Finset ℤ} {r y : ℤ} (h : Classes W S Z r)
    (hS : 5 ≤ S.card) (hy : y ∈ W) (hyr : 16 ∣ y-9*r) : Z.card ≤ 4 := by
  by_contra! hlarge
  have hZ : 5 ≤ Z.card := hlarge
  let f := S.orderEmbOfFin rfl
  let i (j : Fin 5) : Fin S.card := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hS⟩
  let x (j : Fin 5) : ℤ := f (i j)
  have hx : StrictMono x := fun _ _ hlt => f.strictMono (show i _ < i _ from hlt)
  have mx (j : Fin 5) : x j ∈ S := S.orderEmbOfFin_mem rfl _
  have h₀ : x 0 < x 1 := hx (by decide)
  have h₁ : x 1 < x 2 := hx (by decide)
  have h₂ : x 2 < x 3 := hx (by decide)
  have h₃ : x 3 < x 4 := hx (by decide)
  have total (a b c d : Fin 5) (hab : a<b) (hbc : b<c) (hcd : c<d)
      (hne : x a+x d ≠ x b+x c) : (∑ z ∈ Z, z) = 2*(x a+x b+x c+x d)-y :=
    sum_of_five_candidates Z hZ _ _ _ _ y (single_opposite_cover h hy hyr
      (mx a) (mx b) (mx c) (mx d) (hx hab) (hx hbc) (hx hcd) hne)
  have left :
        (∑ z ∈ Z, z) = 2*(x 0+x 1+x 2+x 3)-y ∨
        (∑ z ∈ Z, z) = 2*(x 0+x 1+x 2+x 4)-y := by
    by_cases p : x 0+x 3 = x 1+x 2
    · exact Or.inr (total 0 1 2 4 (by decide) (by decide) (by decide) (by omega))
    · exact Or.inl (total 0 1 2 3 (by decide) (by decide) (by decide) p)
  have right :
        (∑ z ∈ Z, z) = 2*(x 0+x 2+x 3+x 4)-y ∨
        (∑ z ∈ Z, z) = 2*(x 1+x 2+x 3+x 4)-y := by
    by_cases p : x 0+x 4 = x 2+x 3
    · exact Or.inr (total 1 2 3 4 (by decide) (by decide) (by decide) (by omega))
    · exact Or.inl (total 0 2 3 4 (by decide) (by decide) (by decide) p)
  omega

#print axioms single_opposite_card_le_four

end Erdos963.Successor
