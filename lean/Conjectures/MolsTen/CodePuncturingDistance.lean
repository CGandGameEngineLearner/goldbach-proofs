import Mathlib



theorem Conjectures.MolsTen.CodePuncturingDistance : (∀ (α : Type) [DecidableEq α] (n : ℕ) (x y : Fin n → α) (i₀ : Fin n) (d : ℕ), d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card → d - 1 ≤ (Finset.univ.filter (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val)).card) := by
  classical
  intro α _ n x y i d h
  let s := Finset.univ.filter (fun j => x j ≠ y j)
  have h' : (s.erase i).card ≤ (Finset.univ.filter
      (fun j : {j // j ≠ i} => x j.val ≠ y j.val)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun j : ↥(s.erase i) =>
      (⟨⟨j.val,(Finset.mem_erase.mp j.property).1⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_erase.mp j.property).2).2⟩⟩ :
          ↥(Finset.univ.filter (fun z : {j // j ≠ i} => x z.val ≠ y z.val)))) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z => z.val.val) h)
  exact (Nat.sub_le_sub_right h 1).trans ((Finset.pred_card_le_card_erase).trans h')
