import Mathlib



theorem Conjectures.MolsTen.DifferenceMatrixOrthogonalArray : (∀ (ι κ G : Type) [Fintype ι] [AddCommGroup G] (D : κ → ι → G), (∀ i j : κ, i ≠ j → Function.Bijective (fun x => D i x - D j x)) → ∀ i j : κ, i ≠ j → Function.Bijective (fun p : ι × G => (D i p.1 + p.2, D j p.1 + p.2))) := by
  intro ι κ G _ _ D h i j ne
  obtain ⟨inj,sur⟩ := h i j ne
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    have xy : x = y := inj (by
      change D i x - D j x = D i y - D j y
      simpa only [add_sub_add_right_eq_sub] using congrArg₂ (· - ·) u v)
    subst y
    exact Prod.ext rfl (add_left_cancel u)
  · rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := sur (a-b)
    change D i x - D j x = a - b at hx
    exact ⟨(x,b - D j x),Prod.ext (by dsimp; rw [← add_sub_assoc,add_comm,add_sub_assoc,hx]; abel) (by dsimp; abel)⟩
