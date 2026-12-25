import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayProjectionCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (s : Finset (Fin n)) (C : Finset (Fin n → α)) (m : ℕ), (∀ p : s → α, (C.filter (fun x => ∀ i : s, x i.val = p i)).card = m) → C.card = m * Fintype.card α ^ s.card := by
  intro α _ _ n s C m hm
  classical
  set proj : (Fin n → α) → (s → α) := fun x i => x i.val with hproj
  have hfiber : ∀ p : s → α,
      (C.filter (fun x => proj x = p)).card = m := by
    intro p
    have hcong : C.filter (fun x => proj x = p)
        = C.filter (fun x => ∀ i : s, x i.val = p i) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h i
        have := congrFun h i
        simpa [hproj] using this
      · intro h
        funext i
        simpa [hproj] using h i
    rw [hcong]
    exact hm p
  have hsum : C.card
      = ∑ p : s → α, (C.filter (fun x => proj x = p)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun x _ => Finset.mem_univ (proj x))
  rw [hsum]
  rw [Finset.sum_congr rfl (g := fun _ => m)
    (fun p _ => hfiber p)]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (s → α)
      = Fintype.card α ^ s.card := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_coe]
  rw [hcard]
  simp [nsmul_eq_mul, mul_comm]
