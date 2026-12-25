import Mathlib

theorem Conjectures.MolsTen.ApnDerivativeImageHalf : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → G) (a : G), a ≠ 0 → (∀ x : G, x + x = 0) → (Finset.univ.image (fun x => f (x + a) + f x)).card * 2 ≤ Fintype.card G := by
  intro G _ _ _ f a ha hexp
  classical
  set D : G → G := fun x => f (x + a) + f x with hD
  have hpair : ∀ x : G, D (x + a) = D x := by
    intro x
    have hxx : x + a + a = x := by
      have h := hexp a
      calc x + a + a = x + (a + a) := by rw [add_assoc]
        _ = x := by rw [h, add_zero]
    simp only [hD]
    rw [hxx, add_comm]
  have hchoice : ∀ y : G, ∃ x : G,
      y ∈ Finset.univ.image D → D x = y := by
    intro y
    by_cases hy : y ∈ Finset.univ.image D
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hchoice
  set φ : G × Bool → G := fun p => if p.2 then g p.1 + a else g p.1
    with hφ
  have hDφ : ∀ p : G × Bool,
      p.1 ∈ Finset.univ.image D → D (φ p) = p.1 := by
    intro p hp
    cases hb : p.2 with
    | false =>
      simp only [hφ, hb, Bool.false_eq_true, if_false]
      exact hg p.1 hp
    | true =>
      simp only [hφ, hb, if_true]
      rw [hpair]
      exact hg p.1 hp
  have hinj : Set.InjOn φ
      ↑((Finset.univ.image D) ×ˢ (Finset.univ : Finset Bool)) := by
    intro p hp q hq h
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod,
      Set.mem_univ, and_true] at hp hq
    have hy : p.1 = q.1 := by
      have h1 := hDφ p hp
      have h2 := hDφ q hq
      rw [h] at h1
      rw [h1] at h2
      exact h2
    have hb : p.2 = q.2 := by
      by_contra hne
      cases hp2 : p.2 <;> cases hq2 : q.2
      · rw [hp2, hq2] at hne
        exact hne rfl
      · simp only [hφ, hp2, hq2, Bool.false_eq_true, if_false,
          if_true, hy] at h
        apply ha
        have : g q.1 + a = g q.1 + 0 := by
          rw [add_zero]
          exact h.symm
        exact add_left_cancel this
      · simp only [hφ, hp2, hq2, if_true, Bool.false_eq_true,
          if_false, hy] at h
        apply ha
        have : g q.1 + a = g q.1 + 0 := by
          rw [add_zero]
          exact h
        exact add_left_cancel this
      · rw [hp2, hq2] at hne
        exact hne rfl
    exact Prod.ext hy hb
  have hcard : ((Finset.univ.image D)
      ×ˢ (Finset.univ : Finset Bool)).card
      ≤ Fintype.card G := by
    calc ((Finset.univ.image D)
          ×ˢ (Finset.univ : Finset Bool)).card
        = (((Finset.univ.image D)
          ×ˢ (Finset.univ : Finset Bool)).image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card G := Finset.card_univ
  rw [Finset.card_product, Finset.card_univ] at hcard
  simp only [Fintype.card_bool] at hcard
  exact hcard
