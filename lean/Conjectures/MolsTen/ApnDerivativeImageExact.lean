import Mathlib

namespace MolsApnAux

private lemma apn_card_helper {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → G) (a : G) (ha0 : a ≠ 0)
    (h2 : ∀ x : G, x + x = 0)
    (hinj : ∀ x y : G, f (x + a) + f x = f (y + a) + f y → y = x ∨ y = x + a) :
    (Finset.univ.image (fun x => f (x + a) + f x)).card * 2 = Fintype.card G := by
  classical
  have ha2 : a + a = 0 := h2 a
  set D : G → G := fun x => f (x + a) + f x with hD
  have hshift : ∀ x : G, D (x + a) = D x := by
    intro x
    have h1 : (x + a) + a = x := by rw [add_assoc, ha2, add_zero]
    change f (x + a + a) + f (x + a) = f (x + a) + f x
    rw [h1]
    exact add_comm _ _
  have hne : ∀ x : G, x ≠ x + a := by
    intro x h
    have h0 : a = 0 := add_left_cancel (a := x) (by rw [add_zero]; exact h.symm)
    exact ha0 h0
  have hfiber : ∀ y ∈ Finset.univ.image D,
      ({z ∈ (Finset.univ : Finset G) | D z = y}).card = 2 := by
    intro y hy
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy
    have hset : ({z ∈ (Finset.univ : Finset G) | D z = y}) = {x, x + a} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hz
        rw [← hx] at hz
        exact hinj x z hz.symm
      · intro hz
        rcases hz with rfl | rfl
        · exact hx
        · rw [hshift x]; exact hx
    rw [hset]
    exact Finset.card_pair (hne x)
  have hsum := Finset.card_eq_sum_card_image D (Finset.univ : Finset G)
  rw [Finset.card_univ] at hsum
  rw [Finset.sum_congr rfl hfiber] at hsum
  rw [Finset.sum_const, smul_eq_mul] at hsum
  exact hsum.symm

end MolsApnAux

theorem Conjectures.MolsTen.ApnDerivativeImageExact :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → G) (a : G), a ≠ 0 → (∀ x : G, x + x = 0) → (∀ x y : G, f (x + a) + f x = f (y + a) + f y → y = x ∨ y = x + a) → (Finset.univ.image (fun x => f (x + a) + f x)).card * 2 = Fintype.card G := by
  intro G _ _ _ f a ha0 h2 hinj
  exact MolsApnAux.apn_card_helper f a ha0 h2 hinj
