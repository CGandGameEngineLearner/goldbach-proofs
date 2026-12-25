import Mathlib

open Finset

theorem Conjectures.MolsTen.DifferenceSetParameterEquation : (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam : ℕ), (∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p : G × G => p.1 - p.2 = g)).card = lam) → D.card * (D.card - 1) = lam * (Fintype.card G - 1)) := by
  intro G _ _ _ D l h
  have e := Finset.sum_card_fiberwise_eq_card_filter (D ×ˢ D) (univ.erase 0)
    (fun z : G × G => z.1 - z.2)
  have eq : ((D ×ˢ D).filter (fun z : G × G => z.1 - z.2 ∈ univ.erase 0)) = D.offDiag := by
    ext z
    simp [sub_eq_zero, and_assoc]
  rw [eq,offDiag_card, sum_congr rfl (fun g hg => h g (mem_erase.mp hg).1),
      sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _),card_univ] at e
  rw [Nat.mul_sub_one, mul_comm l]
  exact e.symm
