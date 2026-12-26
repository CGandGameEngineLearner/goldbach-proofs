import Mathlib

theorem Conjectures.MolsTen.SiegelKernelPigeonhole : ∀ (p m n : ℕ), 2 ≤ p → m < n → ∀ A : Fin m → Fin n → ZMod p, ∃ x : Fin n → ZMod p, x ≠ 0 ∧ ∀ i, ∑ j, A i j * x j = 0 := by
  intro p m n hp hmn A
  haveI : NeZero p := ⟨by omega⟩
  have hcard : Fintype.card (Fin m → ZMod p) < Fintype.card (Fin n → ZMod p) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card p]
    exact Nat.pow_lt_pow_right (by omega) hmn
  obtain ⟨x, y, hxy, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin n → ZMod p => fun i => ∑ j, A i j * x j) hcard
  refine ⟨x - y, sub_ne_zero.mpr hxy, fun i => ?_⟩
  have hi := congrFun hF i
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hi, sub_self]
