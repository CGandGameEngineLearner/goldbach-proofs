import Mathlib

theorem Conjectures.MolsTen.BinaryLinearCodeTotalWeight : ∀ (n : ℕ) (C : Finset (Fin n → ZMod 2)), (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) → (∀ i : Fin n, ∃ x ∈ C, x i = 1) → 2 * (∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = 1)).card) = n * C.card := by
  intro n C hclosed hcoord
  classical
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hzz : ∀ z : ZMod 2, z + z = 0 := by decide
  have hcoord_card : ∀ i : Fin n,
      2 * (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card = C.card := by
    intro i
    obtain ⟨c, hcC, hci⟩ := hcoord i
    have hbij : (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card
        = (C.filter (fun x : Fin n → ZMod 2 => x i = 0)).card := by
      apply Finset.card_bij (fun x _ => x + c)
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hclosed x hx.1 c hcC, ?_⟩
        show (x + c) i = 0
        rw [Pi.add_apply, hx.2, hci]
        decide
      · intro x _ y _ hxy
        exact add_right_cancel hxy
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨y + c, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨hclosed y hy.1 c hcC, ?_⟩
          show (y + c) i = 1
          rw [Pi.add_apply, hy.2, hci, zero_add]
        · have hcc : c + c = 0 := by
            funext j
            show (c + c) j = (0 : Fin n → ZMod 2) j
            rw [Pi.add_apply, Pi.zero_apply]
            exact hzz (c j)
          calc y + c + c = y + (c + c) := by rw [add_assoc]
            _ = y := by rw [hcc, add_zero]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := C) (p := fun x : Fin n → ZMod 2 => x i = 1)
    have hnot : C.filter (fun x : Fin n → ZMod 2 => ¬ x i = 1)
        = C.filter (fun x : Fin n → ZMod 2 => x i = 0) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · intro h
        rcases hzmod (x i) with h0 | h1
        · exact h0
        · exact absurd h1 h
      · intro h0 h1
        rw [h0] at h1
        exact one_ne_zero h1.symm
    rw [hnot, ← hbij] at hsplit
    omega
  have hcount : (∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = 1)).card)
      = ∑ i : Fin n, (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card := by
    calc (∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = 1)).card)
        = ∑ x ∈ C, ∑ i : Fin n, (if x i = 1 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_filter]
      _ = ∑ i : Fin n, ∑ x ∈ C, (if x i = 1 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_filter]
  rw [hcount, Finset.mul_sum]
  calc ∑ i : Fin n, 2 * (C.filter (fun x : Fin n → ZMod 2 => x i = 1)).card
      = ∑ _i : Fin n, C.card := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord_card i
    _ = n * C.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
