import Mathlib

theorem Conjectures.MolsTen.JohnsonConstantWeightCount : (∀ (n : ℕ) (C : Finset (Fin n → Bool)) (w B : ℕ), (∀ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = true)).card = w) → (∀ i : Fin n, (C.filter (fun x : Fin n → Bool => x i = true)).card ≤ B) → C.card * w ≤ n * B) := by
  intro n C w B hw hB
  calc C.card * w
      = ∑ x ∈ C, (Finset.univ.filter (fun i : Fin n => x i = true)).card := by
        rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul]
    _ = ∑ x ∈ C, ∑ i : Fin n, if x i = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_filter]
    _ = ∑ i : Fin n, ∑ x ∈ C, if x i = true then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, (C.filter (fun x : Fin n → Bool => x i = true)).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hB i
    _ = n * B := by simp
