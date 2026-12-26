import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.MolsTen.GershgorinDiscTheorem : (∀ (n : ℕ) (A : Fin n → Fin n → ℂ) (v : Fin n → ℂ) (lam : ℂ), v ≠ 0 → (∀ i : Fin n, ∑ j : Fin n, A i j * v j = lam * v i) → ∃ i : Fin n, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  intro n A v lam hv h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖v i‖) ⟨k,mem_univ k⟩
  have hpos : 0 < ‖v i‖ := (norm_pos_iff.mpr (show v k ≠ 0 from hk)).trans_le (hi k (mem_univ k))
  have eq : (lam - A i i) * v i = ∑ j ∈ univ.erase i, A i j * v j := by
    rw [sub_mul, ← h i, ← sum_erase_add _ _ (mem_univ i),add_sub_cancel_right]
  use i
  apply le_of_mul_le_mul_right _ hpos
  rw [← norm_mul,eq,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (norm_nonneg _)
