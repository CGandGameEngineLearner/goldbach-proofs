import Conjectures.Collatz.DriftSparsePeak.Separation

/- The Gram matrices of the rectangular array of powers have the same
squared Frobenius norm. This is a finite form of the Fejér kernel argument. -/
noncomputable section
open Finset CollatzDriftPairs DWB
open scoped ComplexConjugate
namespace DSP

private def gram (A : Finset ℕ) (F : ℕ → ℕ → ℂ) (x y : ℕ) : ℂ :=
  ∑ i ∈ A, F x i * conj (F y i)

private theorem swap (A B : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ i ∈ B, ∑ j ∈ B, f x y i j) =
    (∑ i ∈ B, ∑ j ∈ B, ∑ x ∈ A, ∑ y ∈ A, f x y i j) := by
  simp_rw [← sum_product' A A, ← sum_product' B B]
  rw [sum_comm]

private theorem exchange (A B : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ x ∈ A, ∑ y ∈ A, ‖gram B F x y‖^2) =
    (∑ i ∈ B, ∑ j ∈ B, ‖gram A (fun i x => F x i) i j‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    gram,map_sum,map_mul,starRingEnd_self_apply,sum_mul_sum]
  rw [swap]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  ring

private theorem atom_conj (x i : ℕ) : atom x ^ i * conj (atom x ^ i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,atom_norm,one_pow,one_pow,
    Complex.ofReal_one]

private theorem diag (O : Finset ℕ) (M : ℕ) :
    (O.card : ℝ) * (M:ℝ)^2 ≤
      ∑ x ∈ O, ∑ y ∈ O, ‖gram (range M) (fun x i => atom x ^ i) x y‖ ^ 2 := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  refine le_trans ?_ (single_le_sum (f:=fun y => ‖gram (range M)
    (fun x i => atom x ^ i) x y‖ ^ 2) (fun _ _ => sq_nonneg _) hx)
  simp only [gram,atom_conj]
  simp

private def off (O : Finset ℕ) (i j : ℕ) : ℂ := gram O (fun i x => atom x ^ i) i j

private theorem off_eq (O : Finset ℕ) {i j : ℕ} (h : j ≤ i) : off O i j = P O (i-j) := by
  unfold off gram P
  refine sum_congr rfl (fun x _ => ?_)
  calc
    _ = atom x ^ (i-j) * (atom x ^ j * conj (atom x ^ j)) := by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]
    _ = _ := by rw [atom_conj,mul_one]

private theorem off_symm (O : Finset ℕ) (i j : ℕ) : ‖off O i j‖ = ‖off O j i‖ := by
  rw [← Complex.norm_conj]
  congr 1
  unfold off gram
  simp only [map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem row_bound (O : Finset ℕ) {i M : ℕ} (hi : i ∈ range (M+1)) :
    (∑ j ∈ range (M+1), ‖off O i j‖ ^ 2) ≤
    (O.card : ℝ)^2 + 2 * (∑ h ∈ Icc 1 M, ‖P O h‖^2) := by
  have eq (j : ℕ) : ‖off O i j‖ ^ 2 =
      (if i = j then (O.card : ℝ)^2 else 0) +
      ((if j < i then ‖P O (i-j)‖^2 else 0) + (if i < j then ‖P O (j-i)‖^2 else 0)) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h.ne,h,not_lt.mpr h.le,off_symm O i j,off_eq O h.le]
    · subst j; simp [off_eq O (le_refl i),P]
    · simp [h.ne',h,not_lt.mpr h.le,off_eq O h.le]
  simp_rw [eq]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq_of_mem _ _ _ hi,← sum_filter,← sum_filter,two_mul]
  apply add_le_add le_rfl
  have hm := mem_range.mp hi
  apply add_le_add
  · apply sum_le_sum_of_injOn (fun j => i-j)
    · intro j hj k hk hjk
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp at hjk
      omega
    · intro h hh
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
      have hj' := (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
  · apply sum_le_sum_of_injOn (fun j => j-i)
    · intro j hj k hk hjk
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp at hjk
      omega
    · intro h hh
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
      have hj' := (mem_filter.mp hj).2
      have hj'' := mem_range.mp (mem_filter.mp hj).1
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _

theorem fejer (O : Finset ℕ) :
    (O.card : ℝ)^2 / 2 ≤ ∑ h ∈ Icc 1 (2 * O.card), ‖P O h‖^2 := by
  have h := diag O (2 * O.card+1)
  rw [exchange] at h
  have h' := h.trans (sum_le_sum (fun i hi => row_bound O hi))
  rw [sum_const,card_range,nsmul_eq_mul] at h'
  push_cast at h'
  rw [mul_comm (O.card:ℝ),sq,mul_assoc] at h'
  have h'' := le_of_mul_le_mul_left h' (by positivity)
  linarith

end DSP
end
