import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic

noncomputable section
namespace GSQ

def specRate (a b r : ℝ) := if r < 1 then r^a else r^b

def specBudget (a b : ℝ) := 1 + 1/(1-(2:ℝ)^b) + 1/((2:ℝ)^a-1)

def specTail (a b r : ℝ) :=
  if r < 1 then 1 + 1/(1-(2:ℝ)^b) + (1-r^a)/((2:ℝ)^a-1)
  else r^b/(1-(2:ℝ)^b)

variable {a b r : ℝ}

lemma spec_budget_pos (ha : 0 < a) (hb : b < 0) : 0 < specBudget a b := by
  have hA := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have hB := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb)
  unfold specBudget
  positivity

lemma spec_tail_bound (ha : 0 < a) (hb : b < 0) (hr : 0 < r) :
    0 ≤ specTail a b r ∧ specTail a b r ≤ specBudget a b := by
  have hA := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have hB := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb)
  unfold specTail specBudget
  split
  · rename_i h
    have h₁ := sub_pos.mpr (Real.rpow_lt_one hr.le h ha)
    refine ⟨by positivity,?_⟩
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (sub_le_self _ (by positivity)) hA.le)
  · rename_i h
    refine ⟨by positivity,?_⟩
    have h₁ := div_le_div_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt h) hb.le) hB.le
    linarith only [h₁,show 0 < 1/((2:ℝ)^a-1) by positivity]

lemma spec_tail_step (ha : 0 < a) (hb : b < 0) (hr : 0 < r) :
    specRate a b r + specTail a b (2*r) ≤ specTail a b r := by
  have hA := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have hB := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb)
  unfold specRate specTail
  by_cases h : r < 1
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases h' : 2*r < 1
    · rw [ite_eq_left h',Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
      apply le_of_eq
      field_simp
      ring
    rw [ite_eq_right h']
    have h₁ := Real.rpow_le_one hr.le h.le ha.le
    have h₂ := div_le_div_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt h') hb.le) hB.le
    exact (add_le_add h₁ h₂).trans (le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr h₁) hA.le))
  have h' : ¬2*r < 1 := by linarith
  rw [ite_eq_right h,ite_eq_right h',ite_eq_right h,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  apply le_of_eq
  field_simp
  ring

lemma spec_dyadic_bound (ha : 0 < a) (hb : b < 0) (w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) {C u : ℝ} (hc : 0 ≤ C) (hu : 0 < u)
    (hband : ∀ J : ℕ, 1 ≤ J →
      (∑ k ∈ Finset.Ico J (2*J), w k) ≤ C * specRate a b (u*J))
    (M : ℕ) :
    (∑ l ∈ Finset.range M, w (l+1)) ≤ C * specBudget a b := by
  have aux (J : ℕ) (hj : 1 ≤ J) :
      (∑ k ∈ Finset.Ico J (M+1), w k) ≤ C * specTail a b (u*J) := by
    generalize hd : M+1-J = d
    induction d using Nat.strong_induction_on generalizing J with
    | ind d ih =>
      have hj' : (0:ℝ) < J := by exact_mod_cast hj
      have hp := mul_pos hu hj'
      by_cases he : M+1 ≤ J
      · rw [Finset.Ico_eq_empty_of_le he,Finset.sum_empty]
        exact mul_nonneg hc (spec_tail_bound ha hb hp).1
      have hs : Finset.Ico J (M+1) ⊆
          Finset.Ico J (2*J) ∪ Finset.Ico (2*J) (M+1) := by
        intro k hk
        simp only [Finset.mem_Ico,Finset.mem_union] at *
        omega
      have hdj : Disjoint (Finset.Ico J (2*J)) (Finset.Ico (2*J) (M+1)) := by
        apply Finset.disjoint_left.mpr
        intro k h₁ h₂
        exact (Finset.mem_Ico.mp h₁).2.not_ge (Finset.mem_Ico.mp h₂).1
      have hh := ih (M+1-2*J) (by omega) (2*J) (by omega) rfl
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => hw k))
      rw [Finset.sum_union hdj]
      apply le_trans (add_le_add (hband J hj) hh)
      rw [← mul_add,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm u]
      exact mul_le_mul_of_nonneg_left (spec_tail_step ha hb hp) hc
  have h := aux 1 le_rfl
  rw [Nat.cast_one,mul_one,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel] at h
  simpa only [Nat.add_comm 1] using
    h.trans (mul_le_mul_of_nonneg_left (spec_tail_bound ha hb hu).2 hc)

end GSQ
