import Mathlib
open Finset
private lemma cellTail (N B : ℕ) (hb : 1 ≤ B) :
    (∑ h ∈ Ioc B N, ((h^2 : ℕ):ℝ)⁻¹) ≤ 1/(B:ℝ) := by
  by_cases h : B ≤ N
  · calc
      _ ≤ ∑ j ∈ Ioc B N, (1 / ((j:ℝ)-1) - 1 / (j:ℝ)) := by
        apply sum_le_sum
        intro i hi
        have hi1 : (1:ℝ) < i := by exact_mod_cast (lt_of_le_of_lt hb (mem_Ioc.mp hi).1)
        push_cast
        have hh : (0:ℝ) < i-1 := by linarith
        field_simp
        linarith
      _ = 1 / (B:ℝ) - 1 / (N:ℝ) := by
        rw [show Ioc B N = Ico (B+1) (N+1) by ext; simp, ← sum_Ico_add]
        have ht := sum_Ico_sub (fun t : ℕ => 1 / (t:ℝ)) h
        simp [add_comm (1:ℝ)] at ht ⊢
        linarith
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty]; positivity

theorem Conjectures.Goldbach.RoughCellCharacterKernelAndDyadicSquareTail : (by
  classical
  exact
    (∀ (m n Q : ℕ) (ν : Fin m → ℝ) (ξ : ℝ) (F : Finset (Fin n)) (χ : Fin n → Fin m → ℂ),
      (∀ j, 0 ≤ ν j) → 0 < ξ → F.card ≤ Q ^ 2 → (∀ c ∈ F, ∀ j, ‖χ c j‖ ≤ 1) →
      let K : Fin m → Fin m → ℂ := fun j1 j2 =>
        if j1 = j2 ∧ ξ ≤ ν j1 then
          ((1 / ν j1 : ℝ) : ℂ) * ∑ c ∈ F, χ c j1 * starRingEnd ℂ (χ c j2)
        else 0
      (∀ j1 j2, ‖K j1 j2‖ ≤ ((Q : ℝ) ^ 2) / ξ) ∧
      (∀ j2, (∑ j1 : Fin m, ν j1 * ‖K j1 j2‖) ≤ (Q : ℝ) ^ 2)) ∧
    (∀ M N X : ℕ, 2 ≤ M →
      (∑ q ∈ Finset.Icc M N, (1 : ℝ) / (q : ℝ) ^ 2) ≤ 1 / ((M : ℝ) - 1) ∧
      ((∑ q ∈ Finset.Icc M N, X / q ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((M : ℝ) - 1)) ∧
    (∀ x p : ℕ, 2 ≤ x → x < p → p ≤ 2 * x →
      1 ≤ Real.log ((p - 1 : ℕ) : ℝ) / Real.log (x : ℝ) ∧
      Real.log ((p - 1 : ℕ) : ℝ) / Real.log (x : ℝ) ≤ 1 + Real.log 2 / Real.log (x : ℝ))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro m n Q ν ξ F χ hn hx hc hb K
    have wt (i j : Fin m) : ν i * ‖K i j‖ ≤ (Q:ℝ)^2 := by
      unfold K
      split
      · rename_i h
        have hp := hx.trans_le h.2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp),
          ← mul_assoc, mul_one_div, div_self hp.ne', one_mul]
        calc
          _ ≤ _ := norm_sum_le _ _
          _ ≤ ∑ _c ∈ F, (1:ℝ) := by
            apply sum_le_sum
            intro c hF
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_one₀ (hb c hF i) (norm_nonneg _) (hb c hF j)
          _ = (F.card:ℝ) := by simp
          _ ≤ _ := by exact_mod_cast hc
      · rw [norm_zero,mul_zero]; positivity
    constructor
    · intro i j
      by_cases h : ξ ≤ ν i
      · rw [le_div_iff₀ hx,mul_comm]
        exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (wt i j)
      · simp [K,h]; positivity
    · intro j
      rw [sum_eq_single j]
      · exact wt j j
      · intro i _ ne; simp [K,ne]
      · simp
  · intro M N X hm
    have e : Icc M N = Ioc (M-1) N := by ext; simp only [mem_Icc,mem_Ioc]; omega
    rw [e, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ M by omega)]
    have ht := cellTail N (M-1) (by omega)
    constructor
    · simpa [one_div] using ht
    · rw [Nat.cast_sum]
      calc
        _ ≤ ∑ q ∈ Ioc (M-1) N, (X:ℝ) / ((q^2:ℕ):ℝ) := sum_le_sum fun q _ => Nat.cast_div_le
        _ = (X:ℝ) * ∑ q ∈ Ioc (M-1) N, ((q^2:ℕ):ℝ)⁻¹ := by simp only [mul_sum,div_eq_mul_inv]
        _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) X)
  · intro x p hx hp hu
    have h : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have l := Real.log_pos h
    have a : (x:ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast (show x ≤ p-1 by omega)
    have b : ((p-1:ℕ):ℝ) ≤ 2*(x:ℝ) := by exact_mod_cast (show p-1 ≤ 2*x by omega)
    have t := zero_lt_one.trans h
    constructor
    · rw [le_div_iff₀ l,one_mul]; exact Real.log_le_log t a
    · have u := Real.log_le_log (t.trans_le a) b
      rw [Real.log_mul (by norm_num) t.ne'] at u
      rw [div_le_iff₀ l,add_mul,one_mul,div_mul_cancel₀ _ l.ne']
      linarith
