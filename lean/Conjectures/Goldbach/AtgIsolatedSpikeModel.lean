import Mathlib

open Finset

theorem Conjectures.Goldbach.AtgIsolatedSpikeModel : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  exact ∃ f : ℕ → ℝ, (∀ n : ℕ, -(n:ℝ) ≤ f n ∧ f n ≤ 0) ∧
    (Ev fun n => (∑ m ∈ (Finset.Ioc n (2*n)).filter Even, (f m)^2) ≤ (n:ℝ)^3 / Real.log n) ∧
    ∀ b : ℕ, ∃ n : ℕ, b < n ∧ Even n ∧ f n = -(n:ℝ) ∧ ∀ j ∈ Finset.Ico 1 (Nat.sqrt n), f (n+2*j) = 0) := by
  classical
  intro Ev
  let H (x : ℕ) := ∃ k : ℕ, x = 4^k
  have gap {x y : ℕ} (hx : H x) (hy : H y) (h : x < y) : 4*x ≤ y := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (by decide : 1<4)).mp h)
  let f := fun m : ℕ => if H m then -(m:ℝ) else 0
  refine ⟨f,fun m => by unfold f;split <;> simp,⟨40003,le_rfl,?_⟩,?_⟩
  · intro n hn _
    let S := ((Ioc n (2*n)).filter Even).filter H
    have small : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      simp only [S,mem_filter,mem_Ioc] at hx hy
      rcases lt_trichotomy x y with l|l|l
      · have := gap hx.2 hy.2 l;omega
      · exact l
      · have := gap hy.2 hx.2 l;omega
    have lo : (40003:ℝ) ≤ n := by exact_mod_cast hn
    have lp : 0 < Real.log n := Real.log_pos (by linarith)
    have log : 4*Real.log n ≤ n := by
      have a := Real.log_le_sub_one_of_pos (by linarith : 0 < (n:ℝ)/8)
      rw [Real.log_div (by linarith) (by norm_num)] at a
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    simp only [f,ite_pow,neg_sq,zero_pow (by decide : 2 ≠ 0), ← sum_filter]
    calc
      _ ≤ ∑ _m ∈ S, (2*(n:ℝ))^2 := by
        apply sum_le_sum
        intro m h
        have b := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
        gcongr
        exact_mod_cast b
      _ = S.card * (2*(n:ℝ))^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 1 * (2*(n:ℝ))^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast small) (sq_nonneg _)
      _ ≤ _ := by rw [le_div_iff₀ lp];nlinarith [mul_le_mul_of_nonneg_left log (sq_nonneg (n:ℝ))]
  · intro b
    let n := 4^(b+1)
    have h : H n := ⟨_,rfl⟩
    have lt : b < n := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1<4))
    refine ⟨n,lt,Even.pow_of_ne_zero (by decide : Even 4) (by omega),if_pos h,?_⟩
    intro j hj
    have s := Nat.sqrt_le_self n
    rw [mem_Ico] at hj
    exact if_neg fun e => by have := gap h e (by omega);omega
