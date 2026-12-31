import Mathlib

namespace Wdg
open Real

theorem mesh (ε : ℝ) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (δ : ℝ) (f : ℝ → ℝ), 0 ≤ δ → δ ≤ 1/8 → f 0 = 0 →
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ δ →
      (exp (-a)-exp (-b))*(exp a-1) - ρ*δ^2 ≤ f b - f a ∧
      f b - f a ≤ (exp (-a)-exp (-b))*(exp b-1) + ρ*δ^2) →
    ∀ u : ℝ, 0 ≤ u → u ≤ δ → |f u - (u + exp (-u) - 1)| ≤ ε*δ^2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have mp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  let ρ := ε / (2 * m)
  refine ⟨ρ, by unfold ρ; positivity, ?_⟩
  intro δ f hd hd' hf h u hu hu'
  let s := u / m
  have hs : 0 ≤ s := by unfold s; positivity
  have ms : m * s = u := mul_div_cancel₀ _ mp.ne'
  let g := fun x : ℝ => f x - (x + exp (-x) - 1)
  have aux (i : ℕ) (hi : i ≤ m) :
      |g (i * s)| ≤ i * (s^2 + ρ * δ^2) := by
    induction i with
    | zero => simp [g, hf]
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      push_cast
      let a := (i : ℝ) * s
      let b := ((i : ℝ) + 1) * s
      have ha : 0 ≤ a := by unfold a; positivity
      have hab : b = a + s := by unfold a b; ring
      have hb : b ≤ δ := by
        have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
        exact (mul_le_mul_of_nonneg_right hi' hs).trans (ms.le.trans hu')
      obtain ⟨lo, up⟩ := h a b ha (by linarith) hb
      have ep : exp (-a) * exp b = exp s := by rw [← exp_add]; congr 1; linarith
      have en : exp (-b) * exp a = exp (-s) := by rw [← exp_add]; congr 1; linarith
      have ea : exp (-a) * exp a = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have eb : exp (-b) * exp b = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have ss : |s| ≤ 1 := by rw [abs_of_nonneg hs]; linarith
      have pos := (abs_le.mp (abs_exp_sub_one_sub_id_le ss)).2
      have neg := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |-s| ≤ 1 by rwa [abs_neg]))).2
      have step : |g b - g a| ≤ s^2 + ρ * δ^2 := by
        unfold g
        rw [abs_le]
        constructor <;> linarith
      change |g b| ≤ _
      rw [add_mul (i : ℝ) 1, one_mul]
      exact (abs_add_le (g a) (g b - g a) |>.trans (add_le_add prev step)) |>.trans'
        (by rw [add_sub_cancel])
  have res := aux m le_rfl
  rw [ms] at res
  refine res.trans ?_
  have hme := (div_lt_iff₀ he).mp hm
  have cost : (m : ℝ) * ρ = ε / 2 := by unfold ρ; field_simp
  have small : (m : ℝ) * s^2 ≤ ε / 2 * δ^2 := by
    apply le_of_mul_le_mul_left _ mp
    calc
      _ = u^2 := by rw [← ms]; ring
      _ ≤ δ^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) * ε - 2 by linarith) (sq_nonneg δ)]
  rw [mul_add, ← mul_assoc, cost]
  linarith

end Wdg
