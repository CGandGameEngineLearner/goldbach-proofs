import Mathlib

-- child 1 zh: 在 1 mod 4 的奇目标类上，一个素数加两个或三个二幂的两类表示支撑数之和超过该类基数的固定正比例。
-- child 1 en: On odd targets congruent to 1 mod 4, the supports of the one-prime-plus-two-powers and one-prime-plus-three-powers sets sum to more than a fixed positive proportion of that class.
-- child 2 zh: 在 3 mod 4 的奇目标类上，同样的支撑盈余。
-- child 2 en: On odd targets congruent to 3 mod 4, the same support surplus holds.

theorem Conjectures.Cuts.Cuta2fd4c7ca207913464a8d761
    (h₁ : by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1)
        ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
          let U := (Finset.Ioo 0 N).filter Odd
          (1+c)*((U.filter (fun m => m % 4 = 1)).card:ℝ) ≤
            (((U.filter (W 2)).filter (fun m => m % 4 = 1)).card:ℝ) +
            (((U.filter (W 3)).filter (fun m => m % 4 = 1)).card:ℝ))
    (h₂ : by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1)
        ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
          let U := (Finset.Ioo 0 N).filter Odd
          (1+c)*((U.filter (fun m => m % 4 = 3)).card:ℝ) ≤
            (((U.filter (W 2)).filter (fun m => m % 4 = 3)).card:ℝ) +
            (((U.filter (W 3)).filter (fun m => m % 4 = 3)).card:ℝ)) :
    (by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1)
        ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
          let U := (Finset.Ioo 0 N).filter Odd
          (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ)) := by
  classical
  intro W
  obtain ⟨c₁, hc₁, T₁, h₁⟩ := h₁
  obtain ⟨c₃, hc₃, T₃, h₂⟩ := h₂
  refine ⟨min c₁ c₃, lt_min hc₁ hc₃, max T₁ T₃, ?_⟩
  intro N hN hEven U
  have hP : (1+c₁)*((U.filter (fun m => m % 4 = 1)).card:ℝ) ≤
      (((U.filter (W 2)).filter (fun m => m % 4 = 1)).card:ℝ) +
      (((U.filter (W 3)).filter (fun m => m % 4 = 1)).card:ℝ) :=
    h₁ N (le_trans (le_max_left _ _) hN) hEven
  have hQ : (1+c₃)*((U.filter (fun m => m % 4 = 3)).card:ℝ) ≤
      (((U.filter (W 2)).filter (fun m => m % 4 = 3)).card:ℝ) +
      (((U.filter (W 3)).filter (fun m => m % 4 = 3)).card:ℝ) :=
    h₂ N (le_trans (le_max_right _ _) hN) hEven
  -- On odd targets the classes `1 mod 4` and `3 mod 4` are complementary.
  have hcompl : ∀ m ∈ U, (m % 4 = 3) ↔ ¬ (m % 4 = 1) := by
    intro m hm
    have hodd : Odd m := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ := hodd
    omega
  have hneg : U.filter (fun m => ¬ (m % 4 = 1)) = U.filter (fun m => m % 4 = 3) := by
    apply Finset.filter_congr
    intro m hm
    exact (hcompl m hm).symm
  -- Cardinality splits for U and for the two representation supports.
  have hU : (U.filter (fun m => m % 4 = 1)).card + (U.filter (fun m => m % 4 = 3)).card = U.card := by
    rw [← hneg]
    exact Finset.card_filter_add_card_filter_not (s := U) (fun m => m % 4 = 1)
  have hsplit (k : ℕ) :
      (((U.filter (W k)).filter (fun m => m % 4 = 1)).card) +
        (((U.filter (W k)).filter (fun m => m % 4 = 3)).card) = (U.filter (W k)).card := by
    have hsub : (U.filter (W k)).filter (fun m => ¬ (m % 4 = 1)) =
        (U.filter (W k)).filter (fun m => m % 4 = 3) := by
      apply Finset.filter_congr
      intro m hm
      exact (hcompl m (Finset.mem_filter.mp hm).1).symm
    rw [← hsub]
    exact Finset.card_filter_add_card_filter_not (s := U.filter (W k)) (fun m => m % 4 = 1)
  -- Cast the cardinality identities to ℝ.
  have hUℝ : ((U.filter (fun m => m % 4 = 1)).card:ℝ) + ((U.filter (fun m => m % 4 = 3)).card:ℝ) = (U.card:ℝ) := by
    exact_mod_cast hU
  have hW2ℝ : (((U.filter (W 2)).filter (fun m => m % 4 = 1)).card:ℝ) +
      (((U.filter (W 2)).filter (fun m => m % 4 = 3)).card:ℝ) = ((U.filter (W 2)).card:ℝ) := by
    exact_mod_cast hsplit 2
  have hW3ℝ : (((U.filter (W 3)).filter (fun m => m % 4 = 1)).card:ℝ) +
      (((U.filter (W 3)).filter (fun m => m % 4 = 3)).card:ℝ) = ((U.filter (W 3)).card:ℝ) := by
    exact_mod_cast hsplit 3
  -- Weaken each per-class constant to `min c₁ c₃`.
  have hcardP : (0:ℝ) ≤ ((U.filter (fun m => m % 4 = 1)).card:ℝ) := by positivity
  have hcardQ : (0:ℝ) ≤ ((U.filter (fun m => m % 4 = 3)).card:ℝ) := by positivity
  have hstep1 : (1 + min c₁ c₃)*((U.filter (fun m => m % 4 = 1)).card:ℝ) ≤
      (1 + c₁)*((U.filter (fun m => m % 4 = 1)).card:ℝ) := by
    have := min_le_left c₁ c₃
    nlinarith
  have hstep2 : (1 + min c₁ c₃)*((U.filter (fun m => m % 4 = 3)).card:ℝ) ≤
      (1 + c₃)*((U.filter (fun m => m % 4 = 3)).card:ℝ) := by
    have := min_le_right c₁ c₃
    nlinarith
  -- Assemble.
  calc (1 + min c₁ c₃)*(U.card:ℝ)
      = (1 + min c₁ c₃)*((U.filter (fun m => m % 4 = 1)).card:ℝ) +
        (1 + min c₁ c₃)*((U.filter (fun m => m % 4 = 3)).card:ℝ) := by rw [← hUℝ]; ring
    _ ≤ (1 + c₁)*((U.filter (fun m => m % 4 = 1)).card:ℝ) +
        (1 + c₃)*((U.filter (fun m => m % 4 = 3)).card:ℝ) := add_le_add hstep1 hstep2
    _ ≤ (((U.filter (W 2)).filter (fun m => m % 4 = 1)).card:ℝ) +
        (((U.filter (W 3)).filter (fun m => m % 4 = 1)).card:ℝ) +
        ((((U.filter (W 2)).filter (fun m => m % 4 = 3)).card:ℝ) +
        (((U.filter (W 3)).filter (fun m => m % 4 = 3)).card:ℝ)) := add_le_add hP hQ
    _ = ((U.filter (W 2)).card:ℝ) + ((U.filter (W 3)).card:ℝ) := by
        rw [← hW2ℝ, ← hW3ℝ]; ring
