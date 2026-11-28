import Mathlib

/-!
Cut of `L-goldbach-dyn-short-restricted-power-saving`.

Parent: for large `X`, every short window `[y, y + W y]` inside `[X, 2X]` contains at
most `C·(W y + 1)·X^(-δ)` even `n` that are *not* a sum of two primes with the first
summand restricted to `[√X, 2√X]`.

The parent quantifies over the window position `y` with `X ≤ y`. That range splits
into two halves of genuinely different shape:

* child 1: the **left half** `2y ≤ 3X`, i.e. windows still overlapping the lower part
  of `[X, 2X]`. Here the restricted prime range `[√X, 2√X]` sits well below the
  window, so the count is governed by the short-interval prime-pair mass in the near
  diagonal region.
* child 2: the **right half** `3X < 2y`, windows pushed towards `2X`. Here the window
  approaches the upper end of the dyadic block and the restricted prime range must be
  truncated against the reflection `n - p`, so the relevant input is the reflected
  lower bound.

Both are separately attackable and neither is the whole problem. Combining them is
only constant bookkeeping: a larger coefficient and a smaller exponent still bound the
same product because `X ≥ 1`.
-/

theorem Conjectures.Cuts.Cutb4c16fe633acc1f9870d0760
    (h₁ : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → (2 : ℕ) * y ≤ 3 * X →
        let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225));
        let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime;
        let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n - p))).card;
        y + W y ≤ 2 * X →
        (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤
          C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ))
    (h₂ : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → 3 * X < (2 : ℕ) * y →
        let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225));
        let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime;
        let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n - p))).card;
        y + W y ≤ 2 * X →
        (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤
          C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)) :
    (let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225));
     let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime;
     let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n - p))).card;
     ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X →
       (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤
         C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, X₁, hX₁, H₁⟩ := h₁
  obtain ⟨C₂, δ₂, hC₂, hδ₂, X₂, hX₂, H₂⟩ := h₂
  refine ⟨max C₁ C₂, min δ₁ δ₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    lt_min hδ₁ hδ₂, max X₁ X₂, ?_⟩
  intro X hX y hxy hwin
  have h1X : 1 ≤ X := le_trans hX₁ (le_trans (le_max_left _ _) hX)
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1X
  have hWnn : (0 : ℝ) ≤ ((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) := by positivity
  have hexp : -δ₁ ≤ -(min δ₁ δ₂) := by
    have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith
  have hexp₂ : -δ₂ ≤ -(min δ₁ δ₂) := by
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    linarith
  by_cases hc : 2 * y ≤ 3 * X
  · have h := H₁ X (le_trans (le_max_left _ _) hX) y hxy hc hwin
    refine le_trans h ?_
    have hpow : (X : ℝ) ^ (-δ₁) ≤ (X : ℝ) ^ (-(min δ₁ δ₂)) :=
      Real.rpow_le_rpow_of_exponent_le hXr hexp
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hfac : (0 : ℝ) ≤ ((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1 := by positivity
    calc C₁ * (((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1) * (X : ℝ) ^ (-δ₁)
        ≤ (max C₁ C₂) * (((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1) * (X : ℝ) ^ (-δ₁) := by
          gcongr
      _ ≤ (max C₁ C₂) * (((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1) * (X : ℝ) ^ (-(min δ₁ δ₂)) := by
          gcongr
  · have hc' : 3 * X < 2 * y := Nat.lt_of_not_le hc
    have h := H₂ X (le_trans (le_max_right _ _) hX) y hxy hc' hwin
    refine le_trans h ?_
    have hpow : (X : ℝ) ^ (-δ₂) ≤ (X : ℝ) ^ (-(min δ₁ δ₂)) :=
      Real.rpow_le_rpow_of_exponent_le hXr hexp₂
    have hC : C₂ ≤ max C₁ C₂ := le_max_right _ _
    calc C₂ * (((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1) * (X : ℝ) ^ (-δ₂)
        ≤ (max C₁ C₂) * (((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1) * (X : ℝ) ^ (-δ₂) := by
          gcongr
      _ ≤ (max C₁ C₂) * (((Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) : ℕ) : ℝ) + 1) * (X : ℝ) ^ (-(min δ₁ δ₂)) := by
          gcongr
