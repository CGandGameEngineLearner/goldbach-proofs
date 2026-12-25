import Mathlib

private lemma residue_bound (a b j : ℕ) (hb : 0 < b) :
    ((min (a % b) (b-a % b) : ℕ) : ℝ) ≤ |(a:ℝ)-b*j| := by
  have e := Nat.mod_add_div a b
  have r := Nat.mod_lt a hb
  rcases le_or_gt j (a/b) with h|h
  · have l := Nat.mul_le_mul_left b h
    have s : min (a % b) (b-a % b) + b*j ≤ a := by omega
    exact le_trans (le_sub_iff_add_le.mpr (by exact_mod_cast s))
      (le_abs_self _)
  · have l := Nat.mul_le_mul_left b (show a/b+1 ≤ j by omega)
    rw [mul_add,mul_one] at l
    have s : min (a % b) (b-a % b) + a ≤ b*j := by omega
    rw [abs_sub_comm]
    exact le_trans (le_sub_iff_add_le.mpr (by exact_mod_cast s)) (le_abs_self _)

theorem Conjectures.Collatz.ValleyGroup : (by
  classical
  exact (
    let dist : ℕ → ℕ → ℕ := fun a d => min (a % d) (d - a % d)
    
    ∀ (A d D ρ g h w z : ℕ) (θ : ℝ), 0 < A → 0 < d → 0 < D → 0 < ρ → h ≤ w →
    (g : ℝ) ≤ D * θ → D * θ < (g : ℝ) + 2 →
    (ρ : ℝ) * |θ * A / d - (2 : ℝ) ^ h * z| < (2 : ℝ) ^ h →
    ρ * dist (g * A) (d * D) < d * D * 2 ^ w + 2 * A * ρ)) := by
  intro dist A d D ρ g h w z θ hA hd hD hp hw lo hi ha
  have hs := residue_bound (g*A) (d*D) (2^h*z) (by positivity)
  change ((dist (g*A) (d*D) : ℕ) : ℝ) ≤ _ at hs
  have bound : (ρ : ℝ) * dist (g*A) (d*D) < (d:ℝ)*D*2^w + 2*A*ρ := by
    push_cast at hs
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity))
    have e : (ρ:ℝ) * |θ*A/d - 2^h*z| * (d*D) < 2^h * (d*D) :=
      mul_lt_mul_of_pos_right ha (by positivity)
    have pw := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw)
      (show (0:ℝ) ≤ d*D by positivity)
    have eq : (θ*A/d - 2^h*z)*(d*D) = θ*A*D - d*D*(2^h*z) := by
      field_simp
      <;> ring
    rw [mul_assoc,← abs_of_pos (show (0:ℝ) < d*D by positivity),← abs_mul,eq,
      abs_of_pos (show (0:ℝ) < d*D by positivity)] at e
    have rpos : 0 < (A:ℝ)*ρ := by positivity
    have g₁ := mul_le_mul_of_nonneg_right lo rpos.le
    have g₂ := mul_lt_mul_of_pos_right hi rpos
    have u := mul_le_mul_of_nonneg_left (le_abs_self (θ*A*D - d*D*(2^h*z))) (show (0:ℝ) ≤ ρ by positivity)
    have v := mul_le_mul_of_nonneg_left (neg_le_abs (θ*A*D - d*D*(2^h*z))) (show (0:ℝ) ≤ ρ by positivity)
    rcases le_total 0 ((g:ℝ)*A-d*D*(2^h*z)) with a|a
    · rw [abs_of_nonneg a]
      linarith
    · rw [abs_of_nonpos a]
      linarith
  exact_mod_cast bound
