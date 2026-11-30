import SexticFreeBootstrap

namespace GoldbachSexticFreeBootstrap

open GoldbachSexticBandOperatorCompletion (TransposedFreeCapacity)
open scoped BigOperators Classical

noncomputable section

def UniformTransposedCapacity (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ TransposedFreeCapacity α ε T

private def improve (α : ℝ) : ℝ := 2 - 5 / (6 * α - 1)

private theorem improve_sub (α : ℝ) (hα : 7 / 6 ≤ α) :
    improve α - 7 / 6 = 5 * (α - 7 / 6) / (6 * α - 1) := by
  have hden : 0 < 6 * α - 1 := by linarith
  unfold improve
  field_simp [hden.ne']
  ring

private theorem improve_ge (α : ℝ) (hα : 7 / 6 ≤ α) : 7 / 6 ≤ improve α := by
  apply sub_nonneg.mp
  rw [improve_sub α hα]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hα)) (by linarith)

private theorem improve_gap_le (α : ℝ) (hα : 7 / 6 ≤ α) :
    improve α - 7 / 6 ≤ (5 / 6) * (α - 7 / 6) := by
  rw [improve_sub α hα]
  have hden : (6 : ℝ) ≤ 6 * α - 1 := by linarith
  calc
    _ ≤ 5 * (α - 7 / 6) / 6 :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hα)) (by norm_num) hden
    _ = _ := by ring

/-- A change of capacity exponent is absorbed into the scale-loss exponent. -/
theorem transposed_absorb_exponent {α α' ε δ T : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hα : α ≤ α' + δ) (h : TransposedFreeCapacity α ε T) :
    TransposedFreeCapacity α' (ε + δ) T := by
  intro cols hcols L hL hcap X hX c
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hXL : 1 ≤ X * L := one_le_mul_of_one_le_of_one_le hX hL
  let S := L + X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
    X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hPow : X ^ α ≤ (X * L) ^ δ * X ^ α' := by
    calc
      _ ≤ X ^ (α' + δ) := Real.rpow_le_rpow_of_exponent_le hX hα
      _ = X ^ δ * X ^ α' := by rw [Real.rpow_add hXpos, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hXpos.le (le_mul_of_one_le_right hXpos.le hL) hδ)
        (Real.rpow_nonneg hXpos.le α')
  have hSum : X ^ α + S ≤ (X * L) ^ δ * (X ^ α' + S) := by
    rw [mul_add]
    exact add_le_add hPow (le_mul_of_one_le_left hS (Real.one_le_rpow hXL hδ))
  have hEnergy := h cols hcols L hL hcap X hX c
  refine hEnergy.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  calc
    T * (X * L) ^ ε * (X ^ α + L + X ^ (5 / 6 : ℝ) * L ^ (1 / 3 : ℝ) +
        X ^ (1 / 3 : ℝ) * L ^ (5 / 6 : ℝ)) =
        T * (X * L) ^ ε * (X ^ α + S) := by dsimp [S]; ring
    _ ≤ T * (X * L) ^ ε * ((X * L) ^ δ * (X ^ α' + S)) :=
      mul_le_mul_of_nonneg_left hSum (mul_nonneg hT (Real.rpow_nonneg (zero_le_one.trans hXL) ε))
    _ = _ := by
      rw [Real.rpow_add (zero_lt_one.trans_le hXL)]
      dsimp [S]
      ring

/-- A uniform seed and a uniform cumulative step give the exponent 7/6.
Only finitely many improvements are needed for each positive loss exponent. -/
theorem uniform_transposed_endpoint {start : ℝ} (hstart : 7 / 6 ≤ start)
    (seed : UniformTransposedCapacity start)
    (step : ∀ α : ℝ, 7 / 6 ≤ α → UniformTransposedCapacity α →
      UniformTransposedCapacity (2 - 5 / (6 * α - 1))) :
    UniformTransposedCapacity (7 / 6) := by
  intro ε hε
  let a (n : ℕ) := (improve^[n]) start
  have hs (n : ℕ) : a (n + 1) = improve (a n) :=
    Function.iterate_succ_apply' improve n start
  have hl (n : ℕ) : 7 / 6 ≤ a n := by
    induction n with
    | zero => exact hstart
    | succ n ih => rw [hs]; exact improve_ge (a n) ih
  have hU (n : ℕ) : UniformTransposedCapacity (a n) := by
    induction n with
    | zero => exact seed
    | succ n ih => rw [hs]; exact step (a n) (hl n) ih
  have hgap (n : ℕ) : a n - 7 / 6 ≤ (5 / 6 : ℝ) ^ n * (start - 7 / 6) := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [hs]
      calc
        _ ≤ (5 / 6) * (a n - 7 / 6) := improve_gap_le (a n) (hl n)
        _ ≤ (5 / 6) * ((5 / 6 : ℝ) ^ n * (start - 7 / 6)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hstartpos : 0 < start := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (ε / 2) / start by positivity) (show (5 / 6 : ℝ) < 1 by norm_num)
  have hn' : (5 / 6 : ℝ) ^ n * start < ε / 2 := (lt_div_iff₀ hstartpos).mp hn
  have ha : a n ≤ 7 / 6 + ε / 2 := by
    have hg := (hgap n).trans (mul_le_mul_of_nonneg_left
      (sub_le_self start (by norm_num : (0 : ℝ) ≤ 7 / 6)) (by positivity))
    linarith
  obtain ⟨T, hT, hcap⟩ := hU n (ε / 2) (by positivity)
  refine ⟨T, hT, ?_⟩
  have h := transposed_absorb_exponent hT.le (by positivity : 0 ≤ ε / 2) ha hcap
  convert h using 1
  ring

end
end GoldbachSexticFreeBootstrap

#print axioms GoldbachSexticFreeBootstrap.uniform_transposed_endpoint
