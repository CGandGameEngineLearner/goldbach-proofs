import Mathlib

open Finset

private lemma paired {ι : Type} [LinearOrder ι] (s : Finset ι) (x : ι → ℝ) :
    (∏ j ∈ s, (1 - x j)) = 1 - (∑ j ∈ s, x j) +
      ∑ a ∈ s, ∑ c ∈ s.filter (fun c => a < c), x a * x c *
        ∏ j ∈ s.filter (fun j => a < j ∧ j < c), (1 - x j) := by
  have h (a : ι) := prod_one_sub_ordered (s.filter (fun c => a < c)) x
  rw [prod_one_sub_ordered' s]
  simp_rw [h, mul_sub, mul_one, mul_sum, ← mul_assoc, filter_filter]
  rw [sum_sub_distrib]
  ring

theorem Conjectures.Goldbach.RoughPrimewiseLifespanTelescopingAndHitBalance : (by
  classical
  exact
    (∀ (N : ℕ) (x : Fin (N + 1) → ℝ),
      (∏ j : Fin (N + 1), (1 - x j)) =
        1 - (∑ j : Fin (N + 1), x j) +
          ∑ a : Fin (N + 1), ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => a < c),
            x a * x c * ∏ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => a < j ∧ j < c), (1 - x j)) ∧
    (∀ (a : ℕ) (x : Fin a → ℝ),
      (∏ j : Fin a, (1 - x j)) =
        1 - ∑ h : Fin a, x h * ∏ j ∈ Finset.univ.filter (fun j : Fin a => h < j), (1 - x j) ∧
      (∏ j : Fin a, (1 - x j)) =
        1 - ∑ h : Fin a, x h * ∏ j ∈ Finset.univ.filter (fun j : Fin a => j < h), (1 - x j)) ∧
    (∀ (N : ℕ) (x : Fin (N + 1) → ℝ), (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      1 - (∑ j : Fin (N + 1), x j) ≤ (∏ j : Fin (N + 1), (1 - x j)) ∧
      (∏ j : Fin (N + 1), (1 - x j)) ≤
        1 - (∑ j : Fin (N + 1), x j) +
          ∑ a : Fin (N + 1), ∑ c ∈ Finset.univ.filter (fun c : Fin (N + 1) => a < c), x a * x c) ∧
    (∀ (ρ q V bp : ℝ) (p : ℕ) (r : ℤ), 0 < ρ → 0 < V → 0 < bp → 2 ≤ p →
      let ν : ℝ := 1 / (V * ((p : ℝ) + 1) * bp)
      ρ * (q / ρ ^ 2) * ρ = q ∧
      V * ν = 1 / (((p : ℝ) + 1) * bp) ∧
      (V * ν) * V ^ (-r) = V ^ (-r) / (((p : ℝ) + 1) * bp) ∧
      (0 < q → q < 1 → Real.sqrt q < ρ ^ 2 → 0 < q / ρ ^ 2 ∧ q / ρ ^ 2 < Real.sqrt q))) := by
  refine ⟨fun _ x => paired univ x, fun _ x =>
    ⟨prod_one_sub_ordered' univ x,prod_one_sub_ordered univ x⟩,?_,?_⟩
  · intro N x hx
    rw [paired]
    constructor
    · refine le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hx i).1 (hx j).1)
          (prod_nonneg fun k _ => sub_nonneg.mpr (hx k).2))
    · refine add_le_add_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_of_le_one_right (mul_nonneg (hx i).1 (hx j).1)
          (prod_le_one₀ (fun k _ => sub_nonneg.mpr (hx k).2)
            (fun k _ => sub_le_self _ (hx k).1))) _
  · intro ρ q V bp p r hρ hV hb _ ν
    have eq : V * ν = 1 / (((p : ℝ) + 1) * bp) := by unfold ν; field_simp
    refine ⟨by field_simp,eq,by rw [eq]; ring,?_⟩
    intro hq _ h
    exact ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < ρ ^ 2)).mpr (by
      nlinarith only [Real.sq_sqrt hq.le, mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr hq)])⟩
