import Conjectures.TriangleLogSaving.Gh08.Mert

open Finset Filter

namespace AreaH

theorem bound_layers : ∀ᶠ x:ℕ in atTop, ∀ a b:ℝ, 1/5 ≤ a → b ≤ 3/5 → ∑ p ∈ layer x a b, 1/(p:ℝ) ≤ 10 := by
  filter_upwards [mert 1 zero_lt_one] with x hx
  intro a b ha hb
  have hsub : layer x a b ⊆ layer x (1/5) (3/5) := by
    intro p hp
    obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, ha.trans_lt h₁, h₂.trans hb⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have h := hx (1/5) (3/5) le_rfl (by norm_num) le_rfl
  have hi : |∫ t in (1/5:ℝ)..(3/5), (1:ℝ)/t| ≤ 5 * |(3/5:ℝ) - 1/5| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (1/5:ℝ) ≤ 3/5)] at ht
    have hp : 0 < t := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hp]
    linarith [ht.1]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3/5 - 1/5)] at hi
  linarith [(abs_le.mp h).2, (abs_le.mp hi).2]

theorem approx_sum {S : Finset ℕ} {ε : ℝ} (he : 0 < ε) (h : ∑ p ∈ S, 1/(p:ℝ) ≤ 10)
    (f g : ℕ → ℝ) (hfg : ∀ p ∈ S, |f p - g p| ≤ ε) :
    |(∑ p ∈ S, 1/(p:ℝ)*f p) - ∑ p ∈ S, 1/(p:ℝ)*g p| ≤ 10*ε := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h he.le))
  rw [sum_mul]
  apply sum_le_sum
  intro p hp
  rw [← mul_sub, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/p by positivity)]
  exact mul_le_mul_of_nonneg_left (hfg p hp) (by positivity)

private theorem layer_pos {x p : ℕ} {a b : ℝ} (h : p ∈ layer x a b) : 0 < p :=
  (mem_filter.mp (mem_filter.mp h).1).2.pos

theorem model_eq (x : ℕ) (a b η : ℝ) (j : Bool) :
    model x a b η j = ∑ p ∈ layer x (a+η) (b-η), 1/(p:ℝ)*(∑ r ∈ mults x p η j, 1/(r:ℝ)*kern x (p*r)) := by
  simp only [model, units, card_sigma, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (layer_pos hp).ne'
  apply sum_congr rfl
  intro r hr
  have hr' : (r : ℝ) ≠ 0 := by
    unfold mults at hr
    split at hr
    · exact_mod_cast (layer_pos hr).ne'
    · simp only [mem_singleton] at hr
      simp [hr]
  rw [kern, Nat.cast_mul]
  field_simp

end AreaH
