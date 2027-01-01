import Conjectures.EdgePublic.FerroDisjointBlockDeficit.LowerDefs

noncomputable section
namespace FTOD.EndWindow.Last
open Finset Equiv Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

theorem log_discount {x w : ℝ} (hx : |x| ≤ w) (hw : w ≤ 1/2) :
    -x - 2*w^2 ≤ Real.log (1-x) := by
  have h : (1:ℝ)/2 ≤ 1-x := by linarith [le_abs_self x]
  have hp : 0 < 1-x := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have h2 : x^2 ≤ w^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hh : x^2 / (1-x) ≤ 2 * w^2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg w)]
  have he : (1-x)⁻¹ - 1 = x + x^2 / (1-x) := by field_simp; ring
  linarith

theorem tilt_log {U : Type} [Fintype U] (a b v P : U → ℝ) (s d : ℝ)
    (ha : ∀ x, 0 ≤ a x) (hab : ∀ x, a x ≤ b x)
    (hp : ∀ x, 0 < P x) (hz : 0 < ∑ x, a x)
    (hl : ∀ x, -s * v x - d ≤ Real.log (P x)) :
    0 < ∑ x, b x * P x ∧
    Real.log (∑ x, a x) - s * (∑ x, a x * v x) / (∑ x, a x) - d ≤
      Real.log (∑ x, b x * P x) := by
  let Z := ∑ x, a x
  let H := ∑ x, a x * v x
  let u := -(s * H / Z) - d
  have he (x : U) : (1-d-u) - s*v x ≤ P x / Real.exp u := by
    apply le_trans _ (show Real.exp (-s * v x - d - u) ≤ P x / Real.exp u by
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_right ((Real.le_log_iff_exp_le (hp x)).mp (hl x))
        (Real.exp_pos _).le)
    linarith [Real.add_one_le_exp (-s * v x - d - u)]
  have h : Real.exp u * Z ≤ ∑ x, b x * P x := by
    calc
      _ = Real.exp u * ((1-d-u)*Z - s*H) := by
        have hzh : Z ≠ 0 := hz.ne'
        dsimp only [u]
        field_simp
        ring
      _ = ∑ x, Real.exp u * ((1-d-u)*a x - s*(a x*v x)) := by
        rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ x, b x * P x := by
        refine sum_le_sum fun x _ => ?_
        calc
          _ = ((1-d-u)-s*v x) * Real.exp u * a x := by ring
          _ ≤ P x * b x := by
            apply le_trans (mul_le_mul_of_nonneg_right
              ((le_div_iff₀ (Real.exp_pos u)).mp (he x)) (ha x))
            exact mul_le_mul_of_nonneg_left (hab x) (hp x).le
          _ = _ := mul_comm _ _
  have hz' : 0 < Z := hz
  have hp' := mul_pos (Real.exp_pos u) hz'
  refine ⟨hp'.trans_le h, le_trans ?_ (Real.log_le_log hp' h)⟩
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]
  dsimp only [u, H, Z]
  exact le_of_eq (by ring)

theorem tilt_prod {U J : Type} [Fintype U] [Fintype J]
    (a b : U → ℝ) (f : J → U → ℝ) {s K : ℝ}
    (ha : ∀ x, 0 ≤ a x) (hab : ∀ x, a x ≤ b x) (hz : 0 < ∑ x, a x)
    (hs : 0 ≤ s) (hsmall : s * K ≤ 1/2) (hf : ∀ j x, |f j x| ≤ K) :
    0 < ∑ x, b x * ∏ j, (1 - s * f j x) ∧
    Real.log (∑ x, a x) - s * (∑ j, ∑ x, a x * f j x) / (∑ x, a x) -
      2 * (s * K)^2 * Fintype.card J ≤ Real.log (∑ x, b x * ∏ j, (1 - s * f j x)) := by
  have h (j : J) (x : U) : |s * f j x| ≤ s * K := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hf j x) hs
  have hp (j : J) (x : U) : 0 < 1 - s * f j x := by
    linarith [le_abs_self (s * f j x), h j x]
  have he : (∑ j, ∑ x, a x * f j x) = ∑ x, a x * ∑ j, f j x := by
    rw [sum_comm]
    simp only [mul_sum]
  rw [he]
  refine tilt_log a b (fun x => ∑ j, f j x) (fun x => ∏ j, (1 - s*f j x))
    s _ ha hab (fun x => prod_pos fun j _ => hp j x) hz ?_
  intro x
  rw [Real.log_prod (fun j _ => (hp j x).ne')]
  apply le_trans _ (sum_le_sum (s := univ) fun j _ => log_discount (h j x) hsmall)
  rw [sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end FTOD.EndWindow.Last
