import Conjectures.Goldbach.F8Direct.EMD2Elementary

namespace F8Direct.EM10
open Finset
noncomputable section

def horizontalPower (x σ : ℝ) : ℂ := (x : ℂ)^(-((σ : ℂ)+1000*Complex.I))

theorem horizontalPower_hasDerivAt {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    HasDerivAt (horizontalPower x)
      (-((Real.log x : ℝ) : ℂ)*horizontalPower x σ) σ := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hc' : HasDerivAt (fun z : ℂ => (x : ℂ)^(-(z+1000*Complex.I)))
      (-((Real.log x : ℝ) : ℂ)*horizontalPower x σ) (σ : ℂ) := by
    convert (((hasDerivAt_id (σ : ℂ)).add_const (1000*Complex.I)).neg.const_cpow (Or.inl hn)) using 1
    · rfl
    · rw [← Complex.ofReal_log hx.le]
      simp only [horizontalPower, Pi.neg_apply, id_eq]
      ring
  exact hc'.comp_ofReal

theorem horizontalPower_deriv (x σ : ℝ) (hx : 0 < x) :
    deriv (horizontalPower x) σ = -((Real.log x : ℝ) : ℂ)*horizontalPower x σ :=
  (horizontalPower_hasDerivAt hx σ).deriv

theorem horizontalPower_second_hasDerivAt {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    HasDerivAt (deriv (horizontalPower x))
      (((Real.log x : ℝ) : ℂ)^2 * horizontalPower x σ) σ := by
  have he : deriv (horizontalPower x) = fun u =>
      -((Real.log x : ℝ) : ℂ)*horizontalPower x u := funext (fun u => horizontalPower_deriv x u hx)
  rw [he]
  convert (horizontalPower_hasDerivAt hx σ).const_mul (-((Real.log x : ℝ) : ℂ)) using 1 <;> ring

theorem horizontalPower_norm_le {x σ : ℝ} (hx : 1 ≤ x) (hσ : 1/2 ≤ σ) :
    ‖horizontalPower x σ‖ ≤ 1 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  unfold horizontalPower
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have he : (-((σ : ℂ)+1000*Complex.I)).re = -σ := by simp
  rw [he]
  calc x^(-σ) ≤ x^(-(1/2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = 1 / Real.sqrt x := by rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]

theorem horizontalPower_second_norm_le {x σ : ℝ} (hx : 1 ≤ x) (hσ : 1/2 ≤ σ) :
    ‖((Real.log x : ℝ) : ℂ)^2 * horizontalPower x σ‖ ≤ logSquareWeight x := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hx)]
  exact (mul_le_mul_of_nonneg_left (horizontalPower_norm_le hx hσ) (sq_nonneg _)).trans_eq (by
    simp [logSquareWeight, div_eq_mul_inv])

def finiteCharacter (σ : ℝ) : ℂ :=
  ∑ m ∈ range 400, (horizontalPower (3*(m : ℝ)+1) σ - horizontalPower (3*(m : ℝ)+2) σ)

def finiteCharacterD1 (σ : ℝ) : ℂ :=
  ∑ m ∈ range 400,
    (-((Real.log (3*(m : ℝ)+1) : ℝ) : ℂ)*horizontalPower (3*(m : ℝ)+1) σ -
     -((Real.log (3*(m : ℝ)+2) : ℝ) : ℂ)*horizontalPower (3*(m : ℝ)+2) σ)

def finiteCharacterD2 (σ : ℝ) : ℂ :=
  ∑ m ∈ range 400,
    (((Real.log (3*(m : ℝ)+1) : ℝ) : ℂ)^2*horizontalPower (3*(m : ℝ)+1) σ -
     ((Real.log (3*(m : ℝ)+2) : ℝ) : ℂ)^2*horizontalPower (3*(m : ℝ)+2) σ)

theorem finiteCharacter_hasDerivAt (σ : ℝ) :
    HasDerivAt finiteCharacter (finiteCharacterD1 σ) σ := by
  unfold finiteCharacter finiteCharacterD1
  apply HasDerivAt.fun_sum
  intro m hm
  exact (horizontalPower_hasDerivAt (by positivity) σ).sub
    (horizontalPower_hasDerivAt (by positivity) σ)

theorem finiteCharacterD1_hasDerivAt (σ : ℝ) :
    HasDerivAt finiteCharacterD1 (finiteCharacterD2 σ) σ := by
  unfold finiteCharacterD1 finiteCharacterD2
  apply HasDerivAt.fun_sum
  intro m hm
  have h1 := horizontalPower_second_hasDerivAt (show 0 < 3*(m : ℝ)+1 by positivity) σ
  have h2 := horizontalPower_second_hasDerivAt (show 0 < 3*(m : ℝ)+2 by positivity) σ
  have e1 : deriv (horizontalPower (3*(m : ℝ)+1)) = fun u =>
      -((Real.log (3*(m : ℝ)+1) : ℝ) : ℂ)*horizontalPower (3*(m : ℝ)+1) u :=
    funext (fun u => horizontalPower_deriv (3*(m : ℝ)+1) u (by positivity))
  have e2 : deriv (horizontalPower (3*(m : ℝ)+2)) = fun u =>
      -((Real.log (3*(m : ℝ)+2) : ℝ) : ℂ)*horizontalPower (3*(m : ℝ)+2) u :=
    funext (fun u => horizontalPower_deriv (3*(m : ℝ)+2) u (by positivity))
  rw [e1] at h1
  rw [e2] at h2
  exact h1.sub h2

theorem finite_sum_d2_le {σ : ℝ} (hσ : 1/2 ≤ σ) :
    ‖deriv (deriv finiteCharacter) σ‖ ≤ (8707/3 : ℝ) := by
  have he : deriv finiteCharacter = finiteCharacterD1 :=
    funext (fun u => (finiteCharacter_hasDerivAt u).deriv)
  rw [he, (finiteCharacterD1_hasDerivAt σ).deriv]
  calc ‖finiteCharacterD2 σ‖ ≤
      ∑ m ∈ range 400,
        ‖((Real.log (3*(m : ℝ)+1) : ℝ) : ℂ)^2*horizontalPower (3*(m : ℝ)+1) σ -
        ((Real.log (3*(m : ℝ)+2) : ℝ) : ℂ)^2*horizontalPower (3*(m : ℝ)+2) σ‖ :=
          norm_sum_le _ _
    _ ≤ ∑ m ∈ range 400,
        (logSquareWeight (3*(m : ℝ)+1) + logSquareWeight (3*(m : ℝ)+2)) := by
          apply sum_le_sum
          intro m hm
          exact (norm_sub_le _ _).trans (add_le_add
            (horizontalPower_second_norm_le (by have := Nat.cast_nonneg (α := ℝ) m; linarith) hσ)
            (horizontalPower_second_norm_le (by have := Nat.cast_nonneg (α := ℝ) m; linarith) hσ))
    _ ≤ _ := finite_logSquareWeight_sum_le

end
end F8Direct.EM10
