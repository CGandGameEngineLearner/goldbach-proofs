module

public import EHP.PairedCubicSlices

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace EHP

/-- The term which changes sign when the height is reflected, after factoring
out the constant coefficient of the real cubic slice. -/
def cubicOddFactor (n α f θ h : ℝ) : ℝ :=
  2*h*f*Real.sin (2*θ)*Real.sin (n*θ+α) + 4*h^3*Real.cos (n*θ+α)

/-- At opposite heights the two signs depend on the constant coefficient
only through its absolute value. This identity also holds when either
discriminant vanishes. -/
theorem cubic_opposite_sign_counts (n α β f g θ h : ℝ) :
    let E := cubicEvenSlice n α f θ h
    let y := Real.sin (n*θ+α)
    let C := |g*Real.sin ((n-3)*θ+α+β)|
    let B := |cubicOddFactor n α f θ h|
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then 1 else 0) =
    (if 0<E+C^2*y^2+C*B then 1 else 0) + (if 0<E+C^2*y^2-C*B then 1 else 0) := by
  dsimp only
  let c := g*Real.sin ((n-3)*θ+α+β)
  let y := Real.sin (n*θ+α)
  let B := cubicOddFactor n α f θ h
  let W := cubicEvenSlice n α f θ h + c^2*y^2
  have hplus : cubicPhaseTest n α β f g θ h = W+c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  have hminus : cubicPhaseTest n α β f g θ (-h) = W-c*B := by
    dsimp [W,c,y,B,cubicEvenSlice,cubicOddFactor,cubicPhaseTest]; ring
  rw [hplus,hminus,sq_abs,←abs_mul]
  change _ = (if 0<W+|c*B| then 1 else 0) + (if 0<W-|c*B| then 1 else 0)
  rcases le_total 0 (c*B) with hs|hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs,←sub_eq_add_neg,sub_neg_eq_add,add_comm]

/-- For C in [a,b], the lower of the two signed discriminants is positive
throughout the interval if its three quadratic Bernstein coefficients are
positive. The interval may consist of a single point. -/
theorem cubic_constant_interval_positive (E Y B a b C : ℝ)
    (hC : C ∈ Icc a b) (h₀ : 0<E+a^2*Y-a*B)
    (h₁ : 0<2*E+2*a*b*Y-(a+b)*B) (h₂ : 0<E+b^2*Y-b*B) :
    0<E+C^2*Y-C*B := by
  rcases eq_or_lt_of_le (hC.1.trans hC.2) with he|he
  · have hc : C=a := le_antisymm (hC.2.trans he.ge) hC.1
    simpa only [hc] using h₀
  have hid : (b-a)^2*(E+C^2*Y-C*B) =
      (b-C)^2*(E+a^2*Y-a*B) +
      ((b-C)*(C-a))*(2*E+2*a*b*Y-(a+b)*B) +
      (C-a)^2*(E+b^2*Y-b*B) := by ring
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hC.2) (sub_nonneg.mpr hC.1)) h₁.le
  have hp : 0 < (b-a)^2*(E+C^2*Y-C*B) := by
    rw [hid]
    rcases eq_or_lt_of_le hC.1 with h|h
    · have hb : 0<b-C := by linarith only [h,he]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_pos hb) h₀) hn) (mul_nonneg (sq_nonneg _) h₂.le)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (sq_nonneg _) h₀.le) hn)
        (mul_pos (sq_pos_of_pos (sub_pos.mpr h)) h₂)
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- The other sign is increasing as a function of the nonnegative
magnitude of the constant coefficient. -/
theorem cubic_constant_one_lower (E Y B a C : ℝ) (hY : 0≤Y) (hB : 0≤B)
    (ha : 0≤a) (hC : a≤C) : E+a^2*Y+a*B ≤ E+C^2*Y+C*B := by
  have hs := pow_le_pow_left₀ ha hC 2
  linarith only [mul_le_mul_of_nonneg_right hs hY,mul_le_mul_of_nonneg_right hC hB]

/-- A half-line of constant coefficients is admissible once the decreasing
sign has passed the vertex of its quadratic. -/
theorem cubic_constant_tail_lower (E Y B a C : ℝ) (hY : 0≤Y) (hC : a≤C)
    (hs : B≤2*a*Y) : E+a^2*Y-a*B ≤ E+C^2*Y-C*B := by
  have ht : 0≤(C+a)*Y-B := by
    nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hC) hY]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hC) ht]

end EHP
