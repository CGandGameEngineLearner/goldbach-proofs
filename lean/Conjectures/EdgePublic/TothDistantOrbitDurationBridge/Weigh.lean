import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.ExpectBase
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.FddMass

noncomputable section
namespace DistantBridge
open MeasureTheory TothFarBridge TothGreen
open scoped Classical

variable {d : ℕ}

def expectAt (R : TothPTL.RWData d) (F : ℝ → W d → ℝ) (z : Fin d → ℤ) (t : ℝ) :=
  ∫ p, eval F t p ∂(pinned R (radius z ^ 2 * t) z : Measure (Paths d))

lemma expectAt_bound (R : TothPTL.RWData d) (F : ℝ → W d → ℝ)
    (hf : ∀ t p, |F t p| ≤ 1) (z : Fin d → ℤ) (t : ℝ) :
    |expectAt R F z t| ≤ 1 := by
  have h : ∀ᵐ p ∂(pinned R (radius z ^ 2 * t) z : Measure (Paths d)), ‖eval F t p‖ ≤ 1 :=
    Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hf _ _
  simpa [expectAt] using norm_integral_le_of_norm_le_const h

lemma unpin (R : TothPTL.RWData d) (z : Fin d → ℤ) {b : ℝ} (hb : 0 < b)
    {g : Paths d → ℝ} (hg : Measurable g) :
    kernel b z * (∫ p, g p ∂(pinned R b z : Measure (Paths d))) =
      ∫ ξ, if disp R.N ξ b = z then g (clamped 1 (path R.N b ξ)) else 0 ∂R.ν := by
  rw [← Fdd.mass_eq R hb z]
  by_cases hp : R.ν {ξ | disp R.N ξ b = z} = 0
  · have h : ∀ᵐ ξ ∂R.ν, disp R.N ξ b ≠ z := by
      rw [ae_iff]
      simpa only [not_not] using hp
    rw [Measure.real,hp,ENNReal.toReal_zero,zero_mul]
    symm
    exact integral_eq_zero_of_ae (h.mono fun ξ hξ => ite_eq_right hξ)
  have hne : R.ν.real {ξ | disp R.N ξ b = z} ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hp,measure_ne_top _ _⟩
  rw [pinned_integral R b z hp hg,smul_eq_mul, mul_inv_cancel_left₀ hne]

lemma ref_eq (R : TothPTL.RWData d) {β : ℝ} (hb : 0 < β) (x y : TothPTL.Lat d)
    (hr : 0 < radius (y-x)) (F : ℝ → W d → ℝ) (hm : Measurable (Function.uncurry F)) :
    refArg R β x y F = ∑' j : ℕ, kernel (((j:ℝ)+1)*β) (y-x) *
      expectAt R F (y-x) (((j:ℝ)+1)*β / radius (y-x)^2) := by
  refine tsum_congr fun j => ?_
  have hp : 0 < ((j:ℝ)+1)*β := by positivity
  have he : radius (y-x)^2 * (((j:ℝ)+1)*β / radius (y-x)^2) = ((j:ℝ)+1)*β :=
    mul_div_cancel₀ _ (by positivity)
  rw [expectAt,he,unpin R (y-x) hp (eval_meas F hm _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only [eval]
  split_ifs
  · apply congrArg (F _)
    funext i u l
    have hclip : clip 1 u.val = u.val := by
      rw [clip, Nat.cast_one,max_eq_right u.property.1,min_eq_right u.property.2]
    simp only [clamped,hclip,path,← mul_assoc,Real.sqrt_div hp.le,Real.sqrt_sq hr.le]
    field_simp
  · rfl

end DistantBridge
end
