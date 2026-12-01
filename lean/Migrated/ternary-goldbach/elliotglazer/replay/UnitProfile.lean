import RectReduction
import ProfilePositive

open Real
noncomputable section
namespace GoldbachEnergy

/-- The unit-twist profile depends on the denominator only through monotone zero counts. -/
theorem unit_profile_monotone {d Q : ℕ} [NeZero d] (hd : d ≤ Q) :
    boxProfile d 32 (4/32) 7 0 0 ≤ boxProfile Q 32 (4/32) 7 0 0 := by
  let y := anchorY ((32:ℕ)*(4/32:ℝ)) 7 (π/2)
  have hy : 0 < y := (by norm_num : 0 < ((32:ℕ):ℝ)*(4/32)+7/2).trans_le (le_max_left _ _)
  have h := rayCore_box (logBP_nonneg d y) (logBP_order hd y) (e:=π/2)
    (by positivity) le_rfl (by norm_num : 0 ≤ ((32:ℕ):ℝ)*(4/32)) (by norm_num : (0:ℝ)<7) hy
    (by exact disk_nonneg (by norm_num) (by norm_num : (7:ℝ)/2 ≤ 9))
  have c := core_order (m:=32) hd (by norm_num : (0:ℝ)≤4/32) (by norm_num) 0 0
  unfold boxProfile
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [boxTopAt,boxGammaTop,slowAngle,if_pos rfl,if_true,twistAngle,mul_zero,Real.arctan_zero,
    add_zero,y] using add_le_add (add_le_add c h) h

def unitCap (M : ℕ) := boxProfile M 32 (4/32) 7 0 0

def rectAmountWithUnit (U : ℝ) (a b c q₀ : ℝ) (Q m : ℕ) (h W l r : ℝ) :=
  let R := Real.exp (a/2)
  let z := twistSize l
  let v := twistSize r
  min c (b*Real.sqrt (2/q₀)/z) +
    rectScale b Q (Real.exp a) R (boxProfile Q m h W l r) U
      (trivialBox Q a b z v (twistAngle r)) (verticalBox (TernaryGoldbach.Explicit.DN Q) v R (slowAngle r))

theorem rectAmount_unit_cap {Q M m : ℕ} [NeZero Q] (hQM : Q ≤ M) {U : ℝ} (hu : unitCap M ≤ U)
    {a b c q₀ h W l r : ℝ} (hb : 0 ≤ b) :
    rectAmount a b c q₀ Q m h W l r ≤ rectAmountWithUnit U a b c q₀ Q m h W l r := by
  have hunit := (unit_profile_monotone hQM).trans hu
  unfold rectAmount rectAmountWithUnit rectScale
  dsimp only
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hb (Real.exp_pos _).le)
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact add_le_add (add_le_add (add_le_add hunit le_rfl) le_rfl) le_rfl

#print axioms unit_profile_monotone
#print axioms rectAmount_unit_cap
end GoldbachEnergy
