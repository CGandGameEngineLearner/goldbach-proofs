import CellFormula

open Real Complex Finset TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy

def bpShift (y : ℝ) := Real.log ((y+22)/22)+10*Real.log ((y+11)/11)

theorem logBP_vertical (Q : ℕ) [NeZero Q] {y : ℝ} (hy : 0 ≤ y) :
    logBP Q y = logBP Q 0 + bpShift y := by
  have hQ : (0:ℝ)<Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hx : 0 < BP Q 0/0.355 := div_pos ((by norm_num : (0:ℝ)<1400).trans_le (one_le_BP (N:=Q) 0)) (by norm_num)
  have hy1 : 0 < (y+11)/11 := by positivity
  have hy2 : 0 < (y+22)/22 := by positivity
  have factor : BP Q y/0.355 = (BP Q 0/0.355)*((y+22)/22)*((y+11)/11)^10 := by
    unfold BP
    rw [abs_of_nonneg hy,abs_zero,show (10:ℝ)=(10:ℕ) by norm_num]
    simp only [Real.rpow_natCast]
    ring
  unfold logBP bpShift
  rw [factor,Real.log_mul (mul_pos hx hy2).ne' (pow_pos hy1 10).ne',
    Real.log_mul hx.ne' hy2.ne',Real.log_pow]
  push_cast
  ring

def raySlope (d A W : ℝ) := Real.sqrt (2*π)*Real.exp (-(d*A))*invDisk (W/2)*(1-Real.exp (-(d*W)))⁻¹
def rayShift (d W y : ℝ) := bpShift y + (11*W/y)*Real.exp (-(d*W))*(1-Real.exp (-(d*W)))⁻¹

theorem ray_affine (Q : ℕ) [NeZero Q] (d A W : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    rayCore (logBP Q y) d A W y = raySlope d A W*(logBP Q 0+rayShift d W y) := by
  rw [logBP_vertical Q hy]
  unfold rayCore raySlope rayShift
  ring

/-- The mesh and ray coefficients are shared across every denominator at these angles. -/
theorem box_top_affine (Q m : ℕ) [NeZero Q] (h W lo hi ds df : ℝ) {ys yf : ℝ} (hs : 0 ≤ ys) (hf : 0 ≤ yf) :
    boxGammaTop Q m h W lo hi ds df ys yf =
     (meshCoeff m h lo hi (π/2-lo) (π/2-hi)+raySlope ds (m*h) W+raySlope df (m*h) W)*logBP Q 0+
       (raySlope ds (m*h) W*rayShift ds W ys+raySlope df (m*h) W*rayShift df W yf) := by
  unfold boxGammaTop
  rw [core_normalized,ray_affine Q ds (m*h) W hs,ray_affine Q df (m*h) W hf]
  ring

#print axioms box_top_affine
end GoldbachEnergy
