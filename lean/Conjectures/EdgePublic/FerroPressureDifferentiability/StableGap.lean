import Conjectures.EdgePublic.FerroPressureDifferentiability.StableSlot

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

lemma left_norm {x : ℝ} (j : Bool) :
    1+x ≤ ‖1 + (x : ℂ) * xi j‖ := by
  have h := Complex.re_le_norm (1 + (x:ℂ) * xi j)
  cases j <;> simpa [xi] using h

lemma right_norm {x : ℝ} (hx : -1/2 ≤ x) (hx' : x ≤ 0) (j : Bool) :
    ‖1 + (x : ℂ) * xi j‖ ≤ 1 + x/2 := by
  have h : ‖1 + (x : ℂ) * xi j‖^2 = (1+x)^2 + x^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    cases j <;> simp [xi] <;> ring
  nlinarith [norm_nonneg (1 + (x:ℂ) * xi j)]

def multiplier (α m : ℝ) (i : Option Bool) (u : Bool) : ℂ :=
  match i with
  | none => 1
  | some a => 1 + α * xi a * (spinValue u - m)

def extra (α : ℝ) (i : Option Bool) (z : ℂ) : ℂ :=
  if i.isSome then (α:ℂ)^2 * z else 0

lemma gap_some {α m : ℝ} (ha : 0 < α) (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2)
    (i : Bool) :
    α/2 ≤ ‖multiplier α m (some i) true‖ - ‖multiplier α m (some i) false‖ := by
  have hm' := abs_le.mp hm
  have hl := left_norm (x := α * (1/2-m)) i
  have hr := right_norm (x := α * (-1/2-m))
    (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hm'.2)])
    (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)) i
  have e (x : ℝ) : (α:ℂ) * xi i * ((x:ℂ) - m) = ((α*(x-m):ℝ):ℂ) * xi i := by
    push_cast
    ring
  change α/2 ≤ ‖1 + (α:ℂ) * xi i * (((1/2:ℝ):ℂ) - m)‖ -
    ‖1 + (α:ℂ) * xi i * (((-1/2:ℝ):ℂ) - m)‖
  rw [e,e]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hm'.2)]

lemma gap_gate {α m : ℝ} (ha : 0 < α) (ha' : α ≤ 1/1000) (hm : |m| ≤ 1/2)
    (i : Option Bool) {r z : ℂ} (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1/1000) :
    let a := multiplier α m i true
    let b := multiplier α m i false * r
    ‖b‖ < ‖a‖ ∧ ‖extra α i z‖ * (1+‖r‖)^2 < (‖a‖-‖b‖)^2 := by
  cases i with
  | none =>
    simp only [multiplier, extra, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      norm_zero, zero_mul, norm_one, one_mul]
    exact ⟨hr, sq_pos_of_pos (by linarith)⟩
  | some i =>
    dsimp only
    let a := multiplier α m (some i) true
    let b := multiplier α m (some i) false
    have h1 : α/2 ≤ ‖a‖ - ‖b * r‖ := by
      rw [norm_mul]
      exact (gap_some ha ha' hm i).trans (sub_le_sub_left
        (mul_le_of_le_one_right (norm_nonneg _) hr.le) _)
    refine ⟨by change ‖b*r‖ < ‖a‖; linarith, ?_⟩
    change ‖(α:ℂ)^2*z‖ * (1+‖r‖)^2 < (‖a‖-‖b*r‖)^2
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    calc
      _ ≤ α^2 * (1/1000) * (1+(1:ℝ))^2 := by gcongr
      _ < (α/2)^2 := by nlinarith [sq_pos_of_pos ha]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _

end FTOD.Press.Disc
