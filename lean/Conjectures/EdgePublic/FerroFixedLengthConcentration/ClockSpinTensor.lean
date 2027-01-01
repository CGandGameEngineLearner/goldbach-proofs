import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinMargin

noncomputable section
namespace FTOD.FixedClock.Spin
open Finset CD
open scoped Classical Topology

open Lee Press
variable {l D : ℕ} {β t : ℝ}

def flatten (l D : ℕ) : Spins l D ≃ ((T D × X l) → Bool) where
  toFun u := fun q => u q.1 q.2
  invFun a := fun i x => a (i,x)
  left_inv _ := rfl
  right_inv _ := rfl

def shift (l D : ℕ) : Spins l D ≃ Spins l D where
  toFun v := fun i => v (i-1)
  invFun v := fun i => v (i+1)
  left_inv v := by simp
  right_inv v := by simp

lemma free_stable (l : ℕ) {r : ℝ} (hr : 0 < r) : Lee.Stable (Clock.free l r) := by
  have h := Press.Disc.heat_stable l (show 0 < 2*r by positivity)
  rw [spinH,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

lemma tilted_sum (t : ℝ) (u : Spins l D) (b : T D × X l → ℂ) :
    (Real.exp (t * ∑ i, spinSum (u i)):ℂ) *
        ∏ k : T D × X l, Lee.tag (b k) (flatten l D u k) =
      (∏ _ : T D × X l, (Real.exp (t/2):ℂ)) *
        ∏ k : T D × X l, Lee.tag ((Real.exp (-t):ℂ)*b k) (flatten l D u k) := by
  rw [show (∑ i, spinSum (u i)) = ∑ k, spinValue (flatten l D u k) by
    (rw [Fintype.sum_prod_type];rfl),mul_sum,Real.exp_sum,Complex.ofReal_prod,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  cases flatten l D u k
  · simp only [spinValue,Bool.false_eq_true,ite_false,tag,← mul_assoc,
      ← Complex.ofReal_mul,← Real.exp_add]
    rw [show t*(-1/2) = t/2 + -t by ring]
  · simp only [spinValue,ite_true,tag,mul_one]
    rw [show t*(1/2) = t/2 by ring]

end FTOD.FixedClock.Spin
