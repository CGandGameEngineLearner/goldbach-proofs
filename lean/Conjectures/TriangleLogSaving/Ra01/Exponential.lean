import Conjectures.TriangleLogSaving.Ra01.Plan

/-!
Rational witnesses for both signs of a logarithmic estimate.
On an interval of length x/n we use the cubic lower Taylor bound.
All comparisons on the certificates are integer comparisons.
-/
namespace RAOne.LB
open Real
noncomputable section

def cubic (x : ℝ) := 1 + x + x^2/2 + x^3/6

lemma cubic_le (x : ℝ) : cubic x ≤ exp x := by
  let f (u : ℝ) := exp u - cubic u
  let g (u : ℝ) := exp u - (1 + u + u^2/2)
  have hg : Monotone g := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun u => exp u - (1+u)) ?_ ?_
    · intro u
      have h := hasDerivAt_id' u
      convert (Real.hasDerivAt_exp u).sub ((h.const_add 1).add ((h.pow 2).div_const 2)) using 1
      norm_num
    · intro u
      change 0 ≤ exp u - (1+u)
      linarith [add_one_le_exp u]
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have h := hasDerivAt_id' u
    convert (Real.hasDerivAt_exp u).sub (((h.const_add 1).add
      ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 6)) using 1
    all_goals norm_num [f, cubic, g, funext_iff]
    all_goals ring
  have hz : g 0 = 0 := by norm_num [g]
  have h0 : f 0 = 0 := by norm_num [f,cubic]
  suffices he : f 0 ≤ f x by rwa [h0, show f x = exp x - cubic x from rfl, sub_nonneg] at he
  rcases le_total x 0 with hx|hx
  · have hf : AntitoneOn f (Set.Iic 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).hasDerivWithinAt) ?_
      intro u hu
      exact (hg (Set.mem_Iic.mp (interior_subset hu))).trans_eq hz
    exact hf hx (by simp) hx
  · have hf : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).hasDerivWithinAt) ?_
      intro u hu
      exact hz.symm.trans_le (hg (Set.mem_Ici.mp (interior_subset hu)))
    exact hf (by simp) hx hx

end

def stepNum (u d : ℤ) : ℤ := 6*d^3 + 6*u*d^2 + 3*u^2*d + u^3
def expOK (x y : ℚ) (n : ℕ) : Bool :=
  let d : ℤ := y.den * n
  decide (0 < n) && decide (0 ≤ stepNum y.num d) &&
    decide (x.num * (6*d^3)^n ≤ stepNum y.num d ^ n * x.den)

lemma exp_lower (x y : ℚ) (n : ℕ) (h : expOK x y n = true) :
    (x : ℝ) ≤ exp y := by
  simp only [expOK, Bool.and_eq_true, decide_eq_true_eq] at h
  let d : ℤ := y.den * n
  have hn : 0 < n := h.1.1
  have hd : 0 < d := by unfold d; have := y.den_pos; positivity
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hx : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have he : cubic ((y:ℝ) / n) = (stepNum y.num d:ℝ)/(6*(d:ℝ)^3) := by
    have hq : (y:ℝ) / n = (y.num:ℝ)/d := by rw [Rat.cast_def, div_div]; simp [d]
    rw [hq, cubic, stepNum]
    push_cast
    field_simp
    ring
  have hnn : (0:ℝ) ≤ stepNum y.num d := by exact_mod_cast h.1.2
  have hu := cubic_le ((y:ℝ)/n)
  rw [he] at hu
  have hh := pow_le_pow_left₀ (div_nonneg hnn (by positivity)) hu n
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), div_pow] at hh
  refine le_trans ?_ hh
  rw [Rat.cast_def x, div_le_div_iff₀ hx (by positivity)]
  exact_mod_cast (show x.num * (6*d^3)^n ≤ stepNum y.num d ^ n * x.den from h.2)

lemma log_upper (x y : ℚ) (n : ℕ) (hx : 0 < x) (h : expOK x y n = true) :
    log (x:ℝ) ≤ (y:ℝ) :=
  (log_le_iff_le_exp (by exact_mod_cast hx : (0:ℝ) < x)).mpr (exp_lower x y n h)

lemma log_lower (x y : ℚ) (n : ℕ) (hx : 0 < x) (h : expOK (1/x) (-y) n = true) :
    (y:ℝ) ≤ log (x:ℝ) := by
  have hh := log_upper (1/x) (-y) n (by positivity) h
  push_cast at hh
  simpa [one_div] using hh

end RAOne.LB
