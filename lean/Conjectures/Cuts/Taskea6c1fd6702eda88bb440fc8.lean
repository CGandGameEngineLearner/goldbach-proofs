import Mathlib

/-!
# L-goldbach-cut-ea6c1fd6702eda88bb440fc8

Orthogonality identity for the central representation count.  The integrand is the
product `S(α) T(α) K(α)` of three finite exponential sums; expanding the triple sum
and using `∫₀¹ e(kα) dα = [k = 0]` turns the integral into a sum of indicators.
For `x` in the central interval `I` and `j < 3` the frequency `x + y - (n + 2j - 2)`
vanishes for exactly one `y` in `range (n+3)`, namely `y = n + 2j - 2 - x`.

The interval-integral and Fourier-mode lemmas are adapted from the accepted proof
`Conjectures.Cuts.Taskd423f8eb70eee23aa870c90d`.
-/

namespace Conjectures.Cuts.Taskea6c1fd6702eda88bb440fc8_aux

open Finset MeasureTheory

/-- The prime-log weight of the statement. -/
noncomputable def th (m : ℕ) : ℝ := if Nat.Prime m then Real.log ↑m else (0 : ℝ)

/-- The additive character `e(t) = exp(2πi t)` of the statement. -/
noncomputable def ph (t : ℝ) : ℂ := Complex.exp (↑((2 : ℝ) * Real.pi * t) * Complex.I)

/-- The central interval `I` of the statement. -/
def Ifin (n : ℕ) : Finset ℕ :=
  {x ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * x ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * x}

/-- The `m`-th Fourier mode on `[0,1]`. -/
noncomputable def mode (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

private theorem integral_mode (m : ℤ) :
    (∫ t : ℝ in (0 : ℝ)..1, mode m t) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [mode]
  · have hc : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    unfold mode
    rw [integral_exp_mul_complex hc]
    simp [hm, Complex.exp_int_mul_two_pi_mul_I]

/-- Three additive characters multiply into one Fourier mode. -/
private theorem ph_mul (x y N : ℕ) (t : ℝ) :
    ph ((x : ℝ) * t) * ph ((y : ℝ) * t) * ph (-((N : ℝ) * t)) =
      mode ((x : ℤ) + (y : ℤ) - (N : ℤ)) t := by
  unfold ph mode
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem cont_mode (m : ℤ) : Continuous (mode m) := by
  unfold mode
  fun_prop

theorem main (n : ℕ) (hn : (6 : ℕ) ≤ n) :
    (∫ t : ℝ in (0 : ℝ)..1,
      ((∑ x ∈ Ifin n, ↑(th x) * ph ((x : ℝ) * t)) *
        ∑ y ∈ Finset.range (n + (3 : ℕ)), ↑(th y) * ph ((y : ℝ) * t)) *
        ∑ j ∈ Finset.range (3 : ℕ), ph (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * t))).re =
      ∑ j ∈ Finset.range (3 : ℕ), ∑ x ∈ Ifin n,
        th x * th (n + (2 : ℕ) * j - (2 : ℕ) - x) := by
  let term (j x y : ℕ) (t : ℝ) :=
    ((th x : ℂ) * (th y : ℂ)) * mode ((x : ℤ) + (y : ℤ) - ((n + 2 * j - 2 : ℕ) : ℤ)) t
  have expand (t : ℝ) :
      ((∑ x ∈ Ifin n, ↑(th x) * ph ((x : ℝ) * t)) *
        ∑ y ∈ Finset.range (n + (3 : ℕ)), ↑(th y) * ph ((y : ℝ) * t)) *
        ∑ j ∈ Finset.range (3 : ℕ), ph (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * t)) =
      ∑ j ∈ Finset.range (3 : ℕ), ∑ x ∈ Ifin n,
        ∑ y ∈ Finset.range (n + (3 : ℕ)), term j x y t := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro y _
    unfold term
    rw [show ((th x : ℂ) * ph ((x : ℝ) * t)) * ((th y : ℂ) * ph ((y : ℝ) * t)) *
        ph (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * t)) =
        ((th x : ℂ) * (th y : ℂ)) *
          (ph ((x : ℝ) * t) * ph ((y : ℝ) * t) *
            ph (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * t))) by ring,
      ph_mul]
  have cont (j x y : ℕ) : Continuous (term j x y) := by
    unfold term
    exact continuous_const.mul (cont_mode _)
  have hint (j x y : ℕ) :
      IntervalIntegrable (fun t => term j x y t) MeasureTheory.volume 0 1 :=
    (cont j x y).intervalIntegrable 0 1
  have eval (j x y : ℕ) (hx : x ∈ Ifin n) :
      (∫ t : ℝ in (0 : ℝ)..1, term j x y t) =
        if y = n + 2 * j - 2 - x then (th x : ℂ) * (th y : ℂ) else 0 := by
    have hx3 : 3 * x ≤ 2 * n := (mem_filter.mp hx).2.1
    have hxj : x ≤ n + 2 * j - 2 := by
      have hxn : x ≤ n := by
        have := (mem_filter.mp hx).1
        exact Nat.le_of_lt_succ (mem_range.mp this)
      omega
    have hfreq : ((x : ℤ) + (y : ℤ) - ((n + 2 * j - 2 : ℕ) : ℤ)) = 0 ↔ y = n + 2 * j - 2 - x := by
      omega
    unfold term
    rw [intervalIntegral.integral_const_mul, integral_mode]
    rw [if_congr hfreq rfl rfl]
    split_ifs <;> simp
  have inner (j x : ℕ) (hj : j < 3) (hx : x ∈ Ifin n) :
      (∑ y ∈ Finset.range (n + (3 : ℕ)), ∫ t : ℝ in (0 : ℝ)..1, term j x y t) =
        (th x : ℂ) * (th (n + 2 * j - 2 - x) : ℂ) := by
    have hsub : n + 2 * j - 2 - x ≤ n + 2 * j - 2 := Nat.sub_le _ _
    have htop : n + 2 * j - 2 ≤ n + 2 := by omega
    have hmem : n + 2 * j - 2 - x ∈ Finset.range (n + (3 : ℕ)) := by
      rw [mem_range]
      omega
    simp_rw [eval j x _ hx]
    rw [Finset.sum_eq_single (n + 2 * j - 2 - x) (fun y _ hy => by simp [hy])
      (fun h => absurd hmem h)]
    simp
  have outer (j : ℕ) :
      IntervalIntegrable
        (fun t => ∑ x ∈ Ifin n, ∑ y ∈ Finset.range (n + (3 : ℕ)), term j x y t)
        MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun j _ => outer j)]
  have step (j : ℕ) (hj : j < 3) :
      (∫ t : ℝ in (0 : ℝ)..1,
        ∑ x ∈ Ifin n, ∑ y ∈ Finset.range (n + (3 : ℕ)), term j x y t) =
        ∑ x ∈ Ifin n, (th x : ℂ) * (th (n + 2 * j - 2 - x) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum (fun x _ => by
      apply Continuous.intervalIntegrable
      fun_prop)]
    refine sum_congr rfl (fun x hx => ?_)
    rw [intervalIntegral.integral_finsetSum (fun y _ => hint j x y)]
    exact inner j x hj hx
  rw [sum_congr rfl (fun j hj => step j (mem_range.mp hj))]
  rw [Complex.re_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [Complex.re_sum]
  refine sum_congr rfl ?_
  intro x _
  simp

end Conjectures.Cuts.Taskea6c1fd6702eda88bb440fc8_aux

theorem Conjectures.Cuts.Taskea6c1fd6702eda88bb440fc8 :
    ∀ (x1 : ℕ),   (6 : ℕ) ≤ x1 →     have x3 : ℕ → ℝ := fun (x3 : ℕ) => if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ);     have x4 : ℝ → ℂ := fun (x4 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x4) * Complex.I);     have x5 : Finset ℕ := {x5 ∈ Finset.range (x1 + (1 : ℕ)) | (3 : ℕ) * x5 ≤ (2 : ℕ) * x1 ∧ (2 : ℕ) * x1 ≤ (6 : ℕ) * x5};     have x6 : ℝ → ℂ := fun (x6 : ℝ) => ((∑ x7 ∈ x5, ↑(x3 x7) * x4 (↑x7 * x6)) * ∑ x7 ∈ Finset.range (x1 + (3 : ℕ)), ↑(x3 x7) * x4 (↑x7 * x6)) * ∑ x7 ∈ Finset.range (3 : ℕ), x4 (-(↑(x1 + (2 : ℕ) * x7 - (2 : ℕ)) * x6));     (∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), x6 x7).re = ∑ x7 ∈ Finset.range (3 : ℕ), ∑ x8 ∈ x5, x3 x8 * x3 (x1 + (2 : ℕ) * x7 - (2 : ℕ) - x8) := by
  intro n hn
  exact Conjectures.Cuts.Taskea6c1fd6702eda88bb440fc8_aux.main n hn
