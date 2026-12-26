import Conjectures.Goldbach.LinnikFiveUnconditional
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LiuCore
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from GoldbachLiLiu by yanze6767 (commit 564982690),
   Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. Only the dyadic
   moment estimates and the orbit of modulus one are needed here.
   The latter proof uses the public period average from LiuCore. -/

namespace GoldbachLiLiuFourier
open GoldbachLiLiuResidueLimits

theorem oddOrbitLimit_one : oddOrbitLimit 1 0 = 1 := by
  unfold oddOrbitLimit
  rw [dite_eq_left (by decide : 0 < (1:ℕ) ∧ Nat.Coprime 2 1)]
  unfold periodAverage
  have he : ZMod.unitOfCoprime 2 (show Nat.Coprime 2 1 by decide) = 1 := Subsingleton.elim _ _
  rw [he,orderOf_one]
  change (∑ k ∈ Finset.range 1, ZMod.stdAddChar
    (((0:ℕ):ZMod 1) * (2 : ZMod 1) ^ (k+1))) / ((1:ℕ):ℂ) = 1
  simp

end GoldbachLiLiuFourier

open scoped Classical

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace GoldbachLiLiuGrid

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem phase_add (u v : ℝ) : phase (u+v) = phase u * phase v := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem phase_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    phase (∑ i ∈ s, x i) = ∏ i ∈ s, phase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_add, ih]

-- The continuous orthogonality proof follows the accepted MinorSavingIffMajorUpper.
private theorem fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

-- The finite reindexing follows DyadicMixedB4DualCharacter in B13BilateralVaughanReduction.
private theorem sum_range_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ a ∈ range q, f (a : ZMod q) = ∑ a : ZMod q, f a := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun a _ => (a : ZMod q))
  · simp
  · intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] using hval
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro a _
    rfl

private theorem grid_mode (q : ℕ) [NeZero q] (v : ℝ) (m : ℤ) (hm : |m| < (q : ℤ)) :
    (∑ a ∈ range q, phase ((m : ℝ)*((a : ℝ)/q+v))) / (q : ℂ) =
      if m = 0 then 1 else 0 := by
  have hphase (a : ℕ) :
      phase ((m : ℝ)*((a : ℝ)/q)) = ZMod.stdAddChar ((a : ZMod q)*(m : ZMod q)) := by
    rw [show (a : ZMod q)*(m : ZMod q) = (((a : ℤ)*m : ℤ) : ZMod q) by
      push_cast; rfl, ZMod.stdAddChar_coe]
    unfold phase
    push_cast
    congr 1
    ring
  have hmabs : m.natAbs < q := by
    have hs : (m.natAbs : ℤ) < (q : ℤ) := by simpa only [Int.natCast_natAbs] using hm
    exact_mod_cast hs
  have hz : (m : ZMod q) = 0 ↔ m = 0 := by
    constructor
    · intro hz
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((ZMod.intCast_zmod_eq_zero_iff_dvd m q).mp hz) (by simpa only [Int.natAbs_natCast] using hmabs)
    · rintro rfl
      norm_num
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp_rw [mul_add, phase_add, hphase]
  rw [← Finset.sum_mul, sum_range_zmod (fun a => ZMod.stdAddChar (a*(m : ZMod q))),
    AddChar.sum_mulShift (m : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [hz]
  split_ifs with h
  · simp [h, phase, hq0]
  · simp

theorem short_frequency_grid_average {ι : Type*} (q : ℕ) [NeZero q] (v : ℝ)
    (s : Finset ι) (m : ι → ℤ) (c : ι → ℂ)
    (h : ∀ i ∈ s, |m i| < (q : ℤ)) :
    (∑ a ∈ range q, ∑ i ∈ s, c i * phase ((m i : ℝ)*((a : ℝ)/q+v))) / (q : ℂ) =
      ∫ t in (0 : ℝ)..1, ∑ i ∈ s, c i * phase ((m i : ℝ)*t) := by
  have hintegrable (i : ι) (_ : i ∈ s) :
      IntervalIntegrable (fun t : ℝ => c i * phase ((m i : ℝ)*t)) volume 0 1 :=
    (by unfold phase; fun_prop : Continuous (fun t : ℝ => c i * phase ((m i : ℝ)*t))).intervalIntegrable _ _
  calc
    _ = ∑ i ∈ s, c i * ((∑ a ∈ range q, phase ((m i : ℝ)*((a : ℝ)/q+v))) / (q : ℂ)) := by
      rw [Finset.sum_comm]
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hintegrable]
      apply Finset.sum_congr rfl
      intro i hi
      rw [grid_mode q v (m i) (h i hi),intervalIntegral.integral_const_mul,fourier_mode]

noncomputable def dyadic (d : ℕ) (t : ℝ) : ℂ :=
  ∑ j : Fin d, phase (((2 ^ (j.val+1) : ℕ) : ℝ)*t)

private def tupleShift {k d : ℕ} (a : Fin k → Fin d) : ℕ :=
  ∑ i, 2 ^ ((a i).val+1)

private theorem tupleShift_le {k d : ℕ} (a : Fin k → Fin d) :
    tupleShift a ≤ k*2^d := by
  unfold tupleShift
  calc
    _ ≤ ∑ _i : Fin k, 2^d := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (a i).isLt)
    _ = _ := by simp

private theorem dyadic_pow (d k : ℕ) (t : ℝ) :
    dyadic d t ^ k = ∑ a : Fin k → Fin d, phase ((tupleShift a : ℝ)*t) := by
  classical
  unfold dyadic
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro a _
  rw [tupleShift, Nat.cast_sum, Finset.sum_mul, phase_sum]

private theorem dyadic_moment_expansion (d k : ℕ) (t : ℝ) :
    ((‖dyadic d t‖^(2*k) : ℝ) : ℂ) =
      ∑ a : (Fin k → Fin d) × (Fin k → Fin d),
        phase ((((tupleShift a.1 : ℤ) - (tupleShift a.2 : ℤ) : ℤ) : ℝ)*t) := by
  classical
  rw [Nat.mul_comm 2 k, pow_mul, ← norm_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, dyadic_pow,
    map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [phase_conj, ← phase_add]
  congr 1
  push_cast
  ring

-- There is no alias when a difference of two k-term dyadic frequencies has size less than q.
theorem dyadic_even_grid_moment (q d k : ℕ) [NeZero q] (v : ℝ) (hsmall : k*2^d < q) :
    (∑ a ∈ range q, ‖dyadic d ((a : ℝ)/q+v)‖^(2*k)) / (q : ℝ) =
      ∫ t in (0 : ℝ)..1, ‖dyadic d t‖^(2*k) := by
  classical
  let f : (Fin k → Fin d) × (Fin k → Fin d) → ℤ :=
    fun a => (tupleShift a.1 : ℤ) - (tupleShift a.2 : ℤ)
  have hfreq (a : (Fin k → Fin d) × (Fin k → Fin d)) (_ : a ∈ (Finset.univ : Finset _)) :
      |f a| < (q : ℤ) := by
    have ha : (tupleShift a.1 : ℤ) < (q : ℤ) := by exact_mod_cast (tupleShift_le a.1).trans_lt hsmall
    have hb : (tupleShift a.2 : ℤ) < (q : ℤ) := by exact_mod_cast (tupleShift_le a.2).trans_lt hsmall
    dsimp [f]
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hm := short_frequency_grid_average q v Finset.univ f (fun _ => (1 : ℂ)) hfreq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
  simp only [f, one_mul] at hm
  simp_rw [dyadic_moment_expansion]
  exact hm

end GoldbachLiLiuGrid

open MeasureTheory Finset
open scoped Interval

namespace GoldbachLiLiuDyadicMoment

private def orbitSum (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => g t + orbitSum g n (2 * t)

private theorem orbit_continuous {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    Continuous (orbitSum g n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact hg.add (ih.comp (continuous_const.mul continuous_id))

private theorem orbit_periodic {g : ℝ → ℝ} (hg : Function.Periodic g 1) (n : ℕ) :
    Function.Periodic (orbitSum g n) 1 := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    simp only [orbitSum, hg t, show 2 * (t + 1) = (2 * t + 1) + 1 by ring]
    rw [ih (2 * t + 1), ih (2 * t)]

private theorem integrate_halves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, f ((1 / 2 : ℝ) * t) + f ((1 / 2 : ℝ) * t + 1 / 2)) := by
  have hl := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hr := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
  rw [intervalIntegral.integral_add
    (by exact (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
    (by exact (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable ..)]
  rw [hl, hr]
  norm_num
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0 : ℝ) (1 / 2)) (hf.intervalIntegrable (1 / 2) (1 : ℝ))
  linarith only [hadd]

private theorem integrate_doubling {f : ℝ → ℝ} (hf : Continuous f)
    (hperiod : Function.Periodic f 1) :
    (∫ t in (0 : ℝ)..1, f (2 * t)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [integrate_halves (fun t : ℝ => f (2 * t)) (hf.comp (continuous_const.mul continuous_id))]
  simp only [show ∀ t : ℝ, 2 * ((1 / 2 : ℝ) * t) = t by intro t; ring,
    show ∀ t : ℝ, 2 * ((1 / 2 : ℝ) * t + 1 / 2) = t + 1 by intro t; ring,
    show ∀ t : ℝ, f (t + 1) = f t from hperiod]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  ring

private theorem normalized_orbit {g : ℝ → ℝ} (hg : Continuous g)
    (hperiod : Function.Periodic g 1)
    (hmean : ∀ t, Real.exp (g t) + Real.exp (g (t + 1 / 2)) = 2) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (orbitSum g n t)) = 1 := by
  induction n with
  | zero =>
    simp [orbitSum, intervalIntegral.integral_const, smul_eq_mul]
  | succ n ih =>
    rw [integrate_halves (fun t : ℝ => Real.exp (orbitSum g (n + 1) t))
      (Real.continuous_exp.comp (orbit_continuous hg (n + 1)))]
    have hpair (t : ℝ) :
        Real.exp (orbitSum g (n + 1) ((1 / 2 : ℝ) * t)) +
          Real.exp (orbitSum g (n + 1) ((1 / 2 : ℝ) * t + 1 / 2)) =
        2 * Real.exp (orbitSum g n t) := by
      simp only [orbitSum, Real.exp_add,
        show 2 * ((1 / 2 : ℝ) * t) = t by ring,
        show 2 * ((1 / 2 : ℝ) * t + 1 / 2) = t + 1 by ring, orbit_periodic hperiod n t]
      rw [← add_mul, hmean ((1 / 2 : ℝ) * t)]
    simp_rw [hpair]
    rw [intervalIntegral.integral_const_mul, ih]
    norm_num

private theorem orbit_sum_eq (g : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    orbitSum g n t = ∑ j ∈ Finset.range n, g ((2 : ℝ)^j * t) := by
  induction n generalizing t with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [orbitSum, ih, Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [add_comm (g t)]
    refine congrArg (· + g t) ?_
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring

theorem normalized_exponential_dyadic_sum {w : ℝ → ℝ} (hw : Continuous w)
    (hperiod : Function.Periodic w 1) (hhalf : ∀ t, w (t + 1 / 2) = -w t) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (∑ j ∈ Finset.range n,
      (w ((2 : ℝ)^(j + 1) * t) - Real.log (Real.cosh (w ((2 : ℝ)^(j + 1) * t)))))) = 1 := by
  let g : ℝ → ℝ := fun t => w t - Real.log (Real.cosh (w t))
  have hg : Continuous g := hw.sub
    ((Real.continuous_cosh.comp hw).log fun t => (Real.cosh_pos (w t)).ne')
  have hp : Function.Periodic g 1 := by
    intro t
    simp only [g, hperiod t]
  have hmean (t : ℝ) : Real.exp (g t) + Real.exp (g (t + 1 / 2)) = 2 := by
    simp only [g, hhalf t, Real.cosh_neg, Real.exp_sub,
      Real.exp_log (Real.cosh_pos (w t)), ← add_div]
    apply (div_eq_iff (Real.cosh_pos (w t)).ne').2
    rw [Real.cosh_eq]
    ring
  have horbit :
      (fun t : ℝ => Real.exp (∑ j ∈ Finset.range n,
        (w ((2 : ℝ)^(j + 1) * t) - Real.log (Real.cosh (w ((2 : ℝ)^(j + 1) * t)))))) =
      (fun t : ℝ => Real.exp (orbitSum g n (2 * t))) := by
    funext t
    rw [orbit_sum_eq]
    refine congrArg Real.exp (Finset.sum_congr rfl ?_)
    intro j _
    rw [pow_succ]
    change g ((2 : ℝ)^j * 2 * t) = g ((2 : ℝ)^j * (2 * t))
    rw [mul_assoc]
  rw [horbit, integrate_doubling (f := fun t : ℝ => Real.exp (orbitSum g n t))
    (Real.continuous_exp.comp (orbit_continuous hg n))
    (fun t => congrArg Real.exp (orbit_periodic hp n t))]
  exact normalized_orbit hg hp hmean n

end GoldbachLiLiuDyadicMoment

open Finset MeasureTheory

namespace GoldbachLiLiuDyadicMoment

private theorem subgaussian {w : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hw : Continuous w) (hp : Function.Periodic w 1)
    (hh : ∀ t, w (t + 1/2) = -w t) (hbound : ∀ t, |w t| ≤ A) (d : ℕ) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ range d, w ((2:ℝ)^(j+1)*t))) ≤
      Real.exp ((d:ℝ)*A^2/2) := by
  let a (t : ℝ) := ∑ j ∈ range d, w ((2:ℝ)^(j+1)*t)
  let b (t : ℝ) := ∑ j ∈ range d,
    (w ((2:ℝ)^(j+1)*t) - Real.log (Real.cosh (w ((2:ℝ)^(j+1)*t))))
  have hb : (∫ t in (0:ℝ)..1, Real.exp (b t)) = 1 :=
    normalized_exponential_dyadic_sum hw hp hh d
  have hcontA : Continuous a := continuous_finsetSum _ (fun _ _ => hw.comp (continuous_const.mul continuous_id))
  have hcontB : Continuous b := by
    apply continuous_finsetSum
    intro j _
    have hf : Continuous (fun t : ℝ => w ((2:ℝ)^(j+1)*t)) :=
      hw.comp (continuous_const.mul continuous_id)
    exact hf.sub ((Real.continuous_cosh.comp hf).log fun t => (Real.cosh_pos _).ne')
  have hpoint (t : ℝ) : Real.exp (a t) ≤ Real.exp ((d:ℝ)*A^2/2)*Real.exp (b t) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have hs (y : ℝ) : Real.log (Real.cosh (w y)) ≤ A^2/2 := by
      have ht := Real.log_le_log (Real.cosh_pos (w y)) (Real.cosh_le_exp_half_sq (w y))
      rw [Real.log_exp] at ht
      have hc : (w y)^2 ≤ A^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hA] using hbound y)
      linarith
    have hc : (∑ j ∈ range d, Real.log (Real.cosh (w ((2:ℝ)^(j+1)*t)))) ≤
        (d:ℝ)*(A^2/2) := by
      calc
        _ ≤ ∑ _ ∈ range d, A^2/2 := sum_le_sum (fun j _ => hs _)
        _ = _ := by simp
    dsimp [a,b]
    rw [sum_sub_distrib]
    linarith only [hc]
  change (∫ t in (0:ℝ)..1, Real.exp (a t)) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, Real.exp ((d:ℝ)*A^2/2)*Real.exp (b t) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((Real.continuous_exp.comp hcontA).intervalIntegrable ..)
        ((continuous_const.mul (Real.continuous_exp.comp hcontB)).intervalIntegrable ..)
        (fun t _ => hpoint t)
    _ = _ := by rw [intervalIntegral.integral_const_mul,hb,mul_one]

end GoldbachLiLiuDyadicMoment

namespace GoldbachLiLiuGrid

private theorem phase_one : phase 1 = 1 := by
  norm_num [phase,Complex.exp_two_pi_mul_I]

private theorem phase_half : phase (1/2) = -1 := by
  unfold phase
  convert Complex.exp_pi_mul_I using 1
  congr 1
  push_cast
  ring

private theorem phase_periodic : Function.Periodic phase 1 := by
  intro t
  rw [phase_add,phase_one,mul_one]

private theorem phase_anti (t : ℝ) : phase (t+1/2) = -phase t := by
  rw [phase_add,phase_half,mul_neg, mul_one]

private theorem phase_unit (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  simp [Complex.norm_exp,Complex.mul_re]

private theorem coord_mgf (d : ℕ) (u : ℝ) (im : Bool) :
    (∫ t in (0:ℝ)..1, Real.exp (u * (if im then (dyadic d t).im else (dyadic d t).re))) ≤
      Real.exp ((d:ℝ)*u^2/2) := by
  let p (x : ℂ) := if im then x.im else x.re
  let g (t : ℝ) := u * p (phase t)
  have hpcont : Continuous p := by cases im <;> simp [p,Complex.continuous_re,Complex.continuous_im]
  have hg : Continuous g := continuous_const.mul (hpcont.comp (by unfold phase; fun_prop))
  have hper : Function.Periodic g 1 := fun t => congrArg (fun x => u*p x) (phase_periodic t)
  have hanti (t : ℝ) : g (t+1/2) = -g t := by
    unfold g
    rw [phase_anti]
    cases im <;> simp [p]
  have hbound (t : ℝ) : |g t| ≤ |u| := by
    dsimp [g]
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg u)
    rw [← phase_unit t]
    cases im
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  have heq (t : ℝ) : (∑ j ∈ range d, g ((2:ℝ)^(j+1)*t)) = u * p (dyadic d t) := by
    unfold dyadic
    rw [← Fin.sum_univ_eq_sum_range]
    cases im <;> simp [g,p,Finset.mul_sum,Nat.cast_pow,Complex.im_sum,Complex.re_sum]
  have h := GoldbachLiLiuDyadicMoment.subgaussian (abs_nonneg u) hg hper hanti hbound d
  simpa only [heq,sq_abs,p] using h

/-- Continuous even moments control the exceptional numerators on any alias-free translated grid. -/
theorem continuous_even_moment_le (d k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..1, ‖dyadic d t‖^(2*k)) ≤
      4*(2:ℝ)^k*((2*k).factorial:ℝ)/a^(2*k)*Real.exp ((d:ℝ)*a^2/2) := by
  let c : ℝ := ((2*k).factorial:ℝ)/a^(2*k)
  have hc : 0 ≤ c := by positivity
  have hscalar (x : ℝ) : |x|^(2*k) ≤ c*(Real.exp (a*x)+Real.exp (-a*x)) := by
    have h := Real.pow_div_factorial_le_exp (a*|x|)
      (mul_nonneg ha.le (abs_nonneg x)) (2*k)
    have hf : 0 < ((2*k).factorial:ℝ) := by positivity
    rw [mul_pow,div_le_iff₀ hf] at h
    have hh : |x|^(2*k) ≤ c * Real.exp (a*|x|) := by
      dsimp [c]
      rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ha _)]
      simpa [mul_comm] using h
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hc)
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-a*x)]
    · rw [abs_of_nonpos hx,show a*(-x)=-a*x by ring]
      linarith [Real.exp_pos (a*x)]
  have hvector (z : ℂ) : ‖z‖^(2*k) ≤
      (2:ℝ)^k*(|z.re|^(2*k)+ |z.im|^(2*k)) := by
    have hs : ‖z‖^2 = z.re^2 + z.im^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      ring
    rw [pow_mul,hs]
    rcases le_total (z.re^2) (z.im^2) with h|h
    · calc
        _ ≤ (2*z.im^2)^k := by
          gcongr
          linarith
        _ ≤ _ := by
          rw [mul_pow,← sq_abs z.im,← pow_mul]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · calc
        _ ≤ (2*z.re^2)^k := by
          gcongr
          linarith
        _ ≤ _ := by
          rw [mul_pow,← sq_abs z.re,← pow_mul]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  let f (t : ℝ) := dyadic d t
  have hf : Continuous f := by
    unfold f dyadic phase
    fun_prop
  let e (u : ℝ) (im : Bool) (t : ℝ) := Real.exp (u*(if im then (f t).im else (f t).re))
  have hce (u : ℝ) (im : Bool) : Continuous (e u im) := by
    cases im
    · exact Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp hf))
    · exact Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_im.comp hf))
  let F (t : ℝ) := (2:ℝ)^k*c*(e a false t+e (-a) false t+e a true t+e (-a) true t)
  have hF : Continuous F := continuous_const.mul
    ((((hce a false).add (hce (-a) false)).add (hce a true)).add (hce (-a) true))
  calc
    _ ≤ ∫ t in (0:ℝ)..1, F t := by
      apply intervalIntegral.integral_mono_on zero_le_one ((hf.norm.pow (2*k)).intervalIntegrable ..) (hF.intervalIntegrable ..)
      intro t _
      apply (hvector (f t)).trans
      dsimp [F,e]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ c * (Real.exp (a*(f t).re)+Real.exp (-a*(f t).re)) +
          c * (Real.exp (a*(f t).im)+Real.exp (-a*(f t).im)) :=
          (add_le_add (hscalar _) (hscalar _))
        _ = _ := by ring
    _ ≤ _ := by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul]
      change (2:ℝ)^k*c*(∫ t in (0:ℝ)..1, ((e a false+e (-a) false+e a true)+e (-a) true) t) ≤ _
      have J (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) :
          (∫ t in (0:ℝ)..1, (g+h) t) =
            (∫ t in (0:ℝ)..1, g t)+(∫ t in (0:ℝ)..1, h t) :=
        intervalIntegral.integral_add (hg.intervalIntegrable ..) (hh.intervalIntegrable ..)
      have hA := (hce a false).add (hce (-a) false)
      rw [J _ _ (hA.add (hce a true)) (hce (-a) true),
        J _ _ hA (hce a true),J _ _ (hce a false) (hce (-a) false)]
      have h1 := coord_mgf d a false
      have h2 := coord_mgf d (-a) false
      have h3 := coord_mgf d a true
      have h4 := coord_mgf d (-a) true
      simp only [neg_sq] at h2 h4
      change (∫ t in (0:ℝ)..1, e a false t) ≤ _ at h1
      change (∫ t in (0:ℝ)..1, e (-a) false t) ≤ _ at h2
      change (∫ t in (0:ℝ)..1, e a true t) ≤ _ at h3
      change (∫ t in (0:ℝ)..1, e (-a) true t) ≤ _ at h4
      calc
        _ ≤ 2^k*c*(4*Real.exp ((d:ℝ)*a^2/2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          change (∫ t in (0:ℝ)..1, e a false t) + (∫ t in (0:ℝ)..1, e (-a) false t) +
            (∫ t in (0:ℝ)..1, e a true t) + (∫ t in (0:ℝ)..1, e (-a) true t) ≤ _
          linarith only [h1,h2,h3,h4]
        _ = _ := by unfold c; ring

end GoldbachLiLiuGrid
