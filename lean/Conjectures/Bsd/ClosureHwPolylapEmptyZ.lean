import Mathlib
import Conjectures.Bsd.ClosureHwKernelfactsPatch30

/- Determination of the polynomial and Laplace inputs on
`Z` in the empty case.  The tent moment lies between
`1 / 200` and `1 / 50`.  For every `S` the scalar kernel
bound gives `|Z S d| <= 3 exp (d/2) + tentMoment *
(exp (d/2) + exp (-d/2))`, and a polynomial bound on `Z S`
would give the kernel as a polynomial plus that explicit
exponential term.  For `S` empty the kernel vanishes and
`Z` is exactly `-tentMoment * (exp (d/2) + exp (-d/2))`:
the polynomial input fails, since the exponential dominates
every polynomial, while the Laplace input holds vacuously
because for `sigma <= 1 / 2` the Laplace integrand is not
integrable on the positive half line, so its Bochner
integral is zero.  The patch mass input also holds for the
empty set, so `KernelFacts` fails there solely through the
polynomial input.  For nonempty `S` both inputs remain
genuine; uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPolylapEmptyZAux

lemma width_eq : width = 1 / 10 := rfl

lemma exp_twentieth_le_two : Real.exp (1 / 20 : ℝ) ≤ 2 := by
  by_contra h
  push Not at h
  have hpow : (Real.exp (1 / 20 : ℝ)) ^ 20 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : (2 : ℝ) ^ 20 < (Real.exp (1 / 20 : ℝ)) ^ 20 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have h2 := Real.exp_one_lt_d9
  norm_num at hlt
  linarith only [hlt, hpow, h2]

lemma integral_const_Ioc {a b c : ℝ} (hab : a ≤ b) :
    (∫ _x in Set.Ioc a b, c) = (b - a) * c := by
  rw [MeasureTheory.setIntegral_const]
  simp only [MeasureTheory.Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

lemma integral_exp_half_bounds :
    (1 / 10 : ℝ) ≤ ∫ x in Set.Ioc 0 width, Real.exp (x / 2) ∧
    (∫ x in Set.Ioc 0 width, Real.exp (x / 2)) ≤ 1 / 5 := by
  rw [width_eq]
  have hcont : Continuous fun x : ℝ => Real.exp (x / 2) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (x / 2))
      (Set.Ioc 0 (1 / 10)) :=
    hcont.integrableOn_Ioc
  constructor
  · have h := MeasureTheory.setIntegral_mono_on
      (continuous_const.integrableOn_Ioc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 (1 / 10)) MeasureTheory.volume)
      hint measurableSet_Ioc
      (fun x hx => by
        have hx0 : (0 : ℝ) ≤ x := le_of_lt hx.1
        have := Real.one_le_exp (show (0 : ℝ) ≤ x / 2 by
          linarith only [hx0])
        simpa using this)
    have hconst : (∫ _x in Set.Ioc 0 (1 / 10 : ℝ), (1 : ℝ)) =
        1 / 10 := by
      rw [integral_const_Ioc (by norm_num)]
      norm_num
    linarith only [h, hconst]
  · have h := MeasureTheory.setIntegral_mono_on hint
      (continuous_const.integrableOn_Ioc : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioc 0 (1 / 10)) MeasureTheory.volume)
      measurableSet_Ioc
      (fun x hx => by
        have hx1 : x ≤ 1 / 10 := hx.2
        have hle : Real.exp (x / 2) ≤ Real.exp (1 / 20) :=
          Real.exp_le_exp.mpr (by linarith only [hx1])
        linarith only [hle, exp_twentieth_le_two])
    have hconst : (∫ _x in Set.Ioc 0 (1 / 10 : ℝ), (2 : ℝ)) =
        1 / 5 := by
      rw [integral_const_Ioc (by norm_num)]
      norm_num
    linarith only [h, hconst]

lemma integral_exp_neg_half_bounds :
    (1 / 20 : ℝ) ≤ ∫ x in Set.Ioc 0 width, Real.exp (-x / 2) ∧
    (∫ x in Set.Ioc 0 width, Real.exp (-x / 2)) ≤ 1 / 10 := by
  rw [width_eq]
  have hcont : Continuous fun x : ℝ => Real.exp (-x / 2) :=
    Real.continuous_exp.comp
      ((continuous_id.neg).div_const 2)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x / 2))
      (Set.Ioc 0 (1 / 10)) :=
    hcont.integrableOn_Ioc
  constructor
  · have h := MeasureTheory.setIntegral_mono_on
      (continuous_const.integrableOn_Ioc : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Ioc 0 (1 / 10)) MeasureTheory.volume)
      hint measurableSet_Ioc
      (fun x hx => by
        have hx1 : x ≤ 1 / 10 := hx.2
        have hge : Real.exp (-(1 / 20) : ℝ) ≤ Real.exp (-x / 2) :=
          Real.exp_le_exp.mpr (by linarith only [hx1])
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 20) : ℝ) := by
          rw [Real.exp_neg, inv_eq_one_div,
            le_div_iff₀ (Real.exp_pos _)]
          have h := exp_twentieth_le_two
          linarith only [h]
        linarith only [hge, hhalf])
    have hconst : (∫ _x in Set.Ioc 0 (1 / 10 : ℝ), (1 / 2 : ℝ)) =
        1 / 20 := by
      rw [integral_const_Ioc (by norm_num)]
      norm_num
    linarith only [h, hconst]
  · have h := MeasureTheory.setIntegral_mono_on hint
      (continuous_const.integrableOn_Ioc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 (1 / 10)) MeasureTheory.volume)
      measurableSet_Ioc
      (fun x hx => by
        have hx0 : (0 : ℝ) ≤ x := le_of_lt hx.1
        have := Real.exp_le_one_iff.mpr
          (show -x / 2 ≤ 0 by linarith only [hx0])
        simpa using this)
    have hconst : (∫ _x in Set.Ioc 0 (1 / 10 : ℝ), (1 : ℝ)) =
        1 / 10 := by
      rw [integral_const_Ioc (by norm_num)]
      norm_num
    linarith only [h, hconst]

lemma tentMoment_bounds :
    1 / 200 ≤ tentMoment ∧ tentMoment ≤ 1 / 50 := by
  obtain ⟨h1lo, h1hi⟩ := integral_exp_half_bounds
  obtain ⟨h2lo, h2hi⟩ := integral_exp_neg_half_bounds
  unfold tentMoment
  constructor
  · calc (1 / 200 : ℝ) = (1 / 10) * (1 / 20) := by norm_num
      _ ≤ (∫ x in Set.Ioc 0 width, Real.exp (x / 2)) *
            ∫ x in Set.Ioc 0 width, Real.exp (-x / 2) :=
          mul_le_mul h1lo h2lo (by norm_num)
            (by linarith only [h1lo])
  · calc (∫ x in Set.Ioc 0 width, Real.exp (x / 2)) *
          ∫ x in Set.Ioc 0 width, Real.exp (-x / 2)
        ≤ (1 / 5) * (1 / 10) :=
          mul_le_mul h1hi h2hi (by linarith only [h2lo])
            (by norm_num)
      _ = 1 / 50 := by norm_num

lemma tentMoment_pos : 0 < tentMoment :=
  lt_of_lt_of_le (by norm_num) tentMoment_bounds.1

lemma patch_empty_empty (d : ℝ) :
    patch (∅ : Set Nat.Primes) d = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  have hmem : q.1 ∈ (∅ : Set Nat.Primes) ∧
      |d - shift q| ≤ 1 := by
    have h := hq
    unfold patch at h
    rw [Set.Finite.mem_toFinset] at h
    exact h
  exact hmem.1

lemma Z_empty (d : ℝ) :
    Z (∅ : Set Nat.Primes) d =
      -tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2)) := by
  unfold Z kernel
  rw [patch_empty_empty d]
  simp

lemma Z_abs_le (S : Set Nat.Primes) (d : ℝ) :
    |Z S d| ≤ 3 * Real.exp (d / 2) +
      tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2)) := by
  have hkernel : |kernel S (fun _ => 1) d| ≤
      3 * Real.exp (d / 2) := by
    have h := Conjectures.Bsd.ClosureHwKernelfactsPatch30.2.2.2.1
      S (fun _ => 1) 1 d (by norm_num)
      (fun q => by simp)
    simpa using h
  unfold Z
  calc |kernel S (fun _ => 1) d -
        tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))|
      ≤ |kernel S (fun _ => 1) d| +
          |tentMoment * (Real.exp (d / 2) +
            Real.exp (-d / 2))| := abs_sub _ _
    _ ≤ 3 * Real.exp (d / 2) +
          tentMoment * (Real.exp (d / 2) +
            Real.exp (-d / 2)) := by
        have htm : |tentMoment * (Real.exp (d / 2) +
              Real.exp (-d / 2))| =
            tentMoment * (Real.exp (d / 2) +
              Real.exp (-d / 2)) := by
          rw [abs_of_nonneg]
          exact mul_nonneg tentMoment_pos.le
            (by positivity)
        linarith only [hkernel, htm]

lemma exp_pow_le (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x / 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
      Real.exp (x / 2) := by
  have h := Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ x / 2 by linarith only [hx]) (n + 2)
  have hterm : (x / 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ) ≤
      ∑ i ∈ Finset.range (n + 2),
        (x / 2) ^ i / (Nat.factorial i : ℝ) := by
    apply Finset.single_le_sum
      (f := fun i => (x / 2) ^ i / (Nat.factorial i : ℝ))
    · intro i _
      positivity
    · simp
  exact le_trans hterm h

lemma not_polyBound_empty :
    ¬ polyBound (Z (∅ : Set Nat.Primes)) := by
  rintro ⟨C, n, hC, hbound⟩
  set K : ℝ := C * 2 ^ n * 2 ^ (n + 1) *
    (Nat.factorial (n + 1) : ℝ) / tentMoment with hKdef
  obtain ⟨x, hxK, hx1⟩ : ∃ x : ℝ, K < x ∧ 1 ≤ x := by
    refine ⟨max (K + 1) 1, ?_, le_max_right _ _⟩
    have h := le_max_left (K + 1) (1 : ℝ)
    linarith only [h]
  have hx0 : (0 : ℝ) ≤ x := by linarith only [hx1]
  have hZ : tentMoment * Real.exp (x / 2) ≤
      |Z (∅ : Set Nat.Primes) x| := by
    rw [Z_empty x]
    have hsum_pos : (0 : ℝ) ≤
        Real.exp (x / 2) + Real.exp (-x / 2) := by positivity
    rw [abs_mul, abs_neg, abs_of_pos tentMoment_pos,
      abs_of_nonneg hsum_pos]
    have h := mul_le_mul_of_nonneg_left
      (show Real.exp (x / 2) ≤
        Real.exp (x / 2) + Real.exp (-x / 2) by
        have := Real.exp_pos (-x / 2)
        linarith only [this]) tentMoment_pos.le
    linarith only [h]
  have hpoly := hbound x hx0
  have hexp := exp_pow_le x hx0 n
  have hfact_pos : (0 : ℝ) < Nat.factorial (n + 1) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hxn_pos : (0 : ℝ) < x ^ n := pow_pos (by linarith only [hx1]) n
  have hkey : C * (1 + x) ^ n <
      tentMoment * ((x / 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ)) := by
    have h1 : (1 + x) ^ n ≤ (2 * x) ^ n :=
      pow_le_pow_left₀ (by linarith only [hx1])
        (by linarith only [hx1]) n
    have h2 : C * (1 + x) ^ n ≤ C * 2 ^ n * x ^ n := by
      have h := mul_le_mul_of_nonneg_left h1 hC.le
      have heq : C * (2 * x) ^ n = C * 2 ^ n * x ^ n := by
        rw [mul_pow]
        ring
      linarith only [h, heq]
    have h3 : C * 2 ^ n * x ^ n <
        tentMoment * ((x / 2) ^ (n + 1) /
          (Nat.factorial (n + 1) : ℝ)) := by
      have hrhs : tentMoment * ((x / 2) ^ (n + 1) /
            (Nat.factorial (n + 1) : ℝ)) =
          x ^ n * (tentMoment * x /
            (2 ^ (n + 1) * (Nat.factorial (n + 1) : ℝ))) := by
        rw [div_pow, pow_succ, pow_succ]
        field_simp
      rw [hrhs]
      have hcoef : C * 2 ^ n <
          tentMoment * x /
            (2 ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hKx : C * 2 ^ n * 2 ^ (n + 1) *
            (Nat.factorial (n + 1) : ℝ) / tentMoment < x := hxK
        rw [div_lt_iff₀ tentMoment_pos] at hKx
        nlinarith only [hKx]
      have h := mul_lt_mul_of_pos_left hcoef hxn_pos
      have heq : C * 2 ^ n * x ^ n = x ^ n * (C * 2 ^ n) := by ring
      linarith only [h, heq]
    linarith only [h2, h3]
  have hle : tentMoment * ((x / 2) ^ (n + 1) /
        (Nat.factorial (n + 1) : ℝ)) ≤
      tentMoment * Real.exp (x / 2) :=
    mul_le_mul_of_nonneg_left hexp tentMoment_pos.le
  linarith only [hkey, hle, hZ, hpoly]

lemma lap_empty_eq_zero {σ : ℝ} (hσ : σ ≤ 1 / 2) :
    lap (Z (∅ : Set Nat.Primes)) σ = 0 := by
  unfold lap
  rw [MeasureTheory.integral_undef]
  intro hint
  set f : ℝ → ℝ := fun x =>
    Real.exp (-σ * x) * Z (∅ : Set Nat.Primes) x with hfdef
  have hf_cont : Continuous f := by
    rw [hfdef]
    apply Continuous.mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))
    have heq : Z (∅ : Set Nat.Primes) =
        fun x => -tentMoment *
          (Real.exp (x / 2) + Real.exp (-x / 2)) :=
      funext fun x => Z_empty x
    rw [heq]
    fun_prop
  have hnorm_ge : ∀ x : ℝ, 0 ≤ x → tentMoment ≤ ‖f x‖ := by
    intro x hx
    rw [hfdef]
    simp only [Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hZ : tentMoment * Real.exp (x / 2) ≤
        |Z (∅ : Set Nat.Primes) x| := by
      rw [Z_empty x]
      have hsum_pos : (0 : ℝ) ≤
          Real.exp (x / 2) + Real.exp (-x / 2) := by positivity
      rw [abs_mul, abs_neg, abs_of_pos tentMoment_pos,
        abs_of_nonneg hsum_pos]
      have h := mul_le_mul_of_nonneg_left
        (show Real.exp (x / 2) ≤
          Real.exp (x / 2) + Real.exp (-x / 2) by
          have := Real.exp_pos (-x / 2)
          linarith only [this]) tentMoment_pos.le
      linarith only [h]
    have hprod : Real.exp (-σ * x) *
          (tentMoment * Real.exp (x / 2)) =
        tentMoment * Real.exp ((1 / 2 - σ) * x) := by
      calc Real.exp (-σ * x) *
              (tentMoment * Real.exp (x / 2))
          = tentMoment * (Real.exp (-σ * x) *
              Real.exp (x / 2)) := by ring
        _ = tentMoment * Real.exp ((1 / 2 - σ) * x) := by
            rw [← Real.exp_add]
            congr 1
            congr 1
            ring
    have hexp_ge : (1 : ℝ) ≤ Real.exp ((1 / 2 - σ) * x) :=
      Real.one_le_exp (by
        have : (0 : ℝ) ≤ 1 / 2 - σ := by linarith only [hσ]
        positivity)
    have h := mul_le_mul_of_nonneg_left hZ
      (Real.exp_pos (-σ * x)).le
    nlinarith only [h, hprod, hexp_ge, tentMoment_pos]
  have hint_norm : IntegrableOn (fun x => ‖f x‖)
      (Set.Ioi 0) := hint.norm
  set J : ℝ := ∫ x in Set.Ioi 0, ‖f x‖ with hJdef
  obtain ⟨R, hR⟩ : ∃ R : ℝ, J / tentMoment < R ∧ 0 < R := by
    refine ⟨max (J / tentMoment + 1) 1, ?_, by positivity⟩
    have h := le_max_left (J / tentMoment + 1) (1 : ℝ)
    linarith only [h]
  have hIoc_le : (∫ x in Set.Ioc 0 R, ‖f x‖) ≤ J := by
    rw [hJdef]
    apply MeasureTheory.setIntegral_mono_set hint_norm
    · exact Filter.Eventually.of_forall fun x => norm_nonneg _
    · filter_upwards with x hx
      exact hx.1
  have hIoc_ge : tentMoment * R ≤ ∫ x in Set.Ioc 0 R, ‖f x‖ := by
    have h := MeasureTheory.setIntegral_mono_on
      (continuous_const.integrableOn_Ioc :
        IntegrableOn (fun _ : ℝ => tentMoment) (Set.Ioc 0 R)
          MeasureTheory.volume)
      (hf_cont.norm.integrableOn_Ioc) measurableSet_Ioc
      (fun x hx => hnorm_ge x hx.1.le)
    have hconst : (∫ _x in Set.Ioc 0 R, tentMoment) =
        tentMoment * R := by
      rw [integral_const_Ioc hR.2.le]
      ring
    linarith only [h, hconst]
  have hlt : J < tentMoment * R := by
    rw [div_lt_iff₀ tentMoment_pos] at hR
    linarith only [hR.1]
  linarith only [hIoc_le, hIoc_ge, hlt]

lemma lap_Z_empty :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |lap (Z (∅ : Set Nat.Primes)) σ| ≤ C := by
  refine ⟨1, one_pos, ?_⟩
  have hmem : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hmem] with σ hσ
  rw [lap_empty_eq_zero hσ.le]
  simp

end ClosureHwPolylapEmptyZAux

open ClosureHwPolylapEmptyZAux in
theorem Conjectures.Bsd.ClosureHwPolylapEmptyZ :
    (1 / 200 ≤ Conjectures.Bsd.SeedTests.Window.tentMoment ∧ Conjectures.Bsd.SeedTests.Window.tentMoment ≤ 1 / 50) ∧ (∀ (S : Set Nat.Primes) (d : ℝ), |Conjectures.Bsd.SeedTests.Window.Z S d| ≤ 3 * Real.exp (d / 2) + Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))) ∧ (∀ d : ℝ, Conjectures.Bsd.SeedTests.Window.Z (∅ : Set Nat.Primes) d = -Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))) ∧ ¬ Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z (∅ : Set Nat.Primes)) ∧ (∃ C : ℝ, 0 < C ∧ Filter.Eventually (fun σ : ℝ => |Conjectures.Bsd.SeedTests.Window.lap (Conjectures.Bsd.SeedTests.Window.Z (∅ : Set Nat.Primes)) σ| ≤ C) (nhdsWithin 0 (Set.Ioi 0))) ∧ (∀ σ : ℝ, σ ≤ 1 / 2 → Conjectures.Bsd.SeedTests.Window.lap (Conjectures.Bsd.SeedTests.Window.Z (∅ : Set Nat.Primes)) σ = 0) ∧ ¬ Conjectures.Bsd.SeedTests.Window.KernelFacts (∅ : Set Nat.Primes) ∧ (∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch (∅ : Set Nat.Primes) d, Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * Real.exp (d / 2)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) → ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧ ∀ d : ℝ, 0 ≤ d → |Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d| ≤ C * (1 + d) ^ n + Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))) := by
  refine ⟨tentMoment_bounds, fun S d => Z_abs_le S d,
    fun d => Z_empty d, not_polyBound_empty, lap_Z_empty,
    fun σ hσ => lap_empty_eq_zero hσ, ?_, ?_, ?_⟩
  · intro h
    exact not_polyBound_empty h.poly_Z
  · refine ⟨1, one_pos, fun d => ?_⟩
    rw [patch_empty_empty d]
    simp only [Finset.sum_empty]
    have h := Real.exp_pos (d / 2)
    positivity
  · intro S hpoly
    obtain ⟨C, n, hC, hbound⟩ := hpoly
    refine ⟨C, n, hC, fun d hd => ?_⟩
    have hZ := hbound d hd
    have heq : kernel S (fun _ => 1) d =
        Z S d + tentMoment *
          (Real.exp (d / 2) + Real.exp (-d / 2)) := by
      unfold Z
      ring
    calc |kernel S (fun _ => 1) d|
        ≤ |Z S d| + |tentMoment *
            (Real.exp (d / 2) + Real.exp (-d / 2))| := by
          rw [heq]
          exact abs_add_le _ _
      _ ≤ C * (1 + d) ^ n + tentMoment *
            (Real.exp (d / 2) + Real.exp (-d / 2)) := by
          have htm : |tentMoment * (Real.exp (d / 2) +
                Real.exp (-d / 2))| =
              tentMoment * (Real.exp (d / 2) +
                Real.exp (-d / 2)) := by
            rw [abs_of_nonneg]
            exact mul_nonneg tentMoment_pos.le (by positivity)
          linarith only [hZ, htm]
