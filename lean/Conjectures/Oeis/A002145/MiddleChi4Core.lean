import Mathlib
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Upper09
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Oeis.A002145.BinaryMod4All
import Conjectures.Oeis.A002145.PoissonZeroSum
import Conjectures.Oeis.A002145.TailPoissonBound

/- Middle range 10^12 < n <= 10^18 (n % 4 = 3) for OEIS A002145:
   smooth log-hat test function evaluated via Poisson-Fubini fraction sums
   for chi4 and riemannZeta under GRH, feeding BinaryMod4All.triple_of_pair.
   Reuses Upper02..09 (Apache-2.0) and RhSchoenfeldPsi (Apache-2.0). -/

noncomputable section
open Real Complex MeasureTheory Filter Topology Set Finset ArithmeticFunction TernaryGoldbach.Explicit
open scoped ArithmeticFunction Interval

namespace A002145Mid

open A002145Bin A002145Poisson

def Bmid : ℕ := 250022462726

/-- The unique primitive Dirichlet character modulo 4. -/
def chi4 : DirichletCharacter ℂ 4 where
  toFun x := if x.val = 1 then 1 else if x.val = 3 then -1 else 0
  map_one' := by
    have hv : (1 : ZMod 4).val = 1 := rfl
    simp [hv]
  map_mul' a b := by
    change (if (a * b).val = 1 then (1 : ℂ) else if (a * b).val = 3 then -1 else 0) =
      (if a.val = 1 then 1 else if a.val = 3 then -1 else 0) *
      (if b.val = 1 then 1 else if b.val = 3 then -1 else 0)
    rw [ZMod.val_mul]
    have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
    generalize a.val = x at ha ⊢; generalize b.val = y at hb ⊢
    interval_cases x <;> interval_cases y <;> norm_num
  map_nonunit' a ha := by
    change (if a.val = 1 then (1 : ℂ) else if a.val = 3 then -1 else 0) = 0
    have hlt := ZMod.val_lt a
    have hcases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp [h0]
    · exfalso; apply ha
      have : a = 1 := ZMod.val_injective 4 (by simp [h1, show (1 : ZMod 4).val = 1 from rfl])
      rw [this]; exact isUnit_one
    · simp [h2]
    · exfalso; apply ha
      have : a = 3 := ZMod.val_injective 4 (by simp [h3, show (3 : ZMod 4).val = 3 from rfl])
      rw [this]; decide

theorem chi4_apply_nat (n : ℕ) :
    chi4 (n : ZMod 4) = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  change (if ((n : ZMod 4).val) = 1 then (1 : ℂ) else if ((n : ZMod 4).val) = 3 then -1 else 0) = _
  rw [ZMod.val_natCast]

theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ ((3 : ℕ) : ZMod 4)) h
  have h1 : (1 : DirichletCharacter ℂ 4) ((3 : ℕ) : ZMod 4) = 1 :=
    MulChar.one_apply (by decide : IsUnit ((3 : ℕ) : ZMod 4))
  rw [h1, chi4_apply_nat] at h3
  norm_num at h3

theorem chi4_isPrimitive : chi4.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chi4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level chi4
  have hpos : 0 < chi4.conductor := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hcases : chi4.conductor = 1 ∨ chi4.conductor = 2 ∨ chi4.conductor = 4 := by
    have hle : chi4.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases chi4.conductor <;> simp_all
  have hbad : ∀ (h : chi4.conductor = 1 ∨ chi4.conductor = 2), False := by
    intro hc
    have hfac := TernaryGoldbach.changeLevel_apply_natCast hdvd chi4.primitiveCharacter 3
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at hfac
    have h3 : ((3 : ℕ) : ZMod chi4.conductor) = 1 := by
      rcases hc with h1 | h2
      · generalize chi4.conductor = d at h1 ⊢; subst h1; decide
      · generalize chi4.conductor = d at h2 ⊢; subst h2; decide
    rw [h3, map_one, chi4_apply_nat] at hfac
    norm_num at hfac
  rcases hcases with h1 | h2 | h4
  · exact (hbad (Or.inl h1)).elim
  · exact (hbad (Or.inr h2)).elim
  · exact h4

/-- Smooth log-hat weight supported on `(c * exp (-η), c * exp η)`. -/
def logHat (c η : ℝ) (t : ℝ) : ℝ := max 0 (1 - |Real.log (t / c)| / η)

/-- Entire Mellin transform of `logHat c η`: `c^s * (e^{ηs} - 2 + e^{-ηs}) / (η s^2)` with value `η` at `0`. -/
def hatMellin (c η : ℝ) (s : ℂ) : ℂ :=
  if s = 0 then (η : ℂ)
  else (c : ℂ) ^ s * ((Complex.exp ((η : ℂ) * s) - 2 + Complex.exp (-(η : ℂ) * s)) / ((η : ℂ) * s ^ 2))

theorem logHat_nonneg (c η t : ℝ) : 0 ≤ logHat c η t := le_max_left _ _

theorem logHat_le_one {c η t : ℝ} (hη : 0 < η) : logHat c η t ≤ 1 :=
  max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (Real.log (t / c))) hη.le])

theorem logHat_pos_imp {c η t : ℝ} (hc : 0 < c) (hη : 0 < η) (ht : 0 < t)
    (hp : 0 < logHat c η t) : c * Real.exp (-η) < t ∧ t < c * Real.exp η := by
  have h1 : |Real.log (t / c)| < η := by
    have : 0 < 1 - |Real.log (t / c)| / η := by
      unfold logHat at hp; rcases lt_max_iff.mp hp with h | h
      · linarith
      · exact h
    exact (div_lt_one hη).mp (by linarith)
  obtain ⟨hl, hu⟩ := abs_lt.mp h1
  constructor
  · have := Real.exp_lt_exp.mpr hl; rw [Real.exp_log (div_pos ht hc)] at this
    exact (lt_div_iff₀ hc).mp this |> fun h => by linarith
  · have := Real.exp_lt_exp.mpr hu; rw [Real.exp_log (div_pos ht hc)] at this
    exact (div_lt_iff₀ hc).mp this |> fun h => by linarith

theorem logHat_eq_zero_of_ge {c η t : ℝ} (hc : 0 < c) (hη : 0 < η) (ht : 0 < t)
    (hge : c * Real.exp η ≤ t) : logHat c η t = 0 := by
  by_contra hne
  have hp : 0 < logHat c η t := lt_of_le_of_ne (logHat_nonneg c η t) (Ne.symm hne)
  linarith [(logHat_pos_imp hc hη ht hp).2]

theorem differentiable_hatMellin {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Differentiable ℂ (hatMellin c η) := by
  intro s
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  by_cases hs : s = 0
  · subst hs
    have hlim : Tendsto (fun z : ℂ => hatMellin c η z) (𝓝[≠] 0) (𝓝 (hatMellin c η 0)) := by
      have hs1 : Tendsto (fun z : ℂ => Complex.sinh ((η : ℂ) * z / 2) / ((η : ℂ) * z / 2)) (𝓝[≠] 0) (𝓝 1) := by
        have hd : HasDerivAt Complex.sinh 1 0 := by
          simpa [Complex.cosh_zero] using Complex.hasDerivAt_sinh 0
        have hmap : Tendsto (fun z : ℂ => (η : ℂ) * z / 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hc0' : Tendsto (fun z : ℂ => (η : ℂ) * z / 2) (𝓝 (0 : ℂ)) (𝓝 ((η : ℂ) * 0 / 2)) :=
                ((continuous_const.mul continuous_id).div_const (2 : ℂ)).continuousAt.tendsto
              rw [mul_zero, zero_div] at hc0'
              exact hc0'.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun z hz => by
              simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
              exact div_ne_zero (mul_ne_zero hη0 hz) (by norm_num))
        have hcomp := hd.tendsto_slope_zero.comp hmap
        refine hcomp.congr fun z => ?_
        simp [Function.comp, slope, Complex.sinh_zero, div_eq_inv_mul]
      have heq : ∀ z : ℂ, z ≠ 0 →
          hatMellin c η z = (c : ℂ) ^ z * ((η : ℂ) * (Complex.sinh ((η : ℂ) * z / 2) / ((η : ℂ) * z / 2)) ^ 2) := by
        intro z hz
        simp only [hatMellin, hz, ↓reduceIte]
        have hnum : Complex.exp ((η : ℂ) * z) - 2 + Complex.exp (-(η : ℂ) * z) =
            4 * Complex.sinh ((η : ℂ) * z / 2) ^ 2 := by
          change _ = 4 * ((Complex.exp ((η : ℂ) * z / 2) - Complex.exp (-((η : ℂ) * z / 2))) / 2) ^ 2
          have h1 : Complex.exp ((η : ℂ) * z / 2) * Complex.exp ((η : ℂ) * z / 2) = Complex.exp ((η : ℂ) * z) := by
            rw [← Complex.exp_add]; ring_nf
          have h2 : Complex.exp (-((η : ℂ) * z / 2)) * Complex.exp (-((η : ℂ) * z / 2)) = Complex.exp (-(η : ℂ) * z) := by
            rw [← Complex.exp_add]; ring_nf
          have h3 : Complex.exp ((η : ℂ) * z / 2) * Complex.exp (-((η : ℂ) * z / 2)) = 1 := by
            rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
          rw [← h1, ← h2]; linear_combination 2 * h3
        rw [hnum]; field_simp [hη0, hz]; ring
      have hcp : Tendsto (fun z : ℂ => (c : ℂ) ^ z) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Complex.cpow_zero] using (continuousAt_const_cpow hc0 (b := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have hprod := hcp.mul ((hs1.pow 2).const_mul (η : ℂ))
      simp only [one_pow, mul_one, one_mul] at hprod
      rw [hatMellin, if_pos rfl]
      exact hprod.congr' (eventually_nhdsWithin_of_forall fun z hz => (heq z hz).symm)
    have hdiff_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (hatMellin c η) z := by
      refine eventually_nhdsWithin_of_forall fun z hz => ?_
      have hz0 : z ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hz
      have hev : hatMellin c η =ᶠ[𝓝 z] fun w =>
          (c : ℂ) ^ w * ((Complex.exp ((η : ℂ) * w) - 2 + Complex.exp (-(η : ℂ) * w)) / ((η : ℂ) * w ^ 2)) := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; simp [hatMellin, hw]
      exact DifferentiableAt.congr_of_eventuallyEq
        ((differentiableAt_id.const_cpow (Or.inl hc0)).mul
          ((((Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)) _ |>.sub_const 2).add
            (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id) _)).div
            ((differentiableAt_id.pow 2).const_mul _) (mul_ne_zero hη0 (pow_ne_zero 2 hz0)))) hev
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_ne
      (continuousAt_iff_punctured_nhds.mpr hlim)).differentiableAt
  · have hev : hatMellin c η =ᶠ[𝓝 s] fun w =>
        (c : ℂ) ^ w * ((Complex.exp ((η : ℂ) * w) - 2 + Complex.exp (-(η : ℂ) * w)) / ((η : ℂ) * w ^ 2)) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw; simp [hatMellin, hw]
    exact DifferentiableAt.congr_of_eventuallyEq
      ((differentiableAt_id.const_cpow (Or.inl hc0)).mul
        ((((Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)) _ |>.sub_const 2).add
          (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id) _)).div
          ((differentiableAt_id.pow 2).const_mul _) (mul_ne_zero hη0 (pow_ne_zero 2 hs)))) hev

theorem hatMellin_one_ge {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    η * c ≤ (hatMellin c η 1).re := by
  have h1 : hatMellin c η 1 = ((c * ((Real.exp η - 2 + Real.exp (-η)) / η) : ℝ) : ℂ) := by
    simp [hatMellin]
  rw [h1, Complex.ofReal_re]
  have hcosh : η ^ 2 ≤ Real.exp η - 2 + Real.exp (-η) := by
    have hsinh : η / 2 ≤ (Real.exp (η / 2) - Real.exp (-(η / 2))) / 2 := by
      rw [show Real.exp (η / 2) - Real.exp (-(η / 2)) = 2 * Real.sinh (η / 2) by rw [Real.sinh_eq]; ring]
      linarith [Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ η / 2)]
    have hsq : η ^ 2 ≤ (Real.exp (η / 2) - Real.exp (-(η / 2))) ^ 2 := by nlinarith
    have heq : (Real.exp (η / 2) - Real.exp (-(η / 2))) ^ 2 = Real.exp η - 2 + Real.exp (-η) := by
      have e1 : Real.exp (η / 2) * Real.exp (η / 2) = Real.exp η := by rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-(η / 2)) * Real.exp (-(η / 2)) = Real.exp (-η) := by rw [← Real.exp_add]; ring_nf
      have e3 : Real.exp (η / 2) * Real.exp (-(η / 2)) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith
    linarith
  calc η * c = c * (η ^ 2 / η) := by field_simp [hη.ne']
    _ ≤ c * ((Real.exp η - 2 + Real.exp (-η)) / η) := by gcongr

theorem norm_hatMellin_critical {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη_hi : η ≤ 0.13) (γ : ℝ) :
    ‖hatMellin c η ((1 / 2 : ℂ) + (γ : ℂ) * I)‖ ≤
      Real.sqrt c * (1.005 * (4 * (2 / η) / ((2 / η) ^ 2 + γ ^ 2))) := by
  set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have hnorm_s : ‖s‖ ^ 2 = 1 / 4 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have hpow : ‖(c : ℂ) ^ s‖ = Real.sqrt c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, show s.re = 1 / 2 by simp [s], Real.sqrt_eq_rpow]
  have hsinh_eq : Complex.exp ((η : ℂ) * s) - 2 + Complex.exp (-(η : ℂ) * s) =
      4 * Complex.sinh ((η : ℂ) * s / 2) ^ 2 := by
    change _ = 4 * ((Complex.exp ((η : ℂ) * s / 2) - Complex.exp (-((η : ℂ) * s / 2))) / 2) ^ 2
    have e1 : Complex.exp ((η : ℂ) * s / 2) * Complex.exp ((η : ℂ) * s / 2) = Complex.exp ((η : ℂ) * s) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (-((η : ℂ) * s / 2)) * Complex.exp (-((η : ℂ) * s / 2)) = Complex.exp (-(η : ℂ) * s) := by
      rw [← Complex.exp_add]; ring_nf
    have e3 : Complex.exp ((η : ℂ) * s / 2) * Complex.exp (-((η : ℂ) * s / 2)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    rw [← e1, ← e2]; linear_combination 2 * e3
  set u : ℝ := η / 4
  set v : ℝ := η * γ / 2
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu_hi : u ≤ 0.0325 := by dsimp [u]; linarith
  have hz_eq : (η : ℂ) * s / 2 = (u : ℂ) + (v : ℂ) * I := by dsimp [s, u, v]; push_cast; ring
  have hsinh_sq : ‖Complex.sinh ((u : ℂ) + (v : ℂ) * I)‖ ^ 2 = Real.sinh u ^ 2 + Real.sin v ^ 2 := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    nlinarith [Real.sin_sq_add_cos_sq v, Real.cosh_sq_sub_sinh_sq u]
  have hsu : Real.sinh u ^ 2 ≤ 1.003 * u ^ 2 := by
    have h1 : Real.sinh u ≤ 1.001 * u := by
      rw [Real.sinh_eq]
      have he1 := exp_le_pow_taylor u 0 u
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 * 7 / 4320)
        (by simp) hu0.le (by linarith) (by simp)
      have he2 : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 - u ^ 4 / 16 ≤ Real.exp (-u) := by
        have hb := Real.exp_bound (show |-u| ≤ 1 by rw [abs_neg, abs_of_pos hu0]; linarith) (n := 4) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        rw [abs_of_pos hu0] at hb
        have hlo := (abs_le.mp hb).1
        have hcube : (-u) ^ 3 = -u ^ 3 := by ring
        rw [hcube] at hlo
        have hq : u ^ 4 * (5 / 96) ≤ u ^ 4 / 16 := by nlinarith only [pow_nonneg hu0.le 4]
        linarith only [hlo, hq]
      have hrem : u ^ 3 / 6 + u ^ 4 / 19 + u ^ 5 / 240 + u ^ 6 * 7 / 8640 ≤ 0.001 * u := by
        have hu2 : u ^ 2 ≤ 0.0011 := by nlinarith only [hu0, hu_hi]
        have hu3 : u ^ 3 ≤ 0.0011 * u := by nlinarith only [hu0, hu2]
        have hu4 : u ^ 4 ≤ 0.0011 * u := by nlinarith only [hu0, hu_hi, hu3]
        have hu5 : u ^ 5 ≤ 0.0011 * u := by nlinarith only [hu0, hu_hi, hu4]
        have hu6 : u ^ 6 ≤ 0.0011 * u := by nlinarith only [hu0, hu_hi, hu5]
        have h1' : u ^ 3 / 6 ≤ 0.0011 * u / 6 := by linarith only [hu3]
        have h2' : u ^ 4 / 19 ≤ 0.0011 * u / 19 := by linarith only [hu4]
        have h3' : u ^ 5 / 240 ≤ 0.0011 * u / 240 := by linarith only [hu5]
        have h4' : u ^ 6 * 7 / 8640 ≤ 0.0011 * u * 7 / 8640 := by linarith only [hu6]
        have hcoef : (0.0011 : ℝ) * (1 / 6 + 1 / 19 + 1 / 240 + 7 / 8640) ≤ 0.001 := by norm_num
        have hc' := mul_le_mul_of_nonneg_right hcoef hu0.le
        linarith only [h1', h2', h3', h4', hc']
      have h4split : u ^ 4 / 24 / 2 + u ^ 4 / 16 / 2 ≤ u ^ 4 / 19 := by linarith only [pow_nonneg hu0.le 4]
      linarith only [he1, he2, hrem, h4split]
    have h0 : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu0.le
    have hsq := mul_self_le_mul_self h0 h1
    nlinarith only [hsq, sq_nonneg u]
  have hkey : (1 + v ^ 2) * (Real.sinh u ^ 2 + Real.sin v ^ 2) ≤ 2.01 * (u ^ 2 + v ^ 2) := by
    by_cases hv : |v| ≤ 1
    · have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
      have hsin2 : Real.sin v ^ 2 ≤ v ^ 2 := by
        have := Real.abs_sin_le_abs (x := v)
        have hmul := mul_self_le_mul_self (abs_nonneg (Real.sin v)) this
        simpa [← sq, sq_abs] using hmul
      nlinarith
    · have hv2 : 1 ≤ v ^ 2 := by push_neg at hv; nlinarith [sq_abs v]
      have hsin2 : Real.sin v ^ 2 ≤ 1 := Real.sin_sq_le_one v
      have hu2 : u ^ 2 ≤ 0.0011 := by nlinarith
      nlinarith
  have huv : u ^ 2 + v ^ 2 = (η ^ 2 / 4) * (1 / 4 + γ ^ 2) := by dsimp [u, v]; ring
  rw [hatMellin, if_neg hs0, norm_mul, hpow, norm_div, hsinh_eq, hz_eq, norm_mul, Complex.norm_ofNat,
    norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, norm_pow, hsinh_sq, hnorm_s]
  have hrhs : 4 * (2 / η) / ((2 / η) ^ 2 + γ ^ 2) = 2 * η / (1 + v ^ 2) := by
    dsimp [v]; field_simp [hη.ne']; ring
  rw [hrhs]
  have hmid : 4 * (Real.sinh u ^ 2 + Real.sin v ^ 2) / (η * (1 / 4 + γ ^ 2)) ≤ 2.01 * η / (1 + v ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hkey (show 0 ≤ 4 by norm_num)
    have : 4 * (u ^ 2 + v ^ 2) = η ^ 2 * (1 / 4 + γ ^ 2) := by linarith
    nlinarith
  calc Real.sqrt c * (4 * (Real.sinh u ^ 2 + Real.sin v ^ 2) / (η * (1 / 4 + γ ^ 2)))
      ≤ Real.sqrt c * (2.01 * η / (1 + v ^ 2)) := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
    _ = Real.sqrt c * (1.005 * (2 * η / (1 + v ^ 2))) := by ring

theorem norm_hatMellin_gen {c η σ t : ℝ} (hc : 0 < c) (hη : 0 < η) (hσ : σ ≠ 0 ∨ t ≠ 0) :
    ‖hatMellin c η ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      c ^ σ * ((Real.exp (η * σ) + 2 + Real.exp (-η * σ)) / (η * (σ ^ 2 + t ^ 2))) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := by
    intro h; rcases hσ with h1 | h2
    · exact h1 (by simpa [s] using congrArg Complex.re h)
    · exact h2 (by simpa [s] using congrArg Complex.im h)
  rw [hatMellin, if_neg hs0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc,
    show s.re = σ by simp [s], norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hη, norm_pow,
    show ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
  have h1 : ‖Complex.exp ((η : ℂ) * s)‖ = Real.exp (η * σ) := by
    rw [Complex.norm_exp]; congr 1; simp [s]
  have h2 : ‖Complex.exp (-(η : ℂ) * s)‖ = Real.exp (-η * σ) := by
    rw [Complex.norm_exp]; congr 1; simp [s]
  calc ‖Complex.exp ((η : ℂ) * s) - 2 + Complex.exp (-(η : ℂ) * s)‖
      ≤ ‖Complex.exp ((η : ℂ) * s) - 2‖ + ‖Complex.exp (-(η : ℂ) * s)‖ := norm_add_le _ _
    _ ≤ (‖Complex.exp ((η : ℂ) * s)‖ + ‖(2 : ℂ)‖) + ‖Complex.exp (-(η : ℂ) * s)‖ := by gcongr; exact norm_sub_le _ _
    _ = Real.exp (η * σ) + 2 + Real.exp (-η * σ) := by rw [h1, h2, Complex.norm_ofNat]

/-- Second-order Perron formula via DCT applied to `SchoenfeldRH.Explicit.perron_kernel`. -/
theorem perron_second_order {y : ℝ} (hy : 0 < y) :
    (1 / (2 * π) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2 =
      if 1 ≤ y then (Real.log y : ℂ) else 0 := by
  have hseq : ∀ k : ℕ,
      (1 / (2 * π) : ℂ) * ∫ t : ℝ,
        (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) /
          (((3 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) + (t : ℂ) * I + (((1 / (k + 1 : ℝ)) : ℝ) : ℂ))) =
      if 1 ≤ y then (((1 - y ^ (-(1 / (k + 1 : ℝ)))) / (1 / (k + 1 : ℝ)) : ℝ) : ℂ) else 0 := by
    intro k
    set μ : ℝ := 1 / (k + 1 : ℝ)
    have hμ0 : 0 < μ := by positivity
    have hpk := SchoenfeldRH.Explicit.perron_kernel y (3 / 2) μ hy (by norm_num) (by linarith)
    have hdiv := congrArg (fun z : ℂ => z / (μ : ℂ)) hpk
    have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
    have hpt : ∀ t : ℝ,
        (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) *
          (1 / ((3 / 2 : ℂ) + (t : ℂ) * I) - 1 / ((3 / 2 : ℂ) + (t : ℂ) * I + (μ : ℂ))) / (μ : ℂ) =
        (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) /
          (((3 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) + (t : ℂ) * I + (μ : ℂ))) := by
      intro t
      have h1 : (3 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      have h2 : (3 / 2 : ℂ) + (t : ℂ) * I + (μ : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      have hfrac : (1 / ((3 / 2 : ℂ) + (t : ℂ) * I) - 1 / ((3 / 2 : ℂ) + (t : ℂ) * I + (μ : ℂ))) / (μ : ℂ) =
          1 / (((3 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) + (t : ℂ) * I + (μ : ℂ))) := by
        have hgen : ∀ a b : ℂ, a ≠ 0 → a + b ≠ 0 → b ≠ 0 → (1 / a - 1 / (a + b)) / b = 1 / (a * (a + b)) := by
          intro a b ha hab hb; field_simp [ha, hab, hb]; ring
        exact hgen _ _ h1 h2 hμC
      rw [mul_div_assoc, hfrac, mul_one_div]
    rw [mul_div_assoc, ← integral_div] at hdiv
    push_cast at hdiv
    rw [show (∫ a : ℝ, (y : ℂ) ^ ((3 / 2 : ℂ) + (a : ℂ) * I) *
        (1 / ((3 / 2 : ℂ) + (a : ℂ) * I) - 1 / ((3 / 2 : ℂ) + (a : ℂ) * I + (μ : ℂ))) / (μ : ℂ)) =
        ∫ t : ℝ, (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) /
          (((3 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) + (t : ℂ) * I + (μ : ℂ))) from
        integral_congr_ae (ae_of_all _ hpt)] at hdiv
    rw [hdiv]
    by_cases h1y : 1 ≤ y
    · simp only [h1y, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    · simp only [h1y, ↓reduceIte, zero_div]
  have hLHS : Tendsto (fun k : ℕ =>
      (1 / (2 * π) : ℂ) * ∫ t : ℝ,
        (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) /
          (((3 / 2 : ℂ) + (t : ℂ) * I) * ((3 / 2 : ℂ) + (t : ℂ) * I + (((1 / (k + 1 : ℝ)) : ℝ) : ℂ))))
      atTop (𝓝 ((1 / (2 * π) : ℂ) * ∫ t : ℝ,
        (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2)) := by
    apply Tendsto.const_mul
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ => y ^ (3 / 2 : ℝ) / (9 / 4 + t ^ 2)) ?_ ?_ ?_ ?_
    · intro k
      exact ((Continuous.cpow continuous_const (continuous_const.add (continuous_ofReal.mul continuous_const))
        (fun _ => Or.inl (by simpa using hy))).div
        ((continuous_const.add (continuous_ofReal.mul continuous_const)).mul
          ((continuous_const.add (continuous_ofReal.mul continuous_const)).add continuous_const))
        (fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this)
          (fun h => by have := congrArg Complex.re h; simp at this; linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (Complex.normSq_nonneg ((k : ℂ) + 1))]))).aestronglyMeasurable
    · refine (integrable_inv_one_add_sq.const_mul (y ^ (3 / 2 : ℝ))).mono'
        (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => ne_of_gt (by show (0 : ℝ) < 9 / 4 + t ^ 2; positivity))).aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hy.le _) (by positivity)),
            show y ^ (3 / 2 : ℝ) * (1 + t ^ 2)⁻¹ = y ^ (3 / 2 : ℝ) / (1 + t ^ 2) by ring]
          gcongr; norm_num)
    · intro k; refine ae_of_all _ fun t => ?_
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, show ((3 / 2 : ℂ) + (t : ℂ) * I).re = 3 / 2 by simp, norm_mul]
      refine div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (by positivity) ?_
      have h1 : 9 / 4 + t ^ 2 = ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h2 : ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(3 / 2 : ℂ) + (t : ℂ) * I + (((1 / (k + 1 : ℝ)) : ℝ) : ℂ)‖ := by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, Complex.mul_im]
        have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        nlinarith
      rw [h1, sq]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    · refine ae_of_all _ fun t => ?_
      have ht : Tendsto (fun k : ℕ => (((1 / (k + 1 : ℝ)) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun k => by rfl
      have hne : (3 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      have htend := (tendsto_const_nhds (x := (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I))).div
        (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (3 / 2 : ℂ) + (t : ℂ) * I)).add ht))
        (by rw [add_zero]; exact mul_ne_zero hne hne)
      rw [add_zero, ← sq] at htend
      exact htend.congr fun _ => rfl
  have hRHS : Tendsto (fun k : ℕ =>
      if 1 ≤ y then (((1 - y ^ (-(1 / (k + 1 : ℝ)))) / (1 / (k + 1 : ℝ)) : ℝ) : ℂ) else 0)
      atTop (𝓝 (if 1 ≤ y then (Real.log y : ℂ) else 0)) := by
    split_ifs with h1
    · have hd : HasDerivAt (fun u : ℝ => -y ^ (-u)) (Real.log y) 0 := by
        have h := ((Real.hasStrictDerivAt_const_rpow hy (-0 : ℝ)).hasDerivAt).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        have h' : HasDerivAt (fun u : ℝ => -y ^ (-u)) (-((y ^ (-0 : ℝ) * Real.log y) * (-1))) 0 := h.neg
        simpa [Real.rpow_zero] using h'
      have hseq0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun k => by
            simp only [mem_compl_iff, mem_singleton_iff]; positivity)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hd.tendsto_slope_zero.comp hseq0).congr fun k => by
          simp only [Function.comp, slope_def_field, Real.rpow_zero, neg_zero, sub_zero, div_eq_inv_mul]; ring)
    · exact tendsto_const_nhds
  exact tendsto_nhds_unique (hLHS.congr fun k => hseq k) hRHS

/-- Exact Fejér/Perron inversion of `hatMellin` on the line `Re s = 3/2`. -/
theorem hatMellin_inversion {c η x : ℝ} (hc : 0 < c) (hη : 0 < η) (hx : 0 < x) :
    (1 / (2 * π) : ℂ) * ∫ t : ℝ,
      hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) =
    (logHat c η x : ℂ) := by
  have hint (y : ℝ) (hy : 0 < y) :
      Integrable (fun t : ℝ => (y : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul (y ^ (3 / 2 : ℝ))).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((Continuous.cpow continuous_const (continuous_const.add (continuous_ofReal.mul continuous_const))
        (fun _ => Or.inl (by simpa using hy))).div
        ((continuous_const.add (continuous_ofReal.mul continuous_const)).pow 2)
        (fun t => pow_ne_zero 2 (fun h => by have := congrArg Complex.re h; simp at this))).aestronglyMeasurable
    · rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, show ((3 / 2 : ℂ) + (t : ℂ) * I).re = 3 / 2 by simp,
        norm_pow, show ‖(3 / 2 : ℂ) + (t : ℂ) * I‖ ^ 2 = 9 / 4 + t ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring,
        show y ^ (3 / 2 : ℝ) * (1 + t ^ 2)⁻¹ = y ^ (3 / 2 : ℝ) / (1 + t ^ 2) by ring]
      gcongr; norm_num
  have hpt : ∀ t : ℝ,
      hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) =
      (1 / (η : ℂ)) * (
        ((c * Real.exp η / x : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2 -
        2 * (((c / x : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2) +
        ((c * Real.exp (-η) / x : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2) := by
    intro t
    set s : ℂ := (3 / 2 : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
    have hpow_mul : ∀ (a : ℝ), 0 < a → ((c * a / x : ℝ) : ℂ) ^ s = (c : ℂ) ^ s * (a : ℂ) ^ s * (x : ℂ) ^ (-s) := by
      intro a ha
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : c * a / x ≠ 0)),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
        Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [← Complex.ofReal_log (by positivity : 0 ≤ c * a / x), ← Complex.ofReal_log hc.le,
        ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hx.le,
        Real.log_div (by positivity) hx.ne', Real.log_mul hc.ne' ha.ne']
      push_cast; ring
    have he1 : ((Real.exp η : ℝ) : ℂ) ^ s = Complex.exp ((η : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos η).ne'),
        ← Complex.ofReal_log (Real.exp_pos η).le, Real.log_exp]
    have he2 : ((Real.exp (-η) : ℝ) : ℂ) ^ s = Complex.exp (-(η : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos (-η)).ne'),
        ← Complex.ofReal_log (Real.exp_pos (-η)).le, Real.log_exp]; push_cast; ring
    have h1 := hpow_mul (Real.exp η) (Real.exp_pos η)
    have h2 : ((c / x : ℝ) : ℂ) ^ s = (c : ℂ) ^ s * (x : ℂ) ^ (-s) := by simpa using hpow_mul 1 zero_lt_one
    have h3 := hpow_mul (Real.exp (-η)) (Real.exp_pos (-η))
    rw [he1] at h1; rw [he2] at h3
    rw [hatMellin, if_neg hs0, h1, h2, h3]; ring
  set f1 : ℝ → ℂ := fun t => ((c * Real.exp η / x : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2
  set f2 : ℝ → ℂ := fun t => ((c / x : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2
  set f3 : ℝ → ℂ := fun t => ((c * Real.exp (-η) / x : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * I) / ((3 / 2 : ℂ) + (t : ℂ) * I) ^ 2
  have hf1 : Integrable f1 := hint (c * Real.exp η / x) (by positivity)
  have hf2 : Integrable f2 := hint (c / x) (by positivity)
  have hf3 : Integrable f3 := hint (c * Real.exp (-η) / x) (by positivity)
  have hint_eq : ∫ t : ℝ, hatMellin c η ((3 / 2 : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ (-((3 / 2 : ℂ) + (t : ℂ) * I)) =
      (1 / (η : ℂ)) * ((∫ t, f1 t) - 2 * (∫ t, f2 t) + (∫ t, f3 t)) := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
    congr 1
    have hadd := integral_add (f := fun t : ℝ => f1 t - 2 * f2 t) (g := f3) (hf1.sub (hf2.const_mul 2)) hf3
    have hsub := integral_sub (f := f1) (g := fun t : ℝ => 2 * f2 t) hf1 (hf2.const_mul 2)
    change ∫ t : ℝ, (f1 t - 2 * f2 t) + f3 t = _
    rw [hadd, hsub, integral_const_mul]
  rw [hint_eq]
  have hp1 := perron_second_order (y := c * Real.exp η / x) (by positivity)
  have hp2 := perron_second_order (y := c / x) (by positivity)
  have hp3 := perron_second_order (y := c * Real.exp (-η) / x) (by positivity)
  rw [show (1 / (2 * π) : ℂ) * ((1 / (η : ℂ)) * ((∫ t, f1 t) - 2 * (∫ t, f2 t) + (∫ t, f3 t))) =
      (1 / (η : ℂ)) * (((1 / (2 * π) : ℂ) * ∫ t, f1 t) - 2 * ((1 / (2 * π) : ℂ) * ∫ t, f2 t) +
        ((1 / (2 * π) : ℂ) * ∫ t, f3 t)) by ring, hp1, hp2, hp3]
  set u : ℝ := Real.log (x / c)
  have hl1 : Real.log (c * Real.exp η / x) = η - u := by
    dsimp [u]; rw [Real.log_div (by positivity) hx.ne', Real.log_mul hc.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div hx.ne' hc.ne']; ring
  have hl2 : Real.log (c / x) = -u := by
    dsimp [u]; rw [Real.log_div hc.ne' hx.ne', Real.log_div hx.ne' hc.ne']; ring
  have hl3 : Real.log (c * Real.exp (-η) / x) = -η - u := by
    dsimp [u]; rw [Real.log_div (by positivity) hx.ne', Real.log_mul hc.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div hx.ne' hc.ne']; ring
  have hc1 : 1 ≤ c * Real.exp η / x ↔ u ≤ η := by
    rw [one_le_div hx]; constructor
    · intro h; have := Real.log_le_log hx h; rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      dsimp [u]; rw [Real.log_div hx.ne' hc.ne']; linarith
    · intro h; have : Real.log x ≤ Real.log c + η := by dsimp [u] at h; rw [Real.log_div hx.ne' hc.ne'] at h; linarith
      calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ ≤ Real.exp (Real.log c + η) := Real.exp_le_exp.mpr this
        _ = c * Real.exp η := by rw [Real.exp_add, Real.exp_log hc]
  have hc2 : 1 ≤ c / x ↔ u ≤ 0 := by
    rw [one_le_div hx]; constructor
    · intro h; dsimp [u]; rw [Real.log_div hx.ne' hc.ne']; linarith [Real.log_le_log hx h]
    · intro h; dsimp [u] at h; rw [Real.log_div hx.ne' hc.ne'] at h
      exact (Real.log_le_log_iff hx hc).mp (by linarith)
  have hc3 : 1 ≤ c * Real.exp (-η) / x ↔ u ≤ -η := by
    rw [one_le_div hx]; constructor
    · intro h; have := Real.log_le_log hx h; rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      dsimp [u]; rw [Real.log_div hx.ne' hc.ne']; linarith
    · intro h; have : Real.log x ≤ Real.log c + (-η) := by dsimp [u] at h; rw [Real.log_div hx.ne' hc.ne'] at h; linarith
      calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
        _ ≤ Real.exp (Real.log c + (-η)) := Real.exp_le_exp.mpr this
        _ = c * Real.exp (-η) := by rw [Real.exp_add, Real.exp_log hc]
  rw [hl1, hl2, hl3]
  have hreal : (if u ≤ η then η - u else 0) - 2 * (if u ≤ 0 then -u else 0) + (if u ≤ -η then -η - u else 0) =
      η * max 0 (1 - |u| / η) := by
    by_cases h1 : u ≤ -η
    · have h2 : u ≤ 0 := by linarith
      have h3 : u ≤ η := by linarith
      simp only [h1, h2, h3, ↓reduceIte, abs_of_nonpos h2]
      rw [max_eq_left (by rw [sub_nonpos, le_div_iff₀ hη]; linarith)]; ring
    by_cases h2 : u ≤ 0
    · have h3 : u ≤ η := by linarith
      simp only [h1, h2, h3, ↓reduceIte, abs_of_nonpos h2]
      rw [max_eq_right (by rw [sub_nonneg, div_le_one hη]; linarith)]; field_simp [hη.ne']; ring
    by_cases h3 : u ≤ η
    · have h0 : 0 ≤ u := le_of_not_ge h2
      simp only [h1, h2, h3, ↓reduceIte, abs_of_nonneg h0]
      rw [max_eq_right (by rw [sub_nonneg, div_le_one hη]; linarith)]; field_simp [hη.ne']; ring
    · have h0 : 0 ≤ u := by linarith
      simp only [h1, h2, h3, ↓reduceIte, abs_of_nonneg h0]
      rw [max_eq_left (by rw [sub_nonpos, le_div_iff₀ hη]; linarith)]; ring
  simp only [hc1, hc2, hc3, logHat]
  have hcast : ((if u ≤ η then ((η - u : ℝ) : ℂ) else 0) - 2 * (if u ≤ 0 then ((-u : ℝ) : ℂ) else 0) +
      (if u ≤ -η then ((-η - u : ℝ) : ℂ) else 0)) =
      (((if u ≤ η then η - u else 0) - 2 * (if u ≤ 0 then -u else 0) + (if u ≤ -η then -η - u else 0) : ℝ) : ℂ) := by
    split_ifs <;> push_cast <;> ring
  rw [hcast, hreal]; push_cast
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  field_simp [hηC]; rfl

/-- Polynomial bound on `log ((BP 4 y + 1) / 0.355)` for the left vertical line `Re s = -1/2`. -/
theorem log_BP4_le_sqrt (y : ℝ) :
    Real.log ((BP 4 y + 1) / 0.355) ≤ 65 + 11 * Real.sqrt |y| := by
  have h1 : (BP 4 y + 1) / 0.355 ≤ (5e10 : ℝ) * (|y| + 22) ^ 11 := by
    have hbp1 := one_le_BP (N := 4) y
    have hbp_le : BP 4 y ≤ 1400 * (4 : ℝ) ^ 9 * 5 * (1.25 : ℝ) ^ 10 * (|y| + 22) ^ 11 := by
      unfold BP; push_cast
      have h10 : (1.25 * (|y| + 11)) ^ (10 : ℝ) ≤ (1.25 : ℝ) ^ 10 * (|y| + 22) ^ 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
        gcongr; linarith
      calc 1400 * (4 : ℝ) ^ 9 * (4 + 1) * (|y| + 22) * (1.25 * (|y| + 11)) ^ (10 : ℝ)
          ≤ 1400 * (4 : ℝ) ^ 9 * (4 + 1) * (|y| + 22) * ((1.25 : ℝ) ^ 10 * (|y| + 22) ^ 10) := by gcongr
        _ = 1400 * (4 : ℝ) ^ 9 * 5 * (1.25 : ℝ) ^ 10 * (|y| + 22) ^ 11 := by ring
    have h1_le : (1 : ℝ) ≤ (|y| + 22) ^ 11 := one_le_pow₀ (by linarith [abs_nonneg y])
    rw [div_le_iff₀ (by norm_num)]
    have hc : (1400 * (4 : ℝ) ^ 9 * 5 * (1.25 : ℝ) ^ 10 + 1 : ℝ) ≤ 5e10 * 0.355 := by norm_num
    nlinarith
  have hlog : Real.log ((BP 4 y + 1) / 0.355) ≤ Real.log 5e10 + 11 * Real.log (|y| + 22) := by
    calc _ ≤ Real.log ((5e10 : ℝ) * (|y| + 22) ^ 11) :=
          Real.log_le_log (div_pos (by linarith [one_le_BP (N := 4) y]) (by norm_num)) h1
      _ = Real.log 5e10 + 11 * Real.log (|y| + 22) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h5e10 : Real.log (5e10 : ℝ) ≤ 25 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact exp_ge_pow_taylor 25 25 0 5e10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hly : Real.log (|y| + 22) ≤ 3.5 + Real.sqrt |y| := by
    have h1' : Real.log (|y| + 22) = 2 * Real.log (Real.sqrt (|y| + 22)) := by
      have hp := Real.log_pow (Real.sqrt (|y| + 22)) 2
      rw [Real.sq_sqrt (by positivity)] at hp; push_cast at hp; exact hp
    have h2' : Real.log (Real.sqrt (|y| + 22) / 5) ≤ Real.sqrt (|y| + 22) / 5 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h2'
    have hsq : Real.sqrt (|y| + 22) ≤ Real.sqrt |y| + 5 :=
      (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [Real.sq_sqrt (abs_nonneg y), Real.sqrt_nonneg |y|])
    have hl5 : Real.log 5 ≤ 1.61 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact exp_ge_pow_taylor 1.61 1 0.61 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hdiv5 : 2 * (Real.sqrt (|y| + 22) / 5 - 1) = 0.4 * Real.sqrt (|y| + 22) - 2 := by ring
    linarith [Real.sqrt_nonneg |y|]
  linarith

theorem integrable_sqrt_abs_div :
    Integrable (fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2)) ∧
    ∫ y : ℝ, Real.sqrt |y| / (1 / 4 + y ^ 2) ≤ 12 := by
  have hpos_int : IntegrableOn (fun y : ℝ => Real.sqrt y / (1 / 4 + y ^ 2)) (Ioi 0) := by
    have h1 : IntegrableOn (fun _ : ℝ => (4 : ℝ)) (Set.Ioc 0 1) := integrableOn_const (by simp)
    have h2 : IntegrableOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num)
    have ha : IntegrableOn (fun y : ℝ => Real.sqrt y / (1 / 4 + y ^ 2)) (Set.Ioc 0 1) :=
      h1.mono' (Real.continuous_sqrt.div (continuous_const.add (continuous_pow 2)) (fun y => ne_of_gt (by dsimp; linarith [sq_nonneg y]))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith [sq_nonneg y])), div_le_iff₀ (by linarith [sq_nonneg y])]
          have : Real.sqrt y ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [hy.2])
          nlinarith [sq_nonneg y])
    have hb : IntegrableOn (fun y : ℝ => Real.sqrt y / (1 / 4 + y ^ 2)) (Ioi 1) :=
      h2.mono' (Real.continuous_sqrt.div (continuous_const.add (continuous_pow 2)) (fun y => ne_of_gt (by dsimp; linarith [sq_nonneg y]))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
          have hy0 : 0 < y := lt_trans zero_lt_one hy
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by linarith [sq_nonneg y]))]
          calc Real.sqrt y / (1 / 4 + y ^ 2) ≤ Real.sqrt y / y ^ 2 :=
                div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
            _ = y ^ (-(3 / 2 : ℝ)) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]; norm_num)
    rw [show Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact ha.union hb
  have hval_pos : ∫ y in Ioi (0 : ℝ), Real.sqrt y / (1 / 4 + y ^ 2) ≤ 6 := by
    have ha_int : IntegrableOn (fun y : ℝ => Real.sqrt y / (1 / 4 + y ^ 2)) (Set.Ioc 0 1) :=
      hpos_int.mono_set Ioc_subset_Ioi_self
    have hb_int : IntegrableOn (fun y : ℝ => Real.sqrt y / (1 / 4 + y ^ 2)) (Ioi 1) :=
      hpos_int.mono_set (Ioi_subset_Ioi zero_le_one)
    rw [show Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi ha_int hb_int]
    have hA : ∫ y in Set.Ioc (0 : ℝ) 1, Real.sqrt y / (1 / 4 + y ^ 2) ≤ 4 := by
      calc _ ≤ ∫ _y in Set.Ioc (0 : ℝ) 1, (4 : ℝ) :=
            setIntegral_mono_on ha_int (integrableOn_const (by simp)) measurableSet_Ioc fun y hy => by
              rw [div_le_iff₀ (by positivity)]
              have : Real.sqrt y ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [hy.2])
              nlinarith [sq_nonneg y]
        _ = 4 := by simp
    have hB : ∫ y in Ioi (1 : ℝ), Real.sqrt y / (1 / 4 + y ^ 2) ≤ 2 := by
      calc _ ≤ ∫ y in Ioi (1 : ℝ), y ^ (-(3 / 2 : ℝ)) :=
            setIntegral_mono_on hb_int (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)) measurableSet_Ioi
              fun y hy => by
                have hy0 : 0 < y := lt_trans zero_lt_one hy
                calc Real.sqrt y / (1 / 4 + y ^ 2) ≤ Real.sqrt y / y ^ 2 :=
                      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
                  _ = y ^ (-(3 / 2 : ℝ)) := by
                      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy0]; norm_num
        _ = 2 := by rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by norm_num)]; norm_num
    linarith
  have hneg_int : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2)) (Set.Iic 0) := by
    have h1 : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2)) (Ioi 0) :=
      hpos_int.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
    have h2 : IntegrableOn (fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2)) (Set.Iio 0) := by
      have hc := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2)) (s := Ioi 0) (MeasurableEquiv.neg ℝ).measurableEmbedding
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Set.Iio 0 := by ext y; simp
      have hc' : IntegrableOn (fun y : ℝ => Real.sqrt |-y| / (1 / 4 + (-y) ^ 2)) (Set.Iio 0) := by
        rw [← hpre]; exact hc.mpr h1
      exact hc'.congr_fun (fun y _ => by simp [abs_neg]) measurableSet_Iio
    exact h2.congr_set_ae Iio_ae_eq_Iic.symm
  have hfull : Integrable (fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2)) := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Set.Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
    exact hneg_int.union (hpos_int.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi)
  refine ⟨hfull, ?_⟩
  rw [← setIntegral_univ, show (univ : Set ℝ) = Set.Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hneg_int
      (hpos_int.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi)]
  have hIoi : ∫ y in Ioi (0 : ℝ), Real.sqrt |y| / (1 / 4 + y ^ 2) =
      ∫ y in Ioi (0 : ℝ), Real.sqrt y / (1 / 4 + y ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [abs_of_pos hy]
  have hIic : ∫ y in Set.Iic (0 : ℝ), Real.sqrt |y| / (1 / 4 + y ^ 2) =
      ∫ y in Ioi (0 : ℝ), Real.sqrt y / (1 / 4 + y ^ 2) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun y : ℝ => Real.sqrt |y| / (1 / 4 + y ^ 2))
    rw [neg_zero] at hcomp
    rw [← hcomp]
    exact (setIntegral_congr_fun measurableSet_Ioi fun y _ => by simp [abs_neg]).trans hIoi
  rw [hIoi, hIic]; linarith

theorem norm_left_integral_logHat {f : ℂ → ℂ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hη_hi : η ≤ 0.13)
    (hld : ∀ y : ℝ, ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      (2 / Real.log 2 + 4.8) * (65 + 11 * Real.sqrt |y|)) :
    ‖(1 / (2 * π) : ℂ) * ∫ y : ℝ,
      logDeriv f (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
    3000 / (η * Real.sqrt c) := by
  have h1_int : Integrable (fun y : ℝ => (1 : ℝ) / (1 / 4 + y ^ 2)) :=
    ((integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 4).congr
      (ae_of_all _ fun y => by field_simp; ring)
  obtain ⟨h2_int, h2_le⟩ := integrable_sqrt_abs_div
  have hint_fn : Integrable (fun y : ℝ => (65 + 11 * Real.sqrt |y|) / (1 / 4 + y ^ 2)) :=
    ((h1_int.const_mul 65).add (h2_int.const_mul 11)).congr (ae_of_all _ fun y => by
      change 65 * (1 / (1 / 4 + y ^ 2)) + 11 * (Real.sqrt |y| / (1 / 4 + y ^ 2)) = _; ring)
  have hbound_int : ∫ y : ℝ, (65 + 11 * Real.sqrt |y|) / (1 / 4 + y ^ 2) ≤ 550 := by
    have h1_eq : ∫ y : ℝ, (1 : ℝ) / (1 / 4 + y ^ 2) = 2 * π := by
      have heq : (fun y : ℝ => (1 : ℝ) / (1 / 4 + y ^ 2)) = fun y => 4 * (1 / (1 + (2 * y) ^ 2)) := by
        ext y; field_simp; ring
      rw [heq, integral_const_mul, Measure.integral_comp_mul_left (fun u => 1 / (1 + u ^ 2)) (2 : ℝ),
        show (fun u : ℝ => 1 / (1 + u ^ 2)) = fun u => (1 + u ^ 2)⁻¹ from funext fun _ => one_div _,
        integral_univ_inv_one_add_sq]
      simp only [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]; ring
    have heq : (fun y : ℝ => (65 + 11 * Real.sqrt |y|) / (1 / 4 + y ^ 2)) =
        fun y => 65 * ((1 : ℝ) / (1 / 4 + y ^ 2)) + 11 * (Real.sqrt |y| / (1 / 4 + y ^ 2)) := by
      ext y; ring
    rw [heq, integral_add (h1_int.const_mul 65) (h2_int.const_mul 11),
      integral_const_mul, integral_const_mul, h1_eq]
    linarith [Real.pi_lt_d6]
  have hpt : ∀ y : ℝ,
      ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ((2 / Real.log 2 + 4.8) * 4.07 / (η * Real.sqrt c)) * ((65 + 11 * Real.sqrt |y|) / (1 / 4 + y ^ 2)) := by
    intro y; rw [norm_mul]
    have hm := norm_hatMellin_gen hc hη (σ := -1 / 2) (t := y) (Or.inl (by norm_num))
    have hc_pow : c ^ (-1 / 2 : ℝ) = (Real.sqrt c)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hc.le, Real.sqrt_eq_rpow]
    have he_bd : Real.exp (η * (-1 / 2)) + 2 + Real.exp (-η * (-1 / 2)) ≤ 4.07 := by
      have h1 := exp_le_pow_taylor (η / 2) 0 (η / 2) (1 + 0.065 + 0.005) (by simp) (by linarith) (by linarith)
        (by simp; nlinarith [pow_nonneg hη.le 2, pow_nonneg hη.le 3, pow_nonneg hη.le 4, pow_nonneg hη.le 5])
      have h2 : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [show η * (-1 / 2) = -(η / 2) by ring, show -η * (-1 / 2) = η / 2 by ring]; linarith only [h1, h2]
    rw [hc_pow, show (-1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hm
    have hm' : ‖hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.sqrt c)⁻¹ * (4.07 / (η * (1 / 4 + y ^ 2))) :=
      hm.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he_bd (by positivity)) (by positivity))
    calc _ ≤ ((2 / Real.log 2 + 4.8) * (65 + 11 * Real.sqrt |y|)) *
            ((Real.sqrt c)⁻¹ * (4.07 / (η * (1 / 4 + y ^ 2)))) :=
          mul_le_mul (hld y) hm' (norm_nonneg _)
            (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
      _ = _ := by
          have hl2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
          have hsc := (Real.sqrt_pos.mpr hc).ne'
          field_simp [hl2, hsc, hη.ne']
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hni := norm_integral_le_of_norm_le (hint_fn.const_mul _) (Eventually.of_forall hpt)
  rw [integral_const_mul] at hni
  have hc_ld : 2 / Real.log 2 + 4.8 ≤ 7.7 := by
    have : 2 / Real.log 2 ≤ 2.9 := by rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9]
    linarith
  calc 1 / (2 * π) * ‖∫ y : ℝ, logDeriv f (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * hatMellin c η (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ 1 / (2 * π) * (((2 / Real.log 2 + 4.8) * 4.07 / (η * Real.sqrt c)) * 550) := by
        gcongr; exact hni.trans (mul_le_mul_of_nonneg_left hbound_int (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity))
    _ = ((2 / Real.log 2 + 4.8) * 4.07 * 550 / (2 * π)) / (η * Real.sqrt c) := by ring
    _ ≤ 3000 / (η * Real.sqrt c) := by gcongr; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_d6]

/-- Unified polynomial-growth left-line bound from `BP 4`. -/
theorem norm_logDeriv_left_of_BP {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hge : ∀ y : ℝ, 0.355 ≤ ‖f (2 + y * I)‖)
    (hbd : ∀ y : ℝ, ∀ w ∈ Metric.closedBall (2 + y * I) 10, ‖f w‖ ≤ BP 4 y)
    (hstrip : ∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0) (y : ℝ) :
    ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      (2 / Real.log 2 + 4.8) * (65 + 11 * Real.sqrt |y|) := by
  set z : ℂ := ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hc0 : f (2 + y * I) ≠ 0 := fun h => by have := hge y; rw [h, norm_zero] at this; norm_num at this
  have hB1 := one_le_BP (N := 4) y
  have hzc : z ∈ Metric.closedBall (2 + y * I) (10 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [show z - (2 + y * I) = ((-5 / 2 : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfz : f z ≠ 0 := hstrip z (by simp [z]; norm_num) (by simp [z]; norm_num)
  have hbd' : ∀ w ∈ Metric.closedBall (2 + y * I) 10, ‖f w‖ ≤ BP 4 y + 1 := fun w hw => (hbd y w hw).trans (by linarith)
  have hlt : ‖f (2 + y * I)‖ < BP 4 y + 1 := by
    have hle := hbd y (2 + y * I) (Metric.mem_closedBall_self (by norm_num))
    linarith
  have hlan := landau hf hc0 (by norm_num : (0 : ℝ) < 10) hbd' hlt hzc hfz
  have hcnt : ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (2 + y * I) |(5 : ℝ)|) u : ℤ) : ℝ) ≤
      Real.log ((BP 4 y + 1) / 0.355) / Real.log 2 := by
    have hfa : AnalyticOnNhd ℂ f (Metric.closedBall (2 + y * I) |(10 : ℝ)|) := fun w _ => hf.analyticAt w
    have h := hfa.sum_divisor_le (r := 5) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
      (fun w hw => hbd' w (Metric.sphere_subset_closedBall (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hw)))
    refine h.trans ?_
    rw [show (10 : ℝ) / 5 = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc0))
        (div_le_div_of_nonneg_left (by linarith) (by norm_num) (hge y)))
      (Real.log_nonneg (by norm_num))
  have hsum : ‖∑ u ∈ zerosIn f (2 + y * I) 10 (10 / 2), ((divB f (2 + y * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      Real.log ((BP 4 y + 1) / 0.355) / Real.log 2 / (1 / 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ u ∈ zerosIn f (2 + y * I) 10 (10 / 2),
        ‖((divB f (2 + y * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
        ((divB f (2 + y * I) 10 u).toNat : ℝ) / (1 / 2) := by
      intro u hu
      have hfu := eq_zero_of_mem_zerosIn hf hu
      have hre : u.re ≤ -1 ∨ 0 ≤ u.re := by
        by_contra hc; push_neg at hc; exact hstrip u hc.1 hc.2 hfu
      have hdist : 1 / 2 ≤ ‖z - u‖ := by
        have := Complex.abs_re_le_norm (z - u)
        rw [Complex.sub_re, show z.re = -1 / 2 by simp [z] ] at this
        rcases hre with h | h
        · rw [abs_of_nonneg (by linarith)] at this; linarith
        · rw [abs_of_nonpos (by linarith)] at this; linarith
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
    calc _ ≤ ∑ u ∈ zerosIn f (2 + y * I) 10 (10 / 2), ((divB f (2 + y * I) 10 u).toNat : ℝ) / (1 / 2) :=
          Finset.sum_le_sum hterm
      _ = ((∑ u ∈ zerosIn f (2 + y * I) 10 (10 / 2), (divB f (2 + y * I) 10 u).toNat : ℕ) : ℝ) / (1 / 2) := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ _ := div_le_div_of_nonneg_right
          ((sum_zerosIn_le hf (R := 10) (r := 10 / 2) (by norm_num) (by norm_num)).trans
            (by rw [show (10 / 2 : ℝ) = 5 by norm_num]; exact hcnt)) (by norm_num)
  have hlog : Real.log ((BP 4 y + 1) / ‖f (2 + y * I)‖) ≤ Real.log ((BP 4 y + 1) / 0.355) :=
    Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc0))
      (div_le_div_of_nonneg_left (by linarith) (by norm_num) (hge y))
  have htri : ‖logDeriv f z‖ ≤ 48 * Real.log ((BP 4 y + 1) / ‖f (2 + y * I)‖) / 10 +
      ‖∑ u ∈ zerosIn f (2 + y * I) 10 (10 / 2), ((divB f (2 + y * I) 10 u).toNat : ℂ) / (z - u)‖ := by
    have := norm_add_le (logDeriv f z - ∑ u ∈ zerosIn f (2 + y * I) 10 (10 / 2), ((divB f (2 + y * I) 10 u).toNat : ℂ) / (z - u))
      (∑ u ∈ zerosIn f (2 + y * I) 10 (10 / 2), ((divB f (2 + y * I) 10 u).toNat : ℂ) / (z - u))
    rw [sub_add_cancel] at this; linarith
  have hBP := log_BP4_le_sqrt y
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ‖logDeriv f z‖ ≤ (2 / Real.log 2 + 4.8) * Real.log ((BP 4 y + 1) / 0.355) := by
        have : Real.log ((BP 4 y + 1) / 0.355) / Real.log 2 / (1 / 2) = 2 / Real.log 2 * Real.log ((BP 4 y + 1) / 0.355) := by ring
        linarith
    _ ≤ (2 / Real.log 2 + 4.8) * (65 + 11 * Real.sqrt |y|) :=
        mul_le_mul_of_nonneg_left hBP (by positivity)

/-- Polynomial-growth good height theorem giving `‖logDeriv f (σ ± i T)‖ = O((log(k+2))^2)`. -/
theorem good_height_of_BP {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hge : ∀ y : ℝ, 0.355 ≤ ‖f (2 + y * I)‖)
    (hbd : ∀ y : ℝ, ∀ w ∈ Metric.closedBall (2 + y * I) 10, ‖f w‖ ≤ BP 4 y)
    (hstrip : ∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0)
    (hright : ∀ s : ℂ, 1 < s.re → f s ≠ 0) (k : ℕ) :
    ∃ T ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      NoZerosOnSides f (zT T) (wT T) ∧
      ∀ σ ∈ [[(-1 / 2 : ℝ), 3 / 2]],
        ‖logDeriv f ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
            ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) ∧
        ‖logDeriv f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
          (65 + 11 * Real.sqrt ((k : ℝ) + 2)) *
            ((2 * (2 * (65 + 11 * Real.sqrt ((k : ℝ) + 2)) / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) := by
  set k1 : ℝ := (k : ℝ) + 1
  set k' : ℝ := k1 + 1 / 2
  set Wp := zerosIn f (2 + (k' : ℂ) * I) 12 6
  set Wm := zerosIn f (2 + ((-k' : ℝ) : ℂ) * I) 12 6
  set A : Finset ℝ := Wp.image Complex.im ∪ Wm.image (fun u => -u.im)
  set LBk := 65 + 11 * Real.sqrt ((k : ℝ) + 2)
  have hlog106 : 0 < Real.log (10 / 6) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBP_mono : ∀ y₁ y₂ : ℝ, |y₁| ≤ |y₂| → BP 4 y₁ ≤ BP 4 y₂ := by
    intro y₁ y₂ h; unfold BP; gcongr
  have hcount : ∀ (T0 : ℝ) {r : ℝ}, 0 < r → r < 10 →
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (2 + T0 * I) |r|) u : ℤ) : ℝ) ≤
        Real.log ((BP 4 T0 + 1) / 0.355) / Real.log (10 / r) := by
    intro T0 r hr hr10
    have hc0 : f (2 + T0 * I) ≠ 0 := fun h => by have := hge T0; rw [h, norm_zero] at this; norm_num at this
    have hB := one_le_BP (N := 4) T0
    have hfa : AnalyticOnNhd ℂ f (Metric.closedBall (2 + T0 * I) |(10 : ℝ)|) := fun w _ => hf.analyticAt w
    have h := hfa.sum_divisor_le (r := r) (R := 10) (by rw [abs_of_pos hr]; exact hr)
      (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; exact hr10) (by linarith [hB]) hc0
      (fun w hw => (hbd T0 w (Metric.sphere_subset_closedBall (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hw))).trans (by linarith))
    refine h.trans (div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith [hB]) (norm_pos_iff.mpr hc0))
        (div_le_div₀ (by linarith [hB]) (by linarith [hB]) (by norm_num) (hge T0)))
      (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)))
  have hcardW : ∀ T0 : ℝ, |T0| ≤ (k : ℝ) + 2 →
      ((zerosIn f (2 + (T0 : ℂ) * I) 12 6).card : ℝ) ≤ LBk / Real.log (10 / 6) := by
    intro T0 hT0
    have h1 := (card_zerosIn_le (c := 2 + (T0 : ℂ) * I) (R := 12) (r := 6) hf).trans
      (sum_zerosIn_le hf (c := 2 + (T0 : ℂ) * I) (R := 12) (r := 6) (by norm_num) (by norm_num))
    calc _ ≤ ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall (2 + (T0 : ℂ) * I) |(6 : ℝ)|) u : ℤ) : ℝ) := h1
      _ ≤ Real.log ((BP 4 T0 + 1) / 0.355) / Real.log (10 / 6) := hcount T0 (by norm_num) (by norm_num)
      _ ≤ LBk / Real.log (10 / 6) := div_le_div_of_nonneg_right ((log_BP4_le_sqrt T0).trans (by dsimp [LBk]; gcongr)) hlog106.le
  have hk'abs : |k'| ≤ (k : ℝ) + 2 := by rw [abs_of_nonneg (by dsimp [k', k1]; positivity)]; dsimp [k', k1]; linarith
  have hAcard : (A.card : ℝ) ≤ 2 * LBk / Real.log (10 / 6) := by
    have h1 : (A.card : ℝ) ≤ Wp.card + Wm.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have hsumW := add_le_add (hcardW k' hk'abs) (hcardW (-k') (by rwa [abs_neg]))
    have hdiv : LBk / Real.log (10 / 6) + LBk / Real.log (10 / 6) = 2 * LBk / Real.log (10 / 6) := by ring
    linarith only [h1, hsumW, hdiv]
  obtain ⟨T, hT, hfar⟩ := exists_far_point A k1
  have hTmem : T ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2) := ⟨hT.1, by dsimp [k1] at hT; linarith [hT.2]⟩
  have hTpos : 0 < T := by linarith [hTmem.1]
  set δ := 1 / (2 * (A.card : ℝ) + 2)
  set δk := 1 / (2 * (2 * LBk / Real.log (10 / 6)) + 2)
  have hδ0 : 0 < δ := by positivity
  have hδkδ : δk ≤ δ := one_div_le_one_div_of_le (by positivity) (by linarith)
  have key : ∀ (S : ℝ), (S = T ∨ S = -T) → ∀ σ ∈ Icc (-1 / 2 : ℝ) (3 / 2),
      ∀ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), δ ≤ ‖((σ : ℂ) + (S : ℂ) * I) - u‖ := by
    intro S hS σ hσ u hu
    have hfu := eq_zero_of_mem_zerosIn hf hu
    by_cases hle1 : u.re ≤ -1
    · have hδhalf : δ ≤ 1 / 2 := by
        dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) A.card])
      have hre_bd := Complex.abs_re_le_norm (((σ : ℂ) + (S : ℂ) * I) - u)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre_bd
      have hpos : 1 / 2 ≤ σ - u.re := by linarith [hσ.1]
      exact hδhalf.trans (hpos.trans (by rw [← abs_of_nonneg (by linarith : 0 ≤ σ - u.re)]; exact hre_bd))
    push_neg at hle1
    have hre : 0 ≤ u.re ∧ u.re ≤ 1 := by
      constructor
      · by_contra h; push_neg at h; exact hstrip u hle1 h hfu
      · by_contra h; push_neg at h; exact hright u h hfu
    have him : |u.im - S| ≤ 5 := by
      have hdist : ‖u - (2 + (S : ℂ) * I)‖ ≤ 5 := by linarith [(mem_zerosIn hu).1]
      have := (Complex.abs_im_le_norm (u - (2 + (S : ℂ) * I))).trans hdist
      simpa using this
    rcases hS with hST | hST
    · have hlt6 : ‖u - (2 + (k' : ℂ) * I)‖ < 6 := by
        have h1 : |u.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        have h2 : |u.im - k'| ≤ 5.5 := by
          have : |S - k'| ≤ 0.5 := by rw [hST, abs_le]; dsimp [k', k1]; constructor <;> linarith [hT.1, hT.2]
          linarith [abs_sub_le u.im S k']
        have hsq : ‖u - (2 + (k' : ℂ) * I)‖ ^ 2 < 6 ^ 2 :=
          calc ‖u - (2 + (k' : ℂ) * I)‖ ^ 2
              = (u.re - 2) * (u.re - 2) + (u.im - k') * (u.im - k') := by
                  rw [Complex.sq_norm, Complex.normSq_apply]
                  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
                    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                    Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add]
            _ = |u.re - 2| ^ 2 + |u.im - k'| ^ 2 := by rw [sq_abs, sq_abs]; ring
            _ ≤ 2 ^ 2 + 5.5 ^ 2 := by gcongr
            _ < 6 ^ 2 := by norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have huWp : u ∈ Wp := by
        change u ∈ Finset.filter _ _
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
        refine ⟨?_, hlt6⟩
        have hmemB : u ∈ Metric.closedBall (2 + (k' : ℂ) * I) 12 :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
        rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ f (Metric.closedBall _ 12)) hmemB]
        have hm := (mem_zerosIn hu).2
        rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ f (Metric.closedBall _ 10))
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [(mem_zerosIn hu).1]))] at hm
        exact hm
      have hf' := hfar u.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huWp))
      rw [hST]
      exact hf'.trans (by simpa using Complex.abs_im_le_norm (((σ : ℂ) + (T : ℂ) * I) - u))
    · have hlt6 : ‖u - (2 + ((-k' : ℝ) : ℂ) * I)‖ < 6 := by
        have h1 : |u.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        have h2 : |u.im - (-k')| ≤ 5.5 := by
          have : |S - (-k')| ≤ 0.5 := by rw [hST, abs_le]; dsimp [k', k1]; constructor <;> linarith [hT.1, hT.2]
          linarith [abs_sub_le u.im S (-k')]
        have hsq : ‖u - (2 + ((-k' : ℝ) : ℂ) * I)‖ ^ 2 < 6 ^ 2 :=
          calc ‖u - (2 + ((-k' : ℝ) : ℂ) * I)‖ ^ 2
              = (u.re - 2) * (u.re - 2) + (u.im - (-k')) * (u.im - (-k')) := by
                  rw [Complex.sq_norm, Complex.normSq_apply]
                  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
                    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                    Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add]
            _ = |u.re - 2| ^ 2 + |u.im - (-k')| ^ 2 := by rw [sq_abs, sq_abs]; ring
            _ ≤ 2 ^ 2 + 5.5 ^ 2 := by gcongr
            _ < 6 ^ 2 := by norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have huWm : u ∈ Wm := by
        change u ∈ Finset.filter _ _
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
        refine ⟨?_, hlt6⟩
        have hmemB : u ∈ Metric.closedBall (2 + ((-k' : ℝ) : ℂ) * I) 12 :=
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
        rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ f (Metric.closedBall _ 12)) hmemB]
        have hm := (mem_zerosIn hu).2
        rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ f (Metric.closedBall _ 10))
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [(mem_zerosIn hu).1]))] at hm
        exact hm
      have hf' := hfar (-u.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huWm))
      have heq : |T - (-u.im)| = |(-T) - u.im| := by rw [← abs_neg]; ring_nf
      rw [heq] at hf'; rw [hST]
      exact hf'.trans (by simpa using Complex.abs_im_le_norm (((σ : ℂ) + ((-T : ℝ) : ℂ) * I) - u))
  have hnz : ∀ (S : ℝ), (S = T ∨ S = -T) → ∀ σ ∈ Icc (-1 / 2 : ℝ) (3 / 2), f ((σ : ℂ) + (S : ℂ) * I) ≠ 0 := by
    intro S hS σ hσ hz
    have hmem : (σ : ℂ) + (S : ℂ) * I ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2) := by
      rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
      refine ⟨?_, ?_⟩
      · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
          (fun w _ => hf.analyticAt w : AnalyticOnNhd ℂ f (Metric.closedBall _ 10))
          (Metric.mem_closedBall.mpr (by
            rw [dist_eq_norm, show ((σ : ℂ) + (S : ℂ) * I) - (2 + (S : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hσ.1, hσ.2]))]
        have hord := (hf.analyticAt _).analyticOrderAt_ne_zero.mpr hz
        have hne : analyticOrderAt f ((σ : ℂ) + (S : ℂ) * I) ≠ ⊤ := by
          have hc0 : f (2 + (S : ℂ) * I) ≠ 0 := fun h => by have := hge S; rw [h, norm_zero] at this; norm_num at this
          have hfa' : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
          exact hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
            (by rw [(hf.analyticAt _).analyticOrderAt_eq_zero.mpr hc0]; simp)
        cases hk : analyticOrderAt f ((σ : ℂ) + (S : ℂ) * I) with
        | top => exact absurd hk hne
        | coe m => simp [hk] at hord ⊢; omega
      · rw [show ((σ : ℂ) + (S : ℂ) * I) - (2 + (S : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hσ.1, hσ.2]
    have := key S hS σ hσ _ hmem
    simp at this; linarith
  have hld_S : ∀ (S : ℝ), (S = T ∨ S = -T) → ∀ σ ∈ Icc (-1 / 2 : ℝ) (3 / 2),
      ‖logDeriv f ((σ : ℂ) + (S : ℂ) * I)‖ ≤
        LBk * ((2 * (2 * LBk / Real.log (10 / 6)) + 2) / Real.log 2 + 4.8) := by
    intro S hS σ hσ
    set z : ℂ := (σ : ℂ) + (S : ℂ) * I
    have hc0 : f (2 + (S : ℂ) * I) ≠ 0 := fun h => by have := hge S; rw [h, norm_zero] at this; norm_num at this
    have hB := one_le_BP (N := 4) S
    have hzc : z ∈ Metric.closedBall (2 + (S : ℂ) * I) (10 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show z - (2 + (S : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) by dsimp [z]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    have hlan := landau hf hc0 (by norm_num : (0 : ℝ) < 10) (fun w hw => (hbd S w hw).trans (by linarith))
      (lt_of_le_of_lt (hbd S _ (Metric.mem_closedBall_self (by norm_num))) (lt_add_one _)) hzc (hnz S hS σ hσ)
    have hSabs : |S| ≤ (k : ℝ) + 2 := by rcases hS with rfl | rfl <;> simp [abs_of_pos hTpos, hTmem.2]
    have hLBS : Real.log ((BP 4 S + 1) / 0.355) ≤ LBk := (log_BP4_le_sqrt S).trans (by dsimp [LBk]; gcongr)
    have hsum : ‖∑ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), ((divB f (2 + (S : ℂ) * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
        (LBk / Real.log 2) / δk := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), ((divB f (2 + (S : ℂ) * I) 10 u).toNat : ℝ) / δk :=
            Finset.sum_le_sum fun u hu => by
              rw [norm_div, Complex.norm_natCast]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hδkδ.trans (key S hS σ hσ u hu))
        _ = ((∑ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), (divB f (2 + (S : ℂ) * I) 10 u).toNat : ℕ) : ℝ) / δk := by
            rw [← Finset.sum_div]; push_cast; rfl
        _ ≤ (LBk / Real.log 2) / δk :=
            div_le_div_of_nonneg_right ((sum_zerosIn_le hf (R := 10) (r := 10 / 2) (by norm_num) (by norm_num)).trans
              ((by simpa [show (10 : ℝ) / (10 / 2) = 2 by norm_num] using hcount S (r := 10 / 2) (by norm_num) (by norm_num) : _ ≤ Real.log ((BP 4 S + 1) / 0.355) / Real.log 2).trans
                (div_le_div_of_nonneg_right hLBS hlog2.le))) (by positivity)
    have hlog : Real.log ((BP 4 S + 1) / ‖f (2 + (S : ℂ) * I)‖) ≤ LBk :=
      (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc0))
        (div_le_div_of_nonneg_left (by linarith) (by norm_num) (hge S))).trans hLBS
    have htri := norm_add_le
      (logDeriv f z - ∑ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), ((divB f (2 + (S : ℂ) * I) 10 u).toNat : ℂ) / (z - u))
      (∑ u ∈ zerosIn f (2 + (S : ℂ) * I) 10 (10 / 2), ((divB f (2 + (S : ℂ) * I) 10 u).toNat : ℂ) / (z - u))
    rw [sub_add_cancel] at htri
    have h1 := htri.trans (add_le_add hlan hsum)
    have h2 : 48 * Real.log ((BP 4 S + 1) / ‖f (2 + (S : ℂ) * I)‖) / 10 ≤ 4.8 * LBk := by linarith only [hlog]
    have h3 : (LBk / Real.log 2) / δk = LBk * ((2 * (2 * LBk / Real.log (10 / 6)) + 2) / Real.log 2) := by
      dsimp [δk]; field_simp [hlog2.ne', hlog106.ne']
    linarith only [h1, h2, h3]
  refine ⟨T, hTmem, ?_, fun σ hσ => ?_⟩
  · refine ⟨fun x hx => by simpa [zT, wT] using hnz (-T) (Or.inr rfl) x (by simpa [zT, wT, uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] using hx),
            fun x hx => by simpa [zT, wT] using hnz T (Or.inl rfl) x (by simpa [zT, wT, uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] using hx),
            fun y _ => hright _ (by simp [wT]; norm_num),
            fun y _ => hstrip _ (by simp [zT]; norm_num) (by simp [zT]; norm_num)⟩
  · rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2)] at hσ
    exact ⟨hld_S T (Or.inl rfl) σ hσ, hld_S (-T) (Or.inr rfl) σ hσ⟩

end A002145Mid
