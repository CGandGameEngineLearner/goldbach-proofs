import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Analysis.Meromorphic.Divisor

namespace PEqualNP.Outside

noncomputable def frontierPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem continuous_frontierPhase : Continuous frontierPhase := by
  unfold frontierPhase
  fun_prop

theorem frontierPhase_add (x y : ℝ) :
    frontierPhase (x + y) = frontierPhase x * frontierPhase y := by
  unfold frontierPhase
  rw [show ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) +
        (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) by
    push_cast
    ring,
    Complex.exp_add]

noncomputable def frontierAnnulusKernel (m h H : ℝ) : ℂ :=
  if m = 0 then (2 * (H - h) : ℂ) else
    (((Real.sin (2 * Real.pi * m * H) - Real.sin (2 * Real.pi * m * h)) /
      (Real.pi * m) : ℝ) : ℂ)

theorem symmetric_frontier_phase_integral (m h : ℝ) :
    (∫ u in -h..h, frontierPhase (m * u)) =
      if m = 0 then (2 * h : ℂ) else
        ((Real.sin (2 * Real.pi * m * h) / (Real.pi * m) : ℝ) : ℂ) := by
  by_cases hm : m = 0
  · subst m
    simp [frontierPhase]
    ring_nf
  · let c : ℝ := 2 * Real.pi * m
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hm
    have hrewrite :
        (fun u : ℝ => frontierPhase (m * u)) =
          (fun u : ℝ => Complex.exp ((((c * u : ℝ) : ℂ) * Complex.I))) := by
      funext u
      simp [frontierPhase, c]
      ring
    rw [hrewrite, intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) hc]
    rw [show c * -h = -(c * h) by ring]
    rw [integral_exp_mul_I_eq_sin (c * h)]
    simp [hm, c, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr hm,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem centered_frontier_phase_integral (m c h : ℝ) :
    (∫ u in -h..h, frontierPhase (m * (c + u))) =
      frontierPhase (m * c) *
        (if m = 0 then (2 * h : ℂ) else
          ((Real.sin (2 * Real.pi * m * h) / (Real.pi * m) : ℝ) : ℂ)) := by
  have hpoint (u : ℝ) :
      frontierPhase (m * (c + u)) = frontierPhase (m * c) * frontierPhase (m * u) := by
    rw [show m * (c + u) = m * c + m * u by ring]
    unfold frontierPhase
    rw [show ((2 * Real.pi * (m * c + m * u) : ℝ) : ℂ) * Complex.I =
        (((2 * Real.pi * (m * c) : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * (m * u) : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring,
      Complex.exp_add]
  simp_rw [hpoint, intervalIntegral.integral_const_mul,
    symmetric_frontier_phase_integral]

theorem centered_frontier_phase_annulus_integral (m c h H : ℝ) :
    (∫ u in -H..H, frontierPhase (m * (c + u))) -
      (∫ u in -h..h, frontierPhase (m * (c + u))) =
        frontierPhase (m * c) * frontierAnnulusKernel m h H := by
  rw [centered_frontier_phase_integral, centered_frontier_phase_integral]
  by_cases hm : m = 0
  · simp [hm, frontierAnnulusKernel]
    ring
  · simp [hm, frontierAnnulusKernel]
    field_simp [Complex.ofReal_ne_zero.mpr hm,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem sum_centered_frontier_phase_annulus_integral
    (A : Finset ℕ) (c : ℕ → ℝ) (m h H : ℝ) :
    (∑ a ∈ A,
      ((∫ u in -H..H, frontierPhase (m * (c a + u))) -
        (∫ u in -h..h, frontierPhase (m * (c a + u)))) ) =
      (∑ a ∈ A, frontierPhase (m * c a)) * frontierAnnulusKernel m h H := by
  calc
    (∑ a ∈ A,
        ((∫ u in -H..H, frontierPhase (m * (c a + u))) -
          (∫ u in -h..h, frontierPhase (m * (c a + u))))) =
      ∑ a ∈ A, frontierPhase (m * c a) * frontierAnnulusKernel m h H := by
        apply Finset.sum_congr rfl
        intro a ha
        exact centered_frontier_phase_annulus_integral m (c a) h H
    _ = _ := by rw [Finset.sum_mul]

/-
For distinct Farey centers with denominators `q` and `r`, the center gap is at least
`1 / (q*r)`.  The wide radii add to `H*(q+r)/(q*r*n)`, so the arcs are disjoint
whenever `H*(q+r) < n`.
-/
theorem farey_outer_radii_separated
    {q r n H δ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hn : 0 < n) (hH : 0 ≤ H)
    (hscale : H * (q + r) < n)
    (hcenter : 1 / (q * r) ≤ δ) :
    H / (q * n) + H / (r * n) < δ := by
  have hden : 0 < q * r * n := by positivity
  have hmul : H * (q + r) / (q * r * n) < n / (q * r * n) := by
    exact div_lt_div_of_pos_right hscale hden
  have hleft : H / (q * n) + H / (r * n) = H * (q + r) / (q * r * n) := by
    field_simp
    ring
  have hright : n / (q * r * n) = 1 / (q * r) := by
    field_simp
  calc
    H / (q * n) + H / (r * n) = H * (q + r) / (q * r * n) := hleft
    _ < n / (q * r * n) := hmul
    _ = 1 / (q * r) := hright
    _ ≤ δ := hcenter

theorem farey_centers_separated
    {a b q r : ℕ}
    (hq : 0 < q) (hr : 0 < r)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r)
    (hne : (a, q) ≠ (b, r)) :
    1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - (b : ℝ) / r| := by
  have hcross : a * r ≠ b * q := by
    intro heq
    have hqdiv : q ∣ a * r := by
      rw [heq]
      exact ⟨b, by rw [Nat.mul_comm b q]⟩
    have hq_dvd_r : q ∣ r := (ha.symm.dvd_mul_left).1 hqdiv
    have hrdiv : r ∣ b * q := by
      rw [← heq]
      exact ⟨a, by rw [Nat.mul_comm a r]⟩
    have hr_dvd_q : r ∣ q := (hb.symm.dvd_mul_left).1 hrdiv
    have hqr : q = r := Nat.dvd_antisymm hq_dvd_r hr_dvd_q
    have hab_mul : a * q = b * q := by simpa [hqr] using heq
    have hab : a = b := Nat.mul_right_cancel (by exact_mod_cast hq) hab_mul
    exact hne (by simp [hab, hqr])
  have hmulReal : (1 : ℝ) ≤ |(a * r : ℝ) - (b * q : ℝ)| := by
    have hneReal : (a * r : ℝ) ≠ (b * q : ℝ) := by exact_mod_cast hcross
    rcases lt_or_gt_of_ne hneReal with hlt | hgt
    · rw [abs_of_nonpos (by linarith)]
      have hlt' : (a * r : ℝ) + 1 ≤ (b * q : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hlt))
      linarith
    · rw [abs_of_nonneg (by linarith)]
      have hgt' : (b * q : ℝ) + 1 ≤ (a * r : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hgt))
      linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hfrac : (a : ℝ) / q - (b : ℝ) / r =
      ((a : ℝ) * r - (b : ℝ) * q) / ((q : ℝ) * r) := by
    field_simp [ne_of_gt hqR, ne_of_gt hrR]
  have habs : |(a : ℝ) / q - (b : ℝ) / r| =
      |(a * r : ℝ) - (b * q : ℝ)| / ((q : ℝ) * r) := by
    rw [hfrac, abs_div, abs_of_pos (mul_pos hqR hrR)]
  rw [habs]
  exact (div_le_div_iff_of_pos_right (mul_pos hqR hrR)).2 hmulReal

def outerFareyArcs (n Q H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

def innerFareyArcs (n Q R : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / q| ≤ (R : ℝ) / ((q : ℝ) * n)}

def mediumFareyRings (n Q Q₁ H : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, Q < q ∧ q ≤ Q₁ ∧ a ≤ q ∧ Nat.Coprime a q ∧
    (Q : ℝ) / ((q : ℝ) * n) < |t - (a : ℝ) / q| ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

theorem outer_farey_center_unique
    {a b q r n Q H : ℕ} {t : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (hn : 0 < n) (hH : 0 ≤ (H : ℝ))
    (hscale : (H : ℝ) * ((q : ℝ) + r) < n)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r)
    (hta : |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n))
    (htb : |t - (b : ℝ) / r| ≤ (H : ℝ) / ((r : ℝ) * n)) :
    (a, q) = (b, r) := by
  by_contra hne
  have hgap := farey_centers_separated hq hr ha hb hne
  have hsep := farey_outer_radii_separated
    (by exact_mod_cast hq) (by exact_mod_cast hr) (by exact_mod_cast hn) hH hscale hgap
  have htri : |(a : ℝ) / q - (b : ℝ) / r| ≤
      H / (q * n) + H / (r * n) := by
    calc
      |(a : ℝ) / q - (b : ℝ) / r| =
          |((a : ℝ) / q - t) + (t - (b : ℝ) / r)| := by congr 1 <;> ring
      _ ≤ |(a : ℝ) / q - t| + |t - (b : ℝ) / r| := abs_add_le _ _
      _ = |t - (a : ℝ) / q| + |t - (b : ℝ) / r| := by rw [abs_sub_comm]
      _ ≤ H / (q * n) + H / (r * n) := add_le_add hta htb
  linarith

theorem remaining_medium_skirt_eq_rings
    {n Q Q₁ H : ℕ}
    (hn : 0 < n) (hQQ₁ : Q ≤ Q₁) (hQH : Q ≤ H)
    (hscale : ∀ q r : ℕ, 1 ≤ q → q ≤ Q₁ → 1 ≤ r → r ≤ Q₁ →
      (H : ℝ) * ((q : ℝ) + r) < n) :
    (outerFareyArcs n Q₁ H \ innerFareyArcs n Q₁ Q) \
      (outerFareyArcs n Q H \ innerFareyArcs n Q Q) =
        mediumFareyRings n Q Q₁ H := by
  ext t
  constructor
  · rintro ⟨⟨⟨q, a, hq, hqQ₁, ha, hcop, hwide⟩, hnotMid⟩,
        hnotLowSkirt⟩
    have hqHigh : Q < q := by
      by_contra hnot
      have hqQ : q ≤ Q := Nat.le_of_not_gt hnot
      have hlowWide : t ∈ outerFareyArcs n Q H :=
        ⟨q, a, hq, hqQ, ha, hcop, hwide⟩
      have hnotArc : t ∉ innerFareyArcs n Q Q := by
        intro harc
        rcases harc with ⟨r, b, hr, hrQ, hb, hbcop, harc⟩
        exact hnotMid ⟨r, b, hr, Nat.le_trans hrQ hQQ₁, hb, hbcop, harc⟩
      exact hnotLowSkirt ⟨hlowWide, hnotArc⟩
    have hnotNarrow : ¬ |t - (a : ℝ) / q| ≤
        (Q : ℝ) / ((q : ℝ) * n) := by
      intro h
      exact hnotMid ⟨q, a, hq, hqQ₁, ha, hcop, h⟩
    exact ⟨q, a, hqHigh, hqQ₁, ha, hcop, lt_of_not_ge hnotNarrow, hwide⟩
  · rintro ⟨q, a, hqHigh, hqQ₁, ha, hcop, hnotNarrow, hwide⟩
    have hwideMem : t ∈ outerFareyArcs n Q₁ H :=
      ⟨q, a, by omega, hqQ₁, ha, hcop, hwide⟩
    have hnotMid : t ∉ innerFareyArcs n Q₁ Q := by
      intro hmid
      rcases hmid with ⟨r, b, hr, hrQ₁, hb, hbcop, hmid⟩
      have hnum : (Q : ℝ) ≤ H := by exact_mod_cast hQH
      have hrad : (Q : ℝ) / ((r : ℝ) * n) ≤ (H : ℝ) / ((r : ℝ) * n) := by
        gcongr
      have hmidWide : |t - (b : ℝ) / r| ≤ (H : ℝ) / ((r : ℝ) * n) :=
        hmid.trans hrad
      have hqpos : 0 < q := by omega
      have hrpos : 0 < r := by omega
      have hqone : 1 ≤ q := by omega
      have hsc : (H : ℝ) * ((q : ℝ) + r) < n :=
        hscale q r hqone hqQ₁ hr hrQ₁
      have hsame := outer_farey_center_unique
        hqpos hrpos hqQ₁ hrQ₁ hn (by positivity) hsc hcop hbcop hwide hmidWide
      have hab : a = b := congrArg Prod.fst hsame
      have hqr : q = r := congrArg Prod.snd hsame
      have hown : |t - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n) := by
        simpa [hab, hqr] using hmid
      exact (not_le_of_gt hnotNarrow) hown
    have hnotLowWide : t ∉ outerFareyArcs n Q H := by
      intro hlow
      rcases hlow with ⟨r, b, hr, hrQ, hb, hbcop, hlow⟩
      have hrQ₁ : r ≤ Q₁ := Nat.le_trans hrQ hQQ₁
      have hqpos : 0 < q := by omega
      have hqone : 1 ≤ q := by omega
      have hsc : (H : ℝ) * ((q : ℝ) + r) < n :=
        hscale q r hqone hqQ₁ hr hrQ₁
      have hsame := outer_farey_center_unique
        hqpos (by omega) hqQ₁ hrQ₁ hn (by positivity) hsc hcop hbcop hwide hlow
      have hqr : q = r := congrArg Prod.snd hsame
      omega
    have hnotRemoved : t ∉ outerFareyArcs n Q H \ innerFareyArcs n Q Q := by
      rintro ⟨hlow, _⟩
      exact hnotLowWide hlow
    exact ⟨⟨hwideMem, hnotMid⟩, hnotRemoved⟩

open Filter Asymptotics

noncomputable def frontierQ (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def frontierQ₁ (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def frontierH (n : ℕ) : ℕ := 256 * frontierQ₁ n * frontierQ n

/-!
The cutoff and outer width fit inside Pintz's exponent level `n^(3/8)`.
This is the arc-containment input for comparing the target skirt with a
Pintz major-arc estimate.  The logarithmic estimate follows from
`log n = o(n^δ)` for every fixed positive `δ`.
-/
private theorem eventually_frontier_log_budget :
    ∀ᶠ n : ℕ in atTop, (256 : ℝ) * frontierQ n ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
  have htranslate : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => by norm_num)
      tendsto_natCast_atTop_atTop
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 24)).comp_tendsto htranslate
  have hlogb : (fun n : ℕ => (Real.logb 2 ((n : ℝ) + 2)) ^ 2) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ (1 / 24 : ℝ)) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    convert hlog.const_mul_left ((Real.log 2)⁻¹ ^ 2) using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← Real.log_div_log]
      field_simp [hlog2]
      rw [Real.rpow_two]
    · rfl
  have hratio := hlogb.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))]
      with n hn hs
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hdiv : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 /
      ((n : ℝ) + 2) ^ (1 / 24 : ℝ) < 1 / 512 := by
    simpa [Pi.div_apply] using hs
  have hpow : ((n : ℝ) + 2) ^ (1 / 24 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 24 : ℝ) := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ (1 / 24 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
            (show (1 / 24 : ℝ) ≤ 1 by norm_num))
  have hsmall :=
    (div_lt_iff₀ (by positivity : 0 < ((n : ℝ) + 2) ^ (1 / 24 : ℝ))).mp hdiv
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    exact_mod_cast Real.natLog_le_logb (n + 2) 2
  have hlog2 := sq_le_sq₀ (by positivity : 0 ≤ (Nat.log 2 (n + 2) : ℝ)) hlogpos
  have hsquare := hlog2.mpr hnatlog
  unfold frontierQ
  push_cast
  linarith only [hsmall, hpow, hsquare]

theorem eventually_frontier_pintz_scale :
    ∀ᶠ n : ℕ in atTop,
      (frontierQ₁ n : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) ∧
        (frontierH n : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
  filter_upwards [eventually_frontier_log_budget, eventually_ge_atTop (1 : ℕ)]
      with n hQ hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (frontierQ₁ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [frontierQ₁]
    exact Nat.floor_le (by positivity)
  refine ⟨hU.trans (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)), ?_⟩
  calc
    (frontierH n : ℝ) = (frontierQ₁ n : ℝ) * (256 * (frontierQ n : ℝ)) := by
      simp only [frontierH, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) :=
      mul_le_mul hU hQ (by positivity) (by positivity)
    _ = (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < n)]
      congr 1
      norm_num

theorem eventually_frontier_pintz_arc_containment :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ frontierQ₁ n →
      (q : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) ∧
        (frontierH n : ℝ) / ((q : ℝ) * n) ≤
          (n : ℝ) ^ (3 / 8 : ℝ) / ((q : ℝ) * n) := by
  filter_upwards [eventually_frontier_pintz_scale, eventually_ge_atTop (1 : ℕ)]
      with n hs hn q hq hU
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(by exact_mod_cast hU : (q : ℝ) ≤ (frontierQ₁ n : ℝ)).trans hs.1,
    div_le_div_of_nonneg_right hs.2 (mul_nonneg (by linarith) (by linarith))⟩

noncomputable def frontierPrimeLogWeight (k : ℕ) : ℝ :=
  if Nat.Prime k then Real.log (k : ℝ) else 0

noncomputable def frontierS (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * frontierPhase ((k : ℝ) * t)

noncomputable def frontierF (n : ℕ) (t : ℝ) : ℂ :=
  (frontierS n frontierPrimeLogWeight t) ^ 2 * frontierPhase (-(n : ℝ) * t)

theorem frontierF_eq_double_sum (n : ℕ) (t : ℝ) :
    frontierF n t =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * t) := by
  simp only [frontierF, frontierS]
  rw [pow_two, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hphase :
      frontierPhase ((p : ℝ) * t) * frontierPhase ((q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t) =
        frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * t) := by
    calc
      frontierPhase ((p : ℝ) * t) * frontierPhase ((q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t) =
        frontierPhase ((p : ℝ) * t + (q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t) := by rw [← frontierPhase_add]
      _ = frontierPhase ((p : ℝ) * t + (q : ℝ) * t + (-(n : ℝ) * t)) := by
        rw [← frontierPhase_add]
      _ = frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * t) := by
        congr 1
        push_cast
        ring
  calc
    ((frontierPrimeLogWeight p : ℂ) * frontierPhase ((p : ℝ) * t)) *
        ((frontierPrimeLogWeight q : ℂ) * frontierPhase ((q : ℝ) * t)) *
        frontierPhase (-(n : ℝ) * t) =
      (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
        (frontierPhase ((p : ℝ) * t) * frontierPhase ((q : ℝ) * t) *
          frontierPhase (-(n : ℝ) * t)) := by ring
    _ = _ := by rw [hphase]

theorem centered_frontierF_annulus_integral (n : ℕ) (c h H : ℝ) :
    (∫ u in -H..H, frontierF n (c + u)) -
      (∫ u in -h..h, frontierF n (c + u)) =
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
            frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c) *
              frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
  let m (p q : ℕ) : ℝ := ((p + q : ℕ) : ℝ) - (n : ℝ)
  have hterm (p q : ℕ) (r : ℝ) :
      IntervalIntegrable
        (fun u : ℝ => (frontierPrimeLogWeight p : ℂ) *
          (frontierPrimeLogWeight q : ℂ) * frontierPhase (m p q * (c + u)))
        MeasureTheory.volume (-r) r := by
    have harg : Continuous (fun u : ℝ => m p q * (c + u)) :=
      continuous_const.mul (continuous_const.add continuous_id)
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul continuous_const).mul
      (continuous_frontierPhase.comp harg)
  have hexpand (r : ℝ) :
      (∫ u in -r..r, frontierF n (c + u)) =
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
          (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
            ∫ u in -r..r, frontierPhase (m p q * (c + u)) := by
    simp_rw [frontierF_eq_double_sum]
    rw [intervalIntegral.integral_finsetSum]
    · congr 1
      ext p
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [intervalIntegral.integral_const_mul]
      · intro q hq
        exact hterm p q r
    · intro p hp
      convert (IntervalIntegrable.sum (Finset.range (n + 1))
        (fun q hq => hterm p q r)) using 1
      ext u
      simp [m]
  rw [hexpand H, hexpand h]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  calc
    (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
        (∫ u in -H..H, frontierPhase (m p q * (c + u))) -
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          (∫ u in -h..h, frontierPhase (m p q * (c + u))) =
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          ((∫ u in -H..H, frontierPhase (m p q * (c + u))) -
            (∫ u in -h..h, frontierPhase (m p q * (c + u)))) := by ring
    _ = (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          (frontierPhase (m p q * c) * frontierAnnulusKernel (m p q) h H) := by
        rw [centered_frontier_phase_annulus_integral]
    _ = (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase (m p q * c) * frontierAnnulusKernel (m p q) h H := by ring

theorem sum_centered_frontierF_annulus_integral (A : Finset ℕ) (c : ℕ → ℝ)
    (n : ℕ) (h H : ℝ) :
    (∑ a ∈ A,
      ((∫ u in -H..H, frontierF n (c a + u)) -
        (∫ u in -h..h, frontierF n (c a + u)))) =
      ∑ a ∈ A, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
  apply Finset.sum_congr rfl
  intro a ha
  exact centered_frontierF_annulus_integral n (c a) h H

theorem sum_centered_frontierF_annulus_integral_eq_centerSum
    (A : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) (h H : ℝ) :
    (∑ a ∈ A,
      ((∫ u in -H..H, frontierF n (c a + u)) -
        (∫ u in -h..h, frontierF n (c a + u)))) =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          (∑ a ∈ A,
            frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a)) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
  rw [sum_centered_frontierF_annulus_integral]
  calc
    (∑ a ∈ A, ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) =
      ∑ p ∈ Finset.range (n + 1), ∑ a ∈ A, ∑ q ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
        rw [Finset.sum_comm]
    _ = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ a ∈ A,
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
          frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
            frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        calc
          (∑ a ∈ A,
              (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
                frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) *
                  frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) =
            ∑ a ∈ A,
              ((frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
                frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) *
                  frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
          _ =
            ((frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight q : ℂ) *
              frontierAnnulusKernel (((p + q : ℕ) : ℝ) - (n : ℝ)) h H) *
                ∑ a ∈ A,
                  frontierPhase ((((p + q : ℕ) : ℝ) - (n : ℝ)) * c a) := by
                    rw [← Finset.mul_sum]
          _ = _ := by ring

noncomputable def frontierFareyCenterPhaseSum (m : ℝ) (q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
    frontierPhase (m * ((a : ℝ) / q))

theorem farey_centered_frontierF_annulus_integral (q : ℕ) (n : ℕ) (h H : ℝ) :
    (∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
      ((∫ u in -H..H, frontierF n ((a : ℝ) / q + u)) -
        (∫ u in -h..h, frontierF n ((a : ℝ) / q + u)))) =
      ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        (frontierPrimeLogWeight p : ℂ) * (frontierPrimeLogWeight r : ℂ) *
          frontierFareyCenterPhaseSum (((p + r : ℕ) : ℝ) - (n : ℝ)) q *
            frontierAnnulusKernel (((p + r : ℕ) : ℝ) - (n : ℝ)) h H := by
  simpa only [frontierFareyCenterPhaseSum] using
    (sum_centered_frontierF_annulus_integral_eq_centerSum
      ((Finset.range (q + 1)).filter (fun a => Nat.Coprime a q))
      (fun a => (a : ℝ) / q) n h H)

noncomputable def frontierRemSkirtSet (n : ℕ) : Set ℝ :=
  (outerFareyArcs n (frontierQ₁ n) (frontierH n) \
      innerFareyArcs n (frontierQ₁ n) (frontierQ n)) \
    (outerFareyArcs n (frontierQ n) (frontierH n) \
      innerFareyArcs n (frontierQ n) (frontierQ n))

noncomputable def frontierRemSkirt (n : ℕ) : ℂ :=
  intervalIntegral (fun t => (frontierRemSkirtSet n).indicator (frontierF n) t)
    (0 : ℝ) 1 MeasureTheory.volume

theorem eventually_frontierQ_small :
    ∀ᶠ n : ℕ in atTop, frontierQ n ≤ frontierQ₁ n ∧
      (frontierQ n : ℝ) < ((n : ℝ) ^ (1 / 3 : ℝ)) / 2048 := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => by norm_num)
      tendsto_natCast_atTop_atTop
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto htend
  have hlogb : (fun n : ℕ => (Real.logb 2 ((n : ℝ) + 2)) ^ 2) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ (1 / 3 : ℝ)) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    convert hlog.const_mul_left ((Real.log 2)⁻¹ ^ 2) using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← Real.log_div_log]
      field_simp [hlog2]
      rw [Real.rpow_two]
    · rfl
  have hratio := hlogb.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4096))]
      with n hn hsmall
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith)
  have hratio' : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 /
      (((n : ℝ) + 2) ^ (1 / 3 : ℝ)) < 1 / 4096 := by
    simpa [Pi.div_apply] using hsmall
  have hpow : ((n : ℝ) + 2) ^ (1 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbase : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by nlinarith
    calc
      ((n : ℝ) + 2) ^ (1 / 3 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = 2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        gcongr
        nlinarith [Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (2 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))]
  have hmain : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 <
      ((n : ℝ) ^ (1 / 3 : ℝ)) / 2048 := by
    have hpbase : 0 < ((n : ℝ) + 2) ^ (1 / 3 : ℝ) := by positivity
    have hlt := (div_lt_iff₀ hpbase).1 hratio'
    nlinarith [hpow]
  have hnat : (frontierQ n : ℝ) < ((n : ℝ) ^ (1 / 3 : ℝ)) / 2048 := by
    unfold frontierQ
    have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      exact_mod_cast Real.natLog_le_logb (n + 2) 2
    have hnonneg : 0 ≤ (Nat.log 2 (n + 2) : ℝ) := by positivity
    have hlogb_nonneg' : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := hlogb_nonneg
    push_cast
    nlinarith [sq_le_sq₀ hnonneg hlogb_nonneg', hmain]
  have hnat_le : (frontierQ n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hnonneg : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    nlinarith
  have hfloor : frontierQ n ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
    (Nat.le_floor_iff (by positivity)).2 hnat_le
  exact ⟨by simpa [frontierQ₁] using hfloor, hnat⟩

theorem eventually_frontierH_scale :
    ∀ᶠ n : ℕ in atTop,
      (frontierH n : ℝ) * (2 * (frontierQ₁ n : ℝ)) < (n : ℝ) := by
  filter_upwards [eventually_frontierQ_small, eventually_ge_atTop (8 : ℕ)]
      with n ⟨hqle, hqsmall⟩ hn
  let x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hroot : (frontierQ₁ n : ℝ) ≤ x := by
    dsimp [frontierQ₁, x]
    exact Nat.floor_le (by positivity)
  have hcube : x ^ (3 : ℕ) = (n : ℝ) := by
    calc
      x ^ (3 : ℕ) = x ^ (3 : ℝ) := by
        simpa using (Real.rpow_natCast x 3).symm
      _ = (n : ℝ) ^ ((1 / 3 : ℝ) * 3) := by
        dsimp [x]
        rw [Real.rpow_mul (by positivity)]
      _ = (n : ℝ) := by norm_num [one_div, Real.rpow_one]
  have hprod : x ^ 2 * (frontierQ n : ℝ) < x ^ 3 / 2048 := by
    calc
      x ^ 2 * (frontierQ n : ℝ) < x ^ 2 * (x / 2048) :=
        mul_lt_mul_of_pos_left hqsmall (sq_pos_of_pos hxpos)
      _ = x ^ 3 / 2048 := by ring
  have hrootSq : (frontierQ₁ n : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  calc
    (frontierH n : ℝ) * (2 * (frontierQ₁ n : ℝ)) =
        512 * (frontierQ₁ n : ℝ) ^ 2 * frontierQ n := by
          simp [frontierH]
          push_cast
          ring
    _ ≤ 512 * x ^ 2 * frontierQ n := by gcongr
    _ = 512 * (x ^ 2 * frontierQ n) := by ring
    _ < 512 * (x ^ 3 / 2048) :=
      mul_lt_mul_of_pos_left hprod (show (0 : ℝ) < 512 by norm_num)
    _ = x ^ 3 / 4 := by ring
    _ = (n : ℝ) / 4 := by rw [hcube]
    _ < (n : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      linarith

theorem eventually_frontier_arcs_separated :
    ∀ᶠ n : ℕ in atTop,
      frontierQ n ≤ frontierQ₁ n ∧ frontierQ n ≤ frontierH n ∧
      ∀ q r : ℕ, 1 ≤ q → q ≤ frontierQ₁ n → 1 ≤ r → r ≤ frontierQ₁ n →
        (frontierH n : ℝ) * ((q : ℝ) + r) < (n : ℝ) := by
  filter_upwards [eventually_frontierQ_small, eventually_frontierH_scale,
      eventually_ge_atTop (8 : ℕ)] with n ⟨hqle, hqsmall⟩ hmax hn
  have hq1 : 1 ≤ frontierQ₁ n := by
    have hx : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
    exact (Nat.le_floor_iff (by positivity)).2 hx
  have hQH : frontierQ n ≤ frontierH n := by
    dsimp [frontierH]
    calc
      frontierQ n = 1 * frontierQ n := by simp
      _ ≤ frontierQ₁ n * frontierQ n := Nat.mul_le_mul_right _ hq1
      _ ≤ 256 * (frontierQ₁ n * frontierQ n) := by omega
      _ = 256 * frontierQ₁ n * frontierQ n := by ring
  refine ⟨hqle, hQH, ?_⟩
  intro q r hq hqQ₁ hr hrQ₁
  have hqr : (q : ℝ) + r ≤ 2 * (frontierQ₁ n : ℝ) := by
    exact_mod_cast (show q + r ≤ 2 * frontierQ₁ n by omega)
  have hHnonneg : (0 : ℝ) ≤ (frontierH n : ℝ) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqr hHnonneg) hmax

theorem eventually_remaining_skirt_is_medium_rings :
    ∀ᶠ n in atTop,
      (outerFareyArcs n (frontierQ₁ n) (frontierH n) \ innerFareyArcs n (frontierQ₁ n) (frontierQ n)) \
        (outerFareyArcs n (frontierQ n) (frontierH n) \ innerFareyArcs n (frontierQ n) (frontierQ n)) =
          mediumFareyRings n (frontierQ n) (frontierQ₁ n) (frontierH n) := by
  filter_upwards [eventually_frontier_arcs_separated, eventually_ge_atTop (8 : ℕ)]
      with n hsep hn
  exact remaining_medium_skirt_eq_rings (by omega) hsep.1 hsep.2.1 hsep.2.2

theorem eventually_frontier_rem_skirt_eq_ring_integral :
    ∀ᶠ n in atTop,
      frontierRemSkirt n =
        intervalIntegral (fun t =>
          (mediumFareyRings n (frontierQ n) (frontierQ₁ n) (frontierH n)).indicator
            (frontierF n) t) (0 : ℝ) 1 MeasureTheory.volume := by
  filter_upwards [eventually_remaining_skirt_is_medium_rings] with n hn
  rw [frontierRemSkirt, frontierRemSkirtSet, hn]

end PEqualNP.Outside

section GoldbachGRHBandBase

/- The arithmetic foundation is adapted from muxkin's goldbach-proofs PR #2458,
   commit 25c1ef60495052eb22212b5560f90bbc6a4a0917 (Apache-2.0).
   Its source notes attributing earlier components are retained below. -/

/- The finite Ramanujan identities, kernel identities, CRT and prime-power computations
used below adapt DFQDZZ's goldbach-proofs PR #316, commit
e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0). Original credits are
retained with the corresponding sections. The multiplicative averaging, sieve estimates,
convolution bounds and the moving-modulus-window argument are derived below. -/

section

/-!
# An explicit lower bound for the Ramanujan-weighted major-arc model

The arithmetic and kernel estimates below are extracted from DFQDZZ's
goldbach-proofs PR #316 (commit e4ab24712555ae8c2c926adf19d368a9fb392c35,
Apache-2.0). The CRT and prime-power computations are credited below.
The estimate applies to every positive even target.
-/

open Finset Filter MeasureTheory

namespace GoldbachExplicitModeledMajor
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def cutoff (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def kernel (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ range (n + 1), phase ((k : ℝ) * β)

def width (n q : ℕ) : ℝ := (cutoff n : ℝ) / ((q : ℝ) * n)

def kernelMass (n : ℕ) (b : ℝ) : ℝ := ∫ β in -b..b, ‖kernel n β‖ ^ 2

private theorem continuous_kernel (n : ℕ) : Continuous (kernel n) := by
  unfold kernel phase
  fun_prop

theorem kernelMass_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    kernelMass n u ≤ kernelMass n v :=
  intervalIntegral.integral_mono_interval (neg_le_neg huv) (by linarith) huv
    (Eventually.of_forall fun _ => sq_nonneg _) (((continuous_kernel n).norm.pow 2).intervalIntegrable _ _)

private theorem kernel_on_zero_arc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 / (6 * (n : ℝ)))) : (n : ℝ) / 2 ≤ ‖kernel n t‖ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnt := (le_div_iff₀ (show 0 < 6 * (n : ℝ) by positivity)).mp ht.2
  have hc (k : ℕ) (hk : k ∈ range (n + 1)) :
      1 / 2 ≤ (phase ((k : ℝ) * t)).re := by
    rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) ht.1)
    · linarith [Real.pi_pos]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkt := mul_le_mul_of_nonneg_right hk' ht.1
    nlinarith only [mul_le_mul_of_nonneg_left hnt Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hkt Real.pi_pos.le]
  calc
    _ ≤ ∑ _k ∈ range (n + 1), (1 / 2 : ℝ) := by simp; linarith
    _ ≤ ∑ k ∈ range (n + 1), (phase ((k : ℝ) * t)).re := sum_le_sum hc
    _ = (kernel n t).re := by rw [kernel, Complex.re_sum]
    _ ≤ _ := Complex.re_le_norm _

/-- Each width at least 1/(6n) captures a positive linear amount of the model's mass. -/
theorem kernelMass_floor {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 1 / (6 * (n : ℝ)) ≤ b) :
    (n : ℝ) / 24 ≤ kernelMass n b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := 1 / (6 * (n : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hb0 : 0 ≤ b := hu.trans hb
  have hc := (continuous_kernel n).norm.pow 2
  calc
    _ = ∫ _t in (0 : ℝ)..u, ((n : ℝ) / 2) ^ 2 := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, u]
      field_simp
      ring
    _ ≤ ∫ t in (0 : ℝ)..u, ‖kernel n t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hu (by simp) (hc.intervalIntegrable _ _) fun _ ht =>
        pow_le_pow_left₀ (by positivity) (kernel_on_zero_arc hn ht) 2
    _ ≤ _ := intervalIntegral.integral_mono_interval (neg_nonpos.mpr hb0) hu hb
      (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)

theorem cutoff_positive (n : ℕ) : 1 ≤ cutoff n :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)).ne')

theorem width_nonneg (n q : ℕ) : 0 ≤ width n q := by unfold width; positivity

end
end GoldbachExplicitModeledMajor

/- The finite CRT and prime-power calculations below adapt goldbach-proofs PRs #207 (XianWu18) and #203 (wzhxzkk), Apache-2.0. -/
namespace GoldbachExplicitModeledMajor.RamanujanCRT
private def unitsBelow (m : ℕ) := (Finset.range m).filter (fun a => Nat.Coprime a m)

private theorem unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

private noncomputable def phase (m h a : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((h : ℝ) * a / m) : ℝ) : ℂ) * Complex.I)

private theorem phase_character (m h a : ℕ) [NeZero m] :
    phase m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phase
  push_cast
  congr 1
  ring

private theorem phase_modulus (m h a : ℕ) [NeZero m] :
    phase m h (a % m) = phase m h a := by
  simp only [phase_character, ZMod.natCast_mod]

private theorem phase_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phase (q*r) h ((r*a + q*b) % (q*r)) = phase q h a * phase r h b := by
  have : NeZero (q*r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phase_modulus]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem crt :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ q r h, 0<q → 0<r → Nat.Coprime q r → ram (q*r) h=ram q h*ram r h := by
  dsimp only
  intro q r h hq hr cop
  let combine (x : ℕ × ℕ) := (r*x.1 + q*x.2) % (q*r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q*r) := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r*a + q*b) % (q*r)) (q*r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q*r) (r*a + q*b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact cop.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    have congruence : r*a + q*b ≡ r*c + q*d [MOD q*r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r*a ≡ r*c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q*b ≡ q*d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime cop.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q*r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul cop]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change (∑ z ∈ unitsBelow (q*r), phase (q*r) h z) =
    (∑ a ∈ unitsBelow q, phase q h a) * ∑ b ∈ unitsBelow r, phase r h b
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  exact Finset.sum_congr rfl (fun x _ => phase_pair q r h x.1 x.2 hq hr)

end GoldbachExplicitModeledMajor.RamanujanCRT
namespace GoldbachExplicitModeledMajor.RamanujanPower
open Finset

theorem primePower :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let ram := fun (q h : ℕ) => Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q)) (fun a => E ((h:ℝ)*(a:ℝ)/(q:ℝ))); ∀ p j h, Nat.Prime p → ram (p^(j+1)) h = (if p^(j+1) ∣ h then ((p^(j+1):ℕ):ℂ) else 0) - (if p^j ∣ h then ((p^j:ℕ):ℂ) else 0) := by
  intro E ram p j h hp
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ range q, E ((h:ℝ) * a / q) = if q ∣ h then (q:ℂ) else 0 := by
    let : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a ha
          exact mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
            ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          dsimp [E]
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (range m).image (fun b => p * b)
  have hsub : mult ⊆ range (p^(j+1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hp.pos
  have hfilter : (range (p^(j+1))).filter (fun a => Nat.Coprime a (p^(j+1))) =
      range (p^(j+1)) \ mult := by
    rw [sdiff_eq_filter]
    apply filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply mem_image.mpr
      refine ⟨b, mem_range.mpr ?_, rfl⟩
      rw [mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, E ((h:ℝ)*a/(p^(j+1):ℕ)) =
      ∑ b ∈ range m, E ((h:ℝ)*b/m) := by
    rw [show mult = (range m).image (fun b => p * b) from rfl,
      sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  change ∑ a ∈ (range (p^(j+1))).filter _, E ((h:ℝ)*a/(p^(j+1):ℕ)) = _
  rw [hfilter, ← full _ (pow_pos hp.pos (j+1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

end GoldbachExplicitModeledMajor.RamanujanPower

namespace GoldbachExplicitModeledMajor

open Finset
open scoped ComplexConjugate
noncomputable section

def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * a / q)

theorem ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := RamanujanCRT.crt q r h hq hr hc

theorem ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := RamanujanPower.primePower p j h hp

theorem ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, phase]

theorem ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower p 0 h hp

private theorem ram_unit_power {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

def localCoefficient (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

def coefficient (q n : ℕ) : ℂ := (ram q 1 / (q.totient : ℂ)) ^ 2 * conj (ram q n)

theorem coefficient_one (n : ℕ) : coefficient 1 n = 1 := by simp [coefficient, ram_one]

theorem coefficient_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (n : ℕ) :
    coefficient (q * r) n = coefficient q n * coefficient r n := by
  unfold coefficient
  rw [ram_mul hq hr hc, ram_mul hq hr hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

theorem coefficient_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coefficient p n = (localCoefficient p n : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [coefficient, ram_prime hp, ram_prime hp, ite_eq_right hone, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ n <;> simp [localCoefficient, hd] <;> field_simp

theorem coefficient_higher_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    coefficient (p ^ (k + 2)) n = 0 := by
  have h := ram_unit_power hp (k + 1) 1 (by simp)
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at h
  simp [coefficient, h]

end
end GoldbachExplicitModeledMajor

namespace GoldbachExplicitModeledMajor

open Finset

noncomputable section
theorem coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

theorem coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]


end
end GoldbachExplicitModeledMajor

/- These auxiliary arithmetic facts were supplied as the user-verified
   ExceptionalSquarePrefix and project-coefficient fragments. -/
namespace ExceptionalSquarePrefix

open Finset

private noncomputable def localWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

private noncomputable def ratio (j : ℕ) : ℝ := 1 + 1 / ((j : ℝ) + 3)

private theorem ratio_ge_one (j : ℕ) : 1 ≤ ratio j := by
  unfold ratio
  exact le_add_of_nonneg_right (by positivity)

private theorem localWeight_step (j : ℕ) :
    (1 + localWeight (2 * (j + 1) + 3)) * ratio (j + 1) ≤ ratio j := by
  let x : ℝ := j
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h : (1 + 1 / (2 * x + 4) ^ 2) * (1 + 1 / (x + 4)) ≤
      1 + 1 / (x + 3) := by
    have hd : 0 < (2 * x + 4) ^ 2 * (x + 4) * (x + 3) := by positivity
    apply (le_of_mul_le_mul_right ?_ hd)
    field_simp
    ring_nf
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx]
  simpa only [localWeight, ratio, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show (2 : ℝ) * ((j : ℝ) + 1) + 3 - 1 = 2 * (j : ℝ) + 4 by ring,
    show (j : ℝ) + 1 + 3 = (j : ℝ) + 4 by ring] using h

private theorem tail_product_le (N : ℕ) :
    (∏ j ∈ range N, (1 + localWeight (2 * (j + 1) + 3))) * ratio N ≤ 4 / 3 := by
  induction N with
  | zero => norm_num [ratio]
  | succ N ih =>
      rw [prod_range_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (localWeight_step N) ?_).trans ih
      exact prod_nonneg fun j _ => by unfold localWeight; positivity

private theorem full_product_le (N : ℕ) :
    ∏ j ∈ range N, (1 + localWeight (2 * j + 3)) ≤ (5 / 3 : ℝ) := by
  cases N with
  | zero => norm_num
  | succ N =>
      rw [prod_range_succ']
      have htail : (∏ j ∈ range N, (1 + localWeight (2 * (j + 1) + 3))) ≤ 4 / 3 := by
        apply le_trans _ (tail_product_le N)
        apply le_mul_of_one_le_right _ (ratio_ge_one N)
        exact prod_nonneg fun j _ => by unfold localWeight; positivity
      norm_num [localWeight] at *
      linarith

/-- The finite Euler product of the absolute bad-prime weights is uniformly below two. -/
theorem odd_euler_product_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, 3 ≤ p ∧ Odd p) :
    ∏ p ∈ P, (1 + localWeight p) ≤ (5 / 3 : ℝ) := by
  let index (p : ℕ) := (p - 3) / 2
  have hindex (p) (hp : p ∈ P) : 2 * index p + 3 = p := by
    obtain ⟨h₁, h₂⟩ := hP p hp
    rcases h₂ with ⟨k, hk⟩
    dsimp [index]
    omega
  have hinj : Set.InjOn index ↑P := by
    intro p hp q hq he
    rw [← hindex p hp, ← hindex q hq, he]
  let N := (P.image index).sup id + 1
  have hsubset : P.image index ⊆ range N := by
    intro j hj
    apply mem_range.mpr
    have h := Finset.le_sup (f := id) hj
    exact Nat.lt_succ_of_le h
  calc
    _ = ∏ j ∈ P.image index, (1 + localWeight (2 * j + 3)) := by
      rw [prod_image hinj]
      exact prod_congr rfl fun p hp => by rw [hindex p hp]
    _ ≤ ∏ j ∈ range N, (1 + localWeight (2 * j + 3)) :=
      prod_le_prod_of_subset_of_one_le₀ hsubset (fun _ _ => by unfold localWeight; positivity)
        fun _ _ _ => le_add_of_nonneg_right (by unfold localWeight; positivity)
    _ ≤ 5 / 3 := full_product_le N

/-- Any selection of bad-prime products that contains the empty product has
positive total signed weight. This holds even if the selection drops arbitrary
nonempty products. -/
theorem signed_bad_sum_lower (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p ∧ Odd p)
    (T : Finset (Finset ℕ)) (hT : T ⊆ P.powerset) (hEmpty : ∅ ∈ T) :
    (1 / 3 : ℝ) ≤ ∑ s ∈ T, ∏ p ∈ s, -localWeight p := by
  let V := T.erase ∅
  let a (s : Finset ℕ) : ℝ := ∏ p ∈ s, localWeight p
  have hWeight (p : ℕ) : 0 ≤ localWeight p := by unfold localWeight; positivity
  have hnonneg (s) : 0 ≤ a s := prod_nonneg fun p _ => by unfold localWeight; positivity
  have hSubset : V ⊆ P.powerset.erase ∅ := fun s hs =>
    mem_erase.mpr ⟨(mem_erase.mp hs).1, hT (mem_erase.mp hs).2⟩
  have hRest : (∑ s ∈ V, a s) ≤ 2 / 3 := by
    have h := sum_le_sum_of_subset_of_nonneg hSubset (fun s _ _ => hnonneg s)
    have hTotal : (∑ s ∈ P.powerset.erase ∅, a s) + 1 ≤ 5 / 3 := by
      have he : (∑ s ∈ P.powerset.erase ∅, a s) + 1 = ∑ s ∈ P.powerset, a s := by
        simp [a]
      rw [he, ← prod_one_add]
      exact odd_euler_product_le P hP
    linarith
  have hLower : -(∑ s ∈ V, a s) ≤ ∑ s ∈ V, ∏ p ∈ s, -localWeight p := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro s _
    have he : |∏ p ∈ s, -localWeight p| = a s := by
      simp only [abs_prod, abs_neg, abs_of_nonneg (hWeight _), a]
    rw [← he]
    exact neg_abs_le _
  have hSplit : (∑ s ∈ V, ∏ p ∈ s, -localWeight p) + 1 =
      ∑ s ∈ T, ∏ p ∈ s, -localWeight p := by
    simpa [V] using (sum_erase_add (s := T) (fun s => ∏ p ∈ s, -localWeight p) hEmpty)
  linarith

/-- The signed product over bad primes remains positive inside each good-prime
fiber of a coprime squarefree prefix. -/
theorem grouped_prefix_nonneg (G B : Finset ℕ) (hB : ∀ p ∈ B, 3 ≤ p ∧ Odd p)
    (X : ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ G, 0 ≤ w p) :
    0 ≤ ∑ g ∈ G.powerset.filter (fun g => (∏ p ∈ g, p) ≤ X),
      (∏ p ∈ g, w p) *
        ∑ b ∈ B.powerset.filter (fun b => (∏ p ∈ g, p) * (∏ p ∈ b, p) ≤ X),
          ∏ p ∈ b, -localWeight p := by
  classical
  apply sum_nonneg
  intro g hg
  refine mul_nonneg (prod_nonneg fun p hp => hw p ((mem_powerset.mp (mem_filter.mp hg).1) hp)) ?_
  refine le_trans (by norm_num : (0 : ℝ) ≤ 1 / 3) (signed_bad_sum_lower B hB _ (filter_subset ..) ?_)
  exact mem_filter.mpr ⟨empty_mem_powerset B, by simpa using (mem_filter.mp hg).2⟩

/-- Reassemble the good and bad primes before applying the signed prefix bound. -/
theorem disjoint_prefix_nonneg (G B : Finset ℕ) (hGB : Disjoint G B)
    (hG : ∀ p ∈ G, 1 ≤ p) (hB : ∀ p ∈ B, 3 ≤ p ∧ Odd p) (X : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ G, 0 ≤ w p) (hneg : ∀ p ∈ B, w p = -localWeight p) :
    0 ≤ ∑ s ∈ (G ∪ B).powerset.filter (fun s => (∏ p ∈ s, p) ≤ X),
      ∏ p ∈ s, w p := by
  classical
  let T := (G ∪ B).powerset.filter (fun s => (∏ p ∈ s, p) ≤ X)
  let A := G.powerset.filter (fun s => (∏ p ∈ s, p) ≤ X)
  have hTo (s) (hs : s ∈ T) : s ∩ G ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
    refine le_trans (prod_le_prod_of_subset_of_one_le inter_subset_left ?_) (mem_filter.mp hs).2
    intro p hp _
    rcases mem_union.mp (mem_powerset.mp (mem_filter.mp hs).1 hp) with hh | hh
    · exact hG p hh
    · exact (by decide : 1 ≤ 3).trans (hB p hh).1
  rw [← sum_fiberwise_of_maps_to hTo (fun s => ∏ p ∈ s, w p)]
  have hEq (g) (hg : g ∈ A) :
      (∑ s ∈ T.filter (fun s => s ∩ G = g), ∏ p ∈ s, w p) =
      (∏ p ∈ g, w p) *
        ∑ b ∈ B.powerset.filter (fun b => (∏ p ∈ g, p) * (∏ p ∈ b, p) ≤ X),
          ∏ p ∈ b, -localWeight p := by
    have hgsub := mem_powerset.mp (mem_filter.mp hg).1
    rw [mul_sum]
    symm
    apply sum_bij' (fun b _ => g ∪ b) (fun s _ => s \ G)
    · intro b hb
      have hbsub := mem_powerset.mp (mem_filter.mp hb).1
      have hgb := hGB.mono hgsub hbsub
      have hgb_inter : (g ∪ b) ∩ G = g := by
        ext p
        constructor
        · intro hp
          rcases mem_union.mp (mem_inter.mp hp).1 with h | h
          · exact h
          · exact False.elim (disjoint_left.mp hGB (mem_inter.mp hp).2 (hbsub h))
        · exact fun hp => mem_inter.mpr ⟨mem_union_left _ hp, hgsub hp⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, hgb_inter⟩
      · exact union_subset_union hgsub hbsub
      · rw [prod_union hgb]
        exact (mem_filter.mp hb).2
    · intro s hs
      rcases mem_filter.mp hs with ⟨hT, hg'⟩
      have hSub := mem_powerset.mp (mem_filter.mp hT).1
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        exact (mem_union.mp (hSub (mem_sdiff.mp hp).1)).resolve_left (mem_sdiff.mp hp).2
      · rw [← hg', ← prod_union (disjoint_sdiff_inter s G).symm, union_comm, sdiff_union_inter]
        exact (mem_filter.mp hT).2
    · intro b hb
      have hbsub := mem_powerset.mp (mem_filter.mp hb).1
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact False.elim (hn (hgsub h))
        · exact h
      · exact fun h => ⟨Or.inr h, fun hp => disjoint_left.mp hGB hp (hbsub h)⟩
    · intro s hs
      rw [← (mem_filter.mp hs).2, union_comm, sdiff_union_inter]
    · intro b hb
      have hbsub := mem_powerset.mp (mem_filter.mp hb).1
      rw [prod_union (hGB.mono hgsub hbsub)]
      exact congrArg (fun y => (∏ p ∈ g, w p) * y)
        (prod_congr rfl fun p hp => (hneg p (hbsub hp)).symm)
  rw [sum_congr rfl hEq]
  exact grouped_prefix_nonneg G B hB X w hw

/-- The prime factors in the squarefree Ramanujan coefficient divided by
the square of the totient. -/
noncomputable def localRamanujanWeight (n p : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -localWeight p

/-- A coprimality restriction on the denominator preserves every prefix's
nonnegativity for positive even targets. This is the arithmetic sum left after
factoring out the primitive conductor from an exceptional square term. -/
theorem coprime_squarefree_prefix_nonneg (n d X : ℕ) (hn : Even n) :
    0 ≤ ∑ m ∈ (Icc 1 X).filter (fun m => Squarefree m ∧ Nat.Coprime m d),
      ∏ p ∈ m.primeFactors, localRamanujanWeight n p := by
  classical
  let P := (Icc 1 X).filter (fun p => p.Prime ∧ p.Coprime d)
  let G := P.filter (· ∣ n)
  let B := P.filter (fun p => ¬p ∣ n)
  have hP (p) (hp : p ∈ P) : 1 ≤ p ∧ p ≤ X ∧ p.Prime ∧ p.Coprime d := by
    rcases mem_filter.mp hp with ⟨hp, hprime, hcop⟩
    exact ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2, hprime, hcop⟩
  have hPG : G ∪ B = P := filter_union_filter_not_eq _ _
  have hPr (s : Finset ℕ) (h : s ⊆ P) (p) (hp : p ∈ s) : p.Prime := (hP p (h hp)).2.2.1
  have hgb : Disjoint G B := disjoint_filter_filter_not P P (· ∣ n)
  have hPsum : 0 ≤ ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ X),
      ∏ p ∈ s, localRamanujanWeight n p := by
    rw [← hPG]
    refine disjoint_prefix_nonneg G B hgb (fun p hp => (hP p (mem_filter.mp hp).1).1)
      (fun p hp => ?_) X _ (fun p hp => ?_) (fun p hp => ?_)
    · have hprime := (hP p (mem_filter.mp hp).1).2.2.1
      have hne : p ≠ 2 := fun hp2 => (mem_filter.mp hp).2 (hp2 ▸ even_iff_two_dvd.mp hn)
      exact ⟨by have := hprime.two_le; omega, hprime.odd_of_ne_two hne⟩
    · have hprime := (hP p (mem_filter.mp hp).1).2.2.1
      have hpR : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      rw [localRamanujanWeight, ite_eq_left (mem_filter.mp hp).2]
      exact div_nonneg (by norm_num) (sub_nonneg.mpr hpR.le)
    · exact ite_eq_right (mem_filter.mp hp).2
  refine hPsum.trans_eq ?_
  refine sum_nbij' (fun s => ∏ p ∈ s, p) (fun m => m.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hsP := mem_powerset.mp (mem_filter.mp hs).1
    have hPos : 0 < ∏ p ∈ s, p := prod_pos fun p hp => (hPr s hsP p hp).pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hPos, (mem_filter.mp hs).2⟩, ?_, ?_⟩
    · apply squarefree_prod_of_pairwise_isCoprime
      · intro a ha b hb hab
        exact Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hPr s hsP a ha) (hPr s hsP b hb)).mpr hab)
      · exact fun p hp => (hPr s hsP p hp).squarefree
    · exact Nat.coprime_prod_left_iff.mpr fun p hp => (hP p (hsP hp)).2.2.2
  · intro m hm
    obtain ⟨hI, hsq, hcop⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.pos,
        (Nat.le_of_dvd (mem_Icc.mp hI).1 hdvd).trans (mem_Icc.mp hI).2⟩,
        hprime, hcop.of_dvd_left hdvd⟩
    · rw [Nat.prod_primeFactors_of_squarefree hsq]
      exact (mem_Icc.mp hI).2
  · intro s hs
    exact Nat.primeFactors_prod (hPr s (mem_powerset.mp (mem_filter.mp hs).1))
  · intro m hm
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.1
  · intro s hs
    rw [Nat.primeFactors_prod (hPr s (mem_powerset.mp (mem_filter.mp hs).1))]

end ExceptionalSquarePrefix

namespace ExceptionalSquarePrefix

open Finset

/-- The primitive Gauss square extracts the parity sign of a real character. -/
theorem real_primitive_gauss_square {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hPrimitive : χ.IsPrimitive) (hReal : χ⁻¹ = χ) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (d : ℂ) := by
  let τ := gaussSum χ ZMod.stdAddChar
  have hConj : τ = χ (-1) * starRingEnd ℂ τ := by
    simpa only [hReal] using gaussSum_inv_eq_conj χ ZMod.stdAddChar
  have hNorm : ‖τ‖ = Real.sqrt (d : ℝ) := DirichletCharacter.norm_gaussSum_stdAddChar hPrimitive
  change τ ^ 2 = χ (-1) * (d : ℂ)
  calc
    τ ^ 2 = τ * τ := pow_two τ
    _ = τ * (χ (-1) * starRingEnd ℂ τ) := congrArg (fun z => τ * z) hConj
    _ = χ (-1) * (τ * starRingEnd ℂ τ) := by ring
    _ = _ := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hNorm,
        Real.sq_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]

/-- The coprime prefix is nonnegative for the exact Ramanujan coefficient
already used in the project's skirt model. -/
theorem project_coefficient_prefix_nonneg (n d X : ℕ) (hEven : Even n) :
    0 ≤ ∑ m ∈ (Icc 1 X).filter (fun m => Nat.Coprime m d),
      (GoldbachExplicitModeledMajor.coefficient m n).re := by
  classical
  have hTerm (m : ℕ) (hm : m ∈ (Icc 1 X).filter (fun m => Nat.Coprime m d)) :
      (GoldbachExplicitModeledMajor.coefficient m n).re =
        if Squarefree m then ∏ p ∈ m.primeFactors, localRamanujanWeight n p else 0 := by
    have hPos : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    by_cases hSquare : Squarefree m
    · rw [ite_eq_left hSquare]
      have h := GoldbachExplicitModeledMajor.coefficient_prime_product n m.primeFactors
        (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      rw [Nat.prod_primeFactors_of_squarefree hSquare] at h
      simpa only [GoldbachExplicitModeledMajor.localCoefficient, localRamanujanWeight,
        localWeight, Complex.ofReal_re] using congrArg Complex.re h
    · simp [hSquare, GoldbachExplicitModeledMajor.coefficient_not_squarefree n hPos hSquare]
  rw [sum_congr rfl hTerm, ← sum_filter, filter_filter]
  simpa only [and_comm] using coprime_squarefree_prefix_nonneg n d X hEven

end ExceptionalSquarePrefix

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor
noncomputable section

private theorem coprime_prod_factors {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ r∈s, r.Prime) (hps : p∉s) : p.Coprime (∏ r∈s, r) :=
  Nat.coprime_prod_right_iff.mpr (fun r hr => (Nat.coprime_primes hp (hs r hr)).mpr (fun e => hps (e ▸ hr)))

theorem coeff_norm_le (q n : ℕ) (hq : 0<q) :
    ‖coefficient q n‖ ≤ 1/(q.totient:ℝ) := by
  by_cases hsf : Squarefree q
  · suffices H : ∀ s : Finset ℕ, (∀ p∈s, p.Prime) →
        ‖coefficient (∏ p∈s, p) n‖ ≤ 1/((∏ p∈s, p).totient:ℝ) by
      simpa only [Nat.prod_primeFactors_of_squarefree hsf] using H q.primeFactors
        (fun _ h => Nat.prime_of_mem_primeFactors h)
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coefficient_one]
    | @insert p s hp ih =>
      intro hs
      have hprime := hs p (mem_insert_self ..)
      have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
      have hc := coprime_prod_factors hprime hs' hp
      have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).pos
      rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,Nat.cast_mul,norm_mul,
        coefficient_prime hprime, Complex.norm_real,Real.norm_eq_abs]
      have hR : (2:ℝ)≤p := by exact_mod_cast hprime.two_le
      have hp1 : 0≤(p:ℝ)-1 := by linarith
      have hf : |localCoefficient p n| ≤ 1/(p.totient:ℝ) := by
        rw [Nat.totient_prime hprime,Nat.cast_sub hprime.one_le,Nat.cast_one]
        dsimp [localCoefficient]
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_neg,abs_of_nonneg (by positivity)]
          apply one_div_le_one_div_of_le (by linarith)
          nlinarith [mul_nonneg (show 0≤(p:ℝ)-1 by linarith) (show 0≤(p:ℝ)-2 by linarith)]
      exact (mul_le_mul hf (ih hs') (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [coefficient_not_squarefree n hq hsf, norm_zero]; positivity

theorem coeff_bad_prime (p r n : ℕ) (hp : p.Prime) (hpn : ¬p∣n) (hr : 0<r) :
    ‖coefficient (p*r) n‖ ≤ 1/((p:ℝ)-1)^2 * (1/(r.totient:ℝ)) := by
  by_cases hc : p.Coprime r
  · rw [coefficient_mul hp.pos hr hc,norm_mul,coefficient_prime hp,Complex.norm_real,Real.norm_eq_abs,
      localCoefficient,if_neg hpn,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (coeff_norm_le r n hr) (by positivity)
  · have hpr : p∣r := by simpa [hp.coprime_iff_not_dvd] using hc
    have hsf : ¬Squarefree (p*r) := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp h p hp (Nat.mul_dvd_mul_left _ hpr)
    rw [coefficient_not_squarefree n (Nat.mul_pos hp.pos hr) hsf,norm_zero]
    positivity

theorem good_product {s : Finset ℕ} {n : ℕ} (hs : ∀ p∈s, p.Prime ∧ p∣n) :
    coefficient (∏ p∈s, p) n = ((1/((∏ p∈s, p).totient:ℝ):ℝ):ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := (hs p (mem_insert_self ..)).1
    have hpn := (hs p (mem_insert_self ..)).2
    have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
    have hc := coprime_prod_factors hprime (fun r hr => (hs' r hr).1) hp
    have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).1.pos
    rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,ih hs',coefficient_prime hprime,
      localCoefficient,if_pos hpn,Nat.totient_prime hprime,Nat.cast_mul,Nat.cast_sub hprime.one_le,Nat.cast_one,←Complex.ofReal_mul]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring

theorem bad_product {s : Finset ℕ} {n : ℕ} (hs : ∀ p∈s, p.Prime ∧ ¬p∣n) :
    coefficient (∏ p∈s, p) n =
      (((ArithmeticFunction.moebius (∏ p∈s, p):ℝ)/((∏ p∈s, p).totient:ℝ)^2:ℝ):ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := (hs p (mem_insert_self ..)).1
    have hpn := (hs p (mem_insert_self ..)).2
    have hs' (r : ℕ) (hr : r∈s) := hs r (mem_insert_of_mem hr)
    have hc := coprime_prod_factors hprime (fun r hr => (hs' r hr).1) hp
    have hpos : 0<∏ r∈s, r := prod_pos fun i hi => (hs' i hi).1.pos
    rw [prod_insert hp,coefficient_mul hprime.pos hpos hc,Nat.totient_mul hc,ih hs',coefficient_prime hprime,
      localCoefficient,if_neg hpn,Nat.totient_prime hprime,Nat.cast_mul,Nat.cast_sub hprime.one_le,Nat.cast_one,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,ArithmeticFunction.moebius_apply_prime hprime,←Complex.ofReal_mul]
    push_cast
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring

theorem coefficient_factorization (q n : ℕ) (hsq : Squarefree q) (hn : 0<n) :
    ∃ d m : ℕ, q=d*m ∧ d∣n ∧ m.Coprime n ∧
      coefficient q n = (((ArithmeticFunction.moebius m:ℝ)/((d.totient:ℝ)*(m.totient:ℝ)^2):ℝ):ℂ) := by
  classical
  let G := q.primeFactors.filter (fun p => p∣n)
  let B := q.primeFactors \ G
  let d := ∏ p∈G, p
  let m := ∏ p∈B, p
  have hG (p : ℕ) (hp : p∈G) : p.Prime ∧ p∣n := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1,h2⟩
  have hB (p : ℕ) (hp : p∈B) : p.Prime ∧ ¬p∣n := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h1,fun hd => h2 (mem_filter.mpr ⟨h1,hd⟩)⟩
  have hqm : q=d*m := by
    have h := Finset.prod_sdiff (f:=id) (s₁:=G) (s₂:=q.primeFactors) (Finset.filter_subset ..)
    simpa [d,m,B,Nat.prod_primeFactors_of_squarefree hsq,mul_comm] using h.symm
  have hdn : d∣n := by
    have hsub : G ⊆ n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(hG p hp).1,(hG p hp).2,hn.ne'⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset G n.primeFactors id hsub) (Nat.prod_primeFactors_dvd n)
  have hmn : m.Coprime n := Nat.coprime_prod_left_iff.mpr fun p hp => (hB p hp).1.coprime_iff_not_dvd.mpr (hB p hp).2
  refine ⟨d,m,hqm,hdn,hmn,?_⟩
  rw [hqm,coefficient_mul (prod_pos (fun p hp => (hG p hp).1.pos)) (prod_pos (fun p hp => (hB p hp).1.pos))
    (hmn.of_dvd_right hdn).symm, show coefficient d n = _ from good_product hG,
    show coefficient m n = _ from bad_product hB,←Complex.ofReal_mul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring
end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction GoldbachExplicitModeledMajor
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def smooth (n k : ℕ) : Prop := ∀ p ∈ k.primeFactors, p∣n
instance smoothDec (n k : ℕ) : Decidable (smooth n k) := by unfold smooth; infer_instance

def g (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k=0 then 0 else if smooth n k then 1 else 0,by simp⟩

@[simp] theorem g_one (n : ℕ) : g n 1=1 := by simp [g,smooth]
theorem g_mul (n a b : ℕ) : g n (a*b)=g n a*g n b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hs : smooth n (a*b) ↔ smooth n a ∧ smooth n b := by
    simp only [smooth,Nat.primeFactors_mul ha hb,mem_union]
    constructor
    · intro h; exact ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨x,y⟩ p (h|h)
      · exact x p h
      · exact y p h
  simp only [g,coe_mk, mul_ne_zero ha hb,ha,hb,ite_false]
  by_cases h1 : smooth n a <;> by_cases h2 : smooth n b <;> simp [hs,h1,h2]
theorem g_mult (n : ℕ) : IsMultiplicative (g n) := ⟨g_one n, fun {_ _} _ => g_mul n _ _⟩
theorem g_prime (n p : ℕ) (hp : p.Prime) : g n p=if p∣n then 1 else 0 := by
  simp [g,smooth,hp.ne_zero,hp.primeFactors]

def F (n : ℕ) : ArithmeticFunction ℝ := ⟨fun q => (q:ℝ)*(coefficient q n).re,by simp⟩

theorem coeff_real {q : ℕ} (hq : 0<q) (n : ℕ) : coefficient q n = (((coefficient q n).re:ℝ):ℂ) := by
  by_cases hsf : Squarefree q
  · have he := coefficient_prime_product n q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hsf] at he
    rw [he]; rfl
  · rw [coefficient_not_squarefree n hq hsf]; simp
theorem F_mult (n : ℕ) : IsMultiplicative (F n) := by
  refine ⟨by simp [F,coefficient_one],fun {a b} hab => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hzero : (coefficient a n).im=0 := by rw [coeff_real ha.bot_lt n]; rfl
  simp [F,coefficient_mul ha.bot_lt hb.bot_lt hab,Complex.mul_re,hzero]
  ring
theorem F_prime (n p : ℕ) (hp : p.Prime) : F n p=(p:ℝ)*localCoefficient p n := by simp [F,coefficient_prime hp]
theorem F_higher (n p j : ℕ) (hp : p.Prime) : F n (p^(j+2))=0 := by simp [F,coefficient_higher_power hp j n]

def invG (n : ℕ) : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) (g n)
def h (n : ℕ) : ArithmeticFunction ℝ := invG n * F n

theorem h_mult (n : ℕ) : IsMultiplicative (h n) :=
  (isMultiplicative_moebius.intCast.pmul (g_mult n)).mul (F_mult n)

theorem inverse_id (n : ℕ) : g n * invG n = 1 := by
  ext k
  have heq : (g n*invG n) k = g n k * (((ζ : ArithmeticFunction ℝ)*μ) k) := by
    simp only [ArithmeticFunction.mul_apply,Finset.mul_sum,invG,pmul_apply]
    apply Finset.sum_congr rfl
    intro ab hab
    have h0 : 0<ab.1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hab)
    have hG : g n k=g n ab.1*g n ab.2 := (Nat.mem_divisorsAntidiagonal.mp hab).1 ▸ g_mul n ab.1 ab.2
    rw [hG]
    simp [zeta_apply,h0.ne']; ring
  rw [heq,coe_zeta_mul_coe_moebius]
  by_cases hk : k=1 <;> simp [ArithmeticFunction.one_apply,hk]
theorem convolution (n : ℕ) : F n = g n*h n := by rw [h,←mul_assoc,inverse_id,one_mul]

theorem h_prime_recurrence (n p j : ℕ) (hp : p.Prime) :
    h n (p^(j+1))=F n (p^(j+1))-g n p*F n (p^j) := by
  let q := p^(j+1)
  have hq : q≠0 := pow_ne_zero _ hp.ne_zero
  let v := fun d : ℕ => invG n d * F n (q/d)
  have hv : h n q = ∑ d ∈ q.divisors, v d := by
    rw [h,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b : ℕ => invG n a * F n b)]
  have h1 : ({1,p}:Finset ℕ) ⊆ q.divisors := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hq⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by omega),hq⟩
  have hsum : ∑ d ∈ q.divisors,v d = ∑ d ∈ ({1,p}:Finset ℕ),v d := by
    symm; apply sum_subset h1
    intro d hd hn
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
    by_cases hi0 : i=0
    · exfalso; apply hn; simp [he,hi0]
    by_cases hi1 : i=1
    · exfalso; apply hn; simp [he,hi1]
    have hm : μ d=0 := by rw [he, moebius_apply_prime_pow hp hi0,if_neg hi1]
    simp [v,invG,pmul_apply,intCoe_apply,hm]
  have hdiv : q/p=p^j := by dsimp [q]; rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
  change h n q = _
  rw [hv,hsum,Finset.sum_insert (by simpa using hp.ne_one.symm : (1:ℕ)∉({p}:Finset ℕ)),Finset.sum_singleton]
  simp [v,invG,pmul_apply,intCoe_apply,moebius_apply_prime hp,hdiv,q]
  ring

theorem h_prime (n p : ℕ) (hp : p.Prime) : h n p =
    if p∣n then 1/((p:ℝ)-1) else -(p:ℝ)/((p:ℝ)-1)^2 := by
  have he := h_prime_recurrence n p 0 hp
  have he1 : F n 1=1 := (F_mult n).map_one
  simp only [Nat.zero_add,pow_one,pow_zero,he1,F_prime n p hp,g_prime n p hp,mul_one] at he
  rw [he]; dsimp [localCoefficient]
  have hr1 : (p:ℝ)-1≠0 := by
    have ht : (2:ℝ)≤p := by exact_mod_cast hp.two_le
    linarith
  split_ifs <;> field_simp <;> ring
theorem h_square (n p : ℕ) (hp : p.Prime) : h n (p^2) =
    if p∣n then -(p:ℝ)/((p:ℝ)-1) else 0 := by
  have he := h_prime_recurrence n p 1 hp
  rw [F_higher n p 0 hp,pow_one,g_prime n p hp,F_prime n p hp] at he
  rw [he]; dsimp [localCoefficient]; split_ifs <;> ring
theorem h_cube (n p j : ℕ) (hp : p.Prime) : h n (p^(j+3))=0 := by
  have he := h_prime_recurrence n p (j+2) hp
  rw [F_higher n p j hp,show j+2+1=(j+1)+2 by omega,F_higher n p (j+1) hp] at he
  simpa [show j+2+1=j+3 by omega] using he

end
end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

private theorem pairPos {q : ℕ} {v : ℕ × ℕ} (hv : v ∈ q.divisorsAntidiagonal) : 0<v.1 ∧ 0<v.2 :=
  ⟨Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hv),
   Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hv)⟩

theorem unpair (U : ℕ) (F : ℕ×ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ q ∈ Icc 1 U, ∑ v ∈ q.divisorsAntidiagonal, F v) ≤
      ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b) := by
  classical
  let S := Icc 1 U
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro h; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp h).2,by omega⟩
  calc
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), F v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), F v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ v ∈ S ×ˢ S, F v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ => hF v)
    _ = _ := Finset.sum_product _ _ _

theorem invSquares (U : ℕ) : (∑ k ∈ Icc 1 U, ((k:ℝ)^2)⁻¹) ≤ 2 := by
  rcases U with _ | u
  · simp
  · have hUU : 1≤u+1 := by omega
    have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : 1 ≠ 0) hUU
    rw [← Finset.sum_Ioc_add_eq_sum_Icc hUU]
    norm_num at H ⊢
    linarith [show 0 ≤ ((u:ℝ)+1)⁻¹ by positivity]

theorem scaledInvSquares (X v U : ℕ) (hv : 0<v) :
    (X:ℝ) * (∑ k ∈ Icc 1 U, if X<v*k then ((k:ℝ)^2)⁻¹ else 0) ≤ 2*v := by
  by_cases h : X<v
  · have hc : (∑ k ∈ Icc 1 U, if X<v*k then ((k:ℝ)^2)⁻¹ else 0) ≤ 2 :=
      (sum_le_sum fun k _ => by split_ifs <;> first | rfl | positivity).trans (invSquares U)
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by exact_mod_cast (by omega : X*2 ≤ 2*v))
  have hm : 0<X/v := Nat.div_pos (by omega) hv
  have he : ∑ k ∈ Icc 1 U, (if X<v*k then ((k:ℝ)^2)⁻¹ else 0) =
      ∑ k ∈ Ioc (X/v) U, ((k:ℝ)^2)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter,mem_Icc,mem_Ioc,Nat.div_lt_iff_lt_mul hv]
    constructor <;> rintro h
    · exact ⟨by simpa [mul_comm] using h.2,h.1.2⟩
    · exact ⟨⟨by cases k <;> simp_all, h.2⟩,by simpa [mul_comm] using h.1⟩
  rw [he]
  by_cases hU : X/v≤U
  · have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) hm.ne' hU
    have hc := H.trans (sub_le_self _ (by positivity))
    have hlim := Nat.div_add_mod X v
    have hmod := Nat.mod_lt X hv
    have hle : X ≤ 2*v*(X/v) := by nlinarith only [hlim,hmod,Nat.mul_le_mul_left v hm]
    have hr : 0<((X/v:ℕ):ℝ) := by exact_mod_cast hm
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0≤(X:ℝ))).trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ hr]
    exact_mod_cast hle
  · simp [Finset.Ioc_eq_empty_of_le (by omega : U≤X/v)]

theorem totient_series (U : ℕ) : (∑ q ∈ Icc 1 U, 1/((q:ℝ)*q.totient)) ≤ 4 := by
  let F := fun ab : ℕ×ℕ => ((ab.1:ℝ)^2)⁻¹ * ((ab.2:ℝ)^2)⁻¹
  calc
    _ ≤ ∑ q ∈ Icc 1 U, ∑ ab ∈ q.divisorsAntidiagonal, F ab := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      have hφ := Nat.totient_pos.mpr hq0
      have hcount : q ≤ q.divisors.card*q.totient := calc
        _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
        _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd => Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
        _ = _ := by simp
      calc
        _ ≤ (q.divisors.card:ℝ)/(q:ℝ)^2 := by
          have hr : (0:ℝ)<q := by exact_mod_cast hq0
          have hφr : (0:ℝ)<q.totient := by exact_mod_cast hφ
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hc : (q:ℝ)≤q.divisors.card*q.totient := by exact_mod_cast hcount
          nlinarith only [mul_le_mul_of_nonneg_left hc hr.le]
        _ = ∑ ab ∈ q.divisorsAntidiagonal, ((q:ℝ)^2)⁻¹ := by
          rw [Nat.sum_divisorsAntidiagonal (fun _ _ => ((q:ℝ)^2)⁻¹)]; simp [div_eq_mul_inv]
        _ = _ := by
          apply sum_congr rfl; intro ab hab
          dsimp [F]
          rw [←(Nat.mem_divisorsAntidiagonal.mp hab).1,Nat.cast_mul,mul_pow,mul_inv]
    _ ≤ ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b) := unpair U F (by intro x; dsimp [F]; positivity)
    _ = (∑ a ∈ Icc 1 U, ((a:ℝ)^2)⁻¹)^2 := by dsimp [F]; rw [sq,Finset.sum_mul_sum]
    _ ≤ 4 := by
      have h := pow_le_pow_left₀ (by exact sum_nonneg (fun _ _ => by positivity)) (invSquares U) 2
      norm_num at h ⊢; exact h

theorem totient_tail (X v U : ℕ) (hv : 0<v) :
    (X:ℝ)*(∑ q ∈ Icc 1 U, if X<v*q then 1/((q:ℝ)*q.totient) else 0) ≤ 8*v := by
  let F := fun ab : ℕ×ℕ => (1 / ((ab.1:ℝ)^2*ab.1.totient)) *
      (if X<v*ab.1*ab.2 then ((ab.2:ℝ)^2)⁻¹ else 0)
  have hF (x : ℕ×ℕ) : 0≤F x := by dsimp [F]; split_ifs <;> positivity
  have hh (q : ℕ) (hq : q ∈ Icc 1 U) :
      (if X<v*q then 1/((q:ℝ)*q.totient) else 0) ≤ ∑ ab ∈ q.divisorsAntidiagonal, F ab := by
    by_cases h : X<v*q
    · rw [if_pos h]
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0:ℝ)<q := by exact_mod_cast hq0
      have hφR : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have he : ∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ) = (q:ℝ) := by
        exact_mod_cast (by rw [Nat.sum_divisorsAntidiagonal (fun (_ : ℕ) (b : ℕ) => b.totient), Nat.sum_div_divisors]; exact Nat.sum_totient q : ∑ ab ∈ q.divisorsAntidiagonal, ab.2.totient=q)
      calc
        _ = (∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ))/((q:ℝ)^2*q.totient) := by rw [he]; field_simp
        _ = ∑ ab ∈ q.divisorsAntidiagonal, (ab.2.totient:ℝ)/((q:ℝ)^2*q.totient) := Finset.sum_div _ _ _
        _ ≤ _ := by
          apply sum_le_sum
          intro ab hab
          obtain ⟨ha,hb⟩ := pairPos hab
          have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
          have habR : (ab.1:ℝ)*ab.2=q := by exact_mod_cast hprod
          have hφa : (0:ℝ)<ab.1.totient := by exact_mod_cast Nat.totient_pos.mpr ha
          have hbR : (0:ℝ)<ab.2 := by exact_mod_cast hb
          have haR : (0:ℝ)<ab.1 := by exact_mod_cast ha
          have hs := Nat.totient_super_multiplicative ab.1 ab.2
          rw [hprod] at hs
          have hs' : (ab.1.totient:ℝ)*ab.2.totient≤q.totient := by exact_mod_cast hs
          dsimp [F]
          rw [mul_assoc,hprod,if_pos h]
          rw [←habR,mul_pow]
          field_simp
          nlinarith only [hs']
    · rw [if_neg h]; exact sum_nonneg fun ab _ => hF ab
  calc
    _ ≤ (X:ℝ)*(∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 U, F (a,b)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum hh).trans (unpair U F hF)) (by positivity)
    _ = ∑ a ∈ Icc 1 U, (1 / ((a:ℝ)^2*a.totient)) *
        ((X:ℝ) * ∑ b ∈ Icc 1 U, if X<(v*a)*b then ((b:ℝ)^2)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro a _
      dsimp [F]
      rw [←Finset.mul_sum]; ring
    _ ≤ ∑ a ∈ Icc 1 U, 2*(v:ℝ)*(1/((a:ℝ)*a.totient)) := by
      apply sum_le_sum; intro a ha
      have ha0 := (Finset.mem_Icc.mp ha).1
      have hs := scaledInvSquares X (v*a) U (Nat.mul_pos hv ha0)
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0≤1/((a:ℝ)^2*a.totient))).trans_eq ?_
      push_cast
      have haR : (0:ℝ)<a := by exact_mod_cast ha0
      have hφR : (0:ℝ)<a.totient := by exact_mod_cast Nat.totient_pos.mpr ha0
      field_simp
    _ = 2*(v:ℝ)*(∑ a ∈ Icc 1 U, 1/((a:ℝ)*a.totient)) := (Finset.mul_sum ..).symm
    _ ≤ 8*v := by nlinarith only [mul_le_mul_of_nonneg_left (totient_series U) (show 0≤(v:ℝ) by positivity)]

end
end BandTail

end

section

/- The finite phase and Ramanujan identities in this section are adapted from
DFQDZZ's Apache-2.0 proof in goldbach-proofs PR #316,
commit e4ab24712555ae8c2c926adf19d368a9fb392c35. -/
namespace GoldbachExplicitModeledMajor
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem windowPhaseAdd (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem windowConjPhase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Centering the square of the geometric sum makes its phase cancel exactly. -/
theorem windowKernelSquare (n : ℕ) (β : ℝ) :
    kernel n β ^ 2 * phase (-(n : ℝ) * β) = ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) := by
  have hsym : kernel n β * phase (-(n : ℝ) * β) = conj (kernel n β) := by
    unfold kernel
    rw [sum_mul, map_sum]
    calc
      _ = ∑ k ∈ range (n + 1), conj (phase (((n - k : ℕ) : ℝ) * β)) := by
        refine sum_congr rfl fun k hk => ?_
        rw [windowConjPhase, ← windowPhaseAdd, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        congr 1
        ring
      _ = _ := by
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun k => conj (phase ((k : ℝ) * β))) (n + 1))
  calc
    _ = kernel n β * (kernel n β * phase (-(n : ℝ) * β)) := by ring
    _ = _ := by rw [hsym, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem windowRamPower {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow (k : ℕ) : ¬ p ^ (k + 1) ∣ h :=
    fun hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower p j h hp, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

theorem windowRamUnit (q h : ℕ) (hc : h.Coprime q) : ram q h = ram q 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hc' := (Nat.coprime_pow_right_iff (Nat.succ_pos k) h p).mp hc
      rw [windowRamPower hp k h hc', windowRamPower hp k 1 (by simp)]
  | coprime q r hq hr hqr iq ir =>
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [ram_mul (by omega) (by omega) hqr, ram_mul (by omega) (by omega) hqr, iq h₁, ir h₂]

def windowAvg (q a : ℕ) : ℂ := (∑ r ∈ (range q).filter (fun r => r.Coprime q),
  phase ((r:ℝ)*a/q))/(q.totient:ℂ)

private theorem avg_const (q a : ℕ) (ha : a.Coprime q) :
    windowAvg q a = ram q 1/(q.totient:ℂ) := by
  have hm : (∑ r ∈ (range q).filter (fun r => r.Coprime q), phase ((r:ℝ)*a/q)) = ram q a := by
    unfold ram; apply sum_congr rfl; intro r _; congr 1; ring
  rw [windowAvg,hm,windowRamUnit q a ha]

def windowModel (n A B : ℕ) : ℂ :=
  ∑ q ∈ Ioc A B, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    ∫ t in (a:ℝ)/q-width n q..(a:ℝ)/q+width n q,
      (windowAvg q a * kernel n (t-(a:ℝ)/q))^2 * phase (-(n:ℝ)*t)

private theorem windowIntegral (n : ℕ) (c b : ℝ) (z : ℂ) :
    (∫ t in c-b..c+b, (z*kernel n (t-c))^2*phase (-(n:ℝ)*t)) =
      z^2*phase (-(n:ℝ)*c)*(kernelMass n b:ℂ) := by
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => (z*kernel n (t-c))^2*phase (-(n:ℝ)*t)) (a := -b) (b := b) c
  rw [sub_eq_add_neg,← ht]
  calc
    _ = ∫ x in -b..b, (z^2*phase (-(n:ℝ)*c))*((‖kernel n x‖^2:ℝ):ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [add_sub_cancel_left,mul_add,windowPhaseAdd,← windowKernelSquare]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]; rfl

theorem windowModel_re (n A B : ℕ) (hA : 1≤A) :
    (windowModel n A B).re = ∑ q ∈ Ioc A B, (coefficient q n).re * kernelMass n (width n q) := by
  unfold windowModel
  simp_rw [windowIntegral]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro q hq
  have hq' : 1<q := lt_of_le_of_lt hA (mem_Ioc.mp hq).1
  have hrange : (range (q+1)).filter (fun a => a.Coprime q) = (range q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨ha,hc⟩
      have hne : a ≠ q := by
        rintro rfl
        simp [Nat.Coprime] at hc
        omega
      exact ⟨by omega,hc⟩
    · rintro ⟨ha,hc⟩; exact ⟨by omega,hc⟩
  rw [hrange,← sum_mul]
  have hc : (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      windowAvg q a ^ 2 * phase (-(n:ℝ)*((a:ℝ)/q))) = coefficient q n := by
    unfold coefficient ram
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [avg_const _ _ (mem_filter.mp ha).2,windowConjPhase]
    congr 2
    ring
  rw [hc,Complex.mul_re]; simp

end
end GoldbachExplicitModeledMajor

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor MeasureTheory Filter Topology
noncomputable section

private theorem mass_nonneg (n q : ℕ) : 0 ≤ kernelMass n (width n q) := by
  apply intervalIntegral.integral_nonneg
  · linarith only [width_nonneg n q]
  · intro t _; positivity

theorem mass_upper (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    kernelMass n (width n q) ≤ 8*(n:ℝ)*(cutoff n:ℝ)/q := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hK (x : ℝ) : ‖kernel n x‖ ≤ (n:ℝ)+1 := by
    unfold kernel
    exact (norm_sum_le ..).trans (by simp [phase,Complex.norm_exp])
  have hnn := mass_nonneg n q
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(width n q)) (b := width n q)
    (f := fun x : ℝ => ‖kernel n x‖^2) (C := ((n:ℝ)+1)^2) (fun t _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK t) 2)
  change |kernelMass n (width n q)| ≤ _ at h
  rw [abs_of_nonneg hnn,abs_of_nonneg (by linarith only [width_nonneg n q])] at h
  refine h.trans ?_
  unfold width
  have hnpos : (0:ℝ) < n := by linarith
  have hQ : 0 ≤ (cutoff n:ℝ) := by positivity
  have hsq : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ 3*(n:ℝ)+1 by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hsq hQ]

private def bandWeight (n q : ℕ) : ℝ := kernelMass n (width n q)/(q:ℝ)

private theorem weight_mono (n i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : bandWeight n j ≤ bandWeight n i := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hi.trans hij
  have hr : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hw : width n j ≤ width n i := by
    by_cases hn : n=0
    · simp [width,hn]
    · unfold width
      gcongr
  unfold bandWeight
  apply div_le_div₀ (mass_nonneg n i) (kernelMass_mono (width_nonneg n j) hw n) hi' hr

theorem weighted_prefix_lower (A B : ℕ) (f w : ℕ → ℝ) (k : ℝ)
    (hab : A ≤ B) (hk : 0 ≤ k) (hw : ∀ i ≥ A,0 ≤ w i) (hm : ∀ i ≥ A,w (i+1) ≤ w i)
    (hp : ∀ i ≥ A,i ≤ B → -k ≤ ∑ j ∈ Ioc A i,f j) :
    -(k*w A) ≤ ∑ j ∈ Ioc A B,f j*w j := by
  have strong (i : ℕ) (hi : A ≤ i) (hiB : i ≤ B) :
      w i*((∑ j ∈ Ioc A i,f j)+k) ≤ (∑ j ∈ Ioc A i,f j*w j)+k*w A := by
    induction i,hi using Nat.le_induction with
    | base => simp [mul_comm]
    | succ i hi ih =>
      have h := ih (by omega)
      have hmono := hm i hi
      have hx := hp i hi (by omega)
      rw [sum_Ioc_succ_top hi,sum_Ioc_succ_top hi]
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hmono) (show 0 ≤ (∑ j ∈ Ioc A i,f j)+k by linarith)]
  have h := strong B hab le_rfl
  have v := hp B hab le_rfl
  nlinarith only [h,mul_nonneg (hw B hab) (show 0 ≤ (∑ j ∈ Ioc A B, f j)+k by linarith)]

theorem model_from_prefix (n B R : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hprefix : ∀ i ≥ cutoff n,i ≤ R*cutoff n → -(δ*(cutoff n:ℝ)) ≤ ∑ q ∈ Ioc (cutoff n) i, F n q) :
    -((8*δ + 64/(R:ℝ))*(n:ℝ)) ≤ (windowModel n (cutoff n) B).re := by
  let A := cutoff n
  have ha : 1 ≤ A := cutoff_positive n
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hr' : (0:ℝ) < R := by exact_mod_cast hR
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [windowModel_re _ _ _ ha]
  change _ ≤ ∑ q ∈ Ioc A B, _
  by_cases hab : A ≤ B
  · let T := min B (R*A)
    have hT : A ≤ T := le_min hab (by dsimp [A]; nlinarith [Nat.mul_le_mul_right (cutoff n) hR])
    have hind := weighted_prefix_lower A T (F n) (bandWeight n) (δ*(A:ℝ)) hT (by positivity)
      (fun i _ => div_nonneg (mass_nonneg n i) (by positivity)) (fun i hi => weight_mono n _ _ (ha.trans hi) (by omega))
      (fun i hi hmax => hprefix i hi (hmax.trans (min_le_right _ _)))
    have hweight : bandWeight n A ≤ 8*(n:ℝ)/A := by
      have h := mass_upper n A hn ha
      change kernelMass n (width n A) ≤ 8*(n:ℝ)*A/A at h
      rw [mul_div_cancel_right₀ _ ha'.ne'] at h
      exact div_le_div_of_nonneg_right h ha'.le
    have hs : -(8*δ*(n:ℝ)) ≤ ∑ q ∈ Ioc A T, (coefficient q n).re * kernelMass n (width n q) := by
      calc
        _ ≤ -(δ*(A:ℝ)*bandWeight n A) := by
          have h := mul_le_mul_of_nonneg_left hweight (show 0 ≤ δ*(A:ℝ) by positivity)
          field_simp at h
          nlinarith only [h]
        _ ≤ _ := hind
        _ = _ := sum_congr rfl (fun q hq => by
          have hq' : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by have := (mem_Ioc.mp hq).1; omega)
          change (q:ℝ)*_ * (_/(q:ℝ)) = _
          field_simp)
    have ht : -(64*(n:ℝ)/R) ≤ ∑ q ∈ Ioc T B, (coefficient q n).re * kernelMass n (width n q) := by
      by_cases hB : B ≤ R*A
      · simp [T,min_eq_left hB]; positivity
      · rw [show T = R*A from min_eq_right (by omega)]
        have hsum := totient_tail (R*A) 1 B (by decide)
        let S := Ioc (R*A) B
        have he : ∑ q ∈ S, 1/((q:ℝ)*q.totient) ≤
          ∑ q ∈ Icc 1 B, if R*A < 1*q then 1/((q:ℝ)*q.totient) else 0 := by
          rw [← sum_filter]
          apply le_of_eq
          congr 1
          ext q; simp only [S,mem_Ioc,mem_filter,mem_Icc,one_mul]
          constructor <;> rintro h <;> omega
        have hsz : ((R:ℝ)*A)*(∑ q ∈ S,1/((q:ℝ)*q.totient)) ≤ 8 := by
          push_cast at hsum
          exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by simpa only [Nat.cast_one,mul_one] using hsum)
        have hterm (q : ℕ) (hq : q∈S) : -((8*(n:ℝ)*A)*(1/((q:ℝ)*q.totient))) ≤
            (coefficient q n).re * kernelMass n (width n q) := by
          have hq0 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
          have hq' : (0:ℝ) < q := by exact_mod_cast hq0
          have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
          have hc := (Complex.abs_re_le_norm (coefficient q n)).trans (coeff_norm_le q n hq0)
          have hmass := mass_upper n q hn hq0
          have hprod := mul_le_mul hc hmass (mass_nonneg n q) (by positivity)
          have habs : |(coefficient q n).re * kernelMass n (width n q)| ≤ (1/(q.totient:ℝ))*(8*(n:ℝ)*(cutoff n:ℝ)/q) := by
            simpa only [abs_mul,abs_of_nonneg (mass_nonneg n q)] using hprod
          have hneg := (neg_le_of_abs_le habs)
          convert hneg using 1 <;> dsimp [A] <;> ring
        have hsum' := sum_le_sum hterm
        rw [sum_neg_distrib,← mul_sum] at hsum'
        refine le_trans ?_ hsum'
        apply neg_le_neg
        apply (le_div_iff₀ hr').mpr
        nlinarith only [mul_le_mul_of_nonneg_left hsz (show 0 ≤ 8*(n:ℝ) by positivity)]
    rw [← sum_Ioc_consecutive _ hT (min_le_left _ _)]
    have hid : 64*(n:ℝ)/R = (64/(R:ℝ))*(n:ℝ) := by ring
    linarith
  · simp [Ioc_eq_empty (by omega : ¬ A < B)]
    positivity

end
end BandTail

end

section

namespace BandTail
open Finset GoldbachExplicitModeledMajor Filter Topology
noncomputable section

theorem floor_from_uniform
    (uniform : ∀ R : ℕ, 1 ≤ R → ∀ δ : ℝ, 0 < δ → ∃ A₀ : ℕ,
      ∀ A ≥ A₀, ∀ n i : ℕ, A ≤ i → i ≤ R*A → -(δ*(A:ℝ)) ≤ ∑ q ∈ Ioc A i, F n q) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ B : ℕ,
      -(e*(n:ℝ)) ≤ (windowModel n (cutoff n) B).re := by
  intro e he
  let R : ℕ := ⌈128/e⌉₊+1
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hlarge : 128 / e ≤ (R:ℝ) := by
    dsimp [R]; push_cast; linarith only [Nat.le_ceil (128/e)]
  have hratio : 64/(R:ℝ) ≤ e/2 := (div_le_iff₀ hR').mpr (by
    have h := (div_le_iff₀ he).mp hlarge
    linarith)
  obtain ⟨A₀,hA⟩ := uniform R hR (e/16) (by positivity)
  refine ⟨2^A₀+1,?_⟩
  intro n hn B
  have hn' : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le (2^A₀))).trans hn
  have hlog : A₀ ≤ Nat.log 2 (n+2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hl : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have hc : A₀ ≤ cutoff n := hlog.trans (by
    dsimp [cutoff]; nlinarith [Nat.mul_le_mul_left (Nat.log 2 (n+2)) hl])
  apply le_trans _ (model_from_prefix n B R (e/16) hn' hR (by positivity) (hA _ hc n))
  have hk : 8*(e/16)+64/(R:ℝ) ≤ e := by linarith
  exact neg_le_neg (mul_le_mul_of_nonneg_right hk (by positivity))

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section
def w (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |h n d|/(d:ℝ)^(3/4:ℝ),by simp⟩
def z (n : ℕ) : ArithmeticFunction ℝ := ⟨fun d => h n d/(d:ℝ),by simp⟩
theorem w_mult (n : ℕ) : IsMultiplicative (w n) := by
  refine ⟨by simp [w,(h_mult n).map_one],fun {a b} hab => ?_⟩
  simp only [w,coe_mk,(h_mult n).map_mul_of_coprime hab,Nat.cast_mul,abs_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  ring
theorem z_mult (n : ℕ) : IsMultiplicative (z n) := by
  refine ⟨by simp [z,(h_mult n).map_one],fun {a b} hab => ?_⟩
  simp [z,(h_mult n).map_mul_of_coprime hab]; ring
theorem w_nonneg (n d : ℕ) : 0≤w n d := by dsimp [w]; positivity

theorem localReduce (f : ℕ → ℝ) (hf : ∀ j, f (j+3)=0) (k : ℕ) :
    (∑ i ∈ range (k+1), f i)=f 0 + (if k≥1 then f 1 else 0) + (if k≥2 then f 2 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    rcases k with _ | _ | j
    · simp
    · simp
    · simp [hf,show 2≤j+1+1 by omega,show 2≤j+1+1+1 by omega]

theorem wLocal (p n k : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^k).divisors, w n d) ≤ 1+6/((p:ℝ)^(3/2:ℝ)) := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have hpr : 0<(p:ℝ) := by linarith
  have hW1 : w n p ≤ 4/((p:ℝ)^(3/2:ℝ)) := by
    have h₁ : |h n p| ≤ 4/(p:ℝ) := by
      rw [h_prime n p hp]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; field_simp; linarith
      · rw [abs_div,abs_neg,abs_of_nonneg hpr.le,abs_of_nonneg (sq_nonneg _)]
        field_simp
        nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (show 0≤3*(p:ℝ)-2 by linarith)]
    dsimp [w]
    calc
      _ ≤ (4/(p:ℝ))/((p:ℝ)^(3/4:ℝ)) := div_le_div_of_nonneg_right h₁ (by positivity)
      _ = 4/(p:ℝ)^(1+(3/4):ℝ) := by rw [Real.rpow_add hpr,Real.rpow_one,div_div]
      _ ≤ _ := by apply div_le_div_of_nonneg_left (by norm_num) (by positivity); exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hW2 : w n (p^2) ≤ 2/(p:ℝ)^(3/2:ℝ) := by
    have he : |h n (p^2)| ≤ 2 := by
      rw [h_square n p hp]; split_ifs
      · rw [abs_div,abs_neg,abs_of_nonneg hpr.le,abs_of_nonneg hp1.le]; apply (div_le_iff₀ hp1).mpr; linarith
      · norm_num
    change |h n (p^2)| / ((p^2:ℕ):ℝ)^(3/4:ℝ) ≤ _
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hpr.le,show (↑(2:ℕ):ℝ)*(3/4)=3/2 by norm_num]
    exact div_le_div_of_nonneg_right he (by positivity)
  rw [Nat.sum_divisors_prime_pow hp,localReduce (fun j => w n (p^j)) (fun j => by simp [w,h_cube n p j hp])]
  simp only [pow_zero,pow_one,(w_mult n).map_one]
  simp only [div_eq_mul_inv] at hW1 hW2 ⊢
  split_ifs <;> linarith [w_nonneg n p,w_nonneg n (p^2)]

theorem zLocal (p n k : ℕ) (hp : p.Prime) : 0≤∑ d ∈ (p^k).divisors,z n d := by
  rw [Nat.sum_divisors_prime_pow hp,localReduce (fun j => z n (p^j)) (fun j => by simp [z,h_cube n p j hp])]
  simp only [pow_zero,pow_one,(z_mult n).map_one]
  have h2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have hpr : 0<(p:ℝ) := by linarith
  have hsq : 1≤((p:ℝ)-1)^2 := by nlinarith [mul_nonneg (show 0≤(p:ℝ)-2 by linarith) (show 0≤(p:ℝ) by linarith)]
  simp only [z,coe_mk,h_prime n p hp,h_square n p hp,Nat.cast_pow]
  by_cases hpn : p∣n
  · simp only [hpn,ite_true]
    split_ifs with hk hk2
    · field_simp; nlinarith [mul_pos hpr hp1]
    · positivity
    · omega
    · norm_num
  · simp only [hpn,ite_false,zero_div,ite_self,add_zero]
    split_ifs
    · field_simp; nlinarith [mul_le_mul_of_nonneg_right hsq hpr.le]
    · norm_num

def universal : ℝ := Real.exp (6*∑' j : ℕ, ((j:ℝ)^(3/2:ℝ))⁻¹)

theorem uniformDivisors (n M : ℕ) (hM : 0<M) :
    (∑ d ∈ M.divisors, w n d) ≤ universal := by
  let A : ArithmeticFunction ℝ := w n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (w_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,w n d := coe_mul_zeta_apply
  have hprod := hA.multiplicative_factorization A hM.ne'
  rw [he] at hprod
  rw [hprod,Finsupp.prod]
  calc
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (6/((p:ℝ)^(3/2:ℝ))) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · rw [he]; exact sum_nonneg fun d _ => w_nonneg n d
      · rw [he]
        have hh : p ∈ M.primeFactors := M.support_factorization ▸ hp
        exact (wLocal p n _ (Nat.prime_of_mem_primeFactors hh)).trans (by linarith [Real.add_one_le_exp (6/((p:ℝ)^(3/2:ℝ)))])
    _ ≤ universal := by
      rw [←Real.exp_sum,universal]
      apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤6)
      exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<3/2)).sum_le_tsum _ (by intro _ _; positivity)

theorem signedDivisors (n M : ℕ) (hM : 0<M) :
    0 ≤ ∑ d ∈ M.divisors, z n d := by
  let A : ArithmeticFunction ℝ := z n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (z_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,z n d := coe_mul_zeta_apply
  have hh := hA.multiplicative_factorization A hM.ne'
  rw [he] at hh
  rw [hh,Finsupp.prod]
  apply Finset.prod_nonneg
  intro p hp
  rw [he]
  exact zLocal p n _ (Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp))

theorem prefixDiv (J : ℕ) : Icc 1 J ⊆ J.factorial.divisors := by
  intro d hd
  obtain ⟨hd1, hdJ⟩ := mem_Icc.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd1 hdJ,J.factorial_pos.ne'⟩

theorem uniformPrefix (n J : ℕ) : (∑ d ∈ Icc 1 J, w n d)≤universal :=
  (sum_le_sum_of_subset_of_nonneg (prefixDiv J) (fun d _ _ => w_nonneg n d)).trans
    (uniformDivisors n _ J.factorial_pos)

theorem tailTerm (n J d : ℕ) (hJ : 0<J) (hJd : J≤d) :
    |z n d| ≤ w n d / ((J:ℝ)^(1/4:ℝ)) := by
  have hd : 0<(d:ℝ) := by exact_mod_cast hJ.trans_le hJd
  have hJr : 0<(J:ℝ) := by exact_mod_cast hJ
  have he : (d:ℝ)^(3/4:ℝ)*(d:ℝ)^(1/4:ℝ)=d := by
    rw [←Real.rpow_add hd,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  change |h n d / (d:ℝ)| ≤ |h n d| / _ / _
  rw [abs_div,abs_of_pos hd,div_div]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hJr _))
  apply le_trans _ he.le
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hJd) (by norm_num)) (by positivity)

theorem uniformTail (n J : ℕ) (s : Finset ℕ) (hJ : 0<J) (hs : ∀ d ∈ s,J≤d) :
    (∑ d ∈ s, |z n d|) ≤ universal / (J:ℝ)^(1/4:ℝ) := by
  have hb : s⊆Icc 1 (s.sup id) := by
    intro d hd
    exact mem_Icc.mpr ⟨by have := hs d hd; omega, le_sup (f:=id) hd⟩
  calc
    _ ≤ ∑ d ∈ s, w n d / (J:ℝ)^(1/4:ℝ) := sum_le_sum fun d hd => tailTerm n J d hJ (hs d hd)
    _ = _ := (sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hb (fun d _ _ => w_nonneg n d)).trans (uniformPrefix n _)) (by positivity)

theorem signedPrefix (n J : ℕ) (hJ : 0<J) :
    -(universal / (J:ℝ)^(1/4:ℝ)) ≤ ∑ d ∈ Icc 1 J, z n d := by
  have hu := uniformTail n J (J.factorial.divisors \ Icc 1 J) hJ (by
    intro d hd
    obtain ⟨hd,hd'⟩ := mem_sdiff.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    simp only [mem_Icc,not_and] at hd'
    omega)
  have hh := signedDivisors n J.factorial J.factorial_pos
  rw [←sum_sdiff (s₁:=Icc 1 J) (s₂:=J.factorial.divisors) (prefixDiv J)] at hh
  have ht := sum_le_sum (s:=J.factorial.divisors \ Icc 1 J) (fun d _ => le_abs_self (z n d))
  linarith

end
end BandTail

end

section

namespace BandTail
open Finset ArithmeticFunction
noncomputable section

def gSum (n X : ℕ) : ℝ := ∑ k ∈ Icc 1 X, g n k
def gAvg (n X : ℕ) : ℝ := gSum n X / X
def fSum (n X : ℕ) : ℝ := ∑ k ∈ Icc 1 X, F n k

theorem g_sum_bounds (n X : ℕ) : 0≤gSum n X ∧ gSum n X≤X := by
  constructor
  · apply sum_nonneg
    intro k hk
    simp [g]; split_ifs <;> norm_num
  · calc
      _ ≤ ∑ k ∈ Icc 1 X,(1:ℝ) := by
        apply sum_le_sum
        intro k hk
        simp [g]; split_ifs <;> norm_num
      _ = _ := by simp

theorem g_avg_bounds (n X : ℕ) : 0≤gAvg n X ∧ gAvg n X≤1 := by
  have hb := g_sum_bounds n X
  exact ⟨div_nonneg hb.1 (Nat.cast_nonneg _),div_le_one_of_le₀ hb.2 (Nat.cast_nonneg _)⟩

theorem fSum_convolution (n X : ℕ) :
    fSum n X = ∑ d ∈ Icc 1 X,h n d * gSum n (X/d) := by
  classical
  let S := Icc 1 X
  let f := fun v : ℕ × ℕ => h n v.1 * g n v.2
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hh; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hh).2,by omega⟩
  calc
    _ = ∑ q ∈ S,∑ v ∈ q.divisorsAntidiagonal,f v := by
      simp [fSum,S,convolution n,mul_comm (g n) (h n),ArithmeticFunction.mul_apply,f]
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), f v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), f v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hkd : (S.filter fun k => d*k∈S)=Icc 1 (X/d) := by
        ext k
        simp only [S,mem_filter,mem_Icc]
        constructor
        · rintro ⟨⟨hk,_⟩,_,hdk⟩
          exact ⟨hk,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
        · rintro ⟨hk,hkx⟩
          exact ⟨⟨hk,hkx.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hk, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
      simp only [f,gSum,mul_sum]
      rw [←sum_filter,hkd]

theorem prefix_split (f : ℕ→ℝ) {J X : ℕ} (hJX : J≤X) :
    (∑ d ∈ Icc 1 X,f d)=(∑ d ∈ Icc 1 J,f d)+(∑ d ∈ Ioc J X,f d) := by
  have he : Icc 1 X=Icc 1 J ∪ Ioc J X := by ext k; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  rw [he,sum_union (by rw [Finset.disjoint_left]; intro k hk hj; have := (mem_Icc.mp hk).2; have := (mem_Ioc.mp hj).1; omega)]

def scaleFactor (X d : ℕ) : ℝ := (d:ℝ)*(X/d:ℕ)/X

theorem scale_bounds (X d : ℕ) (hX : 0<X) (hd : 0<d) :
    0≤ scaleFactor X d ∧ scaleFactor X d ≤ 1 ∧ 1-scaleFactor X d ≤ (d:ℝ)/X := by
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have hx0 : (d:ℝ)*(X/d:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X d
  have hx1 : (X:ℝ) < (d:ℝ)*((X/d:ℕ)+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ X hd
  unfold scaleFactor
  refine ⟨by positivity,(div_le_iff₀ hx).mpr (by linarith),?_⟩
  rw [sub_div' hx.ne',div_le_div_iff_of_pos_right hx]
  linarith

theorem scaled_piece (n X d : ℕ) (hd : 0<d) :
    h n d * gSum n (X/d) / X = z n d * (scaleFactor X d * gAvg n (X/d)) := by
  have hdr : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  by_cases hy : X/d=0
  · simp [gSum,gAvg,scaleFactor,hy]
  · have hyr : ((X/d:ℕ):ℝ)≠0 := by exact_mod_cast hy
    simp only [z,coe_mk,scaleFactor,gAvg]
    field_simp

theorem piece_approx (n X d : ℕ) (hX : 0<X) (hd : 0<d) (t e : ℝ)
    (he : |gAvg n (X/d)-t|≤e) (hdX : (d:ℝ)/X≤e) :
    |h n d * gSum n (X/d) / X - z n d * t| ≤ |z n d| *(2*e) := by
  obtain ⟨_,hs,hs'⟩ := scale_bounds X d hX hd
  have hg := g_avg_bounds n (X/d)
  have hc : |scaleFactor X d * gAvg n (X/d)-gAvg n (X/d)| ≤ e := by
    rw [←sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonneg hg.1]
    calc
      _ ≤ -(scaleFactor X d-1)*1 := mul_le_mul_of_nonneg_left hg.2 (by linarith)
      _ ≤ e := by linarith
  rw [scaled_piece n X d hd,←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub_le _ (gAvg n (X/d)) _).trans (by linarith)

theorem dyadic_approx (n X J : ℕ) (hX : 0<X) (hJ : 0<J) (hJX : J≤X) (t e : ℝ) (he : 0≤e)
    (hne : ∀ d ∈ Icc 1 J,|gAvg n (X/d)-t|≤e) (hJr : (J:ℝ)/X ≤ e) :
    |fSum n X / X - (∑ d ∈ Icc 1 J,z n d)*t| ≤
      universal*(2*e)+universal/(J:ℝ)^(1/4:ℝ) := by
  let a := fun d => h n d * gSum n (X/d) / X
  have hsmall : |∑ d ∈ Icc 1 J,(a d-z n d*t)|≤universal*(2*e) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ d ∈ Icc 1 J, |z n d| *(2*e) := by
        refine sum_le_sum fun d hd => piece_approx n X d hX (mem_Icc.mp hd).1 t e (hne _ hd) ?_
        exact (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) (Nat.cast_nonneg _)).trans hJr
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ _ := by
        have hu := uniformTail n 1 (Icc 1 J) (by decide) (fun d hd => (mem_Icc.mp hd).1)
        norm_num at hu
        exact mul_le_mul_of_nonneg_right hu (by positivity)
  have hlarge : |∑ d ∈ Ioc J X,a d| ≤ universal/(J:ℝ)^(1/4:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (uniformTail n J (Ioc J X) hJ (fun d hd => (mem_Ioc.mp hd).1.le))
    apply sum_le_sum
    intro d hd
    have hd0 : 0<d := hJ.trans (mem_Ioc.mp hd).1
    obtain ⟨hs,hs',_⟩ := scale_bounds X d hX hd0
    have hg := g_avg_bounds n (X/d)
    dsimp only [a]; rw [scaled_piece n X d hd0,abs_mul,abs_of_nonneg (mul_nonneg hs hg.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ hs' hg.1 hg.2)
  have htotal : fSum n X / X = (∑ d ∈ Icc 1 J,a d)+(∑ d ∈ Ioc J X,a d) := by
    rw [fSum_convolution,sum_div]
    exact prefix_split a hJX
  rw [htotal,sum_mul]
  rw [show (∑ d ∈ Icc 1 J,a d)+(∑ d ∈ Ioc J X,a d)-(∑ d ∈ Icc 1 J,z n d*t)=
      (∑ d ∈ Icc 1 J,(a d-z n d*t))+(∑ d ∈ Ioc J X,a d) by rw [sum_sub_distrib]; ring]
  exact (abs_add_le _ _).trans (add_le_add hsmall hlarge)

end
end BandTail

end

section

namespace GoldbachModelMean

open Finset Filter Topology

private def modProd (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, (p:ℕ)

private theorem modProd_pos (s : Finset Nat.Primes) : 0 < modProd s :=
  Finset.prod_pos (fun p _ => p.property.pos)

private theorem totientProd (s : Finset Nat.Primes) :
    ((modProd s).totient:ℝ)*(1+∑ p ∈ s, 1/(p:ℝ)) ≤ modProd s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modProd]
  | @insert p s hps ih =>
    have hcop : (p:ℕ).Coprime (modProd s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes p.property q.property).mpr
      intro h
      exact hps ((Subtype.ext h : p=q) ▸ hq)
    have heq : modProd (insert p s) = (p:ℕ)*modProd s := Finset.prod_insert hps
    have hp : (1:ℕ)≤p.val := p.property.one_lt.le
    have hp' : (0:ℝ)<p := by exact_mod_cast p.property.pos
    have hsum : 0 ≤ ∑ q ∈ s, (1:ℝ)/(q:ℝ) := sum_nonneg fun q _ => by positivity
    rw [heq,Nat.totient_mul hcop,Nat.totient_prime p.property,Finset.sum_insert hps]
    push_cast [Nat.cast_sub hp]
    calc
      _ ≤ (p:ℝ)*(((modProd s).totient:ℝ)*(1+∑ q ∈ s, 1/(q:ℝ))) := by
        have : ((p:ℝ)-1)*(1+(1/(p:ℝ)+∑ q ∈ s, 1/(q:ℝ))) ≤ (p:ℝ)*(1+∑ q ∈ s, 1/(q:ℝ)) := by
          field_simp
          nlinarith [mul_nonneg hp'.le hsum]
        nlinarith only [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (modProd s).totient (α:=ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih hp'.le

theorem exists_thin_modulus (e : ℝ) (he : 0<e) :
    ∃ D : ℕ, 0<D ∧ (D.totient:ℝ)/(D:ℝ)<e := by
  classical
  have hs : ∃ s : Finset Nat.Primes, (1/e:ℝ) < ∑ p ∈ s, 1/(p:ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  obtain ⟨s,hs⟩ := hs
  refine ⟨modProd s,modProd_pos s,(div_lt_iff₀ (by exact_mod_cast modProd_pos s)).mpr ?_⟩
  have h := totientProd s
  have ht : (0:ℝ) < (modProd s).totient := by exact_mod_cast Nat.totient_pos.mpr (modProd_pos s)
  have h1 := (div_lt_iff₀ he).mp hs
  nlinarith only [mul_le_mul_of_nonneg_right h he.le,
    mul_lt_mul_of_pos_right h1 ht,mul_pos he ht]

def fewFactors (k X : ℕ) : Finset ℕ :=
  (range X).filter fun n => 0 < n ∧ n.primeFactorsList.length ≤ k

private theorem few_step (k X D : ℕ) (hD : 0<D) :
    (fewFactors (k+1) X).card ≤ D.totient*(X/D+1)+(D+1)*(fewFactors k X).card := by
  classical
  let R := (range X).filter fun n => D.Coprime n
  let cover := (range (D+1)).biUnion fun p => (fewFactors k X).image fun y => p*y
  have hsub : fewFactors (k+1) X ⊆ R ∪ cover := by
    intro x hx
    obtain ⟨hxX,hxp,hxk⟩ := mem_filter.mp hx
    by_cases hc : D.Coprime x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxX,hc⟩)
    obtain ⟨p,hp,hpd,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨y,rfl⟩ := hpx
    have hy : y ≠ 0 := by intro hz; simp [hz] at hxp
    have hlen := (Nat.perm_primeFactorsList_mul hp.ne_zero hy).length_eq
    simp [Nat.primeFactorsList_prime hp] at hlen
    have hyX : y < X := lt_of_le_of_lt (by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left y hp.pos) (mem_range.mp hxX)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_range.mpr (by have := Nat.le_of_dvd hD hpd; omega),
      mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hyX,by omega,by omega⟩,rfl⟩⟩)
  have hR : R.card ≤ D.totient*(X/D+1) := by
    simpa only [R,zero_add,← range_eq_Ico] using Nat.Ico_filter_coprime_le 0 X hD.ne'
  have hc : cover.card ≤ (D+1)*(fewFactors k X).card := calc
    _ ≤ ∑ p ∈ range (D+1), ((fewFactors k X).image fun y => p*y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (D+1), (fewFactors k X).card := by exact Finset.sum_le_sum (fun p _ => card_image_le)
    _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hR hc))

theorem fewFactors_eventually (k : ℕ) (e : ℝ) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ((fewFactors k X).card:ℝ) ≤ e*X := by
  induction k generalizing e with
  | zero =>
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/e)] with X hX
    have hsub : fewFactors 0 X ⊆ {1} := by
      intro x hx
      obtain ⟨_,hp,hl⟩ := mem_filter.mp hx
      have hn := (Nat.primeFactorsList_eq_nil x).mp (List.length_eq_zero_iff.mp (by omega))
      simp only [mem_singleton]
      omega
    have hc : (fewFactors 0 X).card ≤ 1 := by simpa using card_le_card hsub
    change 1/e ≤ (X:ℝ) at hX
    have hh := (div_le_iff₀ he).mp hX
    exact (by exact_mod_cast hc : ((fewFactors 0 X).card:ℝ) ≤ 1) |>.trans (by linarith)
  | succ k ih =>
    obtain ⟨D,hD,hphi⟩ := exists_thin_modulus (e/4) (by positivity)
    have hD' : (0:ℝ)<D := by exact_mod_cast hD
    filter_upwards [ih (e/(4*(D+1))) (by positivity),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(D.totient:ℝ)/e)] with X hprev hlarge
    change 4*(D.totient:ℝ)/e ≤ X at hlarge
    have hr := (div_le_iff₀ he).mp hlarge
    have hp := (div_lt_iff₀ hD').mp hphi
    have hquot : ((X/D:ℕ):ℝ) ≤ (X:ℝ)/D := by
      apply (le_div_iff₀ hD').mpr
      exact_mod_cast Nat.div_mul_le_self X D
    have h := few_step k X D hD
    have h' : ((fewFactors (k+1) X).card:ℝ) ≤ D.totient*(((X/D:ℕ):ℝ)+1)+((D:ℝ)+1)*(fewFactors k X).card := by exact_mod_cast h
    have hf : ((D:ℝ)+1)*((fewFactors k X).card:ℝ) ≤ (e/4)*X := by
      calc
        _ ≤ ((D:ℝ)+1)*(e/(4*(D+1))*X) := mul_le_mul_of_nonneg_left hprev (by positivity)
        _ = _ := by field_simp
    have hg : (D.totient:ℝ)*((X/D:ℕ):ℝ) ≤ (e/4)*X := calc
      _ ≤ (D.totient:ℝ)*((X:ℝ)/D) := mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = ((D.totient:ℝ)/D)*X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hphi.le (by positivity)
    nlinarith only [h',hf,hg,hr,mul_nonneg he.le (Nat.cast_nonneg X (α:=ℝ))]

end GoldbachModelMean

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

def product (s : Finset ℕ) := ∏ p ∈ s, p
def hits (P : Finset ℕ) (m : ℕ) := P.filter (fun p => p ∣ m)
def count (P : Finset ℕ) (X : ℕ) : ℝ := ∑ m ∈ Ioc 0 X, if (hits P m).card=0 then 1 else 0
def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)
def divisCount (P : Finset ℕ) (j X : ℕ) : ℝ :=
  ∑ s ∈ P.powersetCard j, ((X / product s : ℕ):ℝ)
def trunc (P : Finset ℕ) (r X : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j*divisCount P j X

lemma prodPos (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) : 0<product s :=
  prod_pos (fun p h => (hp p h).pos)

lemma prodDvd (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (m : ℕ) :
    product s ∣ m ↔ ∀ p ∈ s, p ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs := fun q (hq : q∈s) => hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (product s) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp' (hs q hq)).mpr fun he => hps (he ▸ hq))
    rw [product,prod_insert hps,forall_mem_insert]
    change p*product s ∣ m ↔ _
    exact ⟨fun h => ⟨(dvd_mul_right p _).trans h,(ih hs).mp ((dvd_mul_left (product s) p).trans h)⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 ((ih hs).mpr h.2)⟩

lemma omegaProd (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) : (product s).primeFactorsList.length=s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs := fun q (hq : q∈s) => hp q (mem_insert_of_mem hq)
    have he := (Nat.perm_primeFactorsList_mul hp'.ne_zero (prodPos s hs).ne').length_eq
    change (∏ q ∈ insert p s,q).primeFactorsList.length=_
    rw [prod_insert hps,card_insert_of_notMem hps]
    change (p*product s).primeFactorsList.length=_
    simpa [Nat.primeFactorsList_prime hp',ih hs,Nat.add_comm] using he

theorem divisAsChoose (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (j X : ℕ) :
    divisCount P j X = ∑ m ∈ Ioc 0 X, (((hits P m).card.choose j:ℕ):ℝ) := by
  classical
  have hs (m : ℕ) :
      (P.powersetCard j).filter (fun s => product s ∣ m) = (hits P m).powersetCard j := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub,hj⟩,hd⟩
      exact ⟨fun q hq => mem_filter.mpr ⟨hsub hq,(prodDvd s (fun p h => hp p (hsub h)) m).mp hd q hq⟩,hj⟩
    · rintro ⟨hsub,hj⟩
      have hP (q) (hq:q∈s) := (mem_filter.mp (hsub hq)).1
      exact ⟨⟨fun q hq => hP q hq,hj⟩,(prodDvd s (fun p h => hp p (hP p h)) m).mpr
        (fun q hq => (mem_filter.mp (hsub hq)).2)⟩
  unfold divisCount
  simp_rw [←Nat.Ioc_filter_dvd_card_eq_div, ←Finset.sum_boole]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_boole,hs,card_powersetCard]

private theorem localTrunc (k r : ℕ) :
    |(if k=0 then (1:ℝ) else 0) - ∑ j ∈ range (r+1), (-1:ℝ)^j*(k.choose j:ℕ)| ≤ k.choose r := by
  cases k with
  | zero =>
    have hy : (∑ j ∈ range (r+1), (-1:ℝ)^j*(((0:ℕ).choose j):ℕ))=1 := by
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        have hh : (0:ℕ).choose j=0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hh];simp
      · simp
    simp [hy]
  | succ k =>
    have hi := @Int.alternating_sum_range_choose_eq_choose k r
    have hr : (∑ j ∈ range (r+1), (-1:ℝ)^j*(((k+1).choose j):ℕ))=(-1:ℝ)^r*(k.choose r:ℕ) := by exact_mod_cast hi
    rw [if_neg (by omega),zero_sub,abs_neg,hr,abs_mul,abs_pow]
    simpa using (show ((k.choose r:ℕ):ℝ) ≤ ((k+1).choose r:ℕ) by exact_mod_cast Nat.choose_le_succ k r)

theorem truncateError (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r X : ℕ) :
    |count P X-trunc P r X| ≤ divisCount P r X := by
  unfold count trunc
  simp_rw [divisAsChoose P hp,Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (r+1)),←sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun m _ => localTrunc (hits P m).card r))

theorem reciprocalLayer (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r : ℕ) :
    (∑ s ∈ P.powersetCard r, 1/(product s:ℝ)) ≤ Real.exp (2*harmonic P)/(2:ℝ)^r := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  calc
    _ = ∑ s ∈ P.powersetCard r, ∏ p ∈ s, (2/(p:ℝ)) := by
      apply sum_congr rfl
      intro s hs
      rw [prod_div_distrib,prod_const,(mem_powersetCard.mp hs).2]
      simp [product,div_eq_mul_inv,mul_comm]
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, (2/(p:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (mem_powersetCard.mp hs).1)
        (fun s _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p ∈ P, (1+2/(p:ℝ)) := (prod_one_add ..).symm
    _ ≤ ∏ p ∈ P, Real.exp (2/(p:ℝ)) := by
      apply Finset.prod_le_prod₀ (fun p _ => by positivity)
      intro p hp
      simpa [add_comm] using (Real.add_one_le_exp (2/(p:ℝ)))
    _ = _ := by rw [←Real.exp_sum]; congr 1;unfold harmonic;rw [mul_sum];apply sum_congr rfl;intros;ring

theorem errorEnvelope (P : Finset ℕ) (hp : ∀ p∈P, p.Prime) (r X : ℕ) :
    |count P X-trunc P r X| ≤ (X:ℝ)*Real.exp (2*harmonic P)/(2:ℝ)^r := by
  apply (truncateError P hp r X).trans
  calc
    divisCount P r X ≤ (X:ℝ)*(∑ s ∈ P.powersetCard r, 1/(product s:ℝ)) := by
      unfold divisCount
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      simpa only [mul_one_div] using (Nat.cast_div_le (m:=X) (n:=product s) : ((X/product s:ℕ):ℝ)≤X/(product s:ℝ))
    _ ≤ (X:ℝ)*(Real.exp (2*harmonic P)/(2:ℝ)^r) :=
      mul_le_mul_of_nonneg_left (reciprocalLayer P hp r) (Nat.cast_nonneg _)
    _ = _ := by ring
end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

private lemma floorIneq (m d : ℕ) (hd : 0<d) :
    (m:ℝ)/d-1 ≤ ((m/d:ℕ):ℝ) ∧ ((m/d:ℕ):ℝ) ≤ m/(d:ℝ) := by
  refine ⟨?_,Nat.cast_div_le⟩
  have h : (m:ℝ) < d * (((m/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ m hd
  have hh : (m:ℝ)/d < ((m/d:ℕ):ℝ)+1 := (div_lt_iff₀ (by exact_mod_cast hd)).mpr (by linarith)
  linarith

private lemma floorDiff (X Y d : ℕ) (hd : 0<d) (hY : 0<Y) :
    |((X/d:ℕ):ℝ)-(X:ℝ)/Y*((Y/d:ℕ):ℝ)| ≤ 1+(X:ℝ)/Y := by
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hpos : 0≤(X:ℝ)/Y := by positivity
  obtain ⟨a,b⟩ := floorIneq X d hd
  obtain ⟨c,e⟩ := floorIneq Y d hd
  have h : (X:ℝ)/Y*(Y/(d:ℝ))=X/(d:ℝ) := by field_simp
  have h1 := mul_le_mul_of_nonneg_left c hpos
  have h2 := mul_le_mul_of_nonneg_left e hpos
  rw [h] at h2
  rw [mul_sub,h,mul_one] at h1
  rw [abs_le]
  constructor <;> linarith

private lemma layerCard (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r j X : ℕ) (hj : j≤r) :
    ((P.powersetCard j).filter (fun s => product s ≤ X)).card ≤
      (GoldbachModelMean.fewFactors r (X+1)).card := by
  apply Finset.card_le_card_of_injOn product
  · intro s hs
    obtain ⟨hP,hX⟩ := mem_filter.mp hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hP
    have hPrime (q) (hq:q∈s) := hp q (hsub hq)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),prodPos s hPrime,(omegaProd s hPrime).trans_le (hcard.trans_le hj)⟩
  · intro s hs t ht e
    have h1 := (mem_powersetCard.mp (mem_filter.mp hs).1).1
    have h2 := (mem_powersetCard.mp (mem_filter.mp ht).1).1
    have hs' : (product s).primeFactors=s := Nat.primeFactors_prod (fun q hq => hp q (h1 hq))
    have ht' : (product t).primeFactors=t := Nat.primeFactors_prod (fun q hq => hp q (h2 hq))
    rw [←hs',e,ht']

private lemma layerDiff (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r j X Y : ℕ)
    (hj : j≤r) (hY : 0<Y) (hYX : Y≤X) :
    |divisCount P j X-(X:ℝ)/Y*divisCount P j Y| ≤
      ((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
  classical
  unfold divisCount
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s ∈ P.powersetCard j, if product s≤X then 1+(X:ℝ)/Y else 0 := by
      apply sum_le_sum
      intro s hs
      split_ifs with h
      · exact floorDiff X Y (product s) (prodPos s (fun q hq => hp q ((mem_powersetCard.mp hs).1 hq))) hY
      · have hx : X<product s := by omega
        simp [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt (hYX.trans_lt hx)]
    _ = (((P.powersetCard j).filter (fun s => product s ≤ X)).card:ℝ)*(1+(X:ℝ)/Y) := by
      rw [←sum_filter];simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast layerCard P hp r j X hj) (by positivity)

theorem truncDiff (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (r X Y : ℕ)
    (hY : 0<Y) (hYX : Y≤X) :
    |trunc P r X-(X:ℝ)/Y*trunc P r Y| ≤
      ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
  unfold trunc
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range (r+1), ((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) := by
      apply sum_le_sum
      intro j hj
      have hh := layerDiff P hp r j X Y (by have := mem_range.mp hj;omega) hY hYX
      rw [show (X:ℝ)/Y*((-1:ℝ)^j*divisCount P j Y)=(-1:ℝ)^j*((X:ℝ)/Y*divisCount P j Y) by ring,
        ←mul_sub,abs_mul,abs_pow]
      simpa using hh
    _ = _ := by simp [mul_assoc]

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace GoldbachModelMean.Brun
open Finset Filter

theorem uniform_lowH (H C e : ℝ) (hC : 1≤C) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 0<Y → Y≤X → (X:ℝ)≤C*Y →
    ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → harmonic P≤H →
    |count P X/X - count P Y/Y| ≤ e := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (4*Real.exp (2*H)/e) (show (1:ℝ)<2 by norm_num)
  let A : ℝ := ((r:ℝ)+1)*(1+C)
  have hA : 0<A := by dsimp [A];positivity
  have heps : 0<e/(4*A) := by positivity
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp (GoldbachModelMean.fewFactors_eventually r (e/(4*A)) heps)
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop 1] with X hX hX1
  intro Y hY hYX hscale P hp hH
  have hY' : (0:ℝ)<Y := by exact_mod_cast hY
  have hX' : (0:ℝ)<X := by exact_mod_cast hX1
  have hx1 : (1:ℝ)≤X := by exact_mod_cast hX1
  have hRatio : (X:ℝ)/Y≤C := (div_le_iff₀ hY').mpr hscale
  have hR : 0≤(X:ℝ)/Y := by positivity
  have hExp := Real.exp_le_exp.mpr (show 2*harmonic P≤2*H by linarith)
  have hcoeff : Real.exp (2*harmonic P)/(2:ℝ)^r ≤ e/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_lt_iff₀ he).mp hr
    nlinarith
  have err (W : ℕ) : |count P W-trunc P r W| ≤ (W:ℝ)*(e/4) := by
    refine (errorEnvelope P hp r W).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  have hf := hx (X+1) (by omega)
  push_cast at hf
  have hL : ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+(X:ℝ)/Y) ≤ (X:ℝ)*(e/2) := by
    calc
      _ ≤ ((r:ℝ)+1)*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ)*(1+C) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = A*((GoldbachModelMean.fewFactors r (X+1)).card:ℝ) := by dsimp [A];ring
      _ ≤ A*(e/(4*A)*((X:ℝ)+1)) := mul_le_mul_of_nonneg_left hf hA.le
      _ = e/4*((X:ℝ)+1) := by field_simp
      _ ≤ _ := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx1)]
  have ht := (truncDiff P hp r X Y hY hYX).trans hL
  have hE : |(X:ℝ)/Y*trunc P r Y-(X:ℝ)/Y*count P Y| ≤ (X:ℝ)*(e/4) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hR,abs_sub_comm]
    calc
      _ ≤ ((X:ℝ)/Y)*(Y*(e/4)) := mul_le_mul_of_nonneg_left (err _) hR
      _ = _ := by field_simp
  have hT := abs_sub_le (count P X) (trunc P r X) ((X:ℝ)/Y*count P Y)
  have hU := abs_sub_le (trunc P r X) ((X:ℝ)/Y*trunc P r Y) ((X:ℝ)/Y*count P Y)
  have hab : |count P X-(X:ℝ)/Y*count P Y|≤e*X := by linarith [err X]
  rw [show count P X/(X:ℝ)-count P Y/Y=(count P X-(X:ℝ)/Y*count P Y)/X by field_simp,
    abs_div,abs_of_pos hX']
  exact (div_le_iff₀ hX').mpr hab

end GoldbachModelMean.Brun

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

def exceptionalPrimes (n X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun p => p.Prime ∧ ¬p∣n)
def meanG (n X : ℕ) : ℝ := (∑ k ∈ Icc 1 X,g n k)/X

theorem count_eq_g (n X T : ℕ) (hT : T≤X) :
    count (exceptionalPrimes n X) T = ∑ k ∈ Icc 1 T,g n k := by
  unfold count
  have hset : Ioc 0 T=Icc 1 T := by ext k;simp;omega
  rw [hset]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1,hkT⟩ := mem_Icc.mp hk
  have h0 : k≠0 := by omega
  have he : (hits (exceptionalPrimes n X) k).card=0 ↔ smooth n k := by
    rw [Finset.card_eq_zero]
    constructor
    · intro h p hp
      by_contra hn
      obtain ⟨hp',hpk,_⟩ := Nat.mem_primeFactors.mp hp
      have hpX := (Nat.le_of_dvd (by omega : 0<k) hpk).trans (hkT.trans hT)
      have hmem : p ∈ hits (exceptionalPrimes n X) k := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_lt.le,hpX⟩,hp',hn⟩,hpk⟩
      simp [h] at hmem
    · intro hs
      apply eq_empty_iff_forall_notMem.mpr
      intro p hpm
      obtain ⟨hP,hpk⟩ := mem_filter.mp hpm
      obtain ⟨_,hp,hn⟩ := mem_filter.mp hP
      exact hn (hs p (Nat.mem_primeFactors.mpr ⟨hp,hpk,h0⟩))
  simp [g,h0,he]

theorem meanG_nonneg (n X : ℕ) : 0≤ meanG n X := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro k _
  simp only [g,ArithmeticFunction.coe_mk];split_ifs <;> norm_num

theorem meanG_le_one (n X : ℕ) : meanG n X≤1 := by
  rcases eq_or_ne X 0 with rfl|hx
  · simp [meanG]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hx)).mpr
    calc
      _ ≤ ∑ k ∈ Icc 1 X, (1:ℝ) := by
        apply sum_le_sum
        intro k _
        simp only [g,ArithmeticFunction.coe_mk];split_ifs <;> norm_num
      _ = _ := by simp

end BandTail

end

section

namespace BandTail
open Finset
noncomputable section

def frequency (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹
def hit (p k : ℕ) : ℝ := if p ∣ k then 1 else 0
def hitCount (P : Finset ℕ) (k : ℕ) : ℝ := ∑ p ∈ P, hit p k

theorem hit_sum (p X : ℕ) : (∑ k ∈ Icc 1 X, hit p k) = (X/p : ℕ) := by
  have he : Icc 1 X=Ioc 0 X := by ext k; simp only [mem_Icc,mem_Ioc]; omega
  unfold hit
  rw [he,Finset.sum_boole,Nat.Ioc_filter_dvd_card_eq_div]

theorem firstMoment (P : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ P, 0<p) :
    (X:ℝ)*frequency P-P.card ≤ ∑ k ∈ Icc 1 X,hitCount P k := by
  simp only [hitCount,Finset.sum_comm (s:=Icc 1 X) (t:=P),hit_sum]
  calc
    _ = ∑ p ∈ P, ((X:ℝ)*(p:ℝ)⁻¹-1) := by simp [frequency,mul_sum,sum_sub_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hpr : 0<(p:ℝ) := by exact_mod_cast hP p hp
      have hc : (X:ℝ) < (p:ℝ)*((X/p:ℕ)+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ X (hP p hp)
      have hh : (X:ℝ)/(p:ℝ) ≤ ((X/p:ℕ):ℝ)+1 := (div_le_iff₀ hpr).mpr (by linarith)
      linarith [show (X:ℝ)*(p:ℝ)⁻¹ = X/p by rw [div_eq_mul_inv]]

theorem hitPair (X p r : ℕ) (hp : p.Prime) (hr : r.Prime) :
    (∑ k ∈ Icc 1 X,hit p k * hit r k) ≤
      (X:ℝ)*((p:ℝ)⁻¹*(r:ℝ)⁻¹) + (if p=r then (X:ℝ)*(p:ℝ)⁻¹ else 0) := by
  by_cases he : p=r
  · subst r
    have hh (k : ℕ) : hit p k*hit p k=hit p k := by by_cases hk : p∣k <;> simp [hit,hk]
    simp only [hh,hit_sum,ite_true]
    exact (Nat.cast_div_le (α:=ℝ)).trans (by rw [div_eq_mul_inv]; exact le_add_of_nonneg_left (by positivity))
  · have hh (k : ℕ) : hit p k*hit r k=hit (p*r) k := by
      have hc := (Nat.coprime_primes hp hr).mpr he
      have eqv : p*r∣k ↔ p∣k ∧ r∣k := ⟨fun hk => ⟨(dvd_mul_right p r).trans hk,(dvd_mul_left r p).trans hk⟩,fun hk => hc.mul_dvd_of_dvd_of_dvd hk.1 hk.2⟩
      by_cases ha : p∣k <;> by_cases hb : r∣k <;> simp [hit,eqv,ha,hb]
    simp only [hh,hit_sum,if_neg he,add_zero]
    exact (Nat.cast_div_le (α:=ℝ)).trans_eq (by simp [div_eq_mul_inv,mul_comm])

theorem secondMoment (P : Finset ℕ) (X : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ k ∈ Icc 1 X,(hitCount P k)^2) ≤ (X:ℝ)*(frequency P)^2+X*frequency P := by
  have hswap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ k ∈ Icc 1 X,∑ p ∈ P,∑ r ∈ P,f k p r)=∑ p ∈ P,∑ r ∈ P,∑ k ∈ Icc 1 X,f k p r := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [hitCount,sq,sum_mul_sum,hswap]
  calc
    _ ≤ ∑ p ∈ P,∑ r ∈ P, ((X:ℝ)*((p:ℝ)⁻¹*(r:ℝ)⁻¹)+(if p=r then (X:ℝ)*(p:ℝ)⁻¹ else 0)) :=
      sum_le_sum fun p hp => sum_le_sum fun r hr => hitPair X p r (hP p hp) (hP r hr)
    _ = _ := by
      simp only [sum_add_distrib,←mul_sum,sum_ite_eq]
      unfold frequency
      congr 1
      · rw [←Finset.sum_mul]
      · rw [mul_sum]
        exact sum_congr rfl fun p hp => by simp [hp]

theorem highH (n X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ ¬p∣n) :
    frequency P * (∑ k ∈ Icc 1 X, g n k) ≤ (X:ℝ) + 2*P.card := by
  let H := frequency P
  have hH : 0≤H := sum_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  rcases hH.eq_or_lt with hz | hpos
  · change H*_ ≤ _
    rw [←hz,zero_mul]; positivity
  have h1 := firstMoment P X (fun p hp => (hP p hp).1.pos)
  have h2 := secondMoment P X (fun p hp => (hP p hp).1)
  have hdom : (∑ k ∈ Icc 1 X, g n k * H^2) ≤ ∑ k ∈ Icc 1 X, (hitCount P k-H)^2 := by
    apply sum_le_sum
    intro k hk
    have hk0 : k≠0 := by have := (mem_Icc.mp hk).1; omega
    by_cases hsm : smooth n k
    · have h0 : hitCount P k=0 := by
        apply sum_eq_zero
        intro p hp
        have hn := (hP p hp).2
        have hpk : ¬p∣k := fun hpk => hn (hsm p (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hpk,hk0⟩))
        simp [hit,hpk]
      simp [g,hk0,hsm,h0]
    · simp [g,hk0,hsm,sq_nonneg]
  have he (k : ℕ) : (hitCount P k-H)^2=(hitCount P k)^2 - hitCount P k*(2*H)+ H^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hdom
  change (X:ℝ)*H-_≤_ at h1
  change _≤(X:ℝ)*H^2+X*H at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0:ℝ)≤2) hpos.le)
  apply le_of_mul_le_mul_right (a:=H) _ hpos
  nlinarith only [hdom,h3,h2]
end
end BandTail

end

section

noncomputable section
namespace BandTail
open Finset Filter GoldbachModelMean.Brun

theorem mean_slow (C e : ℝ) (hC : 1≤C) (he : 0<e) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 0<Y → Y≤X → (X:ℝ)≤C*Y →
    ∀ n, |meanG n X-meanG n Y|≤e := by
  let H : ℝ := (1+2*C)/e
  have hHpos : 0<H := by dsimp [H];positivity
  filter_upwards [uniform_lowH H C e hC he] with X hlow
  intro Y hY hYX hscale n
  let P := exceptionalPrimes n X
  have hprime (p) (hp : p∈P) : p.Prime ∧ ¬p∣n := (mem_filter.mp hp).2
  have hh : harmonic P=frequency P := by simp [GoldbachModelMean.Brun.harmonic,frequency,one_div]
  by_cases hc : harmonic P≤H
  · have hh := hlow Y hY hYX hscale P (fun p h => (hprime p h).1) hc
    rwa [count_eq_g n X X le_rfl,count_eq_g n X Y hYX] at hh
  · have hPH := lt_of_not_ge hc
    rw [hh] at hPH
    have hPcard : P.card≤X := (card_filter_le ..).trans_eq (by simp)
    have hX' : (0:ℝ)<X := by exact_mod_cast hY.trans_le hYX
    have hyp : (0:ℝ)<Y := by exact_mod_cast hY
    have hscaleX : (X:ℝ)≤C*X := by simpa using (mul_le_mul_of_nonneg_right hC hX'.le)
    have hb (T : ℕ) (ht : (0:ℝ)<T) (hscaleT : (X:ℝ)≤C*T) : meanG n T≤e := by
      have hcard' : (P.card:ℝ) ≤ C*T := (show (P.card:ℝ)≤X by exact_mod_cast hPcard).trans hscaleT
      have hbound := highH n T P hprime
      have hp : 0≤∑ k ∈ Icc 1 T,g n k := by
        have hh := meanG_nonneg n T
        unfold meanG at hh
        simpa [ht.ne'] using mul_nonneg hh ht.le
      have hlo := mul_le_mul_of_nonneg_right hPH.le hp
      have hHS : H*(∑ k ∈ Icc 1 T,g n k) ≤ (1+2*C)*T := by linarith
      have hid : (1+2*C)*T=H*(e*T) := by dsimp [H];field_simp
      rw [hid] at hHS
      exact (div_le_iff₀ ht).mpr ((mul_le_mul_iff_right₀ hHpos).mp hHS)
    have hx := hb X hX' hscaleX
    have hy := hb Y hyp hscale
    rw [abs_le]
    constructor <;> linarith [meanG_nonneg n X, meanG_nonneg n Y]

end BandTail

end

section

namespace BandTail
open Finset Filter
noncomputable section

theorem uniform_prefix_floor (R : ℕ) (hR : 1 ≤ R) (δ : ℝ) (hδ : 0<δ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ n i : ℕ, A ≤ i → i ≤ R*A →
      -(δ*(A:ℝ))  ≤  ∑ q ∈ Finset.Ioc A i,F n q := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hu : 0<universal := Real.exp_pos _
  let τ : ℝ := δ/(8*((R:ℝ)+1))
  have hτ : 0<τ := by dsimp [τ]; positivity
  let e : ℝ := τ/(universal+1)
  have he : 0<e := by dsimp [e]; positivity
  have heu : universal*e  ≤  τ := by
    have heq : e*(universal+1)=τ := by dsimp [e]; field_simp
    nlinarith
  obtain ⟨N,hN⟩ := exists_nat_ge (universal/τ)
  let J := (N+1)^4
  have hJ : 0<J := by dsimp [J]; positivity
  have hj : (J:ℝ)^(1/4:ℝ)=(N:ℝ)+1 := by
    dsimp [J]; push_cast
    rw [←Real.rpow_natCast_mul (by positivity),show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one]
  have ht : universal/(J:ℝ)^(1/4:ℝ)  ≤  τ := by
    rw [hj]
    apply (div_le_iff₀ (by positivity)).mpr
    have := (div_le_iff₀ hτ).mp hN
    nlinarith
  let C : ℝ := 2*(R:ℝ)*J
  have hjr : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_le_mul hr hjr (by norm_num) (by positivity)]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (mean_slow C e hC he)
  obtain ⟨L,hL⟩ := exists_nat_ge ((J:ℝ)/e)
  refine ⟨max J (max M L),?_⟩
  intro A hA n i hAi hiA
  have hJA : J ≤ A := by omega
  have hA0 : 0<A := hJ.trans_le hJA
  have hAr : (0:ℝ)<A := by exact_mod_cast hA0
  have hi0 : 0 < i := hA0.trans_le hAi
  have hir : (0:ℝ) < i := by exact_mod_cast hi0
  have hscale : (i:ℝ) ≤ R*(A:ℝ) := by exact_mod_cast hiA
  let t := gAvg n i
  let Z := ∑ d ∈ Icc 1 J,z n d
  have ht01 : 0 ≤ t ∧ t ≤ 1 := g_avg_bounds n i
  have hz : -τ ≤ Z := by have hz' := signedPrefix n J hJ; dsimp [Z]; linarith
  have hlin (X : ℕ) (hAX : A ≤ X) (hXi : X ≤ i) :
      |fSum n X-(X:ℝ)*(Z*t)|  ≤  X*(3*τ) := by
    have hX : 0<X := hA0.trans_le hAX
    have hxr : (0:ℝ)<X := by exact_mod_cast hX
    have hjx : (J:ℝ)/X ≤ e := by
      apply (div_le_iff₀ hxr).mpr
      have hLX : (L:ℝ) ≤ X := by exact_mod_cast (show L ≤ X by omega)
      have := (div_le_iff₀ he).mp (hL.trans hLX)
      linarith
    have hnear (d : ℕ) (hd : d∈Icc 1 J) : |gAvg n (X/d)-t| ≤ e := by
      obtain ⟨hd0,hdJ⟩ := mem_Icc.mp hd
      have hdX : d ≤ X := by omega
      have hy : 0<X/d := Nat.div_pos hdX hd0
      have hii : i ≤ R*X := hiA.trans (Nat.mul_le_mul_left R hAX)
      have hratio : X ≤ (2*J)*(X/d) := by
        calc
          X  ≤  d*(X/d+1) := (Nat.lt_mul_div_succ X hd0).le
          _  ≤  J*(2*(X/d)) := Nat.mul_le_mul hdJ (by omega)
          _ = _ := by ring
      have hcxy : (i:ℝ) ≤ C*(X/d:ℕ) := by
        dsimp [C]
        exact_mod_cast (show i ≤ 2*R*J*(X/d) from hii.trans (by calc
          R*X  ≤  R*((2*J)*(X/d)) := Nat.mul_le_mul_left R hratio
          _ = _ := by ring))
      rw [abs_sub_comm]
      exact hM i (by omega) (X/d) hy ((Nat.div_le_self X d).trans hXi) hcxy n
    have h := dyadic_approx n X J hX hJ (by omega) t e he.le hnear hjx
    have ha : |fSum n X / X - Z*t| ≤ 3*τ := h.trans (by linarith)
    have eqv : fSum n X-(X:ℝ)*(Z*t)=(X:ℝ)*(fSum n X/X-Z*t) := by field_simp
    rw [eqv,abs_mul,abs_of_pos hxr]
    exact mul_le_mul_of_nonneg_left ha hxr.le
  have ha := abs_le.mp (hlin A le_rfl hAi)
  have hb := abs_le.mp (hlin i hAi le_rfl)
  have htZ : -τ  ≤  Z*t := by
    calc
      -τ  ≤  -τ*t := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr ht01.2)]
      _  ≤  _ := mul_le_mul_of_nonneg_right hz ht01.1
  have hia : (A:ℝ) ≤ i := by exact_mod_cast hAi
  have hdiff := mul_le_mul_of_nonneg_left htZ (sub_nonneg.mpr hia)
  have heqτ : (8*((R:ℝ)+1))*τ=δ := by dsimp [τ]; field_simp
  have htot : (i:ℝ)*τ  ≤  R*A*τ := mul_le_mul_of_nonneg_right hscale hτ.le
  have hgood : -(δ*(A:ℝ)) ≤ fSum n i-fSum n A := by
    have δeq : δ*(A:ℝ)=(8*((R:ℝ)+1))*τ*A := by rw [heqτ]
    nlinarith only [ha.1,ha.2,hb.1,hb.2,hdiff,htot,δeq,
      mul_nonneg (Nat.cast_nonneg R) (mul_nonneg hAr.le hτ.le),mul_nonneg hAr.le hτ.le]
  have hsplit := prefix_split (fun q => F n q) hAi
  change fSum n i=fSum n A+_ at hsplit
  linarith

end
end BandTail

end

end
end
end
end
end

end GoldbachGRHBandBase

section GoldbachGRHRamanujanMobius

open scoped BigOperators

namespace GoldbachExplicitModeledMajor

/-- The reduced-residue exponential sum at numerator one is the Möbius value. -/
theorem ram_one_eq_moebius (q : ℕ) :
    ram q 1 = (ArithmeticFunction.moebius q : ℂ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hd (a : ℕ) : ¬ p ^ (a + 1) ∣ 1 := by
        intro ha
        exact (Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt).ne' (Nat.dvd_one.mp ha)
      rw [ram_primePower p k 1 hp,
        ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero k), ite_eq_right (hd k)]
      cases k with
      | zero => norm_num
      | succ k => simp [hd k]
  | coprime q r hq hr hqr iq ir =>
    rw [ram_mul (by omega) (by omega) hqr, iq, ir,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqr, Int.cast_mul]

end GoldbachExplicitModeledMajor



section GoldbachGRHSignedModel

open Filter
open scoped Topology BigOperators ComplexConjugate

namespace GoldbachGRHSignedModel

open Finset

theorem weighted_suffix_lower (f : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ (m A : ℕ) (w : ℕ → ℝ), Monotone w → (∀ q ≥ A, 0 ≤ w q) →
      (∀ k, A ≤ k → k ≤ A+m → -ε ≤ ∑ q ∈ Ioc k (A+m), f q) →
      -(ε * w (A+m)) ≤ ∑ q ∈ Ioc A (A+m), f q * w q := by
  intro m
  induction m with
  | zero =>
    intro A w _ hw _
    simpa using neg_nonpos.mpr (mul_nonneg hε (hw A le_rfl))
  | succ m ih =>
    intro A w hw hw₀ hfloor
    let B := A + (m+1)
    let v : ℕ → ℝ := fun q => w q-w (A+1)
    have hB : A+1+m=B := by dsimp [B]; omega
    have hv : Monotone v := by
      intro i j hij
      exact sub_le_sub_right (hw hij) _
    have hv₀ (q : ℕ) (hq : A+1 ≤ q) : 0 ≤ v q := sub_nonneg.mpr (hw hq)
    have hsub : -(ε * v B) ≤ ∑ q ∈ Ioc (A+1) B, f q * v q := by
      rw [← hB]
      apply ih (A+1) v hv hv₀
      intro k hk hkB
      simpa only [hB] using hfloor k (by omega) (show k ≤ B from hB ▸ hkB)
    have hs : Ioc A B = insert (A+1) (Ioc (A+1) B) := by
      ext k
      have hAB : A+1 ≤ B := by dsimp [B]; omega
      simp only [mem_Ioc, mem_insert]
      omega
    have hnin : A+1 ∉ Ioc (A+1) B := by simp
    have hsum :
        (∑ q ∈ Ioc A B, f q * w q) =
          w (A+1) * (∑ q ∈ Ioc A B, f q) +
            ∑ q ∈ Ioc (A+1) B, f q * v q := by
      rw [hs]
      simp only [sum_insert hnin, v, mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    have hf := hfloor A le_rfl (by omega)
    have hfirst : -(ε * w (A+1)) ≤ w (A+1) * (∑ q ∈ Ioc A B, f q) := by
      simpa [B, mul_comm] using mul_le_mul_of_nonneg_left hf (hw₀ (A+1) (by omega))
    change -(ε * w B) ≤ ∑ q ∈ Ioc A B, f q * w q
    rw [hsum]
    dsimp [v] at hsub
    calc
      _ = -(ε*w (A+1)) + -(ε*(w B-w (A+1))) := by ring
      _ ≤ _ := add_le_add hfirst hsub

theorem weighted_suffix_lower_of_le_one (f w : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    {A B : ℕ} (hAB : A ≤ B) (hw : Monotone w) (hw₀ : ∀ q ≥ A, 0 ≤ w q) (hwend : w B ≤ 1)
    (hfloor : ∀ k, A ≤ k → k ≤ B → -ε ≤ ∑ q ∈ Ioc k B, f q) :
    -ε ≤ ∑ q ∈ Ioc A B, f q * w q := by
  have hlen : A+(B-A)=B := Nat.add_sub_of_le hAB
  have hh := weighted_suffix_lower f ε hε (B-A) A w hw hw₀
  rw [hlen] at hh
  exact (by nlinarith [mul_le_mul_of_nonneg_left hwend hε] : -ε ≤ -(ε * w B)).trans (hh hfloor)

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta

private theorem inverse_squares_ge_two_le (X : ℕ) :
    (∑ j ∈ Icc 2 X, ((j : ℝ)^2)⁻¹) ≤ 3/4 := by
  by_cases hX : 2 ≤ X
  · rw [← sum_Ioc_add_eq_sum_Icc hX]
    have hh := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (2 : ℕ) ≠ 0) hX
    norm_num at hh ⊢
    linarith [show 0 ≤ ((X : ℝ))⁻¹ by positivity]
  · norm_num [Icc_eq_empty_of_lt (lt_of_not_ge hX)]

private theorem product_one_sub_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haF := hf a (mem_insert_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha]
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (hs i hi).1
    have hh := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr haF.2)
    nlinarith only [hh, mul_nonneg haF.1 hsum]

private noncomputable def correctionLoss (n p : ℕ) : ℝ :=
  if p ∣ n then 0 else (((p : ℝ)-1)^2)⁻¹

private theorem odd_prime_ge_three {n p : ℕ} (hn : Even n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) : 3 ≤ p := by
  have hp2 := hp.two_le
  by_contra! hh
  have hp₂ : p = 2 := by omega
  apply hpn
  rw [hp₂]
  obtain ⟨k, hk⟩ := hn
  exact ⟨k, by omega⟩

private theorem correctionLoss_bounds {n p : ℕ} (hn : Even n) (hp : p.Prime) :
    0 ≤ correctionLoss n p ∧ correctionLoss n p ≤ 1 := by
  unfold correctionLoss
  by_cases hpN : p ∣ n
  · simp [hpN]
  · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast odd_prime_ge_three hn hp hpN
    rw [ite_eq_right hpN]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((p:ℝ)-2)])⟩

private theorem local_correction_floor (n p k : ℕ) (hp : p.Prime) :
    1 - correctionLoss n p ≤ ∑ d ∈ (p^k).divisors, BandTail.z n d := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  rw [Nat.sum_divisors_prime_pow hp,
    BandTail.localReduce (fun j => BandTail.z n (p^j))
      (fun j => by simp [BandTail.z,BandTail.h_cube n p j hp])]
  simp only [pow_zero,pow_one,(BandTail.z_mult n).map_one]
  simp only [correctionLoss,BandTail.z,ArithmeticFunction.coe_mk,
    BandTail.h_prime n p hp,BandTail.h_square n p hp,Nat.cast_pow]
  by_cases hpn : p ∣ n
  · simp only [hpn, ite_true, sub_zero]
    have hpos : 0 ≤ (1 / ((p : ℝ)-1)) / (p : ℝ) := by positivity
    have hcancel : (1 / ((p : ℝ)-1)) / (p : ℝ) +
        (-(p : ℝ) / ((p : ℝ)-1)) / (p : ℝ)^2 = 0 := by
      field_simp; ring
    split_ifs <;> first | omega | linarith only [hpos,hcancel]
  · simp only [hpn, ite_false, zero_div, ite_self, add_zero]
    have hneg : (-(p : ℝ) / ((p : ℝ)-1)^2) / (p : ℝ) = -(((p : ℝ)-1)^2)⁻¹ := by
      field_simp
    rw [hneg]
    split_ifs <;> linarith [show 0 ≤ (((p : ℝ)-1)^2)⁻¹ by positivity]

theorem signed_divisors_quarter (n M : ℕ) (hn : Even n) (hM : 0 < M) :
    (1/4 : ℝ) ≤ ∑ d ∈ M.divisors, BandTail.z n d := by
  classical
  let s := M.factorization.support
  let P := s.filter (fun p => ¬ p ∣ n)
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (M.support_factorization ▸
      (show p ∈ M.factorization.support from hp))
  have hle (p : ℕ) (hp : p ∈ s) : p ≤ M :=
    Nat.le_of_dvd hM (Nat.dvd_of_mem_primeFactors (M.support_factorization ▸
      (show p ∈ M.factorization.support from hp)))
  have hM' (p : ℕ) (hp : p ∈ P) : 3 ≤ p :=
    odd_prime_ge_three hn (hprime p (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hinj : Set.InjOn (fun p : ℕ => p-1) (↑P : Set ℕ) := by
    intro p hp q hq he
    have h1 := hM' p hp
    have h2 := hM' q hq
    change p - 1 = q - 1 at he
    omega
  have himage : P.image (fun p => p-1) ⊆ Icc 2 M := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    have h1 := hM' p hp
    have h2 := hle p (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ p ∈ s, correctionLoss n p) ≤ 3/4 := by
    calc
      _ = ∑ p ∈ P, (((p : ℝ)-1)^2)⁻¹ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p hp
        by_cases hpN : p ∣ n <;> simp [correctionLoss,hpN]
      _ = ∑ p ∈ P, ((((p-1 : ℕ) : ℝ)^2))⁻¹ := by
        apply sum_congr rfl
        intro p hp
        rw [Nat.cast_sub (by have := hM' p hp; omega)]
        norm_cast
      _ = ∑ j ∈ P.image (fun p : ℕ => p-1), ((j : ℝ)^2)⁻¹ := by rw [sum_image hinj]
      _ ≤ ∑ j ∈ Icc 2 M, ((j : ℝ)^2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => by positivity)
      _ ≤ _ := inverse_squares_ge_two_le M
  let A : ArithmeticFunction ℝ := BandTail.z n * (ζ : ArithmeticFunction ℝ)
  have hA : IsMultiplicative A := (BandTail.z_mult n).mul isMultiplicative_zeta.natCast
  have he (m : ℕ) : A m = ∑ d ∈ m.divisors,BandTail.z n d := coe_mul_zeta_apply
  have hprod := hA.multiplicative_factorization A hM.ne'
  rw [he] at hprod
  rw [hprod,Finsupp.prod]
  change _ ≤ ∏ p ∈ s, A (p^M.factorization p)
  calc
    _ ≤ 1 - ∑ p ∈ s, correctionLoss n p := by linarith
    _ ≤ ∏ p ∈ s, (1 - correctionLoss n p) :=
      product_one_sub_ge s _ (fun p hp => correctionLoss_bounds hn (hprime p hp))
    _ ≤ _ := by
      apply prod_le_prod₀
      · exact fun p hp => sub_nonneg.mpr (correctionLoss_bounds hn (hprime p hp)).2
      · intro p hp
        rw [he]
        exact local_correction_floor n p _ (hprime p hp)

theorem correction_prefix_eighth :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ n : ℕ, Even n →
      (1/8 : ℝ) ≤ ∑ d ∈ Icc 1 J, BandTail.z n d := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop (8 * BandTail.universal)]
    with J hJ hlarge
  refine ⟨hJ, ?_⟩
  intro n hn
  have hJ' : 0 < J := hJ
  have hu := BandTail.uniformTail n J (J.factorial.divisors \ Icc 1 J) hJ' (by
    intro d hd
    obtain ⟨hd, hd'⟩ := mem_sdiff.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    simp only [mem_Icc, not_and] at hd'
    omega)
  have hh := signed_divisors_quarter n J.factorial hn J.factorial_pos
  rw [← sum_sdiff (s₁ := Icc 1 J) (s₂ := J.factorial.divisors) (BandTail.prefixDiv J)] at hh
  have ht := sum_le_sum (s := J.factorial.divisors \ Icc 1 J) (fun d _ => le_abs_self (BandTail.z n d))
  have hsmall : BandTail.universal / (J : ℝ)^(1/4 : ℝ) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    change 8 * BandTail.universal ≤ (J : ℝ)^(1/4 : ℝ) at hlarge
    linarith
  linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

noncomputable def harmonicG (n X : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 X, BandTail.g n k / (k : ℝ)

noncomputable def harmonicF (n X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X, BandTail.F n q / (q : ℝ)

theorem g_unit_interval (n k : ℕ) : 0 ≤ BandTail.g n k ∧ BandTail.g n k ≤ 1 := by
  simp [BandTail.g]
  split_ifs <;> norm_num

private theorem harmonicG_sub (n : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    harmonicG n B - harmonicG n A =
      ∑ k ∈ Ioc A B, BandTail.g n k / (k : ℝ) := by
  have h := BandTail.prefix_split (fun k => BandTail.g n k / (k : ℝ)) hAB
  unfold harmonicG
  linarith

theorem harmonicG_mono (n : ℕ) : Monotone (harmonicG n) := by
  intro A B hAB
  have h := harmonicG_sub n hAB
  have hn : 0 ≤ ∑ k ∈ Ioc A B, BandTail.g n k / (k : ℝ) :=
    sum_nonneg fun k _ => div_nonneg (g_unit_interval n k).1 (Nat.cast_nonneg _)
  linarith

theorem g_boundary_le_mean (n X d : ℕ) (hX : 0 < X) (hd : 0 < d) :
    harmonicG n X - harmonicG n (X/d) ≤ (d : ℝ) * BandTail.gAvg n X := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hsub : Ioc (X/d) X ⊆ Icc 1 X := by
    intro k hk
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le (X/d)).trans_lt (mem_Ioc.mp hk).1), (mem_Ioc.mp hk).2⟩
  rw [harmonicG_sub n (Nat.div_le_self X d)]
  calc
    _ ≤ ∑ k ∈ Ioc (X/d) X, BandTail.g n k * ((d : ℝ)/X) := by
      apply sum_le_sum
      intro k hk
      have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
      have hxk := (Nat.div_lt_iff_lt_mul hd).mp (mem_Ioc.mp hk).1
      have hxkR : (X : ℝ) ≤ k * d := by exact_mod_cast hxk.le
      have hcoeff : (1 : ℝ)/(k : ℝ) ≤ (d : ℝ)/X :=
        (div_le_div_iff₀ hkR hXR).mpr (by nlinarith)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hcoeff (g_unit_interval n k).1
    _ ≤ ∑ k ∈ Icc 1 X, BandTail.g n k * ((d : ℝ)/X) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (g_unit_interval n k).1 (by positivity))
    _ = _ := by
      rw [← sum_mul]
      unfold BandTail.gAvg BandTail.gSum
      ring

theorem g_boundary_le_log (n X d : ℕ) (hd : 0 < d) :
    harmonicG n X - harmonicG n (X/d) ≤ 1 + Real.log d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  by_cases hX : X = 0
  · simp [hX, harmonicG]
    positivity
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hfloor := Nat.div_le_self X d
  have hQ : (0 : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by positivity
  have hdiv : (X : ℝ) / (((X / d : ℕ) : ℝ) + 1) ≤ d := by
    apply (div_le_iff₀ hQ).mpr
    exact_mod_cast (Nat.lt_mul_div_succ X hd).le
  have hlogs : Real.log (X : ℝ) - Real.log (((X / d : ℕ) : ℝ) + 1) ≤ Real.log d := by
    rw [← Real.log_div hXR.ne' hQ.ne']
    exact Real.log_le_log (div_pos hXR hQ) hdiv
  have hH := harmonic_le_one_add_log X
  have hL := log_add_one_le_harmonic (X/d)
  have hsum : (∑ k ∈ Ioc (X/d) X, (k : ℝ)⁻¹) =
      (harmonic X:ℝ) - (harmonic (X/d):ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    have hp := BandTail.prefix_split (fun k : ℕ => (k : ℝ)⁻¹) hfloor
    linarith
  rw [harmonicG_sub n hfloor]
  calc
    _ ≤ ∑ k ∈ Ioc (X/d) X, (k : ℝ)⁻¹ := by
      apply sum_le_sum
      intro k _
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg k)) (g_unit_interval n k).2
    _ = _ := hsum
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one] at hL
      linarith

theorem harmonic_doubling_lower (n A : ℕ) (hA : 0 < A) (t η : ℝ)
    (hlo : |BandTail.gAvg n A - t| ≤ η)
    (hhi : |BandTail.gAvg n (2*A) - t| ≤ η) :
    t/2 - (3/2)*η ≤ harmonicG n (2*A) - harmonicG n A := by
  have hAB : A ≤ 2*A := by omega
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBA := BandTail.prefix_split (BandTail.g n) hAB
  change BandTail.gSum n (2*A) = BandTail.gSum n A + _ at hBA
  have hweak : BandTail.gAvg n (2*A) - BandTail.gAvg n A / 2 ≤
      harmonicG n (2*A) - harmonicG n A := by
    rw [harmonicG_sub n hAB]
    calc
      _ = (∑ j ∈ Ioc A (2*A), BandTail.g n j) / ((2*A : ℕ) : ℝ) := by
        unfold BandTail.gAvg
        rw [← sub_eq_of_eq_add hBA]
        push_cast
        field_simp; ring
      _ ≤ _ := by
        rw [sum_div]
        apply sum_le_sum
        intro k hk
        apply div_le_div_of_nonneg_left (g_unit_interval n k).1
        · exact_mod_cast hA.trans (mem_Ioc.mp hk).1
        · exact_mod_cast (mem_Ioc.mp hk).2
  linarith [(abs_le.mp hlo).2, (abs_le.mp hhi).1]

theorem harmonic_dyadic_lower (n : ℕ) (t η : ℝ) :
    ∀ (L A : ℕ), 0 < A →
      (∀ j ≤ L, |BandTail.gAvg n (2^j*A) - t| ≤ η) →
      (L : ℝ) * (t/2 - (3/2)*η) ≤ harmonicG n (2^L*A) - harmonicG n A := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    intro A hA hnear
    have hm := ih A hA (fun j hj => hnear j (by omega))
    have ht : 0 < 2^L*A := Nat.mul_pos (pow_pos (by decide) _) hA
    have hh := harmonic_doubling_lower n (2^L*A) ht t η (hnear L (by omega)) (by
      simpa only [pow_succ', mul_assoc] using hnear (L+1) le_rfl)
    push_cast
    rw [pow_succ', mul_assoc]
    linarith

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter ArithmeticFunction
open scoped Topology

private theorem sum_divisors_reindex (X : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v) =
      ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := by
  classical
  let S := Icc 1 X
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
        hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hh; exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hh).2,by omega⟩
  calc
    _ = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), f v :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), f v :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hkd : (S.filter fun k => d*k∈S)=Icc 1 (X/d) := by
        ext k
        simp only [S,mem_filter,mem_Icc]
        constructor
        · rintro ⟨⟨hk,_⟩,_,hdk⟩
          exact ⟨hk,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
        · rintro ⟨hk,hkx⟩
          exact ⟨⟨hk,hkx.trans (Nat.div_le_self _ _)⟩,Nat.mul_pos hd0 hk,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
      rw [←sum_filter,hkd]

theorem harmonicF_convolution (n X : ℕ) :
    harmonicF n X = ∑ d ∈ Icc 1 X, BandTail.z n d * harmonicG n (X/d) := by
  let f := fun v : ℕ × ℕ => BandTail.z n v.1 * (BandTail.g n v.2 / (v.2 : ℝ))
  calc
    _ = ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v := by
      apply sum_congr rfl
      intro q _
      rw [BandTail.convolution n,mul_comm (BandTail.g n) (BandTail.h n),ArithmeticFunction.mul_apply,sum_div]
      apply sum_congr rfl
      intro v hv
      change BandTail.h n v.1*BandTail.g n v.2/(q:ℝ) =
        (BandTail.h n v.1/(v.1:ℝ))*(BandTail.g n v.2/(v.2:ℝ))
      rw [←(Nat.mem_divisorsAntidiagonal.mp hv).1, Nat.cast_mul,div_eq_mul_inv,mul_inv]
      simp only [div_eq_mul_inv]
      ring
    _ = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := sum_divisors_reindex X f
    _ = _ := by simp [f,harmonicG,mul_sum]

theorem absolute_prefix_le (n X : ℕ) :
    (∑ q ∈ Icc 1 X, |BandTail.F n q|) ≤ BandTail.universal * (X:ℝ) := by
  classical
  let f : ℕ × ℕ → ℝ := fun v => |BandTail.h n v.1|
  calc
    _ ≤ ∑ q ∈ Icc 1 X, ∑ v ∈ q.divisorsAntidiagonal, f v := by
      apply sum_le_sum
      intro q _
      rw [BandTail.convolution n,mul_comm (BandTail.g n) (BandTail.h n),ArithmeticFunction.mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro v _
      rw [abs_mul,abs_of_nonneg (g_unit_interval n v.2).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (g_unit_interval n v.2).2
    _ = ∑ d ∈ Icc 1 X, ∑ k ∈ Icc 1 (X/d), f (d,k) := sum_divisors_reindex X f
    _ ≤ ∑ d ∈ Icc 1 X, |BandTail.z n d| * (X:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd0 := (mem_Icc.mp hd).1
      have hdR : (0:ℝ)<d := by exact_mod_cast hd0
      have hdiv : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/(d:ℝ) := by
        apply (le_div_iff₀ hdR).2
        exact_mod_cast Nat.div_mul_le_self X d
      calc
        _ = ((X/d:ℕ):ℝ)*|BandTail.h n d| := by
          simp [f,Nat.card_Icc,nsmul_eq_mul]
        _ ≤ ((X:ℝ)/(d:ℝ))*|BandTail.h n d| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
        _ = _ := by
          rw [BandTail.z,ArithmeticFunction.coe_mk,abs_div,abs_of_pos hdR]
          ring
    _ = (∑ d ∈ Icc 1 X, |BandTail.z n d|) * (X:ℝ) := (sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using BandTail.uniformTail n 1 (Icc 1 X) (by decide) (fun d hd => (mem_Icc.mp hd).1)

theorem harmonic_convolution_interval (n K X : ℕ) (hKX : K ≤ X) :
    (∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ)) =
      ∑ d ∈ Icc 1 X, BandTail.z n d * (harmonicG n (X/d)-harmonicG n (K/d)) := by
  have hsub := BandTail.prefix_split (fun q => BandTail.F n q / (q:ℝ)) hKX
  have hsub' : (∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ)) = harmonicF n X-harmonicF n K := by
    unfold harmonicF
    linarith
  have hK :
      ∑ d ∈ Icc 1 K, BandTail.z n d * harmonicG n (K/d) =
        ∑ d ∈ Icc 1 X, BandTail.z n d * harmonicG n (K/d) := by
    apply sum_subset (Icc_subset_Icc_right hKX)
    intro d hd hnot
    have hdK : K<d := by
      simp only [mem_Icc,not_and] at hnot
      have hd' := mem_Icc.mp hd
      omega
    simp [Nat.div_eq_of_lt hdK,harmonicG]
  rw [hsub',harmonicF_convolution n X,harmonicF_convolution n K,hK,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem uniform_log_tail (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ ∀ n : ℕ, ∀ s : Finset ℕ, (∀ d ∈ s, J ≤ d) →
      (∑ d ∈ s, |BandTail.z n d| *(1+Real.log d)) ≤ ε := by
  have hC : 0 < BandTail.universal := Real.exp_pos _
  let τ := ε/(2*BandTail.universal)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hm := ((isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/4)).comp_tendsto hc).bound hτ
  have hlog := (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop (1:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and hlog)
  filter_upwards [eventually_ge_atTop (max N 1)] with J hJ
  have hJ' : 0<J := lt_of_lt_of_le (by decide : 0<1) ((le_max_right N 1).trans hJ)
  refine ⟨hJ',?_⟩
  intro n s hs
  have hbound (d : ℕ) (hd : d ∈ s) : |BandTail.z n d| *(1+Real.log d) ≤
      (ε/BandTail.universal)*BandTail.w n d := by
    have hdJ := hs d hd
    have hd0 := hJ'.trans_le hdJ
    have hz : (0:ℝ)<(d:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hd0) _
    obtain ⟨ha,hb⟩ := hN d ((le_max_left N 1).trans (hJ.trans hdJ))
    change ‖(Real.log (d:ℝ))^(1:ℝ)‖ ≤ τ*‖(d:ℝ)^(1/4:ℝ)‖ at ha
    change 1 ≤ Real.log (d:ℝ) at hb
    rw [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤Real.log (d:ℝ)),
      Real.norm_eq_abs,abs_of_pos hz] at ha
    have hh : 1+Real.log (d:ℝ) ≤ (ε/BandTail.universal)*(d:ℝ)^(1/4:ℝ) := by
      have hτ' : 2*τ=ε/BandTail.universal := by dsimp [τ]; ring
      rw [←hτ',mul_assoc]
      linarith
    calc
      _ ≤ (BandTail.w n d/(d:ℝ)^(1/4:ℝ))*(1+Real.log d) :=
        mul_le_mul_of_nonneg_right (BandTail.tailTerm n d d hd0 le_rfl) (by linarith)
      _ ≤ (BandTail.w n d/(d:ℝ)^(1/4:ℝ))*((ε/BandTail.universal)*(d:ℝ)^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (div_nonneg (BandTail.w_nonneg n d) hz.le)
      _ = _ := by field_simp
  have hu : ∑ d ∈ s, BandTail.w n d ≤ BandTail.universal := by
    apply le_trans _ (BandTail.uniformPrefix n (s.sup id))
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact mem_Icc.mpr ⟨hJ'.trans_le (hs d hd),le_sup (f:=id) hd⟩
    · intro d _ _
      exact BandTail.w_nonneg n d
  calc
    _ ≤ ∑ d ∈ s, (ε/BandTail.universal)*BandTail.w n d := sum_le_sum hbound
    _ = (ε/BandTail.universal)*(∑ d ∈ s,BandTail.w n d) := (mul_sum ..).symm
    _ ≤ (ε/BandTail.universal)*BandTail.universal := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by field_simp

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

private theorem harmonic_diff_boundary (n K X d : ℕ) :
    harmonicG n (X/d) - harmonicG n (K/d) -
      (harmonicG n X - harmonicG n K) =
      (harmonicG n K - harmonicG n (K/d)) -
      (harmonicG n X - harmonicG n (X/d)) := by ring

private theorem harmonic_diff_abs (n K X d : ℕ) :
    |harmonicG n (X/d) - harmonicG n (K/d) -
      (harmonicG n X - harmonicG n K)| ≤
      (harmonicG n K - harmonicG n (K/d)) +
      (harmonicG n X - harmonicG n (X/d)) := by
  rw [harmonic_diff_boundary]
  have hK := sub_nonneg.mpr (harmonicG_mono n (Nat.div_le_self K d))
  have hX := sub_nonneg.mpr (harmonicG_mono n (Nat.div_le_self X d))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem gAvg_nonneg (n X : ℕ) : 0 ≤ BandTail.gAvg n X := by
  unfold BandTail.gAvg BandTail.gSum
  exact div_nonneg (sum_nonneg fun k _ => (g_unit_interval n k).1) (by positivity)

theorem harmonic_convolution_lower (n K X J : ℕ) (hK : 0 < K) (hKX : K ≤ X)
    (hJX : J ≤ X) (e : ℝ)
    (hZ : (1/8 : ℝ) ≤ ∑ d ∈ Icc 1 X, BandTail.z n d)
    (hlog : (∑ d ∈ Ioc J X, |BandTail.z n d| * (1 + Real.log d)) ≤ e) :
    (1/8 : ℝ) * (harmonicG n X - harmonicG n K) -
      (J : ℝ) * BandTail.universal * (BandTail.gAvg n K + BandTail.gAvg n X) - 2*e ≤
      ∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ) := by
  let A := harmonicG n X - harmonicG n K
  let D (d : ℕ) := harmonicG n (X/d) - harmonicG n (K/d) - A
  let t := BandTail.gAvg n K + BandTail.gAvg n X
  have ht := add_nonneg (gAvg_nonneg n K) (gAvg_nonneg n X)
  have hpos := sub_nonneg.mpr (harmonicG_mono n hKX)
  have hlow (d : ℕ) : -(abs (BandTail.z n d) * abs (D d)) ≤ BandTail.z n d * D d := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hsmall : -((J : ℝ) * BandTail.universal * t) ≤ ∑ d ∈ Icc 1 J, BandTail.z n d * D d := by
    have habs (d : ℕ) (hd : d ∈ Icc 1 J) : |D d| ≤ (J : ℝ) * t := by
      have hd0 := (mem_Icc.mp hd).1
      calc
        _ ≤ _ := harmonic_diff_abs n K X d
        _ ≤ (d : ℝ) * t := by
          dsimp [t]
          rw [mul_add]
          exact add_le_add (g_boundary_le_mean n K d hK hd0)
            (g_boundary_le_mean n X d (hK.trans_le hKX) hd0)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) ht
    have hU : (∑ d ∈ Icc 1 J, |BandTail.z n d|) ≤ BandTail.universal := by
      simpa using BandTail.uniformTail n 1 (Icc 1 J) (by decide) (fun d hd => (mem_Icc.mp hd).1)
    calc
      _ = -(BandTail.universal * ((J : ℝ) * t)) := by ring
      _ ≤ -((∑ d ∈ Icc 1 J, |BandTail.z n d|) * ((J : ℝ) * t)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hU (mul_nonneg (Nat.cast_nonneg J) ht))
      _ = ∑ d ∈ Icc 1 J, -(|BandTail.z n d| * ((J : ℝ) * t)) := by rw [sum_neg_distrib, sum_mul]
      _ ≤ _ := sum_le_sum fun d hd =>
        (neg_le_neg (mul_le_mul_of_nonneg_left (habs d hd) (abs_nonneg _))).trans (hlow d)
  have hlarge : -(2*e) ≤ ∑ d ∈ Ioc J X, BandTail.z n d * D d := by
    have habs (d : ℕ) (hd : d ∈ Ioc J X) : |D d| ≤ 2 * (1 + Real.log d) := by
      have hd0 := (Nat.zero_le J).trans_lt (mem_Ioc.mp hd).1
      calc
        _ ≤ _ := harmonic_diff_abs n K X d
        _ ≤ (1 + Real.log d) + (1 + Real.log d) := by
          exact add_le_add (g_boundary_le_log n K d hd0) (g_boundary_le_log n X d hd0)
        _ = _ := by ring
    calc
      _ ≤ -(2*(∑ d ∈ Ioc J X, |BandTail.z n d| * (1 + Real.log d))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hlog (by norm_num))
      _ = ∑ d ∈ Ioc J X, -(|BandTail.z n d| * (2 * (1 + Real.log d))) := by
        rw [sum_neg_distrib, mul_sum]
        congr 1
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ _ := sum_le_sum fun d hd =>
        (neg_le_neg (mul_le_mul_of_nonneg_left (habs d hd) (abs_nonneg _))).trans (hlow d)
  have hsplit := BandTail.prefix_split (fun d => BandTail.z n d * D d) hJX
  rw [harmonic_convolution_interval n K X hKX]
  have hrewrite : (∑ d ∈ Icc 1 X, BandTail.z n d *
      (harmonicG n (X/d) - harmonicG n (K/d))) =
      (∑ d ∈ Icc 1 X, BandTail.z n d) * A + ∑ d ∈ Icc 1 X, BandTail.z n d * D d := by
    rw [sum_mul, ←sum_add_distrib]
    apply sum_congr rfl
    intro d _
    dsimp [D]
    ring
  rw [hrewrite, hsplit]
  change (1/8 : ℝ) * A - (J : ℝ)*BandTail.universal*t - 2*e ≤ _
  linarith [mul_le_mul_of_nonneg_right hZ hpos]

end GoldbachGRHSignedModel

namespace GoldbachGRHSignedModel

open Finset Filter
open scoped Topology

theorem harmonic_suffix_floor (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ n X : ℕ, Even n → K ≤ X →
      -ε ≤ ∑ q ∈ Ioc K X, BandTail.F n q / (q:ℝ) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (correction_prefix_eighth.and (uniform_log_tail (ε/4) (by positivity)))
  obtain ⟨hJ₀,_⟩ := (hJ J le_rfl).1
  obtain ⟨m,hm⟩ := exists_nat_ge (16 * ((J:ℝ) * BandTail.universal))
  let L := m+1
  let T : ℕ := 2^L
  have hT : 0 < T := pow_pos (by decide) _
  have hC : (1:ℝ) ≤ 2*(T:ℝ) := by
    have ht' : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hL : (0:ℝ) < L := by exact_mod_cast (Nat.zero_lt_succ m)
  have hLJ : (J:ℝ)*BandTail.universal ≤ (L:ℝ)/16 := by
    change (J:ℝ)*BandTail.universal ≤ ((m+1:ℕ):ℝ)/16
    push_cast
    linarith
  let η := ε/(L:ℝ)
  have hη : 0 < η := div_pos hε hL
  have hLη : (L:ℝ)*η=ε := by dsimp [η]; field_simp
  obtain ⟨M,hM⟩ := eventually_atTop.mp (BandTail.mean_slow (2*(T:ℝ)) η hC hη)
  have hR : 1 ≤ T*T := Nat.mul_pos hT hT
  obtain ⟨N,hN⟩ := BandTail.uniform_prefix_floor (T*T) hR ε hε
  refine ⟨max J (max M N),?_⟩
  intro K hK₀ n X hn hKX
  have hJK : J ≤ K := (le_max_left J (max M N)).trans hK₀
  have hMK : M ≤ K := ((le_max_left M N).trans (le_max_right J (max M N))).trans hK₀
  have hNK : N ≤ K := ((le_max_right M N).trans (le_max_right J (max M N))).trans hK₀
  have hK : 0 < K := hJ₀.trans_le hJK
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  by_cases hnear : X ≤ (T*T)*K
  · have hh := BandTail.weighted_prefix_lower K X (BandTail.F n)
      (fun q => (q:ℝ)⁻¹) (ε*(K:ℝ)) hKX (by positivity)
      (fun i _ => by positivity)
      (fun i hi => by
        apply inv_anti₀
        · exact_mod_cast hK.trans_le hi
        · exact_mod_cast Nat.le_succ i)
      (fun i hi hiX => hN K hNK n i hi (hiX.trans hnear))
    have hEq : -(ε*(K:ℝ)*(K:ℝ)⁻¹) = -ε := by field_simp
    rw [hEq] at hh
    simpa [div_eq_mul_inv] using hh
  · let B := X/T
    have hfar : (T*T)*K ≤ X := le_of_lt (lt_of_not_ge hnear)
    have hKB : T*K ≤ B := by
      apply (Nat.le_div_iff_mul_le hT).2
      calc
        T*K*T = (T*T)*K := by ring
        _ ≤ X := hfar
    have hB : 0<B := (Nat.mul_pos hT hK).trans_le hKB
    have hBX : T*B ≤ X := Nat.mul_div_le X T
    have hXT : X ≤ 2*T*B := by
      have hmod := Nat.mod_lt X hT
      have hdiv : X % T + T * B = X := Nat.mod_add_div X T
      have hTB : T ≤ T*B := by
        simpa using Nat.mul_le_mul_left T (show 1≤B from hB)
      have he : 2*T*B=T*B+T*B := by ring
      rw [he]
      omega
    have hdT (j : ℕ) (hj : j≤L) : (2:ℕ)^j≤T := Nat.pow_le_pow_right (by decide) hj
    have hd1 (j : ℕ) : 1≤(2:ℕ)^j := pow_pos (by decide : 0<(2:ℕ)) j
    have hKm (j : ℕ) : K ≤ 2^j*K := by simpa using Nat.mul_le_mul_right K (hd1 j)
    have hBm (j : ℕ) : B ≤ 2^j*B := by simpa using Nat.mul_le_mul_right B (hd1 j)
    have hslowK (j : ℕ) (hj : j≤L) : |BandTail.gAvg n (2^j*K)-BandTail.gAvg n K| ≤ η := by
      apply hM (2^j*K) (hMK.trans (hKm j)) K hK (hKm j) _ n
      have hx : (2:ℕ)^j*K≤T*K := Nat.mul_le_mul_right K (hdT j hj)
      have hx' : (((2:ℕ)^j*K : ℕ):ℝ) ≤ (T:ℝ)*(K:ℝ) := by exact_mod_cast hx
      nlinarith [show (0:ℝ)≤(T:ℝ)*(K:ℝ) by positivity]
    have hslowX (j : ℕ) (hj : j≤L) : |BandTail.gAvg n (2^j*B)-BandTail.gAvg n X| ≤ η := by
      rw [abs_sub_comm]
      apply hM X (hMK.trans hKX) (2^j*B) (hB.trans_le (hBm j))
        ((Nat.mul_le_mul_right B (hdT j hj)).trans hBX) _ n
      have hXj : X ≤ 2*T*(2^j*B) := hXT.trans (Nat.mul_le_mul_left (2*T) (hBm j))
      exact_mod_cast hXj
    have hnearK := harmonic_dyadic_lower n (BandTail.gAvg n K) η L K hK hslowK
    have hnearX := harmonic_dyadic_lower n (BandTail.gAvg n X) η L B hB hslowX
    have hmid := harmonicG_mono n hKB
    have hlast := harmonicG_mono n hBX
    change (L:ℝ)*(BandTail.gAvg n K/2 - (3/2)*η) ≤ harmonicG n (T*K)-harmonicG n K at hnearK
    change (L:ℝ)*(BandTail.gAvg n X/2 - (3/2)*η) ≤ harmonicG n (T*B)-harmonicG n B at hnearX
    have hlong : ((L:ℝ)/2)*(BandTail.gAvg n K+BandTail.gAvg n X)-3*ε ≤
      harmonicG n X-harmonicG n K := by linarith
    have hJX := hJK.trans hKX
    have hZ := (hJ X hJX).1.2 n hn
    have hlog := (hJ J le_rfl).2.2 n (Ioc J X) (fun d hd => (mem_Ioc.mp hd).1.le)
    have hlower := harmonic_convolution_lower n K X J hK hKX hJX (ε/4) hZ hlog
    have hdom := mul_le_mul_of_nonneg_right hLJ
      (add_nonneg (gAvg_nonneg n K) (gAvg_nonneg n X))
    linarith

end GoldbachGRHSignedModel


namespace GoldbachGRHSignedModel

open Finset

theorem coefficient_re_eq (n q : ℕ) (hq : 0 < q) :
    (GoldbachExplicitModeledMajor.coefficient q n).re = BandTail.F n q / (q:ℝ) := by
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [BandTail.F,hqR]

end GoldbachGRHSignedModel

namespace PEqualNP.Outside

open Finset MeasureTheory
open scoped ComplexConjugate Interval

private theorem frontierPhase_conj (x : ℝ) :
    conj (frontierPhase x) = frontierPhase (-x) := by
  unfold frontierPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private noncomputable def frontierModelRadius (n T q : ℕ) : ℝ :=
  (T : ℝ) / ((max 1 q : ℕ) * n)

private noncomputable def frontierModelNormMass (n T q : ℕ) : ℝ :=
  GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n T q) / (n : ℝ)

noncomputable def frontierMajorArcModel (n q a : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
    GoldbachExplicitModeledMajor.kernel n (t - (a : ℝ) / q)

private noncomputable def frontierModelWindow (n T q : ℕ) : ℂ :=
  ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
    ∫ t in (a : ℝ) / q - frontierModelRadius n T q..
        (a : ℝ) / q + frontierModelRadius n T q,
      frontierMajorArcModel n q a t ^ 2 * frontierPhase (-(n : ℝ) * t)

noncomputable def frontierModelAnnulusSum (n Q U H : ℕ) : ℂ :=
  Finset.sum (Ioc Q U) (fun q => frontierModelWindow n H q - frontierModelWindow n Q q)

private theorem frontier_model_center_sum (n q : ℕ) (hq : 2 ≤ q) :
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          frontierPhase (-(n : ℝ) * ((a : ℝ) / q)) =
      GoldbachExplicitModeledMajor.coefficient q n := by
  have hA : (range (q + 1)).filter (fun a => Nat.Coprime a q) =
      (range q).filter (fun a => Nat.Coprime a q) := by
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ha, hc⟩
      have hne : a ≠ q := by
        intro he
        subst a
        have hq1 : q = 1 := by simpa [Nat.Coprime] using hc
        omega
      exact ⟨by omega, hc⟩
    · rintro ⟨ha, hc⟩
      exact ⟨by omega, hc⟩
  have hsum :
      (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        frontierPhase (-(n : ℝ) * ((a : ℝ) / q))) =
        conj (GoldbachExplicitModeledMajor.ram q n) := by
    unfold GoldbachExplicitModeledMajor.ram
    rw [map_sum]
    apply sum_congr rfl
    intro a ha
    have := frontierPhase_conj ((n : ℝ) * (a : ℝ) / q)
    convert this.symm using 1 <;> congr 1 <;> ring
  rw [hA, hsum, ← GoldbachExplicitModeledMajor.ram_one_eq_moebius]
  simp [GoldbachExplicitModeledMajor.coefficient]

private theorem frontier_model_window_re (n T q : ℕ) (hq : 2 ≤ q) :
    (frontierModelWindow n T q).re =
      (GoldbachExplicitModeledMajor.coefficient q n).re *
        GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n T q) := by
  classical
  have hIntegral (a : ℕ) :
      (∫ t in (a : ℝ) / q - frontierModelRadius n T q..
          (a : ℝ) / q + frontierModelRadius n T q,
        frontierMajorArcModel n q a t ^ 2 * frontierPhase (-(n : ℝ) * t)) =
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          frontierPhase (-(n : ℝ) * ((a : ℝ) / q)) *
            (GoldbachExplicitModeledMajor.kernelMass n
              (frontierModelRadius n T q) : ℂ) := by
    simpa [frontierMajorArcModel, frontierModelRadius, frontierPhase,
      GoldbachExplicitModeledMajor.phase] using
      (GoldbachExplicitModeledMajor.windowIntegral n ((a : ℝ) / q)
        (frontierModelRadius n T q)
        (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))))
  unfold frontierModelWindow
  simp_rw [hIntegral]
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    frontier_model_center_sum n q hq]
  simp [Complex.mul_re]

/-- The model annulus uses the same reduced Farey centers and denominator band as
the existing frontier rings. -/
def frontierModelRingSet (n Q H q a : ℕ) : Set ℝ :=
  {t | (Q : ℝ) / ((q : ℝ) * n) < |t - (a : ℝ) / q| ∧
    |t - (a : ℝ) / q| ≤ (H : ℝ) / ((q : ℝ) * n)}

private theorem frontier_abs_le_iff {c r x : ℝ} :
    |x - c| ≤ r ↔ c - r ≤ x ∧ x ≤ c + r := by
  rw [abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

private theorem frontier_radius_lt_abs_iff {c r x : ℝ} (hr : 0 ≤ r) :
    r < |x - c| ↔ x < c - r ∨ c + r < x := by
  constructor
  · intro h
    rcases le_total 0 (x - c) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h
      right
      linarith
    · rw [abs_of_nonpos hneg] at h
      left
      linarith
  · rintro (hl | hu)
    · have hx : x - c < 0 := by linarith
      rw [abs_of_neg hx]
      linarith
    · have hx : 0 < x - c := by linarith
      rw [abs_of_pos hx]
      linarith

private theorem frontierModelRingSet_eq_Icc_sdiff (n Q H q a : ℕ)
    (hn : 0 < n) (hQ : 1 ≤ Q) (hQH : Q ≤ H) (hq : 1 ≤ q) :
    frontierModelRingSet n Q H q a =
      Set.Icc ((a : ℝ) / q - (H : ℝ) / ((q : ℝ) * n))
          ((a : ℝ) / q + (H : ℝ) / ((q : ℝ) * n)) \
        Set.Icc ((a : ℝ) / q - (Q : ℝ) / ((q : ℝ) * n))
          ((a : ℝ) / q + (Q : ℝ) / ((q : ℝ) * n)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hden : 0 < (q : ℝ) * n := mul_pos hqR hnR
  have hrQ : 0 ≤ (Q : ℝ) / ((q : ℝ) * n) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  have hrH : 0 ≤ (H : ℝ) / ((q : ℝ) * n) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  have hrad : (Q : ℝ) / ((q : ℝ) * n) ≤ (H : ℝ) / ((q : ℝ) * n) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hQH) (le_of_lt hden)
  ext x
  simp only [frontierModelRingSet, Set.mem_setOf_eq, Set.mem_diff, Set.mem_Icc]
  rw [frontier_radius_lt_abs_iff hrQ, frontier_abs_le_iff]
  constructor
  · rintro ⟨hout, hlow, hhigh⟩
    refine ⟨⟨hlow, hhigh⟩, ?_⟩
    intro hin
    rcases hout with hlow' | hhigh'
    · exact (not_le_of_gt hlow') hin.1
    · exact (not_le_of_gt hhigh') hin.2
  · rintro ⟨⟨hlow, hhigh⟩, hnot⟩
    refine ⟨?_, hlow, hhigh⟩
    by_contra hout
    apply hnot
    constructor
    · exact le_of_not_gt (fun h => hout (Or.inl h))
    · exact le_of_not_gt (fun h => hout (Or.inr h))

private noncomputable def frontierModelRingTerm (n q a : ℕ) (t : ℝ) : ℂ :=
  frontierMajorArcModel n q a t ^ 2 * frontierPhase (-(n : ℝ) * t)

private theorem continuous_frontierModelRingTerm (n q a : ℕ) :
    Continuous (frontierModelRingTerm n q a) := by
  unfold frontierModelRingTerm frontierMajorArcModel
    GoldbachExplicitModeledMajor.kernel GoldbachExplicitModeledMajor.phase
    frontierPhase
  fun_prop

private theorem frontierModelRadius_eq_explicit (n T q : ℕ) (hq : 1 ≤ q) :
    frontierModelRadius n T q = (T : ℝ) / ((q : ℝ) * n) := by
  simp [frontierModelRadius, max_eq_right hq]

private theorem frontierModelRingIntegral_single (n Q H q a : ℕ)
    (hn : 0 < n) (hQ : 1 ≤ Q) (hQH : Q ≤ H) (hq : 1 ≤ q) :
    (∫ t in frontierModelRingSet n Q H q a, frontierModelRingTerm n q a t) =
      (∫ t in (a : ℝ) / q - frontierModelRadius n H q..
          (a : ℝ) / q + frontierModelRadius n H q, frontierModelRingTerm n q a t) -
        (∫ t in (a : ℝ) / q - frontierModelRadius n Q q..
          (a : ℝ) / q + frontierModelRadius n Q q, frontierModelRingTerm n q a t) := by
  let c : ℝ := (a : ℝ) / q
  let rQ : ℝ := (Q : ℝ) / ((q : ℝ) * n)
  let rH : ℝ := (H : ℝ) / ((q : ℝ) * n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q by omega)
  have hden : 0 < (q : ℝ) * n := mul_pos hqR hnR
  have hrQ : 0 ≤ rQ := by dsimp [rQ]; positivity
  have hrH : 0 ≤ rH := by dsimp [rH]; positivity
  have hrad : rQ ≤ rH := by
    dsimp [rQ, rH]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQH) (le_of_lt hden)
  have hRadQ : frontierModelRadius n Q q = rQ := by
    rw [frontierModelRadius_eq_explicit n Q q hq]
  have hRadH : frontierModelRadius n H q = rH := by
    rw [frontierModelRadius_eq_explicit n H q hq]
  have hSet : frontierModelRingSet n Q H q a =
      Set.Icc (c - rH) (c + rH) \ Set.Icc (c - rQ) (c + rQ) := by
    simpa [c, rQ, rH] using
      (frontierModelRingSet_eq_Icc_sdiff n Q H q a hn hQ hQH hq)
  have hInnerSub : Set.Icc (c - rQ) (c + rQ) ⊆ Set.Icc (c - rH) (c + rH) := by
    have hlow : c - rH ≤ c - rQ := by linarith
    have hhigh : c + rQ ≤ c + rH := by linarith
    exact Set.Icc_subset_Icc hlow hhigh
  have hInt : IntegrableOn (frontierModelRingTerm n q a) (Set.Icc (c - rH) (c + rH)) :=
    (continuous_frontierModelRingTerm n q a).continuousOn.integrableOn_compact isCompact_Icc
  rw [hSet, setIntegral_sdiff measurableSet_Icc hInt hInnerSub,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hrH]),
    ← intervalIntegral.integral_of_le (by linarith [hrQ]), hRadH, hRadQ]

theorem frontierModelRingIntegralSum_eq_annulusSum (n Q U H : ℕ)
    (hn : 0 < n) (hQ : 1 ≤ Q) (hQH : Q ≤ H) :
    (∑ q ∈ Ioc Q U,
      ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        (∫ t in frontierModelRingSet n Q H q a, frontierModelRingTerm n q a t)) =
      frontierModelAnnulusSum n Q U H := by
  classical
  unfold frontierModelAnnulusSum
  apply sum_congr rfl
  intro q hq
  have hq₁ : 1 ≤ q := by
    have := (mem_Ioc.mp hq).1
    omega
  unfold frontierModelWindow
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  exact frontierModelRingIntegral_single n Q H q a hn hQ hQH hq₁

theorem mediumFareyRings_eq_frontierModelRingUnion (n Q U H : ℕ) :
    mediumFareyRings n Q U H =
      ⋃ q ∈ Ioc Q U, ⋃ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
        frontierModelRingSet n Q H q a := by
  ext t
  simp only [mediumFareyRings, frontierModelRingSet, Set.mem_setOf_eq,
    Set.mem_iUnion, mem_Ioc, mem_filter, mem_range]
  constructor
  · rintro ⟨q, a, hqQ, hqU, ha, hcop, hinner, houter⟩
    exact ⟨q, ⟨hqQ, hqU⟩, a, ⟨by omega, hcop⟩, hinner, houter⟩
  · rintro ⟨q, ⟨hqQ, hqU⟩, a, ⟨ha, hcop⟩, hinner, houter⟩
    exact ⟨q, a, hqQ, hqU, by omega, hcop, hinner, houter⟩

theorem eventually_frontierRemSkirtSet_eq_model_ring_union :
    ∀ᶠ n : ℕ in atTop,
      frontierRemSkirtSet n =
        ⋃ q ∈ Ioc (frontierQ n) (frontierQ₁ n),
          ⋃ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
            frontierModelRingSet n (frontierQ n) (frontierH n) q a := by
  filter_upwards [eventually_remaining_skirt_is_medium_rings] with n hn
  rw [frontierRemSkirtSet, hn]
  exact mediumFareyRings_eq_frontierModelRingUnion n _ _ _

theorem frontierModelAnnulusSum_re (n Q U H : ℕ) (hQ : 1 ≤ Q) :
    (frontierModelAnnulusSum n Q U H).re =
      ∑ q ∈ Ioc Q U,
        (GoldbachExplicitModeledMajor.coefficient q n).re *
          (GoldbachExplicitModeledMajor.kernelMass n
              ((H : ℝ) / ((q : ℝ) * n)) -
            GoldbachExplicitModeledMajor.kernelMass n
              ((Q : ℝ) / ((q : ℝ) * n))) := by
  unfold frontierModelAnnulusSum
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro q hq
  have hq2 : 2 ≤ q := by have := (mem_Ioc.mp hq).1; omega
  rw [Complex.sub_re, frontier_model_window_re n H q hq2,
    frontier_model_window_re n Q q hq2]
  simp [frontierModelRadius, max_eq_right (show 1 ≤ q from by omega)]
  ring

/- The geometric-series tail estimate below follows the minor-arc L² argument
from goldbach-proofs PR #2486. -/
private theorem frontier_kernel_norm_le (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1 / 2) :
    ‖GoldbachExplicitModeledMajor.kernel n t‖ ≤ 1 / (2 * t) := by
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hphase : z = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    dsimp [z]
    congr 1
    push_cast
    ring
  have harg : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le ht.le)]
    calc
      Real.pi * t ≤ Real.pi * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left ht' Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin : 2 * t ≤ |Real.sin (Real.pi * t)| := by
    calc
      2 * t = 2 / Real.pi * |Real.pi * t| := by
        rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht]
        field_simp [Real.pi_pos.ne']
      _ ≤ |Real.sin (Real.pi * t)| := Real.mul_abs_le_abs_sin harg
  have hdenom : 4 * t ≤ ‖z - 1‖ := by
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hunit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod :
      ‖∑ j ∈ range (n + 1), z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖z ^ (n + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hunit]
  have hscaled : ‖∑ j ∈ range (n + 1), z ^ j‖ * (4 * t) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
  have hterm (j : ℕ) :
      frontierPhase ((j : ℝ) * t) = z ^ j := by
    have he :
        (((2 * Real.pi * ((j : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
          (j : ℂ) * (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    unfold frontierPhase
    rw [he]
    change Complex.exp ((j : ℂ) * (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) = _
    simpa only [z] using Complex.exp_nat_mul ((((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) j
  unfold GoldbachExplicitModeledMajor.kernel
  change ‖∑ j ∈ range (n + 1), frontierPhase ((j : ℝ) * t)‖ ≤ _
  simp_rw [hterm]
  apply (le_div_iff₀ (mul_pos (by norm_num) ht)).2
  nlinarith only [hscaled]

private theorem frontier_kernel_even (n : ℕ) (t : ℝ) :
    ‖GoldbachExplicitModeledMajor.kernel n (-t)‖ ^ 2 =
      ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2 := by
  have hK : GoldbachExplicitModeledMajor.kernel n (-t) =
      conj (GoldbachExplicitModeledMajor.kernel n t) := by
    change (∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * (-t))) =
      conj (∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * t))
    rw [map_sum]
    apply sum_congr rfl
    intro k hk
    rw [show (k : ℝ) * (-t) = -((k : ℝ) * t) by ring, ← frontierPhase_conj]
  rw [hK]
  simp

private noncomputable def frontierPoly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range N, b k * frontierPhase ((k : ℝ) * t)

private theorem frontier_mode_integral (m : ℤ) :
    (∫ t in (0 : ℝ)..1, frontierPhase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [frontierPhase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : frontierPhase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold frontierPhase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem frontierPhase_int (m : ℤ) : frontierPhase (m : ℝ) = 1 := by
  unfold frontierPhase
  rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
    push_cast
    ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem frontier_kernel_periodic (n : ℕ) :
    Function.Periodic (GoldbachExplicitModeledMajor.kernel n) 1 := by
  intro t
  unfold GoldbachExplicitModeledMajor.kernel
  change (∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * (t + 1))) =
    ∑ k ∈ range (n + 1), frontierPhase ((k : ℝ) * t)
  apply sum_congr rfl
  intro k hk
  rw [show (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) by ring,
    frontierPhase_add]
  have hunit : frontierPhase (k : ℝ) = 1 := by
    convert frontierPhase_int (k : ℤ) using 1 <;> norm_cast
  simp [hunit]

private theorem frontier_parseval (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖frontierPoly N b t‖ ^ 2) =
      ∑ k ∈ range N, ‖b k‖ ^ 2 := by
  let term (k j : ℕ) (t : ℝ) :=
    (conj (b k) * b j) * frontierPhase ((((j : ℤ) - (k : ℤ)) : ℝ) * t)
  let cross (t : ℝ) := ∑ k ∈ range N, ∑ j ∈ range N, term k j t
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term frontierPhase
    fun_prop
  have hcross : Continuous cross := continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun j _ => hc k j
  have hexpand (t : ℝ) : ((‖frontierPoly N b t‖ ^ 2 : ℝ) : ℂ) = cross t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [frontierPoly, cross, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    simp only [map_mul, frontierPhase_conj, Int.cast_sub, Int.cast_natCast]
    rw [show ((j : ℝ) - (k : ℝ)) * t = -((k : ℝ) * t) + (j : ℝ) * t by ring,
      frontierPhase_add]
    ring
  have hint : (∫ t in (0 : ℝ)..1, cross t) =
      (↑(∑ k ∈ range N, ‖b k‖ ^ 2) : ℂ) := by
    dsimp only [cross]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _),
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    have hmode (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
        (conj (b k) * b j) * (if j = k then (1 : ℂ) else 0) := by
      have hm : (∫ t in (0 : ℝ)..1,
          frontierPhase (((j : ℝ) - (k : ℝ)) * t)) = if j = k then 1 else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.ofNat_inj]
          using frontier_mode_integral ((j : ℤ) - (k : ℤ))
      dsimp [term]
      rw [intervalIntegral.integral_const_mul]
      exact congrArg ((conj (b k) * b j) * ·) hm
    simp only [hmode]
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    · intro j _ hne
      simp [hne]
  have hre : (∫ t in (0 : ℝ)..1, (cross t).re) =
      (∫ t in (0 : ℝ)..1, cross t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_re (hcross.intervalIntegrable (0 : ℝ) 1).1
  calc
    _ = ∫ t in (0 : ℝ)..1, (cross t).re := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
    _ = _ := by rw [hre, hint, Complex.ofReal_re]

private theorem frontier_kernel_full_parseval (n : ℕ) :
    GoldbachExplicitModeledMajor.kernelMass n (1 / 2) = (n : ℝ) + 1 := by
  let F : ℝ → ℝ := fun t => ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2
  have hperiod : Function.Periodic F 1 := by
    intro t
    dsimp [F]
    rw [frontier_kernel_periodic n]
  have hshift := hperiod.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at hshift
  unfold GoldbachExplicitModeledMajor.kernelMass
  change (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), F t) = _
  calc
    _ = ∫ t in (0 : ℝ)..1, F t := hshift
    _ = _ := by
      simpa [F, GoldbachExplicitModeledMajor.kernel,
        GoldbachExplicitModeledMajor.phase, frontierPoly, frontierPhase] using
        (frontier_parseval (n + 1) (fun _ => (1 : ℂ)))

theorem frontierKernel_mass_loss (n : ℕ) {r : ℝ} (hr : 0 < r) (hh : r ≤ 1 / 2) :
    0 ≤ (n : ℝ) + 1 - GoldbachExplicitModeledMajor.kernelMass n r ∧
      (n : ℝ) + 1 - GoldbachExplicitModeledMajor.kernelMass n r ≤ 1 / (2 * r) := by
  let F : ℝ → ℝ := fun t => ‖GoldbachExplicitModeledMajor.kernel n t‖ ^ 2
  let g : ℝ → ℝ := fun t => (1 / 4 : ℝ) * t ^ (-2 : ℤ)
  have hK : Continuous (GoldbachExplicitModeledMajor.kernel n) := by
    unfold GoldbachExplicitModeledMajor.kernel GoldbachExplicitModeledMajor.phase
    fun_prop
  have hF : Continuous F := by dsimp [F]; exact hK.norm.pow 2
  have hneg : (∫ t in (-(1 / 2 : ℝ))..(-r), F t) = ∫ t in r..(1 / 2 : ℝ), F t := by
    have hcomp : (∫ t in r..(1 / 2 : ℝ), F (-t)) =
        ∫ t in (-(1 / 2 : ℝ))..(-r), F t :=
      intervalIntegral.integral_comp_neg (f := F) (a := r) (b := (1 / 2 : ℝ))
    calc
      _ = ∫ t in r..(1 / 2 : ℝ), F (-t) := hcomp.symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact frontier_kernel_even n t
  have hsplit₁ :
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), F t) =
        (∫ t in (-(1 / 2 : ℝ))..(-r), F t) +
          ∫ t in (-r)..(1 / 2 : ℝ), F t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have hsplit₂ :
      (∫ t in (-r)..(1 / 2 : ℝ), F t) =
        (∫ t in (-r)..r, F t) + ∫ t in r..(1 / 2 : ℝ), F t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have htail :
      (∫ t in r..(1 / 2 : ℝ), F t) ≤ 1 / (4 * r) - 1 / 2 := by
    have hz : (0 : ℝ) ∉ Set.uIcc r (1 / 2) := by
      simp only [Set.uIcc_of_le hh, Set.mem_Icc]
      intro h
      linarith [h.1]
    have hgp : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume r (1 / 2) :=
      intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)
    have hg : IntervalIntegrable g volume r (1 / 2) := by
      convert hgp.const_mul (1 / 4 : ℝ) using 1 <;> ext t <;> rfl
    have hpoint (t : ℝ) (ht : t ∈ Set.Icc r (1 / 2)) : F t ≤ g t := by
      have htpos : 0 < t := hr.trans_le ht.1
      have hbound := frontier_kernel_norm_le n htpos ht.2
      dsimp [F, g]
      calc
        _ ≤ (1 / (2 * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = (1 / 4 : ℝ) * t ^ (-2 : ℤ) := by
          simp [zpow_neg, one_div]
          field_simp [htpos.ne']
          ring
    have hmono := intervalIntegral.integral_mono_on hh (hF.intervalIntegrable _ _) hg hpoint
    have hgi : (∫ t in r..(1 / 2 : ℝ), g t) = 1 / (4 * r) - 1 / 2 := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul,
        integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
      norm_num
      field_simp [hr.ne']
      ring
    rw [hgi] at hmono
    exact hmono
  have htail_nonneg : 0 ≤ ∫ t in r..(1 / 2 : ℝ), F t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hsplit :
      GoldbachExplicitModeledMajor.kernelMass n (1 / 2) =
        GoldbachExplicitModeledMajor.kernelMass n r +
          2 * (∫ t in r..(1 / 2 : ℝ), F t) := by
    unfold GoldbachExplicitModeledMajor.kernelMass
    dsimp only [F]
    rw [hsplit₁, hneg, hsplit₂]
    ring
  have hmiss :
      (n : ℝ) + 1 - GoldbachExplicitModeledMajor.kernelMass n r =
        2 * (∫ t in r..(1 / 2 : ℝ), F t) := by
    rw [← frontier_kernel_full_parseval n, hsplit]
    ring
  constructor
  · rw [hmiss]
    exact mul_nonneg (by norm_num) htail_nonneg
  · rw [hmiss]
    have h := mul_le_mul_of_nonneg_left htail (by norm_num : 0 ≤ (2 : ℝ))
    calc
      _ ≤ 2 * (1 / (4 * r) - 1 / 2) := h
      _ ≤ 1 / (2 * r) := by
        field_simp [hr.ne']
        nlinarith [hr]

private noncomputable def frontierModelNormalizedMass (n T q : ℕ) : ℝ :=
  GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n T q) / (n : ℝ)

private theorem frontier_kernel_mass_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ GoldbachExplicitModeledMajor.kernelMass n r := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  positivity

private theorem frontier_normalized_loss (n T q : ℕ) (hn : 0 < n)
    (hT : 0 < T) (hTn : 2 * T ≤ n) :
    0 ≤ ((n : ℝ) + 1) / (n : ℝ) - frontierModelNormalizedMass n T q ∧
      ((n : ℝ) + 1) / (n : ℝ) - frontierModelNormalizedMass n T q ≤
        (max 1 q : ℕ) / (2 * (T : ℝ)) := by
  let r := frontierModelRadius n T q
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hqR : (1 : ℝ) ≤ (max 1 q : ℕ) := by exact_mod_cast le_max_left 1 q
  have hqpos : (0 : ℝ) < (max 1 q : ℕ) := by linarith
  have hTnR : 2 * (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
  have hqn : (n : ℝ) ≤ (max 1 q : ℕ) * n := by
    have h := mul_le_mul_of_nonneg_right hqR hnR.le
    simpa only [one_mul] using h
  have hr : 0 < r := by dsimp [r, frontierModelRadius]; positivity
  have hr' : r ≤ 1 / 2 := by
    have hnum : 2 * (T : ℝ) ≤ (max 1 q : ℕ) * n := by
      nlinarith only [hTnR, hqn]
    have hdiv : (T : ℝ) / ((max 1 q : ℕ) * n) ≤ 1 / 2 := by
      apply (div_le_iff₀ (mul_pos hqpos hnR)).2
      nlinarith only [hnum]
    simpa [r, frontierModelRadius] using hdiv
  have hmass := frontierKernel_mass_loss n hr hr'
  change 0 ≤ ((n : ℝ) + 1) / (n : ℝ) -
      GoldbachExplicitModeledMajor.kernelMass n r / (n : ℝ) ∧
    ((n : ℝ) + 1) / (n : ℝ) -
      GoldbachExplicitModeledMajor.kernelMass n r / (n : ℝ) ≤ _
  rw [← sub_div]
  constructor
  · exact div_nonneg hmass.1 hnR.le
  · calc
      _ ≤ (1 / (2 * r)) / (n : ℝ) := div_le_div_of_nonneg_right hmass.2 hnR.le
      _ = (max 1 q : ℕ) / (2 * (T : ℝ)) := by
        dsimp [r, frontierModelRadius]
        field_simp [hnR.ne', hqpos.ne', hTR.ne']

private theorem frontierQ_eventually_ge (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ frontierQ n := by
  filter_upwards [eventually_ge_atTop (2 ^ m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n ≤ n + 2))
  have h₁ : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  have h₂ := Nat.mul_le_mul_left (Nat.log 2 (n + 2)) h₁
  exact h.trans (by simpa [frontierQ, pow_two] using h₂)

theorem frontierModelAnnulusSum_floor (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤
        (frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n)).re := by
  obtain ⟨Q₀, hTail⟩ :=
    GoldbachGRHSignedModel.harmonic_suffix_floor (ε / 4) (by positivity)
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * (|BandTail.universal| + 1) / ε)
  let R₀ := max 2 (max Q₀ P)
  filter_upwards [frontierQ_eventually_ge R₀, eventually_frontier_arcs_separated,
    eventually_ge_atTop (8 : ℕ)] with n hR hgeo hn8
  intro hEven
  let Q := frontierQ n
  let U := frontierQ₁ n
  let H := frontierH n
  let full := ((n : ℝ) + 1) / (n : ℝ)
  let a (q : ℕ) := (GoldbachExplicitModeledMajor.coefficient q n).re
  let taper (q : ℕ) := full - frontierModelNormalizedMass n Q q
  let wideLoss (q : ℕ) := full - frontierModelNormalizedMass n H q
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hQ : 2 ≤ Q := by
    dsimp [Q]
    exact le_trans (le_max_left 2 (max Q₀ P)) hR
  have hQ₀ : Q₀ ≤ Q := by
    dsimp [Q]
    exact le_trans (le_trans (le_max_left Q₀ P) (le_max_right 2 (max Q₀ P))) hR
  have hQP : (2 * (|BandTail.universal| + 1) / ε : ℝ) ≤ (Q : ℝ) := by
    have hPcast : (P : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show P ≤ Q from le_trans (le_max_right Q₀ P)
        (le_max_right 2 (max Q₀ P)) |>.trans hR)
    exact hP.trans hPcast
  have hQU : Q ≤ U := hgeo.1
  have hQH : Q ≤ H := hgeo.2.1
  have hUpos : 1 ≤ U := by
    have hx : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn8) (by norm_num)
    exact (Nat.le_floor_iff (by positivity)).2 hx
  have hscale := hgeo.2.2 U U hUpos le_rfl hUpos le_rfl
  have hHbudgetR : 2 * (H : ℝ) < (n : ℝ) := by
    have hUcast : (1 : ℝ) ≤ U := by exact_mod_cast hUpos
    have hle : 2 * (H : ℝ) ≤ (H : ℝ) * ((U : ℝ) + U) := by nlinarith
    exact lt_of_le_of_lt hle (by simpa [Nat.cast_add, two_mul] using hscale)
  have hHbudget : 2 * H ≤ n := by exact_mod_cast le_of_lt hHbudgetR
  have hQbudget : 2 * Q ≤ n := (Nat.mul_le_mul_left 2 hQH).trans hHbudget
  have hHpos : 0 < H := by omega
  have hQpos : 0 < Q := by omega
  have hfull₀ : 0 ≤ full := by dsimp [full]; positivity
  have hfull₂ : full ≤ 2 := by
    apply (div_le_iff₀ hnR).2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hnorm_nonneg (T q : ℕ) : 0 ≤ frontierModelNormalizedMass n T q := by
    unfold frontierModelNormalizedMass
    apply div_nonneg
    · apply frontier_kernel_mass_nonneg
      unfold frontierModelRadius
      positivity
    · exact hnR.le
  have hmono : Monotone taper := by
    intro q r hqr
    apply sub_le_sub_left
    unfold frontierModelNormalizedMass
    apply div_le_div_of_nonneg_right _ hnR.le
    apply GoldbachExplicitModeledMajor.kernelMass_mono
    · unfold frontierModelRadius
      positivity
    · unfold frontierModelRadius
      apply div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by exact_mod_cast (show 0 < max 1 q by omega)) hnR)
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast max_le_max (le_refl 1) hqr) hnR.le
  have hT₀ (q : ℕ) (hq : Q ≤ q) : 0 ≤ taper q := by
    have hloss := frontier_normalized_loss n Q q hn₀ hQpos hQbudget
    change 0 ≤ taper q
    simpa [taper, full, frontierModelNormalizedMass] using hloss.1
  have hT₂ : taper U ≤ 2 := by
    have hmass : 0 ≤ frontierModelNormalizedMass n Q U := hnorm_nonneg Q U
    dsimp [taper]
    linarith
  have hSigned := GoldbachGRHSignedModel.weighted_suffix_lower a (ε / 4)
    (by positivity) (U - Q) Q taper hmono
    (fun q hq => hT₀ q hq)
  rw [Nat.add_sub_of_le hQU] at hSigned
  have hT : -(ε / 2) ≤ ∑ q ∈ Ioc Q U, a q * taper q := by
    apply le_trans _ (hSigned ?_)
    · nlinarith [mul_le_mul_of_nonneg_left hT₂ (show 0 ≤ ε / 4 by positivity)]
    · intro k hk hkU
      have hh := hTail k (hQ₀.trans hk) n U hEven hkU
      refine hh.trans (le_of_eq (sum_congr rfl fun q hq => ?_))
      exact (GoldbachGRHSignedModel.coefficient_re_eq n q
        (by have := (mem_Ioc.mp hq).1; omega)).symm
  have hLoss (q : ℕ) (hq : q ∈ Ioc Q U) :
      |a q * wideLoss q| ≤ (1 / (2 * (H : ℝ))) * |BandTail.F n q| := by
    have hq₀ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq₀
    obtain ⟨hwl, hwu⟩ := frontier_normalized_loss n H q hn₀ hHpos hHbudget
    rw [max_eq_right hq₀] at hwu
    change 0 ≤ wideLoss q at hwl
    change wideLoss q ≤ _ at hwu
    rw [abs_mul, abs_of_nonneg hwl, show a q =
      (GoldbachExplicitModeledMajor.coefficient q n).re from rfl,
      GoldbachGRHSignedModel.coefficient_re_eq n q hq₀, abs_div, abs_of_pos hqR]
    calc
      _ ≤ (|BandTail.F n q| / (q : ℝ)) * ((q : ℝ) / (2 * (H : ℝ))) :=
        mul_le_mul_of_nonneg_left hwu (by positivity)
      _ = _ := by field_simp [hqR.ne', show (0 : ℝ) < H by exact_mod_cast hHpos]
  have hErr : |∑ q ∈ Ioc Q U, a q * wideLoss q| ≤ ε / 2 := by
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have hUR : (0 : ℝ) < U := by exact_mod_cast hUpos
    calc
      _ ≤ ∑ q ∈ Ioc Q U, |a q * wideLoss q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Ioc Q U, (1 / (2 * (H : ℝ))) * |BandTail.F n q| :=
        sum_le_sum hLoss
      _ = (1 / (2 * (H : ℝ))) * ∑ q ∈ Ioc Q U, |BandTail.F n q| := by rw [mul_sum]
      _ ≤ (1 / (2 * (H : ℝ))) * (BandTail.universal * (U : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
          (GoldbachGRHSignedModel.absolute_prefix_le n U)
        intro q hq
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hq
        exact mem_Icc.mpr ⟨by omega, h₂⟩
      _ = BandTail.universal / (512 * (Q : ℝ)) := by
        have hHcast : (H : ℝ) = 256 * (U : ℝ) * (Q : ℝ) := by
          dsimp [H, frontierH, U, Q]
          push_cast
          ring
        calc
          _ = BandTail.universal * ((U : ℝ) / (2 * (H : ℝ))) := by ring
          _ = BandTail.universal / (512 * (Q : ℝ)) := by
            rw [hHcast]
            field_simp [hUR.ne', hQR.ne']
            ring
      _ ≤ ε / 2 := by
        have hBound := (div_le_iff₀ hε).1 hQP
        apply (div_le_iff₀ (show 0 < 512 * (Q : ℝ) by positivity)).2
        nlinarith [le_abs_self BandTail.universal,
          mul_nonneg hε.le (show (0 : ℝ) ≤ Q by positivity)]
  have hRewrite :
      (∑ q ∈ Ioc Q U, a q *
        (GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n H q) -
          GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n Q q))) =
        ((∑ q ∈ Ioc Q U, a q * taper q) - ∑ q ∈ Ioc Q U, a q * wideLoss q) * (n : ℝ) := by
    rw [← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro q hq
    have hq₁ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    simp only [taper, wideLoss, frontierModelNormalizedMass, full,
      frontierModelRadius, max_eq_right hq₁]
    field_simp [hnR.ne']
    ring
  have hRewriteConcrete :
      (∑ q ∈ Ioc Q U, (GoldbachExplicitModeledMajor.coefficient q n).re *
        (GoldbachExplicitModeledMajor.kernelMass n ((H : ℝ) / ((q : ℝ) * n)) -
          GoldbachExplicitModeledMajor.kernelMass n ((Q : ℝ) / ((q : ℝ) * n)))) =
        ((∑ q ∈ Ioc Q U, a q * taper q) -
          ∑ q ∈ Ioc Q U, a q * wideLoss q) * (n : ℝ) := by
    calc
      _ = ∑ q ∈ Ioc Q U, (GoldbachExplicitModeledMajor.coefficient q n).re *
          (GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n H q) -
            GoldbachExplicitModeledMajor.kernelMass n (frontierModelRadius n Q q)) := by
        apply sum_congr rfl
        intro q hq
        have hq₁ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
        simp [frontierModelRadius, max_eq_right hq₁]
      _ = _ := by simpa only [a] using hRewrite
  rw [frontierModelAnnulusSum_re n Q U H (by omega), hRewriteConcrete]
  have hscale : -ε ≤
      (∑ q ∈ Ioc Q U, a q * taper q) - ∑ q ∈ Ioc Q U, a q * wideLoss q := by
    have hErrTop : (∑ q ∈ Ioc Q U, a q * wideLoss q) ≤ ε / 2 := (abs_le.mp hErr).2
    linarith
  exact mul_le_mul_of_nonneg_right hscale hnR.le


open Finset MeasureTheory
open scoped Interval

namespace MediumSkirtTransfer

/-- Young's inequality written with the energy of the original sum. -/
private theorem norm_square_sub_square_le (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖z^2 - w^2‖ ≤ (1 + 1/η) * ‖z-w‖^2 + η * ‖z‖^2 := by
  have hfactor : z^2 - w^2 = (2 : ℂ) * z * (z-w) - (z-w)^2 := by ring
  have hmain :
      2 * ‖z‖ * ‖z - w‖ ≤ (1 / η) * ‖z - w‖^2 + η * ‖z‖^2 := by
    apply (le_of_mul_le_mul_right ?_ hη)
    have hsq := sq_nonneg (η * ‖z‖ - ‖z-w‖)
    field_simp
    nlinarith only [hsq]
  calc
    _ ≤ ‖(2 : ℂ) * z * (z-w)‖ + ‖(z-w)^2‖ := hfactor ▸ norm_sub_le _ _
    _ = 2 * ‖z‖ * ‖z-w‖ + ‖z-w‖^2 := by simp [norm_pow]
    _ ≤ _ := by linarith [hmain]

set_option maxHeartbeats 1500000 in
/-- On disjoint sets, compare the squared model with the original squared sum using its
global energy. The factors of modulus at most one can encode any target frequency. -/
theorem sum_setIntegral_square_difference_le {ι : Type*} (s : Finset ι)
    (D : ι → Set ℝ) (hD : ∀ i ∈ s, MeasurableSet (D i))
    (hsub : ∀ i ∈ s, D i ⊆ Set.Ioc 0 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint D) (S : ℝ → ℂ) (M : ι → ℝ → ℂ)
    (osc : ℝ → ℂ) (hS : Continuous S) (hM : ∀ i ∈ s, Continuous (M i))
    (hosc : Continuous osc) (hnorm : ∀ t, ‖osc t‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    (∑ i ∈ s, ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖) ≤
      (1 + 1/η) * (∑ i ∈ s, ∫ t in D i, ‖S t - M i t‖^2) +
      η * (∫ t in (0 : ℝ)..1, ‖S t‖^2) := by
  let A (t : ℝ) := ‖S t‖^2
  let C (i : ι) (t : ℝ) := ‖S t - M i t‖^2
  have hA : Continuous A := hS.norm.pow 2
  have hAI : IntegrableOn A (Set.Ioc 0 1) volume := (hA.intervalIntegrable 0 1).1
  have hAi (i : ι) (hi : i ∈ s) : IntegrableOn A (D i) volume := hAI.mono_set (hsub i hi)
  have hUsed : (⋃ i ∈ s, D i) ⊆ Set.Ioc 0 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hsub i hi ht
  have htotal : (∑ i ∈ s, ∫ t in D i, A t) ≤ ∫ t in (0 : ℝ)..1, A t := by
    rw [← integral_biUnion_finset s hD hdisj hAi,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact setIntegral_mono_set hAI (Filter.Eventually.of_forall (fun _ => by positivity))
      hUsed.eventuallySubset
  have hlocal (i : ι) (hi : i ∈ s) :
      ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖ ≤
        (1+1/η) * (∫ t in D i, C i t) + η * (∫ t in D i, A t) := by
    have hCt : Continuous (C i) := ((hS.sub (hM i hi)).norm.pow 2)
    have hCi : IntegrableOn (C i) (D i) volume :=
      (hCt.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hF : Continuous fun t => (S t ^ 2 - M i t ^ 2) * osc t :=
      ((hS.pow 2).sub ((hM i hi).pow 2)).mul hosc
    have hFi : IntegrableOn (fun t => ‖(S t ^ 2 - M i t ^ 2) * osc t‖) (D i) volume :=
      (hF.norm.intervalIntegrable 0 1).1.mono_set (hsub i hi)
    calc
      _ ≤ ∫ t in D i, ‖(S t ^ 2 - M i t ^ 2) * osc t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in D i, (1+1/η) * C i t + η * A t := by
        apply integral_mono hFi ((hCi.const_mul _).add ((hAi i hi).const_mul _))
        intro t
        change ‖(S t ^ 2 - M i t ^ 2) * osc t‖ ≤
          (1+1/η) * ‖S t - M i t‖^2 + η * ‖S t‖^2
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm t)).trans
          (norm_square_sub_square_le (S t) (M i t) hη)
      _ = _ := by rw [integral_add (hCi.const_mul _) ((hAi i hi).const_mul _),
        integral_const_mul, integral_const_mul]
  calc
    _ ≤ ∑ i ∈ s, ((1+1/η) * (∫ t in D i, C i t) + η * (∫ t in D i, A t)) :=
      Finset.sum_le_sum hlocal
    _ = (1+1/η) * (∑ i ∈ s, ∫ t in D i, C i t) + η * (∑ i ∈ s, ∫ t in D i, A t) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal hη.le)

open Filter
open scoped Topology

private noncomputable def indices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc (frontierQ n) (frontierQ₁ n)).sigma fun q =>
    (range (q + 1)).filter fun a => Nat.Coprime a q

private noncomputable def cell (n : ℕ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  frontierModelRingSet n (frontierQ n) (frontierH n) i.1 i.2

private theorem cell_measurable (n : ℕ) (i : Σ _ : ℕ, ℕ) :
    MeasurableSet (cell n i) := by
  unfold cell frontierModelRingSet
  let d (t : ℝ) := |t - (i.2 : ℝ) / i.1|
  have hdCont : Continuous d := (continuous_id.sub continuous_const).abs
  have hd : Measurable d := hdCont.measurable
  have hLeft : MeasurableSet {t | (frontierQ n : ℝ) / ((i.1 : ℝ) * n) < d t} :=
    measurableSet_lt measurable_const hd
  have hRight : MeasurableSet {t | d t ≤ (frontierH n : ℝ) / ((i.1 : ℝ) * n)} :=
    measurableSet_le hd measurable_const
  exact hLeft.inter hRight

private theorem mem_indices {n : ℕ} {i : Σ _ : ℕ, ℕ} :
    i ∈ indices n ↔
      frontierQ n < i.1 ∧ i.1 ≤ frontierQ₁ n ∧ i.2 ≤ i.1 ∧ Nat.Coprime i.2 i.1 := by
  simp only [indices, Finset.mem_sigma, mem_Ioc, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

private theorem cell_subset (n : ℕ) (hn : 0 < n) (hQ : 1 ≤ frontierQ n)
    (hscale : ∀ q r : ℕ, 1 ≤ q → q ≤ frontierQ₁ n → 1 ≤ r → r ≤ frontierQ₁ n →
      (frontierH n : ℝ) * ((q : ℝ) + r) < n)
    (i : Σ _ : ℕ, ℕ) (hi : i ∈ indices n) : cell n i ⊆ Set.Ioc 0 1 := by
  obtain ⟨q, a⟩ := i
  rcases mem_indices.mp hi with ⟨hqQ, hqU, haq, hcop⟩
  change frontierQ n < q at hqQ
  change q ≤ frontierQ₁ n at hqU
  change a ≤ q at haq
  change Nat.Coprime a q at hcop
  have hq : 1 ≤ q := by omega
  have ha0 : 1 ≤ a := by
    by_contra! h
    have ha : a = 0 := by omega
    subst a
    simp at hcop
    omega
  have ha1 : a + 1 ≤ q := by
    by_contra! h
    have ha : a = q := by omega
    subst a
    simp at hcop
    omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hHnonneg : 0 ≤ (frontierH n : ℝ) := by positivity
  have hH : (frontierH n : ℝ) < n := calc
    (frontierH n : ℝ) = (frontierH n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (frontierH n : ℝ) * ((q : ℝ) + q) :=
      mul_le_mul_of_nonneg_left (by linarith) hHnonneg
    _ < n := hscale q q hq hqU hq hqU
  have hRadius : (frontierH n : ℝ) / ((q : ℝ) * n) < 1 / q := by
    apply (div_lt_iff₀ (mul_pos hqR hnR)).2
    rwa [show (1 : ℝ) / q * ((q : ℝ) * n) = n by field_simp]
  have hleft : (1 : ℝ) / q ≤ (a : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha0) hqR.le
  have hright : (a : ℝ) / q + 1 / q ≤ 1 := by
    rw [← add_div, div_le_iff₀ hqR, one_mul]
    exact_mod_cast ha1
  intro t ht
  have ht' : |t - (a : ℝ) / q| ≤ (frontierH n : ℝ) / ((q : ℝ) * n) := ht.2
  have habs := abs_lt.mp (ht'.trans_lt hRadius)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private theorem cells_disjoint (n : ℕ) (hn : 0 < n)
    (hscale : ∀ q r : ℕ, 1 ≤ q → q ≤ frontierQ₁ n → 1 ≤ r → r ≤ frontierQ₁ n →
      (frontierH n : ℝ) * ((q : ℝ) + r) < n) :
    (↑(indices n) : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (cell n) := by
  rintro ⟨q, a⟩ hi ⟨r, b⟩ hj hne
  change (⟨q, a⟩ : Σ _ : ℕ, ℕ) ∈ indices n at hi
  change (⟨r, b⟩ : Σ _ : ℕ, ℕ) ∈ indices n at hj
  rcases mem_indices.mp hi with ⟨hqQ, hqU, _, ha⟩
  rcases mem_indices.mp hj with ⟨hrQ, hrU, _, hb⟩
  change frontierQ n < q at hqQ
  change frontierQ n < r at hrQ
  refine Set.disjoint_left.2 fun t ht hu => hne ?_
  have heq : (a, q) = (b, r) := outer_farey_center_unique (by omega) (by omega)
    hqU hrU hn (by positivity) (hscale q r (by omega) hqU (by omega) hrU)
    ha hb ht.2 hu.2
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  dsimp at h₁ h₂
  subst r
  subst b
  rfl

private theorem rings_eq_biUnion (n : ℕ) :
    mediumFareyRings n (frontierQ n) (frontierQ₁ n) (frontierH n) =
      ⋃ i ∈ indices n, cell n i := by
  rw [mediumFareyRings_eq_frontierModelRingUnion]
  ext t
  simp only [Set.mem_iUnion, indices, Finset.mem_sigma, cell]
  constructor
  · rintro ⟨q, hq, a, ha, ht⟩
    exact ⟨⟨q, a⟩, ⟨hq, ha⟩, ht⟩
  · rintro ⟨⟨q, a⟩, ⟨hq, ha⟩, ht⟩
    exact ⟨q, hq, a, ha, ht⟩

/-- Squared error between the prime sum and the local major-arc model on the exact skirt. -/
noncomputable def variance (n : ℕ) : ℝ :=
  ∑ i ∈ indices n, ∫ t in cell n i,
    ‖frontierS n frontierPrimeLogWeight t - frontierMajorArcModel n i.1 i.2 t‖ ^ 2

private theorem continuous_primeSum (n : ℕ) : Continuous (frontierS n frontierPrimeLogWeight) := by
  unfold frontierS frontierPhase
  fun_prop

theorem eventually_error_le :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ‖frontierRemSkirt n -
        frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n)‖ ≤
          (1 + 1 / η) * variance n +
            η * (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) := by
  classical
  filter_upwards [eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_remaining_skirt_is_medium_rings, eventually_ge_atTop (1 : ℕ)]
    with n hgeo hQ hRings hn η hη
  obtain ⟨_, hQH, hscale⟩ := hgeo
  have hn' : 0 < n := hn
  have hsub := cell_subset n hn' hQ hscale
  have hdisj := cells_disjoint n hn' hscale
  have hD (i) (_ : i ∈ indices n) := cell_measurable n i
  let S := frontierS n frontierPrimeLogWeight
  let M (i : Σ _ : ℕ, ℕ) := frontierMajorArcModel n i.1 i.2
  let osc (t : ℝ) := frontierPhase (-(n : ℝ) * t)
  have hS : Continuous S := continuous_primeSum n
  have hM (i) : Continuous (M i) := by
    rcases i with ⟨q, a⟩
    unfold M frontierMajorArcModel GoldbachExplicitModeledMajor.kernel
      GoldbachExplicitModeledMajor.phase
    fun_prop
  have hosc : Continuous osc := by unfold osc frontierPhase; fun_prop
  have hF : Continuous (frontierF n) := (hS.pow 2).mul hosc
  have hAI (i) (hi : i ∈ indices n) : IntegrableOn (frontierF n) (cell n i) volume :=
    (hF.intervalIntegrable 0 1).1.mono_set (hsub i hi)
  have hUnionSub : (⋃ i ∈ indices n, cell n i) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hsub i hi ht
  have hUnionMeas : MeasurableSet (⋃ i ∈ indices n, cell n i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => cell_measurable n i
  have hActual : frontierRemSkirt n = ∑ i ∈ indices n, ∫ t in cell n i, frontierF n t := by
    rw [frontierRemSkirt, frontierRemSkirtSet, hRings, rings_eq_biUnion,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_indicator hUnionMeas, Set.inter_eq_right.mpr hUnionSub,
      integral_biUnion_finset _ hD hdisj hAI]
  have hModel :
      frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n) =
        ∑ i ∈ indices n, ∫ t in cell n i, frontierModelRingTerm n i.1 i.2 t := by
    unfold indices
    rw [Finset.sum_sigma]
    exact (frontierModelRingIntegralSum_eq_annulusSum n _ _ _ hn' hQ hQH).symm
  rw [hActual, hModel, ← Finset.sum_sub_distrib]
  have hDiff (i) (hi : i ∈ indices n) :
      (∫ t in cell n i, frontierF n t) -
          (∫ t in cell n i, frontierModelRingTerm n i.1 i.2 t) =
        ∫ t in cell n i, (S t ^ 2 - M i t ^ 2) * osc t := by
    have hm := continuous_frontierModelRingTerm n i.1 i.2
    rw [← integral_sub (hAI i hi) ((hm.intervalIntegrable 0 1).1.mono_set (hsub i hi))]
    simp only [frontierF, frontierModelRingTerm, S, M, osc, sub_mul]
  refine (norm_sum_le _ _).trans ?_
  unfold variance
  calc
    _ = ∑ i ∈ indices n, ‖∫ t in cell n i, (S t ^ 2 - M i t ^ 2) * osc t‖ :=
      Finset.sum_congr rfl fun i hi => congrArg norm (hDiff i hi)
    _ ≤ _ := sum_setIntegral_square_difference_le (indices n) (cell n) hD hsub hdisj
      S M osc hS (fun i _ => hM i) hosc
      (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη

private theorem primeSum_energy_le (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) ≤
      Real.log 4 * (n : ℝ) * (1 + Real.log n) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  change (∫ t in (0 : ℝ)..1,
      ‖frontierPoly (n + 1) (fun k => (frontierPrimeLogWeight k : ℂ)) t‖ ^ 2) ≤ _
  rw [frontier_parseval,
    show (range (n + 1)) = Icc 0 n from Nat.range_succ_eq_Icc_zero n]
  calc
    _ ≤ ∑ k ∈ Icc 0 n,
        (1 + Real.log n) * (if k.Prime then Real.log (k : ℝ) else 0) := by
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hp : k.Prime
      · have hk1 : 1 ≤ k := hp.one_lt.le
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hklog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
        have hkle : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hkn)
        simp only [frontierPrimeLogWeight, if_pos hp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hklog]
        nlinarith only [mul_nonneg hklog (sub_nonneg.mpr hkle), hklog]
      · simp [frontierPrimeLogWeight, hp]
    _ = (1 + Real.log n) * Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter,
        Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm (Real.log 4 * (n : ℝ))]
      exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity))
        (by linarith)

/-- The exact remaining-skirt lower bound follows if the prime/model squared error
is little-o of `n / (1 + log n)` along the even integers. -/
theorem eventual_floor_of_variance
    (hVariance : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
      variance n ≤ δ * (n : ℝ) / (1 + Real.log n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  intro ε hε
  let K := Real.log 4
  have hK : 0 < K := Real.log_pos (by norm_num)
  let c := ε / (4 * K)
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := ε / (4 * (1 + 1 / c))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hVariance δ hδ, eventually_error_le,
    frontierModelAnnulusSum_floor (ε / 2) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with n hV hError hModel hn hEven
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hnR]
  have hLpos : 0 < L := by linarith
  let η := c / L
  have hη : 0 < η := div_pos hc hLpos
  have hInv : 1 / η = L / c := by dsimp [η]; field_simp
  have hFactor : 1 + 1 / η ≤ (1 + 1 / c) * L := by
    rw [hInv]
    linarith only [hL, show (1 + 1 / c) * L = L + L / c by ring]
  have hFirst : (1 + 1 / η) * variance n ≤ ε / 4 * (n : ℝ) := calc
    _ ≤ (1 + 1 / η) * (δ * (n : ℝ) / L) :=
      mul_le_mul_of_nonneg_left (hV hEven) (by positivity)
    _ ≤ ((1 + 1 / c) * L) * (δ * (n : ℝ) / L) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ = _ := by dsimp [δ]; field_simp
  have hSecond : η * (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) ≤
      ε / 4 * (n : ℝ) := calc
    _ ≤ η * (K * (n : ℝ) * L) :=
      mul_le_mul_of_nonneg_left (primeSum_energy_le n hn) hη.le
    _ = _ := by dsimp [η, c]; field_simp
  have hTotal := (hError η hη).trans (add_le_add hFirst hSecond)
  have hReal := (Complex.abs_re_le_norm
    (frontierRemSkirt n -
      frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n))).trans hTotal
  rw [Complex.sub_re] at hReal
  linarith only [(abs_le.mp hReal).1, hModel hEven]

set_option maxHeartbeats 1500000 in
/-- Check the programme's frozen statement verbatim against the reduction. -/
example
    (hVariance : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
      variance n ≤ δ * (n : ℝ) / (1 + Real.log n)) :
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
  let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
  let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
  let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t);
  let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
  let H := fun n : ℕ => 256 * Q₁ n * Q n;
  let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
  let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
  let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
  let remSkirt := fun n : ℕ => intervalIntegral (fun t => ((wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n)).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume;
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (remSkirt n).re := by
  dsimp only
  intro e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventual_floor_of_variance hVariance e he)
  refine ⟨N, fun n hn hEven => ?_⟩
  change -(e * (n : ℝ)) ≤ (frontierRemSkirt n).re
  simpa only [neg_mul] using hN n hn hEven


end MediumSkirtTransfer

end PEqualNP.Outside

namespace PEqualNP.Outside
open Complex Set MeasureTheory
open scoped BigOperators Interval

namespace Goldbach

/- For a reference statement, see PrimeNumberTheoremAnd's ResidueCalcOnRectangles.lean at
   2c476fa6441c607096d93c8fc7ac0a227a655dae, licensed under Apache 2.0.
   The argument below uses the complex logarithm on each side of the rectangle. -/

/-- Counterclockwise boundary integral for the rectangle with real sides a and b
and imaginary sides c and d. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma integral_div_affine (u v : ℂ) (a b : ℝ)
    (hpath : ∀ t ∈ [[a, b]], (t : ℂ) * v + u ∈ slitPlane) :
    (∫ t : ℝ in a..b, v / ((t : ℂ) * v + u)) =
      log ((b : ℂ) * v + u) - log ((a : ℂ) * v + u) := by
  have hint : IntervalIntegrable (fun t : ℝ => v / ((t : ℂ) * v + u)) volume a b :=
    (continuousOn_const.div (by fun_prop) fun t ht => slitPlane_ne_zero (hpath t ht)).intervalIntegrable
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log ((s : ℂ) * v + u)) (fun t ht => ?_) hint
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    have hf : (ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
    simpa only [hf, ofRealCLM_apply, ofReal_one] using (ofRealCLM.hasDerivAt (x := t))
  have haff : HasDerivAt (fun s : ℝ => (s : ℂ) * v + u) v t := by
    simpa only [one_mul] using (hreal.mul_const v).add_const u
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (hasDerivAt_log (hpath t ht)).scomp t haff

private lemma horizontal_inv (p : ℂ) (a b y : ℝ) (hy : y ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((b : ℂ) + y * I - p) - log ((a : ℂ) + y * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * 1 + ((y : ℂ) * I - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [add_im, sub_im, mul_im] using sub_ne_zero.mpr hy
  simpa only [mul_one, one_div, add_sub_assoc] using
    integral_div_affine ((y : ℂ) * I - p) 1 a b (fun t _ => hs t)

private lemma vertical_inv_right (p : ℂ) (x a b : ℝ) (hx : p.re < x) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((x : ℂ) + b * I - p) - log ((x : ℂ) + a * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * I + ((x : ℂ) - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  simpa only [div_eq_mul_inv, ← add_sub_assoc, add_comm ((x : ℂ))] using
    integral_div_affine ((x : ℂ) - p) I a b (fun t _ => hs t)

private lemma vertical_inv_left (p : ℂ) (x a b : ℝ) (hx : x < p.re) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log (-((x : ℂ) + b * I - p)) - log (-((x : ℂ) + a * I - p)) := by
  have harg (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) = -((x : ℂ) + t * I - p) := by ring
  have hs (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re, neg_re, neg_im] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  have h := integral_div_affine (p - (x : ℂ)) (-I) a b (fun t _ => hs t)
  simp only [harg] at h
  simpa only [div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg] using h

private lemma log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
    log z - log (-z) = (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

private lemma log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
    log z - log (-z) = -(Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re, neg_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- The rectangle encloses p strictly, and the reciprocal has residue one there. -/
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  have htop : 0 < ((a : ℂ) + d * I - p).im := by
    simpa [add_im, sub_im, mul_im] using sub_pos.mpr hd
  have hbot : ((a : ℂ) + c * I - p).im < 0 := by
    simpa [add_im, sub_im, mul_im] using sub_neg.mpr hc
  unfold rectBoundaryIntegral
  rw [horizontal_inv p a b c hc.ne, horizontal_inv p a b d hd.ne',
    vertical_inv_right p b c d hb, vertical_inv_left p a c d ha]
  calc
    _ = (log ((a : ℂ) + d * I - p) - log (-((a : ℂ) + d * I - p))) -
        (log ((a : ℂ) + c * I - p) - log (-((a : ℂ) + c * I - p))) := by ring
    _ = _ := by rw [log_sub_log_neg_pos htop, log_sub_log_neg_neg hbot]; ring

private lemma integral_decompose {a b : ℝ} {f g : ℂ → ℂ}
    (S : Finset ℂ) (r : ℂ → ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hg : ContinuousOn (g ∘ γ) [[a, b]]) (haway : ∀ t ∈ [[a, b]], γ t ∉ S)
    (he : ∀ t ∈ [[a, b]], f (γ t) = g (γ t) + ∑ p ∈ S, r p / (γ t - p)) :
    (∫ t : ℝ in a..b, f (γ t)) =
      (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, r p * (∫ t : ℝ in a..b, (γ t - p)⁻¹) := by
  have hterms (p : ℂ) (hp : p ∈ S) :
      ContinuousOn (fun t : ℝ => r p / (γ t - p)) [[a, b]] := by
    have hnum : ContinuousOn (fun _ : ℝ => r p) [[a, b]] := continuousOn_const
    have hdenom : ContinuousOn (fun t : ℝ => γ t - p) [[a, b]] :=
      (hγ.sub continuous_const).continuousOn
    exact hnum.div hdenom fun t ht => sub_ne_zero.mpr fun htp => haway t ht (htp.symm ▸ hp)
  have hsum : ContinuousOn (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) [[a, b]] :=
    continuousOn_finsetSum S hterms
  calc
    _ = ∫ t : ℝ in a..b, g (γ t) + ∑ p ∈ S, r p / (γ t - p) :=
      intervalIntegral.integral_congr he
    _ = (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, ∫ t : ℝ in a..b, r p / (γ t - p) := by
      have hgi : IntervalIntegrable (fun t : ℝ => g (γ t)) volume a b := hg.intervalIntegrable
      have hsi : IntervalIntegrable (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) volume a b :=
        hsum.intervalIntegrable
      rw [intervalIntegral.integral_add hgi hsi]
      congr 1
      exact intervalIntegral.integral_finsetSum (fun p hp => (hterms p hp).intervalIntegrable)
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]

private lemma rect_sum_combine (S : Finset ℂ) (r bot top right left : ℂ → ℂ) :
    (∑ p ∈ S, r p * bot p) - (∑ p ∈ S, r p * top p) +
      I * (∑ p ∈ S, r p * right p) - I * (∑ p ∈ S, r p * left p) =
    ∑ p ∈ S, r p * (bot p - top p + I * right p - I * left p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Boundary integration computes the sum of the residues at interior simple
poles if subtracting the principal parts leaves a continuous remainder that
is complex differentiable away from the poles. -/
theorem rectBoundaryIntegral_eq_sum_residues {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℂ → ℂ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hpoles : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d))
    (hgd : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (S : Set ℂ), DifferentiableAt ℂ g z)
    (hfg : EqOn f (fun z => g z + ∑ p ∈ S, r p / (z - p))
      ((Icc a b ×ℂ Icc c d) \ (S : Set ℂ))) :
    rectBoundaryIntegral f a b c d = (2 * (Real.pi : ℂ) * I) * ∑ p ∈ S, r p := by
  have hgc : ContinuousOn g ([[a, b]] ×ℂ [[c, d]]) := by
    simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hg
  have hgd' : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ (S : Set ℂ),
      DifferentiableAt ℂ g z := by
    simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hgd
  have hzero : rectBoundaryIntegral g a b c d = 0 := by
    simpa only [rectBoundaryIntegral, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        g (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) (S : Set ℂ) S.finite_toSet.countable hgc hgd'
  have edge {u v : ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ)
      (hmem : MapsTo γ [[u, v]] (Icc a b ×ℂ Icc c d))
      (haway : ∀ t ∈ [[u, v]], γ t ∉ S) :=
    integral_decompose S r γ hγ (hg.comp hγ.continuousOn hmem) haway
      (fun t ht => hfg ⟨hmem ht, haway t ht⟩)
  have horizontal (y : ℝ) (hy : y ∈ Icc c d) (hy' : ∀ p ∈ S, y ≠ p.im) :=
    edge (u := a) (v := b) (fun x : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re, uIcc_of_le hab] using ht
        · simpa [add_im, mul_im] using hy)
      (fun t _ hp => (hy' _ hp) (by simp [add_im, mul_im]))
  have vertical (x : ℝ) (hx : x ∈ Icc a b) (hx' : ∀ p ∈ S, x ≠ p.re) :=
    edge (u := c) (v := d) (fun y : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re] using hx
        · simpa [add_im, mul_im, uIcc_of_le hcd] using ht)
      (fun t _ hp => (hx' _ hp) (by simp [add_re, mul_re]))
  have hdecomp :
      rectBoundaryIntegral f a b c d =
        rectBoundaryIntegral g a b c d +
          ∑ p ∈ S, r p * rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d := by
    unfold rectBoundaryIntegral
    rw [horizontal c ⟨le_rfl, hcd⟩ (fun p hp => (hpoles p hp).2.2.1.ne),
        horizontal d ⟨hcd, le_rfl⟩ (fun p hp => (hpoles p hp).2.2.2.ne'),
        vertical b ⟨hab, le_rfl⟩ (fun p hp => (hpoles p hp).2.1.ne'),
        vertical a ⟨le_rfl, hab⟩ (fun p hp => (hpoles p hp).1.ne)]
    rw [← rect_sum_combine]
    ring
  rw [hdecomp, hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨ha, hb, hc, hd⟩ := hpoles p hp
  rw [rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring

end Goldbach

open Filter Set
open scoped BigOperators Topology

namespace Goldbach

private lemma analyticAt_logDeriv_of_ne_zero {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (hFw : F w ≠ 0) : AnalyticAt ℂ (logDeriv F) w :=
  hF.deriv.div hF hFw

/-- The weighted logarithmic derivative at a finite-order zero has principal
part equal to its order times the weight at that zero, divided by the local
coordinate. The same formula applies at order zero. -/
theorem logDeriv_mul_local_polar_part {F K : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (horder : analyticOrderAt F w ≠ ⊤)
    (hK : AnalyticAt ℂ K w) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧
      (fun z => logDeriv F z * K z - (analyticOrderNatAt F w : ℂ) * K w / (z - w))
        =ᶠ[𝓝[≠] w] G := by
  obtain ⟨A, hA, hA0, hfactor⟩ := hF.analyticOrderAt_ne_top.mp horder
  let m := analyticOrderNatAt F w
  let D : ℂ → ℂ := fun z => z - w
  have hD : Differentiable ℂ D := by dsimp [D]; fun_prop
  have hlogD (z : ℂ) : logDeriv D z = 1 / (z - w) := by
    simp [D, logDeriv_apply]
  have hfac : F =ᶠ[𝓝 w] fun z => D z ^ m * A z := by
    simpa only [D, m, smul_eq_mul] using hfactor
  have hz_ne : ∀ᶠ z in 𝓝[≠] w, z ≠ w := by
    simpa using (eventually_mem_nhdsWithin (a := w) (s := {w}ᶜ))
  have hlog : logDeriv F =ᶠ[𝓝[≠] w] fun z => (m : ℂ) / (z - w) + logDeriv A z := by
    filter_upwards [(logDeriv_congr_nhds hfac).filter_mono nhdsWithin_le_nhds,
      hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hA.continuousAt.eventually_ne hA0).filter_mono nhdsWithin_le_nhds, hz_ne]
      with z hdz hAz hAnz hzne
    have hDz : D z ≠ 0 := sub_ne_zero.mpr hzne
    rw [hdz, logDeriv_fun_mul (f := fun t => D t ^ m) (g := A) z (pow_ne_zero m hDz) hAnz
      (hD.differentiableAt.pow m) hAz.differentiableAt,
      logDeriv_fun_pow (f := D) hD.differentiableAt m, hlogD, mul_one_div]
  refine ⟨fun z => (m : ℂ) * dslope K w z + logDeriv A z * K z, ?_, ?_⟩
  · exact (analyticAt_const.mul (hK.dslope w)).add
      ((analyticAt_logDeriv_of_ne_zero hA hA0).mul hK)
  · filter_upwards [hlog, hz_ne] with z hz hzne
    have hds : dslope K w z = (K z - K w) / (z - w) := by
      apply (eq_div_iff (sub_ne_zero.mpr hzne)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope K w z
    change logDeriv F z * K z - (m : ℂ) * K w / (z - w) =
      (m : ℂ) * dslope K w z + logDeriv A z * K z
    rw [hz, hds]
    ring

private lemma analyticAt_principal_term (r p z : ℂ) (hz : z ≠ p) :
    AnalyticAt ℂ (fun t : ℂ => r / (t - p)) z := by
  have hnum : AnalyticAt ℂ (fun _ : ℂ => r) z := analyticAt_const
  have hdenom : AnalyticAt ℂ (fun t : ℂ => t - p) z := by fun_prop
  exact hnum.div hdenom (sub_ne_zero.mpr hz)

/-- Subtracting all principal parts of a weighted logarithmic derivative
leaves an analytic remainder. The equality is stated away from the finitely
many points where the principal parts have poles. -/
theorem logDeriv_mul_exists_analytic_remainder {F K : ℂ → ℂ} {U : Set ℂ}
    (S : Finset ℂ) (hSU : (S : Set ℂ) ⊆ U) (hF : AnalyticOnNhd ℂ F U)
    (hK : AnalyticOnNhd ℂ K U) (hzeros : ∀ z ∈ U, F z = 0 → z ∈ S)
    (horder : ∀ p ∈ S, analyticOrderAt F p ≠ ⊤) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      EqOn (fun z => logDeriv F z * K z)
        (fun z => G z + ∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * K p / (z - p))
        (U \ (S : Set ℂ)) := by
  classical
  let r : ℂ → ℂ := fun p => (analyticOrderNatAt F p : ℂ) * K p
  have hlocal (p : ℂ) (hp : p ∈ S) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
        (fun z => logDeriv F z * K z - r p / (z - p)) =ᶠ[𝓝[≠] p] g :=
    logDeriv_mul_local_polar_part (hF p (hSU hp)) (horder p hp) (hK p (hSU hp))
  choose localPart hlocalA hlocalEq using hlocal
  let regular : ℂ → ℂ := fun z => logDeriv F z * K z - ∑ p ∈ S, r p / (z - p)
  let G : ℂ → ℂ := fun z =>
    if hz : z ∈ S then localPart z hz z - ∑ p ∈ S.erase z, r p / (z - p) else regular z
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    by_cases hzS : z ∈ S
    · have havoid : ∀ᶠ t in 𝓝 z, t ∉ S.erase z :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have heq : ∀ᶠ t in 𝓝 z, t ≠ z →
          logDeriv F t * K t - r z / (t - z) = localPart z hzS t := by
        simpa using (eventually_nhdsWithin_iff.mp (hlocalEq z hzS))
      have hG : G =ᶠ[𝓝 z] fun t =>
          localPart z hzS t - ∑ p ∈ S.erase z, r p / (t - p) := by
        filter_upwards [havoid, heq] with t ht hEq
        by_cases htz : t = z
        · subst t
          simp only [G, dite_eq_left hzS]
        · have htS : t ∉ S := fun h => ht (Finset.mem_erase.mpr ⟨htz, h⟩)
          simp only [G, dite_eq_right htS, regular]
          rw [← Finset.sum_erase_add S (fun p => r p / (t - p)) hzS, ← hEq htz]
          ring
      have hA : AnalyticAt ℂ (fun t => ∑ p ∈ S.erase z, r p / (t - p)) z :=
        (S.erase z).analyticAt_fun_sum fun p hp =>
          analyticAt_principal_term (r p) p z (Finset.ne_of_mem_erase hp).symm
      exact ((hlocalA z hzS).sub hA).congr hG.symm
    · have havoid : ∀ᶠ t in 𝓝 z, t ∉ S :=
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds hzS
      have hG : G =ᶠ[𝓝 z] regular := by
        filter_upwards [havoid] with t ht
        simp only [G, dite_eq_right ht]
      have hFz : F z ≠ 0 := fun hzF => hzS (hzeros z hz hzF)
      have hsum : AnalyticAt ℂ (fun t => ∑ p ∈ S, r p / (t - p)) z :=
        S.analyticAt_fun_sum fun p hp =>
          analyticAt_principal_term (r p) p z (fun h => hzS (h.symm ▸ hp))
      exact (((analyticAt_logDeriv_of_ne_zero (hF z hz) hFz).mul (hK z hz)).sub hsum).congr
        hG.symm
  · intro z hz
    have hzS : z ∉ S := hz.2
    change logDeriv F z * K z = G z + ∑ p ∈ S, r p / (z - p)
    simp only [G, dite_eq_right hzS, regular, sub_add_cancel]

end Goldbach

open Complex Filter Set MeasureTheory
open scoped BigOperators Interval Topology

namespace Goldbach

/-- Finite contour identity for the weighted logarithmic derivative with the
principal pole at one restored explicitly. -/
theorem rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    {a b c d : ℝ} (F K : ℂ → ℂ) (S : Finset ℂ) (δ : ℂ)
    (ha : a < 1) (hb : 1 < b) (hc : c < 0) (hd : 0 < d)
    (hF : AnalyticOnNhd ℂ F (Icc a b ×ℂ Icc c d))
    (hK : AnalyticOnNhd ℂ K (Icc a b ×ℂ Icc c d))
    (hzeros : ∀ z ∈ Icc a b ×ℂ Icc c d, F z = 0 ↔ z ∈ S)
    (hinterior : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (horder : ∀ p ∈ S, analyticOrderAt F p ≠ ⊤) (hF1 : F 1 ≠ 0) :
    rectBoundaryIntegral (fun z => (-logDeriv F z + δ / (z - 1)) * K z) a b c d =
      (2 * (Real.pi : ℂ) * I) * (δ * K 1 - ∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * K p) := by
  classical
  let U := Icc a b ×ℂ Icc c d
  let T := insert (1 : ℂ) S
  let r : ℂ → ℂ := fun p => (analyticOrderNatAt F p : ℂ) * K p
  let coeff : ℂ → ℂ := fun p => if p = 1 then δ * K 1 else -r p
  have h1U : (1 : ℂ) ∈ U := by
    exact mem_reProdIm.mpr ⟨by simpa only [one_re] using Set.mem_Icc.mpr ⟨ha.le, hb.le⟩,
      by simpa only [one_im] using Set.mem_Icc.mpr ⟨hc.le, hd.le⟩⟩
  have h1S : (1 : ℂ) ∉ S := fun h => hF1 ((hzeros 1 h1U).mpr h)
  have hSU : (S : Set ℂ) ⊆ U := by
    intro p hp
    obtain ⟨hpa, hpb, hpc, hpd⟩ := hinterior p hp
    exact mem_reProdIm.mpr ⟨⟨hpa.le, hpb.le⟩, ⟨hpc.le, hpd.le⟩⟩
  have hT : ∀ p ∈ T, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [one_re, one_im] using And.intro ha (And.intro hb (And.intro hc hd))
    · exact hinterior p hp
  have hcoeff1 : coeff 1 = δ * K 1 := ite_eq_left rfl
  have hcoeff (p : ℂ) (hp : p ∈ S) : coeff p = -r p := by
    have hp1 : p ≠ (1 : ℂ) := fun heq => h1S (heq ▸ hp)
    exact ite_eq_right hp1
  have hsum (z : ℂ) :
      (∑ p ∈ T, coeff p / (z - p)) =
        δ * K 1 / (z - 1) - ∑ p ∈ S, r p / (z - p) := by
    have hsumS : (∑ p ∈ S, coeff p / (z - p)) = -(∑ p ∈ S, r p / (z - p)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p hp => by rw [hcoeff p hp, neg_div]
    change (∑ p ∈ insert (1 : ℂ) S, coeff p / (z - p)) = _
    rw [Finset.sum_insert h1S, hcoeff1, hsumS]
    exact (sub_eq_add_neg _ _).symm
  have hsum_coeff : (∑ p ∈ T, coeff p) = δ * K 1 - ∑ p ∈ S, r p := by
    have hsumS : (∑ p ∈ S, coeff p) = -(∑ p ∈ S, r p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hcoeff
    change (∑ p ∈ insert (1 : ℂ) S, coeff p) = _
    rw [Finset.sum_insert h1S, hcoeff1, hsumS, sub_eq_add_neg]
  obtain ⟨G, hG, hG_eq⟩ := logDeriv_mul_exists_analytic_remainder S hSU hF hK
    (fun z hz => (hzeros z hz).mp) horder
  let J : ℂ → ℂ := fun z => -G z + δ * dslope K 1 z
  have hJ : AnalyticOnNhd ℂ J U := by
    intro z hz
    exact (hG z hz).neg.add (analyticAt_const.mul ((hK z hz).dslope 1))
  have hJ_diff : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (T : Set ℂ), DifferentiableAt ℂ J z := by
    intro z hz
    obtain ⟨hr, hi⟩ := mem_reProdIm.mp hz.1
    exact (hJ z (mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hi⟩)).differentiableAt
  have hEq : EqOn (fun z => (-logDeriv F z + δ / (z - 1)) * K z)
      (fun z => J z + ∑ p ∈ T, coeff p / (z - p)) (U \ (T : Set ℂ)) := by
    intro z hz
    have hzT : z ∉ T := hz.2
    have hzS : z ∉ S := fun h => hzT (Finset.mem_insert_of_mem h)
    have hz1 : z ≠ (1 : ℂ) := fun h => hzT (Finset.mem_insert.mpr (Or.inl h))
    have hGK := hG_eq ⟨hz.1, hzS⟩
    change logDeriv F z * K z = G z + ∑ p ∈ S, r p / (z - p) at hGK
    have hds : dslope K 1 z = (K z - K 1) / (z - 1) := by
      apply (eq_div_iff (sub_ne_zero.mpr hz1)).mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope K 1 z
    change (-logDeriv F z + δ / (z - 1)) * K z =
      (-G z + δ * dslope K 1 z) + ∑ p ∈ T, coeff p / (z - p)
    rw [hsum, hds]
    calc
      _ = -(logDeriv F z * K z) + δ / (z - 1) * K z := by ring
      _ = _ := by rw [hGK]; ring
  rw [rectBoundaryIntegral_eq_sum_residues (ha.le.trans hb.le) (hc.le.trans hd.le)
    _ J T coeff hT hJ.continuousOn hJ_diff hEq, hsum_coeff]

/-- Solve a rectangular contour identity for its right vertical integral. -/
theorem right_vertical_integral_of_rect {f : ℂ → ℂ} {a b c d : ℝ} {R : ℂ}
    (h : rectBoundaryIntegral f a b c d = 2 * (Real.pi : ℂ) * I * R) :
    (∫ y : ℝ in c..d, f (b + y * I)) =
      (∫ y : ℝ in c..d, f (a + y * I)) + 2 * (Real.pi : ℂ) * R +
        I * ((∫ x : ℝ in a..b, f (x + c * I)) - ∫ x : ℝ in a..b, f (x + d * I)) := by
  unfold rectBoundaryIntegral at h
  set bottom := (∫ x : ℝ in a..b, f (x + c * I))
  set top := (∫ x : ℝ in a..b, f (x + d * I))
  set left := (∫ y : ℝ in c..d, f (a + y * I))
  set right := (∫ y : ℝ in c..d, f (b + y * I))
  calc
    right = left - I * (bottom - top + I * right - I * left) + I * (bottom - top) := by
      ring_nf
      simp only [I_sq]
      ring
    _ = _ := by
      rw [h]
      ring_nf
      simp only [I_sq]
      ring

end Goldbach
end PEqualNP.Outside


namespace PEqualNP.Outside

open Finset MeasureTheory
open scoped Interval

namespace TotientCutoffWeight

private theorem product_ratio_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hlt ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hp' : p ∉ s := fun h => (lt_irrefl p) (hlt p h)
    have hsubset : s ⊆ Ico 2 p := fun q hq => mem_Ico.mpr ⟨(hs' q hq).two_le, hlt q hq⟩
    have hcard : s.card ≤ p - 2 := by simpa using card_le_card hsubset
    have hp2 := hp.two_le
    have hpcard : (s.card : ℝ) + 2 ≤ p := by
      exact_mod_cast (show s.card + 2 ≤ p by omega)
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hden : 0 < (p : ℝ) - 1 := sub_pos.mpr hpR
    rw [prod_insert hp', card_insert_of_notMem hp', Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ((s.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (ih hs') (by positivity)
      _ ≤ (s.card : ℝ) + 1 + 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith

/-- Elementary logarithmic upper bound for the reciprocal Euler-product factor. -/
theorem div_totient_le (q : ℕ) (hq : 0 < q) :
    (q : ℝ) / q.totient ≤ (Nat.log 2 q : ℝ) + 1 := by
  have htot : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hproduct :
      (q : ℝ) / q.totient = ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors q)
    push_cast at h
    have hcast (p : ℕ) (hp : p ∈ q.primeFactors) :
        (↑(p - 1) : ℝ) = (p : ℝ) - 1 :=
      Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Finset.prod_congr rfl hcast] at h
    rw [Finset.prod_div_distrib]
    have hden : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      apply prod_pos
      intro p hp
      exact sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
    apply (div_eq_div_iff htot.ne' hden.ne').2
    rwa [mul_comm _ (q.totient : ℝ), eq_comm]
  have hpow : 2 ^ q.primeFactors.card ≤ q := calc
    _ = ∏ p ∈ q.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ q := Nat.le_of_dvd hq (q.prod_primeFactors_dvd)
  have hcard : q.primeFactors.card ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) hpow
  rw [hproduct]
  exact (product_ratio_le _ fun _ => Nat.prime_of_mem_primeFactors).trans
    (by exact_mod_cast Nat.add_le_add_right hcard 1)

/-- The total weight of the local models through denominator `U` is at most logarithmic
times the harmonic sum. -/
theorem sum_inv_totient_le (U : ℕ) :
    ∑ q ∈ Icc 1 U, (1 : ℝ) / q.totient ≤
      ((Nat.log 2 U : ℝ) + 1) * (1 + Real.log (U : ℝ)) := by
  have hharmonic := harmonic_le_one_add_log U
  have hsum : ∑ q ∈ Icc 1 U, (1 : ℝ) / q ≤ 1 + Real.log (U : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharmonic
    simpa only [Rat.cast_inv, Rat.cast_natCast, one_div] using hharmonic
  calc
    _ ≤ ∑ q ∈ Icc 1 U, ((Nat.log 2 U : ℝ) + 1) * ((1 : ℝ) / q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqNat := Finset.mem_Icc.mp hq
      have hqR : (0 : ℝ) < q := by exact_mod_cast hqNat.1
      have hlog : (Nat.log 2 q : ℝ) ≤ Nat.log 2 U := by
        exact_mod_cast Nat.log_mono_right (b := 2) hqNat.2
      calc
        _ = ((q : ℝ) / q.totient) * ((1 : ℝ) / q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((div_totient_le q hqNat.1).trans (add_le_add hlog le_rfl)) (by positivity)
    _ = ((Nat.log 2 U : ℝ) + 1) * (∑ q ∈ Icc 1 U, (1 : ℝ) / q) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end TotientCutoffWeight

namespace PintzSkirtEnclosure

open Filter Set Asymptotics
open scoped Topology

noncomputable def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def narrow (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

noncomputable def wide (n : ℕ) : ℕ := 256 * cutoff n * narrow n

noncomputable def pintzLevel (n : ℕ) : ℝ := (n : ℝ) ^ (3 / 8 : ℝ)

private theorem eventually_log_budget (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (256 : ℝ) * narrow n ≤ (n : ℝ) ^ a := by
  have htranslate : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => by norm_num)
      tendsto_natCast_atTop_atTop
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop 2 ha).comp_tendsto htranslate
  have hlogb : (fun n : ℕ => (Real.logb 2 ((n : ℝ) + 2)) ^ 2) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ a) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    convert hlog.const_mul_left ((Real.log 2)⁻¹ ^ 2) using 1
    · ext n
      simp only [Function.comp_apply]
      rw [← Real.log_div_log]
      field_simp [hlog2]
      rw [Real.rpow_two]
    · rfl
  have hratio := hlogb.tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))]
      with n hn hs
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hdiv : (Real.logb 2 ((n : ℝ) + 2)) ^ 2 /
      ((n : ℝ) + 2) ^ a < 1 / 512 := by
    simpa [Pi.div_apply] using hs
  have hpow : ((n : ℝ) + 2) ^ a ≤ 2 * (n : ℝ) ^ a := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ a :=
        Real.rpow_le_rpow (by positivity) (by linarith) ha.le
      _ = (2 : ℝ) ^ a * (n : ℝ) ^ a :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
            ha₁)
  have hsmall := (div_lt_iff₀ (by positivity : 0 < ((n : ℝ) + 2) ^ a)).mp hdiv
  have hnatlog : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    exact_mod_cast Real.natLog_le_logb (n + 2) 2
  have hlog2 := sq_le_sq₀ (by positivity : 0 ≤ (Nat.log 2 (n + 2) : ℝ)) hlogpos
  have hsquare := hlog2.mpr hnatlog
  unfold narrow
  push_cast
  linarith only [hsmall, hpow, hsquare]

theorem eventually_scale_le_at (p : ℝ) (hp : 1 / 3 < p) (hp₁ : p ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (cutoff n : ℝ) ≤ (n : ℝ) ^ p ∧ (wide n : ℝ) ≤ (n : ℝ) ^ p := by
  filter_upwards [eventually_log_budget (p - 1 / 3) (by linarith) (by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hQ hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : (cutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hU.trans (Real.rpow_le_rpow_of_exponent_le hnR hp.le), ?_⟩
  calc
    (wide n : ℝ) = (cutoff n : ℝ) * (256 * (narrow n : ℝ)) := by
      simp only [wide, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (p - 1 / 3) :=
      mul_le_mul hU hQ (by positivity) (by positivity)
    _ = (n : ℝ) ^ p := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < n)]
      congr 1
      ring

theorem eventually_scale_le : ∀ᶠ n : ℕ in atTop,
    (cutoff n : ℝ) ≤ pintzLevel n ∧ (wide n : ℝ) ≤ pintzLevel n :=
  eventually_scale_le_at (3 / 8) (by norm_num) (by norm_num)

/-- The actual widths fit inside a fixed exponent level strictly below Pintz's upper limit. -/
theorem eventually_arc_containment : ∀ᶠ n : ℕ in atTop,
    ∀ q : ℕ, 1 ≤ q → q ≤ cutoff n →
      (q : ℝ) ≤ pintzLevel n ∧
      (wide n : ℝ) / ((q : ℝ) * n) ≤ pintzLevel n / ((q : ℝ) * n) := by
  filter_upwards [eventually_scale_le, eventually_ge_atTop (1 : ℕ)] with n hs hn q hq hU
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(by exact_mod_cast hU : (q : ℝ) ≤ cutoff n).trans hs.1,
    div_le_div_of_nonneg_right hs.2 (mul_nonneg (by linarith) (by linarith))⟩

end PintzSkirtEnclosure

namespace PintzDensityExponent

/-- For a modulus cutoff of exponent `17/48`, the classical density exponent
suffices through the complete zero band beyond distance `1/14` from one. -/
theorem margins {h : ℝ} (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2) :
    0 ≤ 3 * h / (1 + h) ∧ 3 * h / (1 + h) ≤ 1 ∧
      (2 * (17 / 48)) * (3 * h / (1 + h)) - 2 * h ≤ -(1 / 840) := by
  have hh : 0 < h := by linarith
  have hden : 0 < 1 + h := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).2 (by linarith), ?_⟩
  have hquot : (17 / 8 : ℝ) / (1 + h) ≤ 119 / 60 := by
    apply (div_le_iff₀ hden).2
    linarith
  calc
    _ = h * ((17 / 8 : ℝ) / (1 + h) - 2) := by ring
    _ ≤ h * (119 / 60 - 2) := mul_le_mul_of_nonneg_left (sub_le_sub_right hquot _) hh.le
    _ ≤ _ := by linarith

/-- Absorb the classical density bound for a single conductor/height band into a
fixed power saving before counting the logarithmically many bands. `K` can
include logarithmic factors from the density theorem. -/
theorem band_le {X R M h K count : ℝ}
    (hX : 1 ≤ X) (hR : 0 ≤ R) (hP : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2) (hK : 0 ≤ K)
    (hCount : count ≤ K * (R * X ^ (17 / 48 : ℝ) * M) ^ (3 * h / (1 + h))) :
    X * M⁻¹ * count * X ^ (-2 * h) ≤ K * X ^ (839 / 840 : ℝ) := by
  let d := 3 * h / (1 + h)
  obtain ⟨hd, hd₁, hmargin⟩ := margins h₀ h₁
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := by linarith
  have hXpow : 0 ≤ X ^ (17 / 48 : ℝ) := by positivity
  have hPow : (R * X ^ (17 / 48 : ℝ) * M) ^ d ≤
      X ^ ((2 * (17 / 48)) * d) * M ^ d := calc
    _ ≤ (X ^ (17 / 48 : ℝ) * X ^ (17 / 48 : ℝ) * M) ^ d := by
      exact Real.rpow_le_rpow (by positivity) (by gcongr) hd
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add hXp,
        ← Real.rpow_mul hXp.le]
      norm_num
  have hMpow : M ^ d ≤ M := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hM hd₁)
  have hCount' : count ≤ K * (X ^ ((2 * (17 / 48)) * d) * M) :=
    hCount.trans (mul_le_mul_of_nonneg_left
      (hPow.trans (mul_le_mul_of_nonneg_left hMpow (by positivity))) hK)
  calc
    _ ≤ X * M⁻¹ * (K * (X ^ ((2 * (17 / 48)) * d) * M)) * X ^ (-2 * h) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hCount' (by positivity)
    _ = K * (X ^ (1 : ℝ) * X ^ ((2 * (17 / 48)) * d) * X ^ (-2 * h)) := by
      rw [Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX ?_) hK
      change (2 * (17 / 48)) * d - 2 * h ≤ -(1 / 840) at hmargin
      linarith

end PintzDensityExponent

namespace MediumSkirtTransfer


/-- Skirt variance after omitting the frequencies from zero through `m`. -/
noncomputable def truncatedVariance (n m : ℕ) : ℝ :=
  ∑ i ∈ indices n, ∫ t in cell n i,
    ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
      (frontierMajorArcModel n i.1 i.2 t - frontierMajorArcModel m i.1 i.2 t)‖ ^ 2

private theorem continuous_model (n q a : ℕ) : Continuous (frontierMajorArcModel n q a) := by
  unfold frontierMajorArcModel GoldbachExplicitModeledMajor.kernel
    GoldbachExplicitModeledMajor.phase
  fun_prop

private theorem model_energy_le (m q a : ℕ) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..1, ‖frontierMajorArcModel m q a t‖ ^ 2) ≤
      (m + 1 : ℝ) / (q.totient : ℝ) ^ 2 := by
  let K (t : ℝ) := ‖GoldbachExplicitModeledMajor.kernel m t‖ ^ 2
  have hPeriod : Function.Periodic K 1 := by
    intro t
    dsimp [K]
    rw [frontier_kernel_periodic m]
  have hK : (∫ t in (0 : ℝ)..1, K (t - (a : ℝ) / q)) = (m : ℝ) + 1 := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, sub_eq_add_neg,
      add_comm (1 : ℝ), hPeriod.intervalIntegral_add_eq (-((a : ℝ) / q)) 0, zero_add]
    simpa [K, GoldbachExplicitModeledMajor.kernel,
      GoldbachExplicitModeledMajor.phase, frontierPoly, frontierPhase] using
        (frontier_parseval (m + 1) (fun _ => (1 : ℂ)))
  have hMoz : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hCoef :
      ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 ≤
        (1 : ℝ) / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, Complex.norm_natCast, div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (ArithmeticFunction.moebius q : ℂ)])
      (by positivity)
  let z := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  calc
    _ = ‖z‖ ^ 2 * ((m : ℝ) + 1) := by
      simp only [frontierMajorArcModel, norm_mul, mul_pow]
      change (∫ t in (0 : ℝ)..1, ‖z‖ ^ 2 * K (t - (a : ℝ) / q)) = _
      rw [intervalIntegral.integral_const_mul, hK]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCoef (by positivity)).trans_eq (by ring)

private theorem numerator_count (q : ℕ) (hq : 1 < q) :
    ((range (q + 1)).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter, mem_range, Nat.lt_succ_iff, Nat.coprime_comm (n := q)]
  constructor
  · rintro ⟨ha, hcop⟩
    have hne : a ≠ q := by
      rintro rfl
      simp at hcop
      omega
    exact ⟨by omega, hcop⟩
  · rintro ⟨ha, hcop⟩
    exact ⟨ha.le, hcop⟩

private theorem norm_three_sq (a b c : ℂ) :
    ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have habc : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith only [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
        sq_nonneg (‖b‖ - ‖c‖)]

/-- The truncated error can be used in the full theorem, with only the
global energies of the omitted low frequencies as an additional cost. -/
theorem eventually_restore_cutoff_le :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
      variance n ≤ 3 * (truncatedVariance n m +
        Real.log 4 * (m : ℝ) * (1 + Real.log m) +
        ((m : ℝ) + 1) *
          (((Nat.log 2 (frontierQ₁ n) : ℕ) : ℝ) + 1) *
          (1 + Real.log (frontierQ₁ n : ℝ))) := by
  classical
  filter_upwards [eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_ge_atTop (1 : ℕ)] with n hgeo hQ hn m hm
  let S := frontierS n frontierPrimeLogWeight
  let L := frontierS m frontierPrimeLogWeight
  let M (i : Σ _ : ℕ, ℕ) := frontierMajorArcModel n i.1 i.2
  let N (i : Σ _ : ℕ, ℕ) := frontierMajorArcModel m i.1 i.2
  let A (i : Σ _ : ℕ, ℕ) (t : ℝ) := ‖(S t - L t) - (M i t - N i t)‖ ^ 2
  let B (t : ℝ) := ‖L t‖ ^ 2
  let C (i : Σ _ : ℕ, ℕ) (t : ℝ) := ‖N i t‖ ^ 2
  have hS := continuous_primeSum n
  have hL := continuous_primeSum m
  have hM (i : Σ _ : ℕ, ℕ) : Continuous (M i) := continuous_model n i.1 i.2
  have hN (i : Σ _ : ℕ, ℕ) : Continuous (N i) := continuous_model m i.1 i.2
  have hA (i) : Continuous (A i) := (((hS.sub hL).sub ((hM i).sub (hN i))).norm).pow 2
  have hB : Continuous B := hL.norm.pow 2
  have hC (i) : Continuous (C i) := (hN i).norm.pow 2
  have hsub := cell_subset n hn hQ hgeo.2.2
  have hdisj := cells_disjoint n hn hgeo.2.2
  have hBInt (i) (hi : i ∈ indices n) : IntegrableOn B (cell n i) volume :=
    (hB.intervalIntegrable 0 1).1.mono_set (hsub i hi)
  have hBsum : (∑ i ∈ indices n, ∫ t in cell n i, B t) ≤
      Real.log 4 * (m : ℝ) * (1 + Real.log m) := by
    have hSubset : (⋃ i ∈ indices n, cell n i) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro t ht
      simp only [Set.mem_iUnion] at ht
      obtain ⟨i, hi, ht⟩ := ht
      exact hsub i hi ht
    rw [← integral_biUnion_finset _ (fun i _ => cell_measurable n i) hdisj hBInt]
    apply le_trans _ (primeSum_energy_le m hm)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set (hB.intervalIntegrable 0 1).1
      (Filter.Eventually.of_forall (fun _ => by positivity)) hSubset.eventuallySubset
  have hCbound (i) (hi : i ∈ indices n) :
      (∫ t in cell n i, C i t) ≤ ((m : ℝ) + 1) / (i.1.totient : ℝ) ^ 2 := by
    have hq : 0 < i.1 := (Nat.zero_le _).trans_lt (mem_indices.mp hi).1
    refine le_trans ?_ (model_energy_le m i.1 i.2 hq)
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_mono_set ((hC i).intervalIntegrable 0 1).1
      (Filter.Eventually.of_forall (fun _ => by positivity)) (hsub i hi).eventuallySubset
  have hCsum :
      (∑ i ∈ indices n, ∫ t in cell n i, C i t) ≤ ((m : ℝ) + 1) *
        (((Nat.log 2 (frontierQ₁ n) : ℕ) : ℝ) + 1) *
          (1 + Real.log (frontierQ₁ n : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ indices n, ((m : ℝ) + 1) / (i.1.totient : ℝ) ^ 2 :=
        Finset.sum_le_sum hCbound
      _ = ((m : ℝ) + 1) * ∑ q ∈ Ioc (frontierQ n) (frontierQ₁ n), (1 : ℝ) / q.totient := by
        rw [indices, Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : 1 < q := hQ.trans_lt (mem_Ioc.mp hq).1
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
        simp only [Finset.sum_const, nsmul_eq_mul, numerator_count q hq']
        field_simp
      _ ≤ ((m : ℝ) + 1) * ∑ q ∈ Icc 1 (frontierQ₁ n), (1 : ℝ) / q.totient := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun _ _ _ => by positivity)) (by positivity)
        intro q hq
        exact mem_Icc.mpr ⟨hQ.trans (mem_Ioc.mp hq).1.le, (mem_Ioc.mp hq).2⟩
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (TotientCutoffWeight.sum_inv_totient_le _) (by positivity)
  have hLocal (i) (hi : i ∈ indices n) :
      (∫ t in cell n i, ‖S t - M i t‖ ^ 2) ≤ 3 *
        ((∫ t in cell n i, A i t) + (∫ t in cell n i, B t) + (∫ t in cell n i, C i t)) := by
    have hAi : IntegrableOn (A i) (cell n i) volume :=
      ((hA i).intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hCi : IntegrableOn (C i) (cell n i) volume :=
      ((hC i).intervalIntegrable 0 1).1.mono_set (hsub i hi)
    have hSum : (∫ t in cell n i, A i t) + (∫ t in cell n i, B t) +
        (∫ t in cell n i, C i t) = ∫ t in cell n i, ((A i + B) + C i) t := by
      calc
        _ = (∫ t in cell n i, (A i + B) t) + ∫ t in cell n i, C i t := by
          congr 1
          exact (integral_add hAi (hBInt i hi)).symm
        _ = _ := (integral_add (hAi.add (hBInt i hi)) hCi).symm
    rw [hSum, ← integral_const_mul]
    apply integral_mono ((((hS.sub (hM i)).norm.pow 2).intervalIntegrable 0 1).1.mono_set
      (hsub i hi)) (((hAi.add (hBInt i hi)).add hCi).const_mul 3)
    intro t
    change ‖S t - M i t‖ ^ 2 ≤ 3 * (A i t + B t + C i t)
    have heq : S t - M i t = ((S t - L t) - (M i t - N i t)) + L t - N i t := by ring
    rw [heq]
    exact norm_three_sq _ _ _
  change (∑ i ∈ indices n, ∫ t in cell n i, ‖S t - M i t‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ indices n, 3 *
        ((∫ t in cell n i, A i t) + (∫ t in cell n i, B t) + (∫ t in cell n i, C i t)) :=
      Finset.sum_le_sum hLocal
    _ = 3 * (truncatedVariance n m + (∑ i ∈ indices n, ∫ t in cell n i, B t) +
      (∑ i ∈ indices n, ∫ t in cell n i, C i t)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hBsum) hCsum) (by positivity)

private noncomputable def pintzRadius (n q : ℕ) : ℝ := (n : ℝ) ^ (17 / 48 : ℝ) / ((q : ℝ) * n)

private noncomputable def pintzCell (n q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - pintzRadius n q) ((a : ℝ) / q + pintzRadius n q)

/-- The total truncated variance on the centered arcs of Pintz with denominators
from two through `P = n^(17/48)`. -/
noncomputable def pintzVariance (n m : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊,
    ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      ∫ t in pintzCell n q a,
        ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
          (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2

/-- A squared-error estimate on the larger arcs also controls the exact truncated skirt. -/
theorem eventually_truncatedVariance_le_pintz :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, truncatedVariance n m ≤ pintzVariance n m := by
  filter_upwards [PintzSkirtEnclosure.eventually_scale_le_at (17 / 48) (by norm_num) (by norm_num),
    frontierQ_eventually_ge 1]
    with n hScale hQ m
  let F (q a : ℕ) (t : ℝ) :=
    ‖(frontierS n frontierPrimeLogWeight t - frontierS m frontierPrimeLogWeight t) -
      (frontierMajorArcModel n q a t - frontierMajorArcModel m q a t)‖ ^ 2
  have hBand : Ioc (frontierQ n) (frontierQ₁ n) ⊆ Icc 2 ⌊(n : ℝ) ^ (17 / 48 : ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hq
    have hqR : (q : ℝ) ≤ frontierQ₁ n := by exact_mod_cast hqU
    exact mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (by positivity)).2 (hqR.trans hScale.1)⟩
  rw [truncatedVariance, indices, Finset.sum_sigma]
  calc
    _ ≤ ∑ q ∈ Ioc (frontierQ n) (frontierQ₁ n),
        ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in pintzCell n q a, F q a t := by
      refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a _ => ?_
      have hSub : cell n ⟨q, a⟩ ⊆ pintzCell n q a := by
        intro t ht
        have ht' : |t - (a : ℝ) / q| ≤ (frontierH n : ℝ) / ((q : ℝ) * n) := ht.2
        have hdist : |t - (a : ℝ) / q| ≤ pintzRadius n q :=
          ht'.trans (div_le_div_of_nonneg_right hScale.2 (by positivity))
        obtain ⟨hleft, hright⟩ := abs_le.mp hdist
        exact ⟨by linarith, by linarith⟩
      have hCont : Continuous (F q a) :=
        (((continuous_primeSum n).sub (continuous_primeSum m)).sub
          ((continuous_model n q a).sub (continuous_model m q a))).norm.pow 2
      exact setIntegral_mono_set (hCont.continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall (fun _ => by positivity)) hSub.eventuallySubset
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hBand (fun _ _ _ =>
      Finset.sum_nonneg fun _ _ =>
        integral_nonneg_of_ae (Filter.Eventually.of_forall (fun _ => by positivity)))

private theorem eventually_log_le_rpow {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 1 + Real.log (n : ℝ) ≤ (n : ℝ) ^ a := by
  have hLog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(n : ℝ) ^ a‖ :=
    ((isLittleO_log_rpow_atTop ha).comp_tendsto tendsto_natCast_atTop_atTop).bound (by norm_num)
  have hPow := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hLog, hPow] with n h₁ h₂
  change (2 : ℝ) ≤ (n : ℝ) ^ a at h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ a)] at h₁
  linarith only [h₁, h₂]

/-- A fixed power saving for the centered, truncated squared error suffices for the
original skirt, since the omitted low frequencies are also bounded by a power. -/
theorem eventual_floor_of_pintz_power
    (cutoff : ℕ → ℕ) (r C : ℝ) (hr : r < 1) (hC : 0 < C)
    (hCut : ∀ᶠ n : ℕ in atTop, 1 ≤ cutoff n ∧ cutoff n ≤ n ∧
      ((cutoff n : ℕ) : ℝ) + 1 ≤ C * (n : ℝ) ^ r)
    (hPintz : ∀ᶠ n : ℕ in atTop, Even n → pintzVariance n (cutoff n) ≤ C * (n : ℝ) ^ r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  apply eventual_floor_of_variance
  intro δ hδ
  let a : ℝ := (1 - r) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  let K := 1 + (Real.log 2)⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let D := 3 * (1 + Real.log 4 + K) * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPow := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (D / δ))
  filter_upwards [hCut, hPintz, eventually_restore_cutoff_le,
    eventually_truncatedVariance_le_pintz, eventually_log_le_rpow ha, hPow,
    eventually_ge_atTop (1 : ℕ)] with n hcut hP hRestore hEnclose hLog hLarge hn hEven
  obtain ⟨hm, hmn, hCutPow⟩ := hcut
  let m := cutoff n
  let U := frontierQ₁ n
  let L := 1 + Real.log (n : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hLp : 0 < L := by linarith
  have hLogM : 1 + Real.log (m : ℝ) ≤ L := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact add_le_add le_rfl (Real.log_le_log hmR hmnR)
  have hLogU : Real.log (U : ℝ) ≤ Real.log (n : ℝ) := by
    by_cases hU : U = 0
    · simp only [hU, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · have hUpos : (0 : ℝ) < U := by exact_mod_cast Nat.pos_of_ne_zero hU
      apply Real.log_le_log hUpos
      calc
        (U : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        _ = n := Real.rpow_one _
  have hUlog : (Nat.log 2 U : ℝ) + 1 ≤ K * L := by
    have hb := Real.natLog_le_logb U 2
    change (Nat.log 2 U : ℝ) ≤ Real.logb (2 : ℝ) (U : ℝ) at hb
    rw [← Real.log_div_log] at hb
    have hUlog' := div_le_div_of_nonneg_right hLogU h2.le
    dsimp [K, L]
    simp only [div_eq_mul_inv] at hb hUlog'
    nlinarith only [hb, hUlog', inv_nonneg.mpr h2.le, Real.log_natCast_nonneg n]
  have hLogSq : L ≤ L ^ 2 := by nlinarith only [hL, mul_nonneg hLp.le (sub_nonneg.mpr hL)]
  have hBase : 0 ≤ C * (n : ℝ) ^ r := by positivity
  have hV : truncatedVariance n m ≤ (C * (n : ℝ) ^ r) * L ^ 2 :=
    ((hEnclose m).trans (hP hEven)).trans (le_mul_of_one_le_right hBase (by nlinarith))
  have hPrime :
      Real.log 4 * (m : ℝ) * (1 + Real.log m) ≤
        Real.log 4 * (C * (n : ℝ) ^ r) * L ^ 2 := by
    have hm' : (m : ℝ) ≤ C * (n : ℝ) ^ r := by linarith only [hCutPow]
    gcongr
    exact hLogM.trans hLogSq
  have hModel : ((m : ℝ) + 1) * ((Nat.log 2 U : ℝ) + 1) * (1 + Real.log (U : ℝ)) ≤
      K * (C * (n : ℝ) ^ r) * L ^ 2 := by
    calc
      _ ≤ (C * (n : ℝ) ^ r) * (K * L) * L := by
        gcongr
        exact add_le_add le_rfl hLogU
      _ = _ := by ring
  have hBudget : variance n ≤ D * (n : ℝ) ^ r * L ^ 2 := by
    refine (hRestore m hm).trans ?_
    calc
      _ ≤ 3 * ((C * (n : ℝ) ^ r) * L ^ 2 +
          Real.log 4 * (C * (n : ℝ) ^ r) * L ^ 2 + K * (C * (n : ℝ) ^ r) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hV hPrime) hModel) (by norm_num)
      _ = _ := by dsimp [D]; ring
  change variance n ≤ δ * (n : ℝ) / L
  apply (le_div_iff₀ hLp).2
  have hnPos : (0 : ℝ) < n := by linarith
  have hCube : L ^ 3 ≤ (n : ℝ) ^ (a * 3) := by
    calc
      _ ≤ ((n : ℝ) ^ a) ^ (3 : ℕ) := pow_le_pow_left₀ hLp.le hLog _
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]; norm_num
  have hDCoeff : D ≤ δ * (n : ℝ) ^ a := by
    change D / δ ≤ (n : ℝ) ^ a at hLarge
    have h := (div_le_iff₀ hδ).1 hLarge
    simpa only [mul_comm] using h
  calc
    _ ≤ D * (n : ℝ) ^ r * L ^ 3 := by
      convert mul_le_mul_of_nonneg_right hBudget hLp.le using 1 <;> ring
    _ ≤ δ * (n : ℝ) ^ a * (n : ℝ) ^ r * (n : ℝ) ^ (a * 3) := by
      gcongr
    _ = δ * n := by
      rw [mul_assoc δ, ← Real.rpow_add hnPos, mul_assoc δ, ← Real.rpow_add hnPos,
        show a + r + a * 3 = 1 by dsimp [a]; ring, Real.rpow_one]

end MediumSkirtTransfer

end PEqualNP.Outside


namespace PEqualNP.Outside

-- Mellin cutoff and explicit-formula groundwork, adapted from the attributed Goldbach source above.
namespace GoldbachSmoothing

open Complex MeasureTheory Set

noncomputable section

/-- The piecewise linear function supported to the left of `x`. -/
def triangle (x t : ℝ) : ℂ := (max (x - t) 0 : ℝ)

/-- The average of the cutoffs at the points of `[x, x+h]`. -/
def cutoff (x h t : ℝ) : ℂ := (triangle (x + h) t - triangle x t) / (h : ℂ)

/-- The Mellin transform of the averaged cutoff. -/
def kernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

private theorem shift_nonzero {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro he
  have hz := congrArg Complex.re he
  simp only [add_re, one_re, zero_re] at hz
  linarith

private theorem triangle_one_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle 1) s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp only [one_re]; linarith)
  have hdiff := hasMellin_sub h1.1 h2.1
  have heq : EqOn (triangle 1)
      (fun t => (Ioc 0 1).indicator (fun _ : ℝ => 1 : ℝ → ℂ) t -
        (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      simp [triangle, hm, max_eq_left (sub_nonneg.mpr ht1)]
    · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
      simp [triangle, hm, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht1))]
  have heqMul : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • triangle 1 t) _ (Ioi 0) :=
    fun t ht => congrArg (fun w : ℂ => (t : ℂ) ^ (s - 1) • w) (heq ht)
  refine ⟨(integrableOn_congr_fun heqMul measurableSet_Ioi).2 hdiff.1, ?_⟩
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  calc
    mellin (triangle 1) s = _ := setIntegral_congr_fun measurableSet_Ioi heqMul
    _ = _ := hdiff.2
    _ = _ := by
      rw [h1.2, h2.2]
      field_simp [h0, shift_nonzero hs]
      ring

/-- The Mellin transform of the triangle on a positive interval. -/
theorem triangle_hasMellin {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (triangle x) s ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
  have h1 := triangle_one_hasMellin hs
  have hxInv : 0 < x⁻¹ := inv_pos.mpr hx
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hscale : triangle x = fun t => (x : ℂ) • triangle 1 (x⁻¹ * t) := by
    funext t
    have hxmul : x * (1 - x⁻¹ * t) = x - t := by field_simp [hx.ne']
    simp only [triangle, smul_eq_mul, ← ofReal_mul, mul_max_of_nonneg _ _ hx.le,
      mul_zero, hxmul]
  have hscaled := (MellinConvergent.comp_mul_left hxInv).mpr h1.1
  have hsmul := hasMellin_const_smul hscaled (x : ℂ)
  refine ⟨hscale ▸ hsmul.1, ?_⟩
  rw [hscale, hsmul.2, mellin_comp_mul_left _ _ hxInv, h1.2, ofReal_inv,
    inv_cpow_ofReal_nonneg hx.le, cpow_neg, inv_inv, cpow_add _ _ hxC, cpow_one]
  simp only [smul_eq_mul]
  ring

/-- Exact Mellin transform of the continuous cutoff, including convergence. -/
theorem cutoff_hasMellin {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (cutoff x h) s (kernel x h s) := by
  have hLeft := triangle_hasMellin hx hs
  have hRight := triangle_hasMellin (add_pos hx hh) hs
  have hsub := hasMellin_sub hRight.1 hLeft.1
  refine ⟨hsub.1.div_const _, ?_⟩
  change mellin (fun t => (triangle (x + h) t - triangle x t) / (h : ℂ)) s = _
  rw [mellin_div_const, hsub.2, hRight.2, hLeft.2, ← sub_div, div_div, kernel]
  congr 1
  ring

/-- The kernel can also be written as an interval average of `y^s/s`. -/
theorem kernel_eq_interval {x h : ℝ} {s : ℂ} (hs : 0 < s.re) :
    kernel x h s = (∫ y in x..x+h, (y : ℂ) ^ s) / ((h : ℂ) * s) := by
  rw [integral_cpow (Or.inl (show -1 < s.re by linarith)), div_div, kernel]
  congr 1
  ring

/-- The interval form bounds the kernel by one power of the vertical denominator. -/
theorem norm_kernel_le {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖kernel x h s‖ ≤ (x + h) ^ s.re / ‖s‖ := by
  have h0 : s ≠ 0 := fun hz => by simp [hz] at hs
  have hb : ∀ y ∈ uIoc x (x + h), ‖(y : ℂ) ^ s‖ ≤ (x + h) ^ s.re := by
    intro y hy
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hy
    have hy0 := hx.trans hy.1
    rw [norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow hy0.le hy.2 hs.le
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show x + h - x = h by ring, abs_of_pos hh] at hi
  rw [kernel_eq_interval hs, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ (x + h) ^ s.re * h / (h * ‖s‖) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hh.le (norm_nonneg s))
    _ = _ := by field_simp [hh.ne', norm_ne_zero_iff.mpr h0]

/-- The difference form gives quadratic vertical decay. -/
theorem norm_kernel_le_tail {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} :
    ‖kernel x h s‖ ≤
      ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) := by
  rw [kernel, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_cpow_eq_rpow_re_of_pos (add_pos hx hh), norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]

theorem cutoff_continuous (x h : ℝ) : Continuous (cutoff x h) := by
  unfold cutoff triangle
  fun_prop

theorem kernel_verticalIntegrable {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ) :
    VerticalIntegrable (kernel x h) σ := by
  let A := (x + h) ^ (σ + 1) + x ^ (σ + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₀ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact hσ.ne' this
  have h₁ (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := by
    apply shift_nonzero
    simpa using hσ
  have hcontinuous : Continuous (fun t : ℝ => kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
    let line (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hline : Continuous line := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hshift : Continuous (fun t => line t + 1) := hline.add continuous_const
    have hp (b : ℝ) (hb : 0 < b) : Continuous (fun t => (b : ℂ) ^ (line t + 1)) := by
      simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne')]
      exact continuous_exp.comp (continuous_const.mul hshift)
    change Continuous fun t => kernel x h (line t)
    unfold kernel
    refine ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
      ((continuous_const.mul hline).mul hshift) fun t => ?_
    exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') (h₀ t)) (h₁ t)
  have hb := (integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (A / (h * σ ^ 2))
  apply hb.mono' hcontinuous.aestronglyMeasurable
  filter_upwards with t
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzSquare : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hzRe, hzIm]
    ring
  have hzNextSquare : ‖z + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hzRe, hzIm]
    ring
  have hn : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzSquare, hzNextSquare]
    nlinarith
  have hden : h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2) ≤ h * ‖z‖ * ‖z + 1‖ := by
    calc
      _ = h * (σ ^ 2 + t ^ 2) := by field_simp [hσ.ne']
      _ = h * (‖z‖ * ‖z‖) := by rw [← hzSquare, pow_two]
      _ ≤ h * (‖z‖ * ‖z + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hh.le
      _ = _ := by ring
  calc
    _ ≤ A / (h * ‖z‖ * ‖z + 1‖) := by simpa [hzRe, A] using norm_kernel_le_tail hx hh (s := z)
    _ ≤ A / (h * σ ^ 2 * (1 + (σ⁻¹ * t) ^ 2)) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The inverse Mellin integral recovers the continuous cutoff at every positive point. -/
theorem mellinInv_kernel_eq {x h σ y : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hy : 0 < y) : mellinInv σ (kernel x h) y = cutoff x h y := by
  have hline (t : ℝ) : mellin (cutoff x h) ((σ : ℂ) + (t : ℂ) * I) =
      kernel x h ((σ : ℂ) + (t : ℂ) * I) :=
    (cutoff_hasMellin hx hh (by simpa using hσ)).2
  have hvert : VerticalIntegrable (mellin (cutoff x h)) σ := by
    unfold VerticalIntegrable
    simp only [hline]
    exact kernel_verticalIntegrable hx hh hσ
  have hm := (cutoff_hasMellin hx hh (s := (σ : ℂ)) (by simpa using hσ)).1
  have hi := mellinInv_mellin_eq σ (cutoff x h) hy hm hvert (cutoff_continuous x h).continuousAt
  simpa only [mellinInv, hline] using hi

theorem cutoff_eq_one {x h t : ℝ} (hh : 0 < h) (ht : t ≤ x) : cutoff x h t = 1 := by
  unfold cutoff triangle
  rw [max_eq_left (by linarith : 0 ≤ x + h - t), max_eq_left (sub_nonneg.mpr ht),
    ← ofReal_sub, show x + h - t - (x - t) = h by ring,
    div_self (ofReal_ne_zero.mpr hh.ne')]

theorem cutoff_eq_zero {x h t : ℝ} (hh : 0 ≤ h) (ht : x + h ≤ t) : cutoff x h t = 0 := by
  unfold cutoff triangle
  rw [max_eq_right (sub_nonpos.mpr ht), max_eq_right (by linarith : x - t ≤ 0)]
  simp

theorem norm_cutoff_le_one (x : ℝ) {h : ℝ} (hh : 0 < h) (t : ℝ) : ‖cutoff x h t‖ ≤ 1 := by
  by_cases ht : t ≤ x
  · simp [cutoff_eq_one hh ht]
  by_cases hu : x + h ≤ t
  · simp [cutoff_eq_zero hh.le hu]
  unfold cutoff triangle
  have hp : 0 ≤ x + h - t := by linarith [le_of_not_ge hu]
  rw [max_eq_left hp, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), ofReal_zero,
    sub_zero, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one hh).mpr (by linarith [le_of_not_ge ht])

theorem kernel_at_one {x h : ℝ} (hh : 0 < h) : kernel x h 1 = (x + h / 2 : ℝ) := by
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [kernel, show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast, cpow_natCast]
  push_cast
  field_simp [hhC]
  ring

theorem kernel_analytic {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    AnalyticOnNhd ℂ (kernel x h) {s | 0 < s.re} := by
  intro s hs
  have hsR : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun hz => by simp [hz] at hsR
  have hshift : AnalyticAt ℂ (fun z : ℂ => z + 1) s := analyticAt_id.add analyticAt_const
  have hp (a : ℝ) (ha : 0 < a) : AnalyticAt ℂ (fun z : ℂ => (a : ℂ) ^ (z + 1)) s := by
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    exact (analyticAt_const.mul hshift).cexp'
  exact ((hp (x + h) (add_pos hx hh)).sub (hp x hx)).div
    ((analyticAt_const.mul analyticAt_id).mul hshift)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hs0) (shift_nonzero hsR))

end

end GoldbachSmoothing

namespace GoldbachSmoothing

open Complex
open scoped BigOperators

/-- The weight changes a sharp sum only on the next `h` units. -/
theorem norm_cutoff_sub_sharp (a : ℕ → ℂ) (X : ℕ) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * cutoff (X : ℝ) h n) - ∑ n ∈ Finset.range (X + 1), a n‖ ≤ h * M := by
  let B := ⌊(X : ℝ) + h⌋₊
  have hXB : X ≤ B := Nat.le_floor (le_add_of_nonneg_right hh.le)
  have hB : (B : ℝ) ≤ (X : ℝ) + h := Nat.floor_le (by positivity)
  have hfinite : (∑' n, a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (B + 1), a n * cutoff (X : ℝ) h n := by
    apply tsum_eq_sum
    intro n hn
    have hnB : B + 1 ≤ n := by
      rw [Finset.mem_range] at hn
      omega
    have hnBR : (B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnB
    have htop : (X : ℝ) + h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [cutoff_eq_zero hh.le (htop.le.trans hnBR), mul_zero]
  have hbelow : (∑ n ∈ Finset.range (X + 1), a n * cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (X + 1), a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [cutoff_eq_one hh (by exact_mod_cast hnX), mul_one]
  have hcount : ((Finset.Ico (X + 1) (B + 1)).card : ℝ) ≤ h := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hXB]
    linarith
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hXB 1),
    hbelow, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (X + 1) (B + 1), ‖a n * cutoff (X : ℝ) h n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (X + 1) (B + 1), M := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnBR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left (norm_cutoff_le_one X hh n) (norm_nonneg _)
        _ ≤ M := by simpa only [mul_one] using ha n (hnBR.trans hB)
    _ = ((Finset.Ico (X + 1) (B + 1)).card : ℝ) * M := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hM

end GoldbachSmoothing

namespace GoldbachSmoothing

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable section

private theorem term_norm_vertical (a : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, add_zero]

private theorem term_continuous_vertical (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term a ((σ : ℂ) + (t : ℂ) * I) n) := by
  by_cases hn : n = 0
  · subst n
    simpa only [LSeries.term_zero] using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    simp_rw [LSeries.term_of_ne_zero hn, cpow_def_of_ne_zero hnC]
    exact continuous_const.div (continuous_exp.comp (continuous_const.mul hline))
      (fun _ => exp_ne_zero _)

theorem integrable_LSeries_mul_kernel (a : ℕ → ℂ) {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hσ : 0 < σ) (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    Integrable (fun t : ℝ => LSeries a ((σ : ℂ) + (t : ℂ) * I) *
      kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hc : Continuous (fun t : ℝ => LSeries a (z t)) := by
    exact continuous_tsum (term_continuous_vertical a σ) hAbs
      (fun n t => le_of_eq (term_norm_vertical a σ t n))
  refine (hK.norm.const_mul (∑' n, ‖LSeries.term a (σ : ℂ) n‖)).mono'
    (hc.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hS : Summable (fun n => ‖LSeries.term a (z t) n‖) :=
    hAbs.congr (fun n => (term_norm_vertical a σ t n).symm)
  exact (norm_tsum_le_tsum_norm hS).trans_eq (tsum_congr (term_norm_vertical a σ t))

/-- Mellin inversion with an absolutely convergent Dirichlet series. -/
theorem cutoff_tsum_eq_vertical (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    (∑' n, a n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        LSeries a ((σ : ℂ) + (t : ℂ) * I) * kernel x h ((σ : ℂ) + (t : ℂ) * I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
  let F (n : ℕ) (t : ℝ) : ℂ := LSeries.term a (z t) n * kernel x h (z t)
  have hK : Integrable (fun t : ℝ => kernel x h (z t)) := kernel_verticalIntegrable hx hh hσ
  have hN (n : ℕ) (t : ℝ) : ‖F n t‖ =
      ‖LSeries.term a (σ : ℂ) n‖ * ‖kernel x h (z t)‖ := by
    dsimp only [F]
    rw [norm_mul, term_norm_vertical]
  have hF (n : ℕ) : Integrable (F n) := by
    refine (hK.norm.const_mul ‖LSeries.term a (σ : ℂ) n‖).mono' ?_ ?_
    · exact (term_continuous_vertical a σ n).aestronglyMeasurable.mul hK.aestronglyMeasurable
    · filter_upwards with t
      exact le_of_eq (hN n t)
  have hFsum : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hN, integral_const_mul]
    exact hAbs.mul_right _
  have hInv (n : ℕ) : a n * cutoff x h n =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := by
    by_cases hn : n = 0
    · subst n
      simp [F, ha0]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← mellinInv_kernel_eq hx hh hσ hnR]
    unfold mellinInv
    simp only [F, z, LSeries.term_def₀ ha0, ofReal_natCast, smul_eq_mul, mul_assoc]
    rw [integral_const_mul]
    simp only [Algebra.smul_def]
    ring
  calc
    _ = ∑' n, (1 / (2 * Real.pi)) • (∫ t : ℝ, F n t) := tsum_congr hInv
    _ = (1 / (2 * Real.pi)) • (∑' n, ∫ t : ℝ, F n t) := tsum_const_smul'' _
    _ = (1 / (2 * Real.pi)) • (∫ t : ℝ, ∑' n, F n t) :=
      congrArg ((1 / (2 * Real.pi)) • ·) (integral_tsum_of_summable_integral_norm hF hFsum)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, z, LSeries, tsum_mul_right]

end

end GoldbachSmoothing

namespace GoldbachSmoothing

open Complex DirichletCharacter MeasureTheory
open scoped BigOperators

noncomputable section

def twistedCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))

theorem twistedCoefficient_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistedCoefficient χ 0 = 0 := by
  simp [twistedCoefficient]

theorem LSeries_twistedCoefficient_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistedCoefficient χ) s = -logDeriv (LFunction χ) s := by
  rw [twistedCoefficient, χ.LSeries_twist_vonMangoldt_eq hs,
    ← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs]
  simp only [logDeriv, Pi.div_apply, neg_div]

theorem smoothed_twist_eq_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, twistedCoefficient χ n * cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        (-logDeriv (LFunction χ) (2 + (t : ℂ) * I)) * kernel x h (2 + (t : ℂ) * I)) := by
  have hAbs : Summable fun n => ‖LSeries.term (twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  have hEq (t : ℝ) : LSeries (twistedCoefficient χ) (2 + (t : ℂ) * I) =
      -logDeriv (LFunction χ) (2 + (t : ℂ) * I) :=
    LSeries_twistedCoefficient_eq χ (by norm_num)
  simpa only [ofReal_ofNat, hEq] using
    cutoff_tsum_eq_vertical (twistedCoefficient χ) (twistedCoefficient_zero χ) hx hh
      (σ := 2) (by norm_num) hAbs

theorem integrable_twist_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (fun t : ℝ =>
      (-logDeriv (LFunction χ) (2 + (t : ℂ) * I)) * kernel x h (2 + (t : ℂ) * I)) := by
  have hAbs : Summable fun n => ‖LSeries.term (twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  have hEq (t : ℝ) : LSeries (twistedCoefficient χ) (2 + (t : ℂ) * I) =
      -logDeriv (LFunction χ) (2 + (t : ℂ) * I) :=
    LSeries_twistedCoefficient_eq χ (by norm_num)
  simpa only [ofReal_ofNat, hEq] using
    integrable_LSeries_mul_kernel (twistedCoefficient χ) hx hh (σ := 2) (by norm_num) hAbs

theorem norm_twisted_smoothing_error {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ)
    (hX : 2 ≤ X) :
    ‖(∑' n, twistedCoefficient χ n * cutoff (X : ℝ) (Real.sqrt X) n) -
        ∑ n ∈ Finset.range (X + 1), twistedCoefficient χ n‖ ≤
      Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) := by
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hsqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    calc
      _ ≤ Real.sqrt ((X : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by positivity)
  apply norm_cutoff_sub_sharp _ _ (by positivity) (Real.log_nonneg (by linarith))
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    rw [twistedCoefficient_zero, norm_zero]
    exact Real.log_nonneg (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log (n : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
    _ ≤ _ := Real.log_le_log hnR (by linarith)

end

end GoldbachSmoothing


end PEqualNP.Outside


namespace PEqualNP.Outside

open Complex DirichletCharacter MeromorphicOn Set MeasureTheory
open scoped BigOperators Interval Topology

namespace Goldbach

noncomputable section

/-- Remove the pole of the principal Dirichlet L-function. -/
noncomputable def regularizedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

noncomputable def principalFlag {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

theorem analytic_regularizedL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    AnalyticOnNhd ℂ (regularizedL χ) univ := by
  intro s _
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using (differentiable_LFunctionTrivChar₁ q).analyticAt s
  · simpa only [regularizedL, hχ, ite_false] using (differentiable_LFunction hχ).analyticAt s

theorem regularizedL_ne_zero_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularizedL χ 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · simpa only [regularizedL, hχ, ite_true] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa only [regularizedL, hχ, ite_false] using LFunction_apply_one_ne_zero hχ

private theorem LFunction_ne_zero_of_re_eq_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) : LFunction χ z ≠ 0 := by
  intro hzero
  by_cases hχ : χ = 1
  · have hz1 : z ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hz] at h'
      norm_num at h'
    exact LFunction_ne_zero_of_one_le_re χ (Or.inr hz1) (by rw [hz]; norm_num) hzero
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hz]; norm_num) hzero

private theorem regularizedL_ne_zero_of_re_eq_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) : regularizedL χ z ≠ 0 := by
  by_cases hχ : χ = 1
  · have hz1 : z ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hz] at h'
      norm_num at h'
    have hL := LFunction_ne_zero_of_re_eq_two χ hz
    have hreg : regularizedL χ z = (z - 1) * LFunction χ z := by
      simp only [regularizedL, hχ, ite_true]
      rw [LFunctionTrivChar₁, Function.update_of_ne hz1]
    rw [hreg]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) hL
  · simpa only [regularizedL, hχ, ite_false] using LFunction_ne_zero_of_re_eq_two χ hz

theorem regularizedL_analyticOrder_ne_top {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : analyticOrderAt (regularizedL χ) z ≠ ⊤ := by
  have h1 := regularizedL_ne_zero_at_one χ
  have hOrder1 : analyticOrderAt (regularizedL χ) 1 ≠ ⊤ := by
    rw [((analytic_regularizedL χ) 1 (mem_univ 1)).analyticOrderAt_eq_zero.mpr h1]
    exact ENat.zero_ne_top
  exact (analytic_regularizedL χ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 1) (mem_univ z) hOrder1

theorem regularizedL_analyticOrderNatAt_pos_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) :
    0 < analyticOrderNatAt (regularizedL χ) z ↔ regularizedL χ z = 0 := by
  constructor
  · intro h
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
  · intro h
    apply Nat.pos_of_ne_zero
    intro hzero
    apply ((analytic_regularizedL χ) z (mem_univ z)).analyticOrderAt_ne_zero.mpr h
    rw [← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z), hzero, Nat.cast_zero]

theorem regularizedL_divisor_apply {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    divisor (regularizedL χ) U z = (analyticOrderNatAt (regularizedL χ) z : ℤ) := by
  rw [((analytic_regularizedL χ).mono (subset_univ U)).divisor_apply hz,
    ← Nat.cast_analyticOrderNatAt (regularizedL_analyticOrder_ne_top χ z),
    ENat.map_natCast, WithTop.untop₀_coe]

theorem logDeriv_regularizedL_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (hL : LFunction χ s ≠ 0) :
    logDeriv (regularizedL χ) s = logDeriv (LFunction χ) s + principalFlag χ / (s - 1) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularizedL, principalFlag, eq_self, ite_true, logDeriv, Pi.div_apply]
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one q hs,
      LFunctionTrivChar₁, Function.update_of_ne hs]
    field_simp [sub_ne_zero.mpr hs, hL]
  · simp [regularizedL, principalFlag, hχ]

/-- Zeros of the regularized L-function in a compact rectangle are finite.
Boundary avoidance makes every listed zero strictly interior; no zero-location
hypothesis is used. -/
theorem exists_regularizedL_rectangle_zeros {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a c d : ℝ}
    (hLeft : ∀ z : ℂ, z.re = a → c ≤ z.im → z.im ≤ d → regularizedL χ z ≠ 0)
    (hBottom : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → z.im = c → regularizedL χ z ≠ 0)
    (hTop : ∀ z : ℂ, a ≤ z.re → z.re ≤ 2 → z.im = d → regularizedL χ z ≠ 0) :
    ∃ S : Finset ℂ,
      (∀ z : ℂ, z ∈ S ↔ z ∈ (Icc a 2 ×ℂ Icc c d) ∧ regularizedL χ z = 0) ∧
      (∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d) := by
  classical
  let rectangle : Set ℂ := Icc a 2 ×ℂ Icc c d
  let zeros : Set ℂ := {z | z ∈ rectangle ∧ regularizedL χ z = 0}
  have hCompact : IsCompact rectangle := isCompact_Icc.reProdIm isCompact_Icc
  have hSupportFinite := (divisor (regularizedL χ) rectangle).finiteSupport hCompact
  have hFinite : zeros.Finite := by
    apply hSupportFinite.subset
    intro z hz
    change divisor (regularizedL χ) rectangle z ≠ 0
    rw [regularizedL_divisor_apply χ hz.1]
    exact_mod_cast ((regularizedL_analyticOrderNatAt_pos_iff χ z).mpr hz.2).ne'
  let S := hFinite.toFinset
  refine ⟨S, fun z => hFinite.mem_toFinset, ?_⟩
  intro z hz
  have hmem := hFinite.mem_toFinset.mp hz
  obtain ⟨⟨hr, hi⟩, hzero⟩ := hmem
  have hLeft' : z.re ≠ a := by
    intro he
    exact (hLeft z he hi.1 hi.2) hzero
  have hRight' : z.re ≠ 2 := by
    intro he
    exact (regularizedL_ne_zero_of_re_eq_two χ he) hzero
  have hBottom' : z.im ≠ c := by
    intro he
    exact (hBottom z hr.1 hr.2 he) hzero
  have hTop' : z.im ≠ d := by
    intro he
    exact (hTop z hr.1 hr.2 he) hzero
  exact ⟨lt_of_le_of_ne hr.1 hLeft'.symm, lt_of_le_of_ne hr.2 hRight',
    lt_of_le_of_ne hi.1 hBottom'.symm, lt_of_le_of_ne hi.2 hTop'⟩

/-- Logarithmic derivative on the finite contour, with the principal pole restored. -/
noncomputable def regularizedContourLogDerivative {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  -logDeriv (regularizedL χ) z + principalFlag χ / (z - 1)

noncomputable def rightVerticalIntegrand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h t : ℝ) : ℂ :=
  -logDeriv (LFunction χ) (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
    GoldbachSmoothing.kernel x h (((2 : ℝ) : ℂ) + (t : ℂ) * I)

noncomputable def rightVerticalTail {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x h c d : ℝ) : ℂ :=
  (∫ t : ℝ, rightVerticalIntegrand χ x h t) -
    (∫ t in c..d, rightVerticalIntegrand χ x h t)

/-- Exact finite-height explicit formula. The right-line tail, left edge, and two
horizontal edges remain as explicit integrals. -/
theorem smoothed_twist_rect_formula {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x h a c d : ℝ}
    (hx : 0 < x) (hh : 0 < h) (ha : 0 < a) (ha1 : a < 1)
    (hc : c < 0) (hd : 0 < d) (S : Finset ℂ)
    (hZeros : ∀ z : ℂ, z ∈ S ↔ z ∈ (Icc a 2 ×ℂ Icc c d) ∧
      regularizedL χ z = 0)
    (hInterior : ∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d) :
    (∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff x h n) -
        principalFlag χ * GoldbachSmoothing.kernel x h 1 =
      (1 / (2 * Real.pi) : ℝ) •
        ((∫ t in c..d, regularizedContourLogDerivative χ (a + (t : ℂ) * I) *
            GoldbachSmoothing.kernel x h (a + (t : ℂ) * I)) +
          I * ((∫ t in a..2, regularizedContourLogDerivative χ (t + (c : ℂ) * I) *
              GoldbachSmoothing.kernel x h (t + (c : ℂ) * I)) -
            ∫ t in a..2, regularizedContourLogDerivative χ (t + (d : ℂ) * I) *
              GoldbachSmoothing.kernel x h (t + (d : ℂ) * I)) +
          rightVerticalTail χ x h c d) -
        ∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          GoldbachSmoothing.kernel x h z := by
  classical
  let F : ℂ → ℂ := regularizedL χ
  let K : ℂ → ℂ := GoldbachSmoothing.kernel x h
  let δ : ℂ := principalFlag χ
  let f : ℂ → ℂ := fun z => (-logDeriv F z + δ / (z - 1)) * K z
  let rightFun : ℝ → ℂ := rightVerticalIntegrand χ x h
  have hF : AnalyticOnNhd ℂ F (Icc a 2 ×ℂ Icc c d) :=
    (analytic_regularizedL χ).mono (subset_univ _)
  have hK : AnalyticOnNhd ℂ K (Icc a 2 ×ℂ Icc c d) := by
    intro z hz
    apply GoldbachSmoothing.kernel_analytic hx hh
    have hRe := (mem_reProdIm.mp hz).1.1
    exact lt_of_lt_of_le ha hRe
  have hzeros' : ∀ z : ℂ, z ∈ Icc a 2 ×ℂ Icc c d → (F z = 0 ↔ z ∈ S) := by
    intro z
    intro hz
    constructor
    · intro hzero
      exact (hZeros z).mpr ⟨hz, by simpa [F] using hzero⟩
    · intro hS
      have h := (hZeros z).mp hS
      simpa [F] using h.2
  have hinterior' : ∀ z ∈ S, a < z.re ∧ z.re < 2 ∧ c < z.im ∧ z.im < d := hInterior
  have hRect := rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K S δ
    ha1 (by norm_num) hc hd hF hK hzeros' hinterior'
    (fun z hz => regularizedL_analyticOrder_ne_top χ z)
    (regularizedL_ne_zero_at_one χ)
  have hVert := right_vertical_integral_of_rect hRect
  have hLne (t : ℝ) : LFunction χ (((2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 :=
    LFunction_ne_zero_of_re_eq_two χ (by simp)
  have hsne (t : ℝ) : (((2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
    intro he
    have h := congrArg Complex.re he
    norm_num at h
  have hRightPoint (t : ℝ) :
      (-logDeriv F (((2 : ℝ) : ℂ) + (t : ℂ) * I) + δ / (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1)) *
          K (((2 : ℝ) : ℂ) + (t : ℂ) * I) = rightFun t := by
    dsimp [F, δ, K, rightFun, rightVerticalIntegrand]
    have hsne' : (2 : ℂ) + (t : ℂ) * I ≠ 1 := by
      simpa using hsne t
    have hLne' : LFunction χ ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
      simpa using hLne t
    rw [logDeriv_regularizedL_eq χ hsne' hLne']
    ring
  have hRightInterval :
      (∫ t in c..d,
        (-logDeriv F (((2 : ℝ) : ℂ) + (t : ℂ) * I) + δ / (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1)) *
          K (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        (∫ t in c..d, rightFun t) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hRightPoint t
  rw [hRightInterval] at hVert
  have hSmoothRaw := GoldbachSmoothing.smoothed_twist_eq_vertical χ hx hh
  have hSmooth :
      (∑' n, GoldbachSmoothing.twistedCoefficient χ n * GoldbachSmoothing.cutoff x h n) =
        (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, rightFun t) := by
    simpa [rightFun, rightVerticalIntegrand] using hSmoothRaw
  have hFull : (∫ t : ℝ, rightFun t) =
      (∫ t in c..d, rightFun t) + rightVerticalTail χ x h c d := by
    dsimp [rightFun, rightVerticalTail]
    ring
  rw [hSmooth, hFull, hVert]
  dsimp [regularizedContourLogDerivative, F, K, δ, f, rightVerticalTail]
  simp only [mul_comm]
  have hcoeff :
      (↑(1 / (Real.pi * 2) : ℝ) : ℂ) * (↑Real.pi * 2) = 1 := by
    norm_cast
    field_simp [Real.pi_ne_zero]
  linear_combination hcoeff *
    (principalFlag χ * GoldbachSmoothing.kernel x h 1 -
      ∑ z ∈ S, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
        GoldbachSmoothing.kernel x h z)

end

end Goldbach

end PEqualNP.Outside


namespace PEqualNP.Outside.MediumSkirtTransfer

open Complex Filter Finset MeasureTheory MeromorphicOn Set
open scoped BigOperators Interval Topology

private noncomputable def spectrum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) : Finset ℂ := by
  classical
  let rect : Set ℂ := Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-(Real.sqrt n)) (Real.sqrt n)
  let zeros : Set ℂ := {z | z ∈ rect ∧ Goldbach.regularizedL χ z = 0}
  have hCompact : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
  have hSupportFinite := (divisor (Goldbach.regularizedL χ) rect).finiteSupport hCompact
  have hFinite : zeros.Finite := by
    apply hSupportFinite.subset
    intro z hz
    change divisor (Goldbach.regularizedL χ) rect z ≠ 0
    rw [Goldbach.regularizedL_divisor_apply χ hz.1]
    exact_mod_cast ((Goldbach.regularizedL_analyticOrderNatAt_pos_iff χ z).mpr hz.2).ne'
  exact hFinite.toFinset

private theorem mem_spectrum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ)
    (z : ℂ) :
    z ∈ spectrum χ n ↔
      z ∈ Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-(Real.sqrt n)) (Real.sqrt n) ∧
        Goldbach.regularizedL χ z = 0 := by
  unfold spectrum
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]

private noncomputable def spectralKernel (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊ n,
    (k : ℂ) ^ (z - 1) * frontierPhase ((k : ℝ) * t)

private noncomputable def zeroContribution (n : ℕ) (i : Σ _ : ℕ, ℕ)
    (near : Bool) (t : ℝ) : ℂ := by
  classical
  by_cases hq : i.1 = 0
  · exact 0
  · letI : NeZero i.1 := ⟨hq⟩
    exact -(∑ χ : DirichletCharacter ℂ i.1,
      (gaussSum χ⁻¹ ZMod.stdAddChar * χ (i.2 : ZMod i.1) / (i.1.totient : ℂ)) *
        ∑ z ∈ (spectrum χ n).filter (fun z =>
          if near then (13 / 14 : ℝ) ≤ z.re else z.re < (13 / 14 : ℝ)),
          (analyticOrderNatAt (Goldbach.regularizedL χ) z : ℂ) *
            spectralKernel n z (t - (i.2 : ℝ) / i.1))

private theorem continuous_zeroContribution (n : ℕ) (i : Σ _ : ℕ, ℕ) (near : Bool) :
    Continuous (zeroContribution n i near) := by
  classical
  unfold zeroContribution
  by_cases hq : i.1 = 0
  · simp only [dite_eq_left hq]
    exact continuous_const
  · simp only [dite_eq_right hq]
    unfold spectralKernel frontierPhase
    fun_prop

private noncomputable def baseModel (n : ℕ) (i : Σ _ : ℕ, ℕ) : ℝ → ℂ :=
  frontierMajorArcModel n i.1 i.2

private noncomputable def nearModel (n : ℕ) (i : Σ _ : ℕ, ℕ) (t : ℝ) : ℂ :=
  baseModel n i t + zeroContribution n i true t

private theorem continuous_nearModel (n : ℕ) (i : Σ _ : ℕ, ℕ) :
    Continuous (nearModel n i) :=
  (continuous_model n i.1 i.2).add (continuous_zeroContribution n i true)

private noncomputable def oscillation (n : ℕ) (t : ℝ) : ℂ :=
  frontierPhase (-(n : ℝ) * t)

private noncomputable def squaredError
    (E : ℕ → (Σ _ : ℕ, ℕ) → ℝ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ indices n, ∫ t in cell n i, ‖E n i t‖ ^ 2

private def SmallSquaredError (E : ℕ → (Σ _ : ℕ, ℕ) → ℝ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Even n →
    squaredError E n ≤ δ * (n : ℝ) / (1 + Real.log n)

private noncomputable def formulaError (n : ℕ) (i : Σ _ : ℕ, ℕ) (t : ℝ) : ℂ :=
  frontierS n frontierPrimeLogWeight t - nearModel n i t - zeroContribution n i false t

/-- Cut one: control the error remaining after inserting the finite zero sum.
The error includes the effect of the low-index cutoff. -/
def FiniteFormulaError : Prop := SmallSquaredError formulaError

/-- Cut two: control the squared error from the zeros below the cutoff line. -/
def FarZeroEnergy : Prop := SmallSquaredError (fun n i => zeroContribution n i false)

private noncomputable def integratedModel
    (M : ℕ → (Σ _ : ℕ, ℕ) → ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ indices n, ∫ t in cell n i, M n i t ^ 2 * oscillation n t

/-- Cut three: bound the negative part of the near-zero correction to the
signed integral, including its cross terms with the principal model. -/
def NearZeroSignedFloor : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
    -ε * (n : ℝ) ≤ (integratedModel nearModel n - integratedModel baseModel n).re

/-- A zero-free region containing the retained near strip is sufficient for the
signed cut. The conclusion only concerns the actual near correction. -/
theorem near_floor_of_zero_free
    (hZeroFree : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      (13 / 14 : ℝ) ≤ z.re → Goldbach.regularizedL χ z ≠ 0) :
    NearZeroSignedFloor := by
  classical
  have hNear (n : ℕ) (i : Σ _ : ℕ, ℕ) (t : ℝ) : zeroContribution n i true t = 0 := by
    unfold zeroContribution
    split
    · rfl
    · rename_i hq
      letI : NeZero i.1 := ⟨hq⟩
      have hEmpty (χ : DirichletCharacter ℂ i.1) :
          (spectrum χ n).filter (fun z => (13 / 14 : ℝ) ≤ z.re) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hm := Finset.mem_filter.mp hz
        exact hZeroFree i.1 χ z hm.2 ((mem_spectrum χ n z).mp hm.1).2
      simp only [Bool.true_eq, if_true, hEmpty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, neg_zero]
  intro ε hε
  filter_upwards [] with n _
  have hEq : integratedModel nearModel n = integratedModel baseModel n := by
    simp only [integratedModel, nearModel, hNear, add_zero]
  rw [hEq, sub_self, Complex.zero_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (by positivity)

private theorem eventually_base_model :
    ∀ᶠ n : ℕ in atTop,
      integratedModel baseModel n =
        frontierModelAnnulusSum n (frontierQ n) (frontierQ₁ n) (frontierH n) := by
  filter_upwards [eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_ge_atTop (1 : ℕ)] with n hgeo hQ hn
  unfold integratedModel indices
  rw [Finset.sum_sigma]
  exact frontierModelRingIntegralSum_eq_annulusSum n _ _ _ hn hQ hgeo.2.1

private theorem eventually_near_energy (hFormula : FiniteFormulaError) (hFar : FarZeroEnergy) :
    SmallSquaredError (fun n i t => frontierS n frontierPrimeLogWeight t - nearModel n i t) := by
  intro δ hδ
  filter_upwards [hFormula (δ / 4) (by positivity), hFar (δ / 4) (by positivity),
    eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_ge_atTop (1 : ℕ)] with n hF hZ hgeo hQ hn hEven
  let A (i : Σ _ : ℕ, ℕ) := formulaError n i
  let B (i : Σ _ : ℕ, ℕ) := zeroContribution n i false
  let S := frontierS n frontierPrimeLogWeight
  let D := cell n
  have hA (i) : Continuous (A i) :=
    ((continuous_primeSum n).sub (continuous_nearModel n i)).sub (continuous_zeroContribution n i false)
  have hB (i) : Continuous (B i) := continuous_zeroContribution n i false
  have hLocal (i) (hi : i ∈ indices n) :
      (∫ t in D i, ‖S t - nearModel n i t‖ ^ 2) ≤
        2 * ((∫ t in D i, ‖A i t‖ ^ 2) + (∫ t in D i, ‖B i t‖ ^ 2)) := by
    have hSub := cell_subset n hn hQ hgeo.2.2 i hi
    have hAi := (((hA i).norm.pow 2).intervalIntegrable (μ := volume) 0 1).1.mono_set hSub
    have hBi := (((hB i).norm.pow 2).intervalIntegrable (μ := volume) 0 1).1.mono_set hSub
    have hContinuous : Continuous (fun t => ‖S t - nearModel n i t‖ ^ 2) :=
      ((continuous_primeSum n).sub (continuous_nearModel n i)).norm.pow 2
    have hSi := (hContinuous.intervalIntegrable (μ := volume) 0 1).1.mono_set hSub
    have hSum : (∫ t in D i, ‖A i t‖ ^ 2) + (∫ t in D i, ‖B i t‖ ^ 2) =
        ∫ t in D i, (‖A i t‖ ^ 2 + ‖B i t‖ ^ 2) := (integral_add hAi hBi).symm
    rw [hSum, ← integral_const_mul]
    apply integral_mono hSi ((hAi.add hBi).const_mul 2)
    intro t
    change ‖S t - nearModel n i t‖ ^ 2 ≤ 2 * (‖A i t‖ ^ 2 + ‖B i t‖ ^ 2)
    have heq : S t - nearModel n i t = A i t + B i t := by simp [A, B, S, formulaError]
    rw [heq]
    calc
      _ ≤ (‖A i t‖ + ‖B i t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ _ := by nlinarith only [sq_nonneg (‖A i t‖ - ‖B i t‖)]
  have hL : 0 < 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
  unfold squaredError at *
  calc
    _ ≤ ∑ i ∈ indices n, 2 * ((∫ t in D i, ‖A i t‖ ^ 2) + (∫ t in D i, ‖B i t‖ ^ 2)) :=
      Finset.sum_le_sum hLocal
    _ = 2 * ((∑ i ∈ indices n, ∫ t in D i, ‖A i t‖ ^ 2) +
        (∑ i ∈ indices n, ∫ t in D i, ‖B i t‖ ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * ((δ / 4) * (n : ℝ) / (1 + Real.log n) +
        (δ / 4) * (n : ℝ) / (1 + Real.log n)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hF hEven) (hZ hEven)) (by norm_num)
    _ = _ := by ring

private theorem eventually_near_error :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ‖frontierRemSkirt n - integratedModel nearModel n‖ ≤
        (1 + 1 / η) * squaredError
          (fun n i t => frontierS n frontierPrimeLogWeight t - nearModel n i t) n +
        η * (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) := by
  classical
  filter_upwards [eventually_frontier_arcs_separated, frontierQ_eventually_ge 1,
    eventually_remaining_skirt_is_medium_rings, eventually_ge_atTop (1 : ℕ)]
    with n hgeo hQ hRings hn η hη
  have hSub := cell_subset n hn hQ hgeo.2.2
  have hDisjoint := cells_disjoint n hn hgeo.2.2
  have hD (i) (_ : i ∈ indices n) := cell_measurable n i
  let S := frontierS n frontierPrimeLogWeight
  let D := cell n
  let M := nearModel n
  let osc := oscillation n
  have hS := continuous_primeSum n
  have hOsc : Continuous osc := continuous_frontierPhase.comp (continuous_const.mul continuous_id)
  have hF : Continuous (frontierF n) := (hS.pow 2).mul hOsc
  have hAI (i) (hi : i ∈ indices n) : IntegrableOn (frontierF n) (D i) volume :=
    (hF.intervalIntegrable 0 1).1.mono_set (hSub i hi)
  have hUnionSub : (⋃ i ∈ indices n, D i) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro t ht
    simp only [mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hSub i hi ht
  have hUnionMeas : MeasurableSet (⋃ i ∈ indices n, D i) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => cell_measurable n i
  have hActual : frontierRemSkirt n = ∑ i ∈ indices n, ∫ t in D i, frontierF n t := by
    rw [frontierRemSkirt, frontierRemSkirtSet, hRings, rings_eq_biUnion,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_indicator hUnionMeas, inter_eq_right.mpr hUnionSub,
      integral_biUnion_finset _ hD hDisjoint hAI]
  rw [hActual, integratedModel, ← Finset.sum_sub_distrib]
  have hDiff (i) (hi : i ∈ indices n) :
      (∫ t in D i, frontierF n t) - (∫ t in D i, M i t ^ 2 * osc t) =
        ∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t := by
    have hm : Continuous (fun t => M i t ^ 2 * osc t) :=
      ((continuous_nearModel n i).pow 2).mul hOsc
    rw [← integral_sub (hAI i hi) ((hm.intervalIntegrable 0 1).1.mono_set (hSub i hi))]
    simp only [frontierF, S, M, osc, oscillation, sub_mul]
  refine (norm_sum_le _ _).trans ?_
  unfold squaredError
  calc
    _ = ∑ i ∈ indices n, ‖∫ t in D i, (S t ^ 2 - M i t ^ 2) * osc t‖ :=
      Finset.sum_congr rfl fun i hi => congrArg norm (hDiff i hi)
    _ ≤ _ := sum_setIntegral_square_difference_le (indices n) D hD hSub hDisjoint
      S M osc hS (fun i _ => continuous_nearModel n i) hOsc
      (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη

/-- The three independent analytic estimates imply the original skirt lower bound. -/
theorem eventual_floor_of_three_cuts
    (hFormula : FiniteFormulaError) (hFar : FarZeroEnergy) (hNear : NearZeroSignedFloor) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      -ε * (n : ℝ) ≤ (frontierRemSkirt n).re := by
  intro ε hε
  let K := Real.log 4
  have hK : 0 < K := Real.log_pos (by norm_num)
  let c := ε / (4 * K)
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := ε / (4 * (1 + 1 / c))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_near_energy hFormula hFar δ hδ, eventually_near_error,
    frontierModelAnnulusSum_floor (ε / 4) (by positivity), hNear (ε / 4) (by positivity),
    eventually_base_model, eventually_ge_atTop (1 : ℕ)]
    with n hV hError hModel hSigned hEq hn hEven
  let L := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg n]
  have hLpos : 0 < L := by linarith
  let η := c / L
  have hη : 0 < η := div_pos hc hLpos
  have hInv : 1 / η = L / c := by dsimp [η]; field_simp
  have hFactor : 1 + 1 / η ≤ (1 + 1 / c) * L := by
    rw [hInv]
    linarith only [hL, show (1 + 1 / c) * L = L + L / c by ring]
  have hFirst :
      (1 + 1 / η) * squaredError
        (fun n i t => frontierS n frontierPrimeLogWeight t - nearModel n i t) n ≤ ε / 4 * (n : ℝ) := calc
    _ ≤ (1 + 1 / η) * (δ * (n : ℝ) / L) :=
      mul_le_mul_of_nonneg_left (hV hEven) (by positivity)
    _ ≤ ((1 + 1 / c) * L) * (δ * (n : ℝ) / L) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ = _ := by dsimp [δ]; field_simp
  have hSecond : η * (∫ t in (0 : ℝ)..1, ‖frontierS n frontierPrimeLogWeight t‖ ^ 2) ≤
      ε / 4 * (n : ℝ) := calc
    _ ≤ η * (K * (n : ℝ) * L) :=
      mul_le_mul_of_nonneg_left (primeSum_energy_le n hn) hη.le
    _ = _ := by dsimp [η, c]; field_simp
  have hTotal := (hError η hη).trans (add_le_add hFirst hSecond)
  have hReal := (Complex.abs_re_le_norm (frontierRemSkirt n - integratedModel nearModel n)).trans hTotal
  have hNearReal := hSigned hEven
  rw [Complex.sub_re, hEq] at hNearReal
  rw [Complex.sub_re] at hReal
  linarith only [(abs_le.mp hReal).1, hNearReal, hModel hEven]

set_option maxHeartbeats 1500000 in
example (hFormula : FiniteFormulaError) (hFar : FarZeroEnergy) (hNear : NearZeroSignedFloor) :
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
  let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
  let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
  let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t);
  let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
  let H := fun n : ℕ => 256 * Q₁ n * Q n;
  let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
  let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
  let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
  let remSkirt := fun n : ℕ => intervalIntegral (fun t => ((wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n)).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume;
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (remSkirt n).re := by
  dsimp only
  intro e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventual_floor_of_three_cuts hFormula hFar hNear e he)
  refine ⟨N, fun n hn hEven => ?_⟩
  change -(e * (n : ℝ)) ≤ (frontierRemSkirt n).re
  simpa only [neg_mul] using hN n hn hEven

end PEqualNP.Outside.MediumSkirtTransfer


noncomputable section

namespace SkirtOscillatoryKernel

open Finset
open scoped BigOperators

private def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

private theorem chord_lower {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ Real.pi) :
    x / 2 ≤ ‖1 - phase x‖ := by
  have hhalf : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hsin := Real.mul_abs_le_abs_sin hhalf
  rw [abs_of_nonneg (by positivity : 0 ≤ x / 2)] at hsin
  rw [norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hπpos := Real.pi_pos
  have hscaled := (le_div_iff₀ hπpos).mpr (show x / 2 * Real.pi ≤ 2 * x by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr Real.pi_lt_four.le)])
  have hrescaled : 2 / Real.pi * (x / 2) = (x / 2 * 2) / Real.pi := by ring
  rw [hrescaled] at hsin
  calc
    x / 2 ≤ (2 * x) / Real.pi := hscaled
    _ ≤ 2 * |Real.sin (x / 2)| := by
      have h2 := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2)
      convert h2 using 1
      ring

private theorem telescope (c s : ℕ → ℂ)
    (N : ℕ) (he : ∀ k ≤ N, c k * (s k - s (k + 1)) = s k) :
    (∑ k ∈ range (N + 1), s k) = c 0 * s 0 - c N * s (N + 1) +
      ∑ k ∈ range N, (c (k + 1) - c k) * s (k + 1) := by
  induction N with
  | zero =>
    simp only [zero_add, sum_range_one, range_zero, sum_empty, add_zero]
    rw [← mul_sub, he 0 (by omega)]
  | succ N ih =>
    rw [sum_range_succ, ih (fun k hk => he k (by omega)), sum_range_succ]
    have h := he (N + 1) le_rfl
    linear_combination -h

private theorem antitone_difference_sum (δ : ℕ → ℝ) (hδ : Antitone δ) (N : ℕ) :
    (∑ k ∈ range N, |δ (k + 1) - δ k|) = δ 0 - δ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, abs_of_nonpos (sub_nonpos.mpr (hδ (Nat.le_succ N)))]
    ring

private theorem log_ratio_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (1 + 1 / x) ∧ Real.log (1 + 1 / x) ≤ 1 / x := by
  have hy : 0 < 1 + 1 / x := by positivity
  have he : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by
    rw [← one_div]
    field_simp [hx.ne', hy.ne', (show x + 1 ≠ 0 by positivity)]
    ring
  constructor
  · rw [← he]
    exact Real.one_sub_inv_le_log_of_pos hy
  · linarith [Real.log_le_sub_one_of_pos hy]

private theorem weighted_sum_bound (w : ℕ → ℝ) (s : ℕ → ℂ)
    (hw : ∀ j, 0 ≤ w j) (hm : Antitone w) {C : ℝ} (N : ℕ)
    (hC : ∀ j ≤ N, ‖∑ k ∈ range (j + 1), s k‖ ≤ C) :
    ‖∑ k ∈ range (N + 1), w k • s k‖ ≤ w 0 * C := by
  rw [sum_range_by_parts]
  simp only [Nat.add_sub_cancel]
  calc
    _ ≤ ‖w N • (∑ j ∈ range (N + 1), s j)‖ +
        ‖∑ k ∈ range N, (w (k + 1) - w k) • (∑ j ∈ range (k + 1), s j)‖ :=
      norm_sub_le _ _
    _ ≤ w N * C + ∑ k ∈ range N, |w (k + 1) - w k| * C := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw N)]
        exact mul_le_mul_of_nonneg_left (hC N le_rfl) (hw N)
      · apply (norm_sum_le ..).trans
        apply sum_le_sum
        intro k hk
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC k ((mem_range.mp hk).le)) (abs_nonneg _)
    _ = _ := by
      rw [← sum_mul, antitone_difference_sum w hm]
      ring

private theorem cpow_mul_phase {x : ℝ} (hx : 0 < x) (β γ t : ℝ) :
    (x : ℂ) ^ ((β : ℂ) + (γ : ℂ) * Complex.I - 1) * phase (2 * Real.pi * t * x) =
      ((x ^ (β - 1) : ℝ) : ℂ) * phase (γ * Real.log x + 2 * Real.pi * t * x) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold phase
  rw [Complex.cpow_def_of_ne_zero hx', ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem reciprocal_components {x : ℝ} (hx : 0 < x) (hxπ : x ≤ Real.pi) :
    ((1 - phase x)⁻¹).re = 1 / 2 ∧
    ((1 - phase x)⁻¹).im = Real.cos (x / 2) / (2 * Real.sin (x / 2)) := by
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hre : (phase x).re = Real.cos x := by
    rw [phase, mul_comm, Complex.exp_ofReal_mul_I_re]
  have him : (phase x).im = Real.sin x := by
    rw [phase, mul_comm, Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring]
    exact Real.cos_two_mul_eq_one_sub _
  have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring]
    exact Real.sin_two_mul _
  have hnorm : Complex.normSq (1 - phase x) = 4 * Real.sin (x / 2) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_sub_rev, phase,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hs]
    ring
  constructor
  · rw [Complex.inv_re, Complex.sub_re, Complex.one_re, hre, hcos, hnorm]
    field_simp [hs.ne']
    ring
  · rw [Complex.inv_im, Complex.sub_im, Complex.one_im, him, hsin, hnorm]
    field_simp [hs.ne']
    ring

private theorem reciprocal_im_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    ((1 - phase y)⁻¹).im ≤ ((1 - phase x)⁻¹).im := by
  have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hy0 : 0 < y := hx.trans_le hxy
  have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  rw [(reciprocal_components hx (hxy.trans hy)).2, (reciprocal_components (hx.trans_le hxy) hy).2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := y / 2 - x / 2)
    (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at hs
  nlinarith only [hs]

private theorem norm_sub_of_same_re {a b : ℂ} (hre : a.re = b.re) :
    ‖a - b‖ = |a.im - b.im| := by
  have he : a - b = ((a.im - b.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 900000 in
/-- The constant real part of the inverse chords makes their variation
telescopic. This gives a first-derivative bound for the whole interval. -/
theorem sum_bound_sharp (s : ℕ → ℂ) (δ : ℕ → ℝ) {l : ℝ}
    (hl : 0 < l) (hδ : Antitone δ)
    (N : ℕ) (hlower : ∀ k ≤ N, l ≤ δ k) (hupper : ∀ k ≤ N, δ k ≤ Real.pi)
    (hs : ∀ k, ‖s k‖ = 1) (hstep : ∀ k, s (k + 1) = phase (δ k) * s k) :
    ‖∑ k ∈ range (N + 1), s k‖ ≤ 8 / l := by
  let D : ℝ := l / 2
  let c (k : ℕ) : ℂ := (1 - phase (δ k))⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  have hbound (k : ℕ) (hk : k ≤ N) : D ≤ ‖1 - phase (δ k)‖ :=
    (div_le_div_of_nonneg_right (hlower k hk) (by norm_num)).trans
      (chord_lower (hl.le.trans (hlower k hk)) (hupper k hk))
  have he (k : ℕ) (hk : k ≤ N) : c k * (s k - s (k + 1)) = s k := by
    have hne := norm_pos_iff.mp (hD.trans_le (hbound k hk))
    rw [hstep, ← one_sub_mul]
    exact inv_mul_cancel_left₀ hne _
  have hcn (k : ℕ) (hk : k ≤ N) : ‖c k‖ ≤ 1 / D := by
    change ‖(1 - phase (δ k))⁻¹‖ ≤ _
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hD (hbound k hk)
  have hdiff (k : ℕ) (hk : k < N) : ‖c (k + 1) - c k‖ = (c (k + 1)).im - (c k).im := by
    have hk' : k + 1 ≤ N := by omega
    have hright (j : ℕ) (hj : j ≤ N) := reciprocal_components
      (hl.trans_le (hlower j hj)) (hupper j hj)
    have him := reciprocal_im_antitone (hl.trans_le (hlower (k + 1) hk'))
      (hδ (Nat.le_succ k)) (hupper k hk.le)
    rw [norm_sub_of_same_re ((hright (k + 1) hk').1.trans (hright k hk.le).1.symm),
      abs_of_nonneg (sub_nonneg.mpr him)]
  have hsum : (∑ k ∈ range N, ((c (k + 1)).im - (c k).im)) = (c N).im - (c 0).im := by
    exact Finset.sum_range_sub (fun k => (c k).im) N
  have htotal : ∑ k ∈ range N, ‖c (k + 1) - c k‖ ≤ 1 / D + 1 / D := by
    rw [sum_congr rfl (fun k hk => hdiff k (mem_range.mp hk)), hsum]
    have h0 := (neg_le_abs (c 0).im).trans (Complex.abs_im_le_norm (c 0))
    have hN := (le_abs_self (c N).im).trans (Complex.abs_im_le_norm (c N))
    rw [sub_eq_add_neg]
    exact add_le_add (hN.trans (hcn N le_rfl))
      (h0.trans (hcn 0 (Nat.zero_le N)))
  rw [telescope c s N he]
  calc
    _ ≤ (‖c 0‖ + ‖c N‖) + ∑ k ∈ range N, ‖c (k + 1) - c k‖ := by
      apply (norm_add_le ..).trans
      apply add_le_add
      · exact (norm_sub_le ..).trans (by simp [hs])
      · exact (norm_sum_le ..).trans (by simp [hs])
    _ ≤ (1 / D + 1 / D) + (1 / D + 1 / D) :=
      add_le_add (add_le_add (hcn 0 (Nat.zero_le N)) (hcn N le_rfl)) htotal
    _ = _ := by dsimp [D]; ring

#print axioms sum_bound_sharp


/-- The phase estimate over all indices through U. In the skirt application,
U is n and M is the first index above the low-index truncation. -/
theorem log_sum_le (M N U : ℕ) {γ t : ℝ}
    (hM : 0 < M) (hN : M + N ≤ U) (hγ : 0 < γ)
    (ht : |2 * Real.pi * t| ≤ γ / (4 * (U : ℝ)))
    (hπ : 2 * γ / (M : ℝ) ≤ Real.pi) :
    ‖∑ j ∈ range (N + 1),
      phase (γ * Real.log ((M + j : ℕ) : ℝ) + 2 * Real.pi * t * (M + j : ℕ))‖ ≤
      32 * (U : ℝ) / γ := by
  let x (j : ℕ) : ℝ := ((M + j : ℕ) : ℝ)
  let f (j : ℕ) : ℝ := γ * Real.log (x j) + 2 * Real.pi * t * x j
  let δ (j : ℕ) : ℝ := γ * Real.log (1 + 1 / x j) + 2 * Real.pi * t
  let l := γ / (4 * (U : ℝ))
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hMU : (M : ℝ) ≤ U := by exact_mod_cast (by omega : M ≤ U)
  have hUp : (0 : ℝ) < U := hMp.trans_le hMU
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hx (j : ℕ) : (M : ℝ) ≤ x j := by
    change (M : ℝ) ≤ ((M + j : ℕ) : ℝ)
    exact_mod_cast Nat.le_add_right M j
  have hxp (j : ℕ) : 0 < x j := hMp.trans_le (hx j)
  have hδ : Antitone δ := by
    intro j k hjk
    have hmono : x j ≤ x k := by
      change ((M + j : ℕ) : ℝ) ≤ ((M + k : ℕ) : ℝ)
      exact_mod_cast Nat.add_le_add_left hjk M
    have hrec := one_div_le_one_div_of_le (hxp j) hmono
    have hl := Real.log_le_log (by positivity : 0 < 1 + 1 / x k)
      (add_le_add (le_refl (1 : ℝ)) hrec)
    exact add_le_add (mul_le_mul_of_nonneg_left hl hγ.le) le_rfl
  have hl : 0 < l := by dsimp [l]; positivity
  have hlower (j : ℕ) (hj : j ≤ N) : l ≤ δ j := by
    have hxU : x j ≤ U := by
      change ((M + j : ℕ) : ℝ) ≤ U
      exact_mod_cast (by omega : M + j ≤ U)
    have hrec : 1 / (2 * (U : ℝ)) ≤ 1 / (x j + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hrec.trans (log_ratio_bounds (hxp j)).1) hγ.le
    have htlo := (abs_le.mp ht).1
    change l ≤ γ * Real.log (1 + 1 / x j) + 2 * Real.pi * t
    dsimp [l]
    rw [mul_one_div] at hmul
    have hscale : γ / (2 * (U : ℝ)) = 2 * (γ / (4 * (U : ℝ))) := by ring
    linarith
  have hupper (j : ℕ) (_ : j ≤ N) : δ j ≤ Real.pi := by
    have hlog := (log_ratio_bounds (hxp j)).2.trans (one_div_le_one_div_of_le hMp (hx j))
    have hmul := mul_le_mul_of_nonneg_left hlog hγ.le
    have hthi := (abs_le.mp ht).2
    have hsmall : γ / (4 * (U : ℝ)) ≤ γ / (M : ℝ) :=
      div_le_div_of_nonneg_left hγ.le hMp (by linarith)
    rw [mul_one_div] at hmul
    apply le_trans _ hπ
    dsimp [δ]
    rw [mul_div_assoc]
    linarith
  have hstep (j : ℕ) : phase (f (j + 1)) = phase (δ j) * phase (f j) := by
    have hratio : 1 + 1 / x j = (x j + 1) / x j := by field_simp [(hxp j).ne']
    have hlog : Real.log (1 + 1 / x j) = Real.log (x j + 1) - Real.log (x j) := by
      rw [hratio, Real.log_div (by positivity) (hxp j).ne']
    have hstepX : x (j + 1) = x j + 1 := by simp [x, Nat.cast_add, add_assoc]
    rw [← phase_add]
    congr 1
    dsimp [f, δ]
    rw [hstepX, hlog]
    ring
  have h := sum_bound_sharp (fun j => phase (f j)) δ hl hδ N hlower hupper
    (fun j => phase_norm (f j)) hstep
  refine h.trans_eq ?_
  dsimp [l]
  field_simp [hγ.ne', hUp.ne']
  ring

/-- The full retained complex-power kernel for a zero of sufficiently high
positive ordinate, provided the offset is in the nonstationary range. -/
theorem retained_zero_kernel_le (M N U : ℕ) {β γ t : ℝ}
    (hM : 0 < M) (hN : M + N ≤ U) (hβ : β ≤ 1) (hγ : 0 < γ)
    (ht : |2 * Real.pi * t| ≤ γ / (4 * (U : ℝ)))
    (hπ : 2 * γ / (M : ℝ) ≤ Real.pi) :
    ‖∑ j ∈ range (N + 1),
      ((M + j : ℕ) : ℂ) ^ ((β : ℂ) + (γ : ℂ) * Complex.I - 1) *
        phase (2 * Real.pi * t * (M + j : ℕ))‖ ≤
      (M : ℝ) ^ (β - 1) * (32 * (U : ℝ) / γ) := by
  let x (j : ℕ) : ℝ := ((M + j : ℕ) : ℝ)
  let w (j : ℕ) : ℝ := x j ^ (β - 1)
  let s (j : ℕ) : ℂ := phase (γ * Real.log (x j) + 2 * Real.pi * t * x j)
  have hx (j : ℕ) : 0 < x j := by
    change 0 < ((M + j : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < M + j)
  have hw (j : ℕ) : 0 ≤ w j := Real.rpow_nonneg (hx j).le _
  have hm : Antitone w := by
    intro i j hij
    have hmono : x i ≤ x j := by
      change ((M + i : ℕ) : ℝ) ≤ ((M + j : ℕ) : ℝ)
      exact_mod_cast Nat.add_le_add_left hij M
    exact Real.rpow_le_rpow_of_nonpos (hx i) hmono (sub_nonpos.mpr hβ)
  have h := weighted_sum_bound w s hw hm N
    (fun j hj => log_sum_le M j U hM (by omega) hγ ht hπ)
  have he (j : ℕ) :
      ((M + j : ℕ) : ℂ) ^ ((β : ℂ) + (γ : ℂ) * Complex.I - 1) *
        phase (2 * Real.pi * t * (M + j : ℕ)) = w j • s j := by
    simpa only [w, s, x, Complex.real_smul, Complex.ofReal_natCast] using
      cpow_mul_phase (hx j) β γ t
  simp_rw [he]
  simpa only [w, x, Nat.add_zero] using h

#print axioms retained_zero_kernel_le

open scoped ComplexConjugate

/-- The finite kernel used by the skirt's zero model. -/
def zeroKernel (m n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc m n, (k : ℂ) ^ (z - 1) *
    Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)

private theorem kernel_conj (m n : ℕ) (z : ℂ) (t : ℝ) :
    zeroKernel m n (conj z) (-t) = conj (zeroKernel m n z t) := by
  unfold zeroKernel
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  have harg : (k : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have hpow : conj ((k : ℂ) ^ (z - 1)) = (k : ℂ) ^ (conj z - 1) := by
    simpa only [map_sub, map_one, Complex.conj_natCast] using
      (Complex.cpow_conj (k : ℂ) (z - 1) harg).symm
  rw [map_mul, hpow, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem kernel_le_of_im_pos (m n : ℕ) (z : ℂ) (t : ℝ)
    (hβ : z.re ≤ 1) (hγ : 0 < z.im)
    (ht : |2 * Real.pi * t| ≤ z.im / (4 * (n : ℝ)))
    (hπ : 2 * z.im / ((m : ℝ) + 1) ≤ Real.pi) :
    ‖zeroKernel m n z t‖ ≤ ((m : ℝ) + 1) ^ (z.re - 1) * (32 * (n : ℝ) / z.im) := by
  by_cases hmn : m < n
  · have h := retained_zero_kernel_le (m + 1) (n - (m + 1)) n
      (β := z.re) (γ := z.im) (t := t)
      (by omega) (by omega) hβ hγ ht (by exact_mod_cast hπ)
    have hz : z - 1 = (z.re : ℂ) + (z.im : ℂ) * Complex.I - 1 :=
      congrArg (fun z : ℂ => z - 1) z.re_add_im.symm
    have hphase (k : ℕ) :
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
          phase (2 * Real.pi * t * k) := by
      unfold phase
      congr 1
      push_cast
      ring
    unfold zeroKernel
    simp_rw [hz, hphase]
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
      show n + 1 - (m + 1) = n - (m + 1) + 1 by omega]
    simpa only [Nat.cast_add, Nat.cast_one] using h
  · rw [zeroKernel, Ioc_eq_empty (by omega), sum_empty, norm_zero]
    positivity

/-- The full finite zero kernel has an inverse-height bound when its linear
oscillation stays below the logarithmic one, for either sign of the height. -/
theorem zero_kernel_le (m n : ℕ) (z : ℂ) (t : ℝ) (hβ : z.re ≤ 1)
    (hγ : z.im ≠ 0) (ht : |2 * Real.pi * t| ≤ |z.im| / (4 * (n : ℝ)))
    (hπ : 2 * |z.im| / ((m : ℝ) + 1) ≤ Real.pi) :
    ‖zeroKernel m n z t‖ ≤ ((m : ℝ) + 1) ^ (z.re - 1) * (32 * (n : ℝ) / |z.im|) := by
  rcases lt_or_gt_of_ne hγ with hn | hp
  · have h := kernel_le_of_im_pos m n (conj z) (-t)
      (by simpa using hβ) (by simpa using hn)
      (by simpa [abs_of_neg hn, mul_neg, abs_neg] using ht)
      (by simpa [abs_of_neg hn] using hπ)
    simpa only [kernel_conj, Complex.norm_conj, Complex.conj_re, Complex.conj_im,
      abs_of_neg hn] using h
  · simp only [abs_of_pos hp] at ht hπ ⊢
    exact kernel_le_of_im_pos m n z t hβ hp ht hπ

#print axioms zero_kernel_le

open MeasureTheory
open scoped Interval

/-- High zeros in the actual finite spectrum meet the upper step constraint
at the project's cutoff ⌊n^(99/100)⌋. -/
theorem frontier_zero_kernel_le {n : ℕ} (hn : 1 ≤ n) (z : ℂ) (t : ℝ)
    (hβ : z.re ≤ 1) (hγ : z.im ≠ 0) (hheight : |z.im| ≤ Real.sqrt (n : ℝ))
    (ht : |2 * Real.pi * t| ≤ |z.im| / (4 * (n : ℝ))) :
    ‖zeroKernel ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊ n z t‖ ≤ 32 * (n : ℝ) / |z.im| := by
  let m := ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : (n : ℝ) ^ (99 / 100 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hπ : 2 * |z.im| / ((m : ℝ) + 1) ≤ Real.pi := by
    calc
      _ ≤ 2 := (div_le_iff₀ hM).2 (by linarith [hheight.trans hsqrt, hfloor.le])
      _ ≤ _ := by linarith [Real.pi_gt_three]
  have hweight : ((m : ℝ) + 1) ^ (z.re - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
      (sub_nonpos.mpr hβ)
  exact (zero_kernel_le m n z t hβ hγ ht hπ).trans
    ((mul_le_mul_of_nonneg_right hweight (by positivity)).trans_eq (one_mul _))

/-- The inverse-height estimate transfers to the squared kernel on an
eligible arc, with the factor given by its length. -/
theorem frontier_zero_kernel_energy_le {n : ℕ} (hn : 1 ≤ n) (z : ℂ) {a b : ℝ}
    (hab : a ≤ b) (hβ : z.re ≤ 1) (hγ : z.im ≠ 0)
    (hheight : |z.im| ≤ Real.sqrt (n : ℝ))
    (hphase : ∀ t ∈ Set.Icc a b, |2 * Real.pi * t| ≤ |z.im| / (4 * (n : ℝ))) :
    (∫ t in a..b, ‖zeroKernel ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊ n z t‖ ^ 2) ≤
      (b - a) * (32 * (n : ℝ) / |z.im|) ^ 2 := by
  let m := ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊
  have hK : Continuous (zeroKernel m n z) := by
    unfold zeroKernel
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const))
  have hF : Continuous (fun t => ‖zeroKernel m n z t‖ ^ 2) := hK.norm.pow 2
  have h := intervalIntegral.integral_mono_on hab (μ := volume)
    (hF.intervalIntegrable a b) intervalIntegrable_const
    (g := fun _ => (32 * (n : ℝ) / |z.im|) ^ 2) (fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (frontier_zero_kernel_le hn z t hβ hγ hheight (hphase t ht)) 2)
  simpa only [m, intervalIntegral.integral_const, smul_eq_mul] using h

#print axioms frontier_zero_kernel_energy_le


/-- A finite high-zero sum with the actual low-index cutoff. The weights can
include analytic multiplicity and Gauss coefficients. -/
theorem frontier_high_zero_sum_energy_le {n : ℕ} (hn : 1 ≤ n)
    (Z : Finset ℂ) (w : ℂ → ℂ) {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b)
    (hZ : ∀ z ∈ Z, z.re ≤ 1 ∧ T ≤ |z.im| ∧ |z.im| ≤ Real.sqrt (n : ℝ))
    (hphase : ∀ t ∈ Set.Icc a b, |2 * Real.pi * t| ≤ T / (4 * (n : ℝ))) :
    (∫ t in a..b, ‖∑ z ∈ Z, w z * zeroKernel ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊ n z t‖ ^ 2) ≤
      (b - a) * ((32 * (n : ℝ) / T) * ∑ z ∈ Z, ‖w z‖) ^ 2 := by
  let m := ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊
  let K (t : ℝ) : ℂ := ∑ z ∈ Z, w z * zeroKernel m n z t
  let B : ℝ := (32 * (n : ℝ) / T) * ∑ z ∈ Z, ‖w z‖
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖K t‖ ≤ B := by
    unfold K B
    apply (norm_sum_le ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨hre, hlow, hhigh⟩ := hZ z hz
    have him : z.im ≠ 0 := by
      intro e
      simp [e] at hlow
      linarith
    have hf := (hphase t ht).trans (div_le_div_of_nonneg_right hlow (by positivity))
    have hkernel := frontier_zero_kernel_le hn z t hre him hhigh hf
    rw [norm_mul, mul_comm (‖w z‖)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact hkernel.trans (div_le_div_of_nonneg_left (by positivity) hT hlow)
  have hK : Continuous K := by
    unfold K
    apply continuous_finsetSum
    intro z _
    apply continuous_const.mul
    unfold zeroKernel
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const))
  have hF : Continuous (fun t => ‖K t‖ ^ 2) := hK.norm.pow 2
  have h := intervalIntegral.integral_mono_on hab (μ := volume)
    (hF.intervalIntegrable a b) intervalIntegrable_const (g := fun _ => B ^ 2)
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hpoint t ht) 2)
  simpa only [K, m, B, intervalIntegral.integral_const, smul_eq_mul] using h

#print axioms frontier_high_zero_sum_energy_le


/-- On a whole centred wide arc of radius H/(qn), a height cutoff T at least
8πH/q meets the nonstationary condition throughout the arc. -/
theorem frontier_wide_arc_high_zero_energy_le {n q H : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (Z : Finset ℂ) (w : ℂ → ℂ) {T : ℝ} (hT : 0 < T)
    (hcutoff : (8 * Real.pi * (H : ℝ)) / (q : ℝ) ≤ T)
    (hZ : ∀ z ∈ Z, z.re ≤ 1 ∧ T ≤ |z.im| ∧ |z.im| ≤ Real.sqrt (n : ℝ)) :
    let r := (H : ℝ) / ((q : ℝ) * n)
    (∫ t in -r..r, ‖∑ z ∈ Z, w z * zeroKernel ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊ n z t‖ ^ 2) ≤
      (2 * r) * ((32 * (n : ℝ) / T) * ∑ z ∈ Z, ‖w z‖) ^ 2 := by
  dsimp only
  let r : ℝ := (H : ℝ) / ((q : ℝ) * n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hphase (t : ℝ) (ht : t ∈ Set.Icc (-r) r) :
      |2 * Real.pi * t| ≤ T / (4 * (n : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    calc
      _ ≤ (2 * Real.pi) * r :=
        mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
      _ = (8 * Real.pi * (H : ℝ) / (q : ℝ)) / (4 * (n : ℝ)) := by
        dsimp [r]
        field_simp [hn'.ne', hq'.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hcutoff (by positivity)
  have h := frontier_high_zero_sum_energy_le hn Z w hT
    (show -r ≤ r by linarith) hZ hphase
  change (∫ t in -r..r, ‖∑ z ∈ Z, w z * zeroKernel ⌊(n : ℝ) ^ (99 / 100 : ℝ)⌋₊ n z t‖ ^ 2) ≤ _
  convert h using 1
  ring

#print axioms frontier_wide_arc_high_zero_energy_le

end SkirtOscillatoryKernel




namespace PEqualNP.Outside.MediumSkirtTransfer

open Complex Finset MeasureTheory
open scoped Interval

/-- Specialize the inverse-height bound to the near half of the actual
regularized Dirichlet spectrum, with arbitrary model weights at each zero. -/
theorem high_spectrum_arc_energy_le {q n H : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 1 ≤ n) (W : ℂ → ℂ)
    {T : ℝ} (hT : 0 < T)
    (hcutoff : 8 * Real.pi * (H : ℝ) / (q : ℝ) ≤ T) :
    let Z := (spectrum χ n).filter (fun z => (13 / 14 : ℝ) ≤ z.re ∧ T ≤ |z.im|)
    let r : ℝ := (H : ℝ) / ((q : ℝ) * n)
    (∫ t in -r..r, ‖∑ z ∈ Z, W z * spectralKernel n z t‖ ^ 2) ≤
      (2 * r) * ((32 * (n : ℝ) / T) * ∑ z ∈ Z, ‖W z‖) ^ 2 := by
  dsimp only
  let Z := (spectrum χ n).filter (fun z => (13 / 14 : ℝ) ≤ z.re ∧ T ≤ |z.im|)
  have hZ (z : ℂ) (hz : z ∈ Z) :
      z.re ≤ 1 ∧ T ≤ |z.im| ∧ |z.im| ≤ Real.sqrt (n : ℝ) := by
    have hs := Finset.mem_filter.mp hz
    have hr := ((mem_spectrum χ n z).mp hs.1).1
    exact ⟨hr.1.2, hs.2.2, abs_le.mpr hr.2⟩
  exact SkirtOscillatoryKernel.frontier_wide_arc_high_zero_energy_le
    (q := q) (H := H) hn (Nat.pos_of_ne_zero (NeZero.ne q)) Z W hT hcutoff hZ

#print axioms high_spectrum_arc_energy_le

end PEqualNP.Outside.MediumSkirtTransfer
