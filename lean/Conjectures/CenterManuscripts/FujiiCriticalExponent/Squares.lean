import Conjectures.CenterManuscripts.FujiiCriticalExponent.Assembly
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveSquares
-/

noncomputable section
namespace Fujii.EffectiveSquares
open Set Finset Real MeasureTheory Filter
open CubeBounds EffectiveAssembly LargeScaleArithmetic

def primeCount (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊

def dusartMinorant (t : ℝ) : ℝ := t / log t + t / (log t)^2

def DusartLower599 : Prop := ∀ t : ℝ, 599 ≤ t → dusartMinorant t ≤ primeCount t

theorem dusartMinorant_eq_product (t : ℝ) :
    dusartMinorant t = t / log t * (1 + 1 / log t) := by
  unfold dusartMinorant
  ring

def squareArgument (a X u : ℝ) : ℝ := sqrt X * u^(1/(2*a))

private def squareCut (a X : ℝ) (p : ℕ) : ℝ := ((p:ℝ)^2 / X)^a

private theorem squareCut_nonneg {X : ℝ} (hX : 0 < X) (a : ℝ) (p : ℕ) :
    0 ≤ squareCut a X p := Real.rpow_nonneg (div_nonneg (sq_nonneg _) hX.le) _

private theorem squareArgument_cut {a X : ℝ} (ha : 0 < a) (hX : 0 < X) (p : ℕ) :
    squareArgument a X (squareCut a X p) = p := by
  have he : a * (1/(2*a)) = (1/2:ℝ) := by field_simp
  rw [squareArgument, sqrt_eq_rpow, squareCut, ← Real.rpow_mul (div_nonneg (sq_nonneg _) hX.le),
    he, Real.div_rpow (sq_nonneg _) hX.le, ← Real.rpow_natCast (p:ℝ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num [mul_div_cancel₀, (Real.rpow_pos_of_pos hX (1/2:ℝ)).ne']

private theorem squareArgument_monotone {a X u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (huv : u ≤ v) :
    squareArgument a X u ≤ squareArgument a X v :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv (by positivity)) (sqrt_nonneg _)

private theorem squareCut_le_iff {a X u : ℝ} (ha : 0 < a) (hX : 0 < X) (hu : 0 ≤ u) (p : ℕ) :
    squareCut a X p ≤ u ↔ (p:ℝ) ≤ squareArgument a X u := by
  rw [← squareArgument_cut ha hX p]
  unfold squareArgument
  rw [mul_le_mul_iff_right₀ (sqrt_pos_of_pos hX), Real.rpow_le_rpow_iff (squareCut_nonneg hX a p) hu (by positivity)]

private def oddTerm (a X : ℝ) (p : ℕ) := if p.Prime ∧ 2 < p then expWeight a X (p^2) else 0

private theorem oddTerm_nonneg (a X : ℝ) (p : ℕ) : 0 ≤ oddTerm a X p := by
  unfold oddTerm
  split_ifs <;> first | exact (expWeight_pos ..).le | exact le_rfl

private theorem oddTerm_summable {a X : ℝ} (ha : 1 ≤ a) (hX : 0 < X) : Summable (oddTerm a X) := by
  obtain ⟨N, hN⟩ := exists_nat_ge X
  apply (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hX))).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (oddTerm_nonneg ..)]
  by_cases h : p.Prime ∧ 2 < p
  · have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast h.1.one_le
    have hsq : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hp1)]
    have hratio : 1 ≤ (p:ℝ)^2 / X := (le_div_iff₀ hX).mpr (by simpa using (hN.trans (Nat.cast_le.mpr hp)).trans hsq)
    have hpow : (p:ℝ)^2 / X ≤ ((p:ℝ)^2 / X)^a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio ha
    simp only [oddTerm, h, and_self, ite_true, expWeight, expKernel, Nat.cast_pow, exp_le_exp]
    calc
      _ ≤ -((p:ℝ) / X) := neg_le_neg ((div_le_div_of_nonneg_right hsq hX.le).trans hpow)
      _ = _ := by ring
  · simpa [oddTerm, h] using (exp_pos ((p:ℝ)* -(1 / X))).le

theorem primeCount_square_window {a X L U : ℝ} (ha : 1 ≤ a) (hX : 0 < X) (hL : 0 ≤ L) :
    IntegrableOn (fun u => exp (-u) * primeCount (squareArgument a X u)) (Icc L U) ∧
    (∫ u in Icc L U, exp (-u) * primeCount (squareArgument a X u)) ≤ oddPrimeSquares a X + 1 := by
  classical
  have ha0 : 0 < a := by linarith
  let P := Nat.primesLE ⌊squareArgument a X U⌋₊
  let layer := fun p : ℕ => (Ici (squareCut a X p)).indicator (fun u : ℝ => exp (-u))
  have hlayer (p : ℕ) : IntegrableOn (layer p) (Icc L U) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).indicator measurableSet_Ici
  have hsum : IntegrableOn (fun u => ∑ p ∈ P, layer p u) (Icc L U) := integrable_finsetSum P (fun p _ => hlayer p)
  have hcount : EqOn (fun u => ∑ p ∈ P, layer p u)
      (fun u => exp (-u) * primeCount (squareArgument a X u)) (Icc L U) := by
    intro u hu
    have hu0 := hL.trans hu.1
    have ht : 0 ≤ squareArgument a X u := mul_nonneg (sqrt_nonneg _) (Real.rpow_nonneg hu0 _)
    have hmono := Nat.floor_mono (squareArgument_monotone (X := X) ha0 hu0 hu.2)
    have hf : P.filter (fun p => squareCut a X p ≤ u) = Nat.primesLE ⌊squareArgument a X u⌋₊ := by
      ext p
      rw [mem_filter, squareCut_le_iff ha0 hX hu0, Nat.mem_primesLE (n := ⌊squareArgument a X u⌋₊), Nat.le_floor_iff ht]
      constructor
      · rintro ⟨hp, hpt⟩
        exact ⟨hpt, (Nat.mem_primesLE.mp hp).2⟩
      · rintro ⟨hpt, hp⟩
        exact ⟨Nat.mem_primesLE.mpr ⟨((Nat.le_floor_iff ht).mpr hpt).trans hmono, hp⟩, hpt⟩
    calc
      ∑ p ∈ P, layer p u = ((P.filter (fun p => squareCut a X p ≤ u)).card : ℝ) * exp (-u) := by
        rw [← Finset.sum_boole, Finset.sum_mul]
        apply sum_congr rfl
        intro p _
        by_cases h : squareCut a X p ≤ u <;> simp [layer, h]
      _ = _ := by rw [hf, Nat.primesLE_card_eq_primeCounting, mul_comm]; rfl
  refine ⟨hsum.congr_fun hcount measurableSet_Icc, ?_⟩
  have hweight (p : ℕ) : (∫ u in Icc L U, layer p u) ≤ expWeight a X (p^2) := by
    rw [show layer p = (Ici (squareCut a X p)).indicator (fun u : ℝ => exp (-u)) from rfl,
      setIntegral_indicator measurableSet_Ici]
    calc
      _ ≤ ∫ u : ℝ in Ici (squareCut a X p), exp (-u) :=
        setIntegral_mono_set ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi _))
          (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall (show Icc L U ∩ Ici (squareCut a X p) ⊆ Ici (squareCut a X p) from inter_subset_right))
      _ = _ := by rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]; simp [expWeight, expKernel, squareCut]
  have hone : (∑ p ∈ P, if p = 2 then (1:ℝ) else 0) ≤ 1 := by
    classical
    simp only [sum_ite_eq']
    split_ifs <;> norm_num
  calc
    _ = ∑ p ∈ P, ∫ u in Icc L U, layer p u := by
      rw [← setIntegral_congr_fun measurableSet_Icc hcount, integral_finsetSum P (fun p _ => hlayer p)]
    _ ≤ ∑ p ∈ P, (oddTerm a X p + (if p = 2 then 1 else 0)) := by
      apply sum_le_sum
      intro p hp
      apply (hweight p).trans
      have hprime := (Nat.mem_primesLE.mp hp).2
      by_cases h2 : p = 2
      · subst p
        simp only [oddTerm, show ¬ (Nat.Prime 2 ∧ 2 < 2) by omega, ite_false, ite_true, zero_add]
        change exp (-(((↑((2:ℕ)^2):ℝ)/X)^a)) ≤ 1
        exact exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _))
      · have hp2 : 2 < p := lt_of_le_of_ne hprime.two_le (Ne.symm h2)
        simp [oddTerm, hprime, hp2, h2]
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add ((oddTerm_summable ha hX).sum_le_tsum P (fun p _ => oddTerm_nonneg ..)) hone

private theorem squareArgument_lower {a X u : ℝ} (ha : 0 < a) (hX : (10:ℝ)^6 ≤ X)
    (hu : exp (-(a*log X)/16) ≤ u) : 599 < squareArgument a X u := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hs := sqrt_pos_of_pos hXp
  have hmin : squareArgument a X (exp (-(a*log X)/16)) = exp (15*log X/32) := by
    rw [squareArgument, ← Real.exp_mul, ← exp_log hs, ← exp_add, log_sqrt hXp.le]
    congr 1
    field_simp
    ring
  exact (square_cutoff_gt_599 (log_le_log (by norm_num) hX)).trans_le
    (hmin ▸ squareArgument_monotone (X := X) ha (exp_pos _).le hu)

private theorem dusart_window_integrable {a X L U : ℝ} (ha : 0 < a)
    (ht : ∀ u ∈ Icc L U, 1 < squareArgument a X u) :
    IntegrableOn (fun u => exp (-u) * dusartMinorant (squareArgument a X u)) (Icc L U) := by
  have hc : Continuous (squareArgument a X) := continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have hl := hc.continuousOn.log (fun u hu => (lt_trans zero_lt_one (ht u hu)).ne')
  exact ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
    ((hc.continuousOn.div hl (fun u hu => (log_pos (ht u hu)).ne')).add
      (hc.continuousOn.div (hl.pow 2) (fun u hu => pow_ne_zero _ (log_pos (ht u hu)).ne')))).integrableOn_Icc

theorem dusart_square_window (hD : DusartLower599) {a X : ℝ} (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) :
    (∫ u in Icc (exp (-(a*log X)/16)) (exp (a*log X/16)), exp (-u) * dusartMinorant (squareArgument a X u)) / 2 - 1/2
      ≤ oddPrimeSquares a X / 2 := by
  let L := exp (-(a*log X)/16)
  let U := exp (a*log X/16)
  have ha0 : 0 < a := by linarith
  have ht (u : ℝ) (hu : u ∈ Icc L U) := squareArgument_lower ha0 hX hu.1
  obtain ⟨hi, hb⟩ := primeCount_square_window (U := U) (by linarith : 1 ≤ a)
    (lt_of_lt_of_le (by norm_num) hX) (exp_pos (-(a*log X)/16)).le
  have h := setIntegral_mono_on (dusart_window_integrable ha0 (fun u hu => lt_trans (by norm_num) (ht u hu))) hi
    measurableSet_Icc (fun u hu => mul_le_mul_of_nonneg_left (hD _ (ht u hu).le) (exp_pos _).le)
  linarith only [h, hb]

private theorem squareExponent_le {a : ℝ} (ha : 10 ≤ a) : 1/(2*a) ≤ 1/20 :=
  (div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 20)).mpr (by linarith)

theorem squareLogMoment_neg {a : ℝ} (ha : 10 ≤ a) :
    (∫ u : ℝ in Ioi 0, u^(1/(2*a)) * (log u * exp (-u))) < 0 := by
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hsl : s ≤ 1/20 := squareExponent_le ha
  have hp : 0 < 1+s := by linarith
  have hr : 1+s < 3/2 := by linarith only [hsl]
  have hd := Real.hasDerivAt_Gamma_of_pos hp
  have h := Real.convexOn_Gamma.le_slope_of_hasDerivAt (x := 1+s) (y := 3/2) hp (by norm_num : (0:ℝ) < 3/2) hr hd
  rw [slope_def_field] at h
  have hhalf : Gamma (3/2) < 0.9 := by
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    have hroot : sqrt π < 1.8 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.8)).mpr (by linarith only [pi_lt_d2])
    linarith only [hroot]
  have hm : 0.9715 < Gamma (1+s) := squareMean_gt_09715 ha
  have hneg := h.trans_lt (div_neg_of_neg_of_pos (by linarith only [hhalf, hm]) (sub_pos.mpr hr))
  simpa only [add_sub_cancel_left] using hneg

def squareTangent (s y u : ℝ) : ℝ := exp (-u) * u^s * (y+2 - (2+8/y)*s*log u)

private theorem full_tangent {a y : ℝ} (ha : 10 ≤ a) (hy : 0 < y) :
    IntegrableOn (squareTangent (1/(2*a)) y) (Ioi 0) ∧
      (y+2) * squareMean a ≤ ∫ u in Ioi 0, squareTangent (1/(2*a)) y u := by
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hpos : 0 < 1+s := by linarith
  have hw : IntegrableOn (fun u : ℝ => exp (-u)*u^s) (Ioi 0) := by
    simpa only [add_sub_cancel_left] using GammaIntegral_convergent hpos
  have hlog := squareLogMoment_neg ha
  have hm : IntegrableOn (fun u : ℝ => u^s * (log u * exp (-u))) (Ioi 0) :=
    Integrable.of_integral_ne_zero hlog.ne
  have heq : squareTangent s y = fun u => (y+2)*(exp (-u)*u^s) -
      ((2+8/y)*s)*(u^s*(log u*exp (-u))) := by funext u; unfold squareTangent; ring
  have hmean : (∫ u : ℝ in Ioi 0, exp (-u)*u^s) = squareMean a := by
    simpa only [squareMean, add_sub_cancel_left] using (Real.Gamma_eq_integral hpos).symm
  change IntegrableOn (squareTangent s y) (Ioi 0) ∧ _ ≤ ∫ u in Ioi 0, squareTangent s y u
  rw [heq]
  refine ⟨(hw.const_mul _).sub (hm.const_mul _), ?_⟩
  rw [integral_sub (hw.const_mul _) (hm.const_mul _), integral_const_mul, integral_const_mul, hmean]
  have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2+8/y)*s) hlog.le
  linarith only [hprod]

private theorem inverse_tangents {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    (1/b - (d-b)/b^2) + (1/b^2 - 2*(d-b)/b^3) ≤ 1/d + 1/d^2 := by
  apply add_le_add
  · field_simp
    nlinarith only [sq_nonneg (d-b)]
  · field_simp
    nlinarith only [mul_nonneg (sq_nonneg (d-b)) (show 0 ≤ 2*d+b by linarith)]

private theorem tangent_le_minorant {a X u : ℝ} (hX : 1 < X) (hu : 0 < u)
    (ht : 1 < squareArgument a X u) :
    sqrt X / (log X)^2 * squareTangent (1/(2*a)) (log X) u ≤
      exp (-u)*dusartMinorant (squareArgument a X u)/2 := by
  let s := 1/(2*a)
  let y := log X
  let t := squareArgument a X u
  have hXp : 0 < X := lt_trans zero_lt_one hX
  have hy : 0 < y := log_pos hX
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hlog : log t = y/2 + s*log u := by
    dsimp [t, squareArgument, s, y]
    rw [log_mul (sqrt_pos_of_pos hXp).ne' (rpow_pos_of_pos hu _).ne', log_sqrt hXp.le, log_rpow hu]
  have hcomp := inverse_tangents (b := y/2) (by positivity) (d := log t) (log_pos ht)
  calc
    _ = (exp (-u)*t/2) * ((1/(y/2) - (log t-y/2)/(y/2)^2) +
        (1/(y/2)^2 - 2*(log t-y/2)/(y/2)^3)) := by
      rw [hlog]
      change sqrt X / y^2 * (exp (-u) * u^s * _) = (exp (-u)*(sqrt X*u^s)/2) * _
      change sqrt X / y^2 * (exp (-u) * u^s * (y+2-(2+8/y)*s*log u)) = _
      field_simp
      ring
    _ ≤ (exp (-u)*t/2)*(1/log t + 1/(log t)^2) := mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = _ := by change _ = exp (-u)*(t/log t + t/(log t)^2)/2; ring

private theorem lower_tangent_tail {a y : ℝ} (ha : 10 ≤ a) (hy : 0 < y) :
    (∫ u in 0..exp (-(a*y)/16), squareTangent (1/(2*a)) y u) ≤
      (y+2+(2+8/y)*(y/32+1/20))*exp (-(2*a+1)*y/32) := by
  let s := 1/(2*a)
  let L := exp (-(a*y)/16)
  let k := (2+8/y)*s
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hL : 0 < L := exp_pos _
  have hL1 : L ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [mul_pos ha0 hy])
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hlogInt : IntervalIntegrable Real.log volume 0 L := intervalIntegral.intervalIntegrable_log'
  have hg : IntervalIntegrable (fun u : ℝ => y+2 - k*log u) volume 0 L :=
    intervalIntegrable_const.sub (hlogInt.const_mul k)
  have hpoint (u : ℝ) (hu : u ∈ Ioc 0 L) : squareTangent s y u ≤ L^s * (y+2-k*log u) := by
    have hlog := log_nonpos hu.1.le (hu.2.trans hL1)
    have hb := mul_nonpos_of_nonneg_of_nonpos hk hlog
    have hpow := Real.rpow_le_rpow hu.1.le hu.2 hs.le
    have he := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)) (Real.rpow_nonneg hu.1.le s)
    change (exp (-u)*u^s)*(y+2-k*log u) ≤ _
    have hw : exp (-u)*u^s ≤ u^s := by simpa only [one_mul] using he
    exact mul_le_mul_of_nonneg_right (hw.trans hpow) (by linarith only [hy, hb])
  have hdom : (∫ u in 0..L, squareTangent s y u) ≤ ∫ u in 0..L, L^s * (y+2-k*log u) := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    exact setIntegral_mono_on ((full_tangent ha hy).1.mono_set Ioc_subset_Ioi_self)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp (hg.const_mul (L^s))) measurableSet_Ioc hpoint
  have hlogL : log L = -(a*y)/16 := log_exp _
  have harg : y/32 = -(s*log L) := by rw [hlogL]; dsimp [s]; field_simp; ring
  have hfac : L^s*L = exp (-(2*a+1)*y/32) := by
    dsimp [L]
    rw [← Real.exp_mul, ← exp_add]
    congr 1
    dsimp [s]; field_simp; ring
  apply hdom.trans
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hlogInt.const_mul k),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_log_from_zero]
  simp only [sub_zero, smul_eq_mul]
  calc
    _ = (y+2+(2+8/y)*(y/32+s))*(L^s*L) := by rw [harg]; dsimp [k]; ring
    _ ≤ _ := by
      rw [hfac]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (squareExponent_le ha)) (by positivity))

open scoped Topology

private theorem upper_tangent_tail {a y : ℝ} (ha : 10 ≤ a) (hy : 0 < y) :
    (∫ u in Ioi (exp (a*y/16)), squareTangent (1/(2*a)) y u) ≤
      (y+2)*(1+exp (a*y/16))*exp (-exp (a*y/16)) := by
  let U := exp (a*y/16)
  let s := 1/(2*a)
  have ha0 : 0 < a := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := (squareExponent_le ha).trans (by norm_num)
  have hU1 : 1 ≤ U := one_le_exp_iff.mpr (by positivity)
  have hset : Ioi U ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (zero_le_one.trans hU1)
  have hw : IntegrableOn (fun u : ℝ => u*exp (-u)) (Ioi U) := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num, rpow_one, mul_comm] using
      (GammaIntegral_convergent (by norm_num : (0:ℝ) < 2)).mono_set hset
  have hderiv (u : ℝ) : HasDerivAt (fun x : ℝ => -((1+x)*exp (-x))) (u*exp (-u)) u := by
    convert (((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).mul (hasDerivAt_id u).neg.exp).neg using 1
    · funext x
      simp [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, id_eq]
    · simp [id_eq]
      ring
  have hx : Tendsto (fun u : ℝ => u*exp (-u)) atTop (𝓝 0) := by simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlim : Tendsto (fun u : ℝ => -((1+u)*exp (-u))) atTop (𝓝 0) := by
    simpa only [Pi.neg_apply, Pi.add_apply, add_mul, one_mul, add_zero, neg_zero] using (tendsto_exp_neg_atTop_nhds_zero.add hx).neg
  have heval : (∫ u : ℝ in Ioi U, u*exp (-u)) = (1+U)*exp (-U) := by
    simpa only [zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hderiv u) hw hlim
  calc
    _ ≤ ∫ u : ℝ in Ioi U, (y+2)*(u*exp (-u)) := by
      apply setIntegral_mono_on ((full_tangent ha hy).1.mono_set hset) (hw.const_mul _) measurableSet_Ioi
      intro u hu
      have h1 := hU1.trans hu.le
      have h0 := zero_le_one.trans h1
      have hl := Real.log_nonneg h1
      have hnon : 0 ≤ (2+8/y)*s*log u := by positivity
      have ht : u^s ≤ u := (Real.rpow_le_rpow_of_exponent_le h1 hs1).trans_eq (Real.rpow_one u)
      change (exp (-u)*u^s)*(y+2-(2+8/y)*s*log u) ≤ _
      calc
        _ ≤ (exp (-u)*u^s)*(y+2) := mul_le_mul_of_nonneg_left (by linarith only [hnon]) (by positivity)
        _ ≤ (exp (-u)*u)*(y+2) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (exp_pos _).le) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, heval]; ring

theorem square_tangent_window {a y : ℝ} (ha : 10 ≤ a) (hy : log ((10 : ℝ)^6) ≤ y) :
    (y+2) * squareMean a - 0.003 <
      ∫ u in Icc (exp (-(a*y)/16)) (exp (a*y/16)), squareTangent (1/(2*a)) y u := by
  let L := exp (-(a*y)/16)
  let U := exp (a*y/16)
  let f := squareTangent (1/(2*a)) y
  have ha0 : 0 < a := by linarith
  have hy0 := (log_pos (by norm_num : (1:ℝ) < 10^6)).trans_le hy
  have hLU : L ≤ U := exp_le_exp.mpr (by nlinarith only [mul_pos ha0 hy0])
  obtain ⟨hInt, hFull⟩ := full_tangent ha hy0
  have hLeft : IntegrableOn f (Ioi L) := hInt.mono_set (Ioi_subset_Ioi (exp_pos _).le)
  have hRight : IntegrableOn f (Ioi U) := hInt.mono_set (Ioi_subset_Ioi (exp_pos _).le)
  have hSplitL := intervalIntegral.integral_interval_add_Ioi hInt hLeft
  have hSplitU := intervalIntegral.integral_interval_add_Ioi hLeft hRight
  rw [intervalIntegral.integral_of_le hLU, ← integral_Icc_eq_integral_Ioc] at hSplitU
  linarith only [hFull, hSplitL, hSplitU, lower_tangent_tail ha hy0,
    upper_tangent_tail ha hy0, square_tails_lt_0003 ha hy]

theorem squareLowerAt_of_dusart (hD : DusartLower599) {a X : ℝ}
    (ha : 10 ≤ a) (hX : (10:ℝ)^6 ≤ X) : SquareLowerAt a X := by
  let y := log X
  let L := exp (-(a*y)/16)
  let U := exp (a*y/16)
  let c := sqrt X / y^2
  let f := squareTangent (1/(2*a)) y
  let g := fun u : ℝ => exp (-u) * dusartMinorant (squareArgument a X u)
  have ha0 : 0 < a := by linarith
  have hX1 : 1 < X := lt_of_lt_of_le (by norm_num) hX
  have hy : 0 < y := log_pos hX1
  have hc : 0 ≤ c := div_nonneg (sqrt_nonneg X) (sq_nonneg y)
  have hu0 {u : ℝ} (hu : u ∈ Icc L U) : 0 < u := (exp_pos _).trans_le hu.1
  have ht (u : ℝ) (hu : u ∈ Icc L U) : 1 < squareArgument a X u :=
    lt_trans (by norm_num) (squareArgument_lower ha0 hX hu.1)
  have hF : IntegrableOn f (Icc L U) := (full_tangent ha hy).1.mono_set fun _ hu => hu0 hu
  have hG : IntegrableOn g (Icc L U) := dusart_window_integrable ha0 ht
  have hCompare : (∫ u in Icc L U, c*f u) ≤ ∫ u in Icc L U, (1/2:ℝ)*g u := by
    apply setIntegral_mono_on (hF.const_mul _) (hG.const_mul _) measurableSet_Icc
    intro u hu
    change c * f u ≤ (1/2:ℝ) * g u
    rw [one_div_mul_eq_div]
    exact tangent_le_minorant hX1 (hu0 hu) (ht u hu)
  rw [integral_const_mul, integral_const_mul, one_div_mul_eq_div] at hCompare
  have hWindow := square_tangent_window ha (log_le_log (by norm_num) hX)
  change c * ((y+2)*squareMean a - 0.003) - 1/2 ≤ oddPrimeSquares a X/2
  exact (sub_le_sub_right ((mul_le_mul_of_nonneg_left hWindow.le hc).trans hCompare) _).trans
    (dusart_square_window hD ha hX)

end Fujii.EffectiveSquares

end
