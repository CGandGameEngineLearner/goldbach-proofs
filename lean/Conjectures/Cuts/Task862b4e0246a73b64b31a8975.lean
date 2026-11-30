import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task1a1dc8743c14ad49a610b0f7
import Conjectures.Cuts.Cut2118bc34506878d05e78e0cd

-- Lower bound for the reciprocal-prime sum on exp 100 < x, assembled from the
-- accepted cut Cut2118bc34506878d05e78e0cd: the tail child (log x >= 3000) is the
-- accepted module Conjectures.Cuts.Task1a1dc8743c14ad49a610b0f7; the band child
-- (log x <= 3000) is proved here by the Abel bridge of MertensAbelBridge with the
-- RH-conditional Schoenfeld bound for Chebyshev.theta, anchored at exp 6000 where
-- the accepted tail module applies.  The error of the bridge is far below the
-- 2964e-9 budget (below 1e-13 over the whole band).
-- Adapted from the proof of L-goldbach-cut-6e4dfbb5f5cfbf680e9716bf.

namespace Conjectures.Cuts.Task862b4e0246a73b64b31a8975_aux

open Finset Real MeasureTheory Set
open scoped Interval

noncomputable section

def strictSum (x : ℝ) : ℝ := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/(p:ℝ)
def primeSum (x : ℝ) : ℝ := ∑ p ∈ (Ioc 0 ⌊x⌋₊ : Finset ℕ).filter Nat.Prime, (1:ℝ)/(p:ℝ)
def env (t : ℝ) : ℝ := Real.sqrt t * (Real.log t)^2

theorem rhHalfPlane : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp
    rw [hre] at hs
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := riemannHypothesis s hz htriv hs1
  linarith

theorem strict_endpoints (x : ℝ) (hx : 0<x) :
    strictSum x ≤ primeSum x ∧ primeSum x ≤ strictSum x+1/x := by
  classical
  let A : Finset ℕ := (range ⌈x⌉₊).filter Nat.Prime
  let B : Finset ℕ := (Ioc 0 ⌊x⌋₊ : Finset ℕ).filter Nat.Prime
  have hAB : A⊆B := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    have hpx : (p:ℝ)<x := Nat.lt_ceil.mp (mem_range.mp h)
    exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh.pos,(Nat.le_floor_iff hx.le).mpr hpx.le⟩,hh⟩
  have hr (p : ℕ) (hp : p∈B \ A) : (p:ℝ)=x := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI,hh⟩ := mem_filter.mp hb
    refine le_antisymm ((Nat.le_floor_iff hx.le).mp (Finset.mem_Ioc.mp hI).2) ?_
    by_contra! hl
    exact ha (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hh⟩)
  have hc : (B \ A).card≤1 := by
    rw [card_le_one]
    intro p hp q hq
    exact_mod_cast (hr p hp).trans (hr q hq).symm
  have hsum := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) hAB
  have hnon : 0≤∑ p ∈ B \ A, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
  have hmax : (∑ p ∈ B \ A, 1/(p:ℝ)) ≤ 1/x := by
    rw [sum_congr rfl (fun (p : ℕ) hp => show 1/(p:ℝ)=1/x by rw [hr p hp]),sum_const,nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show ((B \ A).card:ℝ)≤1 by exact_mod_cast hc) (by positivity : 0≤1/x)
  change (∑ p∈A, 1/(p:ℝ)) ≤ (∑ p∈B, 1/(p:ℝ)) ∧
    (∑ p∈B, 1/(p:ℝ)) ≤ (∑ p∈A, 1/(p:ℝ))+1/x
  constructor <;> linarith only [hsum,hnon,hmax]

theorem primeSum_diff {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ).filter Nat.Prime, (1:ℝ)/(p:ℝ)) = primeSum b - primeSum a := by
  unfold primeSum
  have eq : (Ioc 0 ⌊b⌋₊ : Finset ℕ).filter Nat.Prime =
      (Ioc 0 ⌊a⌋₊ : Finset ℕ).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ).filter Nat.Prime := by
    rw [←filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hdis : Disjoint ((Ioc 0 ⌊a⌋₊ : Finset ℕ).filter Nat.Prime)
      ((Ioc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ).filter Nat.Prime) :=
    (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊ : Finset ℕ))
      (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ))
  rw [eq,sum_union hdis];ring

theorem psi_bound (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (x : ℝ) (hx : (73.2:ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) := by
  have h := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx
  rwa [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev] at h

theorem theta_bound (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (t : ℝ) (ht : (73.2:ℝ) ≤ t) :
    |Chebyshev.theta t - t| ≤
      Real.sqrt t * (Real.log t)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
        2 * Real.sqrt t * Real.log t := by
  have h2 : (2:ℝ) ≤ t := by linarith
  have hψ := psi_bound hRH t ht
  have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound h2)
  have h := abs_sub_le (Chebyshev.theta t) (Chebyshev.psi t) t
  rw [abs_of_nonpos (by linarith [hdiff.1] : Chebyshev.theta t - Chebyshev.psi t ≤ 0)] at h
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hrpow : t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hstep : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 2 * Real.sqrt t * Real.log t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by norm_num)) hlog
  calc |Chebyshev.theta t - t|
      ≤ (Chebyshev.psi t - Chebyshev.theta t) + |Chebyshev.psi t - t| := by linarith only [h]
    _ ≤ (Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t) +
          Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := add_le_add hdiff.2 hψ
    _ ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
          2 * Real.sqrt t * Real.log t := by linarith only [hstep]

theorem log_budget {L : ℝ} (hL : 100 ≤ L) :
    L ^ 2 / (8 * Real.pi) + Real.log 4 + 2 * L ≤ L ^ 2 := by
  have hpi : (8:ℝ) * Real.pi ≥ 24 := by linarith [Real.pi_gt_three]
  have h1 : L ^ 2 / (8 * Real.pi) ≤ L ^ 2 / 24 :=
    div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num : (0:ℝ) < 24) hpi
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have h2 : L ^ 2 ≥ 100 * L := by nlinarith
  nlinarith

theorem env_theta (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (h100 : 100 ≤ Real.log t) :
    |Chebyshev.theta t - t| ≤ env t := by
  have hexp : Real.exp 100 ≤ t := (Real.le_log_iff_exp_le ht0).mp h100
  have ht : (73.2:ℝ) ≤ t := by linarith [Real.add_one_le_exp (100:ℝ)]
  have h := theta_bound hRH t ht
  have hb := log_budget h100
  have hring : Real.sqrt t * ((Real.log t)^2 / (8 * Real.pi) + Real.log 4 + 2 * Real.log t) =
      Real.sqrt t * (Real.log t)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
        2 * Real.sqrt t * Real.log t := by ring
  calc |Chebyshev.theta t - t|
      ≤ Real.sqrt t * (Real.log t)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
          2 * Real.sqrt t * Real.log t := h
    _ = Real.sqrt t * ((Real.log t)^2 / (8 * Real.pi) + Real.log 4 + 2 * Real.log t) := hring.symm
    _ ≤ Real.sqrt t * (Real.log t)^2 := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg t)
    _ = env t := rfl

theorem env_continuous {a b : ℝ} (ha : 0 < a) : ContinuousOn env (Set.Icc a b) := by
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
  exact (Real.continuous_sqrt.continuousAt.mul
    ((Real.continuousAt_log ht0.ne').pow 2)).continuousWithinAt

theorem env_div {t L : ℝ} (ht : 0 < t) (hL : Real.log t = L) (hL0 : 0 < L) :
    env t / (t * Real.log t) = L / Real.sqrt t := by
  unfold env
  rw [hL]
  have hs : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hts : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  field_simp [hs, ht.ne', hL0.ne']
  nlinarith [hts]

theorem integral_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t:ℝ)⁻¹) = Real.log b - Real.log a := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log ((t:ℝ)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha ht.1))
  have hint : IntervalIntegrable (fun t : ℝ => (t:ℝ)⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_inv₀.mono (fun s hs => ne_of_gt (lt_of_lt_of_le ha hs.1)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

theorem integral_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h21 : (10:ℝ)^21 ≤ Real.sqrt a)
    (hlog : ∀ t ∈ Set.Icc a b, Real.log t + 1 ≤ 6001)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < Real.log t) :
    (∫ t in a..b, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2)) ≤
      6001 / (10:ℝ)^21 * (Real.log b - Real.log a) := by
  have hpt : ∀ t ∈ Set.Icc a b, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2) =
      (Real.log t + 1) / (t * Real.sqrt t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hlt : Real.log t ≠ 0 := (hpos t ht).ne'
    have hs : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht0
    have hts : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hden : t^2 * (Real.log t)^2 = (Real.sqrt t * (Real.log t)^2) * (t * Real.sqrt t) := by
      linear_combination -(t * (Real.log t)^2) * hts
    unfold env
    rw [hden, mul_div_mul_left _ _ (mul_ne_zero hs (pow_ne_zero 2 hlt))]
  have hpt2 : ∀ t ∈ Set.Icc a b, (Real.log t + 1) / (t * Real.sqrt t) ≤ 6001 / (10:ℝ)^21 * t⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hsq : (10:ℝ)^21 ≤ Real.sqrt t := h21.trans (Real.sqrt_le_sqrt ht.1)
    have hden : t * (10:ℝ)^21 ≤ t * Real.sqrt t := mul_le_mul_of_nonneg_left hsq ht0.le
    have hstep : (Real.log t + 1) / (t * Real.sqrt t) ≤ 6001 / (t * (10:ℝ)^21) :=
      div_le_div₀ (by norm_num) (hlog t ht) (by positivity) hden
    have heq : (6001:ℝ) / (t * 10^21) = 6001 / 10^21 * t⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    exact hstep.trans_eq heq
  have hcongr : (∫ t in a..b, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2)) =
      ∫ t in a..b, (Real.log t + 1) / (t * Real.sqrt t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hpt t ht
  rw [hcongr]
  calc (∫ t in a..b, (Real.log t + 1) / (t * Real.sqrt t))
      ≤ ∫ t in a..b, 6001 / (10:ℝ)^21 * t⁻¹ := by
        apply intervalIntegral.integral_mono_on hab
        · apply ContinuousOn.intervalIntegrable_of_Icc hab
          intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
          exact (((Real.continuousAt_log ht0.ne').add continuousAt_const).div
            (continuousAt_id.mul Real.continuous_sqrt.continuousAt)
            (mul_ne_zero ht0.ne' (Real.sqrt_ne_zero'.mpr ht0))).continuousWithinAt
        · apply ContinuousOn.intervalIntegrable_of_Icc hab
          exact (continuousOn_inv₀.mono
            (fun s (hs : s ∈ Set.Icc a b) => ne_of_gt (lt_of_lt_of_le ha hs.1))).const_mul
              (6001 / (10:ℝ)^21)
        · intro t ht
          exact hpt2 t ht
    _ = 6001 / (10:ℝ)^21 * (Real.log b - Real.log a) := by
        rw [intervalIntegral.integral_const_mul, integral_inv ha hab]

theorem bridge_rh (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {a b : ℝ} (ha : Real.exp 100 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ).filter Nat.Prime, (1:ℝ)/(p:ℝ)) -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      env b / (b * Real.log b) + env a / (a * Real.log a) +
        ∫ t in a..b, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2) := by
  have ha0 : 0 < a := (Real.exp_pos 100).trans_le ha
  have h2 : (2:ℝ) ≤ a := by linarith [Real.add_one_le_exp (100:ℝ)]
  have hcont : ContinuousOn env (Set.Icc a b) := env_continuous ha0
  have hbd : ∀ t ∈ Set.Icc a b,
      |(∑ p ∈ (Icc 1 ⌊t⌋₊ : Finset ℕ).filter Nat.Prime, Real.log (p:ℝ)) - t| ≤ env t := by
    intro t ht
    rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev]
    refine env_theta hRH (lt_of_lt_of_le ha0 ht.1) ?_
    have h1 : 100 ≤ Real.log a := (Real.le_log_iff_exp_le ha0).mpr ha
    exact h1.trans (Real.log_le_log ha0 ht.1)
  exact Conjectures.Goldbach.MertensAbelBridge a b env h2 hab hcont hbd

theorem exp100_ge : (10:ℝ)^43 ≤ Real.exp 100 := by
  have h1 : Real.exp 100 = (Real.exp 1)^100 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h27 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [h1]
  calc (10:ℝ)^43 = (10:ℝ)^3 * (10:ℝ)^40 := by ring
    _ ≤ (2:ℝ)^10 * (10:ℝ)^40 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((2:ℝ) * 10^4)^10 := by ring
    _ ≤ ((2.7:ℝ)^10)^10 := by exact pow_le_pow_left₀ (by positivity) (by norm_num) 10
    _ = (2.7:ℝ)^100 := by ring
    _ ≤ (Real.exp 1)^100 := by exact pow_le_pow_left₀ (by norm_num) h27 100

theorem budget_ok {L x : ℝ} (hx : (10:ℝ)^43 ≤ x) (h100 : 100 ≤ L) (hL : L ≤ 3000) :
    2964e-9/6000 + 1/x + 1/10^13 ≤ 2964e-9/L := by
  have h1 : 1/x ≤ 1/10^43 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have h2 : (2964e-9:ℝ)/6000 + 1/10^43 + 1/10^13 ≤ 2964e-9/3000 := by
    have h : (2964e-9:ℝ) = 2964/10^9 := by norm_num
    rw [h]
    norm_num
  have h3 : 2964e-9/3000 ≤ 2964e-9/L := div_le_div_of_nonneg_left (by norm_num) (by linarith) hL
  linarith

theorem main_bound :
    ∀ (x : ℝ), Real.exp (100 : ℝ) < x → Real.log x ≤ (3000 : ℝ) →
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant + ∑' (p : Nat.Primes),
          (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ x5 ∈ Finset.range ⌈x⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) := by
  intro x hx hlog
  set M0 : ℝ := Real.eulerMascheroniConstant + ∑' (p : Nat.Primes),
      (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑p : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑p : ℕ) : ℝ))
  have hxpos : 0 < x := (Real.exp_pos 100).trans hx
  have h100 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx.le
  have hx43 : (10:ℝ)^43 ≤ x := exp100_ge.trans hx.le
  have hb43 : (10:ℝ)^43 ≤ Real.exp 6000 := exp100_ge.trans (Real.exp_le_exp.mpr (by norm_num))
  have hxb : x ≤ Real.exp 6000 :=
    (Real.log_le_iff_le_exp hxpos).mp (le_trans hlog (by norm_num))
  have h42 : (10:ℝ)^42 ≤ x := le_trans (by norm_num) hx43
  have h21x : (10:ℝ)^21 ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt h42
    have hh : (10:ℝ)^42 = ((10:ℝ)^21)^2 := by ring
    rw [hh, Real.sqrt_sq (by positivity)] at h
    exact h
  have h42b : (10:ℝ)^42 ≤ Real.exp 6000 := le_trans (by norm_num) hb43
  have h21b : (10:ℝ)^21 ≤ Real.sqrt (Real.exp 6000) := by
    have h := Real.sqrt_le_sqrt h42b
    have hh : (10:ℝ)^42 = ((10:ℝ)^21)^2 := by ring
    rw [hh, Real.sqrt_sq (by positivity)] at h
    exact h
  have hδ : env (Real.exp 6000) / (Real.exp 6000 * Real.log (Real.exp 6000)) + env x / (x * Real.log x) +
      (∫ t in x..Real.exp 6000, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2)) ≤ 1/10^13 := by
    have hT1 : env (Real.exp 6000) / (Real.exp 6000 * Real.log (Real.exp 6000)) =
        6000 / Real.sqrt (Real.exp 6000) :=
      env_div (Real.exp_pos 6000) (Real.log_exp 6000) (by norm_num)
    have hT2 : env x / (x * Real.log x) = Real.log x / Real.sqrt x :=
      env_div hxpos rfl (by linarith)
    have hT3 : (∫ t in x..Real.exp 6000, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2)) ≤
        6001 / (10:ℝ)^21 * (Real.log (Real.exp 6000) - Real.log x) := by
      apply integral_bound hxpos hxb h21x
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hxpos ht.1
        have hlt : Real.log t ≤ 6000 := (Real.log_le_iff_le_exp ht0).mpr ht.2
        linarith
      · intro t ht
        have hlt : 100 ≤ Real.log t := h100.trans (Real.log_le_log hxpos ht.1)
        linarith
    have hB1 : 6000 / Real.sqrt (Real.exp 6000) ≤ 6000 / (10:ℝ)^21 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h21b
    have hB2 : Real.log x / Real.sqrt x ≤ 3000 / (10:ℝ)^21 := by
      have h1 : Real.log x / Real.sqrt x ≤ 3000 / Real.sqrt x :=
        div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg x)
      have h2 : 3000 / Real.sqrt x ≤ 3000 / (10:ℝ)^21 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h21x
      exact h1.trans h2
    have hB3 : 6001 / (10:ℝ)^21 * (Real.log (Real.exp 6000) - Real.log x) ≤
        6001 / (10:ℝ)^21 * 6000 := by
      have he : Real.log (Real.exp 6000) = 6000 := Real.log_exp 6000
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hnum : (6000:ℝ) / 10^21 + 3000 / 10^21 + 6001 / 10^21 * 6000 ≤ 1/10^13 := by norm_num
    linarith only [hT1, hT2, hT3, hB1, hB2, hB3, hnum]
  have hbr := bridge_rh rhHalfPlane hx.le hxb
  have hS : (∑ p ∈ (Ioc ⌊x⌋₊ ⌊Real.exp 6000⌋₊ : Finset ℕ).filter Nat.Prime, (1:ℝ)/(p:ℝ)) ≤
      Real.log (Real.log (Real.exp 6000)) - Real.log (Real.log x) +
        (env (Real.exp 6000) / (Real.exp 6000 * Real.log (Real.exp 6000)) + env x / (x * Real.log x) +
          ∫ t in x..Real.exp 6000, env t * (Real.log t + 1) / (t^2 * (Real.log t)^2)) := by
    linarith [(abs_le.mp hbr).2]
  have hdiff := primeSum_diff hxb
  have hps : strictSum (Real.exp 6000) ≤ primeSum (Real.exp 6000) :=
    (strict_endpoints _ (Real.exp_pos 6000)).1
  have hsx : primeSum x - 1/x ≤ strictSum x := by linarith [(strict_endpoints x hxpos).2]
  have hbase : Real.log 6000 + M0 - 2964e-9/6000 ≤ strictSum (Real.exp 6000) := by
    have h := Conjectures.Cuts.Task1a1dc8743c14ad49a610b0f7 (Real.exp 6000)
      (Real.exp_lt_exp.mpr (by norm_num))
      (by rw [Real.log_exp]; norm_num)
    rw [Real.log_exp] at h
    exact h
  have hlogb : Real.log (Real.log (Real.exp 6000)) = Real.log 6000 := by rw [Real.log_exp]
  have hfin : Real.log (Real.log x) + M0 - 2964e-9/6000 - 1/x - 1/10^13 ≤ strictSum x := by
    linarith only [hS, hdiff, hps, hbase, hsx, hδ, hlogb]
  have hbud := budget_ok hx43 h100 hlog
  have hsum : strictSum x = ∑ x5 ∈ Finset.range ⌈x⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) := rfl
  linarith only [hfin, hbud, hsum]

end
end Conjectures.Cuts.Task862b4e0246a73b64b31a8975_aux

theorem Conjectures.Cuts.Task862b4e0246a73b64b31a8975 :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) := by
  refine Conjectures.Cuts.Cut2118bc34506878d05e78e0cd ?_ ?_
  · dsimp only
    exact fun x hx hlog =>
      Conjectures.Cuts.Task862b4e0246a73b64b31a8975_aux.main_bound x hx hlog
  · dsimp only
    exact fun x hx hlog => Conjectures.Cuts.Task1a1dc8743c14ad49a610b0f7 x hx hlog
