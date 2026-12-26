import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic
import Conjectures.Goldbach.SurplusAffineTotientLog
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

-- Integrate the prime reciprocal window estimates by bisecting in log scale.
-- The exact marked convolution is normalized at N and at N*r.
-- Adaptation of the Goldbach Frontier reciprocal window. We use Mathlib WeakPNT directly.
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source GoldbachPrimeReciprocalWindow (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace AffinePrimeSlice

open Finset Filter MeasureTheory
open scoped Classical Topology Interval

noncomputable def primeReciprocalWindow (Y : ℕ) (α β : ℝ) : Finset ℕ :=
  (Ioc ⌊(Y:ℝ)^α⌋₊ ⌊(Y:ℝ)^β⌋₊).filter Nat.Prime

noncomputable def unitPrimeReciprocalWindow (Y : ℕ) (α β : ℝ) : Finset ℕ :=
  (primeReciprocalWindow Y α β).filter (fun p => p.Coprime Y)

theorem mem_primeReciprocalWindow {Y p : ℕ} {α β : ℝ} :
    p ∈ primeReciprocalWindow Y α β ↔ (Y:ℝ)^α < p ∧ (p:ℝ) ≤ (Y:ℝ)^β ∧ p.Prime := by
  simp only [primeReciprocalWindow,mem_filter,mem_Ioc,
    Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _),and_assoc]

theorem mem_unitPrimeReciprocalWindow {Y p : ℕ} {α β : ℝ} :
    p ∈ unitPrimeReciprocalWindow Y α β ↔
      (Y:ℝ)^α < p ∧ (p:ℝ) ≤ (Y:ℝ)^β ∧ p.Prime ∧ p.Coprime Y := by
  simp only [unitPrimeReciprocalWindow,mem_filter,mem_primeReciprocalWindow,and_assoc]

private noncomputable def primePi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private theorem pi_log_div_tendsto :
    Tendsto (fun x : ℝ => primePi x*Real.log x/x) atTop (𝓝 1) := by
  have h := Chebyshev.tendsto_theta_div_atTop.add Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx' : 0<x := by linarith
  have hl := Real.log_pos (by linarith : 1<x)
  dsimp only [Pi.add_apply,primePi]
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx]
  field_simp

private theorem pi_div_tendsto_zero : Tendsto (fun x : ℝ => primePi x/x) atTop (𝓝 0) := by
  have h := pi_log_div_tendsto.mul Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  change (primePi x*Real.log x/x)*(Real.log x)⁻¹ = _
  field_simp [(Real.log_pos hx).ne']

private def primeIndex (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem sum_primeIndex (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊,primeIndex n) = primePi x := by
  rw [primePi,← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_zero,card_filter]
  simp only [primeIndex,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

private theorem inv_sq_integrable {a b : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h := ha.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem pi_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun t => primePi t/t^2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simpa only [sum_primeIndex,div_eq_mul_inv,mul_comm] using
    (integrableOn_mul_sum_Icc (m:=0) primeIndex ha.le (inv_sq_integrable (b:=b) ha))

private theorem window_abel {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) =
      primePi b/b-primePi a/a + ∫ t in a..b, primePi t/t^2 := by
  have hd : ∀ t∈Set.Icc a b, DifferentiableAt ℝ (fun s : ℝ => s⁻¹) t :=
    fun t ht => differentiableAt_inv (ha.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact (inv_sq_integrable ha).neg
  have h := sum_mul_eq_sub_sub_integral_mul primeIndex ha.le hab hd hi
  simp_rw [sum_primeIndex,deriv_inv,neg_mul] at h
  rw [integral_neg,sub_neg_eq_add,← intervalIntegral.integral_of_le hab] at h
  rw [sum_filter]
  calc
    _ = ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (p:ℝ)⁻¹*primeIndex p := by
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [primeIndex,hp,one_div]
    _ = _ := by simpa only [div_eq_mul_inv,mul_comm] using h

private theorem kernel_integrable {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => t⁻¹/Real.log t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h := ha.trans_le ht.1
  have h₀ := zero_lt_one.trans h
  have hl := Real.log_pos h
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

private theorem comparison_integral {a b δ : ℝ} (ha : 1<a) (hab : a≤b)
    (herr : ∀ t∈Set.Icc a b, |primePi t*Real.log t/t-1|≤δ) :
    |(∫ t in a..b, primePi t/t^2) - (Real.log (Real.log b)-Real.log (Real.log a))| ≤
      δ*(Real.log (Real.log b)-Real.log (Real.log a)) := by
  have hi := pi_integrable (zero_lt_one.trans ha) hab
  have hk := kernel_integrable ha hab
  have hmain := integral_inv_div_log ha (ha.trans_le hab)
  rw [← hmain,← intervalIntegral.integral_sub hi hk]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  calc
    _ ≤ ∫ t in a..b, δ*(t⁻¹/Real.log t) := by
      apply intervalIntegral.integral_mono_on hab (hi.sub hk).abs (hk.const_mul _)
      intro t ht
      have ht₁ := ha.trans_le ht.1
      have ht₀ := zero_lt_one.trans ht₁
      have hl := Real.log_pos ht₁
      have hk₀ : 0 ≤ t⁻¹/Real.log t := by positivity
      rw [show primePi t/t^2-t⁻¹/Real.log t = (primePi t*Real.log t/t-1)*(t⁻¹/Real.log t) by field_simp,
        abs_mul,abs_of_nonneg hk₀]
      exact mul_le_mul_of_nonneg_right (herr t ht) hk₀
    _ = _ := intervalIntegral.integral_const_mul ..

private theorem integral_power_window {α β : ℝ} (hα : 0<α) (hab : α<β) :
    Tendsto (fun Y : ℕ => ∫ t in (Y:ℝ)^α..(Y:ℝ)^β, primePi t/t^2) atTop (𝓝 (Real.log (β/α))) := by
  let Q := Real.log (β/α)
  have hQ : 0<Q := Real.log_pos ((one_lt_div hα).mpr hab)
  have hpow := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(Q+1)
  have hδ : 0<δ := div_pos hε (by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp pi_log_div_tendsto δ hδ)
  filter_upwards [hpow.eventually_ge_atTop T,eventually_ge_atTop (2:ℕ)] with Y hYT hY
  have hy : 1<(Y:ℝ) := by exact_mod_cast (show 1<Y by omega)
  have hy₀ := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hpa := Real.one_lt_rpow hy hα
  have hpab := Real.rpow_le_rpow_of_exponent_le hy.le hab.le
  have hbounds (t : ℝ) (ht : t ∈ Set.Icc ((Y:ℝ)^α) ((Y:ℝ)^β)) :
      |primePi t*Real.log t/t-1| ≤ δ := by
    simpa only [Real.dist_eq] using (hT t (hYT.trans ht.1)).le
  have h := comparison_integral hpa hpab hbounds
  have hmain : Real.log (Real.log ((Y:ℝ)^β))-Real.log (Real.log ((Y:ℝ)^α)) = Q := by
    rw [Real.log_rpow hy₀,Real.log_rpow hy₀,Real.log_mul (hα.trans hab).ne' hlog.ne',
      Real.log_mul hα.ne' hlog.ne']
    dsimp only [Q]
    rw [Real.log_div (hα.trans hab).ne' hα.ne']
    ring
  rw [hmain] at h
  apply (show |(∫ t in (Y:ℝ)^α..(Y:ℝ)^β, primePi t/t^2)-Q| ≤ δ*Q from h).trans_lt
  have hscale : δ*(Q+1)=ε := div_mul_cancel₀ _ (by linarith)
  linarith only [hscale,hδ]

theorem prime_reciprocal_window_tendsto {α β : ℝ} (hα : 0<α) (hab : α<β) :
    Tendsto (fun Y : ℕ => ∑ p ∈ primeReciprocalWindow Y α β, 1/(p:ℝ))
      atTop (𝓝 (Real.log (β/α))) := by
  have ha := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hb := (tendsto_rpow_atTop (hα.trans hab)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((pi_div_tendsto_zero.comp hb).sub (pi_div_tendsto_zero.comp ha)).add (integral_power_window hα hab)
  rw [sub_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with Y hY
  have hy : 1<(Y:ℝ) := by exact_mod_cast (show 1<Y by omega)
  exact (window_abel (Real.rpow_pos_of_pos (zero_lt_one.trans hy) _)
    (Real.rpow_le_rpow_of_exponent_le hy.le hab.le)).symm

theorem prime_reciprocal_window_card_div_tendsto {α β : ℝ} (hβ : β≤1) :
    Tendsto (fun Y : ℕ => ((primeReciprocalWindow Y α β).card:ℝ)/Y) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun Y : ℕ => primePi Y/Y)
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with Y hY
    have hy : 1≤(Y:ℝ) := by exact_mod_cast hY
    have hle : (Y:ℝ)^β ≤ Y := (Real.rpow_le_rpow_of_exponent_le hy hβ).trans_eq (Real.rpow_one _)
    have hsub : primeReciprocalWindow Y α β ⊆ Nat.primesLE Y := by
      intro p hp
      obtain ⟨_,hw,hp⟩ := mem_primeReciprocalWindow.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp (hw.trans hle),hp⟩
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [primePi,Nat.floor_natCast,Nat.primesLE_card_eq_primeCounting] using
      (Nat.cast_le.mpr (card_le_card hsub) : ((primeReciprocalWindow Y α β).card:ℝ)≤_)
  · exact pi_div_tendsto_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem prime_reciprocal_window_nonunit_card_le {Y : ℕ} (hY : 1<Y) {α β : ℝ} (hα : 0<α) :
    (((primeReciprocalWindow Y α β).filter (fun p => ¬p.Coprime Y)).card:ℝ) ≤ 1/α := by
  let B := (primeReciprocalWindow Y α β).filter (fun p => ¬p.Coprime Y)
  have hy : (1:ℝ)<Y := by exact_mod_cast hY
  have hy₀ := zero_lt_one.trans hy
  have hl := Real.log_pos hy
  have hsub : B ⊆ Y.primeFactors := by
    intro p hp
    obtain ⟨hw,hc⟩ := mem_filter.mp hp
    have hprime := (mem_primeReciprocalWindow.mp hw).2.2
    exact Nat.mem_primeFactors.mpr ⟨hprime,by simpa only [hprime.coprime_iff_not_dvd,not_not] using hc,by omega⟩
  have hlog : (B.card:ℝ)*(α*Real.log Y) ≤ Real.log Y := calc
    _ = ∑ _p ∈ B, α*Real.log Y := by simp
    _ ≤ ∑ p ∈ B, Real.log p := by
      apply sum_le_sum
      intro p hp
      rw [← Real.log_rpow hy₀]
      exact Real.log_le_log (Real.rpow_pos_of_pos hy₀ _) (mem_primeReciprocalWindow.mp (mem_filter.mp hp).1).1.le
    _ ≤ ∑ p ∈ Y.primeFactors, Real.log p := sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log ((∏ p ∈ Y.primeFactors,p : ℕ):ℝ) := by
      rw [Nat.cast_prod,Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    _ ≤ _ := Real.log_le_log (Nat.cast_pos.mpr (prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)))
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) Y.prod_primeFactors_dvd))
  apply (le_div_iff₀ hα).mpr
  apply le_of_mul_le_mul_right (a:=Real.log Y) _ hl
  simpa only [mul_assoc,one_mul] using hlog

theorem prime_reciprocal_window_nonunit_mass_le {Y : ℕ} (hY : 1<Y) {α β : ℝ} (hα : 0<α) :
    let s := ∑ p ∈ primeReciprocalWindow Y α β, 1/(p:ℝ)
    let u := ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ)
    0 ≤ s - u ∧ s - u ≤ 1 / (α * (Y : ℝ)^α) := by
  intro s u
  let W := primeReciprocalWindow Y α β
  let B := W.filter (fun p => ¬p.Coprime Y)
  have hsplit := sum_filter_add_sum_filter_not (s:=W) (p:=fun p => p.Coprime Y) (f:=fun p => 1/(p:ℝ))
  change u + (∑ p ∈ B, 1/(p:ℝ)) = s at hsplit
  have difference : s-u = ∑ p ∈ B, 1/(p:ℝ) := by linarith only [hsplit]
  rw [difference]
  have hy : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hpw := Real.rpow_pos_of_pos hy α
  refine ⟨sum_nonneg (fun p _ => by positivity),?_⟩
  calc
    _ ≤ ∑ _p ∈ B, 1/(Y:ℝ)^α := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hpw (mem_primeReciprocalWindow.mp (mem_filter.mp hp).1).1.le
    _ = (B.card:ℝ)*(1/(Y:ℝ)^α) := by simp
    _ ≤ (1/α)*(1/(Y:ℝ)^α) := mul_le_mul_of_nonneg_right (prime_reciprocal_window_nonunit_card_le hY hα)
      (one_div_nonneg.mpr hpw.le)
    _ = _ := by ring

theorem unit_prime_reciprocal_window_tendsto {α β : ℝ} (hα : 0<α) (hab : α<β) :
    Tendsto (fun Y : ℕ => ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ))
      atTop (𝓝 (Real.log (β/α))) := by
  let s (Y : ℕ) := ∑ p ∈ primeReciprocalWindow Y α β, 1/(p:ℝ)
  let u (Y : ℕ) := ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ)
  have hlim : Tendsto (fun Y : ℕ => 1/(α*(Y:ℝ)^α)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop.const_mul α⁻¹
    simpa only [Pi.inv_apply,Function.comp_apply,mul_zero,one_div,mul_inv] using h
  have hdiff : Tendsto (fun Y : ℕ => s Y-u Y) atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun Y : ℕ => 1/(α*(Y:ℝ)^α)) _ _ hlim
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with Y hY using (prime_reciprocal_window_nonunit_mass_le hY hα).1
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with Y hY using (prime_reciprocal_window_nonunit_mass_le hY hα).2
  have h := (prime_reciprocal_window_tendsto hα hab).sub hdiff
  rw [sub_zero] at h
  exact h.congr (fun Y => sub_sub_cancel (s Y) (u Y))


end AffinePrimeSlice

namespace AffineMean
noncomputable section

def h (N r : ℕ) : ℝ := 1/(1-Real.log r/Real.log N)
def marks (N : ℕ) (c : ℝ) := (Finset.Icc 1 N).filter
  (fun r : ℕ => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c ∧ ¬ r ∣ N)
def C (N : ℕ) (c : ℝ) (n : ℕ) : ℝ := 1 + ∑ r ∈ n.primeFactors.filter
  (fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c), h N r
def U : ℕ → ℝ := fun _ => 1
def E (N : ℕ) (V : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (d:ℝ) ≤ V ∧ d.Coprime N),
    ((ArithmeticFunction.moebius d:ℝ) * f d * Real.log (V/(d:ℝ))) / (Nat.totient d:ℝ)

end
end AffineMean
namespace AffineMean

lemma maMarks {N : ℕ} (hN : 1 < N) {c : ℝ} (_hc : 1/3 < c) (hu : c < 1/2) :
    marks N c = AffinePrimeSlice.unitPrimeReciprocalWindow N (1/3) c := by
  ext r
  rw [marks, Finset.mem_filter, Finset.mem_Icc, AffinePrimeSlice.mem_unitPrimeReciprocalWindow]
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have he : ((N:ℝ)^(1/3:ℝ))^3 = (N:ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  constructor
  · rintro ⟨_, hp, hx, hy, hd⟩
    refine ⟨?_,hy,hp,hp.coprime_iff_not_dvd.mpr hd⟩
    by_contra! h
    have hz := pow_le_pow_left₀ (Nat.cast_nonneg r) h 3
    rw [he] at hz
    exact hx.not_ge (by exact_mod_cast hz)
  · rintro ⟨hx,hy,hp,hd⟩
    have hle := hy.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : c ≤ 1))
    rw [Real.rpow_one] at hle
    refine ⟨⟨hp.one_le, by exact_mod_cast hle⟩,hp,?_,hy,hp.coprime_iff_not_dvd.mp hd⟩
    have hz := pow_lt_pow_left₀ hx (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
    rw [he] at hz
    exact_mod_cast hz
end AffineMean

namespace AffineMean
open Filter Finset AffinePrimeSlice
open scoped Topology
noncomputable section
private def maS (N : ℕ) (a b : ℝ) : ℝ := ∑ p ∈ unitPrimeReciprocalWindow N a b, h N p / (p : ℝ)
private def maF (x : ℝ) := Real.log x - Real.log (1-x)
private theorem logBoth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
   (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  have t := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have s := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at t
  rw [Real.log_div hy.ne' hx.ne'] at s
  constructor
  · rw [sub_div,div_self hy.ne']; linarith
  · rw [sub_div,div_self hx.ne']; linarith

private theorem maComp {a b : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1/2) :
    let m := Real.log (b/a)
    (1/(1-a))*m ≤ maF b - maF a ∧ maF b - maF a ≤ (1/(1-b))*m ∧
    (1/(1-b))*m - (1/(1-a))*m ≤ 12*(b-a)^2 := by
  let m := Real.log (b/a)
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  have ha' : 0 < 1 - a := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hm : m = Real.log b - Real.log a := Real.log_div h2.ne' h1.ne'
  have h := logBoth h1 h2
  have k := logBoth hb' ha'
  have s1 : a*m ≤ b-a := by rw [mul_comm,hm];exact (le_div_iff₀ h1).mp h.2
  have s2 : b-a ≤ b*m := by rw [mul_comm,hm];exact (div_le_iff₀ h2).mp h.1
  have s3 := (div_le_iff₀ ha').mp k.1
  have s4 := (le_div_iff₀ hb').mp k.2
  change 1/(1-a)*m ≤ _ ∧ _ ≤ 1/(1-b)*m ∧ 1/(1-b)*m-1/(1-a)*m ≤ _
  unfold maF
  rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,one_mul]
  refine ⟨(div_le_iff₀ ha').mpr ?_,(le_div_iff₀ hb').mpr ?_,?_⟩
  · rw [hm] at *;linarith
  · rw [hm] at *;linarith
  · have hm0 : 0 ≤ m := by rw [hm]; exact sub_nonneg.mpr (Real.log_le_log h1 hab.le)
    have hm3 : m ≤ 3*(b-a) := by nlinarith [mul_le_mul_of_nonneg_right ha hm0]
    have hp : 1/4 ≤ (1-b)*(1-a) := by nlinarith [mul_le_mul (show 1/2 ≤ 1-b by linarith) (show 1/2 ≤ 1-a by linarith) (by norm_num : (0:ℝ) ≤ 1/2) hb'.le]
    rw [div_sub_div _ _ hb'.ne' ha'.ne',div_le_iff₀ (mul_pos hb' ha')]
    nlinarith [mul_le_mul_of_nonneg_right hm3 (show 0 ≤ b-a by linarith),
      mul_le_mul_of_nonneg_left hp (sq_nonneg (b-a))]

private theorem maSmall
    (wt : ∀ {α β : ℝ}, 0<α → α<β → Tendsto (fun Y : ℕ => ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ)) atTop (𝓝 (Real.log (β/α))))
    (ε : ℝ) (_hε : 0 < ε) (a b : ℝ) (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1/2) (hd : b-a ≤ ε/24) :
    ∀ᶠ N : ℕ in atTop, |maS N a b - (maF b - maF a)| < ε*(b-a) := by
  have hai : 0 < a := by linarith
  have h0 := wt hai hab
  obtain ⟨hs,ht,hl⟩ := maComp ha hab hb
  have hgap : 12*(b-a)^2 < ε*(b-a) := by
    nlinarith [mul_lt_mul_of_pos_right (show 12*(b-a) < ε by linarith) (sub_pos.mpr hab)]
  have sl := (h0.const_mul (1/(1-a))).eventually (Ioi_mem_nhds
    (by linarith : maF b - maF a - ε*(b-a) < (1/(1-a))*Real.log (b/a)))
  have su := (h0.const_mul (1/(1-b))).eventually (Iio_mem_nhds
    (by linarith : (1/(1-b))*Real.log (b/a) < maF b - maF a + ε*(b-a)))
  filter_upwards [sl,su,eventually_gt_atTop (1:ℕ)] with N hx hy hn
  have hh : (1:ℝ) < N := by exact_mod_cast hn
  have hl0 := Real.log_pos hh
  have ha0 : 0 < 1-b := by linarith
  have q (p : ℕ) (hp : p ∈ unitPrimeReciprocalWindow N a b) :
      1/(1-a)*(1/(p:ℝ)) ≤ h N p/(p:ℝ) ∧ h N p/(p:ℝ) ≤ 1/(1-b)*(1/(p:ℝ)) := by
    obtain ⟨h1,h2,h3,_⟩ := mem_unitPrimeReciprocalWindow.mp hp
    have t1 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < N) _) h1.le
    have tp : (0:ℝ) < p := by exact_mod_cast h3.pos
    have t2 := Real.log_le_log tp h2
    rw [Real.log_rpow (by positivity)] at t1 t2
    have ht1 := (le_div_iff₀ hl0).mpr t1
    have ht2 := (div_le_iff₀ hl0).mpr t2
    have hi : 0 < 1 - Real.log p / Real.log N := by linarith
    simp only [h,mul_one_div]
    exact ⟨div_le_div_of_nonneg_right (one_div_le_one_div_of_le hi (by linarith)) tp.le,
      div_le_div_of_nonneg_right (one_div_le_one_div_of_le ha0 (by linarith)) tp.le⟩
  change maF b - maF a - ε*(b-a) < 1/(1-a)*(∑ p ∈ unitPrimeReciprocalWindow N a b,1/(p:ℝ)) at hx
  change 1/(1-b)*(∑ p ∈ unitPrimeReciprocalWindow N a b,1/(p:ℝ)) < maF b - maF a + ε*(b-a) at hy
  rw [Finset.mul_sum] at hx hy
  have l : maF b - maF a - ε*(b-a) < maS N a b :=
    hx.trans_le (Finset.sum_le_sum fun p hp => (q p hp).1)
  have u : maS N a b < maF b - maF a + ε*(b-a) :=
    lt_of_le_of_lt (Finset.sum_le_sum fun p hp => (q p hp).2) hy
  exact abs_lt.mpr ⟨by linarith,by linarith⟩


private lemma maSplit (N : ℕ) (hN : 1 ≤ N) {a m b : ℝ} (ha : a ≤ m) (hb : m ≤ b) :
    maS N a b = maS N a m + maS N m b := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu : unitPrimeReciprocalWindow N a b =
      unitPrimeReciprocalWindow N a m ∪ unitPrimeReciprocalWindow N m b := by
    ext p
    simp only [mem_union, mem_unitPrimeReciprocalWindow]
    constructor
    · rintro ⟨hl,hr,hp,hc⟩
      rcases le_or_gt (p:ℝ) ((N:ℝ)^m) with h|h
      · exact Or.inl ⟨hl,h,hp,hc⟩
      · exact Or.inr ⟨h,hr,hp,hc⟩
    · rintro (⟨hl,hr,hp,hc⟩|⟨hl,hr,hp,hc⟩)
      · exact ⟨hl,hr.trans (Real.rpow_le_rpow_of_exponent_le h1 hb),hp,hc⟩
      · exact ⟨(Real.rpow_le_rpow_of_exponent_le h1 ha).trans_lt hl,hr,hp,hc⟩
  have hd : Disjoint (unitPrimeReciprocalWindow N a m) (unitPrimeReciprocalWindow N m b) := by
    refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
    exact (mem_unitPrimeReciprocalWindow.mp h₂).1.not_ge (mem_unitPrimeReciprocalWindow.mp h₁).2.1
  unfold maS
  rw [hu, Finset.sum_union hd]

lemma maJoin (ε : ℝ) (hε : 0 < ε)
    (small : ∀ a b : ℝ, 1/3 ≤ a → a < b → b ≤ 1/2 → b-a ≤ ε/24 →
      ∀ᶠ N : ℕ in atTop, |maS N a b - (maF b - maF a)| < ε*(b-a)) :
    ∀ a b : ℝ, 1/3 ≤ a → a < b → b ≤ 1/2 →
      ∀ᶠ N : ℕ in atTop, |maS N a b - (maF b - maF a)| < ε*(b-a) := by
  have step (n : ℕ) : ∀ a b : ℝ, 1/3 ≤ a → a < b → b ≤ 1/2 → b-a ≤ (n+1:ℝ)*ε/24 →
      ∀ᶠ N : ℕ in atTop, |maS N a b - (maF b - maF a)| < ε*(b-a) := by
    induction n with
    | zero =>
      intro a b ha hab hb hw
      exact small a b ha hab hb (by simpa using hw)
    | succ n ih =>
      intro a b ha hab hb hw
      let m := (a+b)/2
      have ham : a < m := by unfold m; linarith
      have hmb : m < b := by unfold m; linarith
      rw [Nat.cast_succ] at hw
      have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hε.le
      have h₁ := ih a m ha ham (hmb.le.trans hb) (by unfold m; linarith only [hw, hn])
      have h₂ := ih m b (ha.trans ham.le) hmb hb (by unfold m; linarith only [hw, hn])
      filter_upwards [h₁,h₂,eventually_ge_atTop 1] with N h₁' h₂' hN
      rw [maSplit N hN ham.le hmb.le]
      rcases abs_lt.mp h₁' with ⟨l₁,r₁⟩
      rcases abs_lt.mp h₂' with ⟨l₂,r₂⟩
      exact abs_lt.mpr ⟨by linarith only [l₁,l₂],by linarith only [r₁,r₂]⟩
  intro a b ha hab hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)*24/ε)
  rw [div_lt_iff₀ hε] at hn
  exact step n a b ha hab hb (by linarith)

private theorem mass0
    (wt : ∀ {α β : ℝ}, 0<α → α<β → Tendsto (fun Y : ℕ => ∑ p ∈ unitPrimeReciprocalWindow Y α β, 1/(p:ℝ)) atTop (𝓝 (Real.log (β/α))))
    {c : ℝ} (hc : 1/3 < c) (hu : c < 1/2) :
    Tendsto (fun N : ℕ => ∑ r ∈ marks N c, h N r/(r:ℝ)) atTop (𝓝 (Real.log (2*c/(1-c)))) := by
  have H : maF c - maF (1/3) = Real.log (2*c/(1-c)) := by
    have hc0 : 0 < c := by linarith
    have hc1 : 0 < 1-c := by linarith
    have ht : maF (1/3) = -Real.log 2 := by
      unfold maF
      rw [←Real.log_div (by norm_num) (by norm_num), show (1/3:ℝ)/(1-1/3) = 2⁻¹ by norm_num, Real.log_inv]
    rw [ht, Real.log_div (by positivity) hc1.ne',Real.log_mul (by norm_num) hc0.ne']
    unfold maF
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have j := maJoin ε hε (maSmall wt ε hε) (1/3) c le_rfl hc hu.le
  filter_upwards [j,eventually_gt_atTop (1:ℕ)] with N he hn
  rw [Real.dist_eq,maMarks hn hc hu,←H]
  exact he.trans (by nlinarith)
end
end AffineMean

namespace AffineMean
noncomputable section
open Finset Filter
open scoped Topology

def singular (N : ℕ) : ℝ := 2 *
  (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

private lemma coefficient {N r : ℕ} {c : ℝ} (hN : 9 ≤ N) (hr : r ∈ marks N c) :
    singular (N*r) = singular N * (((r:ℝ)-1)/((r:ℝ)-2)) := by
  obtain ⟨_,hp,hlt,_,hd⟩ := mem_filter.mp hr
  have hr2 : 2 < r := by
    by_contra! hu
    have h := Nat.pow_le_pow_left hu 3
    omega
  have hnot : r ∉ N.primeFactors.filter (2 < ·) :=
    fun he => hd (Nat.mem_primeFactors.mp (mem_filter.mp he).1).2.1
  have hf : (N*r).primeFactors.filter (2 < ·) = insert r (N.primeFactors.filter (2 < ·)) := by
    rw [Nat.primeFactors_mul (by omega) hp.ne_zero,hp.primeFactors,filter_union,
      show ({r} : Finset ℕ).filter (2 < ·) = {r} by simp [hr2],union_comm,singleton_union]
  unfold singular
  rw [hf,prod_insert hnot]
  ring

private lemma cut_at {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^(1/2-δ/2) ≤ Real.sqrt N * Real.exp (-3 * (Real.log (Real.log N))^4) := by
  have h0 := isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 1)
  have ht := h0.bound (by positivity : 0 < δ/6)
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually ht,eventually_ge_atTop 2] with N h hN
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hu : 0 < (N:ℝ) := by linarith
  have hl := Real.log_pos hn
  simp only [Real.rpow_ofNat,Real.rpow_one,Real.norm_eq_abs,abs_of_pos hl] at h
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hu,← Real.exp_add,
    Real.exp_le_exp]
  linarith only [(le_abs_self _).trans h]

private lemma mark_lower {N r : ℕ} {V c δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ N)
    (hr : (r:ℝ) ≤ (N:ℝ)^c) (hrp : 0 < r) (hc : c = 1/2-δ)
    (hv : (N:ℝ)^(1/2-δ/2) ≤ V) (hrn : r ≤ N) :
    ((N*r:ℕ):ℝ)^(δ/4) ≤ V/r := by
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hrp)]
  calc
    _ ≤ ((N:ℝ)^2)^(δ/4) * (N:ℝ)^c := by
      apply mul_le_mul _ hr (by positivity) (by positivity)
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (show N*r ≤ N^2 by rw [sq]; exact Nat.mul_le_mul_left N hrn)) (by positivity)
    _ = (N:ℝ)^(1/2-δ/2) := by
      rw [← Real.rpow_natCast_mul hn0.le,← Real.rpow_add hn0]
      congr 1
      push_cast
      linarith
    _ ≤ _ := hv

private lemma mark_nonneg {N r : ℕ} {c : ℝ} (hn : 9 ≤ N) (hc : c < 1/2)
    (hr : r ∈ marks N c) : 0 ≤ h N r/(r:ℝ) := by
  obtain ⟨_,hp,_,hr0,_⟩ := mem_filter.mp hr
  have h1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 := zero_lt_one.trans h1
  have hh := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hr0
  rw [Real.log_rpow hN0] at hh
  have hl := Real.log_pos h1
  have hu : Real.log r/Real.log N ≤ c := (div_le_iff₀ hl).mpr hh
  exact div_nonneg (div_nonneg zero_le_one (by linarith))
    (Nat.cast_nonneg r)

private lemma mark_eq {N r : ℕ} {c : ℝ} (hn : 9 ≤ N) (hr : r ∈ marks N c) (V : ℝ) :
    (h N r/((r:ℝ)-1) * E (N*r) (V/r) U) / singular N =
    h N r/(r:ℝ) * (((r:ℝ)/((r:ℝ)-2)) * (E (N*r) (V/r) U / singular (N*r))) := by
  rw [coefficient hn hr]
  obtain ⟨_,_,hlt,_,_⟩ := mem_filter.mp hr
  have ht : 2 < r := by
    by_contra! hu
    have h := Nat.pow_le_pow_left hu 3
    omega
  have ht' : (2:ℝ) < r := by exact_mod_cast ht
  have h0 : (r:ℝ) ≠ 0 := by linarith
  have h1 : (r:ℝ)-1 ≠ 0 := by linarith
  have h2 : (r:ℝ)-2 ≠ 0 := by linarith
  by_cases hs : singular N = 0
  · simp [hs]
  field_simp

private lemma assemble (s : Finset ℕ) (w g : ℕ → ℝ) (A b ρ η : ℝ)
    (hρ : 0 < ρ) (hs : ρ ≤ 1) (hc : ρ*(|b|+3) ≤ η)
    (ha : |A-1| ≤ ρ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hg : ∀ i ∈ s, |g i-1| ≤ ρ) (hm : |(∑ i ∈ s, w i)-b| ≤ ρ) :
    |(A-∑ i ∈ s, w i * g i) - (1-b)| ≤ η := by
  have hsmall : (∑ i ∈ s, w i) ≤ |b|+1 := by
    linarith only [hs,(abs_le.mp hm).2,le_abs_self b]
  have he : |∑ i ∈ s, w i * (g i - 1)| ≤ (|b|+1)*ρ := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hsmall hρ.le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul,abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hg i hi) (hw i hi)
  simp_rw [mul_sub,mul_one] at he
  rw [sum_sub_distrib] at he
  rw [abs_le] at ha he hm ⊢
  constructor <;> linarith

private lemma factor_approx (ρ a x : ℝ) (hp : 0 < ρ) (hs : ρ ≤ 1)
    (ha : 2+6/ρ < a) (hx : |x-1| ≤ ρ/3) :
    |a/(a-2)*x-1| ≤ ρ := by
  have h6 : 0 < 6/ρ := by positivity
  have h2 : 0 < a-2 := by linarith
  have he : 6 < (a-2)*ρ := (div_lt_iff₀ hp).mp (by linarith)
  have hf : 1 ≤ a/(a-2) := (one_le_div h2).mpr (by linarith)
  have hg : a/(a-2) ≤ 1+ρ/3 := (div_le_iff₀ h2).mpr (by linarith)
  have ht := abs_le.mp hx
  rw [abs_le]
  constructor
  · linarith only [hp,ht.1,mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ x)]
  · have h := mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ a/(a-2))
    have hh := mul_le_mul_of_nonneg_right (show a/(a-2) ≤ 2 by linarith)
      (by linarith : 0 ≤ ρ/3)
    linarith only [h,hh,hg]

private theorem finish
    (tot : ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ V : ℝ, (N:ℝ)^θ ≤ V → V ≤ (N:ℝ) → |E N V U / singular N - 1| ≤ η)
    (mass0 : ∀ {c : ℝ}, 1/3 < c → c < 1/2 →
      Tendsto (fun N : ℕ => ∑ r ∈ marks N c, h N r/(r:ℝ)) atTop (𝓝 (Real.log (2*c/(1-c)))))
    (extract : ∀ {N : ℕ} {V c : ℝ}, 1 ≤ N → 0 < V → V ≤ (N:ℝ) →
      E N V (C N c) = E N V U - ∑ r ∈ marks N c, h N r / ((r:ℝ)-1) * E (N*r) (V/r) U) :
    (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, Y ≤ V → V ≤ (N:ℝ)^((501:ℝ)/1000) → |E V C / σ - (1-b)| ≤ η) := by
  intro δ hd hu η hη
  let c : ℝ := 1/2-δ
  let b : ℝ := Real.log (2*c/(1-c))
  let ρ := min 1 (η/(|b|+3))
  have hp : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ : ρ ≤ 1 := min_le_left _ _
  have hη' : ρ*(|b|+3) ≤ η := (le_div_iff₀ (by positivity : 0 < |b|+3)).mp (min_le_right _ _)
  have hc : 1/3 < c := by unfold c; linarith
  have hc' : c < 1/2 := by unfold c; linarith
  obtain ⟨M,hM⟩ := tot (δ/4) (by positivity) (by linarith) (ρ/3) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (2+6/ρ)
  have hm := (Metric.tendsto_nhds.mp (mass0 hc hc')) ρ hp
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop M,eventually_ge_atTop (K^3),
    cut_at hd,hm] with N hn hNM hk hy hb
  intro hEven L c' Y b' σ μ A h' C' F q E' V hV hv
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 := zero_lt_one.trans hN1
  have hVN : V ≤ (N:ℝ) := hv.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le
      (show (501:ℝ)/1000 ≤ 1 by norm_num))
  have hlow := hy.trans hV
  have h0 : 0 < V := (Real.rpow_pos_of_pos hN0 _).trans_le hlow
  have hbase : (N:ℝ)^(δ/4) ≤ V :=
    (Real.rpow_le_rpow_of_exponent_le hN1.le
      (show δ/4 ≤ 1/2-δ/2 by linarith)).trans hlow
  let g (r : ℕ) := ((r:ℝ)/((r:ℝ)-2)) * (E (N*r) (V/r) U / singular (N*r))
  have hg (r : ℕ) (hr : r ∈ marks N c) : |g r-1| ≤ ρ := by
    obtain ⟨hmem,hpr,hbig,hsmall,_⟩ := mem_filter.mp hr
    have hrK : K < r := by
      by_contra! hle
      exact (not_le.mpr hbig) ((Nat.pow_le_pow_left hle 3).trans hk)
    have hr1 := hpr.one_lt
    have hNr : N ≤ N*r := Nat.le_mul_of_pos_right N hpr.pos
    apply factor_approx ρ _ _ hp hρ (hK.trans (by exact_mod_cast hrK))
    apply hM (N*r) (hNM.trans hNr) (hEven.mul_right _) _
    · exact mark_lower hd (by omega) hsmall hpr.pos rfl hlow (mem_Icc.mp hmem).2
    · exact (div_le_self h0.le (show (1:ℝ) ≤ r by exact_mod_cast hpr.one_le)).trans
        (hVN.trans (by exact_mod_cast hNr))
  change |E N V (C N c)/singular N - (1-b)| ≤ η
  have haux : (∑ r ∈ marks N c, h N r / ((r:ℝ)-1) * E (N*r) (V/r) U) / singular N =
      ∑ r ∈ marks N c, h N r/(r:ℝ) * g r := by
    rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [← div_eq_mul_inv]
    exact mark_eq hn hr V
  rw [extract (by omega) h0 hVN,sub_div,haux]
  exact assemble (marks N c) (fun r => h N r/(r:ℝ)) g (E N V U/singular N) b ρ η hp hρ hη'
    ((hM N hNM hEven V hbase hVN).trans (by linarith)) (fun _ hr => mark_nonneg hn hc' hr)
    hg (by rw [Real.dist_eq] at hb; exact hb.le)

end
end AffineMean



namespace AffineMean
noncomputable section
open Finset ArithmeticFunction

private def eligible (N : ℕ) (V : ℝ) := (Finset.Icc 1 N).filter
  (fun d : ℕ => (d:ℝ) ≤ V ∧ d.Coprime N)

private def term (V : ℝ) (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d:ℝ) * Real.log (V/(d:ℝ))) / (Nat.totient d:ℝ)

private theorem marked_divisors {N d : ℕ} {V c : ℝ} (hd : d ∈ eligible N V) :
    d.primeFactors.filter (fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c) =
      (marks N c).filter (fun r => r ∣ d) := by
  obtain ⟨hi,_,hc⟩ := mem_filter.mp hd
  obtain ⟨hd1,hdN⟩ := mem_Icc.mp hi
  ext r
  simp only [marks,mem_filter,mem_Icc,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp,hr,_⟩,h₁,h₂⟩
    have hn := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hr hc)
    exact ⟨⟨⟨hp.one_le,(Nat.le_of_dvd hd1 hr).trans hdN⟩,hp,h₁,h₂,hn⟩,hr⟩
  · rintro ⟨⟨_,hp,h₁,h₂,_⟩,hr⟩
    exact ⟨⟨hp,hr,Nat.ne_of_gt hd1⟩,h₁,h₂⟩

private theorem drop_mark {N r : ℕ} {V : ℝ} (hu : V ≤ (N:ℝ))
    (hp : r.Prime) (hn : ¬ r ∣ N) :
    (∑ d ∈ (eligible N V).filter (fun d => r ∣ d), term V d) =
      -(1/((r:ℝ)-1)) * E (N*r) (V/r) U := by
  let S := (eligible N V).filter (fun d => r ∣ d)
  let W := eligible (N*r) (V/r)
  let g := fun m : ℕ => r*m
  have hr : (0:ℝ)<r := by exact_mod_cast hp.pos
  have inj : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have sub : W.image g ⊆ S := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hi,hmv,hc⟩ := mem_filter.mp hm
    have h0 : 0 < m := (mem_Icc.mp hi).1
    have hV : ((g m:ℕ):ℝ) ≤ V := by
      rw [le_div_iff₀ hr,mul_comm] at hmv
      simpa [g] using hmv
    have hN : g m ≤ N := by exact_mod_cast hV.trans hu
    have hcop := (Nat.coprime_mul_iff_left).mpr
      ⟨hp.coprime_iff_not_dvd.mpr hn,(Nat.coprime_mul_iff_right.mp hc).1⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos h0,hN⟩,hV,hcop⟩,
      dvd_mul_right _ _⟩
  have hz (d : ℕ) (hd : d ∈ S) (hne : d ∉ W.image g) : term V d = 0 := by
    obtain ⟨hd,⟨m,rfl⟩⟩ := mem_filter.mp hd
    obtain ⟨hi,hmv,hc⟩ := mem_filter.mp hd
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
    have hdiv : r ∣ m := by
      by_contra h
      apply hne
      refine mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩,rfl⟩
      · exact Nat.pos_of_mul_pos_left hlo
      · exact ((Nat.le_mul_of_pos_left m hp.pos).trans hhi).trans (Nat.le_mul_of_pos_right N hp.pos)
      · rw [le_div_iff₀ hr,mul_comm]
        simpa using hmv
      · exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp hc).2,
          (hp.coprime_iff_not_dvd.mpr h).symm⟩
    have hsf : ¬ Squarefree (r*m) :=
      fun h => Nat.squarefree_iff_prime_squarefree.mp h r hp (Nat.mul_dvd_mul_left r hdiv)
    simp [term,moebius_eq_zero_of_not_squarefree hsf]
  rw [← sum_subset sub hz, sum_image inj.injOn, E, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hcop := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hm).2.2).2.symm
  unfold g term U
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop,moebius_apply_prime hp,
    neg_one_mul,Int.cast_neg,Nat.totient_mul hcop,Nat.totient_prime hp,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,div_mul_eq_div_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem extract {N : ℕ} {V c : ℝ} (_hN : 1 ≤ N) (_hv : 0 < V) (hu : V ≤ (N:ℝ)) :
    E N V (C N c) = E N V U - ∑ r ∈ marks N c, h N r / ((r:ℝ)-1) * E (N*r) (V/r) U := by
  have eq (d : ℕ) (hd : d ∈ eligible N V) :
      (moebius d:ℝ) * C N c d * Real.log (V/(d:ℝ)) / (Nat.totient d:ℝ) =
        (moebius d:ℝ) * U d * Real.log (V/(d:ℝ)) / (Nat.totient d:ℝ) +
          ∑ r ∈ marks N c, if r ∣ d then h N r * term V d else 0 := by
    unfold C U
    rw [marked_divisors hd,←sum_filter,←sum_mul]
    unfold term
    ring
  change (∑ d ∈ eligible N V, (moebius d:ℝ) * C N c d * Real.log (V/(d:ℝ)) / (Nat.totient d:ℝ)) = _
  rw [sum_congr rfl eq]
  rw [sum_add_distrib, sum_comm (t:=marks N c), sub_eq_add_neg, ←sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun r hr => ?_)
  obtain ⟨_,hp,_,_,hn⟩ := mem_filter.mp hr
  rw [← sum_filter, ← mul_sum, drop_mark hu hp hn]
  ring
end
end AffineMean

-- The uniform estimate is the verified SurplusAffineTotientLog theorem.
theorem Conjectures.Goldbach.SurplusAffineMarkedMean : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let b := Real.log (2*c/(1-c))
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let F : ℝ → Finset ℕ := fun V => (Finset.Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ V ∧ d.Coprime N
    let q : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f d => μ d * f d * Real.log (V/(d:ℝ))
    let E : ℝ → (ℕ → ℝ) → ℝ := fun V f => ∑ d ∈ F V, q V f d / (Nat.totient d:ℝ)
    ∀ V : ℝ, Y ≤ V → V ≤ (N:ℝ)^((501:ℝ)/1000) → |E V C / σ - (1-b)| ≤ η) := by
  exact AffineMean.finish Conjectures.Goldbach.SurplusAffineTotientLog (AffineMean.mass0 AffinePrimeSlice.unit_prime_reciprocal_window_tendsto) AffineMean.extract
