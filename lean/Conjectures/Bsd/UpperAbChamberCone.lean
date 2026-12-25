import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1

/-!
Port of openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/RankCircuits/Assembly/Cone.lean, onto the merged Assembly.Param.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAbChamberConeAux

open Filter Real
open scoped Topology
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Assembly
open OAI.NumberTheory.RankCircuits.Assembly.Param

def view (q : Param) (a : ℝ) : SPD (Fin 2) := (q.shear (-a)).row.pull SPD.swapXY

def align (q : Param) (a : ℝ) : Param :=
  ⟨(view q a).logV, (view q a).logH, a, q.c⟩

theorem step_add (r : ℝ) (p : Param) (s t : ℝ) :
    step r (step r p s) t = step r p (s + t) := by
  obtain ⟨h, v, θ, c⟩ := p
  simp only [step]
  congr 1 <;> ring

theorem L_step (r : ℝ) (p : Param) (t : ℝ) :
    L r (step r p t) = L r p * exp (b r * t) := by
  simp only [L, step, b]
  rw [mul_assoc (r * p.θ ^ 2), ← exp_add]
  congr 2
  ring

def coeff (q : Param) (t : ℝ) : ℝ :=
  (exp q.h * exp q.v) / (exp q.h * t ^ 2 + exp q.v * (q.θ * t - 1) ^ 2)

theorem den_pos (a c θ t : ℝ) : 0 < exp a * t ^ 2 + exp c * (θ * t - 1) ^ 2 := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    have := exp_pos c
    simpa using this
  · have h1 : 0 < t ^ 2 := by positivity
    have h2 := mul_pos (exp_pos a) h1
    have h3 := mul_nonneg (exp_pos c).le (sq_nonneg (θ * t - 1))
    linarith

theorem coeff_continuous (q : Param) : Continuous (coeff q) := by
  have hc : Continuous fun t : ℝ => exp q.h * t ^ 2 + exp q.v * (q.θ * t - 1) ^ 2 := by
    fun_prop
  exact continuous_const.div hc (fun t => (den_pos q.h q.v q.θ t).ne')

theorem coeff_max (q : Param) :
    ∃ t, coeff q t = q.row.mat 0 0 := by
  use exp q.v * q.θ / (exp q.h + exp q.v * q.θ ^ 2)
  have hd (t : ℝ) : exp q.h * t ^ 2 + exp q.v * (q.θ * t - 1) ^ 2 ≠ 0 :=
    (den_pos q.h q.v q.θ t).ne'
  have hp : 0 < exp q.h + exp q.v * q.θ ^ 2 := by positivity
  rw [coeff, Param.row, SPD.mat_hv, div_eq_iff (hd _)]
  change _ = (exp q.h + exp q.v * q.θ ^ 2) * _
  field_simp
  ring

theorem L_align (r : ℝ) (q : Param) {t : ℝ} (ht : t ≠ 0) :
    L r (align q t⁻¹) = r * exp q.c * coeff q t := by
  have h : t⁻¹ ^ 2 * exp (view q t⁻¹).logH = coeff q t := by
    rw [view, SPD.logH, exp_sub, SPD.logdet_swap, SPD.exp_logV, SPD.mat_swap]
    simp [Param.row, Param.shear, SPD.logdet_hv, SPD.mat_hv, exp_add, coeff]
    field_simp
    ring
  rw [← h, L, exp_add]
  simp only [align]
  ring

theorem exists_align {r : ℝ} (q : Param) {H w : ℝ} (hh : H < J r q * w) :
    ∃ a ≠ 0, H < L r (align q a) * w := by
  obtain ⟨s, hs⟩ := coeff_max q
  have hf : Continuous fun t => r * exp q.c * coeff q t * w :=
    (continuous_const.mul (coeff_continuous q)).mul continuous_const
  have hn : ∀ᶠ t in 𝓝 s, H < r * exp q.c * coeff q t * w :=
    (hf.tendsto s).eventually (lt_mem_nhds (by rw [hs]; exact hh))
  have ht : ∀ᶠ t in 𝓝[≠] s, t ≠ 0 := by
    by_cases h : s = 0
    · rw [h]; exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hz, hb⟩ := (ht.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, inv_ne_zero hz, by rw [L_align _ _ hz]; exact hb⟩

theorem dsq_align {r : ℝ} (hr : 0 < r) (q : Param) (a : ℝ) :
    ∃ C : ℝ, ∀ u ≥ (0:ℝ), dsq r q (step r (align q a) u) ≤ b r * u ^ 2 + C := by
  set s := view q a with hsdef
  refine ⟨2 * (exp (s.logV - s.logH) * s.theta ^ 2), fun u hu => ?_⟩
  have e : exp ((s.logV - s.logH + s.logV - (s.logH + u)) / 2) ≤ exp (s.logV - s.logH) :=
    exp_le_exp.mpr (by linarith)
  have h := SPD.dsq_hv_le s.logH s.logV (s.logH + u) s.logV s.theta 0
  rw [s.hv_coords] at h
  rw [← dsq_shear _ _ _ (-a), dsq, ← SPD.dsq_pull _ _ SPD.swapXY]
  have k : ((step r (align q a) u).shear (-a)).row.pull SPD.swapXY =
      SPD.hv (s.logH + u) s.logV 0 := by
    simp [step, align, Param.shear, Param.row, SPD.swap_hv_zero] <;> rfl
  rw [k]
  change s.dsq _ + r / 2 * (q.c + 2 * u / r - q.c) ^ 2 ≤ _
  have h2 : r / 2 * (q.c + 2 * u / r - q.c) ^ 2 = 2 / r * u ^ 2 := by
    field_simp
    ring
  have h3 : exp ((s.logV - s.logH + s.logV - (s.logH + u)) / 2) * (0 - s.theta) ^ 2 ≤
      exp (s.logV - s.logH) * s.theta ^ 2 := by
    rw [show (0 - s.theta) ^ 2 = s.theta ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
  have h4 : (s.logH + u - s.logH) ^ 2 + (s.logV - s.logV) ^ 2 = u ^ 2 := by ring
  rw [h2, show b r * u ^ 2 = u ^ 2 + 2 / r * u ^ 2 by simp only [b]; ring]
  linarith

theorem aux_ineq (r m w B s D : ℝ) (hm : 0 < m) (hw : r = m * w) (hs : s ^ 2 = B) :
    r + m / 2 * (B * (w) ^ 2) ≤ r * ((B * w + -s * D) + 1) + m / 2 * D ^ 2 := by
  subst hw
  subst hs
  nlinarith [mul_nonneg hm.le (sq_nonneg (s * w - D))]

theorem shoot {r : ℝ} (hr : 0 < r) (q : Param) {H D : ℝ} (hD : 0 ≤ D)
    (hh : H < J r q * exp (-√(b r) * D)) :
    ∃ p : Param, p.θ ≠ 0 ∧ H < L r p ∧
      ∃ t : ℝ, 0 < t ∧ D + ρ r q (step r p t) < √(b r) * t := by
  have hb := b_pos hr
  have hsp : 0 < √(b r) := sqrt_pos.mpr hb
  have hsq : √(b r) ^ 2 = b r := sq_sqrt hb.le
  have he : ∀ᶠ s in 𝓝[>] (D / √(b r)), H < J r q * exp (b r * -s) := by
    have c : Continuous fun s => J r q * exp (b r * -s) := by fun_prop
    apply (c.continuousWithinAt).eventually
    refine lt_mem_nhds ?_
    dsimp
    have key : ∀ y : ℝ, 0 < y → y ^ 2 * -(D / y) = -y * D := by
      intro y hy
      field_simp
    have := key (√(b r)) hsp
    rw [hsq] at this
    rwa [this]
  obtain ⟨s, hs, hh⟩ := (eventually_mem_nhdsWithin.and he).exists
  change D / √(b r) < s at hs
  have hDs : D < s * √(b r) := (div_lt_iff₀ hsp).mp hs
  have hD0 : 0 ≤ D / √(b r) := div_nonneg hD hsp.le
  obtain ⟨a, ha, hp⟩ := exists_align q hh
  refine ⟨step r (align q a) (-s), ha, by rwa [L_step], ?_⟩
  obtain ⟨C, hC⟩ := dsq_align hr q a
  have hK : 0 < 2 * √(b r) * (√(b r) * s - D) := by
    apply mul_pos (by positivity)
    linarith
  obtain ⟨u, hu, hlarge⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and
      ((tendsto_id.atTop_mul_const hK).eventually (eventually_gt_atTop C))).exists
  change C < u * _ at hlarge
  refine ⟨s + u, by linarith, ?_⟩
  rw [step_add, show -s + (s + u) = u by ring]
  suffices hsuf : ρ r q (step r (align q a) u) < √(b r) * u + (√(b r) * s - D) by
    nlinarith
  have hu' : 0 ≤ √(b r) * u := mul_nonneg hsp.le hu
  apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
  rw [sq_ρ hr]
  apply lt_of_le_of_lt (hC u hu)
  have e2 : (√(b r) * u + (√(b r) * s - D)) ^ 2 =
      b r * u ^ 2 + u * (2 * √(b r) * (√(b r) * s - D)) + (√(b r) * s - D) ^ 2 := by
    linear_combination u ^ 2 * hsq
  rw [e2]
  nlinarith [sq_nonneg (√(b r) * s - D)]

theorem horizontal {r : ℝ} (hr : 0 < r) {m : ℝ} (hm : 0 < m) (v D : ℝ) :
    r + m / 2 * dsq r (x r m v) (y v) ≤
    J r (x r m v) * exp (-√(b r) * D) + m / 2 * D ^ 2 := by
  rw [dsq_xy hr, J_zero _ _ rfl]
  dsimp [x]
  rw [mul_assoc r, ← exp_add]
  have e : r / m + 2 / m = b r * (r / m) := by
    simp only [b]
    field_simp
  calc
    _ ≤ r * ((r / m + 2 / m + -√(b r) * D) + 1) + m / 2 * D ^ 2 := by
      rw [e]
      exact aux_ineq r m (r / m) (b r) (√(b r)) D hm (by field_simp) (sq_sqrt (b_pos hr).le)
    _ ≤ _ := by
      have := add_one_le_exp (r / m + 2 / m + -√(b r) * D)
      have := mul_le_mul_of_nonneg_left this hr.le
      linarith

end Conjectures.Bsd.UpperAbChamberConeAux

open Conjectures.Bsd.UpperAbChamberConeAux in
theorem Conjectures.Bsd.UpperAbChamberCone : (Conjectures.Bsd.UpperAirBudgetV1.Chamber.AbChamberCone) :=
  ⟨step_add, L_step, fun _ hr q _ _ hD hh => shoot hr q hD hh,
    fun _ hr _ hm v D => horizontal hr hm v D⟩
