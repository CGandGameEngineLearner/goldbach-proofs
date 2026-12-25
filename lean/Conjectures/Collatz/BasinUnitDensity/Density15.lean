import Mathlib.Tactic
import Conjectures.Collatz.BasinUnitDensity.Density14

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case2Discount
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7Prop78_exp_neg_epsilon_cube_half_le
    {epsilon : ℝ} (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    Real.exp (-(epsilon ^ 3 / 2)) ≤ 1 - epsilon ^ 3 / 4 := by
  let x : ℝ := epsilon ^ 3 / 2
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hepsilonCube : epsilon ^ 3 ≤ 1 := by
    exact pow_le_one₀ hepsilon0 hepsilon1
  have hx1 : x ≤ 1 := by
    dsimp [x]
    linarith
  have hden : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos x) hden).2 (by
      simpa [add_comm] using Real.add_one_le_exp x)
  have hinv : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  calc
    Real.exp (-(epsilon ^ 3 / 2)) = Real.exp (-x) := by rfl
    _ ≤ (1 + x)⁻¹ := hexp
    _ ≤ 1 - x / 2 := hinv
    _ = 1 - epsilon ^ 3 / 4 := by
      dsimp [x]
      ring

theorem pmf_eventMass_toReal_eq_tsum_indicator
    {alpha : Type*} (p : PMF alpha) (E : Set alpha) :
    (p.toOuterMeasure E).toReal =
      ∑' x : alpha, E.indicator (fun x => (p x).toReal) x := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro x
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
  · intro x
    by_cases hx : x ∈ E <;>
      simp [Set.indicator, hx, PMF.apply_ne_top p x]

theorem pmf_discounted_exp_expectation_le_sub_eventMass
    {alpha : Type*} (p : PMF alpha) (E : Set alpha)
    (g : alpha → ℝ) {d c : ℝ}
    (hc0 : 0 ≤ c) (hdiscount : Real.exp (-d) ≤ 1 - c)
    (hg0 : ∀ x, 0 ≤ g x)
    (hsum : Summable fun x : alpha => (p x).toReal * Real.exp (g x)) :
    (∑' x : alpha,
        (p x).toReal *
          (Real.exp (-(d * E.indicator (fun _ => (1 : ℝ)) x)) *
            Real.exp (g x))) ≤
      (∑' x : alpha, (p x).toReal * Real.exp (g x)) -
        c * (p.toOuterMeasure E).toReal := by
  classical
  let base : alpha → ℝ := fun x => (p x).toReal * Real.exp (g x)
  let discounted : alpha → ℝ := fun x =>
    (p x).toReal *
      (Real.exp (-(d * E.indicator (fun _ => (1 : ℝ)) x)) *
        Real.exp (g x))
  let eventTerm : alpha → ℝ := fun x =>
    c * E.indicator (fun x => (p x).toReal) x
  have hdiscounted0 : ∀ x, 0 ≤ discounted x := by
    intro x
    dsimp [discounted]
    positivity
  have hdiscounted_le : ∀ x, discounted x ≤ base x := by
    intro x
    dsimp [discounted, base]
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, mul_one]
      have hfactor : Real.exp (-d) ≤ 1 :=
        hdiscount.trans (sub_le_self 1 hc0)
      have hinner :
          Real.exp (-d) * Real.exp (g x) ≤ Real.exp (g x) := by
        calc
          Real.exp (-d) * Real.exp (g x) ≤ 1 * Real.exp (g x) :=
            mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
          _ = Real.exp (g x) := one_mul _
      exact mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
    · simp [Set.indicator, hx]
  have hdiscountedSum : Summable discounted :=
    Summable.of_nonneg_of_le hdiscounted0 hdiscounted_le (by
      simpa [base] using hsum)
  have hpSum : Summable fun x : alpha => (p x).toReal :=
    ENNReal.summable_toReal p.tsum_coe_ne_top
  have heventSum : Summable eventTerm := by
    have hi := hpSum.indicator E
    refine (hi.mul_left c).congr ?_
    intro x
    simp only [eventTerm]
  have hpoint : ∀ x, discounted x + eventTerm x ≤ base x := by
    intro x
    have hp0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    by_cases hx : x ∈ E
    · have heg : 1 ≤ Real.exp (g x) := Real.one_le_exp (hg0 x)
      have hscalar :
          Real.exp (-d) * Real.exp (g x) + c ≤ Real.exp (g x) := by
        calc
          Real.exp (-d) * Real.exp (g x) + c ≤
              (1 - c) * Real.exp (g x) + c := by
            gcongr
          _ ≤ Real.exp (g x) := by
            nlinarith [mul_nonneg hc0 (sub_nonneg.mpr heg)]
      dsimp [discounted, eventTerm, base]
      simp only [Set.indicator_of_mem hx, mul_one]
      calc
        (p x).toReal * (Real.exp (-d) * Real.exp (g x)) +
            c * (p x).toReal =
            (p x).toReal *
              (Real.exp (-d) * Real.exp (g x) + c) := by ring
        _ ≤ (p x).toReal * Real.exp (g x) :=
          mul_le_mul_of_nonneg_left hscalar hp0
    · dsimp [discounted, eventTerm, base]
      simp [Set.indicator, hx]
  have htotal :
      (∑' x : alpha, discounted x) + ∑' x : alpha, eventTerm x ≤
        ∑' x : alpha, base x := by
    rw [← hdiscountedSum.tsum_add heventSum]
    exact (hdiscountedSum.add heventSum).tsum_le_tsum hpoint (by
      simpa [base] using hsum)
  have heventMass :
      (∑' x : alpha, eventTerm x) = c * (p.toOuterMeasure E).toReal := by
    calc
      (∑' x : alpha, eventTerm x) =
          c * ∑' x : alpha, E.indicator (fun x => (p x).toReal) x := by
        rw [← tsum_mul_left]
      _ = c * (p.toOuterMeasure E).toReal := by
        rw [pmf_eventMass_toReal_eq_tsum_indicator]
  dsimp [discounted, base] at htotal ⊢
  rw [heventMass] at htotal
  linarith

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case2MomentScalar
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

noncomputable section

private theorem one_sub_inv_le_exp_two_mul_case2
    {x : ℝ} (hx : 0 ≤ x) (hxhalf : 2 * x ≤ 1) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hden : 0 < 1 - x := by linarith
  calc
    (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ hden).2 (by
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1 - 2 * x)])
    _ = 2 * x + 1 := by ring
    _ ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)

theorem taoSection7Geom4ExpMoment_le_exp_eight_mul
    {t : ℝ} (ht0 : 0 ≤ t) (htsmall : 8 * t ≤ 1) :
    3 * Real.exp t < 4 ∧
      taoSection7Geom4ExpMoment t ≤ Real.exp (8 * t) := by
  have ht1 : t < 1 := by linarith
  have hden1 : 0 < 1 - t := by linarith
  have hexpInv : Real.exp t ≤ (1 - t)⁻¹ := by
    simpa [one_div] using
      Real.exp_bound_div_one_sub_of_interval ht0 ht1
  have hinv87 : (1 - t)⁻¹ ≤ (8 / 7 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hden1]
    nlinarith
  have hadm : 3 * Real.exp t < 4 := by
    nlinarith [hexpInv.trans hinv87]
  have hdenM : 0 < 4 - 3 * Real.exp t := by linarith
  have hden4 : 0 < 1 - 4 * t := by linarith
  have hprod : Real.exp t * (1 - t) ≤ 1 := by
    calc
      Real.exp t * (1 - t) ≤ (1 - t)⁻¹ * (1 - t) := by
        exact mul_le_mul_of_nonneg_right hexpInv hden1.le
      _ = 1 := by field_simp
  have hmgfInv :
      taoSection7Geom4ExpMoment t ≤ (1 - 4 * t)⁻¹ := by
    rw [taoSection7Geom4ExpMoment_eq hadm]
    rw [show (1 - 4 * t)⁻¹ = 1 / (1 - 4 * t) by
      rw [one_div]]
    rw [div_le_div_iff₀ hdenM hden4]
    nlinarith
  have hinvExp : (1 - 4 * t)⁻¹ ≤ Real.exp (8 * t) := by
    simpa only [show 2 * (4 * t) = 8 * t by ring] using
      one_sub_inv_le_exp_two_mul_case2
        (show 0 ≤ 4 * t by positivity) (by nlinarith)
  exact ⟨hadm, hmgfInv.trans hinvExp⟩

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case2EndpointSplit
section
namespace Erdos1135

namespace Tao

theorem taoSection7QmBoundary_of_horizontalAdvance
    {J m r : ℕ} {p q : TaoSection7RenewalPoint}
    (hp : taoSection7QmBoundary J m p)
    (hjq : (q.j : ℕ) = (p.j : ℕ) + r)
    (hr : r < m) :
    taoSection7QmBoundary J (m - r) q := by
  unfold taoSection7QmBoundary at *
  omega

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case2Geometry
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

noncomputable def taoSection7Case2TopRowSlope : ℝ :=
  Real.log 2 / Real.log 9

noncomputable def taoSection7Case2TopRowDrift : ℝ :=
  taoSection7Case2TopRowSlope - 1 / 4

theorem taoSection7Case2TopRowDrift_pos :
    0 < taoSection7Case2TopRowDrift := by
  simpa [taoSection7Case2TopRowDrift, taoSection7Case2TopRowSlope] using
    TaoSection7Lemma710.lemma710_log_margin_pos

noncomputable def taoSection7Case2TopRowOffset (s r : ℕ) : ℕ :=
  min r (Nat.floor (taoSection7Case2TopRowSlope * (s : ℝ)))

noncomputable def taoSection7Case2HorizontalCollar (B : ℕ) : ℝ :=
  1 + taoSection7Case2TopRowDrift +
    (B : ℝ) ^ 2 / (4 * taoSection7Case2TopRowDrift)

theorem taoSection7Case2HorizontalCollar_pos (B : ℕ) :
    0 < taoSection7Case2HorizontalCollar B := by
  have hdelta := taoSection7Case2TopRowDrift_pos
  unfold taoSection7Case2HorizontalCollar
  positivity

noncomputable def taoSection7Case2TopRowWitness
    (Delta : TaoSection7Triangle) (start : TaoSection7RenewalPoint)
    (s r : ℕ) : TaoSection7Point :=
  { j := taoSection7ShiftIndex start.j (taoSection7Case2TopRowOffset s r)
    l := Delta.cornerL }

theorem taoSection7Case2TopRowWitness_mem
    {Delta : TaoSection7Triangle} {start : TaoSection7RenewalPoint}
    {s r : ℕ}
    (hstart : Delta.Mem start.toPoint)
    (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ)) :
    Delta.Mem (taoSection7Case2TopRowWitness Delta start s r) := by
  let alpha := taoSection7Case2TopRowSlope
  let a := Nat.floor (alpha * (s : ℝ))
  let k := min r a
  let w := taoSection7Case2TopRowWitness Delta start s r
  have halpha0 : 0 ≤ alpha := by
    dsimp [alpha, taoSection7Case2TopRowSlope]
    positivity
  have has0 : 0 ≤ alpha * (s : ℝ) :=
    mul_nonneg halpha0 (Nat.cast_nonneg s)
  have hka : k ≤ a := min_le_right _ _
  have hfloor : (a : ℝ) ≤ alpha * (s : ℝ) := by
    simpa [a] using Nat.floor_le has0
  have hkreal : (k : ℝ) ≤ alpha * (s : ℝ) :=
    (Nat.cast_le.mpr hka).trans hfloor
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hklog : (k : ℝ) * Real.log 9 ≤ (s : ℝ) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hkreal hlog9.le
    dsimp [alpha, taoSection7Case2TopRowSlope] at hmul
    field_simp [ne_of_gt hlog9] at hmul
    nlinarith
  have hcornerStart : Delta.cornerJ ≤ start.toPoint.j := hstart.1
  have hcornerW : Delta.cornerJ ≤ w.j := by
    change Delta.cornerJ ≤ taoSection7ShiftIndex start.j k
    exact_mod_cast (le_trans (show (Delta.cornerJ : ℕ) ≤ (start.j : ℕ) by
      exact_mod_cast hcornerStart) (Nat.le_add_right _ _))
  refine ⟨hcornerW, by simp [taoSection7Case2TopRowWitness], ?_⟩
  have hstartDepth :
      ((Delta.verticalDepth start.toPoint : ℤ) : ℝ) = (s : ℝ) := by
    exact_mod_cast hdepth
  have hstartWeight := Delta.mem_weight_le_size hstart
  have hstartHorizontal :=
    Delta.horizontalDepth_real_eq_sub_of_cornerJ_le
      (lStar := start.toPoint.l) hcornerStart
  have hwHorizontal :=
    Delta.horizontalDepth_real_eq_sub_of_cornerJ_le
      (lStar := w.l) hcornerW
  rw [hstartHorizontal, hstartDepth] at hstartWeight
  rw [hwHorizontal]
  simp [w, taoSection7Case2TopRowWitness,
    show taoSection7Case2TopRowOffset s r = k by rfl,
    taoSection7ShiftIndex, TaoSection7Triangle.verticalDepth]
  have hstartWeight' :
      (((start.j : ℕ) : ℝ) - ((Delta.cornerJ : ℕ) : ℝ)) * Real.log 9 +
          (s : ℝ) * Real.log 2 ≤ Delta.size := by
    simpa using hstartWeight
  have hsplit :
      (((start.j : ℕ) : ℝ) + (k : ℝ) - ((Delta.cornerJ : ℕ) : ℝ)) *
          Real.log 9 =
        (((start.j : ℕ) : ℝ) - ((Delta.cornerJ : ℕ) : ℝ)) * Real.log 9 +
          (k : ℝ) * Real.log 9 := by ring
  rw [hsplit]
  linarith

theorem taoSection7Case2_exists_topRowWitness
    {Delta : TaoSection7Triangle} {start : TaoSection7RenewalPoint}
    {s r B : ℕ} {ell : ℤ}
    (hstart : Delta.Mem start.toPoint)
    (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ))
    (hhorizontal :
      |lemma77CenteredHorizontalDisplacement s r| <
        (B : ℝ) * Real.sqrt (1 + (s : ℝ)))
    (hellLower : (s : ℤ) < ell)
    (hellUpper : ell < (s : ℤ) + (B : ℤ)) :
    let endpoint :=
      (lemma77RenewalPointOfRelativeEndpoint start (r, ell)).toPoint
    ∃ w : TaoSection7Point,
      Delta.Mem w ∧
      ¬ Delta.Mem endpoint ∧
      endpoint.distSq w <
        taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 := by
  let alpha := taoSection7Case2TopRowSlope
  let delta := taoSection7Case2TopRowDrift
  let a := Nat.floor (alpha * (s : ℝ))
  let k := min r a
  let D := taoSection7Case2HorizontalCollar B
  let endpoint :=
    (lemma77RenewalPointOfRelativeEndpoint start (r, ell)).toPoint
  let w := taoSection7Case2TopRowWitness Delta start s r
  have hdelta : 0 < delta := by
    simpa [delta] using taoSection7Case2TopRowDrift_pos
  have hD : 0 < D := by
    simpa [D] using taoSection7Case2HorizontalCollar_pos B
  have hw : Delta.Mem w := by
    simpa [w] using taoSection7Case2TopRowWitness_mem hstart hdepth
  have hcorner : Delta.cornerL = start.l + (s : ℤ) := by
    unfold TaoSection7Triangle.verticalDepth at hdepth
    simp only [TaoSection7RenewalPoint.toPoint_l] at hdepth
    omega
  have houtside : ¬ Delta.Mem endpoint := by
    intro hendpoint
    have hheight := hendpoint.2.1
    simp only [endpoint, lemma77RenewalPointOfRelativeEndpoint,
      TaoSection7RenewalPoint.toPoint_l] at hheight
    omega
  have hk : k ≤ r := min_le_left _ _
  have hgap : ((r - k : ℕ) : ℝ) < D := by
    by_cases hra : r ≤ a
    · have hkr : k = r := min_eq_left hra
      simp [hkr, hD]
    · have har : a < r := Nat.lt_of_not_ge hra
      have hkEq : k = a := min_eq_right har.le
      have halpha0 : 0 ≤ alpha := by
        dsimp [alpha, taoSection7Case2TopRowSlope]
        positivity
      have hfloorUpper : alpha * (s : ℝ) < (a : ℝ) + 1 := by
        simpa [a] using Nat.lt_floor_add_one (alpha * (s : ℝ))
      have hcenterUpper :
          (r : ℝ) - (s : ℝ) / 4 <
            (B : ℝ) * Real.sqrt (1 + (s : ℝ)) :=
        (le_abs_self _).trans_lt (by
          simpa [lemma77CenteredHorizontalDisplacement] using hhorizontal)
      have hsqrt0 : 0 ≤ Real.sqrt (1 + (s : ℝ)) := Real.sqrt_nonneg _
      have hsqrtSq : (Real.sqrt (1 + (s : ℝ))) ^ 2 = 1 + (s : ℝ) := by
        rw [Real.sq_sqrt]
        positivity
      let x := Real.sqrt (1 + (s : ℝ))
      let c := (B : ℝ) ^ 2 / (4 * delta)
      have hfourDelta : 0 < 4 * delta := by positivity
      have hfactor :
          0 ≤ 4 * delta * (delta * x ^ 2 - (B : ℝ) * x + c) := by
        calc
          0 ≤ (2 * delta * x - (B : ℝ)) ^ 2 := sq_nonneg _
          _ = 4 * delta * (delta * x ^ 2 - (B : ℝ) * x + c) := by
            dsimp [c]
            field_simp [ne_of_gt hdelta]
            ring
      have hbracket :
          0 ≤ delta * x ^ 2 - (B : ℝ) * x + c :=
        nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hfactor)
          (by simpa [mul_comm] using hfourDelta)
      have hcomplete :
          (B : ℝ) * Real.sqrt (1 + (s : ℝ)) - delta * (s : ℝ) ≤
            delta + (B : ℝ) ^ 2 / (4 * delta) := by
        dsimp [x, c] at hbracket
        nlinarith
      have hraw : (r : ℝ) - (a : ℝ) < D := by
        dsimp [D, taoSection7Case2HorizontalCollar]
        dsimp [delta, taoSection7Case2TopRowDrift,
          alpha, taoSection7Case2TopRowSlope] at hfloorUpper hcomplete ⊢
        linarith
      rw [hkEq, Nat.cast_sub har.le]
      exact hraw
  have hvertical0 : (0 : ℝ) < (ell - (s : ℤ) : ℤ) := by
    exact_mod_cast (sub_pos.mpr hellLower)
  have hverticalB : ((ell - (s : ℤ) : ℤ) : ℝ) < (B : ℝ) := by
    have hInt : ell - (s : ℤ) < (B : ℤ) := by omega
    exact_mod_cast hInt
  have hgap0 : 0 ≤ ((r - k : ℕ) : ℝ) := by positivity
  have hdist : endpoint.distSq w < D ^ 2 + (B : ℝ) ^ 2 := by
    have hhSq : ((r - k : ℕ) : ℝ) ^ 2 < D ^ 2 := by nlinarith
    have hvSq : (((ell - (s : ℤ) : ℤ) : ℝ)) ^ 2 < (B : ℝ) ^ 2 := by
      nlinarith
    have hendJ : endpoint.jReal = ((start.j : ℕ) : ℝ) + (r : ℝ) := by
      simp [endpoint, TaoSection7Point.jReal]
    have hwJ : w.jReal = ((start.j : ℕ) : ℝ) + (k : ℝ) := by
      simp [w, taoSection7Case2TopRowWitness, k, a, alpha,
        taoSection7Case2TopRowOffset, taoSection7Case2TopRowSlope,
        TaoSection7Point.jReal, taoSection7ShiftIndex]
    have hendL : endpoint.lReal = (start.l : ℝ) + (ell : ℝ) := by
      simp [endpoint, TaoSection7Point.lReal]
    have hwL : w.lReal = (Delta.cornerL : ℝ) := by
      rfl
    rw [TaoSection7Point.distSq, hendJ, hwJ, hendL, hwL, hcorner,
      Int.cast_add, Int.cast_natCast]
    rw [show ((start.j : ℕ) : ℝ) + r - (((start.j : ℕ) : ℝ) + k) =
      ((r - k : ℕ) : ℝ) by
        rw [Nat.cast_sub hk]
        ring]
    push_cast at hvSq
    ring_nf
    nlinarith
  exact ⟨w, hw, houtside, by simpa [endpoint, D] using hdist⟩

theorem taoSection7SourceActualW_of_activeCover_distSq_lt
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hactive : TaoSection7Prop78ActiveCoverData n xi epsilon)
    {Delta : TaoSection7Triangle} (hDelta : Delta ∈ hactive.family)
    {w : TaoSection7Point} (hw : Delta.Mem w)
    {endpoint : TaoSection7RenewalPoint}
    (hOutside : ¬ Delta.Mem endpoint.toPoint)
    (hDomain : taoSection7SourcePointInDomain (n / 2) endpoint.toPoint)
    (hclose : endpoint.toPoint.distSq w <
      taoSection7TriangleSeparation epsilon ^ 2) :
    taoSection7SourceActualW n xi epsilon endpoint := by
  have hwhite : taoSection7SourceWhitePoint n xi epsilon endpoint.toPoint := by
    apply taoSection7SourceWhitePoint_iff_not_blackPoint.mpr
    intro hblack
    rcases (hactive.cover endpoint.toPoint).mp ⟨hDomain, hblack⟩ with
      ⟨Gamma, hGamma, hendpointGamma⟩
    have hne : Delta ≠ Gamma := by
      intro hEq
      apply hOutside
      rw [hEq]
      exact hendpointGamma
    have hfar := hactive.separated hDelta hGamma hne
      w endpoint.toPoint hw hendpointGamma
    rw [TaoSection7Point.distSq_comm w endpoint.toPoint] at hfar
    exact (not_lt_of_ge hfar) hclose
  unfold taoSection7SourceActualW
  exact taoSection7SourceWhiteRenewal_cutoff_iff_toPoint.mpr
    ⟨hDomain, hwhite⟩

theorem taoSection7SourceActualW_of_localizedEndpoint_activeCover
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hactive : TaoSection7Prop78ActiveCoverData n xi epsilon)
    {Delta : TaoSection7Triangle} (hDelta : Delta ∈ hactive.family)
    {start : TaoSection7RenewalPoint} {s r B : ℕ} {ell : ℤ}
    (hstart : Delta.Mem start.toPoint)
    (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ))
    (hlocalized : (r, ell) ∈ lemma77CanonicalLocalizedEndpointEvent s B)
    (hsupport : (s : ℤ) < ell)
    (hDomain : taoSection7SourcePointInDomain (n / 2)
      (lemma77RenewalPointOfRelativeEndpoint start (r, ell)).toPoint)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation epsilon ^ 2) :
    taoSection7SourceActualW n xi epsilon
      (lemma77RenewalPointOfRelativeEndpoint start (r, ell)) := by
  rcases taoSection7Case2_exists_topRowWitness hstart hdepth
      hlocalized.1 hsupport hlocalized.2 with ⟨w, hw, houtside, hdist⟩
  exact taoSection7SourceActualW_of_activeCover_distSq_lt
    hactive hDelta hw houtside hDomain (hdist.trans_le hcollar)

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case2Pointwise
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

theorem taoSection7SourceActualQ_relativeEndpoint_le_case1InvPow_mul_qmPrev
    {n A m : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    {start : TaoSection7RenewalPoint} {r : ℕ+} {ell : ℤ}
    (hstart : taoSection7QmBoundary (n / 2) m start) :
    taoSection7SourceActualQ n xi epsilon
        (lemma77RenewalPointOfRelativeEndpoint start ((r : ℕ), ell)) ≤
      taoSection7Case1InvPow A m r *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
  let h : TaoSection7RenewalPoint := { j := r, l := ell }
  have habs :
      lemma77RenewalPointOfRelativeEndpoint start ((r : ℕ), ell) =
        start + h := by
    apply TaoSection7RenewalPoint.ext
    · apply PNat.eq
      simp [h]
    · simp [h]
  rw [habs]
  simpa [h] using
    (taoSection7SourceActualQ_add_hold_le_case1InvPow_mul_qmPrev
      (n := n) (A := A) (m := m) (xi := xi)
      (epsilon := epsilon) hepsilon hstart h)

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79TailExpectationCore
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def Lemma79FirstTriangleHitFromZero
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (first : ℕ) : Prop :=
  TaoSection7Case3TriangleHit pointAt family first ∧
    ∀ s : ℕ, s < first ->
      ¬ TaoSection7Case3TriangleHit pointAt family s

namespace Lemma79FirstEntryAtomFamily

end Lemma79FirstEntryAtomFamily

namespace Lemma79FirstEntryAtomFiniteCarrier

end Lemma79FirstEntryAtomFiniteCarrier

noncomputable def lemma79VerticalFirstPassageFixedTailSplit
    (p : ℕ) (start : TaoSection7RenewalPoint) (gap : ℕ)
    (full : List TaoSection7RenewalPoint) :
    List TaoSection7RenewalPoint × List TaoSection7RenewalPoint :=
  let K := lemma79VerticalFirstPassageCut start gap full
  (full.take K, (full.drop K).take p)

noncomputable def lemma79RawHoldFirstPassageFixedTailSplitPMF
    (N p : ℕ) (start : TaoSection7RenewalPoint) (gap : ℕ) :
    PMF (List TaoSection7RenewalPoint × List TaoSection7RenewalPoint) :=
  (taoSection7HoldSourcePrefixListPMF N).map fun src =>
    lemma79VerticalFirstPassageFixedTailSplit p start gap
      (lemma79DecodeHoldSourcePrefixes src)

theorem lemma79VerticalFirstPassagePrefix_take_cut_of_rawSource_nonzero
    (start : TaoSection7RenewalPoint) (gap p : ℕ)
    (src : List (ℕ × List ℕ))
    (hsrc :
      taoSection7HoldSourcePrefixListPMF (gap + 1 + p) src ≠ 0) :
    let full := lemma79DecodeHoldSourcePrefixes src
    let K := lemma79VerticalFirstPassageCut start gap full
    TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap K (full.take K) ∧ K ≤ gap + 1 := by
  have hlength : src.length = gap + 1 + p := by
    by_contra hne
    exact hsrc
      (taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
        (gap + 1 + p) src hne)
  have hlen : gap + 1 ≤ src.length := by omega
  exact
    lemma79VerticalFirstPassagePrefix_take_cut_decode_and_le
      start gap src hlen

theorem lemma79VerticalFirstPassageFixedTailSplit_eq_iff_take_add_eq
    {start : TaoSection7RenewalPoint} {gap K p : ℕ}
    {pre tail full : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre) :
    lemma79VerticalFirstPassageFixedTailSplit p start gap full = (pre, tail) ↔
      full.take (K + p) = pre ++ tail := by
  let cut := lemma79VerticalFirstPassageCut start gap full
  constructor
  · intro hsplit
    have hpre : full.take cut = pre := by
      exact congrArg Prod.fst hsplit
    have htail_take : (full.drop cut).take p = tail := by
      exact congrArg Prod.snd hsplit
    have hcut_le : cut ≤ full.length :=
      lemma79VerticalFirstPassageCut_le_length start gap full
    have hcut : cut = K := by
      calc
        cut = (full.take cut).length := by
          simp [List.length_take, hcut_le]
        _ = pre.length := congrArg List.length hpre
        _ = K := hfirst.length_eq
    calc
      full.take (K + p) = full.take K ++ (full.drop K).take p :=
        List.take_add
      _ = pre ++ tail := by simpa [hcut] using congrArg₂ (· ++ ·) hpre htail_take
  · intro hprefix
    have hpre : full.take K = pre := by
      have htake := congrArg (fun xs => xs.take K) hprefix
      change (full.take (K + p)).take K = (pre ++ tail).take K at htake
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right K p)] at htake
      simpa [hfirst.length_eq] using htake
    have htail_take : (full.drop K).take p = tail := by
      have hdrop := congrArg (fun xs => xs.drop K) hprefix
      change (full.take (K + p)).drop K = (pre ++ tail).drop K at hdrop
      rw [List.drop_take, Nat.add_sub_cancel_left] at hdrop
      simpa [hfirst.length_eq] using hdrop
    have hcut : lemma79VerticalFirstPassageCut start gap full = K :=
      lemma79VerticalFirstPassageCut_eq_of_take_eq hfirst hpre
    apply Prod.ext
    · simpa [lemma79VerticalFirstPassageFixedTailSplit, hcut] using hpre
    · simpa [lemma79VerticalFirstPassageFixedTailSplit, hcut] using htail_take

theorem lemma79_decodedHoldFirstPassageFixedTailSplit_apply_toReal
    {start : TaoSection7RenewalPoint} {gap K p N : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (horizon : K + p ≤ N) :
    (((taoSection7HoldListPMF N).map
        (lemma79VerticalFirstPassageFixedTailSplit p start gap))
      (pre, tail)).toReal =
      (taoSection7HoldListPMF (K + p) (pre ++ tail)).toReal := by
  have hmap :
      ((taoSection7HoldListPMF N).map
          (lemma79VerticalFirstPassageFixedTailSplit p start gap))
          (pre, tail) =
        ((taoSection7HoldListPMF N).map
          (fun full : List TaoSection7RenewalPoint => full.take (K + p)))
          (pre ++ tail) := by
    exact
      lemma79_map_apply_eq_of_fiber_iff
        (taoSection7HoldListPMF N)
        (lemma79VerticalFirstPassageFixedTailSplit p start gap)
        (fun full : List TaoSection7RenewalPoint => full.take (K + p))
        (pre, tail) (pre ++ tail) (by
          intro full
          simpa only [eq_comm] using
            lemma79VerticalFirstPassageFixedTailSplit_eq_iff_take_add_eq
              (full := full) (p := p) (tail := tail) hfirst)
  rw [hmap]
  exact
    taoSection7HoldListPMF_map_take_apply_toReal_eq_of_le
      horizon (pre ++ tail)

theorem lemma79_rawHoldFirstPassageFixedTailSplit_apply_toReal
    {start : TaoSection7RenewalPoint} {gap K p N : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (horizon : K + p ≤ N) :
    (lemma79RawHoldFirstPassageFixedTailSplitPMF N p start gap
      (pre, tail)).toReal =
      (taoSection7HoldListPMF (K + p) (pre ++ tail)).toReal := by
  unfold lemma79RawHoldFirstPassageFixedTailSplitPMF
  change
    (((taoSection7HoldSourcePrefixListPMF N).map
        (lemma79VerticalFirstPassageFixedTailSplit p start gap ∘
          lemma79DecodeHoldSourcePrefixes)) (pre, tail)).toReal = _
  rw [← PMF.map_comp]
  change
    ((((taoSection7HoldSourcePrefixListPMF N).map
        (fun xs => xs.map fun x =>
          taoSection7HoldPointOfPrefix x.1 x.2)).map
        (lemma79VerticalFirstPassageFixedTailSplit p start gap))
      (pre, tail)).toReal = _
  rw [taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq]
  exact
    lemma79_decodedHoldFirstPassageFixedTailSplit_apply_toReal
      hfirst horizon

theorem lemma79_rawHoldFirstPassageFixedTailSplit_product_toReal
    {start : TaoSection7RenewalPoint} {gap K p N : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (htail : tail.length = p) (horizon : K + p ≤ N) :
    (lemma79RawHoldFirstPassageFixedTailSplitPMF N p start gap
      (pre, tail)).toReal =
      (taoSection7HoldListPMF K pre).toReal *
        (taoSection7HoldListPMF p tail).toReal := by
  rw [lemma79_rawHoldFirstPassageFixedTailSplit_apply_toReal
    hfirst horizon]
  exact taoSection7HoldListPMF_append_toReal_of_lengths
    hfirst.length_eq htail

theorem lemma79_rawHoldFirstPassageFixedTailSplit_product_toReal_of_le_bound
    {start : TaoSection7RenewalPoint} {gap K B p : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (htail : tail.length = p) (hKB : K ≤ B) :
    (lemma79RawHoldFirstPassageFixedTailSplitPMF (B + p) p start gap
      (pre, tail)).toReal =
      (taoSection7HoldListPMF K pre).toReal *
        (taoSection7HoldListPMF p tail).toReal :=
  lemma79_rawHoldFirstPassageFixedTailSplit_product_toReal
    hfirst htail (Nat.add_le_add_right hKB p)

noncomputable def lemma79RawHoldFirstPassagePrefixPMF
    (p : ℕ) (start : TaoSection7RenewalPoint) (gap : ℕ) :
    PMF (List TaoSection7RenewalPoint) :=
  (lemma79RawHoldFirstPassageFixedTailSplitPMF
    (gap + 1 + p) p start gap).map Prod.fst

theorem lemma79_rawHoldFirstPassageFixedTailSplit_product_of_le_bound
    {start : TaoSection7RenewalPoint} {gap K B p : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (htail : tail.length = p) (hKB : K ≤ B) :
    lemma79RawHoldFirstPassageFixedTailSplitPMF (B + p) p start gap
        (pre, tail) =
      taoSection7HoldListPMF K pre * taoSection7HoldListPMF p tail := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  exact
    lemma79_rawHoldFirstPassageFixedTailSplit_product_toReal_of_le_bound
      hfirst htail hKB

theorem lemma79VerticalFirstPassageFixedTailSplit_fst_eq_iff_take_eq
    {start : TaoSection7RenewalPoint} {gap K p : ℕ}
    {pre full : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre) :
    (lemma79VerticalFirstPassageFixedTailSplit p start gap full).1 = pre ↔
      full.take K = pre := by
  let cut := lemma79VerticalFirstPassageCut start gap full
  constructor
  · intro hpre
    change full.take cut = pre at hpre
    have hcut_le : cut ≤ full.length :=
      lemma79VerticalFirstPassageCut_le_length start gap full
    have hcut : cut = K := by
      calc
        cut = (full.take cut).length := by
          simp [List.length_take, hcut_le]
        _ = pre.length := congrArg List.length hpre
        _ = K := hfirst.length_eq
    simpa [hcut] using hpre
  · intro htake
    have hcut : lemma79VerticalFirstPassageCut start gap full = K :=
      lemma79VerticalFirstPassageCut_eq_of_take_eq hfirst htake
    simpa [lemma79VerticalFirstPassageFixedTailSplit, hcut] using htake

theorem lemma79_rawHoldFirstPassagePrefixPMF_apply_of_firstPassage
    {start : TaoSection7RenewalPoint} {gap K p : ℕ}
    {pre : List TaoSection7RenewalPoint}
    (hfirst : TaoSection7Lemma710.VerticalFirstPassagePrefix start gap K pre)
    (hK : K ≤ gap + 1) :
    lemma79RawHoldFirstPassagePrefixPMF p start gap pre =
      taoSection7HoldListPMF K pre := by
  have hKN : K ≤ gap + 1 + p := hK.trans (Nat.le_add_right (gap + 1) p)
  unfold lemma79RawHoldFirstPassagePrefixPMF
  unfold lemma79RawHoldFirstPassageFixedTailSplitPMF
  rw [PMF.map_comp]
  have hmap :
      ((taoSection7HoldSourcePrefixListPMF (gap + 1 + p)).map
          (Prod.fst ∘ fun src =>
            lemma79VerticalFirstPassageFixedTailSplit p start gap
              (lemma79DecodeHoldSourcePrefixes src))) pre =
        ((taoSection7HoldSourcePrefixListPMF (gap + 1 + p)).map
          (fun src => (lemma79DecodeHoldSourcePrefixes src).take K)) pre := by
    exact
      lemma79_map_apply_eq_of_fiber_iff
        (taoSection7HoldSourcePrefixListPMF (gap + 1 + p))
        (Prod.fst ∘ fun src =>
          lemma79VerticalFirstPassageFixedTailSplit p start gap
            (lemma79DecodeHoldSourcePrefixes src))
        (fun src => (lemma79DecodeHoldSourcePrefixes src).take K)
        pre pre (by
          intro src
          simpa only [Function.comp_apply, eq_comm] using
            lemma79VerticalFirstPassageFixedTailSplit_fst_eq_iff_take_eq
              (p := p) (full := lemma79DecodeHoldSourcePrefixes src) hfirst)
  rw [hmap]
  have htake :=
    taoSection7HoldSourcePrefixListPMF_map_take_holdPoint_eq_of_le hKN
  exact congrArg (fun rho : PMF (List TaoSection7RenewalPoint) => rho pre)
    (by simpa [lemma79DecodeHoldSourcePrefixes] using htake)

theorem lemma79_rawHoldFirstPassageFixedTailSplit_nonzero_certifies
    {start : TaoSection7RenewalPoint} {gap p : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hpair :
      lemma79RawHoldFirstPassageFixedTailSplitPMF (gap + 1 + p) p start gap
        (pre, tail) ≠ 0) :
    TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap pre.length pre ∧
      pre.length ≤ gap + 1 ∧ tail.length = p := by
  classical
  have hmem :
      (pre, tail) ∈
        (lemma79RawHoldFirstPassageFixedTailSplitPMF
          (gap + 1 + p) p start gap).support := hpair
  unfold lemma79RawHoldFirstPassageFixedTailSplitPMF at hmem
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with
    ⟨src, hsrc, hsplit⟩
  let full := lemma79DecodeHoldSourcePrefixes src
  let K := lemma79VerticalFirstPassageCut start gap full
  have hcert :=
    lemma79VerticalFirstPassagePrefix_take_cut_of_rawSource_nonzero
      start gap p src (by simpa using hsrc)
  change
    TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap K (full.take K) ∧ K ≤ gap + 1 at hcert
  have hpre : full.take K = pre := by
    exact congrArg Prod.fst hsplit
  have htail : (full.drop K).take p = tail := by
    exact congrArg Prod.snd hsplit
  have hK : K = pre.length := by
    calc
      K = (full.take K).length := hcert.1.length_eq.symm
      _ = pre.length := congrArg List.length hpre
  have hfirst :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
        start gap pre.length pre := by
    rw [← hK, ← hpre]
    exact hcert.1
  have hB : pre.length ≤ gap + 1 := by
    rw [← hK]
    exact hcert.2
  have hsrc_length : src.length = gap + 1 + p := by
    by_contra hne
    exact hsrc
      (taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
        (gap + 1 + p) src hne)
  have hfull_length : full.length = gap + 1 + p := by
    simpa [full] using hsrc_length
  have htail_length : tail.length = p := by
    rw [← htail]
    simp only [List.length_take, List.length_drop]
    rw [Nat.min_eq_left]
    omega
  exact ⟨hfirst, hB, htail_length⟩

theorem lemma79_rawHoldFirstPassageFixedTailSplit_apply_eq_zero_of_invalid
    {start : TaoSection7RenewalPoint} {gap p : ℕ}
    {pre tail : List TaoSection7RenewalPoint}
    (hinvalid :
      ¬ (TaoSection7Lemma710.VerticalFirstPassagePrefix
          start gap pre.length pre ∧
        pre.length ≤ gap + 1 ∧ tail.length = p)) :
    lemma79RawHoldFirstPassageFixedTailSplitPMF (gap + 1 + p) p start gap
        (pre, tail) = 0 := by
  by_contra hne
  exact hinvalid
    (lemma79_rawHoldFirstPassageFixedTailSplit_nonzero_certifies hne)

theorem lemma79_rawHoldFirstPassagePrefixPMF_apply_eq_zero_of_invalid
    {start : TaoSection7RenewalPoint} {gap p : ℕ}
    {pre : List TaoSection7RenewalPoint}
    (hinvalid :
      ¬ (TaoSection7Lemma710.VerticalFirstPassagePrefix
          start gap pre.length pre ∧ pre.length ≤ gap + 1)) :
    lemma79RawHoldFirstPassagePrefixPMF p start gap pre = 0 := by
  classical
  by_contra hne
  have hmem :
      pre ∈ (lemma79RawHoldFirstPassagePrefixPMF p start gap).support := hne
  unfold lemma79RawHoldFirstPassagePrefixPMF at hmem
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with
    ⟨pair, hpair, hfst⟩
  rcases pair with ⟨pre', tail⟩
  change pre' = pre at hfst
  subst pre'
  have hcert :=
    lemma79_rawHoldFirstPassageFixedTailSplit_nonzero_certifies
      (show
        lemma79RawHoldFirstPassageFixedTailSplitPMF (gap + 1 + p) p start gap
          (pre, tail) ≠ 0 from hpair)
  exact hinvalid ⟨hcert.1, hcert.2.1⟩

theorem lemma79_rawHoldFirstPassagePrefixPMF_eq_canonical
    (p : ℕ) (start : TaoSection7RenewalPoint) (gap : ℕ) :
    lemma79RawHoldFirstPassagePrefixPMF p start gap =
      lemma77CanonicalFirstPassagePrefixPMF start gap := by
  classical
  apply PMF.ext
  intro pre
  by_cases hpre :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
          start gap pre.length pre ∧
        pre.length ≤ gap + 1
  · rw [lemma79_rawHoldFirstPassagePrefixPMF_apply_of_firstPassage
          hpre.1 hpre.2,
        lemma77CanonicalFirstPassagePrefixPMF_apply_of_firstPassage
          hpre.1 hpre.2]
  · rw [lemma79_rawHoldFirstPassagePrefixPMF_apply_eq_zero_of_invalid hpre,
        lemma77CanonicalFirstPassagePrefixPMF_apply_eq_zero_of_invalid hpre]

theorem lemma79_prefixFreshTail_bind_apply
    {Pre Tail : Type*} (pi : PMF Pre) (tau : PMF Tail)
    (pre : Pre) (tail : Tail) :
    (pi.bind fun pre' => tau.map fun tail' => (pre', tail')) (pre, tail) =
      pi pre * tau tail := by
  classical
  rw [PMF.bind_apply]
  rw [tsum_eq_single pre]
  · rw [PMF.map_apply]
    rw [tsum_eq_single tail]
    · simp
    · intro tail' hne
      have hpair : (pre, tail) ≠ (pre, tail') := by
        intro h
        exact hne (Prod.ext_iff.mp h).2.symm
      simp [hpair]
  · intro pre' hne
    have hmap_zero :
        (tau.map fun tail' => (pre', tail')) (pre, tail) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro tail'
      have hpair : (pre, tail) ≠ (pre', tail') := by
        intro h
        exact hne (Prod.ext_iff.mp h).1.symm
      simp [hpair]
    rw [hmap_zero, mul_zero]

theorem lemma79_rawHoldFirstPassageFixedTailSplitPMF_eq_bind
    (p : ℕ) (start : TaoSection7RenewalPoint) (gap : ℕ) :
    lemma79RawHoldFirstPassageFixedTailSplitPMF
        (gap + 1 + p) p start gap =
      (lemma79RawHoldFirstPassagePrefixPMF p start gap).bind fun pre =>
        (taoSection7HoldListPMF p).map fun tail => (pre, tail) := by
  classical
  apply PMF.ext
  rintro ⟨pre, tail⟩
  rw [lemma79_prefixFreshTail_bind_apply]
  by_cases hpre :
      TaoSection7Lemma710.VerticalFirstPassagePrefix
          start gap pre.length pre ∧ pre.length ≤ gap + 1
  · by_cases htail : tail.length = p
    · rw [lemma79_rawHoldFirstPassageFixedTailSplit_product_of_le_bound
          hpre.1 htail hpre.2]
      rw [lemma79_rawHoldFirstPassagePrefixPMF_apply_of_firstPassage
          hpre.1 hpre.2]
    · rw [taoSection7HoldListPMF_apply_eq_zero_of_length_ne p tail htail,
          mul_zero]
      exact
        lemma79_rawHoldFirstPassageFixedTailSplit_apply_eq_zero_of_invalid
          (fun hcert => htail hcert.2.2)
  · rw [lemma79_rawHoldFirstPassagePrefixPMF_apply_eq_zero_of_invalid hpre,
        zero_mul]
    exact
      lemma79_rawHoldFirstPassageFixedTailSplit_apply_eq_zero_of_invalid
        (fun hcert => hpre ⟨hcert.1, hcert.2.1⟩)

noncomputable def lemma79PMFENNExpectation
    {Omega : Type*} (mu : PMF Omega) (F : Omega -> ENNReal) : ENNReal :=
  ∑' omega, mu omega * F omega

theorem lemma79PMFENNExpectation_map
    {Omega Xi : Type*} (mu : PMF Omega) (f : Omega -> Xi)
    (G : Xi -> ENNReal) :
    lemma79PMFENNExpectation (mu.map f) G =
      lemma79PMFENNExpectation mu (G ∘ f) := by
  classical
  unfold lemma79PMFENNExpectation
  calc
    (∑' xi, (mu.map f) xi * G xi) =
        ∑' xi, (∑' omega, if xi = f omega then mu omega else 0) * G xi := by
      apply tsum_congr
      intro xi
      rw [PMF.map_apply]
    _ = ∑' xi, ∑' omega,
        (if xi = f omega then mu omega else 0) * G xi := by
      apply tsum_congr
      intro xi
      rw [ENNReal.tsum_mul_right]
    _ = ∑' omega, ∑' xi,
        (if xi = f omega then mu omega else 0) * G xi := by
      rw [tsum_comm]
    _ = ∑' omega, mu omega * G (f omega) := by
      apply tsum_congr
      intro omega
      rw [tsum_eq_single (f omega)]
      · simp
      · intro xi hne
        simp [hne]
    _ = ∑' omega, mu omega * (G ∘ f) omega := by
      rfl

theorem lemma79_pmfENNExpectation_bind_pair_prefix_mul
    {Pre Tail : Type*} (pi : PMF Pre) (tau : PMF Tail)
    (prefixWeight : Pre -> ENNReal) (future : Pre -> Tail -> ENNReal) :
    lemma79PMFENNExpectation
        (pi.bind fun pre => tau.map fun tail => (pre, tail))
        (fun pair => prefixWeight pair.1 * future pair.1 pair.2) =
      ∑' pre, pi pre *
        (prefixWeight pre *
          ∑' tail, tau tail * future pre tail) := by
  classical
  unfold lemma79PMFENNExpectation
  rw [tsum_prod']
  apply tsum_congr
  intro pre
  calc
    (∑' tail,
      (pi.bind fun pre => tau.map fun tail => (pre, tail)) (pre, tail) *
        (prefixWeight pre * future pre tail)) =
        ∑' tail, (pi pre * tau tail) *
          (prefixWeight pre * future pre tail) := by
            apply tsum_congr
            intro tail
            rw [lemma79_prefixFreshTail_bind_apply]
    _ = ∑' tail, pi pre *
        (prefixWeight pre * (tau tail * future pre tail)) := by
          apply tsum_congr
          intro tail
          ac_rfl
    _ = pi pre *
        ∑' tail, prefixWeight pre * (tau tail * future pre tail) := by
          rw [ENNReal.tsum_mul_left]
    _ = pi pre *
        (prefixWeight pre * ∑' tail, tau tail * future pre tail) := by
          rw [ENNReal.tsum_mul_left]

theorem lemma79_pmfENNExpectation_bind_pair_prefix_mul_le
    {Pre Tail : Type*} (pi : PMF Pre) (tau : PMF Tail)
    (prefixWeight : Pre -> ENNReal) (future : Pre -> Tail -> ENNReal)
    (C : ENNReal)
    (hfuture :
      ∀ pre, lemma79PMFENNExpectation tau (future pre) ≤ C) :
    lemma79PMFENNExpectation
        (pi.bind fun pre => tau.map fun tail => (pre, tail))
        (fun pair => prefixWeight pair.1 * future pair.1 pair.2) ≤
      lemma79PMFENNExpectation pi (fun pre => prefixWeight pre * C) := by
  rw [lemma79_pmfENNExpectation_bind_pair_prefix_mul]
  unfold lemma79PMFENNExpectation
  apply tsum_le_tsum
  intro pre
  exact mul_le_mul_right
    (mul_le_mul_right (hfuture pre) (prefixWeight pre)) (pi pre)

theorem lemma79PMFENNExpectation_mul_const
    {Omega : Type*} (mu : PMF Omega) (F : Omega -> ENNReal) (C : ENNReal) :
    lemma79PMFENNExpectation mu (fun omega => F omega * C) =
      lemma79PMFENNExpectation mu F * C := by
  unfold lemma79PMFENNExpectation
  calc
    (∑' omega, mu omega * (F omega * C)) =
        ∑' omega, (mu omega * F omega) * C := by
          apply tsum_congr
          intro omega
          ac_rfl
    _ = (∑' omega, mu omega * F omega) * C :=
      ENNReal.tsum_mul_right

theorem lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure
    {Omega : Type*} (mu : PMF Omega) (Event : Set Omega) :
    lemma79PMFENNExpectation mu (Event.indicator fun _ => 1) =
      mu.toOuterMeasure Event := by
  classical
  unfold lemma79PMFENNExpectation
  rw [PMF.toOuterMeasure_apply]
  apply tsum_congr
  intro omega
  by_cases hmem : omega ∈ Event <;>
    simp [Set.indicator, hmem]

theorem lemma79_pmfENNExpectation_bind_pair_prefix_mul_le_const_mul
    {Pre Tail : Type*} (pi : PMF Pre) (tau : PMF Tail)
    (prefixWeight : Pre -> ENNReal) (future : Pre -> Tail -> ENNReal)
    (C : ENNReal)
    (hfuture :
      ∀ pre, lemma79PMFENNExpectation tau (future pre) ≤ C) :
    lemma79PMFENNExpectation
        (pi.bind fun pre => tau.map fun tail => (pre, tail))
        (fun pair => prefixWeight pair.1 * future pair.1 pair.2) ≤
      C * lemma79PMFENNExpectation pi prefixWeight := by
  calc
    lemma79PMFENNExpectation
        (pi.bind fun pre => tau.map fun tail => (pre, tail))
        (fun pair => prefixWeight pair.1 * future pair.1 pair.2) ≤
        lemma79PMFENNExpectation pi (fun pre => prefixWeight pre * C) :=
      lemma79_pmfENNExpectation_bind_pair_prefix_mul_le
        pi tau prefixWeight future C hfuture
    _ = lemma79PMFENNExpectation pi prefixWeight * C :=
      lemma79PMFENNExpectation_mul_const pi prefixWeight C
    _ = C * lemma79PMFENNExpectation pi prefixWeight := mul_comm _ _

theorem lemma79_rawHoldFirstPassageFixedTailSplit_weightedExpectation_le
    (J : ℕ) (start : TaoSection7RenewalPoint) (gap : ℕ)
    (prefixWeight : List TaoSection7RenewalPoint -> ENNReal)
    (future : TaoSection7RenewalPoint ->
      List TaoSection7RenewalPoint -> ENNReal)
    (C : ENNReal)
    (hfuture :
      ∀ endpoint,
        lemma79PMFENNExpectation
          (taoSection7HoldListPMF J) (future endpoint) ≤ C) :
    lemma79PMFENNExpectation
        (lemma79RawHoldFirstPassageFixedTailSplitPMF
          (gap + 1 + J) J start gap)
        (fun pair =>
          prefixWeight pair.1 *
            future
              (taoSection7RenewalPathPoint start pair.1 pair.1.length)
              pair.2) ≤
      C * lemma79PMFENNExpectation
        (lemma79RawHoldFirstPassagePrefixPMF J start gap)
        prefixWeight := by
  rw [lemma79_rawHoldFirstPassageFixedTailSplitPMF_eq_bind]
  exact
    lemma79_pmfENNExpectation_bind_pair_prefix_mul_le_const_mul
      (lemma79RawHoldFirstPassagePrefixPMF J start gap)
      (taoSection7HoldListPMF J) prefixWeight
      (fun pre tail =>
        future (taoSection7RenewalPathPoint start pre pre.length) tail)
      C (fun pre =>
        hfuture (taoSection7RenewalPathPoint start pre pre.length))

def lemma79KeyAtom
    {Omega Key : Type*} (Parent : Set Omega) (key : Omega -> Key) (k : Key) :
    Set Omega :=
  {omega | omega ∈ Parent ∧ key omega = k}

theorem lemma79_pmfToOuterMeasure_partition_of_key
    {Omega Key : Type*} (mu : PMF Omega)
    (Parent : Set Omega) (key : Omega -> Key) :
    mu.toOuterMeasure Parent =
      ∑' k, mu.toOuterMeasure (lemma79KeyAtom Parent key k) := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc
    (∑' omega, Parent.indicator mu omega) =
        ∑' omega, ∑' k,
          (lemma79KeyAtom Parent key k).indicator mu omega := by
      apply tsum_congr
      intro omega
      by_cases hParent : omega ∈ Parent
      · rw [tsum_eq_single (key omega)]
        · simp [lemma79KeyAtom, hParent]
        · intro k hne
          have hkey_ne : key omega ≠ k := fun h => hne h.symm
          simp [lemma79KeyAtom, hParent, hkey_ne]
      · simp [lemma79KeyAtom, hParent]
    _ = ∑' k, ∑' omega,
        (lemma79KeyAtom Parent key k).indicator mu omega := by
      rw [tsum_comm]
    _ = ∑' k, mu.toOuterMeasure (lemma79KeyAtom Parent key k) := by
      apply tsum_congr
      intro k
      rw [PMF.toOuterMeasure_apply]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QPrefixFactor
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection7QPrefixFactor
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    TaoSection7RenewalPoint → List TaoSection7RenewalPoint → ℝ
  | _p, [] => 1
  | p, h :: hs =>
      taoSection7QWhiteFactor epsilon W p *
        taoSection7QPrefixFactor epsilon W (p + h) hs

@[simp] theorem taoSection7QPrefixFactor_nil
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QPrefixFactor epsilon W p [] = 1 :=
  rfl

@[simp] theorem taoSection7QPrefixFactor_cons
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p h : TaoSection7RenewalPoint) (hs : List TaoSection7RenewalPoint) :
    taoSection7QPrefixFactor epsilon W p (h :: hs) =
      taoSection7QWhiteFactor epsilon W p *
        taoSection7QPrefixFactor epsilon W (p + h) hs :=
  rfl

theorem taoSection7QPrefixFactor_nonneg
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    ∀ (p : TaoSection7RenewalPoint) (pre : List TaoSection7RenewalPoint),
      0 ≤ taoSection7QPrefixFactor epsilon W p pre := by
  intro p pre
  induction pre generalizing p with
  | nil => simp [taoSection7QPrefixFactor]
  | cons h hs ih =>
      rw [taoSection7QPrefixFactor_cons]
      exact mul_nonneg
        (taoSection7QWhiteFactor_nonneg epsilon W p) (ih (p + h))

theorem taoSection7QPrefixFactor_le_one
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) :
    ∀ (p : TaoSection7RenewalPoint) (pre : List TaoSection7RenewalPoint),
      taoSection7QPrefixFactor epsilon W p pre ≤ 1 := by
  intro p pre
  induction pre generalizing p with
  | nil => simp [taoSection7QPrefixFactor]
  | cons h hs ih =>
      rw [taoSection7QPrefixFactor_cons]
      calc
        taoSection7QWhiteFactor epsilon W p *
            taoSection7QPrefixFactor epsilon W (p + h) hs ≤
            taoSection7QWhiteFactor epsilon W p * 1 :=
          mul_le_mul_of_nonneg_left (ih (p + h))
            (taoSection7QWhiteFactor_nonneg epsilon W p)
        _ ≤ 1 := by
          simpa using taoSection7QWhiteFactor_le_one hepsilon W p

theorem taoSection7RenewalPathPoint_length_cons
    (p h : TaoSection7RenewalPoint) (hs : List TaoSection7RenewalPoint) :
    taoSection7RenewalPathPoint p (h :: hs) (h :: hs).length =
      taoSection7RenewalPathPoint (p + h) hs hs.length := by
  simp

theorem taoSection7QFinite_append_eq_prefixFactor_mul_endpoint
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    ∀ (p : TaoSection7RenewalPoint)
      (pre tail : List TaoSection7RenewalPoint),
      taoSection7QFinite epsilon W p (pre ++ tail) =
        taoSection7QPrefixFactor epsilon W p pre *
          taoSection7QFinite epsilon W
            (taoSection7RenewalPathPoint p pre pre.length) tail := by
  intro p pre
  induction pre generalizing p with
  | nil =>
      intro tail
      simp [taoSection7QPrefixFactor]
  | cons h hs ih =>
      intro tail
      rw [List.cons_append, taoSection7QFinite_cons,
        taoSection7QPrefixFactor_cons, ih (p + h) tail,
        taoSection7RenewalPathPoint_length_cons]
      ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QStoppedApprox
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable def taoSection7PMFExpectation
    {α : Type*} (p : PMF α) (F : α → ℝ) : ℝ :=
  ∑' x : α, (p x).toReal * F x

theorem taoSection7PMFExpectation_summable_of_bounded01
    {α : Type*} (p : PMF α) (F : α → ℝ)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) :
    Summable fun x : α => (p x).toReal * F x := by
  have hp : Summable fun x : α => (p x).toReal :=
    ENNReal.summable_toReal p.tsum_coe_ne_top
  exact Summable.of_nonneg_of_le
    (fun x => mul_nonneg ENNReal.toReal_nonneg (hF0 x))
    (fun x => by
      simpa using mul_le_mul_of_nonneg_left (hF1 x) ENNReal.toReal_nonneg)
    hp

noncomputable def taoSection7CanonicalFirstPassageStoppedApprox
    (J : ℕ) (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (start : TaoSection7RenewalPoint) (gap : ℕ) : ℝ :=
  ∑' pre : List TaoSection7RenewalPoint,
    (lemma77CanonicalFirstPassagePrefixPMF start gap pre).toReal *
      (taoSection7QPrefixFactor epsilon W start pre *
        taoSection7QFiniteTerminalOneApprox J epsilon W
          (taoSection7RenewalPathPoint start pre pre.length))

theorem taoSection7CanonicalFirstPassageStoppedApprox_eq_splitExpectation
    {J : ℕ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop)
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    taoSection7CanonicalFirstPassageStoppedApprox J epsilon W start gap =
      taoSection7PMFExpectation
        (lemma79RawHoldFirstPassageFixedTailSplitPMF
          (gap + 1 + J) J start gap)
        (fun pair =>
          taoSection7QFinite epsilon W start (pair.1 ++ pair.2)) := by
  let splitPMF := lemma79RawHoldFirstPassageFixedTailSplitPMF
    (gap + 1 + J) J start gap
  let prefixPMF := lemma77CanonicalFirstPassagePrefixPMF
    start gap
  let payload :
      List TaoSection7RenewalPoint × List TaoSection7RenewalPoint → ℝ :=
    fun pair => taoSection7QFinite epsilon W start (pair.1 ++ pair.2)
  have hpayload0 : ∀ pair, 0 ≤ payload pair := by
    intro pair
    exact taoSection7QFinite_nonneg epsilon W start (pair.1 ++ pair.2)
  have hpayload1 : ∀ pair, payload pair ≤ 1 := by
    intro pair
    exact taoSection7QFinite_le_one hepsilon W start (pair.1 ++ pair.2)
  have hpairSum : Summable fun pair =>
      (splitPMF pair).toReal * payload pair :=
    taoSection7PMFExpectation_summable_of_bounded01
      splitPMF payload hpayload0 hpayload1
  have hfiber : ∀ pre : List TaoSection7RenewalPoint,
      Summable fun tail : List TaoSection7RenewalPoint =>
        (splitPMF (pre, tail)).toReal * payload (pre, tail) := by
    intro pre
    have hinj : Function.Injective
        (fun tail : List TaoSection7RenewalPoint => (pre, tail)) := by
      intro x y hxy
      exact congrArg Prod.snd hxy
    simpa [Function.comp_apply] using! hpairSum.comp_injective hinj
  rw [taoSection7CanonicalFirstPassageStoppedApprox,
    taoSection7PMFExpectation]
  change
    (∑' pre : List TaoSection7RenewalPoint,
      (prefixPMF pre).toReal *
        (taoSection7QPrefixFactor epsilon W start pre *
          taoSection7QFiniteTerminalOneApprox J epsilon W
            (taoSection7RenewalPathPoint start pre pre.length))) =
      ∑' pair, (splitPMF pair).toReal * payload pair
  rw [hpairSum.tsum_prod' hfiber]
  apply tsum_congr
  intro pre
  have hsplit := lemma79_rawHoldFirstPassageFixedTailSplitPMF_eq_bind
    J start gap
  have hprefix := lemma79_rawHoldFirstPassagePrefixPMF_eq_canonical
    J start gap
  have hpoint : ∀ tail : List TaoSection7RenewalPoint,
      (splitPMF (pre, tail)).toReal =
        (prefixPMF pre).toReal * (taoSection7HoldListPMF J tail).toReal := by
    intro tail
    rw [show splitPMF =
        (lemma79RawHoldFirstPassagePrefixPMF J start gap).bind fun pre =>
          (taoSection7HoldListPMF J).map fun tail => (pre, tail) by
        simpa [splitPMF] using hsplit]
    rw [lemma79_prefixFreshTail_bind_apply, hprefix, ENNReal.toReal_mul]
  calc
    (prefixPMF pre).toReal *
        (taoSection7QPrefixFactor epsilon W start pre *
          taoSection7QFiniteTerminalOneApprox J epsilon W
            (taoSection7RenewalPathPoint start pre pre.length)) =
      ((prefixPMF pre).toReal *
        taoSection7QPrefixFactor epsilon W start pre) *
          (∑' tail : List TaoSection7RenewalPoint,
            (taoSection7HoldListPMF J tail).toReal *
              taoSection7QFinite epsilon W
                (taoSection7RenewalPathPoint start pre pre.length) tail) := by
      unfold taoSection7QFiniteTerminalOneApprox
      ring
    _ = ∑' tail : List TaoSection7RenewalPoint,
        ((prefixPMF pre).toReal *
          taoSection7QPrefixFactor epsilon W start pre) *
            ((taoSection7HoldListPMF J tail).toReal *
              taoSection7QFinite epsilon W
                (taoSection7RenewalPathPoint start pre pre.length) tail) := by
      rw [tsum_mul_left]
    _ = ∑' tail : List TaoSection7RenewalPoint,
        (splitPMF (pre, tail)).toReal * payload (pre, tail) := by
      apply tsum_congr
      intro tail
      simp only [payload]
      rw [hpoint tail,
        taoSection7QFinite_append_eq_prefixFactor_mul_endpoint]
      ring

theorem taoSection7CanonicalFirstPassageApprox_sandwich
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop)
    (start : TaoSection7RenewalPoint) (gap J : ℕ) :
    taoSection7QFiniteTerminalOneApprox (gap + 1 + J) epsilon W start ≤
        taoSection7CanonicalFirstPassageStoppedApprox J epsilon W start gap ∧
      taoSection7CanonicalFirstPassageStoppedApprox J epsilon W start gap ≤
        taoSection7QFiniteTerminalOneApprox J epsilon W start := by
  let B : ℕ := gap + 1
  let N : ℕ := B + J
  let rho := taoSection7HoldSourcePrefixListPMF N
  let decode : List (ℕ × List ℕ) → List TaoSection7RenewalPoint :=
    lemma79DecodeHoldSourcePrefixes
  let split : List (ℕ × List ℕ) →
      List TaoSection7RenewalPoint × List TaoSection7RenewalPoint :=
    fun src => lemma79VerticalFirstPassageFixedTailSplit J start gap (decode src)
  let fullPayload : List TaoSection7RenewalPoint → ℝ :=
    fun full => taoSection7QFinite epsilon W start full
  let splitPayload :
      List TaoSection7RenewalPoint × List TaoSection7RenewalPoint → ℝ :=
    fun pair => taoSection7QFinite epsilon W start (pair.1 ++ pair.2)
  let takePayload : List TaoSection7RenewalPoint → ℝ :=
    fun pre => taoSection7QFinite epsilon W start pre
  have hfull0 : ∀ full, 0 ≤ fullPayload full := by
    intro full
    exact taoSection7QFinite_nonneg epsilon W start full
  have hfull1 : ∀ full, fullPayload full ≤ 1 := by
    intro full
    exact taoSection7QFinite_le_one hepsilon W start full
  have hsplit0 : ∀ pair, 0 ≤ splitPayload pair := by
    intro pair
    exact taoSection7QFinite_nonneg epsilon W start (pair.1 ++ pair.2)
  have hsplit1 : ∀ pair, splitPayload pair ≤ 1 := by
    intro pair
    exact taoSection7QFinite_le_one hepsilon W start (pair.1 ++ pair.2)
  have htake0 : ∀ pre, 0 ≤ takePayload pre := by
    intro pre
    exact taoSection7QFinite_nonneg epsilon W start pre
  have htake1 : ∀ pre, takePayload pre ≤ 1 := by
    intro pre
    exact taoSection7QFinite_le_one hepsilon W start pre
  have hmapFull := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    rho decode fullPayload hfull0 hfull1
  have hmapSplit := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    rho split splitPayload hsplit0 hsplit1
  have hmapTake := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    rho (fun src => (decode src).take J) takePayload htake0 htake1
  have hdecodeLaw : rho.map decode = taoSection7HoldListPMF N := by
    simpa [rho, decode, N] using!
      taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq N
  have hsplitLaw : rho.map split =
      lemma79RawHoldFirstPassageFixedTailSplitPMF N J start gap := by
    rfl
  have htakeLaw : rho.map (fun src => (decode src).take J) =
      taoSection7HoldListPMF J := by
    apply taoSection7HoldSourcePrefixListPMF_map_take_holdPoint_eq_of_le
    dsimp [N, B]
    omega
  have hleftEq :
      taoSection7QFiniteTerminalOneApprox N epsilon W start =
        ∑' src : List (ℕ × List ℕ),
          (rho src).toReal * fullPayload (decode src) := by
    unfold taoSection7QFiniteTerminalOneApprox
    rw [← hdecodeLaw]
    exact hmapFull.2.2
  have hmiddleEq :
      taoSection7CanonicalFirstPassageStoppedApprox J epsilon W start gap =
        ∑' src : List (ℕ × List ℕ),
          (rho src).toReal * splitPayload (split src) := by
    rw [taoSection7CanonicalFirstPassageStoppedApprox_eq_splitExpectation
      hepsilon W start gap]
    unfold taoSection7PMFExpectation
    rw [← hsplitLaw]
    exact hmapSplit.2.2
  have hrightEq :
      taoSection7QFiniteTerminalOneApprox J epsilon W start =
        ∑' src : List (ℕ × List ℕ),
          (rho src).toReal * takePayload ((decode src).take J) := by
    unfold taoSection7QFiniteTerminalOneApprox
    rw [← htakeLaw]
    exact hmapTake.2.2
  have hpoint : ∀ src : List (ℕ × List ℕ),
      fullPayload (decode src) ≤ splitPayload (split src) ∧
        splitPayload (split src) ≤ takePayload ((decode src).take J) := by
    intro src
    let full := decode src
    let K := lemma79VerticalFirstPassageCut start gap full
    have hsplitList : (split src).1 ++ (split src).2 =
        full.take (K + J) := by
      dsimp [split, full, K]
      exact (List.take_add (l := full) (i := K) (j := J)).symm
    have hfullSplit : full =
        full.take (K + J) ++ full.drop (K + J) :=
      (List.take_append_drop (K + J) full).symm
    have htakeSplit : full.take (K + J) =
        full.take J ++ (full.drop J).take K := by
      rw [Nat.add_comm]
      exact List.take_add (l := full) (i := J) (j := K)
    constructor
    · dsimp [fullPayload, splitPayload]
      calc
        taoSection7QFinite epsilon W start (decode src) =
            taoSection7QFinite epsilon W start full := by rfl
        _ = taoSection7QFinite epsilon W start
            (full.take (K + J) ++ full.drop (K + J)) := by
          exact congrArg (taoSection7QFinite epsilon W start) hfullSplit
        _ ≤ taoSection7QFinite epsilon W start (full.take (K + J)) :=
          taoSection7QFinite_append_le_left hepsilon W start
            (full.take (K + J)) (full.drop (K + J))
        _ = taoSection7QFinite epsilon W start
            ((split src).1 ++ (split src).2) := by rw [hsplitList]
    · dsimp [splitPayload, takePayload]
      calc
        taoSection7QFinite epsilon W start ((split src).1 ++ (split src).2) =
            taoSection7QFinite epsilon W start (full.take (K + J)) := by
          rw [hsplitList]
        _ = taoSection7QFinite epsilon W start
            (full.take J ++ (full.drop J).take K) := by rw [htakeSplit]
        _ ≤ taoSection7QFinite epsilon W start (full.take J) :=
          taoSection7QFinite_append_le_left hepsilon W start
            (full.take J) ((full.drop J).take K)
        _ = taoSection7QFinite epsilon W start ((decode src).take J) := by rfl
  have hfullSum := hmapFull.2.1
  have hsplitSum := hmapSplit.2.1
  have htakeSum := hmapTake.2.1
  constructor
  · rw [show gap + 1 + J = N by rfl, hleftEq, hmiddleEq]
    exact hfullSum.tsum_le_tsum
      (fun src => mul_le_mul_of_nonneg_left (hpoint src).1 ENNReal.toReal_nonneg)
      hsplitSum
  · rw [hmiddleEq, hrightEq]
    exact hsplitSum.tsum_le_tsum
      (fun src => mul_le_mul_of_nonneg_left (hpoint src).2 ENNReal.toReal_nonneg)
      htakeSum

theorem taoSection7CanonicalFirstPassageStoppedApprox_tendsto_of_finiteLimit
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint → Prop}
    {Q : TaoSection7RenewalPoint → ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    Filter.Tendsto
      (fun J : ℕ =>
        taoSection7CanonicalFirstPassageStoppedApprox J epsilon W start gap)
      Filter.atTop (nhds (Q start)) := by
  have hleft : Filter.Tendsto
      (fun J : ℕ =>
        taoSection7QFiniteTerminalOneApprox (gap + 1 + J) epsilon W start)
      Filter.atTop (nhds (Q start)) := by
    have hshift := (hQ start).comp
      (Filter.tendsto_add_atTop_nat (gap + 1))
    convert hshift using 1
    funext J
    simp [Function.comp_apply, Nat.add_comm]
  exact Filter.Tendsto.squeeze hleft (hQ start)
    (fun J => (taoSection7CanonicalFirstPassageApprox_sandwich
      hepsilon W start gap J).1)
    (fun J => (taoSection7CanonicalFirstPassageApprox_sandwich
      hepsilon W start gap J).2)

noncomputable def taoSection7CanonicalFirstPassageStoppedExpectation
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (Q : TaoSection7RenewalPoint → ℝ)
    (start : TaoSection7RenewalPoint) (gap : ℕ) : ℝ :=
  ∑' pre : List TaoSection7RenewalPoint,
    (lemma77CanonicalFirstPassagePrefixPMF start gap pre).toReal *
      (taoSection7QPrefixFactor epsilon W start pre *
        Q (taoSection7RenewalPathPoint start pre pre.length))

theorem taoSection7CanonicalFirstPassageStoppedApprox_tendsto_expectation_of_finiteLimit
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint → Prop}
    {Q : TaoSection7RenewalPoint → ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    Filter.Tendsto
      (fun J : ℕ =>
        taoSection7CanonicalFirstPassageStoppedApprox J epsilon W start gap)
      Filter.atTop
      (nhds (taoSection7CanonicalFirstPassageStoppedExpectation
        epsilon W Q start gap)) := by
  let p := lemma77CanonicalFirstPassagePrefixPMF start gap
  have hpSum : Summable fun pre : List TaoSection7RenewalPoint =>
      (p pre).toReal := ENNReal.summable_toReal p.tsum_coe_ne_top
  unfold taoSection7CanonicalFirstPassageStoppedApprox
  unfold taoSection7CanonicalFirstPassageStoppedExpectation
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun pre : List TaoSection7RenewalPoint => (p pre).toReal)
    hpSum ?_ ?_
  · intro pre
    have htail := hQ (taoSection7RenewalPathPoint start pre pre.length)
    exact ((htail.const_mul
      (taoSection7QPrefixFactor epsilon W start pre)).const_mul
        (p pre).toReal)
  · exact Filter.Eventually.of_forall fun J pre => by
      have hmass0 : 0 ≤ (p pre).toReal := ENNReal.toReal_nonneg
      have hpref0 := taoSection7QPrefixFactor_nonneg epsilon W start pre
      have hpref1 := taoSection7QPrefixFactor_le_one hepsilon W start pre
      have htail0 := taoSection7QFiniteTerminalOneApprox_nonneg J epsilon W
        (taoSection7RenewalPathPoint start pre pre.length)
      have htail1 := taoSection7QFiniteTerminalOneApprox_le_one
        (K := J) hepsilon W
        (taoSection7RenewalPathPoint start pre pre.length)
      have hprod0 : 0 ≤ taoSection7QPrefixFactor epsilon W start pre *
          taoSection7QFiniteTerminalOneApprox J epsilon W
            (taoSection7RenewalPathPoint start pre pre.length) :=
        mul_nonneg hpref0 htail0
      have hprod1 : taoSection7QPrefixFactor epsilon W start pre *
          taoSection7QFiniteTerminalOneApprox J epsilon W
            (taoSection7RenewalPathPoint start pre pre.length) ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpref1) htail0,
          mul_nonneg hpref0 (sub_nonneg.mpr htail1)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmass0 hprod0)]
      simpa using mul_le_mul_of_nonneg_left hprod1 hmass0

theorem taoSection7ActualQ_eq_canonicalFirstPassageExpectation_of_finiteLimit
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint → Prop}
    {Q : TaoSection7RenewalPoint → ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    Q start = taoSection7CanonicalFirstPassageStoppedExpectation
      epsilon W Q start gap := by
  exact tendsto_nhds_unique
    (taoSection7CanonicalFirstPassageStoppedApprox_tendsto_of_finiteLimit
      hepsilon hQ start gap)
    (taoSection7CanonicalFirstPassageStoppedApprox_tendsto_expectation_of_finiteLimit
      hepsilon hQ start gap)

theorem taoSection7SourceActualQ_eq_canonicalFirstPassageExpectation
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    taoSection7SourceActualQ n xi epsilon start =
      taoSection7CanonicalFirstPassageStoppedExpectation epsilon
        (taoSection7SourceActualW n xi epsilon)
        (taoSection7SourceActualQ n xi epsilon) start gap := by
  exact taoSection7ActualQ_eq_canonicalFirstPassageExpectation_of_finiteLimit
    hepsilon (taoSection7SourceActualQ_finiteLimit hepsilon) start gap

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QStoppedEndpoint
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

theorem taoSection7CanonicalFirstPassagePrefixFactor_endpointPayload_le
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop)
    (start : TaoSection7RenewalPoint) (gap : ℕ)
    (F : ℕ × ℤ → ℝ)
    (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) :
    (∑' pre : List TaoSection7RenewalPoint,
      (lemma77CanonicalFirstPassagePrefixPMF start gap pre).toReal *
        (taoSection7QPrefixFactor epsilon W start pre *
          F (lemma77EndpointOfPrefix start pre))) ≤
      ∑' x : ℕ × ℤ,
        (lemma77CanonicalFirstPassageEndpointPMF start gap x).toReal * F x := by
  let p := lemma77CanonicalFirstPassagePrefixPMF start gap
  let f := lemma77EndpointOfPrefix start
  have htransport := pmf_map_weighted_tsum_toReal_eq_of_bounded01
    p f F hF0 hF1
  have hright : Summable fun pre : List TaoSection7RenewalPoint =>
      (p pre).toReal * F (f pre) := htransport.2.1
  have hpoint : ∀ pre : List TaoSection7RenewalPoint,
      (p pre).toReal *
          (taoSection7QPrefixFactor epsilon W start pre * F (f pre)) ≤
        (p pre).toReal * F (f pre) := by
    intro pre
    have hpref0 := taoSection7QPrefixFactor_nonneg epsilon W start pre
    have hpref1 := taoSection7QPrefixFactor_le_one hepsilon W start pre
    have hpayload :
        taoSection7QPrefixFactor epsilon W start pre * F (f pre) ≤
          F (f pre) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpref1) (hF0 (f pre))]
    exact mul_le_mul_of_nonneg_left hpayload ENNReal.toReal_nonneg
  have hleft : Summable fun pre : List TaoSection7RenewalPoint =>
      (p pre).toReal *
        (taoSection7QPrefixFactor epsilon W start pre * F (f pre)) :=
    Summable.of_nonneg_of_le
      (fun pre => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg
          (taoSection7QPrefixFactor_nonneg epsilon W start pre)
          (hF0 (f pre))))
      hpoint hright
  calc
    (∑' pre : List TaoSection7RenewalPoint,
      (lemma77CanonicalFirstPassagePrefixPMF start gap pre).toReal *
        (taoSection7QPrefixFactor epsilon W start pre *
          F (lemma77EndpointOfPrefix start pre))) =
        ∑' pre : List TaoSection7RenewalPoint,
          (p pre).toReal *
            (taoSection7QPrefixFactor epsilon W start pre * F (f pre)) := by
          rfl
    _ ≤ ∑' pre : List TaoSection7RenewalPoint,
        (p pre).toReal * F (f pre) := hleft.tsum_le_tsum hpoint hright
    _ = ∑' x : ℕ × ℤ,
        (lemma77CanonicalFirstPassageEndpointPMF start gap x).toReal * F x := by
          simpa [p, f, lemma77CanonicalFirstPassageEndpointPMF] using
            htransport.2.2.symm

theorem taoSection7SourceActualQ_le_canonicalFirstPassageEndpointExpectation
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (start : TaoSection7RenewalPoint) (gap : ℕ) :
    taoSection7SourceActualQ n xi epsilon start ≤
      ∑' x : ℕ × ℤ,
        (lemma77CanonicalFirstPassageEndpointPMF start gap x).toReal *
          taoSection7SourceActualQ n xi epsilon
            (lemma77RenewalPointOfRelativeEndpoint start x) := by
  have hQ := taoSection7SourceActualQ_bounded01
    (n := n) (xi := xi) hepsilon
  rw [taoSection7SourceActualQ_eq_canonicalFirstPassageExpectation
    hepsilon start gap]
  unfold taoSection7CanonicalFirstPassageStoppedExpectation
  simpa [lemma77RenewalPointOfRelativeEndpoint_endpointOfPrefix] using
    (taoSection7CanonicalFirstPassagePrefixFactor_endpointPayload_le
      hepsilon (taoSection7SourceActualW n xi epsilon) start gap
      (fun x => taoSection7SourceActualQ n xi epsilon
        (lemma77RenewalPointOfRelativeEndpoint start x))
      (fun x => (hQ (lemma77RenewalPointOfRelativeEndpoint start x)).1)
      (fun x => (hQ (lemma77RenewalPointOfRelativeEndpoint start x)).2))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case2Expectation
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

theorem pmf_expectation_le_mul_sub_eventMass_of_branch_bounds
    {alpha : Type*} (p : PMF alpha) (E : Set alpha)
    (F g : alpha → ℝ) {C d c : ℝ}
    (hF0 : ∀ x, 0 ≤ F x)
    (hC0 : 0 ≤ C)
    (hc0 : 0 ≤ c)
    (hdiscount : Real.exp (-d) ≤ 1 - c)
    (hg0 : ∀ x, 0 ≤ g x)
    (hsum : Summable fun x => (p x).toReal * Real.exp (g x))
    (hordinary : ∀ x, p x ≠ 0 → F x ≤ C * Real.exp (g x))
    (hlocalized : ∀ x, p x ≠ 0 → x ∈ E →
      F x ≤ C * (Real.exp (-d) * Real.exp (g x))) :
    (∑' x, (p x).toReal * F x) ≤
      C * ((∑' x, (p x).toReal * Real.exp (g x)) -
        c * (p.toOuterMeasure E).toReal) := by
  classical
  let discounted : alpha → ℝ := fun x =>
    (p x).toReal *
      (Real.exp (-(d * E.indicator (fun _ => (1 : ℝ)) x)) *
        Real.exp (g x))
  let base : alpha → ℝ := fun x => (p x).toReal * Real.exp (g x)
  have hdiscount_le_one : Real.exp (-d) ≤ 1 :=
    hdiscount.trans (sub_le_self 1 hc0)
  have hdiscounted0 : ∀ x, 0 ≤ discounted x := by
    intro x
    dsimp [discounted]
    positivity
  have hdiscounted_le : ∀ x, discounted x ≤ base x := by
    intro x
    dsimp [discounted, base]
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, mul_one]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact mul_le_of_le_one_left (Real.exp_nonneg _) hdiscount_le_one
    · simp [Set.indicator, hx]
  have hdiscountedSum : Summable discounted :=
    Summable.of_nonneg_of_le hdiscounted0 hdiscounted_le (by
      simpa [base] using hsum)
  have hmajor : ∀ x,
      (p x).toReal * F x ≤ C * discounted x := by
    intro x
    by_cases hp : p x = 0
    · simp [hp, discounted]
    · have hbranch : F x ≤ C *
          (Real.exp (-(d * E.indicator (fun _ => (1 : ℝ)) x)) *
            Real.exp (g x)) := by
        by_cases hx : x ∈ E
        · have hloc := hlocalized x hp hx
          simpa [Set.indicator, hx] using hloc
        · have hord := hordinary x hp
          simpa [Set.indicator, hx] using hord
      calc
        (p x).toReal * F x ≤ (p x).toReal *
            (C * (Real.exp
              (-(d * E.indicator (fun _ => (1 : ℝ)) x)) *
                Real.exp (g x))) :=
          mul_le_mul_of_nonneg_left hbranch ENNReal.toReal_nonneg
        _ = C * discounted x := by
          dsimp [discounted]
          ring
  have hactualSum : Summable fun x => (p x).toReal * F x :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (hF0 x)) hmajor
      (hdiscountedSum.mul_left C)
  have hdiscBound := pmf_discounted_exp_expectation_le_sub_eventMass
    p E g hc0 hdiscount hg0 hsum
  calc
    (∑' x, (p x).toReal * F x) ≤
        ∑' x, C * discounted x :=
      hactualSum.tsum_le_tsum hmajor (hdiscountedSum.mul_left C)
    _ = C * ∑' x, discounted x := by rw [tsum_mul_left]
    _ ≤ C * ((∑' x, (p x).toReal * Real.exp (g x)) -
          c * (p.toOuterMeasure E).toReal) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      simpa [discounted] using hdiscBound

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3EStarSupportProducer
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

structure TaoSection7Lemma710Constants where
  C710 : ℝ
  c710 : ℝ
  C710_nonneg : 0 ≤ C710
  c710_pos : 0 < c710

structure TaoSection7Case3BaseKcutAdmissibilitySchedule
    (allowed : Finset ℕ) (base m Kcut : ℕ) : Prop where
  base_ge_four : 4 ≤ base
  p_range :
    ∀ p, p ∈ allowed →
      (p : ℝ) ≤ Real.rpow (m : ℝ) ((1 : ℝ) / 10)
  bound_pos :
    ∀ p, p ∈ allowed →
      1 ≤ taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p
  bound_le_m :
    ∀ p, p ∈ allowed →
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p ≤
        Real.rpow (m : ℝ) ((2 : ℝ) / 5)

theorem TaoSection7Case3BaseKcutAdmissibilitySchedule.admissible
    {allowed : Finset ℕ} {base m Kcut p : ℕ}
    (h : TaoSection7Case3BaseKcutAdmissibilitySchedule allowed base m Kcut)
    (hp : p ∈ allowed) :
    TaoSection7Case3EStarUsedOffsetAdmissible m p
      (taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p) :=
  ⟨h.p_range p hp, h.bound_pos p hp, h.bound_le_m p hp⟩

theorem taoSection7Case3LargeTriangleBoundWithBase_mono_p
    {base : ℝ} (hbase : 0 ≤ base) (Kcut : ℕ) :
    Monotone (taoSection7Case3LargeTriangleBoundWithBase base Kcut) := by
  intro p q hpq
  dsimp [taoSection7Case3LargeTriangleBoundWithBase]
  gcongr

theorem taoSection7Case3LargeTriangleBoundWithBase_one_le
    {base : ℕ} (hbase : 1 ≤ base) (Kcut p : ℕ) :
    1 ≤ taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p := by
  dsimp [taoSection7Case3LargeTriangleBoundWithBase]
  have hbase_real : (1 : ℝ) ≤ (base : ℝ) := by
    exact_mod_cast hbase
  have hpow : (1 : ℝ) ≤ (base : ℝ) ^ Kcut := one_le_pow₀ hbase_real
  have hp_nonneg : 0 ≤ (p : ℝ) := by
    exact_mod_cast Nat.zero_le p
  have honep : (1 : ℝ) ≤ 1 + (p : ℝ) := by
    nlinarith
  have hcube : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 3 := one_le_pow₀ honep
  have hpow_nonneg : 0 ≤ (base : ℝ) ^ Kcut := le_trans zero_le_one hpow
  have hmul :
      (1 : ℝ) * 1 ≤ (base : ℝ) ^ Kcut * (1 + (p : ℝ)) ^ 3 :=
    mul_le_mul hpow hcube zero_le_one hpow_nonneg
  simpa using hmul

structure TaoSection7Case3BaseKcutAllowedCapAdmissibility
    (allowed : Finset ℕ) (base m Kcut Pmax : ℕ) : Prop where
  base_ge_four : 4 ≤ base
  allowed_le_Pmax : ∀ p, p ∈ allowed → p ≤ Pmax
  Pmax_range :
    (Pmax : ℝ) ≤ Real.rpow (m : ℝ) ((1 : ℝ) / 10)
  bound_le_m_at_Pmax :
    taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut Pmax ≤
      Real.rpow (m : ℝ) ((2 : ℝ) / 5)

theorem TaoSection7Case3BaseKcutAllowedCapAdmissibility.to_admissibilitySchedule
    {allowed : Finset ℕ} {base m Kcut Pmax : ℕ}
    (h :
      TaoSection7Case3BaseKcutAllowedCapAdmissibility
        allowed base m Kcut Pmax) :
    TaoSection7Case3BaseKcutAdmissibilitySchedule allowed base m Kcut where
  base_ge_four := h.base_ge_four
  p_range := by
    intro p hp
    have hp_le_Pmax : (p : ℝ) ≤ (Pmax : ℝ) := by
      exact_mod_cast h.allowed_le_Pmax p hp
    exact hp_le_Pmax.trans h.Pmax_range
  bound_pos := by
    intro p _hp
    have hbase_one : 1 ≤ base :=
      le_trans (by norm_num : 1 ≤ 4) h.base_ge_four
    exact
      taoSection7Case3LargeTriangleBoundWithBase_one_le
        (base := base) hbase_one Kcut p
  bound_le_m := by
    intro p hp
    have hbase_nonneg : 0 ≤ (base : ℝ) := by
      exact_mod_cast Nat.zero_le base
    exact
      ((taoSection7Case3LargeTriangleBoundWithBase_mono_p
          (base := (base : ℝ)) hbase_nonneg Kcut)
        (h.allowed_le_Pmax p hp)).trans h.bound_le_m_at_Pmax

end

end Tao

end Erdos1135
end
