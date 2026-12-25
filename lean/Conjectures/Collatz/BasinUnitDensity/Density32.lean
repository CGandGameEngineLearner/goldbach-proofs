import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Collatz.BasinUnitDensity.Density31

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCase2Threshold
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open scoped BigOperators

noncomputable section

theorem explicitRenewal_localized_room {B C m s r : ℕ}
    (hm : 2 * (C + B ^ 2 + 1) + 4 ≤ m)
    (hs : (s : ℝ) ≤ taoSection7Prop78BoundaryThreshold m)
    (hh : |lemma77CenteredHorizontalDisplacement s r| <
      (B : ℝ) * Real.sqrt (1 + (s : ℝ))) :
    r < m ∧ C ≤ m - r := by
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
  have hlog : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hm4
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    norm_num at h2 h
    linarith
  have hlinear : 2 * (C + B ^ 2 + 1) ≤ m := by omega
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlogSq : (1 : ℝ) ≤ Real.log (m : ℝ) ^ 2 := by nlinarith
  have hthreshold : taoSection7Prop78BoundaryThreshold m ≤ (m : ℝ) := by
    unfold taoSection7Prop78BoundaryThreshold
    exact div_le_self hm0 hlogSq
  have hsm : (s : ℝ) ≤ m := hs.trans hthreshold
  have hcenter : (r : ℝ) - (s : ℝ) / 4 <
      (B : ℝ) * Real.sqrt (1 + (s : ℝ)) :=
    (le_abs_self _).trans_lt (by simpa [lemma77CenteredHorizontalDisplacement] using hh)
  have hsqrtSq : Real.sqrt (1 + (s : ℝ)) ^ 2 = 1 + (s : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrtBound : (B : ℝ) * Real.sqrt (1 + (s : ℝ)) ≤
      (1 + (s : ℝ)) / 4 + (B : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (1 + (s : ℝ)) - 2 * (B : ℝ))]
  have hrUpper : (r : ℝ) < (m : ℝ) / 2 + (B : ℝ) ^ 2 + 1 / 4 := by nlinarith
  have hlinearReal : 2 * ((C : ℝ) + (B : ℝ) ^ 2 + 1) ≤ m := by exact_mod_cast hlinear
  have hroomReal : (r + C : ℕ) < (m : ℝ) := by push_cast; nlinarith
  have hroom : r + C < m := by exact_mod_cast hroomReal
  omega

def explicitRenewalCase2PointThreshold (A B E : ℕ) : ℕ :=
  2 * (explicitRenewalCase1Threshold A E + B ^ 2 + 1) + 4

theorem explicitRenewal_case2_localized {A B E n m s : ℕ}
    {xi : ZMod (3 ^ n)} (hactive : TaoSection7Prop78ActiveCoverData n xi (explicitRenewalEpsilon E))
    (hm : explicitRenewalCase2PointThreshold A B E ≤ m)
    {Delta : TaoSection7Triangle} (hDelta : Delta ∈ hactive.family)
    {start : TaoSection7RenewalPoint} {r : ℕ+} {ell : ℤ}
    (hboundary : taoSection7QmBoundary (n / 2) m start)
    (hstart : Delta.Mem start.toPoint) (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ))
    (hnear : (s : ℝ) ≤ taoSection7Prop78BoundaryThreshold m)
    (hlocalized : ((r : ℕ), ell) ∈ lemma77CanonicalLocalizedEndpointEvent s B)
    (hne : lemma77CanonicalFirstPassageEndpointPMF start s ((r : ℕ), ell) ≠ 0)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2) :
    taoSection7SourceActualQ n xi (explicitRenewalEpsilon E)
        (lemma77RenewalPointOfRelativeEndpoint start ((r : ℕ), ell)) ≤
      Real.exp (-((explicitRenewalEpsilon E) ^ 3 / 2)) * taoSection7Case1InvPow A m r *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi (explicitRenewalEpsilon E) := by
  let endpoint := lemma77RenewalPointOfRelativeEndpoint start ((r : ℕ), ell)
  have hj : (endpoint.j : ℕ) = (start.j : ℕ) + (r : ℕ) := by simp [endpoint]
  have heps : 0 < explicitRenewalEpsilon E := by unfold explicitRenewalEpsilon; positivity
  have hroom := explicitRenewal_localized_room hm hnear hlocalized.1
  have hlocalBoundary : taoSection7QmBoundary (n / 2) (m - (r : ℕ)) endpoint :=
    taoSection7QmBoundary_of_horizontalAdvance hboundary hj hroom.1
  have hDomain := taoSection7QmBoundary_toPoint_sourceDomain hlocalBoundary
  have hwhite : taoSection7SourceActualW n xi (explicitRenewalEpsilon E) endpoint :=
    taoSection7SourceActualW_of_localizedEndpoint_activeCover hactive hDelta hstart hdepth
      hlocalized (lemma77CanonicalFirstPassageEndpointPMF_nonzero_support hne).2 hDomain hcollar
  have hdiscount := explicitRenewal_case1_halfDiscount hroom.2 hlocalBoundary hwhite
  have hmono := taoSection7SourceActualQmAtCutoff_mono_of_le
    (n := n) (A := A) (xi := xi) heps.le (show m - (r : ℕ) - 1 ≤ m - 1 by omega)
  have hfactor : 0 ≤ Real.exp (-((explicitRenewalEpsilon E) ^ 3 / 2)) *
      (((m - (r : ℕ) : ℕ) : ℝ) ^ A)⁻¹ := by positivity
  have hbound := hdiscount.trans (mul_le_mul_of_nonneg_left hmono hfactor)
  have hmax : max (m - (r : ℕ)) 1 = m - (r : ℕ) := by omega
  simpa only [taoSection7Case1InvPow, hmax, ← inv_pow] using hbound

def explicitRenewalCase2Threshold (A B E : ℕ) : ℕ :=
  max (explicitRenewalCase2PointThreshold A B E)
    (max (explicitRenewalCase2MomentThreshold A E) 2)

theorem explicitRenewal_case2_endpointExpectation (A B E : ℕ)
    (hA : 1 ≤ A)
    (hmass : ∀ start s, (1 / 2 : ℝ) ≤
      ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
        (lemma77CanonicalLocalizedEndpointEvent s B)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2) :
    ∀ n : ℕ, ∀ xi : ZMod (3 ^ n),
      ∀ hactive : TaoSection7Prop78ActiveCoverData n xi (explicitRenewalEpsilon E),
      ∀ m ≥ explicitRenewalCase2Threshold A B E,
      ∀ Delta : TaoSection7Triangle, Delta ∈ hactive.family →
      ∀ start : TaoSection7RenewalPoint, ∀ s : ℕ,
        taoSection7QmBoundary (n / 2) m start →
        Delta.Mem start.toPoint →
        Delta.verticalDepth start.toPoint = (s : ℤ) →
        (s : ℝ) ≤ taoSection7Prop78BoundaryThreshold m →
        (∑' x : ℕ × ℤ,
          (lemma77CanonicalFirstPassageEndpointPMF start s x).toReal *
            taoSection7SourceActualQ n xi (explicitRenewalEpsilon E)
              (lemma77RenewalPointOfRelativeEndpoint start x)) ≤
          ((m : ℝ)⁻¹ ^ A) *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi (explicitRenewalEpsilon E) := by
  let epsilon := explicitRenewalEpsilon E
  have hepsilon : 0 < epsilon := by dsimp [epsilon, explicitRenewalEpsilon]; positivity
  have hepsilon1 : epsilon ≤ 1 := by
    dsimp [epsilon, explicitRenewalEpsilon]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  intro n xi hactive m hm Delta hDelta start s hboundary hstart hdepth hnear
  have hmPoint : explicitRenewalCase2PointThreshold A B E ≤ m :=
    (le_max_left _ _).trans hm
  have hmMgf : explicitRenewalCase2MomentThreshold A E ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm2 : 2 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hscalar := explicitRenewal_case2_mgf hA hmMgf s hnear
  let p := lemma77CanonicalFirstPassageEndpointPMF start s
  let E := lemma77CanonicalLocalizedEndpointEvent s B
  let t := taoSection7Case1Rate A m
  let Qprev := taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon
  let Cbase := ((m : ℝ)⁻¹ ^ A) * Qprev
  let F : ℕ × ℤ → ℝ := fun x =>
    taoSection7SourceActualQ n xi epsilon
      (lemma77RenewalPointOfRelativeEndpoint start x)
  let g : ℕ × ℤ → ℝ := fun x => t * (x.1 : ℝ)
  have hQprev0 : 0 ≤ Qprev := by
    exact taoSection7SourceActualQmAtCutoff_nonneg hepsilon.le
  have hCbase0 : 0 ≤ Cbase := by
    dsimp [Cbase]
    positivity
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    exact taoSection7SourceActualQ_nonneg hepsilon.le _
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    dsimp [g, t]
    exact mul_nonneg hscalar.1 (by positivity)
  have hendpointMgf :=
    lemma77CanonicalFirstPassageEndpointPMF_horizontalExpMoment_le
      start s hscalar.1 hscalar.2.1
  have hordinary : ∀ x, p x ≠ 0 →
      F x ≤ Cbase * Real.exp (g x) := by
    rintro ⟨r, ell⟩ hne
    have hr := (lemma77CanonicalFirstPassageEndpointPMF_nonzero_support hne).1
    let rpos : ℕ+ := ⟨r, hr⟩
    have hQ :=
      taoSection7SourceActualQ_relativeEndpoint_le_case1InvPow_mul_qmPrev
        hepsilon.le (A := A) (xi := xi) hboundary (r := rpos) (ell := ell)
    have hinv := taoSection7Case1InvPow_le_expEnvelope A m rpos hm2
    calc
      F (r, ell) ≤ taoSection7Case1InvPow A m rpos * Qprev := hQ
      _ ≤ (((m : ℝ)⁻¹ ^ A) * Real.exp (t * (r : ℝ))) * Qprev :=
        mul_le_mul_of_nonneg_right hinv hQprev0
      _ = Cbase * Real.exp (g (r, ell)) := by
        dsimp [Cbase, g, t, Qprev, F, rpos]
        ring
  have hlocalized : ∀ x, p x ≠ 0 → x ∈ E →
      F x ≤ Cbase *
        (Real.exp (-(epsilon ^ 3 / 2)) * Real.exp (g x)) := by
    rintro ⟨r, ell⟩ hne hmem
    have hr := (lemma77CanonicalFirstPassageEndpointPMF_nonzero_support hne).1
    let rpos : ℕ+ := ⟨r, hr⟩
    have hQ := explicitRenewal_case2_localized (r := rpos) (ell := ell) hactive hmPoint hDelta
      hboundary hstart hdepth hnear hmem hne hcollar
    have hinv := taoSection7Case1InvPow_le_expEnvelope A m rpos hm2
    calc
      F (r, ell) ≤ Real.exp (-(epsilon ^ 3 / 2)) *
          taoSection7Case1InvPow A m rpos * Qprev := hQ
      _ ≤ Real.exp (-(epsilon ^ 3 / 2)) *
          ((((m : ℝ)⁻¹ ^ A) * Real.exp (t * (r : ℝ))) * Qprev) := by
        have hleft := mul_le_mul_of_nonneg_left hinv
          (Real.exp_nonneg (-(epsilon ^ 3 / 2)))
        have hright := mul_le_mul_of_nonneg_right hleft hQprev0
        simpa [mul_assoc] using! hright
      _ = Cbase *
          (Real.exp (-(epsilon ^ 3 / 2)) * Real.exp (g (r, ell))) := by
        dsimp [Cbase, g, t, Qprev, F, rpos]
        ring
  have hraw := pmf_expectation_le_mul_sub_eventMass_of_branch_bounds
    p E F g hF0 hCbase0 (show 0 ≤ epsilon ^ 3 / 4 by positivity)
    (taoSection7Prop78_exp_neg_epsilon_cube_half_le hepsilon.le hepsilon1)
    hg0 (by simpa [p, g, t] using hendpointMgf.1)
    hordinary hlocalized
  have hbracket :
      (∑' x, (p x).toReal * Real.exp (g x)) -
          epsilon ^ 3 / 4 * (p.toOuterMeasure E).toReal ≤ 1 := by
    have hbase :
        (∑' x, (p x).toReal * Real.exp (g x)) ≤
          taoSection7Geom4ExpMoment t ^ (s + 1) := by
      simpa [p, g, t] using hendpointMgf.2
    have hmass' : (1 / 2 : ℝ) ≤ (p.toOuterMeasure E).toReal := by
      simpa [p, E] using hmass start s
    have hepsilonCube0 : 0 ≤ epsilon ^ 3 := by positivity
    nlinarith [hscalar.2.2]
  calc
    (∑' x : ℕ × ℤ, (p x).toReal * F x) ≤
        Cbase * ((∑' x, (p x).toReal * Real.exp (g x)) -
          epsilon ^ 3 / 4 * (p.toOuterMeasure E).toReal) := hraw
    _ ≤ Cbase * 1 := mul_le_mul_of_nonneg_left hbracket hCbase0
    _ = ((m : ℝ)⁻¹ ^ A) *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
      simp [Cbase, Qprev]

theorem explicitRenewal_case2_nearTop (A B E : ℕ)
    (hA : 1 ≤ A)
    (hmass : ∀ start s, (1 / 2 : ℝ) ≤
      ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
        (lemma77CanonicalLocalizedEndpointEvent s B)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2) :
    ∀ n : ℕ, ∀ xi : ZMod (3 ^ n),
      ∀ hactive : TaoSection7Prop78ActiveCoverData n xi (explicitRenewalEpsilon E),
      ∀ m ≥ explicitRenewalCase2Threshold A B E, ∀ start : TaoSection7RenewalPoint,
        taoSection7QmBoundary (n / 2) m start →
        TaoSection7QmBoundaryNearTop (taoSection7Prop78BoundaryThreshold m) hactive.family start →
        taoSection7SourceActualQ n xi (explicitRenewalEpsilon E) start ≤
          ((m : ℝ) ^ A)⁻¹ *
            taoSection7SourceActualQmAtCutoff n A (m - 1) xi (explicitRenewalEpsilon E) := by
  let epsilon := explicitRenewalEpsilon E
  have hepsilon : 0 < epsilon := by dsimp [epsilon, explicitRenewalEpsilon]; positivity
  have hC := explicitRenewal_case2_endpointExpectation A B E hA hmass hcollar
  intro n xi hactive m hm start hboundary hnear
  rcases hnear with ⟨Delta, hDelta, hstart, hdepthNear⟩
  have hdepth0 : 0 ≤ Delta.verticalDepth start.toPoint :=
    TaoSection7Triangle.verticalDepth_nonneg_of_mem hstart
  let s : ℕ := (Delta.verticalDepth start.toPoint).toNat
  have hdepth :
      Delta.verticalDepth start.toPoint = (s : ℤ) := by
    exact (Int.toNat_of_nonneg hdepth0).symm
  have hsNear : (s : ℝ) ≤ taoSection7Prop78BoundaryThreshold m := by
    rw [hdepth] at hdepthNear
    simpa using hdepthNear
  have hexpect := hC n xi hactive m hm Delta hDelta start s
    hboundary hstart hdepth hsNear
  calc
    taoSection7SourceActualQ n xi epsilon start ≤
        ∑' x : ℕ × ℤ,
          (lemma77CanonicalFirstPassageEndpointPMF start s x).toReal *
            taoSection7SourceActualQ n xi epsilon
              (lemma77RenewalPointOfRelativeEndpoint start x) :=
      taoSection7SourceActualQ_le_canonicalFirstPassageEndpointExpectation
        hepsilon.le start s
    _ ≤ ((m : ℝ)⁻¹ ^ A) *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := hexpect
    _ = ((m : ℝ) ^ A)⁻¹ *
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon := by
      rw [inv_pow]

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCase3Scale
section
namespace Erdos1135.ND.PositiveDensity

open Tao

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

def explicitRenewalCase3ScaleThreshold
    {constants : TaoSection7Lemma710Constants} {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon) (S0 : ℕ) : ℕ :=
  2 + fixed.P + fixed.Pmax ^ 10 +
    (8 ^ (4 * fixed.Aweight) * (1 + fixed.Pmax) ^ 3) ^ 3 + (100 * S0) ^ 2

private theorem root_le_of_pow_le {x y : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hk : 0 < k) (h : x ^ k ≤ y) :
    x ≤ y ^ ((1 : ℝ) / k) := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have ht := Real.rpow_le_rpow (pow_nonneg hx _) h
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hkp.le)
  rw [← Real.rpow_natCast_mul hx] at ht
  simpa [ne_of_gt hkp] using ht

theorem explicitRenewal_case3_scale
    {constants : TaoSection7Lemma710Constants} {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon)
    (S0 m : ℕ) (hm : explicitRenewalCase3ScaleThreshold fixed S0 ≤ m) :
    TaoSection7Case3EventualScaleFacts fixed S0 m := by
  have hm2 : 2 ≤ m := by unfold explicitRenewalCase3ScaleThreshold at hm; omega
  have hP : fixed.P ≤ m := by unfold explicitRenewalCase3ScaleThreshold at hm; omega
  have hPmax : fixed.Pmax ^ 10 ≤ m := by
    unfold explicitRenewalCase3ScaleThreshold at hm; omega
  have hV : (8 ^ (4 * fixed.Aweight) * (1 + fixed.Pmax) ^ 3) ^ 3 ≤ m := by
    unfold explicitRenewalCase3ScaleThreshold at hm; omega
  have hS : (100 * S0) ^ 2 ≤ m := by
    unfold explicitRenewalCase3ScaleThreshold at hm; omega
  have hmOne : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmPos : (0 : ℝ) < m := lt_trans (by norm_num) hmOne
  have hPmaxReal : (fixed.Pmax : ℝ) ^ 10 ≤ m := by exact_mod_cast hPmax
  have hVReal : ((8 : ℝ) ^ (4 * fixed.Aweight) * (1 + (fixed.Pmax : ℝ)) ^ 3) ^ 3 ≤ m := by
    exact_mod_cast hV
  have hSReal : (100 * (S0 : ℝ)) ^ 2 ≤ m := by exact_mod_cast hS
  have hSroot := root_le_of_pow_le (by positivity : 0 ≤ 100 * (S0 : ℝ))
    (by norm_num : 0 < (2 : ℕ)) hSReal
  have hSpower : 100 * (S0 : ℝ) ≤ (m : ℝ) ^ (4 / 5 : ℝ) :=
    hSroot.trans (Real.rpow_le_rpow_of_exponent_le hmOne.le (by norm_num))
  have hlog := lemma79_log_sq_le_hundred_mul_rpow_one_fifth hmOne.le
  have hprod : (m : ℝ) ^ (4 / 5 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) = m := by
    rw [← Real.rpow_add hmPos]
    norm_num
  have hcross : (S0 : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤ m := by
    calc
      (S0 : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
          (S0 : ℝ) * (100 * (m : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ = (100 * (S0 : ℝ)) * (m : ℝ) ^ (1 / 5 : ℝ) := by ring
      _ ≤ (m : ℝ) ^ (4 / 5 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hSpower (Real.rpow_nonneg hmPos.le _)
      _ = m := hprod
  refine ⟨hm2, hP, ?_, ?_, ?_⟩
  · exact root_le_of_pow_le (Nat.cast_nonneg _) (by norm_num) hPmaxReal
  · unfold taoSection7Case3LargeTriangleBoundWithBase
    exact (root_le_of_pow_le (by positivity) (by norm_num) hVReal).trans
      (Real.rpow_le_rpow_of_exponent_le hmOne.le (by norm_num))
  · unfold taoSection7Prop78BoundaryThreshold
    exact (le_div_iff₀ (pow_pos (Real.log_pos hmOne) 2)).mpr hcross

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalOuterBadJTail
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

theorem explicitRenewal_preHorizontalMargin :
    (1 / 320 : ℝ) ≤ (4 / 5 : ℝ) - (Real.log 9 / Real.log 2) / 4 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hp : (9 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 51 := by norm_num
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  have hr : Real.log 9 / Real.log 2 ≤ (51 / 16 : ℝ) := by
    apply (div_le_iff₀ hlog2).mpr
    norm_num at hl
    linarith
  linarith

theorem explicitRenewal_preHorizontalTail (J : ℕ)
    (entry : TaoSection7RenewalPoint) (gap m : ℕ) (hm : 1 ≤ m)
    (hgap : (gap : ℝ) ≤ (Real.log 9 / Real.log 2) * (m : ℝ)) :
    (lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure
      {atom | 4 * m ≤ 5 * atom.1.1} ≤
        ENNReal.ofReal ((2 : ℝ) ^ 55 * Real.exp (-(1 / 2 ^ 36 : ℝ) * m)) := by
  let eta : ℝ := 4 / 5 - (Real.log 9 / Real.log 2) / 4
  have he : (1 / 320 : ℝ) ≤ eta := explicitRenewal_preHorizontalMargin
  have he0 : 0 ≤ eta := le_trans (by norm_num) he
  have heSq : (1 / 320 : ℝ) ^ 2 ≤ eta ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
  have hquad := lemma79CanonicalPreHorizontalQuadraticRate_le hm hgap
  change (5 / 21 : ℝ) * eta ^ 2 * m ≤ (eta * m) ^ 2 / (1 + (gap : ℝ)) at hquad
  have hcg : (1 / 2 ^ 36 : ℝ) ≤ (1 / 32768 : ℝ) * (5 / 21 : ℝ) * eta ^ 2 := by
    norm_num at heSq ⊢
    nlinarith
  have hcl : (1 / 2 ^ 36 : ℝ) ≤ (1 / 256 : ℝ) * eta := by
    norm_num at he ⊢
    linarith
  have hgArg : (1 / 2 ^ 36 : ℝ) * m ≤
      (1 / 32768 : ℝ) * ((eta * m) ^ 2 / (1 + (gap : ℝ))) := by
    have h := mul_le_mul_of_nonneg_right hcg (Nat.cast_nonneg m)
    have hq := mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℝ) ≤ 1 / 32768)
    nlinarith
  have hlArg : (1 / 2 ^ 36 : ℝ) * m ≤ (1 / 256 : ℝ) * (eta * m) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcl (Nat.cast_nonneg m)
  have hg := Real.exp_le_exp.mpr (neg_le_neg hgArg)
  have hl := Real.exp_le_exp.mpr (neg_le_neg hlArg)
  have hbound : (2 : ℝ) ^ 54 *
      (Real.exp (-(1 / 32768 : ℝ) * ((eta * m) ^ 2 / (1 + (gap : ℝ)))) +
       Real.exp (-(1 / 256 : ℝ) * (eta * m))) ≤
      (2 : ℝ) ^ 55 * Real.exp (-(1 / 2 ^ 36 : ℝ) * m) := by
    simp only [neg_mul] at hg hl ⊢
    norm_num only at hg hl ⊢
    nlinarith
  let project : ((ℕ × ℤ) × List TaoSection7RenewalPoint) → ℕ := fun atom => atom.1.1
  have hsubset : {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint |
      4 * m ≤ 5 * atom.1.1} ⊆
      project ⁻¹' lemma77CanonicalHorizontalDeviationEvent gap (eta * m) := by
    intro atom ha
    exact lemma79CanonicalPreHorizontalEvent_subset_deviation hgap ha
  calc
    (lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure
        {atom | 4 * m ≤ 5 * atom.1.1} ≤
      (lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure
        (project ⁻¹' lemma77CanonicalHorizontalDeviationEvent gap (eta * m)) :=
      (lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure.mono hsubset
    _ = (lemma77CanonicalFirstPassageHorizontalPMF entry gap).toOuterMeasure
        (lemma77CanonicalHorizontalDeviationEvent gap (eta * m)) := by
      rw [← PMF.toOuterMeasure_map_apply]
      rw [show (lemma79CanonicalEndpointFreshPMF J entry gap).map project =
          lemma77CanonicalFirstPassageHorizontalPMF entry gap from
        lemma79CanonicalEndpointFreshPMF_map_horizontal_eq J entry gap]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 54 *
        (Real.exp (-(1 / 32768 : ℝ) * ((eta * m) ^ 2 / (1 + (gap : ℝ)))) +
         Real.exp (-(1 / 256 : ℝ) * (eta * m)))) :=
      explicitRenewal_horizontalTail entry gap (mul_nonneg he0 (Nat.cast_nonneg m))
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

theorem explicitRenewal_outerBadJ_tail {P J : ℕ} (hPJ : P ≤ J)
    (entry : TaoSection7RenewalPoint) (gap m : ℕ) (hm : 1 ≤ m)
    (hgap : (gap : ℝ) ≤ (Real.log 9 / Real.log 2) * (m : ℝ)) :
    ((lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure
      {atom | 9 * m ≤ 10 * (atom.1.1 + lemma77HoldPrefixHorizontalDelta P atom.2)}).toReal ≤
      ((2 : ℝ) ^ 55 + Real.exp ((P : ℝ) / 2)) *
        Real.exp (-(1 / 2 ^ 36 : ℝ) * m) := by
  let μ := lemma79CanonicalEndpointFreshPMF J entry gap
  let BadPre : Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
    {atom | 4 * m ≤ 5 * atom.1.1}
  let BadSuf : Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
    {atom | m ≤ 10 * lemma77HoldPrefixHorizontalDelta P atom.2}
  have hsubset : {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint |
      9 * m ≤ 10 * (atom.1.1 + lemma77HoldPrefixHorizontalDelta P atom.2)} ⊆
      BadPre ∪ BadSuf := by
    intro atom ha
    by_cases hp : 4 * m ≤ 5 * atom.1.1
    · exact Or.inl hp
    · right
      dsimp [BadSuf]
      simp only [Set.mem_ofPred_eq] at ha
      omega
  have hraw : μ.toOuterMeasure
      {atom | 9 * m ≤ 10 * (atom.1.1 + lemma77HoldPrefixHorizontalDelta P atom.2)} ≤
      μ.toOuterMeasure BadPre + μ.toOuterMeasure BadSuf := by
    calc
      _ ≤ μ.toOuterMeasure (BadPre ∪ BadSuf) := μ.toOuterMeasure.mono hsubset
      _ ≤ _ := MeasureTheory.measure_union_le BadPre BadSuf
  have hpre := explicitRenewal_preHorizontalTail J entry gap m hm hgap
  have hsuf := lemma79CanonicalEndpointFreshPMF_suffixHorizontalTail_outerMeasure_le hPJ entry gap m
  have hreal := ENNReal.toReal_mono (by
      simp only [ne_eq, ENNReal.add_eq_top, ENNReal.ofReal_ne_top, or_self, not_false_eq_true] : ENNReal.ofReal
      ((2 : ℝ) ^ 55 * Real.exp (-(1 / 2 ^ 36 : ℝ) * m)) +
      ENNReal.ofReal (Real.exp ((P : ℝ) / 2 - (m : ℝ) / 160)) ≠ ⊤)
    (hraw.trans (add_le_add hpre hsuf))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  have hExp : Real.exp ((P : ℝ) / 2 - (m : ℝ) / 160) ≤
      Real.exp ((P : ℝ) / 2) * Real.exp (-(1 / 2 ^ 36 : ℝ) * m) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hm0 := Nat.cast_nonneg (α := ℝ) m
    norm_num
    linarith
  change _ ≤ _ at hreal
  calc
    _ ≤ (2 : ℝ) ^ 55 * Real.exp (-(1 / 2 ^ 36 : ℝ) * m) +
        Real.exp ((P : ℝ) / 2 - (m : ℝ) / 160) := hreal
    _ ≤ (2 : ℝ) ^ 55 * Real.exp (-(1 / 2 ^ 36 : ℝ) * m) +
        Real.exp ((P : ℝ) / 2) * Real.exp (-(1 / 2 ^ 36 : ℝ) * m) := add_le_add le_rfl hExp
    _ = _ := by ring

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalOuterBadJAbsorption
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

def explicitRenewalOuterBadJThreshold (A P : ℕ) : ℕ :=
  (2 ^ 38 * A) ^ 2 + 2 ^ 38 * (P + 65)

theorem explicitRenewal_outerBadJ_coefficient (P : ℕ) :
    (2 : ℝ) ^ 55 + Real.exp ((P : ℝ) / 2) ≤ Real.exp ((P : ℝ) + 56) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ 55 ≤ Real.exp 55 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 55
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have ha : (2 : ℝ) ^ 55 ≤ Real.exp ((P : ℝ) + 55) :=
    hp.trans (Real.exp_le_exp.mpr (by linarith))
  have hb : Real.exp ((P : ℝ) / 2) ≤ Real.exp ((P : ℝ) + 55) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 2 * Real.exp ((P : ℝ) + 55) := by linarith
    _ ≤ Real.exp 1 * Real.exp ((P : ℝ) + 55) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem explicitRenewal_outerBadJ_absorption (A P m : ℕ)
    (hm : explicitRenewalOuterBadJThreshold A P ≤ m) :
    (m : ℝ) ^ A * ((2 : ℝ) ^ 55 + Real.exp ((P : ℝ) / 2)) *
      Real.exp (-(1 / 2 ^ 36 : ℝ) * m) ≤ 1 / 2 := by
  have hsmall : (2 ^ 38 * A) ^ 2 ≤ m := by
    exact (Nat.le_add_right _ _).trans hm
  have hroom : 2 ^ 38 * (P + 65) ≤ m := by
    exact (Nat.le_add_left _ _).trans hm
  have hm1 : 1 ≤ m := by
    have hp : 0 < 2 ^ 38 * (P + 65) := by positivity
    exact hp.trans_le hroom
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsquared : ((2 : ℝ) ^ 38 * A) ^ 2 ≤ m := by exact_mod_cast hsmall
  have hsqrt : (2 : ℝ) ^ 38 * A ≤ Real.sqrt (m : ℝ) := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ 38 * A)] using
      Real.sqrt_le_sqrt hsquared
  have hmul := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (m : ℝ))
  rw [Real.mul_self_sqrt hmPos.le] at hmul
  have hlog := mul_le_mul_of_nonneg_left (explicitRenewal_log_le_sqrt hmPos)
    (Nat.cast_nonneg (α := ℝ) A)
  have hpoly : (A : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) / 2 ^ 38 := by
    norm_num at hmul ⊢
    nlinarith
  have hroomReal : (2 : ℝ) ^ 38 * ((P : ℝ) + 65) ≤ m := by exact_mod_cast hroom
  have hArg : (A : ℝ) * Real.log (m : ℝ) + ((P : ℝ) + 56) -
      (1 / 2 ^ 36 : ℝ) * m ≤ -1 := by
    norm_num at hpoly hroomReal ⊢
    linarith
  have hpow : (m : ℝ) ^ A = Real.exp ((A : ℝ) * Real.log (m : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hmPos]
  have hexpHalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos (1 : ℝ))]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ (m : ℝ) ^ A * Real.exp ((P : ℝ) + 56) *
        Real.exp (-(1 / 2 ^ 36 : ℝ) * m) := by
      gcongr
      exact explicitRenewal_outerBadJ_coefficient P
    _ = Real.exp ((A : ℝ) * Real.log (m : ℝ) + ((P : ℝ) + 56) -
        (1 / 2 ^ 36 : ℝ) * m) := by
      rw [hpow, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr hArg
    _ ≤ 1 / 2 := hexpHalf

theorem explicitRenewal_outerBadJ_weighted (A P : ℕ)
    {J : ℕ} (hPJ : P ≤ J) (entry : TaoSection7RenewalPoint) (gap m : ℕ)
    (hm : explicitRenewalOuterBadJThreshold A P ≤ m)
    (hgap : (gap : ℝ) ≤ (Real.log 9 / Real.log 2) * (m : ℝ)) :
    (m : ℝ) ^ A *
      ((lemma79CanonicalEndpointFreshPMF J entry gap).toOuterMeasure
        {atom | 9 * m ≤ 10 * (atom.1.1 + lemma77HoldPrefixHorizontalDelta P atom.2)}).toReal ≤
      1 / 2 := by
  have hm1 : 1 ≤ m := by
    have hp : 0 < 2 ^ 38 * (P + 65) := by positivity
    exact hp.trans_le ((Nat.le_add_left _ _).trans hm)
  have ht := explicitRenewal_outerBadJ_tail hPJ entry gap m hm1 hgap
  have h := mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg m) A)
  exact h.trans (by simpa only [mul_assoc] using explicitRenewal_outerBadJ_absorption A P m hm)

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalCase3Threshold
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

def explicitRenewalCase3Threshold
    {constants : TaoSection7Lemma710Constants} {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon) (S0 : ℕ) : ℕ :=
  max taoSection7Prop78LowerThreshold
    (max (explicitRenewalCase3ScaleThreshold fixed S0)
      (explicitRenewalOuterBadJThreshold A fixed.P))

theorem explicitRenewal_case3_farBelow
    {constants : TaoSection7Lemma710Constants}
    {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon)
    (S0 : ℕ)
    (hEStar : TaoSection7Case3CanonicalEStarData fixed S0)
    (L : ℕ)
    (hlocalizedMass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    (hcollar :
      taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
        taoSection7TriangleSeparation epsilon ^ 2)
    (n : ℕ) (xi : ZMod (3 ^ n))
        (hxi : zmodThreePrimitive n xi)
        (m : ℕ) (hm : explicitRenewalCase3Threshold fixed S0 ≤ m)
        (hm_hi : m ≤ n / 2) :
        ∀ entry : TaoSection7RenewalPoint,
          taoSection7QmBoundary (n / 2) m entry →
          TaoSection7QmBoundaryFarBelow
              (taoSection7Prop78BoundaryThreshold m)
              (taoSection7CanonicalTriangleFamily hxi fixed.scalar) entry →
          taoSection7SourceActualQ n xi epsilon entry ≤
            ((m : ℝ) ^ A)⁻¹ *
              taoSection7SourceActualQmAtCutoff
                n A (m - 1) xi epsilon := by
  intro entry hboundary hfar
  have hinner := (le_max_right _ _).trans hm
  have hfacts := explicitRenewal_case3_scale fixed S0 m
    ((le_max_left _ _).trans hinner)
  have hCbad : explicitRenewalOuterBadJThreshold A fixed.P ≤ m :=
    (le_max_right _ _).trans hinner
  have hPcut : fixed.P ≤ n / 2 := hfacts.P_le_m.trans hm_hi
  have hPmaxCut : fixed.Pmax ≤ n / 2 :=
    (Nat.le_of_lt fixed.Pmax_lt_P).trans hPcut
  have hone_le_m : 1 ≤ m :=
    (by decide : 1 ≤ 2).trans hfacts.two_le_m

  let hactive :=
    TaoSection7Prop78ActiveCoverData.of_canonical hxi fixed.scalar
  have hfar' :
      TaoSection7QmBoundaryFarBelow
        (taoSection7Prop78BoundaryThreshold m) hactive.family entry := by
    change TaoSection7QmBoundaryFarBelow
      (taoSection7Prop78BoundaryThreshold m)
      (taoSection7CanonicalTriangleFamily hxi fixed.scalar) entry
    exact hfar
  obtain ⟨Delta, hDelta, hmem, hfarGap, hgapAlign, hcurrent⟩ :=
    lemma79_exists_qmBoundaryFarBelow_entryTriangle_currentScaleControls
      hactive hboundary hfar' hfacts.two_le_m

  let gap := lemma79EntryVerticalGap Delta entry.toPoint
  change Delta ∈
    taoSection7CanonicalTriangleFamily hxi fixed.scalar at hDelta
  change taoSection7Prop78BoundaryThreshold m < (gap : ℝ) at hfarGap
  change Delta.cornerL - entry.l = (gap : ℤ) at hgapAlign
  change TaoSection7Lemma710CurrentScaleControls
    n Delta entry.toPoint (m : ℝ) (gap : ℝ) at hcurrent
  have hS0gap : S0 ≤ gap :=
    (Nat.cast_lt.mp
      (lt_of_le_of_lt hfacts.S0_le_boundaryThreshold hfarGap)).le

  have hestar :=
    hEStar.event_toReal_le
      (n := n) (m := m) (J := n / 2) (fpGap := gap)
      (entry := entry)
      (family := taoSection7CanonicalTriangleFamily hxi fixed.scalar)
      (old := Delta) (M := (m : ℝ))
      hS0gap hPmaxCut hgapAlign hmem
      (taoSection7CanonicalTriangleFamily_pairwiseDisjoint hxi fixed.scalar)
      hDelta hcurrent hfacts.two_le_m rfl
      hfacts.to_allowedCapAdmissibility

  have hmiddle :=
    lemma79CanonicalEndpointFreshPMF_middle_toReal_le_canonicalEStar_add_fSlack
      L hlocalizedMass hxi fixed.scalar hcollar
      entry gap fixed.P m fixed.T fixed.R fixed.Amarkov fixed.Aweight
      8 (4 * fixed.Aweight) hboundary hPcut fixed.R_pos
      fixed.iterate_room fixed.Amarkov_eq fixed.white_room
  have hmiddle' := hmiddle.trans (add_le_add hestar le_rfl)

  have hbad' := explicitRenewal_outerBadJ_weighted A fixed.P (J := n / 2)
    hPcut entry gap m hCbad hcurrent.upper_752
  have hbadCanonical :
      (m : ℝ) ^ A *
        ((lemma79CanonicalEndpointFreshPMF
            (n / 2) entry gap).toOuterMeasure
          (lemma79CanonicalEndpointFreshOuterBadJEvent fixed.P m)).toReal ≤
        1 / 2 := by
    simpa [lemma79CanonicalEndpointFreshOuterBadJEvent,
      taoSection7Case3Outer754LargeHorizontalEvent,
      lemma79EndpointFreshHorizontalAdvance] using hbad'

  have hpriority :=
    lemma79CanonicalEndpointFreshPMF_outer754Weight_summable_and_le_priorityPartition_one
      (n := n) (A := A) (m := m) (P := fixed.P) (T := fixed.T)
      (xi := xi) (epsilon := epsilon)
      fixed.scalar.epsilon_pos.le hone_le_m
      fixed.priority_threshold entry gap

  have hexpect :
      taoSection7PMFExpectation
          (lemma79CanonicalEndpointFreshPMF (n / 2) entry gap)
          (lemma79EndpointFreshOuter754Weight
            n A m fixed.P xi epsilon entry) ≤ 1 := by
    calc
      _ ≤ (m : ℝ) ^ A *
            ((lemma79CanonicalEndpointFreshPMF
              (n / 2) entry gap).toOuterMeasure
                (lemma79CanonicalEndpointFreshOuterBadJEvent fixed.P m)).toReal +
          (10 : ℝ) ^ A *
            ((lemma79CanonicalEndpointFreshPMF
              (n / 2) entry gap).toOuterMeasure
                ((lemma79CanonicalEndpointFreshOuterBadJEvent fixed.P m)ᶜ ∩
                  lemma79CanonicalEndpointFreshLowWhiteEvent
                    n fixed.P fixed.T xi epsilon entry)).toReal +
          (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) :=
        hpriority.2
      _ ≤ 1 / 2 +
          (10 : ℝ) ^ A *
            ((fixed.Aweight : ℝ) ^ 2 /
                ((4 : ℝ) ^ (4 * fixed.Aweight)) +
              1 / ((10 : ℝ) ^ (fixed.Aweight + 3))) +
          (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) := add_le_add
          (add_le_add hbadCanonical
            (mul_le_mul_of_nonneg_left hmiddle' (by positivity))) le_rfl
      _ ≤ 61 / 100 := fixed.weighted_priority_budget_le_sixtyOneHundredths
      _ ≤ 1 := by norm_num

  exact
    taoSection7SourceActualQ_le_endpointFreshOuter754_of_expectation_le_one
      fixed.scalar.epsilon_pos.le hone_le_m hPcut entry gap hboundary
      hpriority.1 hexpect

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalMonotonicity
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open Tao.TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

noncomputable section

def explicitRenewalMonotonicityThreshold
    {constants : TaoSection7Lemma710Constants} {A E : ℕ}
    (fixed : TaoSection7Case3FixedParameters constants A (explicitRenewalEpsilon E))
    (S0 L : ℕ) : ℕ :=
  max (explicitRenewalCase1Threshold A E)
    (max (explicitRenewalCase2Threshold A L E) (explicitRenewalCase3Threshold fixed S0))

theorem explicitRenewal_monotonicity
    {constants : TaoSection7Lemma710Constants} {A E : ℕ} (hA : 1 ≤ A)
    (fixed : TaoSection7Case3FixedParameters constants A (explicitRenewalEpsilon E))
    (S0 : ℕ) (hEStar : TaoSection7Case3CanonicalEStarData fixed S0)
    (L : ℕ)
    (hmass : ∀ start s,
      (1 / 2 : ℝ) ≤ ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
        (lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2)
    (n : ℕ) (xi : ZMod (3 ^ n)) (hxi : zmodThreePrimitive n xi)
    (m : ℕ) (hm : explicitRenewalMonotonicityThreshold fixed S0 L ≤ m)
    (hm_hi : m ≤ n / 2) :
    taoSection7SourceActualQmAtCutoff n A m xi (explicitRenewalEpsilon E) ≤
      taoSection7SourceActualQmAtCutoff n A (m - 1) xi (explicitRenewalEpsilon E) := by
  let C := explicitRenewalMonotonicityThreshold fixed S0 L
  have hC1 : explicitRenewalCase1Threshold A E ≤ C := le_max_left _ _
  have hC2 : explicitRenewalCase2Threshold A L E ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : explicitRenewalCase3Threshold fixed S0 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hthreshold : TaoSection7Prop78Threshold A (explicitRenewalEpsilon E) C :=
    ⟨(le_max_left _ _).trans hC3⟩
  let hactive := TaoSection7Prop78ActiveCoverData.of_canonical hxi fixed.scalar
  have hcases : TaoSection7Prop78BoundaryCaseBounds
      n A m xi (explicitRenewalEpsilon E) hactive.family :=
    { cutoffWhite := by
        intro p hp hwhite
        have h := explicitRenewal_case1_halfDiscount (hC1.trans hm) hp hwhite
        have he : Real.exp (-(explicitRenewalEpsilon E ^ 3 / 2)) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have h0 : 0 ≤ explicitRenewalEpsilon E := fixed.scalar.epsilon_pos.le
          exact neg_nonpos.mpr (div_nonneg (pow_nonneg h0 _) (by norm_num))
        have hQ := taoSection7SourceActualQmAtCutoff_nonneg
          (n := n) (A := A) (m := m - 1) (xi := xi) fixed.scalar.epsilon_pos.le
        exact h.trans (by
          have hh := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((m : ℝ) ^ A)⁻¹)) hQ
          simpa only [one_mul] using hh)
      nearTop := by
        intro p hp hnear
        exact explicitRenewal_case2_nearTop A L E hA hmass hcollar
          n xi hactive m (hC2.trans hm) p hp hnear
      farBelow := by
        intro p hp hfar
        exact explicitRenewal_case3_farBelow fixed S0 hEStar L hmass hcollar
          n xi hxi m (hC3.trans hm) hm_hi p hp hfar }
  exact taoSection7_prop78_monotonicity_740_of_activeCover_caseBounds
    (C := C) fixed.scalar.epsilon_pos.le hthreshold hm hm_hi hactive hcases

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalPrimitiveCoefficient
section
namespace Erdos1135.ND.PositiveDensity

open Tao

noncomputable section

theorem explicitRenewal_pointwise_of_monotonicity
    {n A C : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hC : TaoSection7Prop78Threshold A epsilon C)
    (hmono : ∀ m : ℕ, C ≤ m → m ≤ n / 2 →
      taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
        taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon)
    (p : TaoSection7RenewalPoint) :
    taoSection7SourceActualQ n xi epsilon p ≤
      (C : ℝ) ^ A * ((taoSection7QDistanceToCutoff (n / 2) p : ℝ) ^ A)⁻¹ := by
  have hQm := taoSection7SourceActualQmAtCutoff_le_threshold_pow_of_monotonicity
    hepsilon hC hmono (n / 2) le_rfl
  have htail : taoSection7QmTail (n / 2) (n / 2) p := by
    unfold taoSection7QmTail
    omega
  have hprod := (taoSection7SourceActualQ_weighted_le_QmAtCutoff
    (n := n) (A := A) (m := n / 2) (xi := xi) hepsilon htail).trans hQm
  have hd : (0 : ℝ) < taoSection7QDistanceToCutoff (n / 2) p := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
      (le_max_right (n / 2 - (p.j : ℕ)) 1))
  have hp : 0 < (taoSection7QDistanceToCutoff (n / 2) p : ℝ) ^ A := pow_pos hd _
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hprod)

theorem explicitRenewal_primitive_of_monotonicity
    {A C : ℕ} {epsilon : ℝ}
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hmono : ∀ (n : ℕ) (xi : ZMod (3 ^ n)), zmodThreePrimitive n xi →
      ∀ m : ℕ, C ≤ m → m ≤ n / 2 →
        taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) :
    syracPMFPrimitivePolynomialDecayAt A ((32 * (A : ℝ) * C) ^ A) := by
  intro n hn xi hxi
  have hpoint := explicitRenewal_pointwise_of_monotonicity he0 hC (hmono n xi hxi)
  have hH := taoSection7SourceActualQ_outer736_of_pointwise_decay
    (A := A) (D := (C : ℝ) ^ A) (by omega : 0 < n) he0 (by positivity) hpoint
  have hK : (C : ℝ) ^ A * (8 : ℝ) ^ A * taoSection7Geom4PolynomialMoment A ≤
      (32 * (A : ℝ) * C) ^ A := by
    calc
      _ ≤ (C : ℝ) ^ A * (8 : ℝ) ^ A * (4 * (A : ℝ)) ^ A :=
        mul_le_mul_of_nonneg_left (explicitRenewal_geom4_moment_pow A) (by positivity)
      _ = _ := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
  rw [TaoSection7CharacterBridgeStatement.source_law n hn xi hxi]
  exact (norm_taoSection7SChi_le_holdExpectation_sourceActualQ n xi he0 he1).trans
    (hH.trans (div_le_div_of_nonneg_right hK (by positivity)))

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitNumericalPrimitiveDecay
section
namespace Erdos1135.ND.PositiveDensity

open Tao

noncomputable section


private theorem threshold_data
    {constants : TaoSection7Lemma710Constants} {A E : ℕ}
    (fixed : TaoSection7Case3FixedParameters constants A (explicitRenewalEpsilon E))
    (S0 L : ℕ) : TaoSection7Prop78Threshold A (explicitRenewalEpsilon E)
      (explicitRenewalMonotonicityThreshold fixed S0 L) := by
  refine ⟨?_⟩
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

def explicitRenewalPrimitiveCoefficientAt {E : ℕ}
    (hE : 20 ≤ E) (L : ℕ) : ℕ :=
  let fixed := explicitRenewal_fixed hE
  let C := explicitRenewalMonotonicityThreshold fixed (2 ^ 34 * (fixed.Pmax + 1)) L
  (32 * 6409 * C) ^ 6409

private theorem coefficient_cast (A C : ℕ) :
    (((32 * A * C) ^ A : ℕ) : ℝ) = (32 * (A : ℝ) * C) ^ A := by
  push_cast
  rfl

theorem explicitRenewal_fixedPrimitiveDecay {E : ℕ} (hE : 20 ≤ E)
    (L : ℕ)
    (hmass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((Tao.TaoSection7Lemma77.lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (Tao.TaoSection7Lemma77.lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2) :
    syracPMFPrimitivePolynomialDecayAt 6409 (explicitRenewalPrimitiveCoefficientAt hE L : ℝ) := by
  let scalar := explicitRenewal_scalar hE
  let fixed := explicitRenewal_fixed hE
  let S0 := 2 ^ 34 * (fixed.Pmax + 1)
  have hC := threshold_data fixed S0 L
  have hmono := explicitRenewal_monotonicity (by norm_num : 1 ≤ (6409 : ℕ))
    fixed S0 (explicitRenewal_canonicalEStar hE) L hmass hcollar
  have h := explicitRenewal_primitive_of_monotonicity scalar.epsilon_pos.le
    (scalar.epsilon_le_one_hundredth.trans (by norm_num)) hC hmono
  unfold explicitRenewalPrimitiveCoefficientAt
  dsimp only
  rw [coefficient_cast]
  exact h

private theorem numericalExponentGuard : 20 ≤ (2 : ℕ) ^ 170 := by norm_num

def explicitRenewalPrimitiveCoefficient : ℕ :=
  explicitRenewalPrimitiveCoefficientAt numericalExponentGuard (2 ^ 80)

theorem explicitRenewal_numericalPrimitiveDecay :
    syracPMFPrimitivePolynomialDecayAt 6409 (explicitRenewalPrimitiveCoefficient : ℝ) := by
  delta explicitRenewalPrimitiveCoefficient
  exact explicitRenewal_fixedPrimitiveDecay numericalExponentGuard (2 ^ 80)
    explicitRenewal_numericalLocalizedMass explicitRenewal_numericalCollar

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitSection6NumericalCutoff
section
namespace Erdos1135.ND.PositiveDensity

open Tao

open scoped BigOperators

noncomputable section

theorem explicitSection6_log_gt_four {n : ℕ} (hn : 2 ^ 80 ≤ n) :
    4 < Real.log (n : ℝ) := by
  have hnR : (2 : ℝ) ^ 80 ≤ n := by exact_mod_cast hn
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 80) hnR
  rw [Real.log_pow] at h
  have h2 := taoCor63_log_two_gt_693_div_1000
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem explicitSection6_log_budget {n : ℕ} (hn : 2 ^ 80 ≤ n)
    {D e : ℝ} (hD : 0 ≤ D) (he : 0 ≤ e) (hscale : D ≤ e * 2 ^ 40) :
    D * Real.log (n : ℝ) ≤ e * n := by
  have hnR : (2 : ℝ) ^ 80 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hsqr : ((2 : ℝ) ^ 40) ^ 2 ≤ n := by
    simpa only [← pow_mul, show 40 * 2 = 80 by norm_num] using hnR
  have hs := Real.sqrt_le_sqrt hsqr
  rw [Real.sqrt_sq (by positivity)] at hs
  have hDroot := hscale.trans (mul_le_mul_of_nonneg_left hs he)
  calc
    D * Real.log (n : ℝ) ≤ D * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left (explicitRenewal_log_le_sqrt hn0) hD
    _ ≤ (e * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hDroot (Real.sqrt_nonneg _)
    _ = e * n := by rw [mul_assoc, Real.mul_self_sqrt hn0.le]

theorem explicitSection6_quarter_ratio :
    taoCor63YoungQuarterConst 16 / (-taoCor63YoungQuarterCoeff 80) < 4 := by
  have hquad := taoCor63_young_quarter_quadratic_coeff_lt
  have hlog2 := taoCor63_log_two_lt_347_div_500
  have hcoeff : taoCor63YoungQuarterCoeff 80 < -672 := by
    unfold taoCor63YoungQuarterCoeff
    nlinarith
  have hgamma : taoCor63DecayGamma ≤ (1 / 3 : ℝ) := by
    rw [taoCor63DecayGamma_eq_log_four_thirds]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hconst : taoCor63YoungQuarterConst 16 < 17 := by
    unfold taoCor63YoungQuarterConst
    linarith [taoCor63_log_two_pos]
  apply (div_lt_iff₀ (show 0 < -taoCor63YoungQuarterCoeff 80 by linarith)).mpr
  linarith

theorem explicitSection6_head_small {n k l : ℕ} {head : List ℕ+}
    (hn : 2 ^ 80 ≤ n) (hgate : taoSection6HeadGate 80 n k l head) :
    taoCor63ClearedOffsetSum l head < 3 ^ n := by
  have hlog := explicitSection6_log_gt_four hn
  exact taoCor63ClearedOffsetSum_lt_of_young_quarter_lrange_log_bound_CA17_D16
    (by norm_num) (taoSection6HeadGate_weight hgate)
    (taoSection6HeadGate_typical hgate) (by linarith)
    (taoSection6HeadGate_starLRange_of_log_ge_four (by norm_num) hlog.le hgate)
    (explicitSection6_quarter_ratio.trans hlog)

theorem explicitSection6_head_inj {n k l : ℕ} (hn : 2 ^ 80 ≤ n) :
    Set.InjOn (taoCor63SourceOffsetZMod n l)
      {head | taoSection6HeadGate 80 n k l head} := by
  intro as has bs hbs heq
  exact taoCor63Star_eq_of_sourceOffsetZMod_eq_small
    ((taoSection6HeadGate_length has).trans (taoSection6HeadGate_length hbs).symm)
    (taoSection6HeadGate_weight has) (taoSection6HeadGate_weight hbs) heq
    (explicitSection6_head_small hn has) (explicitSection6_head_small hn hbs)

theorem explicitSection6_head_L2 {n : ℕ} (hn : 2 ^ 80 ≤ n) (k l : ℕ) :
    (∑ y : ZMod (3 ^ n), (taoSection6HeadSubmass 80 n k l y) ^ 2) ≤
      (1 / 2 : ℝ) ^ l := by
  unfold taoSection6HeadSubmass
  apply taoGatedSubmass_sum_sq_le
    (geom2PNatListPMF (k + 1)) (taoSection6HeadGate 80 n k l)
    (taoCor63SourceOffsetZMod n l)
  · positivity
  · exact explicitSection6_head_inj hn
  · intro head hgate
    exact (geom2PNatListPMF_apply_toReal_eq_headGate_weight hgate).le

theorem explicitSection6_head_index {n k l : ℕ} {head : List ℕ+}
    (hn : 2 ^ 80 ≤ n) (hgate : taoSection6HeadGate 80 n k l head) :
    20 * k ≤ 17 * n := by
  apply taoSection6HeadGate_index_le_of_log_budget
    (lt_trans (by norm_num) (explicitSection6_log_gt_four hn)) _ hgate
  norm_num only [Nat.cast_ofNat, OfNat.ofNat, pow_two]
  exact explicitSection6_log_budget hn (by norm_num) (by norm_num) (by norm_num)

theorem explicitSection6_global_head {n : ℕ} {full : List ℕ+}
    (hn : 2 ^ 80 ≤ n) (hglobal : taoSection6GlobalTypical 80 n full) :
    ∃ k l : ℕ, k < n ∧ l < 2 * n ∧
      taoSection6HeadGate 80 n k l (full.take (k + 1)) := by
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ (2 : ℕ) ^ 80).trans hn
  have hbudget : ((5 / 2 : ℝ) * 80 ^ 2 + 80) * Real.log (n : ℝ) ≤
      (3 / 10 : ℝ) * n :=
    explicitSection6_log_budget hn (by norm_num) (by norm_num) (by norm_num)
  have hQ := taoSection6GlobalTypical_starQ_crossing_of_log_budget
    (by norm_num) hn2 hbudget hglobal
  obtain ⟨k, hk, _⟩ := existsUnique_taoSection6PrefixCrossing hQ.1 hQ.2
  have hgate := taoSection6HeadGate_of_global_prefixCrossing hglobal hk
  refine ⟨k, taoTupleWeight (full.take (k + 1)), ?_, ?_, hgate⟩
  · simpa [taoSection6GlobalTypical_length hglobal] using hk.1
  · exact taoSection6HeadGate_weight_lt_two_mul (by norm_num) (by omega)
      (explicitSection6_log_gt_four hn).le hgate

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitSection6FixedSlice
section
namespace Erdos1135.ND.PositiveDensity

open Tao

noncomputable section

theorem explicitSection6_head_entropy_exponent :
    taoSection6HeadEntropyExponent 80 ≤ 6400 := by
  apply Nat.ceil_le.mpr
  have h := taoCor63_log_two_lt_347_div_500
  norm_num only [OfNat.ofNat, pow_two]
  nlinarith

private theorem ratio_split (C x : ℝ) (B A P : ℕ) (h : B = A + P) :
    C * 20 ^ B / x ^ B = ((C * 20 ^ B) / x ^ A) / x ^ P := by
  rw [h, pow_add, pow_add, div_div]

private theorem squared_div_absorb {R t : ℝ} (ht : 1 ≤ t) :
    (R / t) ^ 2 * t ≤ R ^ 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [div_pow]
  field_simp
  nlinarith [sq_nonneg R]

theorem explicitSection6_fixed_slice {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt 6409 C) (hC : 0 ≤ C)
    {T k l m : ℕ} (hn : 2 ^ 80 ≤ T + (k + 1))
    (hmn : m ≤ T + (k + 1)) (hm : 9 * (T + (k + 1)) ≤ 10 * m) :
    taoZModPowOscillation m (T + (k + 1))
      (taoSection6GatedSourceSubmass 80 T k l) ≤
        (C * 20 ^ 6409) / ((T + (k + 1) : ℕ) : ℝ) ^ 9 := by
  let n := T + (k + 1)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hR0 : 0 ≤ (C * (20 : ℝ) ^ 6409) / (n : ℝ) ^ 9 := by positivity
  by_cases hgate : ∃ head : List ℕ+, taoSection6HeadGate 80 n k l head
  · obtain ⟨head, hhead⟩ := hgate
    have hk := explicitSection6_head_index hn hhead
    have hheadm := taoSection6HeadIndex_le_m_of_bounds hn1 hm hk
    have hraw := taoSection6FixedSliceOscillation_sq_le hdecay hC hmn hheadm hm hk
      (explicitSection6_head_L2 hn k l)
    have hent := (taoSection6HeadGate_entropyFactor_lt_pow hn1 hhead).le.trans
      (pow_le_pow_right₀ hnR explicitSection6_head_entropy_exponent)
    have hsq :
        taoZModPowOscillation m n (taoSection6GatedSourceSubmass 80 T k l) ^ 2 ≤
          taoSection6TailDecayDelta C 6409 n ^ 2 * (n : ℝ) ^ 6400 := by
      calc
        _ ≤ taoSection6TailDecayDelta C 6409 n ^ 2 *
            taoSection6HeadEntropyFactor n l := by
          simpa only [taoSection6HeadEntropyFactor, mul_assoc] using hraw
        _ ≤ _ := mul_le_mul_of_nonneg_left hent (sq_nonneg _)
    have hdelta : taoSection6TailDecayDelta C 6409 n =
        ((C * (20 : ℝ) ^ 6409) / (n : ℝ) ^ 9) / (n : ℝ) ^ 6400 :=
      ratio_split C n 6409 9 6400 (by norm_num)
    have hscalar := squared_div_absorb
      (R := (C * (20 : ℝ) ^ 6409) / (n : ℝ) ^ 9)
      (one_le_pow₀ hnR : (1 : ℝ) ≤ (n : ℝ) ^ 6400)
    rw [hdelta] at hsq
    have hfinal := hsq.trans hscalar
    exact le_of_sq_le_sq hfinal hR0
  · have hzero := taoSection6FixedSliceOscillation_eq_zero_of_headGate_empty
      (CA := 80) (T := T) (k := k) (l := l) (m := m) hgate
    simpa only [hzero] using hR0

theorem explicitSection6_fixed_ambient {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt 6409 C) (hC : 0 ≤ C)
    {n k l m : ℕ} (hn : 2 ^ 80 ≤ n) (hk : k + 1 ≤ n)
    (hmn : m ≤ n) (hm : 9 * n ≤ 10 * m) :
    taoZModPowOscillation m n (taoSection6FixedAmbientSubmass 80 n k l) ≤
      (C * 20 ^ 6409) / (n : ℝ) ^ 9 := by
  let T := n - (k + 1)
  have hambient : T + (k + 1) = n := Nat.sub_add_cancel hk
  have hbound := explicitSection6_fixed_slice hdecay hC
    (T := T) (k := k) (l := l) (m := m)
    (by simpa [hambient] using hn)
    (by simpa [hambient] using hmn)
    (by simpa [hambient] using hm)
  have hsource : taoSection6FixedAmbientSubmass 80 (T + (k + 1)) k l =
      taoSection6GatedSourceSubmass 80 T k l := by
    funext x
    exact taoSection6FixedAmbientSubmass_add_eq_gatedSourceSubmass 80 T k l x
  rw [← hsource, hambient] at hbound
  exact hbound

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitSection6Mixing
section
namespace Erdos1135.ND.PositiveDensity

open Tao

open scoped BigOperators

noncomputable section

theorem explicitSection6_global_subset {n : ℕ} (hn : 2 ^ 80 ≤ n) :
    ∀ full, taoSection6GlobalTypical 80 n full → taoSection6LocalUnionGate 80 n full := by
  intro full hglobal
  obtain ⟨k, l, hk, hl, hgate⟩ := explicitSection6_global_head hn hglobal
  exact ⟨(⟨k, hk⟩, ⟨l, hl⟩), taoSection6GlobalTypical_length hglobal, hgate⟩

theorem explicitSection6_aggregate {n m : ℕ} (hn : 2 ^ 80 ≤ n) (hmn : m ≤ n) :
    syracFineScaleOscillation m n ≤
      (∑ k : Fin n, ∑ l : Fin (2 * n),
        taoZModPowOscillation m n (taoSection6FixedAmbientSubmass 80 n k l)) +
          2 * taoSection6GlobalFailureMass 80 n := by
  have hrejected := taoGatedRejectedMass_mono
    (geom2PNatListPMF n) (taoSection7OffsetZMod n) (explicitSection6_global_subset hn)
  calc
    _ ≤ taoZModPowOscillation m n (taoSection6LocalUnionSubmass 80 n) +
        2 * taoGatedRejectedMass (geom2PNatListPMF n)
          (taoSection6LocalUnionGate 80 n) (taoSection7OffsetZMod n) :=
      syracFineScaleOscillation_le_localUnion_add_two_rejected 80 hmn
    _ ≤ (∑ k : Fin n, ∑ l : Fin (2 * n),
        taoZModPowOscillation m n (taoSection6FixedAmbientSubmass 80 n k l)) +
        2 * taoGatedRejectedMass (geom2PNatListPMF n)
          (taoSection6GlobalTypical 80 n) (taoSection7OffsetZMod n) := add_le_add (taoSection6LocalUnionOscillation_le_sum_sum 80 m n)
        (mul_le_mul_of_nonneg_left hrejected (by norm_num))
    _ = _ := by rw [taoSection6GlobalFailureMass_eq_rejectedMass]

theorem explicitSection6_high_regime {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt 6409 C) (hC : 0 ≤ C)
    {n m : ℕ} (hn : 2 ^ 80 ≤ n) (hmn : m ≤ n) (hm : 9 * n ≤ 10 * m) :
    syracFineScaleOscillation m n ≤
      (2 * (C * 20 ^ 6409) + 2) / (n : ℝ) ^ 7 := by
  have hn2 : 2 ≤ n := (by norm_num : 2 ≤ (2 : ℕ) ^ 80).trans hn
  have hslices :
      (∑ k : Fin n, ∑ l : Fin (2 * n),
        taoZModPowOscillation m n (taoSection6FixedAmbientSubmass 80 n k l)) ≤
          (2 * (C * 20 ^ 6409)) / (n : ℝ) ^ 7 := by
    apply taoSection6FixedAmbientOscillation_sum_le (A := 6) (by omega)
    intro k l
    exact explicitSection6_fixed_ambient hdecay hC hn (by omega) hmn hm
  have hfailure : taoSection6GlobalFailureMass 80 n ≤ 1 / (n : ℝ) ^ 7 := by
    simpa only [Nat.cast_ofNat, show (8 * ((6 : ℝ) + 4)) = 80 by norm_num]
      using taoSection6GlobalFailureMass_le_inv_pow 6 hn2
  calc
    _ ≤ _ := explicitSection6_aggregate hn hmn
    _ ≤ (2 * (C * 20 ^ 6409)) / (n : ℝ) ^ 7 + 2 * (1 / (n : ℝ) ^ 7) := add_le_add hslices (mul_le_mul_of_nonneg_left hfailure (by norm_num))
    _ = _ := by rw [mul_one_div, ← add_div]

theorem explicitSection6_large_scale {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt 6409 C) (hC : 0 ≤ C)
    {n m : ℕ} (hm : 2 ^ 80 ≤ m) (hmn : m ≤ n) :
    syracFineScaleOscillation m n ≤
      (2 * (C * 20 ^ 6409) + 2) / (m : ℝ) ^ 6 := by
  have hm10 : 10 ≤ m := (by norm_num : 10 ≤ (2 : ℕ) ^ 80).trans hm
  apply syracFineScaleOscillation_le_of_adjacent_inverse_power
    (by norm_num : 0 < (6 : ℕ)) (by positivity) (by omega) hmn
  intro r hr
  simp only [Finset.mem_Ico] at hr
  exact explicitSection6_high_regime hdecay hC
    (hm.trans (hr.1.trans (Nat.le_succ r))) (Nat.le_succ r) (by omega)

theorem explicitSection6_mixing {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt 6409 C) (hC : 0 ≤ C) :
    syracFineScaleMixingAt 6 (2 * (C * 20 ^ 6409) + 2 + 2 ^ 481) := by
  have hlarge : ∀ n m : ℕ, 2 ^ 80 ≤ m → m ≤ n →
      syracFineScaleOscillation m n ≤ (2 * (C * 20 ^ 6409) + 2) / (m : ℝ) ^ 6 :=
    fun _ _ hm hmn => explicitSection6_large_scale hdecay hC hm hmn
  have hfull := syracFineScaleMixingAt_of_large_and_global hlarge
  have hlow : 2 * (((2 ^ 80 : ℕ) : ℝ)) ^ 6 = (2 : ℝ) ^ 481 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul]
    norm_num only [show 80 * 6 = 480 by norm_num]
    exact (pow_succ' (2 : ℝ) 480).symm
  have hcoef : max (2 * (C * 20 ^ 6409) + 2) (2 * (((2 ^ 80 : ℕ) : ℝ)) ^ 6) ≤
      2 * (C * 20 ^ 6409) + 2 + 2 ^ 481 := by
    rw [hlow]
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  intro n m hm hmn
  exact (hfull n m hm hmn).trans (div_le_div_of_nonneg_right hcoef (by positivity))

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitNumericalSyracuseMixing
section
namespace Erdos1135.ND.PositiveDensity

open Tao

noncomputable section

def explicitSection6MixingCoefficientAt (C : ℕ) : ℕ :=
  2 * (C * 20 ^ 6409) + 2 + 2 ^ 481

private theorem mixing_coefficient_cast (C B W : ℕ) :
    ((2 * (C * 20 ^ B) + 2 + 2 ^ W : ℕ) : ℝ) =
      2 * ((C : ℝ) * 20 ^ B) + 2 + 2 ^ W := by
  push_cast
  rfl

theorem explicitSection6_mixing_nat (C : ℕ)
    (hdecay : syracPMFPrimitivePolynomialDecayAt 6409 (C : ℝ)) :
    syracFineScaleMixingAt 6 (explicitSection6MixingCoefficientAt C : ℝ) := by
  have h := explicitSection6_mixing hdecay (Nat.cast_nonneg C)
  delta explicitSection6MixingCoefficientAt
  exact (congrArg (syracFineScaleMixingAt 6) (mixing_coefficient_cast C 6409 481)).mpr h

def explicitSyracuseMixingCoefficient : ℕ :=
  explicitSection6MixingCoefficientAt explicitRenewalPrimitiveCoefficient

theorem explicitSyracuseMixing_six :
    syracFineScaleMixingAt 6 (explicitSyracuseMixingCoefficient : ℝ) := by
  delta explicitSyracuseMixingCoefficient
  exact explicitSection6_mixing_nat _ explicitRenewal_numericalPrimitiveDecay

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCoreVariation
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem explicitReferencePrefixFamily_rate {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ {ι : Type} [Fintype ι] (q k ell : ℕ)
      (word : ι → List ℕ+) (hlen : ∀ i, (word i).length ≤ q)
      (hk : ∀ i, k ≤ q - (word i).length) (hell : ell ≤ q),
      1 ≤ k → 1 ≤ ell →
      (∀ i j, i ≠ j → ∀ full : List ℕ+,
        full.take (word i).length = word i → full.take (word j).length = word j → False) →
      ndTernaryUniformMean q (fun y =>
        |(∑ i, ndReferencePrefixTransportAt q (word i) (hlen i)
            (fun z => ndSyracuseUnitReferenceDensity k
              (Tao.taoZModThreeProjection (hk i) z)) y) -
          ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y)|) ≤
        (2 / 3 : ℝ) * (C / (k : ℝ) ^ A + C / (ell : ℝ) ^ A +
          Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q)
            (fun full => ∃ i, full.take (word i).length = word i)
            (Tao.taoSection7OffsetZMod q)) := by
  intro ι _ q k ell word hlen hk hell hkpos hellpos hdisjoint
  exact referencePrefixFamily_lowerTail_fullL1_le q k ell word hlen hk hell hdisjoint
    (C / (k : ℝ) ^ A) (C / (ell : ℝ) ^ A) (div_nonneg hC (by positivity))
    (fun i => hmix _ k hkpos (hk i)) (hmix q ell hellpos hell)

private theorem explicitCore_sum_wordFilter {b m K : ℕ}
    (f : ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K → ℝ) :
    (∑ w, ndRootCoreWordFilter b m w.val * f w) =
      ∑ w : ndRootCoreSelectedWords b m K, f ⟨w.val, (Finset.mem_filter.mp w.property).1⟩ := by
  classical
  let e : ndRootCoreSelectedWords b m K →
      ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K :=
    fun w => ⟨w.val, (Finset.mem_filter.mp w.property).1⟩
  have he : Function.Injective e := by
    intro w v h
    have hv : w.val = v.val := congrArg (fun z => z.val) h
    exact Subtype.ext hv
  symm
  apply Fintype.sum_of_injective e he
  · intro w hw
    have hn : ¬(b ≤ w.val.length + m ∧ w.val.length ≤ b + m) := by
      intro hh
      exact hw ⟨⟨w.val, Finset.mem_filter.mpr ⟨w.property, hh⟩⟩, rfl⟩
    simp only [ndRootCoreWordFilter, hn, ite_false, zero_mul]
  · intro w
    have hh := (Finset.mem_filter.mp w.property).2
    simp [e, ndRootCoreWordFilter, hh]

theorem explicitCoreFilteredKernel_rate {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ b m K k ell : ℕ,
      200 ≤ b → 16 ≤ m → m ≤ ndGeom2ShiftedWideSymmetricWidth b →
      1 ≤ k → 1 ≤ ell →
      ∀ hell : ell ≤ ndGeom2ShiftedWideSymmetricHorizon b + k,
      ndTernaryUniformMean (ndGeom2ShiftedWideSymmetricHorizon b + k) (fun y =>
        |ndRootCoreFilteredKernel b (ndGeom2ShiftedWideSymmetricShiftRadius b) K k
          (ndRootCoreWordFilter b m) (ndSyracuseUnitReferenceDensity k) y -
          ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y)|) ≤
        (2 / 3 : ℝ) * (C / (k : ℝ) ^ A + C / (ell : ℝ) ^ A +
          (4 * (b : ℝ) + 4) * Real.exp (-((m : ℝ) ^ 2 / (576 * (b : ℝ)))) +
          (1 / 2 : ℝ) ^ (K + 1)) := by
  classical
  intro b m K k ell hb hm hmw hk hellpos hell
  let S := ndRootCoreSelectedWords b m K
  have hlen (w : S) : w.val.length ≤ ndGeom2ShiftedWideSymmetricHorizon b :=
    shiftedReferenceSelectedWords_length_le_horizon b _ K ⟨w.val, (Finset.mem_filter.mp w.property).1⟩
  have hdis (w v : S) (hne : w ≠ v) (full : List ℕ+)
      (hw : full.take w.val.length = w.val) (hv : full.take v.val.length = v.val) : False := by
    apply shiftedReferenceSelectedWords_prefix_disjoint b _ K
      ⟨w.val, (Finset.mem_filter.mp w.property).1⟩ ⟨v.val, (Finset.mem_filter.mp v.property).1⟩ _ full hw hv
    intro h
    exact hne (Subtype.ext (congrArg (fun z => z.val) h))
  have hr := explicitReferencePrefixFamily_rate hC hmix (ι := S)
    (ndGeom2ShiftedWideSymmetricHorizon b + k) k ell
    (fun w : S => w.val)
    (fun w => by have h := hlen w; omega)
    (fun w => by have h := hlen w; omega)
    hell hk hellpos hdis
  have he := rootCore_rejectedMass_le_exp_add_tail (K := K) hb hm hmw
    (by omega : ndGeom2ShiftedWideSymmetricHorizon b ≤ ndGeom2ShiftedWideSymmetricHorizon b + k)
  have heq (y : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) :
      ndRootCoreFilteredKernel b (ndGeom2ShiftedWideSymmetricShiftRadius b) K k
        (ndRootCoreWordFilter b m) (ndSyracuseUnitReferenceDensity k) y =
      ∑ w : S, ndReferencePrefixTransportAt (ndGeom2ShiftedWideSymmetricHorizon b + k) w.val
        (by have h := hlen w; omega) (fun z => ndSyracuseUnitReferenceDensity k
          (Tao.taoZModThreeProjection (by have h := hlen w; omega) z)) y := by
    unfold ndRootCoreFilteredKernel
    rw [explicitCore_sum_wordFilter]
    rfl
  simp_rw [heq]
  exact hr.trans (by dsimp only [S] at he ⊢; linarith only [he])

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem explicit_coreMarkedMass_increment_rate {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
      (cap width : ℕ → ℕ) (n k ell : ℕ),
      let b := (U.forwardIterate cap n).floor;
      16 ≤ width b → width b ≤ ndGeom2ShiftedWideSymmetricWidth b →
      1 ≤ k → 1 ≤ ell →
      ndGeom2ShiftedWideSymmetricHorizon b + k ≤ 2 * b →
      ell ≤ ndGeom2ShiftedWideSymmetricHorizon b + k →
      |U.forwardCoreMarkedMass cap width (n + 1) k (fun _ => 1) -
        U.forwardCoreMarkedMass cap width n ell (fun _ => 1)| ≤
      U.coreCapacityBudget cap width n * ((2 / 3 : ℝ) *
        (C / (k : ℝ) ^ A + C / (ell : ℝ) ^ A +
          (4 * (b : ℝ) + 4) * Real.exp (-((width b : ℝ) ^ 2 / (576 * (b : ℝ)))) +
          (1 / 2 : ℝ) ^ (cap n + 1))) := by
  have hrate := explicitCoreFilteredKernel_rate hC hmix
  intro U cap width n k ell b hm hmw hk hellpos hq hell
  rw [U.forwardCoreMarkedMass_increment_eq_histogram cap width n k ell hk hell]
  apply (U.abs_coreHistogram_pairing_le_capacity_fullL1 cap width n _ hq _).trans
  exact mul_le_mul_of_nonneg_left
    (hrate b (width b) (cap n) k ell (U.forwardIterate cap n).floor_twoHundred hm hmw hk hellpos hell)
    (U.coreCapacityBudget_nonneg cap width n)

theorem explicit_quarter_coreMarkedSequence_increment_rate {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
      (cap width : ℕ → ℕ) (n : ℕ),
      let b := (U.forwardIterate cap n).floor;
      16 ≤ width b → width b ≤ ndGeom2ShiftedWideSymmetricWidth b →
      |U.coreMarkedSequence cap width (n + 1) - U.coreMarkedSequence cap width n| ≤
        U.coreCapacityBudget cap width n * ((2 / 3 : ℝ) *
          (C / (((b + b / 100) / 4 : ℕ) : ℝ) ^ A + C / ((b / 4 : ℕ) : ℝ) ^ A +
            (4 * (b : ℝ) + 4) * Real.exp (-((width b : ℝ) ^ 2 / (576 * (b : ℝ)))) +
            (1 / 2 : ℝ) ^ (cap n + 1))) := by
  have hrate := explicit_coreMarkedMass_increment_rate hC hmix
  intro U cap width n b hm hmw
  have hb : 200 ≤ b := (U.forwardIterate cap n).floor_twoHundred
  have hr := hrate U cap width n ((b + b / 100) / 4) (b / 4) hm hmw
    (by omega) (by omega) (shiftedReference_quarter_next_conductor_le_two_mul b) (by omega)
  unfold coreMarkedSequence
  rw [U.forwardIterate_succ_eq_next cap n]
  exact hr

theorem explicit_core_increment_le_majorant {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt 6 C) :
    ∀ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
      (_hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (L K0 : ℕ),
      (∀ n, cap n ≤ L * (n + 1)) → (∀ n, K0 + n / 100 ≤ cap n) → ∀ n,
      |U.coreMarkedSequence cap ndRootCoreWidth (n + 1) - U.coreMarkedSequence cap ndRootCoreWidth n| ≤
        U.denominator * ndRootCoreVariationMajorant U.floor L K0 C n := by
  have hrate := explicit_quarter_coreMarkedSequence_increment_rate hC hmix
  intro U hb cap L K0 hcap hcaplo n
  let b := (U.forwardIterate cap n).floor
  have hm := U.forward_core_width_guard hb cap n
  have hr := hrate U cap ndRootCoreWidth n hm.1 hm.2
  have hbudget := U.coreCapacityBudget_le_geometric cap L hcap n
  have he := rootCore_quarter_error_le (b := b) (U.forwardIterate cap n).floor_twoHundred hC
  have hi : 1 / (b : ℝ) ^ 6 ≤ (1 / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
      (U.core_inverse_floor_le_geometric cap n) 6
    simpa only [div_pow, one_pow, mul_pow, ← pow_mul, Nat.mul_comm] using hh
  have hp : 0 ≤ 2 * C * 8 ^ 6 + ndRootCoreStripConstant := by
    unfold ndRootCoreStripConstant
    positivity
  have herror := mul_le_mul_of_nonneg_left hi hp
  have hct := rootCore_cap_failure_le_geometric cap K0 hcaplo n
  have hD : 0 ≤ U.denominator := by
    let := U.state.labelFintype
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  have herr : C / (((b + b / 100) / 4 : ℕ) : ℝ) ^ 6 + C / ((b / 4 : ℕ) : ℝ) ^ 6 +
      (4 * (b : ℝ) + 4) * Real.exp (-((ndRootCoreWidth b : ℝ) ^ 2 / (576 * (b : ℝ)))) +
      (1 / 2 : ℝ) ^ (cap n + 1) ≤
      ((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (U.floor : ℝ) ^ 6) *
        ((200 / 201 : ℝ) ^ 6) ^ n +
        (1 / 2 : ℝ) ^ K0 * ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n := by
    rw [mul_one_div] at herror
    have hh : (2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6 ≤
        ((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n := by
      convert herror using 1; ring
    linarith
  calc
    _ ≤ U.coreCapacityBudget cap ndRootCoreWidth n * ((2 / 3 : ℝ) *
        (((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (U.floor : ℝ) ^ 6) *
          ((200 / 201 : ℝ) ^ 6) ^ n +
          (1 / 2 : ℝ) ^ K0 * ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n)) :=
      hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr (by norm_num))
        (U.coreCapacityBudget_nonneg cap ndRootCoreWidth n))
    _ ≤ (U.denominator * ((4 * (U.floor : ℝ) ^ (3 / 5 : ℝ) + 1) * (L + 5) *
        ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor)) *
        ((n + 1 : ℕ) : ℝ) ^ 3 * ndRootCoreGrowth ^ n) * ((2 / 3 : ℝ) *
        (((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (U.floor : ℝ) ^ 6) *
          ((200 / 201 : ℝ) ^ 6) ^ n +
          (1 / 2 : ℝ) ^ K0 * ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by unfold ndRootCoreVariationMajorant; rw [mul_pow, mul_pow]; ring

theorem explicit_core_marked_difference
    {C : ℝ} (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt 6 C)
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (L K0 : ℕ)
    (hcap : ∀ n, cap n ≤ L * (n + 1)) (hcaplo : ∀ n, K0 + n / 100 ≤ cap n)
    {N n : ℕ} (hNn : N ≤ n) :
    |U.coreMarkedSequence cap ndRootCoreWidth n - U.coreMarkedSequence cap ndRootCoreWidth N| ≤
      U.denominator * ndRootCoreVariationTail U.floor L K0 C N := by
  let f := U.coreMarkedSequence cap ndRootCoreWidth
  let B := ndRootCoreVariationMajorant U.floor L K0 C
  have hD : 0 ≤ U.denominator := by
    let := U.state.labelFintype
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  have hinc := explicit_core_increment_le_majorant hC hmix U hb cap L K0 hcap hcaplo
  have hpartial (J : ℕ) : |f (N + J) - f N| ≤
      U.denominator * ∑ j ∈ Finset.range J, B (N + j) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ |f (N + (J + 1)) - f (N + J)| + |f (N + J) - f N| :=
          abs_sub_le _ _ _
        _ ≤ U.denominator * B (N + J) +
            U.denominator * ∑ j ∈ Finset.range J, B (N + j) := add_le_add (by simpa only [Nat.add_assoc] using hinc (N + J)) ih
        _ = _ := by ring
  have hs : Summable (fun j => B (N + j)) := by
    simpa only [Nat.add_comm N] using
      (summable_nat_add_iff N).mpr (summable_rootCoreVariationMajorant U.floor L K0 C)
  have hsum : (∑ j ∈ Finset.range (n - N), B (N + j)) ≤ ∑' j, B (N + j) :=
    hs.sum_le_tsum _ (fun j _ => rootCoreVariationMajorant_nonneg _ _ _ _ hC)
  have h := (hpartial (n - N)).trans (mul_le_mul_of_nonneg_left hsum hD)
  simpa only [Nat.add_sub_of_le hNn] using! h

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitTerminalVariation
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem explicitShiftedReferenceKernel_rate {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ b a K k ell : ℕ, 1 ≤ k → 1 ≤ ell →
      (hell : ell ≤ ndGeom2ShiftedWideSymmetricHorizon b + k) →
      ndTernaryUniformMean (ndGeom2ShiftedWideSymmetricHorizon b + k) (fun y =>
        |ndShiftedReferenceMarkedKernel b a K k y - ndSyracuseUnitReferenceDensity ell
          (Tao.taoZModThreeProjection hell y)|) ≤
        (2 / 3 : ℝ) * (C / (k : ℝ) ^ A + C / (ell : ℝ) ^ A +
          Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b + k))
            (fun full => ∃ i : ndShiftedReferenceSelectedWords b a K,
              full.take i.val.length = i.val)
            (Tao.taoSection7OffsetZMod (ndGeom2ShiftedWideSymmetricHorizon b + k))) := by
  intro b a K k ell hk hellpos hell
  exact explicitReferencePrefixFamily_rate hC hmix
    (ndGeom2ShiftedWideSymmetricHorizon b + k) k ell
    (fun i : ndShiftedReferenceSelectedWords b a K => i.val)
    (fun i => by

      have h := shiftedReferenceSelectedWords_length_le_horizon b a K i
      omega)
    (fun i => by

      have h := shiftedReferenceSelectedWords_length_le_horizon b a K i
      omega)
    hell hk hellpos (shiftedReferenceSelectedWords_prefix_disjoint b a K)

theorem explicitShiftedReferenceKernel_error {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ b a K k ell : ℕ, 200 ≤ b →
      a ∈ ndGeom2ShiftedWideSymmetricShiftIndices b → 1 ≤ k → 1 ≤ ell →
      (hell : ell ≤ ndGeom2ShiftedWideSymmetricHorizon b + k) →
      ndTernaryUniformMean (ndGeom2ShiftedWideSymmetricHorizon b + k) (fun y =>
        |ndShiftedReferenceMarkedKernel b a K k y - ndSyracuseUnitReferenceDensity ell
          (Tao.taoZModThreeProjection hell y)|) ≤
        (2 / 3 : ℝ) * (C / (k : ℝ) ^ A + C / (ell : ℝ) ^ A +
          4 * Real.exp (-(b : ℝ) / 2560000) + (1 / 2 : ℝ) ^ (K + 1)) := by
  have hrate := explicitShiftedReferenceKernel_rate hC hmix
  intro b a K k ell hb ha hk hellpos hell
  have h := hrate b a K k ell hk hellpos hell
  rw [shiftedReference_rejectedMass_eq_one_sub_probability b a K _ (by omega)] at h
  have hl := one_sub_tailFactor_mul_shiftRate_le_boundedOvershootCrossingProbability
    (K := K) hb ha
  have htail : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
  have he : (0 : ℝ) ≤ Real.exp (-(b : ℝ) / 2560000) := (Real.exp_pos _).le
  nlinarith [mul_nonneg htail he]

private theorem explicit_terminal_exp_le_inverse_sixth {b : ℕ} (hb : 0 < b) :
    4 * Real.exp (-(b : ℝ) / 2560000) ≤ ndRootCoreStripConstant / (b : ℝ) ^ 6 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  let x : ℝ := (b : ℝ) / 2560000
  have hx : 0 < x := by dsimp [x]; positivity
  have ht := Real.pow_div_factorial_le_exp x hx.le 6
  have hexp : Real.exp (-x) ≤ (Nat.factorial 6 : ℝ) / x ^ 6 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx _)).mpr
    rw [one_mul, mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 6)).mp ht
  have hc : 4 * (Nat.factorial 6 : ℝ) * 2560000 ^ 6 ≤ ndRootCoreStripConstant := by
    norm_num [ndRootCoreStripConstant, Nat.factorial]
  calc
    _ ≤ 4 * ((Nat.factorial 6 : ℝ) / x ^ 6) := by
      simpa only [x, neg_div] using mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 4)
    _ = (4 * (Nat.factorial 6 : ℝ) * 2560000 ^ 6) / (b : ℝ) ^ 6 := by dsimp [x]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hc (by positivity)

private theorem explicit_terminal_quarter_error_le_inverse_sixth {b : ℕ} (hb : 200 ≤ b)
    {C : ℝ} (hC : 0 ≤ C) :
    2 * C / ((b / 4 : ℕ) : ℝ) ^ 6 + 4 * Real.exp (-(b : ℝ) / 2560000) ≤
      (2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hk0 : (0 : ℝ) < ((b / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b / 4)
  have hb8 : (b : ℝ) ≤ 8 * ((b / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 8 * (b / 4))
  have hrec : 1 / ((b / 4 : ℕ) : ℝ) ≤ 8 / (b : ℝ) :=
    (div_le_div_iff₀ hk0 hb0).mpr (by simpa only [one_mul] using hb8)
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((b / 4 : ℕ) : ℝ)) hrec 6)
    (by positivity : 0 ≤ 2 * C)
  have he := explicit_terminal_exp_le_inverse_sixth (b := b) (by omega)
  calc
    _ ≤ (2 * C) * (8 / (b : ℝ)) ^ 6 + ndRootCoreStripConstant / (b : ℝ) ^ 6 := by
      simp only [div_pow, one_pow, mul_one_div] at hp ⊢
      linarith
    _ = _ := by rw [div_pow]; ring

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem explicit_terminalUnitMass_error {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
      (cap width : ℕ → ℕ) (n e K k : ℕ), (U.forwardIterate cap n).rootSpan e →
      1 ≤ k → ndGeom2ShiftedWideSymmetricHorizon (U.forwardIterate cap n).floor + k ≤
        2 * (U.forwardIterate cap n).floor →
      ∀ (X : ℝ) (hX : 0 < X)
      (hi : ∀ i : (U.forwardIterate cap n).state.Label,
        ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
          ((U.forwardIterate cap n).state.root i) < X ∧
        X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
          ((U.forwardIterate cap n).state.root i)),
      |U.forwardCoreTerminalUnitMass cap width n K k X hX hi -
        U.forwardCoreMarkedMass cap width n k (fun _ => 1)| ≤
      (e + 1 : ℝ) * U.coreCapacityBudget cap width n * ((2 / 3 : ℝ) *
        (2 * C / (k : ℝ) ^ A + 4 * Real.exp (-((U.forwardIterate cap n).floor : ℝ) / 2560000) +
          (1 / 2 : ℝ) ^ (K + 1))) := by
  have hrate := explicitShiftedReferenceKernel_error hC hmix
  intro U cap width n e K k he hk hq X hX hi
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  let q := ndGeom2ShiftedWideSymmetricHorizon V.floor + k
  have hkq : k ≤ q := Nat.le_add_left _ _
  let F (a : ℕ) (y : ZMod (3 ^ q)) := ndShiftedReferenceMarkedKernel V.floor a K k y -
    ndSyracuseUnitReferenceDensity k (Tao.taoZModThreeProjection hkq y)
  let S := V.fullTerminalShiftImage X hX hi
  let u := (2 / 3 : ℝ) * (2 * C / (k : ℝ) ^ A +
    4 * Real.exp (-(V.floor : ℝ) / 2560000) + (1 / 2 : ℝ) ^ (K + 1))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hF (a : ℕ) (ha : a ∈ S) : ndTernaryUniformMean q (fun y => |F a y|) ≤ u := by
    have h := hrate V.floor a K k k V.floor_twoHundred
      (V.fullTerminalShiftImage_subset_legal X hX hi ha) hk hk hkq
    convert h using 1
    dsimp [u]
    ring
  have hs := U.abs_core_adaptive_pairing_le_image_capacity cap width n q hq S
    (V.fullTerminalShift X hX hi) (V.mem_fullTerminalShiftImage X hX hi) F hu hF
  have hmark := U.forwardCoreHistogram_referenceMark_pairing cap width n k q hkq
  rw [U.forwardCoreHistogram_pairing] at hmark
  have heq : U.forwardCoreTerminalUnitMass cap width n K k X hX hi -
      U.forwardCoreMarkedMass cap width n k (fun _ => 1) =
      ∑ i, U.forwardCoreOuterWeight cap width n i *
        F (V.fullTerminalShift X hX hi i) (V.state.root i : ZMod (3 ^ q)) := by
    rw [U.forwardCoreTerminalUnitMass_eq_native_kernel cap width n K k hk X hX hi, ← hmark]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [F, q, V]
    ring
  rw [heq]
  apply hs.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast V.fullTerminalShiftImage_card_le he X hX hi)
      (U.coreCapacityBudget_nonneg cap width n)) hu

theorem explicit_quarter_terminalUnitMass_error {A : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt A C) :
    ∀ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
      (cap width : ℕ → ℕ) (e : ℕ), U.rootSpan e → ∀ n,
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
      (hi : ∀ i : V.state.Label,
        ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
        X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
      |U.forwardCoreTerminalUnitMass cap width n (cap n) (V.floor / 4) X hX hi -
        U.coreMarkedSequence cap width n| ≤
      (rootSpanBudget e cap n + 1 : ℝ) * U.coreCapacityBudget cap width n * ((2 / 3 : ℝ) *
        (2 * C / ((V.floor / 4 : ℕ) : ℝ) ^ A + 4 * Real.exp (-(V.floor : ℝ) / 2560000) +
          (1 / 2 : ℝ) ^ (cap n + 1))) := by
  have hrate := explicit_terminalUnitMass_error hC hmix
  intro U cap width e he n V X hX hi
  have hs : V.rootSpan (rootSpanBudget e cap n) := by
    simpa only [V, U.forwardIterate_eq_iterate] using U.iterate_rootSpan he cap n
  have hb := V.floor_twoHundred
  have hq : ndGeom2ShiftedWideSymmetricHorizon V.floor + V.floor / 4 ≤ 2 * V.floor := by
    unfold ndGeom2ShiftedWideSymmetricHorizon ndGeom2ShiftedWideSymmetricWidth
    omega
  exact hrate U cap width n (rootSpanBudget e cap n) (cap n) (V.floor / 4) hs (by omega) hq X hX hi

theorem explicit_terminalUnitMass_le_majorant {C : ℝ}
    (hC : 0 ≤ C) (hmix : Tao.syracFineScaleMixingAt 6 C) :
    ∀ (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
      (cap : ℕ → ℕ) (e L K0 : ℕ), U.rootSpan e →
      (∀ n, cap n ≤ L * (n + 1)) → (∀ n, K0 + n / 100 ≤ cap n) → ∀ n,
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
      (hi : ∀ i : V.state.Label,
        ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
        X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
      |U.forwardCoreTerminalUnitMass cap ndRootCoreWidth n (cap n) (V.floor / 4) X hX hi -
        U.coreMarkedSequence cap ndRootCoreWidth n| ≤
      U.denominator * ndRootTerminalVariationMajorant U.floor e L K0 C n := by
  have hrate := explicit_quarter_terminalUnitMass_error hC hmix
  intro U cap e L K0 he hcap hcaplo n V X hX hi
  have hr := hrate U cap ndRootCoreWidth e he n X hX hi
  have hbudget := U.coreCapacityBudget_le_geometric cap L hcap n
  have herr := explicit_terminal_quarter_error_le_inverse_sixth V.floor_twoHundred hC
  have hi6 : 1 / (V.floor : ℝ) ^ 6 ≤ (1 / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (V.floor : ℝ))
      (U.core_inverse_floor_le_geometric cap n) 6
    simpa only [div_pow, one_pow, mul_pow, ← pow_mul, Nat.mul_comm] using hh
  have hh := mul_le_mul_of_nonneg_left hi6
    (by unfold ndRootCoreStripConstant; positivity : 0 ≤ 2 * C * 8 ^ 6 + ndRootCoreStripConstant)
  simp only [← mul_assoc, mul_one_div] at hh
  have hct := rootCore_cap_failure_le_geometric cap K0 hcaplo n
  have her : 2 * C / ((V.floor / 4 : ℕ) : ℝ) ^ 6 + 4 * Real.exp (-(V.floor : ℝ) / 2560000) +
      (1 / 2 : ℝ) ^ (cap n + 1) ≤
      ((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n +
        (1 / 2 : ℝ) ^ K0 * ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n := by linarith
  have hspan : (rootSpanBudget e cap n + 1 : ℝ) ≤ ((e + L + 4 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hs := rootSpanBudget_le_quadratic e L cap hcap n
    have hn : rootSpanBudget e cap n + 1 ≤ (e + L + 4) * (n + 1) ^ 2 := by
      calc
        _ ≤ (e + L + 3) * (n + 1) ^ 2 + 1 := Nat.add_le_add_right hs 1
        _ ≤ (e + L + 3) * (n + 1) ^ 2 + (n + 1) ^ 2 :=
          Nat.add_le_add_left (by simpa using Nat.pow_le_pow_left (show 1 ≤ n + 1 by omega) 2) _
        _ = _ := by ring
    exact_mod_cast hn
  have hD : 0 ≤ U.denominator := by
    let := U.state.labelFintype
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  have hGrowth : 0 ≤ ndRootCoreGrowth := by norm_num [ndRootCoreGrowth]
  calc
    _ ≤ (((e + L + 4 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
      (U.denominator * ((4 * (U.floor : ℝ) ^ (3 / 5 : ℝ) + 1) * (L + 5) *
        ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor)) *
        ((n + 1 : ℕ) : ℝ) ^ 3 * ndRootCoreGrowth ^ n) * ((2 / 3 : ℝ) *
        (((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n +
          (1 / 2 : ℝ) ^ K0 * ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n)) := by
      apply hr.trans
      apply mul_le_mul
      · exact mul_le_mul hspan hbudget (U.coreCapacityBudget_nonneg cap ndRootCoreWidth n) (by positivity)
      · exact mul_le_mul_of_nonneg_left her (by norm_num)
      · positivity
      · positivity
    _ = _ := by unfold ndRootTerminalVariationMajorant ndRootCoreVariationMajorant; rw [mul_pow, mul_pow]; ring

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end
