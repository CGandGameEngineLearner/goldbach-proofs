import Mathlib.Data.Finset.Preimage
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Conjectures.Collatz.BasinUnitDensity.Density19

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageSignedCenterSum
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

namespace TaoSection7Lemma77

theorem lemma77SignedTranslatedHorizontalKernel_tsum_separated_centers_le
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (shift : ℤ) (s d : ℕ) (centers : Set ℤ)
    (hd : 0 < d)
    (hd2 : (d : ℝ) ^ 2 ≤ 1 + (s : ℝ))
    (hsep : centers.Pairwise
      (fun c₁ c₂ => (d : ℤ) ≤ |c₁ - c₂|)) :
    (∑' center : centers,
      lemma77SignedTranslatedHorizontalKernel
        C (c / 2) shift s center.1) ≤
      (2 * Real.exp ((c / 2) ^ 2) / (d : ℝ)) *
        (C *
          (lemma77HorizontalGaussianCountConstant ((c / 4) ^ 2) +
            lemma77HorizontalLinearCountConstant (c / 4))) := by
  let K : ℤ → ℝ := fun z =>
    lemma77SignedTranslatedHorizontalKernel C (c / 4) shift s z
  let A : ℝ := 2 * Real.exp ((c / 2) ^ 2) / (d : ℝ)
  have hc2 : 0 < c / 2 := by positivity
  have hc4 : 0 < c / 4 := by positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK0 : ∀ z, 0 ≤ K z := by
    intro z
    exact lemma77SignedTranslatedHorizontalKernel_nonneg hC shift s z
  have hK : Summable K := by
    simpa [K] using
      lemma77SignedTranslatedHorizontalKernel_summable
        (C := C) hc4 shift s
  have hwindow0 : ∀ center : centers,
      0 ≤ (taoSection7CenteredHalfOpenIntWindow d center.1).sum K := by
    intro center
    exact Finset.sum_nonneg fun z _ => hK0 z
  have hwindow : Summable fun center : centers =>
      (taoSection7CenteredHalfOpenIntWindow d center.1).sum K := by
    refine summable_of_sum_le (c := ∑' z : ℤ, K z) hwindow0 ?_
    intro u
    have hdisj :
        ((u : Set centers)).PairwiseDisjoint
          (fun center =>
            taoSection7CenteredHalfOpenIntWindow d center.1) := by
      intro i _hi j _hj hij
      apply taoSection7CenteredHalfOpenIntWindow_disjoint_of_width_le_abs_sub
      exact hsep i.2 j.2 (fun h => hij (Subtype.ext h))
    have hu :=
      taoSection7_tsum_finset_sum_le_tsum_of_pairwiseDisjoint
        (u : Set centers)
        (fun center : centers =>
          taoSection7CenteredHalfOpenIntWindow d center.1)
        K hdisj hK0 hK
    have heq :
        (∑' i : (u : Set centers),
          (taoSection7CenteredHalfOpenIntWindow d i.1.1).sum K) =
          u.sum (fun i =>
            (taoSection7CenteredHalfOpenIntWindow d i.1).sum K) := by
      rw [tsum_fintype, ← Finset.attach_eq_univ]
      exact Finset.sum_attach u
        (fun i : centers =>
          (taoSection7CenteredHalfOpenIntWindow d i.1).sum K)
    simpa only [heq] using hu
  have hleft : Summable fun center : centers =>
      lemma77SignedTranslatedHorizontalKernel
        C (c / 2) shift s center.1 := by
    simpa only [Function.comp_apply] using!
      (lemma77SignedTranslatedHorizontalKernel_summable
        (C := C) hc2 shift s).comp_injective Subtype.val_injective
  have hright : Summable fun center : centers =>
      A * (taoSection7CenteredHalfOpenIntWindow d center.1).sum K :=
    hwindow.mul_left A
  have hpoint (center : centers) :
      lemma77SignedTranslatedHorizontalKernel
          C (c / 2) shift s center.1 ≤
        A * (taoSection7CenteredHalfOpenIntWindow d center.1).sum K := by
    simpa [A, K] using
      lemma77SignedTranslatedHorizontalKernel_centeredHalfOpen_localAverage_le
        hC hc shift s d center.1 hd hd2
  have havg := hleft.tsum_le_tsum hpoint hright
  have hflat :=
    taoSection7_tsum_centeredHalfOpenIntWindow_le_tsum
      centers d K hsep hK0 hK
  have htotal :
      (∑' z : ℤ, K z) ≤
        C * (lemma77HorizontalGaussianCountConstant ((c / 4) ^ 2) +
          lemma77HorizontalLinearCountConstant (c / 4)) := by
    simpa [K] using
      lemma77SignedTranslatedHorizontalKernel_tsum_le
        hC hc4 shift s
  calc
    _ ≤ ∑' center : centers,
        A * (taoSection7CenteredHalfOpenIntWindow d center.1).sum K := havg
    _ = A * ∑' center : centers,
        (taoSection7CenteredHalfOpenIntWindow d center.1).sum K := by
      rw [tsum_mul_left]
    _ ≤ A * ∑' z : ℤ, K z := mul_le_mul_of_nonneg_left hflat hA
    _ ≤ _ := by
      simpa [A] using mul_le_mul_of_nonneg_left htotal hA

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.CanonicalFirstPassageSigmaCenters
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

namespace TaoSection7Lemma710

def sigmaHorizontalCoord (p : TaoSection7Point) : ℤ :=
  ((p.j : ℕ) : ℤ)

def sigmaSeparationScale (sMin : ℝ) : ℝ :=
  (Real.log 2 / (4 * Real.log 9)) * sMin

def sigmaHorizontalCenters
    (family : Set TaoSection7Triangle)
    (old : TaoSection7Triangle) (sMin K B : ℝ) : Set ℤ :=
  sigmaHorizontalCoord '' Sigma family old sMin K B

theorem sigmaHorizontalCoord_injOn
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {sMin K B : ℝ} :
    Set.InjOn sigmaHorizontalCoord (Sigma family old sMin K B) := by
  intro p hp q hq hj
  have hj' : p.j = q.j := by
    apply Subtype.ext
    change ((p.j : ℕ) : ℤ) = ((q.j : ℕ) : ℤ) at hj
    exact Int.ofNat.inj hj
  have hl' : p.l = q.l := by
    rw [sigma_same_horizontal hp, sigma_same_horizontal hq]
  cases p
  cases q
  simp_all

def sigmaEquivHorizontalCenters
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {sMin K B : ℝ} :
    (Sigma family old sMin K B) ≃
      sigmaHorizontalCenters family old sMin K B :=
  Equiv.Set.imageOfInjOn sigmaHorizontalCoord _ sigmaHorizontalCoord_injOn

theorem tsum_sigma_eq_tsum_horizontalCenters
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {sMin K B : ℝ}
    (f : ℤ → ℝ) :
    (∑' p : Sigma family old sMin K B,
      f (sigmaHorizontalCoord p.1)) =
      ∑' z : sigmaHorizontalCenters family old sMin K B, f z.1 := by
  simpa using!
    (sigmaEquivHorizontalCenters
      (family := family) (old := old) (sMin := sMin) (K := K) (B := B)).tsum_eq
        (fun z => f z.1)

theorem natFloor_sq_le_of_sq_le
    {D S : ℝ} (hD : 0 ≤ D) (hDS : D ^ 2 ≤ S) :
    (Nat.floor D : ℝ) ^ 2 ≤ S := by
  have hfloor : (Nat.floor D : ℝ) ≤ D := Nat.floor_le hD
  have hfloor_nonneg : (0 : ℝ) ≤ (Nat.floor D : ℝ) := Nat.cast_nonneg _
  exact (pow_le_pow_left₀ hfloor_nonneg hfloor 2).trans hDS

theorem sigmaHorizontalCenters_pairwise_floorSeparation
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {sMin K B : ℝ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (habsorb : TaoSection7Triangle.lemma710GapAbsorbs K B sMin) :
    (sigmaHorizontalCenters family old sMin K B).Pairwise
      (fun z₁ z₂ =>
        (Nat.floor (sigmaSeparationScale sMin) : ℤ) ≤ |z₁ - z₂|) := by
  rintro z₁ ⟨p, hp, rfl⟩ z₂ ⟨q, hq, rfl⟩ hne
  have hpq : p ≠ q := by
    intro hpq
    apply hne
    simp [hpq]
  have hscale_nonneg : 0 ≤ sigmaSeparationScale sMin := by
    exact separationScale_nonneg_of_gapAbsorbs habsorb
  have hdist :=
    sigma_distSq_ge_of_pairwiseDisjoint_autoRows hpair habsorb hp hq hpq
  have hdist' :
      (sigmaSeparationScale sMin) ^ 2 ≤
        ((((p.j : ℕ) : ℝ) - ((q.j : ℕ) : ℝ)) ^ 2) := by
    simpa [sigmaSeparationScale, TaoSection7Point.distSq,
      TaoSection7Point.jReal, TaoSection7Point.lReal,
      sigma_same_horizontal hp, sigma_same_horizontal hq] using hdist
  have hgap_real :
      sigmaSeparationScale sMin ≤
        |(((p.j : ℕ) : ℝ) - ((q.j : ℕ) : ℝ))| := by
    have habs_nonneg :
        0 ≤ |(((p.j : ℕ) : ℝ) - ((q.j : ℕ) : ℝ))| := abs_nonneg _
    have habs_sq :
        |(((p.j : ℕ) : ℝ) - ((q.j : ℕ) : ℝ))| ^ 2 =
          (((p.j : ℕ) : ℝ) - ((q.j : ℕ) : ℝ)) ^ 2 := sq_abs _
    nlinarith
  have hfloor_real :
      (Nat.floor (sigmaSeparationScale sMin) : ℝ) ≤
        |(((p.j : ℕ) : ℝ) - ((q.j : ℕ) : ℝ))| :=
    (Nat.floor_le hscale_nonneg).trans hgap_real
  have hfloor_cast :
      (((Nat.floor (sigmaSeparationScale sMin) : ℤ) : ℝ)) ≤
        ((|sigmaHorizontalCoord p - sigmaHorizontalCoord q| : ℤ) : ℝ) := by
    simpa [sigmaHorizontalCoord] using hfloor_real
  exact_mod_cast hfloor_cast

theorem lemma77SignedTranslatedHorizontalKernel_tsum_sigma_le
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {sMin K B : ℝ}
    {C c : ℝ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (habsorb : TaoSection7Triangle.lemma710GapAbsorbs K B sMin)
    (hC : 0 ≤ C) (hc : 0 < c)
    (shift : ℤ) (s : ℕ)
    (hscale : 1 ≤ sigmaSeparationScale sMin)
    (hwidth : (sigmaSeparationScale sMin) ^ 2 ≤ 1 + (s : ℝ)) :
    (∑' p : Sigma family old sMin K B,
      TaoSection7Lemma77.lemma77SignedTranslatedHorizontalKernel
        C (c / 2) shift s (sigmaHorizontalCoord p.1)) ≤
      (2 * Real.exp ((c / 2) ^ 2) /
          (Nat.floor (sigmaSeparationScale sMin) : ℝ)) *
        (C *
          (TaoSection7Lemma77.lemma77HorizontalGaussianCountConstant
              ((c / 4) ^ 2) +
            TaoSection7Lemma77.lemma77HorizontalLinearCountConstant (c / 4))) := by
  rw [tsum_sigma_eq_tsum_horizontalCenters]
  apply
    TaoSection7Lemma77.lemma77SignedTranslatedHorizontalKernel_tsum_separated_centers_le
      hC hc shift s (Nat.floor (sigmaSeparationScale sMin))
  · exact Nat.floor_pos.mpr hscale
  · exact natFloor_sq_le_of_sq_le
      (le_trans (by norm_num) hscale) hwidth
  · exact sigmaHorizontalCenters_pairwise_floorSeparation hpair habsorb

end TaoSection7Lemma710

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.PMFIntWindowUnion
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

@[simp]
theorem card_taoSection7IntIccWindow (R : ℕ) (c : ℤ) :
    (taoSection7IntIccWindow R c).card = 2 * R + 1 := by
  rw [taoSection7IntIccWindow, Int.card_Icc]
  omega

theorem taoSection7PMF_intIccWindowUnion_outerMeasure_le
    {α : Type*} (pmf : PMF α) (coord : α → ℤ)
    (hcoord : Function.Injective coord)
    (centers : Set ℤ) (R : ℕ) (bound : ℤ → ENNReal)
    (hpoint : ∀ c : centers, ∀ x : α,
      coord x ∈ taoSection7IntIccWindow R c.1 →
        pmf x ≤ bound c.1) :
    pmf.toOuterMeasure
        {x | ∃ c : centers,
          coord x ∈ taoSection7IntIccWindow R c.1} ≤
      ((2 * R + 1 : ℕ) : ENNReal) *
        ∑' c : centers, bound c.1 := by
  classical
  have hevent :
      {x | ∃ c : centers,
          coord x ∈ taoSection7IntIccWindow R c.1} =
        ⋃ c : centers,
          coord ⁻¹' (↑(taoSection7IntIccWindow R c.1) : Set ℤ) := by
    ext x
    simp
  rw [hevent]
  calc
    pmf.toOuterMeasure
        (⋃ c : centers,
          coord ⁻¹' (↑(taoSection7IntIccWindow R c.1) : Set ℤ)) ≤
      ∑' c : centers,
        pmf.toOuterMeasure
          (coord ⁻¹' (↑(taoSection7IntIccWindow R c.1) : Set ℤ)) :=
      MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' c : centers,
        ((2 * R + 1 : ℕ) : ENNReal) * bound c.1 := by
      apply tsum_le_tsum
      intro c
      let window := taoSection7IntIccWindow R c.1
      let fiber := window.preimage coord hcoord.injOn
      have hcard : fiber.card ≤ 2 * R + 1 := by
        have hmaps : Set.MapsTo coord (↑fiber : Set α) (↑window : Set ℤ) := by
          intro x hx
          simpa [fiber] using hx
        have hle : fiber.card ≤ window.card :=
          Finset.card_le_card_of_injOn coord hmaps hcoord.injOn
        simpa [window] using hle
      calc
        pmf.toOuterMeasure
            (coord ⁻¹' (↑(taoSection7IntIccWindow R c.1) : Set ℤ)) =
          pmf.toOuterMeasure (↑fiber : Set α) := by
            simp [fiber, window]
        _ = ∑ x ∈ fiber, pmf x := pmf.toOuterMeasure_apply_finset fiber
        _ ≤ ∑ x ∈ fiber, bound c.1 := by
          apply Finset.sum_le_sum
          intro x hx
          apply hpoint c x
          simpa [fiber, window] using hx
        _ = (fiber.card : ENNReal) * bound c.1 := by simp
        _ ≤ ((2 * R + 1 : ℕ) : ENNReal) * bound c.1 := by
          gcongr
    _ = ((2 * R + 1 : ℕ) : ENNReal) *
        ∑' c : centers, bound c.1 := by
      rw [ENNReal.tsum_mul_left]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEStarMass
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79CanonicalEndpointFreshEStarAt
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut p : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  {atom |
    taoSection7Case3LargeTriangleEvent
      (lemma79EndpointFreshPointAt entry atom) family p
      (taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p)}

theorem lemma79CanonicalEndpointFreshEStarEvent_eq_biUnion_range
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut T R : ℕ) :
    lemma79CanonicalEndpointFreshEStarEvent entry family base Kcut T R =
      ⋃ p ∈ Finset.range
          (lemma79CanonicalSurvivalMaxTime base Kcut T R + 1),
        lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p := by
  ext atom
  simp [lemma79CanonicalEndpointFreshEStarEvent,
    lemma79CanonicalEndpointFreshEStarAt,
    taoSection7Case3LargeTriangleEvent]

theorem lemma79CanonicalEndpointFreshEStarEvent_outerMeasure_le_sum
    (μ : PMF ((ℕ × ℤ) × List TaoSection7RenewalPoint))
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut T R : ℕ) :
    μ.toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarEvent
          entry family base Kcut T R) ≤
      ∑ p ∈ Finset.range
          (lemma79CanonicalSurvivalMaxTime base Kcut T R + 1),
        μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarAt
            entry family base Kcut p) := by
  rw [lemma79CanonicalEndpointFreshEStarEvent_eq_biUnion_range]
  exact MeasureTheory.measure_biUnion_finset_le _ _

theorem lemma79CanonicalEndpointFreshEStarEvent_toReal_le_sum
    (μ : PMF ((ℕ × ℤ) × List TaoSection7RenewalPoint))
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut T R : ℕ) :
    (μ.toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarEvent
          entry family base Kcut T R)).toReal ≤
      ∑ p ∈ Finset.range
          (lemma79CanonicalSurvivalMaxTime base Kcut T R + 1),
        (μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarAt
            entry family base Kcut p)).toReal := by
  have hnative :=
    lemma79CanonicalEndpointFreshEStarEvent_outerMeasure_le_sum
      μ entry family base Kcut T R
  have hsumTop :
      (∑ p ∈ Finset.range
          (lemma79CanonicalSurvivalMaxTime base Kcut T R + 1),
        μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarAt
            entry family base Kcut p)) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro p hp
    exact taoSection7PMFEventMass_ne_top μ _
  have hreal := ENNReal.toReal_mono hsumTop hnative
  rw [ENNReal.toReal_sum] at hreal
  · exact hreal
  · intro p hp
    exact taoSection7PMFEventMass_ne_top μ _

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEStarFiber
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7PMFBindPair_eventMass_le_of_fiber
    {α β : Type*} (π : PMF α) (τ : PMF β)
    (Event : Set (α × β)) (B : ENNReal)
    (hfiber : ∀ b ∈ τ.support,
      π.toOuterMeasure {a | (a, b) ∈ Event} ≤ B) :
    (π.bind fun a => τ.map fun b => (a, b)).toOuterMeasure Event ≤ B := by
  have hcomm :
      π.bind (fun a => τ.map fun b => (a, b)) =
        τ.bind (fun b => π.map fun a => (a, b)) := by
    simpa only [PMF.map, Function.comp_apply] using!
      (PMF.bind_comm π τ (fun a b => PMF.pure (a, b)))
  rw [hcomm, PMF.toOuterMeasure_bind_apply]
  calc
    (∑' b, τ b * (π.map fun a => (a, b)).toOuterMeasure Event) ≤
        ∑' b, τ b * B := by
      apply tsum_le_tsum
      intro b
      by_cases hb : b ∈ τ.support
      · apply mul_le_mul_right
        rw [PMF.toOuterMeasure_map_apply]
        exact hfiber b hb
      · have hτb : τ b = 0 := (τ.apply_eq_zero_iff b).2 hb
        simp [hτb]
    _ = B := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79CanonicalEndpointFreshEStarEndpointSection
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut p : ℕ) (fresh : List TaoSection7RenewalPoint) :
    Set (ℕ × ℤ) :=
  {endpoint |
    ∃ Delta : TaoSection7Triangle,
      Delta ∈ family ∧
      Delta.Mem
        (lemma77RenewalPointOfRelativeEndpoint entry
          (endpoint.1 + lemma77HoldPrefixHorizontalDelta p fresh,
            endpoint.2 +
              lemma77HoldPrefixVerticalIncrement entry p fresh)).toPoint ∧
      taoSection7Case3LargeTriangleBoundWithBase
          (base : ℝ) Kcut p ≤ Delta.size}

theorem lemma79CanonicalEndpointFreshEStarAt_mem_iff_endpointSection
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (base Kcut p : ℕ) (endpoint : ℕ × ℤ)
    (fresh : List TaoSection7RenewalPoint) :
    (endpoint, fresh) ∈
        lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p ↔
      endpoint ∈ lemma79CanonicalEndpointFreshEStarEndpointSection
        entry family base Kcut p fresh := by
  simp only [lemma79CanonicalEndpointFreshEStarAt,
    taoSection7Case3LargeTriangleEvent, Set.mem_ofPred_eq,
    lemma79CanonicalEndpointFreshEStarEndpointSection,
    lemma79EndpointFreshPointAt, lemma79EndpointFreshOrigin]
  rw [lemma79EndpointFresh_pathPoint_eq_relativeEndpoint]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEStarEprime
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79CanonicalEndpointFreshEprimeAt
    (entry : TaoSection7RenewalPoint)
    (old : TaoSection7Triangle)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ)
    (p : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  {atom |
    EprimeSourceEvent
      (lemma77RenewalPointOfRelativeEndpoint entry atom.1)
      old horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold (atom.2.take p)}

noncomputable def lemma79CanonicalEndpointFreshEprimeEndpointSection
    (entry : TaoSection7RenewalPoint)
    (old : TaoSection7Triangle)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ)
    (p : ℕ) (fresh : List TaoSection7RenewalPoint) :
    Set (ℕ × ℤ) :=
  {endpoint |
    (endpoint, fresh) ∈
      lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
        verticalSourceThreshold horizontalSourceThreshold p}

theorem lemma79CanonicalEndpointFreshEprimeEndpointSection_mem_iff
    (entry : TaoSection7RenewalPoint)
    (old : TaoSection7Triangle)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ)
    (p : ℕ) (fresh : List TaoSection7RenewalPoint)
    (hp : p ≤ fresh.length) (endpoint : ℕ × ℤ) :
    endpoint ∈
        lemma79CanonicalEndpointFreshEprimeEndpointSection
          entry old horizontalCenter verticalSourceThreshold
            horizontalSourceThreshold p fresh ↔
      verticalSourceThreshold ≤
          (((lemma79EndpointFreshPointAt entry (endpoint, fresh) p).l -
            old.cornerL : ℤ) : ℝ) ∨
        horizontalSourceThreshold ≤
          |(((lemma79EndpointFreshPointAt entry (endpoint, fresh) p).j : ℕ) : ℝ) -
            horizontalCenter| := by
  simp only [lemma79CanonicalEndpointFreshEprimeEndpointSection,
    lemma79CanonicalEndpointFreshEprimeAt, EprimeSourceEvent,
    EprimeVerticalSourceEvent, EprimeHorizontalSourceEvent, Set.mem_ofPred_eq]
  rw [List.length_take, Nat.min_eq_left hp]
  rw [renewalPathPoint_take_eq_of_le _ _ p p le_rfl]
  rfl

noncomputable def lemma79CanonicalEndpointFreshEStarEprimeAt
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p ∩
    lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
      verticalSourceThreshold horizontalSourceThreshold p

noncomputable def lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p ∩
    (lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
      verticalSourceThreshold horizontalSourceThreshold p)ᶜ

theorem lemma79CanonicalEndpointFreshEStarAt_eq_eprime_union_outside
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ) :
    lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p =
      lemma79CanonicalEndpointFreshEStarEprimeAt entry family old base Kcut p
        horizontalCenter verticalSourceThreshold horizontalSourceThreshold ∪
      lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
        entry family old base Kcut p horizontalCenter
          verticalSourceThreshold horizontalSourceThreshold := by
  ext atom
  simp [lemma79CanonicalEndpointFreshEStarEprimeAt,
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt]

theorem lemma79CanonicalEndpointFreshEStarEprimeAt_subset_eprime
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ) :
    lemma79CanonicalEndpointFreshEStarEprimeAt
        entry family old base Kcut p horizontalCenter
          verticalSourceThreshold horizontalSourceThreshold ⊆
      lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
        verticalSourceThreshold horizontalSourceThreshold p := by
  intro atom hatom
  exact hatom.2

theorem lemma79CanonicalEndpointFreshEStarAt_outerMeasure_le_eprime_add_outside
    (μ : PMF ((ℕ × ℤ) × List TaoSection7RenewalPoint))
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ) :
    μ.toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarAt entry family base Kcut p) ≤
      μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold p) +
        μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
            entry family old base Kcut p horizontalCenter
              verticalSourceThreshold horizontalSourceThreshold) := by
  rw [lemma79CanonicalEndpointFreshEStarAt_eq_eprime_union_outside]
  calc
    μ.toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarEprimeAt
            entry family old base Kcut p horizontalCenter
              verticalSourceThreshold horizontalSourceThreshold ∪
          lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
            entry family old base Kcut p horizontalCenter
              verticalSourceThreshold horizontalSourceThreshold) ≤
      μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarEprimeAt
            entry family old base Kcut p horizontalCenter
              verticalSourceThreshold horizontalSourceThreshold) +
        μ.toOuterMeasure
          (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
            entry family old base Kcut p horizontalCenter
              verticalSourceThreshold horizontalSourceThreshold) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ _ := add_le_add_left
      (μ.toOuterMeasure.mono
        (lemma79CanonicalEndpointFreshEStarEprimeAt_subset_eprime
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold)) _

noncomputable def
    lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ)
    (fresh : List TaoSection7RenewalPoint) : Set (ℕ × ℤ) :=
  lemma79CanonicalEndpointFreshEStarEndpointSection
      entry family base Kcut p fresh ∩
    (lemma79CanonicalEndpointFreshEprimeEndpointSection
      entry old horizontalCenter verticalSourceThreshold
        horizontalSourceThreshold p fresh)ᶜ

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeNearSigma
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_to_center_nearSigma
    {J eventBase Kcut p fpGap : ℕ}
    {entry : TaoSection7RenewalPoint}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {old : TaoSection7Triangle}
    {horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold sMin S Lerr Jerr gap K B Jgeo R : ℝ}
    (hpJ : p ≤ J)
    (hne : lemma79CanonicalEndpointFreshPMF J entry fpGap atom ≠ 0)
    (hgapAlign : old.cornerL - entry.l = (fpGap : ℤ))
    (hatom : atom ∈
      lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
        entry family old eventBase Kcut p horizontalCenter
          verticalSourceThreshold horizontalSourceThreshold)
    (hbase : old.Mem entry.toPoint)
    (hS : S = ((old.cornerL - entry.toPoint.l : ℤ) : ℝ))
    (hcenter : horizontalCenter = entry.toPoint.jReal + S / 4)
    (hV : verticalSourceThreshold ≤ Lerr)
    (hJerr : horizontalSourceThreshold ≤ Jerr)
    (hgap0 : 0 ≤ gap)
    (hL0 : 0 ≤ Lerr)
    (hJ0 : 0 ≤ Jerr)
    (hmargin :
      Jerr + ((Real.log 2 / Real.log 9) * Lerr + 1) ≤
        S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)))
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hold : old ∈ family)
    (hsize :
      sMin ≤ taoSection7Case3LargeTriangleBoundWithBase
        (eventBase : ℝ) Kcut p)
    (hJgeo : (Real.log 2 / Real.log 9) * (K * B + K * B) ≤ Jgeo)
    (hradius : Jgeo ^ 2 + (K * B) ^ 2 ≤ R ^ 2)
    (hgapKB : gap ≤ K * B)
    (hLerrKB : Lerr ≤ K * B) :
    ∃ _c : Center family old sMin K B,
      NearSigma R (Sigma family old sMin K B)
        (lemma79EndpointFreshPointAt entry atom p) := by
  rcases hatom with
    ⟨⟨new, hnew_family, hnew_mem, hnew_size⟩, hnotEprime⟩
  have hpLen : p ≤ atom.2.length :=
    (lemma79CanonicalEndpointFreshPMF_used_fresh_support hpJ hne).1
  have hnotEndpoint :
      atom.1 ∉ lemma79CanonicalEndpointFreshEprimeEndpointSection
        entry old horizontalCenter verticalSourceThreshold
          horizontalSourceThreshold p atom.2 := by
    exact hnotEprime
  have hnotBounds :
      ¬ (verticalSourceThreshold ≤
          (((lemma79EndpointFreshPointAt entry atom p).l -
            old.cornerL : ℤ) : ℝ) ∨
        horizontalSourceThreshold ≤
          |(((lemma79EndpointFreshPointAt entry atom p).j : ℕ) : ℝ) -
            horizontalCenter|) := by
    intro hbounds
    exact hnotEndpoint
      ((lemma79CanonicalEndpointFreshEprimeEndpointSection_mem_iff
        entry old horizontalCenter verticalSourceThreshold
          horizontalSourceThreshold p atom.2 hpLen atom.1).2 hbounds)
  have hlowerInt :
      old.cornerL < (lemma79EndpointFreshPointAt entry atom p).l :=
    lemma79CanonicalEndpointFreshPMF_cornerL_lt_pointAt
      hne hpJ hgapAlign
  have hlower :
      (old.cornerL : ℝ) ≤
        (lemma79EndpointFreshPointAt entry atom p).lReal := by
    change (old.cornerL : ℝ) ≤
      ((lemma79EndpointFreshPointAt entry atom p).l : ℝ)
    exact_mod_cast hlowerInt.le
  have hupper :
      (lemma79EndpointFreshPointAt entry atom p).lReal -
          (old.cornerL : ℝ) ≤ Lerr := by
    have hlt :
        (((lemma79EndpointFreshPointAt entry atom p).l -
          old.cornerL : ℤ) : ℝ) < verticalSourceThreshold := by
      exact lt_of_not_ge (fun h => hnotBounds (Or.inl h))
    exact le_trans (by simpa [TaoSection7Point.lReal] using hlt.le) hV
  have hj :
      |(lemma79EndpointFreshPointAt entry atom p).jReal -
          (entry.toPoint.jReal + S / 4)| ≤ Jerr := by
    have hlt :
        |(((lemma79EndpointFreshPointAt entry atom p).j : ℕ) : ℝ) -
            horizontalCenter| < horizontalSourceThreshold := by
      exact lt_of_not_ge (fun h => hnotBounds (Or.inr h))
    rw [← hcenter]
    exact le_trans (by simpa [TaoSection7Point.jReal] using hlt.le) hJerr
  have hnew_ne_old : new ≠ old := by
    intro heq
    subst new
    have hheight := TaoSection7Triangle.mem_height_le hnew_mem
    omega
  have hrow :
      OutsideEprimeBadLowerTipRowData old new entry.toPoint
        (lemma79EndpointFreshPointAt entry atom p) S Lerr Jerr gap :=
    outsideEprimeBadLowerTipRowData_of_endpoint_estimates
      hbase hnew_mem hS hlower hupper hj hgap0 hL0 hJ0 hmargin
  have hraw :
      RawOutsideEprimeCommonPointEndpointData old new
        (lemma79EndpointFreshPointAt entry atom p) gap K B :=
    rawOutsideEprimeCommonPointEndpointData_of_rowData
      hrow hgapKB hLerrKB
  rcases rawOutsideEprimeCommonPointEndpointData_to_center_nearSigma
      hpair hold hnew_family hnew_ne_old (hsize.trans hnew_size)
      hJgeo hradius hraw with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeFiber
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79EndpointFreshHorizontalShift
    (entry : TaoSection7RenewalPoint) (p : ℕ)
    (fresh : List TaoSection7RenewalPoint) : ℤ :=
  ((entry.j : ℕ) : ℤ) +
    (lemma77HoldPrefixHorizontalDelta p fresh : ℤ)

noncomputable def lemma79EndpointFreshNearSigmaHorizontalEvent
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (sMin K B : ℝ) (p R : ℕ)
    (fresh : List TaoSection7RenewalPoint) : Set ℕ :=
  {r |
    ∃ q : TaoSection7Point,
      q ∈ Sigma family old sMin K B ∧
        (r : ℤ) + lemma79EndpointFreshHorizontalShift entry p fresh ∈
          taoSection7IntIccWindow R (((q.j : ℕ) : ℤ))}

theorem
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_mem_iff_endpointSection
    (entry : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold
      horizontalSourceThreshold : ℝ)
    (endpoint : ℕ × ℤ) (fresh : List TaoSection7RenewalPoint) :
    (endpoint, fresh) ∈
        lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold ↔
      endpoint ∈
        lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh := by
  simp only [lemma79CanonicalEndpointFreshEStarOutsideEprimeAt,
    lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection,
    Set.mem_inter_iff, Set.mem_compl_iff]
  rw [lemma79CanonicalEndpointFreshEStarAt_mem_iff_endpointSection]
  rfl

theorem lemma79EndpointFreshNearSigmaHorizontalEvent_mem_of_nearSigma
    {entry : TaoSection7RenewalPoint}
    {endpoint : ℕ × ℤ} {fresh : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {old : TaoSection7Triangle}
    {sMin K B : ℝ} {p R : ℕ}
    (hnear :
      NearSigma (R : ℝ) (Sigma family old sMin K B)
        (lemma79EndpointFreshPointAt entry (endpoint, fresh) p)) :
    endpoint.1 ∈
      lemma79EndpointFreshNearSigmaHorizontalEvent
        entry family old sMin K B p R fresh := by
  rcases hnear with ⟨q, hq, hdist⟩
  refine ⟨q, hq, ?_⟩
  have hj := j_mem_intWindow_of_distSq_le hdist
  simpa [lemma79EndpointFreshPointAt, lemma79EndpointFreshOrigin,
    lemma79EndpointFreshHorizontalShift,
    lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta,
    lemma77RenewalPointOfRelativeEndpoint_j, add_assoc, add_comm, add_left_comm] using hj

theorem
    lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection_outerMeasure_le_horizontalNearSigma
    {fpGap base Kcut p R : ℕ}
    {entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {old : TaoSection7Triangle}
    {horizontalCenter verticalSourceThreshold horizontalSourceThreshold
      sMin K B : ℝ}
    (fresh : List TaoSection7RenewalPoint)
    (hnear : ∀ endpoint,
      lemma77CanonicalFirstPassageEndpointPMF entry fpGap endpoint ≠ 0 →
      endpoint ∈
        lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh →
      NearSigma (R : ℝ) (Sigma family old sMin K B)
        (lemma79EndpointFreshPointAt entry (endpoint, fresh) p)) :
    (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh) ≤
      (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh) := by
  calc
    (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh) ≤
      (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        {endpoint |
          endpoint.1 ∈ lemma79EndpointFreshNearSigmaHorizontalEvent
            entry family old sMin K B p R fresh} := by
      apply (lemma77CanonicalFirstPassageEndpointPMF
        entry fpGap).toOuterMeasure_mono
      rintro endpoint ⟨hsection, hsupport⟩
      exact lemma79EndpointFreshNearSigmaHorizontalEvent_mem_of_nearSigma
        (hnear endpoint hsupport hsection)
    _ = (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh) := by
      change
        (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
            (Prod.fst ⁻¹' lemma79EndpointFreshNearSigmaHorizontalEvent
              entry family old sMin K B p R fresh) =
          ((lemma77CanonicalFirstPassageEndpointPMF entry fpGap).map
            Prod.fst).toOuterMeasure
              (lemma79EndpointFreshNearSigmaHorizontalEvent
                entry family old sMin K B p R fresh)
      rw [PMF.toOuterMeasure_map_apply]

theorem
    lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection_outerMeasure_le_horizontalEvent
    {J fpGap base Kcut p R : ℕ}
    {entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {old : TaoSection7Triangle}
    {horizontalCenter verticalSourceThreshold horizontalSourceThreshold
      sMin S Lerr Jerr gap K B Jgeo : ℝ}
    (fresh : List TaoSection7RenewalPoint)
    (hfresh : fresh ∈ (taoSection7HoldListPMF J).support)
    (hpJ : p ≤ J)
    (hgapAlign : old.cornerL - entry.l = (fpGap : ℤ))
    (hbase : old.Mem entry.toPoint)
    (hS : S = ((old.cornerL - entry.toPoint.l : ℤ) : ℝ))
    (hcenter : horizontalCenter = entry.toPoint.jReal + S / 4)
    (hV : verticalSourceThreshold ≤ Lerr)
    (hJerr : horizontalSourceThreshold ≤ Jerr)
    (hgap0 : 0 ≤ gap)
    (hL0 : 0 ≤ Lerr)
    (hJ0 : 0 ≤ Jerr)
    (hmargin :
      Jerr + ((Real.log 2 / Real.log 9) * Lerr + 1) ≤
        S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)))
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hold : old ∈ family)
    (hsize :
      sMin ≤ taoSection7Case3LargeTriangleBoundWithBase
        (base : ℝ) Kcut p)
    (hJgeo : (Real.log 2 / Real.log 9) * (K * B + K * B) ≤ Jgeo)
    (hradius : Jgeo ^ 2 + (K * B) ^ 2 ≤ (R : ℝ) ^ 2)
    (hgapKB : gap ≤ K * B)
    (hLerrKB : Lerr ≤ K * B) :
    (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh) ≤
      (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh) := by
  apply
    lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection_outerMeasure_le_horizontalNearSigma
  intro endpoint hendpoint hsection
  have hjoint :
      lemma79CanonicalEndpointFreshPMF J entry fpGap
          (endpoint, fresh) ≠ 0 := by
    rw [lemma79CanonicalEndpointFreshPMF_apply]
    exact mul_ne_zero hendpoint hfresh
  have hatom :
      (endpoint, fresh) ∈
        lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold :=
    (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_mem_iff_endpointSection
      entry family old base Kcut p horizontalCenter
        verticalSourceThreshold horizontalSourceThreshold endpoint fresh).2
      hsection
  rcases
      lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_to_center_nearSigma
        hpJ hjoint hgapAlign hatom hbase hS hcenter hV hJerr hgap0 hL0 hJ0
          hmargin hpair hold hsize hJgeo hradius hgapKB hLerrKB with
    ⟨c, hc⟩
  exact hc

theorem
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_outerMeasure_le_of_fresh_fibers
    (J : ℕ) (entry : TaoSection7RenewalPoint) (fpGap : ℕ)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (base Kcut p : ℕ)
    (horizontalCenter verticalSourceThreshold horizontalSourceThreshold : ℝ)
    (Bbound : ENNReal)
    (hfiber : ∀ fresh ∈ (taoSection7HoldListPMF J).support,
      (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh) ≤ Bbound) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold) ≤ Bbound := by
  apply taoSection7PMFBindPair_eventMass_le_of_fiber
  intro fresh hfresh
  calc
    (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        {endpoint |
          (endpoint, fresh) ∈
            lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
              entry family old base Kcut p horizontalCenter
                verticalSourceThreshold horizontalSourceThreshold} =
      (lemma77CanonicalFirstPassageEndpointPMF entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold fresh) := by
      congr 1
      ext endpoint
      exact
        lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_mem_iff_endpointSection
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold endpoint fresh
    _ ≤ Bbound := hfiber fresh hfresh

theorem
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_outerMeasure_le_of_horizontalEvents
    {J fpGap base Kcut p R : ℕ}
    {entry : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {old : TaoSection7Triangle}
    {horizontalCenter verticalSourceThreshold horizontalSourceThreshold
      sMin S Lerr Jerr gap K B Jgeo : ℝ}
    {Bbound : ENNReal}
    (hpJ : p ≤ J)
    (hgapAlign : old.cornerL - entry.l = (fpGap : ℤ))
    (hbase : old.Mem entry.toPoint)
    (hS : S = ((old.cornerL - entry.toPoint.l : ℤ) : ℝ))
    (hcenter : horizontalCenter = entry.toPoint.jReal + S / 4)
    (hV : verticalSourceThreshold ≤ Lerr)
    (hJerr : horizontalSourceThreshold ≤ Jerr)
    (hgap0 : 0 ≤ gap)
    (hL0 : 0 ≤ Lerr)
    (hJ0 : 0 ≤ Jerr)
    (hmargin :
      Jerr + ((Real.log 2 / Real.log 9) * Lerr + 1) ≤
        S * (Real.log 2 / Real.log 9 - (1 / 4 : ℝ)))
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hold : old ∈ family)
    (hsize :
      sMin ≤ taoSection7Case3LargeTriangleBoundWithBase
        (base : ℝ) Kcut p)
    (hJgeo : (Real.log 2 / Real.log 9) * (K * B + K * B) ≤ Jgeo)
    (hradius : Jgeo ^ 2 + (K * B) ^ 2 ≤ (R : ℝ) ^ 2)
    (hgapKB : gap ≤ K * B)
    (hLerrKB : Lerr ≤ K * B)
    (hbound : ∀ fresh ∈ (taoSection7HoldListPMF J).support,
      (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh) ≤ Bbound) :
    (lemma79CanonicalEndpointFreshPMF J entry fpGap).toOuterMeasure
        (lemma79CanonicalEndpointFreshEStarOutsideEprimeAt
          entry family old base Kcut p horizontalCenter
            verticalSourceThreshold horizontalSourceThreshold) ≤ Bbound := by
  apply
    lemma79CanonicalEndpointFreshEStarOutsideEprimeAt_outerMeasure_le_of_fresh_fibers
  intro fresh hfresh
  exact
    (lemma79CanonicalEndpointFreshEStarOutsideEprimeEndpointSection_outerMeasure_le_horizontalEvent
      fresh hfresh hpJ hgapAlign hbase hS hcenter hV hJerr hgap0 hL0 hJ0
        hmargin hpair hold hsize hJgeo hradius hgapKB hLerrKB).trans
      (hbound fresh hfresh)

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeWindow
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem
    lemma79CanonicalFirstPassageHorizontalPMF_nearSigmaEvent_outerMeasure_le_windowBounds
    (entry : TaoSection7RenewalPoint) (fpGap p R : ℕ)
    (family : Set TaoSection7Triangle) (old : TaoSection7Triangle)
    (sMin K B : ℝ) (fresh : List TaoSection7RenewalPoint)
    (centerBound : ℤ → ENNReal)
    (hpoint :
      ∀ c : sigmaHorizontalCenters family old sMin K B, ∀ r : ℕ,
        (r : ℤ) + lemma79EndpointFreshHorizontalShift entry p fresh ∈
            taoSection7IntIccWindow R c.1 →
          lemma77CanonicalFirstPassageHorizontalPMF entry fpGap r ≤
            centerBound c.1) :
    (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap).toOuterMeasure
        (lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh) ≤
      ((2 * R + 1 : ℕ) : ENNReal) *
        ∑' c : sigmaHorizontalCenters family old sMin K B,
          centerBound c.1 := by
  let shift := lemma79EndpointFreshHorizontalShift entry p fresh
  let coord : ℕ → ℤ := fun r => (r : ℤ) + shift
  have hcoord : Function.Injective coord := by
    intro r₁ r₂ h
    have hcast : (r₁ : ℤ) = (r₂ : ℤ) := by
      exact add_right_cancel h
    exact Int.ofNat_inj.mp hcast
  have hgeneric :=
    taoSection7PMF_intIccWindowUnion_outerMeasure_le
      (lemma77CanonicalFirstPassageHorizontalPMF entry fpGap)
      coord hcoord (sigmaHorizontalCenters family old sMin K B)
      R centerBound
      (by
        intro c r hr
        exact hpoint c r (by simpa [coord, shift] using hr))
  have hevent :
      lemma79EndpointFreshNearSigmaHorizontalEvent
          entry family old sMin K B p R fresh =
        {r |
          ∃ c : sigmaHorizontalCenters family old sMin K B,
            coord r ∈ taoSection7IntIccWindow R c.1} := by
    ext r
    simp only [lemma79EndpointFreshNearSigmaHorizontalEvent,
      Set.mem_ofPred_eq, sigmaHorizontalCenters]
    constructor
    · rintro ⟨q, hq, hr⟩
      refine ⟨⟨((q.j : ℕ) : ℤ), ⟨q, hq, rfl⟩⟩, ?_⟩
      simpa [coord, shift] using hr
    · rintro ⟨⟨c, q, hq, hc⟩, hr⟩
      subst c
      exact ⟨q, hq, by simpa [coord, shift] using! hr⟩
  rw [hevent]
  exact hgeneric

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeHorizontal
section
namespace Erdos1135

namespace Tao

noncomputable section

open scoped BigOperators

open TaoSection7Lemma77

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79NearSigmaHorizontalCenterMassBound
    (C32 c32 sMin : ℝ) : ℝ :=
  (2 * Real.exp (c32 ^ 2)) *
    ((2 * Real.exp ((c32 / 2) ^ 2) /
        (Nat.floor (sigmaSeparationScale sMin) : ℝ)) *
      ((300 * C32) *
        (lemma77HorizontalGaussianCountConstant ((c32 / 4) ^ 2) +
          lemma77HorizontalLinearCountConstant (c32 / 4))))

theorem lemma79CanonicalFirstPassageHorizontalPMF_windowAtom_le_signedCenter
    {C32 c32 : ℝ}
    (hC32 : 0 ≤ C32) (hc32 : 0 < c32)
    (hcanonical :
      ∀ (start : TaoSection7RenewalPoint) (s r : ℕ),
        lemma77CanonicalFirstPassageHorizontalPMF start s r ≤
          ENNReal.ofReal
            (lemma77HorizontalPointwiseKernel
              (c32 ^ 2) c32 (300 * C32) s r))
    (entry : TaoSection7RenewalPoint) (fpGap R : ℕ)
    (shift center : ℤ) (r : ℕ)
    (hR : (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ))
    (hr : (r : ℤ) + shift ∈ taoSection7IntIccWindow R center) :
    lemma77CanonicalFirstPassageHorizontalPMF entry fpGap r ≤
      ENNReal.ofReal
        (2 * Real.exp (c32 ^ 2) *
          lemma77SignedTranslatedHorizontalKernel
            (300 * C32) (c32 / 2) shift fpGap center) := by
  rcases mem_taoSection7IntIccWindow.mp hr with
    ⟨hzLower, hzUpper⟩
  have hzw : |((r : ℤ) + shift) - center| ≤ (R : ℤ) := by
    rw [abs_le]
    constructor <;> omega
  have hC300 : 0 ≤ 300 * C32 :=
    mul_nonneg (by norm_num) hC32
  have hkernel :
      lemma77SignedTranslatedHorizontalKernel
          (300 * C32) c32 shift fpGap ((r : ℤ) + shift) ≤
        2 * Real.exp (c32 ^ 2) *
          lemma77SignedTranslatedHorizontalKernel
            (300 * C32) (c32 / 2) shift fpGap center :=
    lemma77SignedTranslatedHorizontalKernel_bounded_radius_le
      (C := 300 * C32) (c := c32) hC300 hc32
      shift fpGap R hzw hR
  calc
    lemma77CanonicalFirstPassageHorizontalPMF entry fpGap r ≤
        ENNReal.ofReal
          (lemma77HorizontalPointwiseKernel
            (c32 ^ 2) c32 (300 * C32) fpGap r) :=
      hcanonical entry fpGap r
    _ = ENNReal.ofReal
        (lemma77SignedTranslatedHorizontalKernel
          (300 * C32) c32 shift fpGap ((r : ℤ) + shift)) :=
      congrArg ENNReal.ofReal
        (lemma77HorizontalPointwiseKernel_sq_eq_signedTranslated
          (C := 300 * C32) (r := c32) hc32.le shift fpGap r)
    _ ≤ ENNReal.ofReal
        (2 * Real.exp (c32 ^ 2) *
          lemma77SignedTranslatedHorizontalKernel
            (300 * C32) (c32 / 2) shift fpGap center) :=
      ENNReal.ofReal_le_ofReal hkernel

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeScalar
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79OutsideEprimeScaleNat (Aweight p : ℕ) : ℕ :=
  Aweight ^ 2 * (p + 1)

def lemma79OutsideEprimeScale (Aweight p : ℕ) : ℝ :=
  lemma79OutsideEprimeScaleNat Aweight p

def lemma79OutsideEprimeRadius (Aweight p : ℕ) : ℕ :=
  3 * lemma79OutsideEprimeScaleNat Aweight p

theorem taoSection7_log2_div_log9_lt_two_fifths :
    Real.log 2 / Real.log 9 < (2 / 5 : ℝ) := by
  have hlog9 : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ 5 < (9 : ℝ) ^ 2 := by norm_num
  have hp := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hp
  apply (div_lt_iff₀ hlog9).2
  calc
    Real.log 2 = (5 * Real.log 2) / 5 := by ring
    _ < (2 * Real.log 9) / 5 :=
      div_lt_div_of_pos_right hp (by norm_num)
    _ = (2 / 5 : ℝ) * Real.log 9 := by ring

theorem sigmaSeparationScale_le_one_tenth
    {sMin : ℝ} (hsMin : 0 ≤ sMin) :
    sigmaSeparationScale sMin ≤ sMin / 10 := by
  have hlog9 : Real.log (9 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have hratio : Real.log 2 / Real.log 9 ≤ (2 / 5 : ℝ) :=
    taoSection7_log2_div_log9_lt_two_fifths.le
  have hcoeff :
      Real.log 2 / (4 * Real.log 9) =
        (Real.log 2 / Real.log 9) / 4 := by
    field_simp [hlog9]
  unfold sigmaSeparationScale
  rw [hcoeff]
  nlinarith [mul_le_mul_of_nonneg_right hratio hsMin]

theorem one_sixteenth_mul_lt_sigmaSeparationScale
    {sMin : ℝ} (hsMin : 0 < sMin) :
    sMin / 16 < sigmaSeparationScale sMin := by
  have hlog9 : Real.log (9 : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have hratio := lemma710_log_margin_pos
  have hcoeff :
      Real.log 2 / (4 * Real.log 9) =
        (Real.log 2 / Real.log 9) / 4 := by
    field_simp [hlog9]
  unfold sigmaSeparationScale
  rw [hcoeff]
  have hmul := mul_lt_mul_of_pos_right hratio (show 0 < sMin / 4 by positivity)
  nlinarith

theorem sMin_div_thirty_two_lt_floor_sigmaSeparationScale
    {sMin : ℝ} (hsMin : 32 ≤ sMin) :
    sMin / 32 < (Nat.floor (sigmaSeparationScale sMin) : ℝ) := by
  have hlower := one_sixteenth_mul_lt_sigmaSeparationScale
    (show 0 < sMin by linarith)
  have hfloor :
      sigmaSeparationScale sMin <
        (Nat.floor (sigmaSeparationScale sMin) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  nlinarith

structure Lemma79OutsideEprimeLargeBranchScaleData
    (Aweight p : ℕ) (sMin : ℝ) : Prop where
  gap_absorbs :
    TaoSection7Triangle.lemma710GapAbsorbs
      2 (lemma79OutsideEprimeScale Aweight p) sMin
  sourceJ :
    (Real.log 2 / Real.log 9) *
        (2 * lemma79OutsideEprimeScale Aweight p +
          2 * lemma79OutsideEprimeScale Aweight p) ≤
      2 * lemma79OutsideEprimeScale Aweight p
  radius_absorbs :
    (2 * lemma79OutsideEprimeScale Aweight p) ^ 2 +
        (2 * lemma79OutsideEprimeScale Aweight p) ^ 2 ≤
      (lemma79OutsideEprimeRadius Aweight p : ℝ) ^ 2
  radius_le_tenth :
    (lemma79OutsideEprimeRadius Aweight p : ℝ) ≤ sMin / 10
  separation_ge_one : 1 ≤ sigmaSeparationScale sMin
  window_card_le :
    (((2 * lemma79OutsideEprimeRadius Aweight p + 1 : ℕ) : ℝ)) ≤
      7 * lemma79OutsideEprimeScale Aweight p
  floor_separation_lower :
    sMin / 32 < (Nat.floor (sigmaSeparationScale sMin) : ℝ)

theorem lemma79OutsideEprimeLargeBranchScaleData_of_thirty_mul_le
    {Aweight p : ℕ} {sMin : ℝ}
    (hAweight : 3 ≤ Aweight)
    (h30 : 30 * lemma79OutsideEprimeScale Aweight p ≤ sMin) :
    Lemma79OutsideEprimeLargeBranchScaleData Aweight p sMin := by
  let Xnat := lemma79OutsideEprimeScaleNat Aweight p
  let X : ℝ := lemma79OutsideEprimeScale Aweight p
  let R := lemma79OutsideEprimeRadius Aweight p
  have hA2 : 9 ≤ Aweight ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hAweight hAweight
  have hXnat9 : 9 ≤ Xnat := by
    apply hA2.trans
    dsimp [Xnat, lemma79OutsideEprimeScaleNat]
    simpa using Nat.mul_le_mul_left (Aweight ^ 2)
      (show 1 ≤ p + 1 by omega)
  have hXone : (1 : ℝ) ≤ X := by
    have hXnat1 : 1 ≤ Xnat := le_trans (by norm_num) hXnat9
    have hcast : (1 : ℝ) ≤ (Xnat : ℝ) := by exact_mod_cast hXnat1
    simpa [X, Xnat, lemma79OutsideEprimeScale] using hcast
  have hX0 : 0 ≤ X := le_trans (by norm_num) hXone
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hgap : TaoSection7Triangle.lemma710GapAbsorbs 2 X sMin := by
    unfold TaoSection7Triangle.lemma710GapAbsorbs
    refine ⟨hX0, by norm_num, ?_⟩
    have hquarter : 2 * X + 1 ≤ sMin / 4 := by
      nlinarith [h30, hXone]
    calc
      (Real.log 2 / Real.log 9) * (2 * X + 1) ≤
          (Real.log 2 / Real.log 9) * (sMin / 4) :=
        mul_le_mul_of_nonneg_left hquarter (div_pos hlog2 hlog9).le
      _ = (Real.log 2 / (4 * Real.log 9)) * sMin := by
        field_simp [ne_of_gt hlog9]
  have hsourceJ :
      (Real.log 2 / Real.log 9) * (2 * X + 2 * X) ≤ 2 * X := by
    have hhalf : Real.log 2 / Real.log 9 ≤ (1 / 2 : ℝ) := by
      linarith [lemma710_log_margin_le_quarter]
    calc
      (Real.log 2 / Real.log 9) * (2 * X + 2 * X) =
          (Real.log 2 / Real.log 9) * (4 * X) := by ring
      _ ≤ (1 / 2 : ℝ) * (4 * X) :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = 2 * X := by ring
  have hRcast : (R : ℝ) = 3 * X := by
    simp [R, X, lemma79OutsideEprimeRadius,
      lemma79OutsideEprimeScale, lemma79OutsideEprimeScaleNat]
  have hradius : (2 * X) ^ 2 + (2 * X) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [hRcast]
    nlinarith [sq_nonneg X]
  have hRle : (R : ℝ) ≤ sMin / 10 := by
    rw [hRcast]
    nlinarith [h30]
  have hsMin32 : (32 : ℝ) ≤ sMin := by
    have hXnine : (9 : ℝ) ≤ X := by
      have hcast : (9 : ℝ) ≤ (Xnat : ℝ) := by exact_mod_cast hXnat9
      simpa [X, Xnat, lemma79OutsideEprimeScale] using hcast
    nlinarith [h30]
  have hsepOne : 1 ≤ sigmaSeparationScale sMin := by
    have hlower := one_sixteenth_mul_lt_sigmaSeparationScale
      (show 0 < sMin by linarith)
    nlinarith
  have hwindowNat : 2 * R + 1 ≤ 7 * Xnat := by
    dsimp [R, lemma79OutsideEprimeRadius]
    omega
  have hwindow : ((2 * R + 1 : ℕ) : ℝ) ≤ 7 * X := by
    have hcast : ((2 * R + 1 : ℕ) : ℝ) ≤ ((7 * Xnat : ℕ) : ℝ) := by
      exact_mod_cast hwindowNat
    simpa [X, Xnat, lemma79OutsideEprimeScale] using hcast
  exact
    { gap_absorbs := by simpa [X] using hgap
      sourceJ := by simpa [X] using hsourceJ
      radius_absorbs := by simpa [X, R] using hradius
      radius_le_tenth := by simpa [R] using hRle
      separation_ge_one := hsepOne
      window_card_le := by simpa [X, R] using hwindow
      floor_separation_lower :=
        sMin_div_thirty_two_lt_floor_sigmaSeparationScale hsMin32 }

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshOutsideEprimeWidth
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma710

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79_log_sq_le_hundred_mul_rpow_one_fifth
    {M : ℝ} (hM : 1 ≤ M) :
    (Real.log M) ^ 2 ≤ 100 * M ^ (1 / 5 : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlog_le :
      Real.log M ≤ 10 * M ^ (1 / 10 : ℝ) := by
    calc
      Real.log M ≤ M ^ (1 / 10 : ℝ) / (1 / 10 : ℝ) :=
        Real.log_le_rpow_div
          (x := M) (ε := (1 / 10 : ℝ)) hM0 (by norm_num)
      _ = 10 * M ^ (1 / 10 : ℝ) := by ring
  have hrpow_sq :
      (M ^ (1 / 10 : ℝ)) ^ (2 : ℕ) =
        M ^ (1 / 5 : ℝ) := by
    calc
      (M ^ (1 / 10 : ℝ)) ^ (2 : ℕ) =
          (M ^ (1 / 10 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast (M ^ (1 / 10 : ℝ)) 2).symm
      _ = M ^ ((1 / 10 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul hM0 (1 / 10 : ℝ) (2 : ℝ)).symm
      _ = M ^ (1 / 5 : ℝ) := by norm_num
  have hsq :
      (Real.log M) ^ 2 ≤
        (10 * M ^ (1 / 10 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlog_le 2
  calc
    (Real.log M) ^ 2 ≤
        (10 * M ^ (1 / 10 : ℝ)) ^ 2 := hsq
    _ = 100 * (M ^ (1 / 10 : ℝ)) ^ 2 := by ring
    _ = 100 * M ^ (1 / 5 : ℝ) := by rw [hrpow_sq]

theorem lemma79_sMin_sq_le_hundred_mul_gap
    {M sMin gap : ℝ}
    (hM : 1 < M)
    (hsMin_nonneg : 0 ≤ sMin)
    (hsMin_le : sMin ≤ M ^ (2 / 5 : ℝ))
    (hgap : M / (Real.log M) ^ 2 ≤ gap) :
    sMin ^ 2 ≤ 100 * gap := by
  have hMpos : 0 < M := lt_trans (by norm_num) hM
  have hM0 : 0 ≤ M := hMpos.le
  have hlogpos : 0 < Real.log M := Real.log_pos hM
  have hlog_sq_pos : 0 < (Real.log M) ^ 2 := pow_pos hlogpos 2
  have hlog_bound :=
    lemma79_log_sq_le_hundred_mul_rpow_one_fifth hM.le
  have htwo_fifths_sq :
      (M ^ (2 / 5 : ℝ)) ^ (2 : ℕ) =
        M ^ (4 / 5 : ℝ) := by
    calc
      (M ^ (2 / 5 : ℝ)) ^ (2 : ℕ) =
          (M ^ (2 / 5 : ℝ)) ^ (2 : ℝ) :=
        (Real.rpow_natCast (M ^ (2 / 5 : ℝ)) 2).symm
      _ = M ^ ((2 / 5 : ℝ) * (2 : ℝ)) :=
        (Real.rpow_mul hM0 (2 / 5 : ℝ) (2 : ℝ)).symm
      _ = M ^ (4 / 5 : ℝ) := by norm_num
  have hsMin_sq : sMin ^ 2 ≤ M ^ (4 / 5 : ℝ) := by
    have hsq :=
      pow_le_pow_left₀ hsMin_nonneg hsMin_le 2
    simpa [htwo_fifths_sq] using hsq
  have hpow_sum :
      M ^ (4 / 5 : ℝ) * M ^ (1 / 5 : ℝ) = M := by
    calc
      M ^ (4 / 5 : ℝ) * M ^ (1 / 5 : ℝ) =
          M ^ ((4 / 5 : ℝ) + (1 / 5 : ℝ)) :=
        (Real.rpow_add hMpos (4 / 5 : ℝ) (1 / 5 : ℝ)).symm
      _ = M ^ (1 : ℝ) := by norm_num
      _ = M := by simp
  have hcross :
      sMin ^ 2 * (Real.log M) ^ 2 ≤ 100 * M := by
    calc
      sMin ^ 2 * (Real.log M) ^ 2 ≤
          M ^ (4 / 5 : ℝ) * (Real.log M) ^ 2 :=
        mul_le_mul_of_nonneg_right hsMin_sq (sq_nonneg _)
      _ ≤ M ^ (4 / 5 : ℝ) *
          (100 * M ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_bound (Real.rpow_nonneg hM0 _)
      _ = 100 * (M ^ (4 / 5 : ℝ) * M ^ (1 / 5 : ℝ)) := by ring
      _ = 100 * M := by rw [hpow_sum]
  have hdiv :
      sMin ^ 2 ≤ 100 * (M / (Real.log M) ^ 2) := by
    rw [show 100 * (M / (Real.log M) ^ 2) =
        (100 * M) / (Real.log M) ^ 2 by ring]
    exact (le_div_iff₀ hlog_sq_pos).2 hcross
  exact hdiv.trans (mul_le_mul_of_nonneg_left hgap (by norm_num))

theorem lemma79OutsideEprimeKernelWidths_of_sourceScale
    {M sMin : ℝ} {fpGap R : ℕ}
    (hM : 1 < M)
    (hsMin_nonneg : 0 ≤ sMin)
    (hsMin_le : sMin ≤ M ^ (2 / 5 : ℝ))
    (hgap : M / (Real.log M) ^ 2 ≤ (fpGap : ℝ))
    (hR : (R : ℝ) ≤ sMin / 10) :
    (R : ℝ) ^ 2 ≤ 1 + (fpGap : ℝ) ∧
      (sigmaSeparationScale sMin) ^ 2 ≤ 1 + (fpGap : ℝ) := by
  have hmaster :
      sMin ^ 2 ≤ 100 * (fpGap : ℝ) :=
    lemma79_sMin_sq_le_hundred_mul_gap
      hM hsMin_nonneg hsMin_le hgap
  have hR0 : 0 ≤ (R : ℝ) := by positivity
  have hR_sq :
      (R : ℝ) ^ 2 ≤ (sMin / 10) ^ 2 :=
    pow_le_pow_left₀ hR0 hR 2
  have hR_gap : (R : ℝ) ^ 2 ≤ (fpGap : ℝ) := by
    nlinarith [hmaster]
  have hsep0 : 0 ≤ sigmaSeparationScale sMin := by
    unfold sigmaSeparationScale
    positivity
  have hsep_le :
      sigmaSeparationScale sMin ≤ sMin / 10 :=
    sigmaSeparationScale_le_one_tenth hsMin_nonneg
  have hsep_sq :
      (sigmaSeparationScale sMin) ^ 2 ≤
        (sMin / 10) ^ 2 :=
    pow_le_pow_left₀ hsep0 hsep_le 2
  have hsep_gap :
      (sigmaSeparationScale sMin) ^ 2 ≤ (fpGap : ℝ) := by
    nlinarith [hmaster]
  constructor <;> nlinarith

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3EventualScale
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Case3SourceStoppingRun.Lemma79TailExpectation

structure TaoSection7Case3EventualScaleFacts
    {constants : TaoSection7Lemma710Constants}
    {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon)
    (S0 m : ℕ) : Prop where
  two_le_m : 2 ≤ m
  P_le_m : fixed.P ≤ m
  Pmax_range :
    (fixed.Pmax : ℝ) ≤ Real.rpow (m : ℝ) ((1 : ℝ) / 10)
  bound_le_m_at_Pmax :
    taoSection7Case3LargeTriangleBoundWithBase
        (8 : ℝ) (4 * fixed.Aweight) fixed.Pmax ≤
      Real.rpow (m : ℝ) ((2 : ℝ) / 5)
  S0_le_boundaryThreshold :
    (S0 : ℝ) ≤ taoSection7Prop78BoundaryThreshold m

theorem TaoSection7Case3EventualScaleFacts.to_allowedCapAdmissibility
    {constants : TaoSection7Lemma710Constants}
    {A S0 m : ℕ} {epsilon : ℝ}
    {fixed : TaoSection7Case3FixedParameters constants A epsilon}
    (h : TaoSection7Case3EventualScaleFacts fixed S0 m) :
    TaoSection7Case3BaseKcutAllowedCapAdmissibility
      (Finset.range (fixed.Pmax + 1))
      8 m (4 * fixed.Aweight) fixed.Pmax where
  base_ge_four := by norm_num
  allowed_le_Pmax := by
    intro p hp
    have hp_lt : p < fixed.Pmax + 1 := Finset.mem_range.1 hp
    omega
  Pmax_range := h.Pmax_range
  bound_le_m_at_Pmax := h.bound_le_m_at_Pmax

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3PriorityScalar
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7Case3_requestedA_weighted_inner_le_one_hundredth
    {A Aweight : ℕ}
    (hAAweight : A ≤ Aweight)
    (hAweight : 8 ≤ Aweight) :
    (10 : ℝ) ^ A *
        ((Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ (4 * Aweight)) +
          1 / ((10 : ℝ) ^ (Aweight + 3))) ≤
      1 / 100 := by
  have hinner :=
    taoSection7Case3_inner756_AweightPrefactor_Kcut_FSlack_budget
      (Aweight := Aweight) (Kcut := 4 * Aweight)
      (by omega : 3 ≤ Aweight) (le_refl (4 * Aweight))
  calc
    (10 : ℝ) ^ A *
          ((Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ (4 * Aweight)) +
            1 / ((10 : ℝ) ^ (Aweight + 3))) ≤
        (10 : ℝ) ^ A *
          (1 / ((10 : ℝ) ^ (Aweight + 2))) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ ≤ (10 : ℝ) ^ Aweight *
          (1 / ((10 : ℝ) ^ (Aweight + 2))) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hAAweight) (by positivity)
    _ = 1 / 100 := by
      rw [pow_add]
      field_simp [pow_ne_zero]
      norm_num

theorem taoSection7Case3_requestedA_good_weight_le_one_tenth
    {A : ℕ} (hA : 1 ≤ A) :
    (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) ≤
      1 / 10 := by
  have hexpTen : Real.exp (-10) ≤ (1 / 100 : ℝ) :=
    (Real.exp_le_exp.mpr (by norm_num : (-10 : ℝ) ≤ -6)).trans
      taoSection7_exp_neg_six_lt_one_hundredth.le
  have hbase :
      (10 : ℝ) * Real.exp (-10) ≤ 1 / 10 := by
    nlinarith
  calc
    (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) =
        ((10 : ℝ) * Real.exp (-10)) ^ A := by
      rw [show -((10 : ℝ) * (A : ℝ)) = (A : ℝ) * (-10) by ring,
        Real.exp_nat_mul, ← mul_pow]
    _ ≤ (1 / 10 : ℝ) ^ A :=
      pow_le_pow_left₀ (by positivity) hbase A
    _ ≤ 1 / 10 :=
      pow_le_of_le_one (by norm_num) (by norm_num)
        (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hA))

theorem
    taoSection7Case3_requestedA_weighted_priority_budget_le_sixtyOneHundredths
    {A Aweight : ℕ}
    (hA : 1 ≤ A)
    (hAAweight : A ≤ Aweight)
    (hAweight : 8 ≤ Aweight) :
    (1 / 2 : ℝ) +
        (10 : ℝ) ^ A *
          ((Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ (4 * Aweight)) +
            1 / ((10 : ℝ) ^ (Aweight + 3))) +
        (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) ≤
      61 / 100 := by
  have hinner :=
    taoSection7Case3_requestedA_weighted_inner_le_one_hundredth
      hAAweight hAweight
  have hgood := taoSection7Case3_requestedA_good_weight_le_one_tenth hA
  calc
    (1 / 2 : ℝ) +
          (10 : ℝ) ^ A *
            ((Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ (4 * Aweight)) +
              1 / ((10 : ℝ) ^ (Aweight + 3))) +
          (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) ≤
        1 / 2 + 1 / 100 + 1 / 10 := add_le_add (add_le_add le_rfl hinner) hgood
    _ = 61 / 100 := by norm_num

theorem TaoSection7Case3FixedParameters.weighted_priority_budget_le_sixtyOneHundredths
    {constants : TaoSection7Lemma710Constants}
    {A : ℕ} {epsilon : ℝ}
    (fixed : TaoSection7Case3FixedParameters constants A epsilon) :
    (1 / 2 : ℝ) +
        (10 : ℝ) ^ A *
          ((fixed.Aweight : ℝ) ^ 2 /
              ((4 : ℝ) ^ (4 * fixed.Aweight)) +
            1 / ((10 : ℝ) ^ (fixed.Aweight + 3))) +
        (10 : ℝ) ^ A * Real.exp (-((10 : ℝ) * (A : ℝ))) ≤
      61 / 100 :=
  taoSection7Case3_requestedA_weighted_priority_budget_le_sixtyOneHundredths
    fixed.A_pos fixed.A_le_Aweight fixed.Aweight_ge_eight

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshMarginals
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalEndpointFreshPMF_map_fst_eq
    (J : ℕ) (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    (lemma79CanonicalEndpointFreshPMF J entry gap).map Prod.fst =
      lemma77CanonicalFirstPassageEndpointPMF entry gap := by
  unfold lemma79CanonicalEndpointFreshPMF
  rw [PMF.map_bind]
  calc
    (lemma77CanonicalFirstPassageEndpointPMF entry gap).bind
        (fun endpoint =>
          ((taoSection7HoldListPMF J).map
              (fun fresh => (endpoint, fresh))).map Prod.fst) =
      (lemma77CanonicalFirstPassageEndpointPMF entry gap).bind
        (fun endpoint => PMF.pure endpoint) := by
      apply congrArg
        (PMF.bind (lemma77CanonicalFirstPassageEndpointPMF entry gap))
      funext endpoint
      rw [PMF.map_comp]
      change (taoSection7HoldListPMF J).map
        (Function.const (List TaoSection7RenewalPoint) endpoint) =
          PMF.pure endpoint
      exact PMF.map_const (taoSection7HoldListPMF J) endpoint
    _ = lemma77CanonicalFirstPassageEndpointPMF entry gap := by
      simp

theorem lemma79CanonicalEndpointFreshPMF_map_horizontal_eq
    (J : ℕ) (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    (lemma79CanonicalEndpointFreshPMF J entry gap).map
        (fun atom => atom.1.1) =
      lemma77CanonicalFirstPassageHorizontalPMF entry gap := by
  calc
    (lemma79CanonicalEndpointFreshPMF J entry gap).map
        (fun atom => atom.1.1) =
      ((lemma79CanonicalEndpointFreshPMF J entry gap).map Prod.fst).map
        Prod.fst := by
      rw [PMF.map_comp]
      rfl
    _ = (lemma77CanonicalFirstPassageEndpointPMF entry gap).map Prod.fst := by
      rw [lemma79CanonicalEndpointFreshPMF_map_fst_eq]
    _ = lemma77CanonicalFirstPassageHorizontalPMF entry gap := rfl

theorem lemma79CanonicalEndpointFreshPMF_map_fresh_take_eq_of_le
    {P J : ℕ} (hPJ : P ≤ J)
    (entry : TaoSection7RenewalPoint) (gap : ℕ) :
    (lemma79CanonicalEndpointFreshPMF J entry gap).map
        (fun atom : (ℕ × ℤ) × List TaoSection7RenewalPoint =>
          atom.2.take P) =
      taoSection7HoldListPMF P := by
  unfold lemma79CanonicalEndpointFreshPMF
  rw [PMF.map_bind]
  calc
    (lemma77CanonicalFirstPassageEndpointPMF entry gap).bind
        (fun endpoint =>
          ((taoSection7HoldListPMF J).map
              (fun fresh => (endpoint, fresh))).map
            (fun atom => atom.2.take P)) =
      (lemma77CanonicalFirstPassageEndpointPMF entry gap).bind
        (fun _ => taoSection7HoldListPMF P) := by
      apply congrArg
        (PMF.bind (lemma77CanonicalFirstPassageEndpointPMF entry gap))
      funext endpoint
      rw [PMF.map_comp]
      simpa [Function.comp_def] using
        (taoSection7HoldListPMF_map_take_eq_of_le hPJ)
    _ = taoSection7HoldListPMF P :=
      PMF.bind_const
        (lemma77CanonicalFirstPassageEndpointPMF entry gap)
        (taoSection7HoldListPMF P)

theorem lemma79HoldPrefixHorizontalDelta_take
    (P : ℕ) (fresh : List TaoSection7RenewalPoint) :
    lemma77HoldPrefixHorizontalDelta P (fresh.take P) =
      lemma77HoldPrefixHorizontalDelta P fresh := by
  induction P generalizing fresh with
  | zero => simp [lemma77HoldPrefixHorizontalDelta]
  | succ P ih =>
      cases fresh with
      | nil => simp [lemma77HoldPrefixHorizontalDelta]
      | cons h fresh =>
          simp [lemma77HoldPrefixHorizontalDelta, ih]

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QEndpointFreshEprimeFourTail
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79CanonicalFreshVerticalTailEvent
    (entry : TaoSection7RenewalPoint) (p X : ℕ) :
    Set (List TaoSection7RenewalPoint) :=
  {fresh |
    (X : ℤ) ≤ lemma77HoldPrefixVerticalIncrement entry p fresh}

noncomputable def lemma79CanonicalFreshHorizontalTailEvent
    (p : ℕ) (t : ℝ) :
    Set (List TaoSection7RenewalPoint) :=
  {fresh |
    t ≤ (lemma77HoldPrefixHorizontalDelta p fresh : ℝ)}

def lemma79CanonicalEprimeVerticalEndpointEvent
    (fpGap X : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  Prod.fst ⁻¹' lemma77CanonicalVerticalOvershootTailEvent fpGap X

def lemma79CanonicalEprimeFreshVerticalEvent
    (entry : TaoSection7RenewalPoint) (p X : ℕ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  (fun atom => atom.2.take p) ⁻¹'
    lemma79CanonicalFreshVerticalTailEvent entry p X

noncomputable def lemma79CanonicalEprimeHorizontalEndpointEvent
    (fpGap : ℕ) (t : ℝ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  (fun atom => atom.1.1) ⁻¹'
    lemma77CanonicalHorizontalDeviationEvent fpGap t

noncomputable def lemma79CanonicalEprimeFreshHorizontalEvent
    (p : ℕ) (t : ℝ) :
    Set ((ℕ × ℤ) × List TaoSection7RenewalPoint) :=
  (fun atom => atom.2.take p) ⁻¹'
    lemma79CanonicalFreshHorizontalTailEvent p t

theorem lemma79HoldPrefixVerticalIncrement_take
    (start : TaoSection7RenewalPoint) (p : ℕ)
    (fresh : List TaoSection7RenewalPoint) :
    lemma77HoldPrefixVerticalIncrement start p (fresh.take p) =
      lemma77HoldPrefixVerticalIncrement start p fresh := by
  induction p generalizing start fresh with
  | zero =>
      simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
  | succ p ih =>
      cases fresh with
      | nil =>
          simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
      | cons h fresh =>
          have hih := ih (start + h) fresh
          simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement,
            taoSection7RenewalPathPoint] at hih ⊢
          omega

theorem lemma79EndpointFresh_verticalOffset_eq
    (entry : TaoSection7RenewalPoint) (old : TaoSection7Triangle)
    (fpGap p : ℕ) (endpoint : ℕ × ℤ)
    (fresh : List TaoSection7RenewalPoint)
    (hgap : old.cornerL - entry.l = (fpGap : ℤ)) :
    (((lemma79EndpointFreshPointAt entry (endpoint, fresh) p).l -
        old.cornerL : ℤ) : ℝ) =
      (((endpoint.2 - (fpGap : ℤ) : ℤ) : ℝ) +
        (lemma77HoldPrefixVerticalIncrement entry p fresh : ℝ)) := by
  change
    (((taoSection7RenewalPathPoint
          (lemma77RenewalPointOfRelativeEndpoint entry endpoint) fresh p).l -
        old.cornerL : ℤ) : ℝ) = _
  rw [lemma79EndpointFresh_pathPoint_eq_relativeEndpoint]
  simp only [lemma77RenewalPointOfRelativeEndpoint_l]
  rw [← Int.cast_add]
  apply congrArg (fun z : ℤ => (z : ℝ))
  omega

theorem lemma79EndpointFresh_horizontalOffset_eq
    (entry : TaoSection7RenewalPoint) (horizontalCenter : ℝ)
    (fpGap p : ℕ) (endpoint : ℕ × ℤ)
    (fresh : List TaoSection7RenewalPoint)
    (hcenter :
      horizontalCenter = entry.toPoint.jReal + (fpGap : ℝ) / 4) :
    (((lemma79EndpointFreshPointAt entry (endpoint, fresh) p).j : ℕ) : ℝ) -
        horizontalCenter =
      lemma77CenteredHorizontalDisplacement fpGap endpoint.1 +
        (lemma77HoldPrefixHorizontalDelta p fresh : ℝ) := by
  change
    (((taoSection7RenewalPathPoint
          (lemma77RenewalPointOfRelativeEndpoint entry endpoint) fresh p).j :
        ℕ) : ℝ) - horizontalCenter = _
  rw [lemma79EndpointFresh_pathPoint_eq_relativeEndpoint]
  simp only [lemma77RenewalPointOfRelativeEndpoint_j]
  rw [hcenter]
  simp only [TaoSection7Point.jReal, TaoSection7RenewalPoint.toPoint_j]
  unfold lemma77CenteredHorizontalDisplacement
  push_cast
  ring

theorem lemma79CanonicalEndpointFreshEprimeAt_mem_fourTail_of_support
    {J p fpGap X : ℕ}
    {entry : TaoSection7RenewalPoint}
    {old : TaoSection7Triangle}
    {horizontalCenter t : ℝ}
    {atom : (ℕ × ℤ) × List TaoSection7RenewalPoint}
    (hpJ : p ≤ J)
    (hne : lemma79CanonicalEndpointFreshPMF J entry fpGap atom ≠ 0)
    (hgap : old.cornerL - entry.l = (fpGap : ℤ))
    (hcenter :
      horizontalCenter = entry.toPoint.jReal + (fpGap : ℝ) / 4)
    (hEprime :
      atom ∈ lemma79CanonicalEndpointFreshEprimeAt entry old horizontalCenter
        (2 * (X : ℝ)) (2 * t) p) :
    atom ∈
        lemma79CanonicalEprimeVerticalEndpointEvent fpGap X ∪
          (lemma79CanonicalEprimeFreshVerticalEvent entry p X ∪
            (lemma79CanonicalEprimeHorizontalEndpointEvent fpGap t ∪
              lemma79CanonicalEprimeFreshHorizontalEvent p t)) := by
  rcases atom with ⟨endpoint, fresh⟩
  have hpLen : p ≤ fresh.length :=
    (lemma79CanonicalEndpointFreshPMF_used_fresh_support hpJ hne).1
  have hbounds :
      2 * (X : ℝ) ≤
          (((lemma79EndpointFreshPointAt entry (endpoint, fresh) p).l -
            old.cornerL : ℤ) : ℝ) ∨
        2 * t ≤
          |(((lemma79EndpointFreshPointAt entry (endpoint, fresh) p).j : ℕ) :
              ℝ) - horizontalCenter| := by
    exact
      (lemma79CanonicalEndpointFreshEprimeEndpointSection_mem_iff
        entry old horizontalCenter (2 * (X : ℝ)) (2 * t)
          p fresh hpLen endpoint).1 hEprime
  rw [lemma79EndpointFresh_verticalOffset_eq
      entry old fpGap p endpoint fresh hgap,
    lemma79EndpointFresh_horizontalOffset_eq
      entry horizontalCenter fpGap p endpoint fresh hcenter] at hbounds
  change
    (fpGap : ℤ) + (X : ℤ) ≤ endpoint.2 ∨
      (X : ℤ) ≤
          lemma77HoldPrefixVerticalIncrement entry p (fresh.take p) ∨
        t ≤ |lemma77CenteredHorizontalDisplacement fpGap endpoint.1| ∨
          t ≤
            (lemma77HoldPrefixHorizontalDelta p (fresh.take p) : ℝ)
  rw [lemma79HoldPrefixVerticalIncrement_take,
    lemma79HoldPrefixHorizontalDelta_take]
  rcases hbounds with hvertical | hhorizontal
  · by_cases hpre : (fpGap : ℤ) + (X : ℤ) ≤ endpoint.2
    · exact Or.inl hpre
    by_cases hfresh :
        (X : ℤ) ≤ lemma77HoldPrefixVerticalIncrement entry p fresh
    · exact Or.inr (Or.inl hfresh)
    · have hpreReal :
          (((endpoint.2 - (fpGap : ℤ) : ℤ) : ℝ)) < (X : ℝ) := by
        exact_mod_cast (show endpoint.2 - (fpGap : ℤ) < (X : ℤ) by omega)
      have hfreshReal :
          (lemma77HoldPrefixVerticalIncrement entry p fresh : ℝ) <
            (X : ℝ) := by
        exact_mod_cast
          (show lemma77HoldPrefixVerticalIncrement entry p fresh <
              (X : ℤ) by omega)
      exfalso
      nlinarith
  · by_cases hpre :
        t ≤ |lemma77CenteredHorizontalDisplacement fpGap endpoint.1|
    · exact Or.inr (Or.inr (Or.inl hpre))
    by_cases hfresh :
        t ≤ (lemma77HoldPrefixHorizontalDelta p fresh : ℝ)
    · exact Or.inr (Or.inr (Or.inr hfresh))
    · have hpre' := lt_of_not_ge hpre
      have hfresh' := lt_of_not_ge hfresh
      have hnonneg :
          0 ≤ (lemma77HoldPrefixHorizontalDelta p fresh : ℝ) :=
        Nat.cast_nonneg _
      have htriangle :
          |lemma77CenteredHorizontalDisplacement fpGap endpoint.1 +
              (lemma77HoldPrefixHorizontalDelta p fresh : ℝ)| ≤
            |lemma77CenteredHorizontalDisplacement fpGap endpoint.1| +
              (lemma77HoldPrefixHorizontalDelta p fresh : ℝ) := by
        simpa [abs_of_nonneg hnonneg] using
          (abs_add_le
            (lemma77CenteredHorizontalDisplacement fpGap endpoint.1)
            (lemma77HoldPrefixHorizontalDelta p fresh : ℝ))
      exfalso
      nlinarith

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end
