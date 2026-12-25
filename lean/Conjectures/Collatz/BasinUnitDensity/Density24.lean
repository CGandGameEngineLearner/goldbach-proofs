import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Collatz.BasinUnitDensity.Density23

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricBalancedCrossingRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

def ndGeom2ShiftedWideSymmetricWidth (b : ℕ) : ℕ := 3 * b / 5

def ndGeom2ShiftedWideSymmetricLower (b : ℕ) : ℕ :=
  b - ndGeom2ShiftedWideSymmetricWidth b

def ndGeom2ShiftedWideSymmetricHorizon (b : ℕ) : ℕ :=
  b + ndGeom2ShiftedWideSymmetricWidth b

def ndGeom2ShiftedWideSymmetricDepths (b : ℕ) : Finset ℕ :=
  Finset.Icc (ndGeom2ShiftedWideSymmetricLower b)
    (ndGeom2ShiftedWideSymmetricHorizon b)

def ndGeom2ShiftedWideSymmetricMarginNat (b : ℕ) : ℕ := b / 100

def ndGeom2ShiftedWideSymmetricGap (b : ℕ) : ℕ :=
  2 * ndGeom2ShiftedWideSymmetricWidth b -
    ndBalancedTotal (ndGeom2ShiftedWideSymmetricWidth b)

def ndGeom2ShiftedWideSymmetricShiftRadius (b : ℕ) : ℕ :=
  ndGeom2ShiftedWideSymmetricGap b -
    2 * ndGeom2ShiftedWideSymmetricMarginNat b

def ndGeom2ShiftedWideSymmetricShiftIndices (b : ℕ) : Finset ℕ :=
  Finset.Icc 0 (2 * ndGeom2ShiftedWideSymmetricShiftRadius b)

def ndGeom2ShiftedWideSymmetricHit
    (b a s : ℕ) (full : List ℕ+) : Prop :=
  2 * b + ndBalancedTotal (s - b) + a ≤
    Tao.taoTupleWeight (full.take s) + ndBalancedTotal (b - s) +
      ndGeom2ShiftedWideSymmetricShiftRadius b

def ndGeom2ShiftedWideSymmetricCrossing
    (b a : ℕ) (full : List ℕ+) : Prop :=
  ¬ndGeom2ShiftedWideSymmetricHit b a
      (ndGeom2ShiftedWideSymmetricLower b) full ∧
    ndFiniteAnyHit (ndGeom2ShiftedWideSymmetricDepths b)
      (ndGeom2ShiftedWideSymmetricHit b a) full

def ndGeom2ShiftedWideSymmetricMargin (b : ℕ) : ℝ :=
  ndGeom2ShiftedWideSymmetricMarginNat b

def ndGeom2ShiftedWideSymmetricCrossingError (b : ℕ) : ℝ :=
  2 * Real.exp
      (-min
        (ndGeom2ShiftedWideSymmetricMargin b ^ 2 /
          (32 * (ndGeom2ShiftedWideSymmetricLower b : ℝ)))
        (ndGeom2ShiftedWideSymmetricMargin b / 8)) +
    2 * Real.exp
      (-min
        (ndGeom2ShiftedWideSymmetricMargin b ^ 2 /
          (32 * (ndGeom2ShiftedWideSymmetricHorizon b : ℝ)))
        (ndGeom2ShiftedWideSymmetricMargin b / 8))

def ndGeom2ShiftedWideSymmetricCrossingProbability (b a : ℕ) : ℝ :=
  ((Tao.geom2PNatListPMF
      (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
    {full | ndGeom2ShiftedWideSymmetricCrossing b a full}).toReal

theorem ndGeom2ShiftedWideSymmetricWidth_le_base (b : ℕ) :
    ndGeom2ShiftedWideSymmetricWidth b ≤ b := by
  unfold ndGeom2ShiftedWideSymmetricWidth
  omega

theorem ndGeom2ShiftedWideSymmetricLower_le_horizon (b : ℕ) :
    ndGeom2ShiftedWideSymmetricLower b ≤
      ndGeom2ShiftedWideSymmetricHorizon b := by
  unfold ndGeom2ShiftedWideSymmetricLower
    ndGeom2ShiftedWideSymmetricHorizon
  omega

theorem ndGeom2ShiftedWideSymmetricHorizon_mem_depths (b : ℕ) :
    ndGeom2ShiftedWideSymmetricHorizon b ∈
      ndGeom2ShiftedWideSymmetricDepths b := by
  simp [ndGeom2ShiftedWideSymmetricDepths,
    ndGeom2ShiftedWideSymmetricLower_le_horizon]

@[simp] theorem ndGeom2ShiftedWideSymmetricLower_sub_base (b : ℕ) :
    ndGeom2ShiftedWideSymmetricLower b - b = 0 := by
  have hw := ndGeom2ShiftedWideSymmetricWidth_le_base b
  unfold ndGeom2ShiftedWideSymmetricLower
  omega

@[simp] theorem ndGeom2ShiftedWideSymmetricBase_sub_lower (b : ℕ) :
    b - ndGeom2ShiftedWideSymmetricLower b =
      ndGeom2ShiftedWideSymmetricWidth b := by
  have hw := ndGeom2ShiftedWideSymmetricWidth_le_base b
  unfold ndGeom2ShiftedWideSymmetricLower
  omega

@[simp] theorem ndGeom2ShiftedWideSymmetricHorizon_sub_base (b : ℕ) :
    ndGeom2ShiftedWideSymmetricHorizon b - b =
      ndGeom2ShiftedWideSymmetricWidth b := by
  unfold ndGeom2ShiftedWideSymmetricHorizon
  omega

@[simp] theorem ndGeom2ShiftedWideSymmetricBase_sub_horizon (b : ℕ) :
    b - ndGeom2ShiftedWideSymmetricHorizon b = 0 := by
  unfold ndGeom2ShiftedWideSymmetricHorizon
  omega

private theorem ndGeom2ShiftedWideSymmetricMarginNat_pos
    {b : ℕ} (hb : 200 ≤ b) :
    0 < ndGeom2ShiftedWideSymmetricMarginNat b := by
  unfold ndGeom2ShiftedWideSymmetricMarginNat
  omega

theorem ndGeom2ShiftedWideSymmetricMargin_pos
    {b : ℕ} (hb : 200 ≤ b) :
    0 < ndGeom2ShiftedWideSymmetricMargin b := by
  unfold ndGeom2ShiftedWideSymmetricMargin
  exact_mod_cast ndGeom2ShiftedWideSymmetricMarginNat_pos hb

private theorem ndGeom2ShiftedWideSymmetricGap_add_total (b : ℕ) :
    ndGeom2ShiftedWideSymmetricGap b +
        ndBalancedTotal (ndGeom2ShiftedWideSymmetricWidth b) =
      2 * ndGeom2ShiftedWideSymmetricWidth b := by
  unfold ndGeom2ShiftedWideSymmetricGap
  exact Nat.sub_add_cancel
    (ndBalancedTotal_le_two_mul
      (ndGeom2ShiftedWideSymmetricWidth b))

theorem ndGeom2ShiftedWideSymmetricShiftRadius_add_two_margin
    {b : ℕ} (hb : 200 ≤ b) :
    ndGeom2ShiftedWideSymmetricShiftRadius b +
        2 * ndGeom2ShiftedWideSymmetricMarginNat b =
      ndGeom2ShiftedWideSymmetricGap b := by
  let w := ndGeom2ShiftedWideSymmetricWidth b
  let m := ndGeom2ShiftedWideSymmetricMarginNat b
  let c := ndBalancedTotal w
  have hc : c ≤ 2 * w := by
    simpa only [c] using ndBalancedTotal_le_two_mul w
  have hslope : 5 * c ≤ 8 * w + 5 := by
    simpa only [c] using five_mul_ndBalancedTotal_le_eight_mul_add_five w
  have hroom : 10 * m + 5 ≤ 2 * w := by
    dsimp only [m, w]
    unfold ndGeom2ShiftedWideSymmetricMarginNat
      ndGeom2ShiftedWideSymmetricWidth
    omega
  have htwo : c + 2 * m ≤ 2 * w := by omega
  unfold ndGeom2ShiftedWideSymmetricShiftRadius
    ndGeom2ShiftedWideSymmetricGap
  dsimp only [w, m, c] at hc hslope hroom htwo ⊢
  omega

private theorem ndGeom2ShiftedWideSymmetric_endpoint_arithmetic
    {b a : ℕ} (hb : 200 ≤ b)
    (ha : a ≤ 2 * ndGeom2ShiftedWideSymmetricShiftRadius b) :
    let w := ndGeom2ShiftedWideSymmetricWidth b
    let l := ndGeom2ShiftedWideSymmetricLower b
    let u := ndGeom2ShiftedWideSymmetricHorizon b
    let m := ndGeom2ShiftedWideSymmetricMarginNat b
    let c := ndBalancedTotal w
    let r := ndGeom2ShiftedWideSymmetricShiftRadius b
    (2 * l + m + c + r < 2 * b + a) ∧
      (2 * b + c + a + m ≤ 2 * u + r) := by
  dsimp only
  have hw := ndGeom2ShiftedWideSymmetricWidth_le_base b
  have hlw :
      ndGeom2ShiftedWideSymmetricLower b +
          ndGeom2ShiftedWideSymmetricWidth b = b := by
    unfold ndGeom2ShiftedWideSymmetricLower
    exact Nat.sub_add_cancel hw
  have huw :
      ndGeom2ShiftedWideSymmetricHorizon b =
        b + ndGeom2ShiftedWideSymmetricWidth b := rfl
  have hgap := ndGeom2ShiftedWideSymmetricGap_add_total b
  have hr := ndGeom2ShiftedWideSymmetricShiftRadius_add_two_margin hb
  have hm := ndGeom2ShiftedWideSymmetricMarginNat_pos hb
  omega

private theorem centered_endpoint_bounds_imply_shiftedWide_crossing
    {b a : ℕ} (hb : 200 ≤ b)
    (ha : a ≤ 2 * ndGeom2ShiftedWideSymmetricShiftRadius b)
    {full : List ℕ+}
    (hlen : full.length = ndGeom2ShiftedWideSymmetricHorizon b)
    (hlower :
      |Tao.taoGeom2CenteredListWeight
          (full.take (ndGeom2ShiftedWideSymmetricLower b))| ≤
        ndGeom2ShiftedWideSymmetricMargin b)
    (hupper :
      |Tao.taoGeom2CenteredListWeight
          (full.take (ndGeom2ShiftedWideSymmetricHorizon b))| ≤
        ndGeom2ShiftedWideSymmetricMargin b) :
    ndGeom2ShiftedWideSymmetricCrossing b a full := by
  let l := ndGeom2ShiftedWideSymmetricLower b
  let u := ndGeom2ShiftedWideSymmetricHorizon b
  let w := ndGeom2ShiftedWideSymmetricWidth b
  let m := ndGeom2ShiftedWideSymmetricMarginNat b
  let c := ndBalancedTotal w
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  have hlu : l ≤ u := by
    simpa only [l, u] using ndGeom2ShiftedWideSymmetricLower_le_horizon b
  have htakeL : (full.take l).length = l := by
    rw [List.length_take, hlen]
    simpa only [l, u] using min_eq_left hlu
  have htakeU : (full.take u).length = u := by
    rw [List.length_take, hlen]
    simp only [u, min_self]
  have harith :
      (2 * l + m + c + r < 2 * b + a) ∧
        (2 * b + c + a + m ≤ 2 * u + r) := by
    simpa only [w, l, u, m, c, r] using
      ndGeom2ShiftedWideSymmetric_endpoint_arithmetic hb ha
  have hcenterLower :
      Tao.taoGeom2CenteredListWeight (full.take l) ≤ (m : ℝ) := by
    have := (le_abs_self _).trans hlower
    simpa only [ndGeom2ShiftedWideSymmetricMargin, m] using this
  have hcenterUpper :
      -(m : ℝ) ≤ Tao.taoGeom2CenteredListWeight (full.take u) := by
    have := (neg_le_neg hupper).trans (neg_abs_le _)
    simpa only [ndGeom2ShiftedWideSymmetricMargin, m] using this
  have hweightLowerReal :
      ((Tao.taoTupleWeight (full.take l) : ℕ) : ℝ) ≤
        2 * (l : ℝ) + (m : ℝ) := by
    unfold Tao.taoGeom2CenteredListWeight at hcenterLower
    rw [htakeL] at hcenterLower
    linarith
  have hweightLower :
      Tao.taoTupleWeight (full.take l) ≤ 2 * l + m := by
    exact_mod_cast hweightLowerReal
  have hweightUpperReal :
      2 * (u : ℝ) ≤
        (Tao.taoTupleWeight (full.take u) : ℝ) + (m : ℝ) := by
    unfold Tao.taoGeom2CenteredListWeight at hcenterUpper
    rw [htakeU] at hcenterUpper
    linarith
  have hweightUpper :
      2 * u ≤ Tao.taoTupleWeight (full.take u) + m := by
    exact_mod_cast hweightUpperReal
  have hlowerMiss :
      Tao.taoTupleWeight (full.take l) + c + r < 2 * b + a := by
    omega
  have hupperHit :
      2 * b + c + a ≤ Tao.taoTupleWeight (full.take u) + r := by
    omega
  constructor
  · unfold ndGeom2ShiftedWideSymmetricHit
    simpa only [l, w, c, r,
      ndGeom2ShiftedWideSymmetricLower_sub_base,
      ndGeom2ShiftedWideSymmetricBase_sub_lower,
      ndBalancedTotal_zero, Nat.add_zero] using
        (Nat.not_le_of_lt hlowerMiss)
  · refine ⟨u, ?_, ?_⟩
    · simpa only [u] using
        ndGeom2ShiftedWideSymmetricHorizon_mem_depths b
    · unfold ndGeom2ShiftedWideSymmetricHit
      simpa only [u, w, c, r,
        ndGeom2ShiftedWideSymmetricHorizon_sub_base,
        ndGeom2ShiftedWideSymmetricBase_sub_horizon,
        ndBalancedTotal_zero, Nat.add_zero] using hupperHit

private theorem shiftedWide_pmfOuterMass_toReal_mono
    {Omega : Type*} (p : PMF Omega) {E F : Set Omega}
    (hEF : E ⊆ F) :
    (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure F).toReal := by
  apply ENNReal.toReal_mono
  · apply ne_of_lt
    calc
      p.toOuterMeasure F ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ F)
      _ = 1 :=
        (p.toOuterMeasure_apply_eq_one_iff Set.univ).2
          (Set.subset_univ _)
      _ < ⊤ := ENNReal.one_lt_top
  · exact p.toOuterMeasure.mono hEF

private theorem shiftedWide_one_sub_two_pmfOuterMass_le_compl_union
    {Omega : Type*} (p : PMF Omega) (E F : Set Omega) :
    1 - (p.toOuterMeasure E).toReal -
        (p.toOuterMeasure F).toReal ≤
      (p.toOuterMeasure ((E ∪ F)ᶜ)).toReal := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hfinite (A : Set Omega) : p.toOuterMeasure A ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      p.toOuterMeasure A ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ A)
      _ = 1 := huniv
  have hunion := MeasureTheory.measure_union_le
    (μ := p.toOuterMeasure) E F
  have hunionReal :
      (p.toOuterMeasure (E ∪ F)).toReal ≤
        (p.toOuterMeasure E).toReal +
          (p.toOuterMeasure F).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hfinite E, hfinite F⟩) hunion
    simpa [ENNReal.toReal_add, hfinite] using h
  have hcar : p.toOuterMeasure.IsCaratheodory (E ∪ F) := by
    change @MeasurableSet Omega p.toOuterMeasure.caratheodory (E ∪ F)
    rw [PMF.toOuterMeasure_caratheodory]
    trivial
  have hsplitENN :
      p.toOuterMeasure Set.univ =
        p.toOuterMeasure (Set.univ ∩ (E ∪ F)) +
          p.toOuterMeasure (Set.univ \ (E ∪ F)) :=
    hcar Set.univ
  have hsplit :
      1 = (p.toOuterMeasure (E ∪ F)).toReal +
        (p.toOuterMeasure ((E ∪ F)ᶜ)).toReal := by
    have h := congrArg ENNReal.toReal hsplitENN
    simpa [huniv, ENNReal.toReal_add, hfinite, Set.sdiff_eq] using h
  linarith

private theorem shiftedWideLowerAbsTailMass_le
    {b : ℕ} (hb : 200 ≤ b) :
    ((Tao.geom2PNatListPMF
        (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
      {full |
        ndGeom2ShiftedWideSymmetricMargin b <
          |Tao.taoGeom2CenteredListWeight
            (full.take (ndGeom2ShiftedWideSymmetricLower b))|}).toReal ≤
      2 * Real.exp
        (-min
          (ndGeom2ShiftedWideSymmetricMargin b ^ 2 /
            (32 * (ndGeom2ShiftedWideSymmetricLower b : ℝ)))
          (ndGeom2ShiftedWideSymmetricMargin b / 8)) := by
  have hlPos : 0 < ndGeom2ShiftedWideSymmetricLower b := by
    unfold ndGeom2ShiftedWideSymmetricLower
      ndGeom2ShiftedWideSymmetricWidth
    omega
  change
    ((Tao.geom2PNatListPMF
        (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
      ((fun full => full.take (ndGeom2ShiftedWideSymmetricLower b)) ⁻¹'
        {as |
          ndGeom2ShiftedWideSymmetricMargin b <
            |Tao.taoGeom2CenteredListWeight as|})).toReal ≤ _
  rw [geom2PNatListPMF_take_event_outerMeasure_toReal
    (ndGeom2ShiftedWideSymmetricLower_le_horizon b)
    {as |
      ndGeom2ShiftedWideSymmetricMargin b <
        |Tao.taoGeom2CenteredListWeight as|}]
  exact Tao.geom2PNatListPMF_centeredWeight_absTail_le_min
    hlPos (ndGeom2ShiftedWideSymmetricMargin_pos hb)

private theorem shiftedWideHorizonAbsTailMass_le
    {b : ℕ} (hb : 200 ≤ b) :
    ((Tao.geom2PNatListPMF
        (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
      {full |
        ndGeom2ShiftedWideSymmetricMargin b <
          |Tao.taoGeom2CenteredListWeight
            (full.take (ndGeom2ShiftedWideSymmetricHorizon b))|}).toReal ≤
      2 * Real.exp
        (-min
          (ndGeom2ShiftedWideSymmetricMargin b ^ 2 /
            (32 * (ndGeom2ShiftedWideSymmetricHorizon b : ℝ)))
          (ndGeom2ShiftedWideSymmetricMargin b / 8)) := by
  have huPos : 0 < ndGeom2ShiftedWideSymmetricHorizon b := by
    unfold ndGeom2ShiftedWideSymmetricHorizon
      ndGeom2ShiftedWideSymmetricWidth
    omega
  change
    ((Tao.geom2PNatListPMF
        (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
      ((fun full => full.take (ndGeom2ShiftedWideSymmetricHorizon b)) ⁻¹'
        {as |
          ndGeom2ShiftedWideSymmetricMargin b <
            |Tao.taoGeom2CenteredListWeight as|})).toReal ≤ _
  rw [geom2PNatListPMF_take_event_outerMeasure_toReal
    (le_refl (ndGeom2ShiftedWideSymmetricHorizon b))
    {as |
      ndGeom2ShiftedWideSymmetricMargin b <
        |Tao.taoGeom2CenteredListWeight as|}]
  exact Tao.geom2PNatListPMF_centeredWeight_absTail_le_min
    huPos (ndGeom2ShiftedWideSymmetricMargin_pos hb)

theorem one_sub_shiftedWideSymmetricCrossingError_le_probability
    {b a : ℕ} (hb : 200 ≤ b)
    (ha : a ∈ ndGeom2ShiftedWideSymmetricShiftIndices b) :
    1 - ndGeom2ShiftedWideSymmetricCrossingError b ≤
      ndGeom2ShiftedWideSymmetricCrossingProbability b a := by
  let p := Tao.geom2PNatListPMF
    (ndGeom2ShiftedWideSymmetricHorizon b)
  let lowerBad : Set (List ℕ+) :=
    {full |
      ndGeom2ShiftedWideSymmetricMargin b <
        |Tao.taoGeom2CenteredListWeight
          (full.take (ndGeom2ShiftedWideSymmetricLower b))|}
  let upperBad : Set (List ℕ+) :=
    {full |
      ndGeom2ShiftedWideSymmetricMargin b <
        |Tao.taoGeom2CenteredListWeight
          (full.take (ndGeom2ShiftedWideSymmetricHorizon b))|}
  let good : Set (List ℕ+) := (lowerBad ∪ upperBad)ᶜ
  let crossing : Set (List ℕ+) :=
    {full | ndGeom2ShiftedWideSymmetricCrossing b a full}
  have haBound :
      a ≤ 2 * ndGeom2ShiftedWideSymmetricShiftRadius b :=
    (Finset.mem_Icc.mp ha).2
  have hlower := shiftedWideLowerAbsTailMass_le hb
  have hupper := shiftedWideHorizonAbsTailMass_le hb
  have hgoodBase := shiftedWide_one_sub_two_pmfOuterMass_le_compl_union
    p lowerBad upperBad
  have hgoodCross :
      (p.toOuterMeasure good).toReal ≤
        (p.toOuterMeasure crossing).toReal := by
    have hsupport : good ∩ p.support ⊆ crossing := by
      intro full hfull
      have hlen :
          full.length = ndGeom2ShiftedWideSymmetricHorizon b :=
        Tao.geom2PNatListPMF_support_length_eq hfull.2
      have hnot : full ∉ lowerBad ∪ upperBad := by
        simpa only [good, Set.mem_compl_iff] using hfull.1
      have hnotLower : full ∉ lowerBad := fun h => hnot (Or.inl h)
      have hnotUpper : full ∉ upperBad := fun h => hnot (Or.inr h)
      apply centered_endpoint_bounds_imply_shiftedWide_crossing
        hb haBound hlen
      · exact le_of_not_gt hnotLower
      · exact le_of_not_gt hnotUpper
    have hgoodEq : p.toOuterMeasure good =
        p.toOuterMeasure (good ∩ p.support) := by
      apply p.toOuterMeasure_apply_eq_of_inter_support_eq
      simp only [Set.inter_assoc, Set.inter_self]
    rw [hgoodEq]
    exact shiftedWide_pmfOuterMass_toReal_mono p hsupport
  have hgoodLower :
      1 - ndGeom2ShiftedWideSymmetricCrossingError b ≤
        (p.toOuterMeasure good).toReal := by
    unfold ndGeom2ShiftedWideSymmetricCrossingError
    simp only [p, lowerBad, upperBad, good] at hgoodBase ⊢
    linarith
  exact hgoodLower.trans (by
    simpa [p, crossing,
      ndGeom2ShiftedWideSymmetricCrossingProbability] using hgoodCross)

private theorem shiftedWide_commonExponent_le
    {b N : ℕ} (hb : 200 ≤ b) (hN : 0 < N)
    (hNle : N ≤ ndGeom2ShiftedWideSymmetricHorizon b) :
    (b : ℝ) / 2560000 ≤
      min
        (ndGeom2ShiftedWideSymmetricMargin b ^ 2 / (32 * (N : ℝ)))
        (ndGeom2ShiftedWideSymmetricMargin b / 8) := by
  let u := ndGeom2ShiftedWideSymmetricHorizon b
  let m := ndGeom2ShiftedWideSymmetricMarginNat b
  let lambda := ndGeom2ShiftedWideSymmetricMargin b
  have hbPos : (0 : ℝ) < b := by positivity
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmNat : b ≤ 200 * m := by
    dsimp only [m]
    unfold ndGeom2ShiftedWideSymmetricMarginNat
    omega
  have hmReal : (b : ℝ) / 200 ≤ lambda := by
    have hmCast : (b : ℝ) ≤ 200 * (m : ℝ) := by exact_mod_cast hmNat
    dsimp only [lambda]
    unfold ndGeom2ShiftedWideSymmetricMargin
    dsimp only [m] at hmCast ⊢
    linarith
  have hlambda0 : 0 ≤ lambda := by
    dsimp only [lambda]
    unfold ndGeom2ShiftedWideSymmetricMargin
    positivity
  have huNat : u ≤ 2 * b := by
    dsimp only [u]
    unfold ndGeom2ShiftedWideSymmetricHorizon
      ndGeom2ShiftedWideSymmetricWidth
    omega
  have hNReal : (N : ℝ) ≤ 2 * (b : ℝ) := by
    exact_mod_cast hNle.trans huNat
  have hquad :
      (b : ℝ) / 2560000 ≤ lambda ^ 2 / (32 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (N : ℝ))]
    have h32N : 32 * (N : ℝ) ≤ 64 * (b : ℝ) := by
      nlinarith
    calc
      (b : ℝ) / 2560000 * (32 * (N : ℝ)) ≤
          (b : ℝ) / 2560000 * (64 * (b : ℝ)) := by
        exact mul_le_mul_of_nonneg_left h32N (by positivity)
      _ = ((b : ℝ) / 200) ^ 2 := by ring
      _ ≤ lambda ^ 2 := by
        nlinarith [sq_nonneg (lambda - (b : ℝ) / 200)]
  have hlinear : (b : ℝ) / 2560000 ≤ lambda / 8 := by
    calc
      (b : ℝ) / 2560000 ≤ (b : ℝ) / 1600 := by nlinarith
      _ ≤ lambda / 8 := by linarith
  exact le_min hquad hlinear

theorem shiftedWideSymmetricCrossingError_le_four_mul_exp
    {b : ℕ} (hb : 200 ≤ b) :
    ndGeom2ShiftedWideSymmetricCrossingError b ≤
      4 * Real.exp (-(b : ℝ) / 2560000) := by
  have hlPos : 0 < ndGeom2ShiftedWideSymmetricLower b := by
    unfold ndGeom2ShiftedWideSymmetricLower
      ndGeom2ShiftedWideSymmetricWidth
    omega
  have huPos : 0 < ndGeom2ShiftedWideSymmetricHorizon b := by
    unfold ndGeom2ShiftedWideSymmetricHorizon
      ndGeom2ShiftedWideSymmetricWidth
    omega
  have hlExp := shiftedWide_commonExponent_le hb hlPos
    (ndGeom2ShiftedWideSymmetricLower_le_horizon b)
  have huExp := shiftedWide_commonExponent_le hb huPos (le_refl _)
  have hlTail :
      Real.exp
          (-min
            (ndGeom2ShiftedWideSymmetricMargin b ^ 2 /
              (32 * (ndGeom2ShiftedWideSymmetricLower b : ℝ)))
            (ndGeom2ShiftedWideSymmetricMargin b / 8)) ≤
        Real.exp (-(b : ℝ) / 2560000) := by
    apply Real.exp_le_exp.mpr
    linarith
  have huTail :
      Real.exp
          (-min
            (ndGeom2ShiftedWideSymmetricMargin b ^ 2 /
              (32 * (ndGeom2ShiftedWideSymmetricHorizon b : ℝ)))
            (ndGeom2ShiftedWideSymmetricMargin b / 8)) ≤
        Real.exp (-(b : ℝ) / 2560000) := by
    apply Real.exp_le_exp.mpr
    linarith
  unfold ndGeom2ShiftedWideSymmetricCrossingError
  nlinarith

theorem one_sub_four_mul_exp_le_shiftedWideSymmetricCrossingProbability
    {b a : ℕ} (hb : 200 ≤ b)
    (ha : a ∈ ndGeom2ShiftedWideSymmetricShiftIndices b) :
    1 - 4 * Real.exp (-(b : ℝ) / 2560000) ≤
      ndGeom2ShiftedWideSymmetricCrossingProbability b a := by
  have hrate :=
    one_sub_shiftedWideSymmetricCrossingError_le_probability hb ha
  have herr := shiftedWideSymmetricCrossingError_le_four_mul_exp hb
  linarith

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricBalancedCrossingAffineDensity
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndGeom2ShiftedWideSymmetricCrossingSelectedDepths (b : ℕ) : Finset ℕ :=
  Finset.Icc (ndGeom2ShiftedWideSymmetricLower b + 1)
    (ndGeom2ShiftedWideSymmetricHorizon b)

def ndGeom2ShiftedWideSymmetricCrossingEligibleHit
    (b a s : ℕ) (full : List ℕ+) : Prop :=
  ¬ndGeom2ShiftedWideSymmetricHit b a
      (ndGeom2ShiftedWideSymmetricLower b) full ∧
    ndGeom2ShiftedWideSymmetricHit b a s full

theorem ndGeom2ShiftedWideSymmetricCrossing_iff_anyEligibleHit
    (b a : ℕ) (full : List ℕ+) :
    ndGeom2ShiftedWideSymmetricCrossing b a full ↔
      ndFiniteAnyHit
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) full := by
  unfold ndGeom2ShiftedWideSymmetricCrossing ndFiniteAnyHit
    ndGeom2ShiftedWideSymmetricCrossingSelectedDepths
    ndGeom2ShiftedWideSymmetricCrossingEligibleHit
  constructor
  · rintro ⟨hlower, s, hs, hhit⟩
    have hsBounds := Finset.mem_Icc.mp hs
    have hls : ndGeom2ShiftedWideSymmetricLower b < s := by
      by_contra hnot
      have hEq : s = ndGeom2ShiftedWideSymmetricLower b := by omega
      subst s
      exact hlower hhit
    exact ⟨s, Finset.mem_Icc.mpr ⟨by omega, hsBounds.2⟩, hlower, hhit⟩
  · rintro ⟨s, hs, hlower, hhit⟩
    have hsBounds := Finset.mem_Icc.mp hs
    refine ⟨hlower, s, ?_, hhit⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hsBounds.2⟩

theorem ndGeom2ShiftedWideSymmetricHit_take_iff_of_le
    (b a : ℕ) {s r : ℕ} (hsr : s ≤ r) (full : List ℕ+) :
    ndGeom2ShiftedWideSymmetricHit b a s (full.take r) ↔
      ndGeom2ShiftedWideSymmetricHit b a s full := by
  unfold ndGeom2ShiftedWideSymmetricHit
  rw [List.take_take, Nat.min_eq_left hsr]

private theorem ndGeom2ShiftedWideSymmetricCrossingEligibleHit_take_iff
    (b a : ℕ) {s r : ℕ}
    (hlr : ndGeom2ShiftedWideSymmetricLower b ≤ r)
    (hsr : s ≤ r) (full : List ℕ+) :
    ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a s (full.take r) ↔
      ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a s full := by
  unfold ndGeom2ShiftedWideSymmetricCrossingEligibleHit
  rw [ndGeom2ShiftedWideSymmetricHit_take_iff_of_le b a hlr,
    ndGeom2ShiftedWideSymmetricHit_take_iff_of_le b a hsr]

theorem ndFiniteFirstShiftedWideSymmetricCrossing_take_iff
    (b a r : ℕ) (full : List ℕ+) :
    ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) r
        (full.take r) ↔
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) r full := by
  constructor
  · intro h
    have hrBounds := Finset.mem_Icc.mp h.1
    have hlr : ndGeom2ShiftedWideSymmetricLower b ≤ r := by omega
    refine ⟨h.1,
      (ndGeom2ShiftedWideSymmetricCrossingEligibleHit_take_iff
        b a hlr le_rfl full).mp h.2.1, ?_⟩
    intro s hs hsr hsHit
    exact h.2.2 s hs hsr
      ((ndGeom2ShiftedWideSymmetricCrossingEligibleHit_take_iff
        b a hlr (Nat.le_of_lt hsr) full).mpr hsHit)
  · intro h
    have hrBounds := Finset.mem_Icc.mp h.1
    have hlr : ndGeom2ShiftedWideSymmetricLower b ≤ r := by omega
    refine ⟨h.1,
      (ndGeom2ShiftedWideSymmetricCrossingEligibleHit_take_iff
        b a hlr le_rfl full).mpr h.2.1, ?_⟩
    intro s hs hsr hsHit
    exact h.2.2 s hs hsr
      ((ndGeom2ShiftedWideSymmetricCrossingEligibleHit_take_iff
        b a hlr (Nat.le_of_lt hsr) full).mp hsHit)

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricFirstCrossingPhysicalShell
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

def ndGeom2ShiftedWideSymmetricBoundedOvershoot
    (b a s K : ℕ) (word : List ℕ+) : Prop :=
  Tao.taoTupleWeight word + ndBalancedTotal (b - s) +
      ndGeom2ShiftedWideSymmetricShiftRadius b ≤
    2 * b + ndBalancedTotal (s - b) + a + K

theorem ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
    {b s : ℕ}
    (hs : s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b) :
    s ≤ 2 * b + 1 := by
  have hsUpper := (Finset.mem_Icc.mp hs).2
  have hw := ndGeom2ShiftedWideSymmetricWidth_le_base b
  unfold ndGeom2ShiftedWideSymmetricHorizon at hsUpper
  omega

theorem ndGeom2ShiftedWideSymmetric_two_mul_three_pow_lt_root
    {b s M : ℕ} (hb : 9 ≤ b)
    (hs : s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
    (hroot : 16 ^ b ≤ M) :
    2 * 3 ^ s < M := by
  have hsUpper :=
    ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one hs
  have hpow : 3 ^ s ≤ 3 ^ (2 * b + 1) :=
    Nat.pow_le_pow_right (by norm_num) hsUpper
  have hgeom : 6 * 9 ^ b < 16 ^ b :=
    six_mul_nine_pow_lt_sixteen_pow (by omega)
  calc
    2 * 3 ^ s ≤ 2 * 3 ^ (2 * b + 1) := Nat.mul_le_mul_left 2 hpow
    _ = 6 * 9 ^ b := by
      rw [pow_add]
      rw [show 3 ^ (2 * b) = 9 ^ b by
        calc
          3 ^ (2 * b) = (3 ^ 2) ^ b := pow_mul 3 2 b
          _ = 9 ^ b := by norm_num]
      ring
    _ < 16 ^ b := hgeom
    _ ≤ M := hroot

private theorem four_pow_eq_two_pow_two_mul (b : ℕ) :
    4 ^ b = 2 ^ (2 * b) := by
  calc
    4 ^ b = (2 ^ 2) ^ b := by norm_num
    _ = 2 ^ (2 * b) := (pow_mul 2 2 b).symm

theorem shiftedWideSymmetric_affineSource_crossBounds_of_boundedOvershoot
    {b a s K N M : ℕ} {word : List ℕ+}
    (hlen : word.length = s)
    (hhit : ndGeom2ShiftedWideSymmetricHit b a s word)
    (hover : ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K word)
    (hroom : 2 * 3 ^ s < M)
    (hAff : Tao.taoAffList word (N : ℚ) = (M : ℚ)) :
    2 ^ a * 4 ^ b * M ≤
        4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b * N ∧
      2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b * N ≤
        2 * 2 ^ K * 2 ^ a * 4 ^ b * M := by
  let W := Tao.taoTupleWeight word
  let R := ndGeom2ShiftedWideSymmetricShiftRadius b
  let C := Tao.taoOffsetNum word
  have htake : word.take s = word := by
    rw [← hlen]
    exact List.take_length
  have hhitNat :
      2 * b + ndBalancedTotal (s - b) + a ≤
        W + ndBalancedTotal (b - s) + R := by
    unfold ndGeom2ShiftedWideSymmetricHit at hhit
    rw [htake] at hhit
    simpa only [W, R] using hhit
  have hoverNat :
      W + ndBalancedTotal (b - s) + R ≤
        2 * b + ndBalancedTotal (s - b) + a + K := by
    simpa only [ndGeom2ShiftedWideSymmetricBoundedOvershoot, W, R]
      using hover
  have hclearNat :=
    (Tao.taoAffList_eq_nat_iff_cleared word N M).mp hAff
  have hclear : 3 ^ s * N + C = 2 ^ W * M := by
    simpa only [hlen, W, C] using hclearNat
  have hoffset : C ≤ 2 ^ W * 3 ^ s := by
    simpa only [hlen, W, C] using
      Tao.taoOffsetNum_le_two_pow_weight_mul_three_pow_length word
  have hpowTwoPos : 0 < 2 ^ W := by positivity
  have hscaledRoom : 2 * (2 ^ W * 3 ^ s) < 2 ^ W * M := by
    calc
      2 * (2 ^ W * 3 ^ s) = 2 ^ W * (2 * 3 ^ s) := by ring
      _ < 2 ^ W * M := (Nat.mul_lt_mul_left hpowTwoPos).2 hroom
  have hterminalLeDoubleSource :
      2 ^ W * M ≤ 2 * (3 ^ s * N) := by
    omega
  have hsourceLeTerminal : 3 ^ s * N ≤ 2 ^ W * M := by
    omega
  by_cases hbs : b ≤ s
  · let j := s - b
    have hsSplit : s = b + j := by
      dsimp only [j]
      omega
    have hhitRight :
        2 * b + ndBalancedTotal j + a ≤ W + R := by
      simpa only [j, Nat.sub_eq_zero_of_le hbs, ndBalancedTotal_zero,
        Nat.add_zero] using hhitNat
    have hoverRight :
        W + R ≤ 2 * b + ndBalancedTotal j + a + K := by
      simpa only [j, Nat.sub_eq_zero_of_le hbs, ndBalancedTotal_zero,
        Nat.add_zero] using hoverNat
    have hexpLower :
        2 ^ (2 * b + ndBalancedTotal j + a) ≤ 2 ^ (W + R) :=
      Nat.pow_le_pow_right (by norm_num) hhitRight
    have hexpUpper :
        2 ^ (W + R) ≤ 2 ^ (2 * b + ndBalancedTotal j + a + K) :=
      Nat.pow_le_pow_right (by norm_num) hoverRight
    have hbalancedLower : 3 ^ j ≤ 2 ^ ndBalancedTotal j :=
      three_pow_le_two_pow_ndBalancedTotal j
    have hbalancedUpper : 2 ^ ndBalancedTotal j ≤ 2 * 3 ^ j :=
      two_pow_ndBalancedTotal_le_two_mul_three_pow j
    have hlowerTimes :
        (2 ^ a * 4 ^ b * M) * 3 ^ j ≤
          (2 * 2 ^ R * 3 ^ b * N) * 3 ^ j := by
      calc
        (2 ^ a * 4 ^ b * M) * 3 ^ j =
            (2 ^ a * 4 ^ b * 3 ^ j) * M := by ring
        _ ≤ (2 ^ a * 4 ^ b * 2 ^ ndBalancedTotal j) * M :=
          Nat.mul_le_mul_right M
            (Nat.mul_le_mul_left (2 ^ a * 4 ^ b) hbalancedLower)
        _ = 2 ^ (2 * b + ndBalancedTotal j + a) * M := by
          rw [four_pow_eq_two_pow_two_mul, pow_add, pow_add]
          ring
        _ ≤ 2 ^ (W + R) * M := Nat.mul_le_mul_right M hexpLower
        _ = 2 ^ R * (2 ^ W * M) := by
          rw [pow_add]
          ring
        _ ≤ 2 ^ R * (2 * (3 ^ s * N)) :=
          Nat.mul_le_mul_left (2 ^ R) hterminalLeDoubleSource
        _ = (2 * 2 ^ R * 3 ^ b * N) * 3 ^ j := by
          rw [hsSplit, pow_add]
          ring
    have hlowerSharp :
        2 ^ a * 4 ^ b * M ≤ 2 * 2 ^ R * 3 ^ b * N :=
      Nat.le_of_mul_le_mul_right hlowerTimes (by positivity)
    have hlower :
        2 ^ a * 4 ^ b * M ≤ 4 * 2 ^ R * 3 ^ b * N := by
      calc
        2 ^ a * 4 ^ b * M ≤ 2 * 2 ^ R * 3 ^ b * N := hlowerSharp
        _ ≤ 4 * 2 ^ R * 3 ^ b * N := by
          have htwoFour :
              2 * (2 ^ R * 3 ^ b * N) ≤
                4 * (2 ^ R * 3 ^ b * N) :=
            Nat.mul_le_mul_right (2 ^ R * 3 ^ b * N) (by norm_num)
          simpa only [mul_assoc] using htwoFour
    have hupperTimes :
        (2 ^ R * 3 ^ b * N) * 3 ^ j ≤
          (2 * 2 ^ K * 2 ^ a * 4 ^ b * M) * 3 ^ j := by
      calc
        (2 ^ R * 3 ^ b * N) * 3 ^ j =
            2 ^ R * (3 ^ s * N) := by
          rw [hsSplit, pow_add]
          ring
        _ ≤ 2 ^ R * (2 ^ W * M) :=
          Nat.mul_le_mul_left (2 ^ R) hsourceLeTerminal
        _ = 2 ^ (W + R) * M := by
          rw [pow_add]
          ring
        _ ≤ 2 ^ (2 * b + ndBalancedTotal j + a + K) * M :=
          Nat.mul_le_mul_right M hexpUpper
        _ = (2 ^ K * 2 ^ a * 4 ^ b * 2 ^ ndBalancedTotal j) * M := by
          rw [four_pow_eq_two_pow_two_mul, pow_add, pow_add, pow_add]
          ring
        _ ≤ (2 ^ K * 2 ^ a * 4 ^ b * (2 * 3 ^ j)) * M :=
          Nat.mul_le_mul_right M
            (Nat.mul_le_mul_left (2 ^ K * 2 ^ a * 4 ^ b)
              hbalancedUpper)
        _ = (2 * 2 ^ K * 2 ^ a * 4 ^ b * M) * 3 ^ j := by ring
    exact ⟨hlower,
      Nat.le_of_mul_le_mul_right hupperTimes (by positivity)⟩
  · have hsb : s ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hbs)
    let j := b - s
    have hsSplit : b = s + j := by
      dsimp only [j]
      omega
    have hhitLeft :
        2 * b + a ≤ W + ndBalancedTotal j + R := by
      simpa only [j, Nat.sub_eq_zero_of_le hsb, ndBalancedTotal_zero,
        Nat.zero_add] using! hhitNat
    have hoverLeft :
        W + ndBalancedTotal j + R ≤ 2 * b + a + K := by
      simpa only [j, Nat.sub_eq_zero_of_le hsb, ndBalancedTotal_zero,
        Nat.zero_add] using! hoverNat
    have hexpLower : 2 ^ (2 * b + a) ≤
        2 ^ (W + ndBalancedTotal j + R) :=
      Nat.pow_le_pow_right (by norm_num) hhitLeft
    have hexpUpper : 2 ^ (W + ndBalancedTotal j + R) ≤
        2 ^ (2 * b + a + K) :=
      Nat.pow_le_pow_right (by norm_num) hoverLeft
    have hbalancedLower : 3 ^ j ≤ 2 ^ ndBalancedTotal j :=
      three_pow_le_two_pow_ndBalancedTotal j
    have hbalancedUpper : 2 ^ ndBalancedTotal j ≤ 2 * 3 ^ j :=
      two_pow_ndBalancedTotal_le_two_mul_three_pow j
    have hlower :
        2 ^ a * 4 ^ b * M ≤ 4 * 2 ^ R * 3 ^ b * N := by
      calc
        2 ^ a * 4 ^ b * M = 2 ^ (2 * b + a) * M := by
          rw [four_pow_eq_two_pow_two_mul, pow_add]
          ring
        _ ≤ 2 ^ (W + ndBalancedTotal j + R) * M :=
          Nat.mul_le_mul_right M hexpLower
        _ = 2 ^ R * 2 ^ W * 2 ^ ndBalancedTotal j * M := by
          rw [pow_add, pow_add]
          ring
        _ ≤ 2 ^ R * 2 ^ W * (2 * 3 ^ j) * M :=
          Nat.mul_le_mul_right M
            (Nat.mul_le_mul_left (2 ^ R * 2 ^ W) hbalancedUpper)
        _ = 2 * 2 ^ R * 3 ^ j * (2 ^ W * M) := by ring
        _ ≤ 2 * 2 ^ R * 3 ^ j * (2 * (3 ^ s * N)) :=
          Nat.mul_le_mul_left (2 * 2 ^ R * 3 ^ j)
            hterminalLeDoubleSource
        _ = 4 * 2 ^ R * 3 ^ b * N := by
          rw [hsSplit, pow_add]
          ring
    have hupperSharp :
        2 ^ R * 3 ^ b * N ≤ 2 ^ K * 2 ^ a * 4 ^ b * M := by
      calc
        2 ^ R * 3 ^ b * N = 2 ^ R * 3 ^ j * (3 ^ s * N) := by
          rw [hsSplit, pow_add]
          ring
        _ ≤ 2 ^ R * 3 ^ j * (2 ^ W * M) :=
          Nat.mul_le_mul_left (2 ^ R * 3 ^ j) hsourceLeTerminal
        _ ≤ 2 ^ R * 2 ^ ndBalancedTotal j * (2 ^ W * M) :=
          Nat.mul_le_mul_right (2 ^ W * M)
            (Nat.mul_le_mul_left (2 ^ R) hbalancedLower)
        _ = 2 ^ (W + ndBalancedTotal j + R) * M := by
          rw [pow_add, pow_add]
          ring
        _ ≤ 2 ^ (2 * b + a + K) * M :=
          Nat.mul_le_mul_right M hexpUpper
        _ = 2 ^ K * 2 ^ a * 4 ^ b * M := by
          rw [four_pow_eq_two_pow_two_mul, pow_add, pow_add]
          ring
    have hupper :
        2 ^ R * 3 ^ b * N ≤
          2 * 2 ^ K * 2 ^ a * 4 ^ b * M := by
      calc
        2 ^ R * 3 ^ b * N ≤ 2 ^ K * 2 ^ a * 4 ^ b * M := hupperSharp
        _ ≤ 2 * 2 ^ K * 2 ^ a * 4 ^ b * M := by
          have honeTwo :
              1 * (2 ^ K * 2 ^ a * 4 ^ b * M) ≤
                2 * (2 ^ K * 2 ^ a * 4 ^ b * M) :=
            Nat.mul_le_mul_right (2 ^ K * 2 ^ a * 4 ^ b * M) (by norm_num)
          simpa only [one_mul, mul_assoc] using honeTwo
    exact ⟨hlower, hupper⟩

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricFirstCrossingOvershootRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem ndGeom2ShiftedWideSymmetricHit_append_terminal_iff_of_lt
    {b a s t : ℕ} {pre : List ℕ+} (v w : ℕ+)
    (hpre : pre.length = s - 1) (hs : 0 < s) (ht : t < s) :
    ndGeom2ShiftedWideSymmetricHit b a t (pre ++ [v]) ↔
      ndGeom2ShiftedWideSymmetricHit b a t (pre ++ [w]) := by
  have htpre : t ≤ pre.length := by omega
  unfold ndGeom2ShiftedWideSymmetricHit
  rw [List.take_append_of_le_length htpre,
    List.take_append_of_le_length htpre]

private theorem ndBalancedTotal_mono_overshoot
    {j k : ℕ} (hjk : j ≤ k) :
    ndBalancedTotal j ≤ ndBalancedTotal k := by
  unfold ndBalancedTotal
  exact Nat.clog_monotone 2
    (Nat.pow_le_pow_right (by norm_num) hjk)

theorem ndGeom2ShiftedWideSymmetric_firstCrossing_overshoot_succ_le_terminal
    {b a s : ℕ} {word : List ℕ+}
    (hlen : word.length = s)
    (hfirst :
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) s word) :
    Tao.taoTupleWeight word + ndBalancedTotal (b - s) +
          ndGeom2ShiftedWideSymmetricShiftRadius b + 1 ≤
      2 * b + ndBalancedTotal (s - b) + a +
        Tao.geom2PNatListTerminalValue word := by
  have hsBounds := Finset.mem_Icc.mp hfirst.1
  have hsPos : 0 < s := by omega
  have hlowerMiss :
      ¬ndGeom2ShiftedWideSymmetricHit b a
        (ndGeom2ShiftedWideSymmetricLower b) word :=
    hfirst.2.1.1
  have hprev :
      ¬ndGeom2ShiftedWideSymmetricHit b a (s - 1) word := by
    by_cases hfirstDepth :
        s = ndGeom2ShiftedWideSymmetricLower b + 1
    · have heq : s - 1 = ndGeom2ShiftedWideSymmetricLower b := by omega
      simpa only [heq] using hlowerMiss
    · have hprevMem :
          s - 1 ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b := by
        apply Finset.mem_Icc.mpr
        constructor <;> omega
      intro hprevHit
      exact hfirst.2.2 (s - 1) hprevMem (by omega)
        ⟨hlowerMiss, hprevHit⟩
  have hprevStrict :
      Tao.taoTupleWeight (word.take (s - 1)) +
          ndBalancedTotal (b - (s - 1)) +
          ndGeom2ShiftedWideSymmetricShiftRadius b <
        2 * b + ndBalancedTotal ((s - 1) - b) + a := by
    unfold ndGeom2ShiftedWideSymmetricHit at hprev
    omega
  have hleftMono :
      ndBalancedTotal (b - s) ≤
        ndBalancedTotal (b - (s - 1)) :=
    ndBalancedTotal_mono_overshoot (by omega)
  have hrightMono :
      ndBalancedTotal ((s - 1) - b) ≤
        ndBalancedTotal (s - b) :=
    ndBalancedTotal_mono_overshoot (by omega)
  have hprefixStrict :
      Tao.taoTupleWeight (word.take (s - 1)) +
          ndBalancedTotal (b - s) +
          ndGeom2ShiftedWideSymmetricShiftRadius b <
        2 * b + ndBalancedTotal (s - b) + a := by
    omega
  have hdrop : word.dropLast = word.take (s - 1) := by
    rw [List.dropLast_eq_take, hlen]
  have hweight := Tao.taoTupleWeight_eq_dropLast_add_terminalValue word
  rw [hdrop] at hweight
  omega

theorem
    ndFiniteFirstShiftedWideSymmetricCrossing_raiseTerminal_iff_badOvershoot
    {b a s K : ℕ} {pre : List ℕ+} (v : ℕ+)
    (hpre : pre.length = s - 1) (hsPos : 0 < s) :
    (ndFiniteFirstHitAt
          (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
          (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) s
          (pre ++ [ndPNatAddNat (K + 1) v]) ∧
        ¬ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K
          (pre ++ [ndPNatAddNat (K + 1) v])) ↔
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) s
        (pre ++ [v]) := by
  let raised := pre ++ [ndPNatAddNat (K + 1) v]
  let lower := pre ++ [v]
  have hlenRaised : raised.length = s := by
    dsimp only [raised]
    simp only [List.length_append, List.length_singleton, hpre]
    omega
  have hlenLower : lower.length = s := by
    dsimp only [lower]
    simp only [List.length_append, List.length_singleton, hpre]
    omega
  have hweightRaised :
      Tao.taoTupleWeight raised =
        Tao.taoTupleWeight lower + (K + 1) := by
    dsimp only [raised, lower]
    simp only [Tao.taoTupleWeight_append, Tao.taoTupleWeight_cons,
      Tao.taoTupleWeight_nil, add_zero, ndPNatAddNat_coe]
    omega
  constructor
  · rintro ⟨hfirstRaised, hnotCap⟩
    have hsBounds := Finset.mem_Icc.mp hfirstRaised.1
    have hlowerLt : ndGeom2ShiftedWideSymmetricLower b < s := by omega
    have hbefore (t : ℕ) (ht : t < s) :
        ndGeom2ShiftedWideSymmetricHit b a t raised ↔
          ndGeom2ShiftedWideSymmetricHit b a t lower := by
      simpa only [raised, lower] using
        ndGeom2ShiftedWideSymmetricHit_append_terminal_iff_of_lt
          (b := b) (a := a) (s := s) (t := t)
          (ndPNatAddNat (K + 1) v) v hpre hsPos ht
    have hlowerMiss :
        ¬ndGeom2ShiftedWideSymmetricHit b a
          (ndGeom2ShiftedWideSymmetricLower b) lower := by
      intro hhit
      exact hfirstRaised.2.1.1 ((hbefore _ hlowerLt).2 hhit)
    have hraisedHit := hfirstRaised.2.1.2
    have hlowerHit : ndGeom2ShiftedWideSymmetricHit b a s lower := by
      change ¬ndGeom2ShiftedWideSymmetricBoundedOvershoot
        b a s K raised at hnotCap
      unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot at hnotCap
      unfold ndGeom2ShiftedWideSymmetricHit
      rw [show lower.take s = lower by
        rw [← hlenLower]
        exact List.take_length]
      change ndGeom2ShiftedWideSymmetricHit b a s raised at hraisedHit
      unfold ndGeom2ShiftedWideSymmetricHit at hraisedHit
      rw [show raised.take s = raised by
        rw [← hlenRaised]
        exact List.take_length] at hraisedHit
      omega
    refine ⟨hfirstRaised.1, ⟨hlowerMiss, hlowerHit⟩, ?_⟩
    intro t htI hts htEligible
    apply hfirstRaised.2.2 t htI hts
    refine ⟨?_, (hbefore t hts).2 htEligible.2⟩
    intro hhitRaised
    exact htEligible.1 ((hbefore _ hlowerLt).1 hhitRaised)
  · intro hfirstLower
    have hsBounds := Finset.mem_Icc.mp hfirstLower.1
    have hlowerLt : ndGeom2ShiftedWideSymmetricLower b < s := by omega
    have hbefore (t : ℕ) (ht : t < s) :
        ndGeom2ShiftedWideSymmetricHit b a t raised ↔
          ndGeom2ShiftedWideSymmetricHit b a t lower := by
      simpa only [raised, lower] using
        ndGeom2ShiftedWideSymmetricHit_append_terminal_iff_of_lt
          (b := b) (a := a) (s := s) (t := t)
          (ndPNatAddNat (K + 1) v) v hpre hsPos ht
    have hraisedHit : ndGeom2ShiftedWideSymmetricHit b a s raised := by
      have hlowerHit := hfirstLower.2.1.2
      unfold ndGeom2ShiftedWideSymmetricHit at hlowerHit ⊢
      rw [show lower.take s = lower by
        rw [← hlenLower]
        exact List.take_length] at hlowerHit
      change
        2 * b + ndBalancedTotal (s - b) + a ≤
          Tao.taoTupleWeight (raised.take s) +
            ndBalancedTotal (b - s) +
              ndGeom2ShiftedWideSymmetricShiftRadius b
      rw [show raised.take s = raised by
        rw [← hlenRaised]
        exact List.take_length]
      omega
    have hlowerMissRaised :
        ¬ndGeom2ShiftedWideSymmetricHit b a
          (ndGeom2ShiftedWideSymmetricLower b) raised := by
      intro hhit
      exact hfirstLower.2.1.1 ((hbefore _ hlowerLt).1 hhit)
    have hfirstRaised :
        ndFiniteFirstHitAt
          (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
          (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) s raised := by
      refine ⟨hfirstLower.1, ⟨hlowerMissRaised, hraisedHit⟩, ?_⟩
      intro t htI hts htEligible
      apply hfirstLower.2.2 t htI hts
      refine ⟨?_, (hbefore t hts).1 htEligible.2⟩
      intro hhitLower
      exact htEligible.1 ((hbefore _ hlowerLt).2 hhitLower)
    refine ⟨hfirstRaised, ?_⟩
    intro hcap
    have hlowerHit := hfirstLower.2.1.2
    unfold ndGeom2ShiftedWideSymmetricHit at hlowerHit
    rw [show lower.take s = lower by
      rw [← hlenLower]
      exact List.take_length] at hlowerHit
    change ndGeom2ShiftedWideSymmetricBoundedOvershoot
      b a s K raised at hcap
    unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot at hcap
    omega

def ndGeom2ShiftedWideSymmetricFirstCrossingAt
    (b a s : ℕ) (word : List ℕ+) : Prop :=
  ndFiniteFirstHitAt
    (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b)
    (ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a) s word

def ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
    (b a s K : ℕ) (word : List ℕ+) : Prop :=
  ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word ∧
    ¬ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K word

def ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
    (b a s K : ℕ) (word : List ℕ+) : Prop :=
  ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word ∧
    ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K word

noncomputable def ndGeom2ShiftedWideSymmetricFirstCrossingAtMass
    (b a s : ℕ) : ℝ :=
  ((Tao.geom2PNatListPMF s).toOuterMeasure
    {word | ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word}).toReal

noncomputable def ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass
    (b a s K : ℕ) : ℝ :=
  ((Tao.geom2PNatListPMF s).toOuterMeasure
    {word |
      ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
        b a s K word}).toReal

noncomputable def
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
    (b a s K : ℕ) : ℝ :=
  ((Tao.geom2PNatListPMF s).toOuterMeasure
    {word |
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
        b a s K word}).toReal

theorem ndGeom2ShiftedWideSymmetric_terminal_gt_succ_of_badOvershoot
    {b a s K : ℕ} {word : List ℕ+}
    (hlen : word.length = s)
    (hbad :
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
        b a s K word) :
    K + 1 < Tao.geom2PNatListTerminalValue word := by
  have hfirst := hbad.1
  have hnotCap := hbad.2
  have hmargin :=
    ndGeom2ShiftedWideSymmetric_firstCrossing_overshoot_succ_le_terminal
      hlen hfirst
  unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot at hnotCap
  omega

private noncomputable def ndPropIndicatorOvershoot (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

private theorem ndPMFEventMass_eq_expectation_indicator_overshoot
    {Alpha : Type*} (p : PMF Alpha) (P : Alpha → Prop) :
    (p.toOuterMeasure {x | P x}).toReal =
      ndPMFWeightedExpectation p (fun x => ndPropIndicatorOvershoot (P x)) := by
  classical
  rw [Tao.pmfOuterMass_toReal_eq_tsum_indicator]
  unfold ndPMFWeightedExpectation
  apply tsum_congr
  intro x
  by_cases hx : P x <;> simp [ndPropIndicatorOvershoot, hx]

private theorem geom2PNatListPMF_one_eq_map_singleton_overshoot :
    Tao.geom2PNatListPMF 1 =
      Tao.geom2PNat.map (fun a => [a]) := by
  change
    (Tao.geom2PNat.bind fun a =>
      (PMF.pure []).map fun as => a :: as) = _
  rw [show (fun a : ℕ+ =>
      (PMF.pure []).map fun as => a :: as) =
        PMF.pure ∘ (fun a : ℕ+ => [a]) by
    funext a
    exact PMF.pure_map (fun as : List ℕ+ => a :: as) []]
  exact PMF.bind_pure_comp _ _

private theorem ndPMFWeightedExpectation_geom2_one_indicator_overshoot
    (P : List ℕ+ → Prop) :
    ndPMFWeightedExpectation (Tao.geom2PNatListPMF 1)
        (fun word => ndPropIndicatorOvershoot (P word)) =
      ndPMFWeightedExpectation Tao.geom2PNat
        (fun v => ndPropIndicatorOvershoot (P [v])) := by
  classical
  rw [geom2PNatListPMF_one_eq_map_singleton_overshoot]
  exact ndPMFWeightedExpectation_map_of_abs_le
    Tao.geom2PNat (fun v => [v])
    (fun word => ndPropIndicatorOvershoot (P word)) 1 (by norm_num)
    (fun word => by
      by_cases h : P word <;> simp [ndPropIndicatorOvershoot, h])

private theorem ndPMFWeightedExpectation_congr_apply_ne_zero_overshoot
    {Alpha : Type*} (p : PMF Alpha) (f g : Alpha → ℝ)
    (h : ∀ x, p x ≠ 0 → f x = g x) :
    ndPMFWeightedExpectation p f = ndPMFWeightedExpectation p g := by
  unfold ndPMFWeightedExpectation
  apply tsum_congr
  intro x
  by_cases hx : p x = 0
  · rw [hx]
    simp
  · rw [h x hx]

private theorem ndPMFWeightedExpectation_add_of_abs_le_overshoot
    {Alpha : Type*} (p : PMF Alpha) (f g : Alpha → ℝ)
    (Hf Hg : ℝ) (hHf : 0 ≤ Hf) (hHg : 0 ≤ Hg)
    (hf : ∀ x, |f x| ≤ Hf) (hg : ∀ x, |g x| ≤ Hg) :
    ndPMFWeightedExpectation p (fun x => f x + g x) =
      ndPMFWeightedExpectation p f + ndPMFWeightedExpectation p g := by
  have hfs := summable_pmf_toReal_mul_of_abs_le p f Hf hHf hf
  have hgs := summable_pmf_toReal_mul_of_abs_le p g Hg hHg hg
  unfold ndPMFWeightedExpectation
  calc
    (∑' x, (p x).toReal * (f x + g x)) =
        ∑' x, ((p x).toReal * f x + (p x).toReal * g x) := by
      apply tsum_congr
      intro x
      ring
    _ = (∑' x, (p x).toReal * f x) +
          ∑' x, (p x).toReal * g x := hfs.tsum_add hgs

private theorem
    ndGeom2ShiftedWideSymmetric_terminalBadExpectation_eq_tailFactor
    {b a s K : ℕ} {pre : List ℕ+}
    (hpre : pre.length = s - 1) (hsPos : 0 < s) :
    ndPMFWeightedExpectation Tao.geom2PNat (fun v =>
        ndPropIndicatorOvershoot
          (ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
            b a s K (pre ++ [v]))) =
      (1 / 2 : ℝ) ^ (K + 1) *
        ndPMFWeightedExpectation Tao.geom2PNat (fun v =>
          ndPropIndicatorOvershoot
            (ndGeom2ShiftedWideSymmetricFirstCrossingAt
              b a s (pre ++ [v]))) := by
  classical
  let Bad : ℕ+ → Prop := fun v =>
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
      b a s K (pre ++ [v])
  let First : ℕ+ → Prop := fun v =>
    ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s (pre ++ [v])
  let Tail : Set ℕ+ := {v | K + 1 < (v : ℕ)}
  have hlen (v : ℕ+) : (pre ++ [v]).length = s := by
    simp only [List.length_append, List.length_singleton, hpre]
    omega
  have hbadTail (v : ℕ+) (hv : Bad v) : v ∈ Tail := by
    have h := ndGeom2ShiftedWideSymmetric_terminal_gt_succ_of_badOvershoot
      (hlen v) hv
    simpa [Tail, Tao.geom2PNatListTerminalValue] using h
  have htailInsert :
      (fun v : ℕ+ => ndPropIndicatorOvershoot (Bad v)) =
        (fun v => Tail.indicator
          (fun x => ndPropIndicatorOvershoot (Bad x)) v) := by
    funext v
    by_cases hv : Bad v
    · simp [ndPropIndicatorOvershoot, hv, hbadTail v hv]
    · by_cases ht : v ∈ Tail
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        simp [ndPropIndicatorOvershoot, hv]
  have hshift (v : ℕ+) :
      Bad (ndPNatAddNat (K + 1) v) ↔ First v := by
    simpa only [Bad, First,
      ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt,
      ndGeom2ShiftedWideSymmetricFirstCrossingAt] using
      (ndFiniteFirstShiftedWideSymmetricCrossing_raiseTerminal_iff_badOvershoot
        (b := b) (a := a) (s := s) (K := K) v hpre hsPos)
  change ndPMFWeightedExpectation Tao.geom2PNat
      (fun v => ndPropIndicatorOvershoot (Bad v)) = _
  rw [htailInsert]
  rw [ndPMFWeightedExpectation_geom2_tail_indicator_eq_shift
    (K + 1) (fun x => ndPropIndicatorOvershoot (Bad x))]
  apply congrArg (fun z : ℝ => (1 / 2 : ℝ) ^ (K + 1) * z)
  apply congrArg (ndPMFWeightedExpectation Tao.geom2PNat)
  funext v
  exact congrArg ndPropIndicatorOvershoot (propext (hshift v))

theorem
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass_eq_tailFactor
    {b a s K : ℕ}
    (hs : s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b) :
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass b a s K =
      (1 / 2 : ℝ) ^ (K + 1) *
        ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s := by
  classical
  have hsPos : 0 < s := by
    have hsBounds := Finset.mem_Icc.mp hs
    omega
  let Bad : List ℕ+ → Prop := fun word =>
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
      b a s K word
  let First : List ℕ+ → Prop := fun word =>
    ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word
  have hsSplit : s - 1 + 1 = s := by omega
  unfold ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass
    ndGeom2ShiftedWideSymmetricFirstCrossingAtMass
  rw [ndPMFEventMass_eq_expectation_indicator_overshoot,
    ndPMFEventMass_eq_expectation_indicator_overshoot]
  change ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
      (fun word => ndPropIndicatorOvershoot (Bad word)) =
    (1 / 2 : ℝ) ^ (K + 1) *
      ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
        (fun word => ndPropIndicatorOvershoot (First word))
  calc
    ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
        (fun word => ndPropIndicatorOvershoot (Bad word)) =
      ndPMFWeightedExpectation (Tao.geom2PNatListPMF (s - 1))
        (fun pre =>
          ndPMFWeightedExpectation (Tao.geom2PNatListPMF 1)
            (fun future =>
              ndPropIndicatorOvershoot (Bad (pre ++ future)))) := by
        rw [← hsSplit]
        exact ndPMFWeightedExpectation_geom2_append
          (s - 1) 1 (fun word => ndPropIndicatorOvershoot (Bad word))
          1 (by norm_num) (fun word => by
            by_cases h : Bad word <;> simp [ndPropIndicatorOvershoot, h])
    _ = ndPMFWeightedExpectation (Tao.geom2PNatListPMF (s - 1))
        (fun pre =>
          ndPMFWeightedExpectation Tao.geom2PNat
            (fun v => ndPropIndicatorOvershoot (Bad (pre ++ [v])))) := by
        apply ndPMFWeightedExpectation_congr_apply_ne_zero_overshoot
        intro pre _hpreMass
        exact ndPMFWeightedExpectation_geom2_one_indicator_overshoot
          (fun future => Bad (pre ++ future))
    _ = ndPMFWeightedExpectation (Tao.geom2PNatListPMF (s - 1))
        (fun pre =>
          (1 / 2 : ℝ) ^ (K + 1) *
            ndPMFWeightedExpectation Tao.geom2PNat
              (fun v => ndPropIndicatorOvershoot (First (pre ++ [v])))) := by
        apply ndPMFWeightedExpectation_congr_apply_ne_zero_overshoot
        intro pre hpreMass
        have hpre : pre.length = s - 1 := by
          by_contra hne
          exact hpreMass
            (Tao.geom2PNatListPMF_apply_eq_zero_of_length_ne
              (s - 1) pre hne)
        simpa only [Bad, First] using
          ndGeom2ShiftedWideSymmetric_terminalBadExpectation_eq_tailFactor
            (b := b) (a := a) (s := s) (K := K) hpre hsPos
    _ = (1 / 2 : ℝ) ^ (K + 1) *
        ndPMFWeightedExpectation (Tao.geom2PNatListPMF (s - 1))
          (fun pre =>
            ndPMFWeightedExpectation Tao.geom2PNat
              (fun v => ndPropIndicatorOvershoot (First (pre ++ [v])))) := by
        exact ndPMFWeightedExpectation_const_mul
          (Tao.geom2PNatListPMF (s - 1))
          ((1 / 2 : ℝ) ^ (K + 1)) _
    _ = (1 / 2 : ℝ) ^ (K + 1) *
        ndPMFWeightedExpectation (Tao.geom2PNatListPMF (s - 1))
          (fun pre =>
            ndPMFWeightedExpectation (Tao.geom2PNatListPMF 1)
              (fun future =>
                ndPropIndicatorOvershoot (First (pre ++ future)))) := by
        congr 1
        apply ndPMFWeightedExpectation_congr_apply_ne_zero_overshoot
        intro pre _hpreMass
        symm
        exact ndPMFWeightedExpectation_geom2_one_indicator_overshoot
          (fun future => First (pre ++ future))
    _ = (1 / 2 : ℝ) ^ (K + 1) *
        ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
          (fun word => ndPropIndicatorOvershoot (First word)) := by
        congr 1
        rw [← hsSplit]
        symm
        exact ndPMFWeightedExpectation_geom2_append
          (s - 1) 1 (fun word => ndPropIndicatorOvershoot (First word))
          1 (by norm_num) (fun word => by
            by_cases h : First word <;>
              simp [ndPropIndicatorOvershoot, h])

theorem ndGeom2ShiftedWideSymmetricFirstCrossingAtMass_eq_bounded_add_bad
    (b a s K : ℕ) :
    ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s =
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
          b a s K +
        ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass
          b a s K := by
  classical
  let First : List ℕ+ → Prop := fun word =>
    ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word
  let Good : List ℕ+ → Prop := fun word =>
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
      b a s K word
  let Bad : List ℕ+ → Prop := fun word =>
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAt
      b a s K word
  unfold ndGeom2ShiftedWideSymmetricFirstCrossingAtMass
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
    ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass
  rw [ndPMFEventMass_eq_expectation_indicator_overshoot,
    ndPMFEventMass_eq_expectation_indicator_overshoot,
    ndPMFEventMass_eq_expectation_indicator_overshoot]
  change ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
      (fun word => ndPropIndicatorOvershoot (First word)) =
    ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
        (fun word => ndPropIndicatorOvershoot (Good word)) +
      ndPMFWeightedExpectation (Tao.geom2PNatListPMF s)
        (fun word => ndPropIndicatorOvershoot (Bad word))
  rw [← ndPMFWeightedExpectation_add_of_abs_le_overshoot
    (Tao.geom2PNatListPMF s)
    (fun word => ndPropIndicatorOvershoot (Good word))
    (fun word => ndPropIndicatorOvershoot (Bad word))
    1 1 (by norm_num) (by norm_num)
    (fun word => by
      by_cases h : Good word <;> simp [ndPropIndicatorOvershoot, h])
    (fun word => by
      by_cases h : Bad word <;> simp [ndPropIndicatorOvershoot, h])]
  apply congrArg (ndPMFWeightedExpectation (Tao.geom2PNatListPMF s))
  funext word
  by_cases hfirst : First word
  · by_cases hcap :
        ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K word
    · have hgood : Good word := by
        exact ⟨hfirst, hcap⟩
      have hbad : ¬Bad word := by
        intro h
        exact h.2 hcap
      simp [ndPropIndicatorOvershoot, hfirst, hgood, hbad]
    · have hgood : ¬Good word := by
        intro h
        exact hcap h.2
      have hbad : Bad word := ⟨hfirst, hcap⟩
      simp [ndPropIndicatorOvershoot, hfirst, hgood, hbad]
  · have hgood : ¬Good word := fun h => hfirst h.1
    have hbad : ¬Bad word := fun h => hfirst h.1
    simp [ndPropIndicatorOvershoot, hfirst, hgood, hbad]

theorem
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass_eq
    {b a s K : ℕ}
    (hs : s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b) :
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass b a s K =
      (1 - (1 / 2 : ℝ) ^ (K + 1)) *
        ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s := by
  have hsplit :=
    ndGeom2ShiftedWideSymmetricFirstCrossingAtMass_eq_bounded_add_bad
      b a s K
  rw [ndGeom2ShiftedWideSymmetricFirstCrossingBadOvershootAtMass_eq_tailFactor
    hs] at hsplit
  linarith

theorem
    ndGeom2ShiftedWideSymmetricFirstCrossingAtMass_eq_horizonMass
    {b a s : ℕ}
    (hs : s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b) :
    ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s =
      ((Tao.geom2PNatListPMF
          (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
        {full |
          ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s full}).toReal := by
  have hsH : s ≤ ndGeom2ShiftedWideSymmetricHorizon b :=
    (Finset.mem_Icc.mp hs).2
  let A : Set (List ℕ+) :=
    {pre | ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s pre}
  have hset :
      {full : List ℕ+ |
        ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s full} =
        (fun full : List ℕ+ => full.take s) ⁻¹' A := by
    ext full
    simpa only [A, ndGeom2ShiftedWideSymmetricFirstCrossingAt] using!
      (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a s full).symm
  change ((Tao.geom2PNatListPMF s).toOuterMeasure A).toReal = _
  rw [hset]
  symm
  exact geom2PNatListPMF_take_event_outerMeasure_toReal hsH A

theorem sum_firstCrossingAtMass_eq_shiftedWideSymmetricCrossingProbability
    (b a : ℕ) :
    (∑ s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b,
        ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s) =
      ndGeom2ShiftedWideSymmetricCrossingProbability b a := by
  classical
  let I := ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b
  let Hit := ndGeom2ShiftedWideSymmetricCrossingEligibleHit b a
  calc
    (∑ s ∈ I, ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s) =
        ∑ s ∈ I,
          ((Tao.geom2PNatListPMF
              (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
            {full | ndFiniteFirstHitAt I Hit s full}).toReal := by
      apply Finset.sum_congr rfl
      intro s hs
      simpa only [I, Hit,
        ndGeom2ShiftedWideSymmetricFirstCrossingAt] using
        ndGeom2ShiftedWideSymmetricFirstCrossingAtMass_eq_horizonMass
          (b := b) (a := a) hs
    _ = ((Tao.geom2PNatListPMF
          (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
        {full | ndFiniteAnyHit I Hit full}).toReal :=
      sum_firstHit_pmfEventMass_eq_anyHit
        (Tao.geom2PNatListPMF
          (ndGeom2ShiftedWideSymmetricHorizon b)) I Hit
    _ = ndGeom2ShiftedWideSymmetricCrossingProbability b a := by
      unfold ndGeom2ShiftedWideSymmetricCrossingProbability
      apply congrArg (fun E : Set (List ℕ+) =>
        ((Tao.geom2PNatListPMF
          (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure E).toReal)
      ext full
      simpa only [I, Hit] using!
        (ndGeom2ShiftedWideSymmetricCrossing_iff_anyEligibleHit
          b a full).symm

noncomputable def
    ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability
    (b a K : ℕ) : ℝ :=
  ∑ s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b,
    ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
      b a s K

theorem
    ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability_eq
    (b a K : ℕ) :
    ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability b a K =
      (1 - (1 / 2 : ℝ) ^ (K + 1)) *
        ndGeom2ShiftedWideSymmetricCrossingProbability b a := by
  classical
  unfold ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability
  calc
    (∑ s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b,
        ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
          b a s K) =
      ∑ s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b,
        (1 - (1 / 2 : ℝ) ^ (K + 1)) *
          ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact
          ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass_eq hs
    _ = (1 - (1 / 2 : ℝ) ^ (K + 1)) *
        ∑ s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b,
          ndGeom2ShiftedWideSymmetricFirstCrossingAtMass b a s := by
        rw [Finset.mul_sum]
    _ = (1 - (1 / 2 : ℝ) ^ (K + 1)) *
        ndGeom2ShiftedWideSymmetricCrossingProbability b a := by
      rw [sum_firstCrossingAtMass_eq_shiftedWideSymmetricCrossingProbability]

theorem
    one_sub_tailFactor_mul_shiftRate_le_boundedOvershootCrossingProbability
    {b a K : ℕ} (hb : 200 ≤ b)
    (ha : a ∈ ndGeom2ShiftedWideSymmetricShiftIndices b) :
    (1 - (1 / 2 : ℝ) ^ (K + 1)) *
        (1 - 4 * Real.exp (-(b : ℝ) / 2560000)) ≤
      ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability
        b a K := by
  rw [ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability_eq]
  apply mul_le_mul_of_nonneg_left
    (one_sub_four_mul_exp_le_shiftedWideSymmetricCrossingProbability
      hb ha)
  exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricBoundedOvershootPhysicalIncidence
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndGeom2ShiftedWideSymmetricBoundedOvershootWordCutoff
    (b a s K : ℕ) : ℕ :=
  2 * b + ndBalancedTotal (s - b) + a + K + 1

abbrev NDGeom2ShiftedWideSymmetricBoundedOvershootDepth (b : ℕ) :=
  {s : ℕ // s ∈ ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b}

noncomputable instance instFintypeShiftedWideSymmetricBoundedOvershootDepth
    (b : ℕ) :
    Fintype (NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b) :=
  Fintype.ofFinset
    (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b) (by intro s; rfl)

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricOutwardBaseGrowth
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem ten_mul_ndGeom2ShiftedWideSymmetricShiftRadius_le_three_mul_add_five
    {b : ℕ} (hb : 200 ≤ b) :
    10 * ndGeom2ShiftedWideSymmetricShiftRadius b ≤ 3 * b + 5 := by
  let w := ndGeom2ShiftedWideSymmetricWidth b
  let m := ndGeom2ShiftedWideSymmetricMarginNat b
  let c := ndBalancedTotal w
  let g := ndGeom2ShiftedWideSymmetricGap b
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  have hcLower : w + w / 2 ≤ c := by
    simpa only [c] using add_half_le_ndBalancedTotal w
  have hgap : g + c = 2 * w := by
    dsimp only [g, c, w]
    unfold ndGeom2ShiftedWideSymmetricGap
    exact Nat.sub_add_cancel
      (ndBalancedTotal_le_two_mul
        (ndGeom2ShiftedWideSymmetricWidth b))
  have hr : r + 2 * m = g := by
    simpa only [r, g, m] using
      ndGeom2ShiftedWideSymmetricShiftRadius_add_two_margin hb
  have hw : 5 * w ≤ 3 * b := by
    dsimp only [w]
    unfold ndGeom2ShiftedWideSymmetricWidth
    omega
  omega

theorem
    ndGeom2ShiftedWideSymmetric_outwardGrowth_exponent_budget
    {b : ℕ} (hb : 200 ≤ b) :
    2 + ndGeom2ShiftedWideSymmetricShiftRadius b +
          ndBalancedTotal b + 4 * (b + b / 100) ≤
      6 * b := by
  have hr :=
    ten_mul_ndGeom2ShiftedWideSymmetricShiftRadius_le_three_mul_add_five hb
  have hc := five_mul_ndBalancedTotal_le_eight_mul_add_five b
  have hq := Nat.div_mul_le_self b 100
  omega

theorem
    four_mul_twoPowShiftRadius_mul_threePow_mul_sixteenPow_base_add_oneHundredth_le_sixtyFourPow
    {b : ℕ} (hb : 200 ≤ b) :
    4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b *
          16 ^ (b + b / 100) ≤
      64 ^ b := by
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let c := ndBalancedTotal b
  have hthree : 3 ^ b ≤ 2 ^ c := by
    simpa only [c] using three_pow_le_two_pow_ndBalancedTotal b
  have hexp : 2 + r + c + 4 * (b + b / 100) ≤ 6 * b := by
    simpa only [r, c] using
      ndGeom2ShiftedWideSymmetric_outwardGrowth_exponent_budget hb
  calc
    4 * 2 ^ r * 3 ^ b * 16 ^ (b + b / 100) ≤
        4 * 2 ^ r * 2 ^ c * 16 ^ (b + b / 100) := by
      gcongr
    _ = 2 ^ (2 + r + c + 4 * (b + b / 100)) := by
      norm_num only [pow_add, pow_mul]
    _ ≤ 2 ^ (6 * b) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 64 ^ b := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, pow_mul]

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRegenerativeState
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

universe u

structure NDGeom2ShiftedWideSymmetricRegenerativeState where
  Label : Type u
  [labelFintype : Fintype Label]
  root : Label → ℕ
  base : Label → ℕ
  outerWeight : Label → ℝ
  weight_nonneg : ∀ i, 0 ≤ outerWeight i
  root_odd : ∀ i, Odd (root i)
  base_eq : ∀ i, base i = ndA5QOneRootDyadicBase (root i)
  base_twoHundred : ∀ i, 200 ≤ base i

theorem NDGeom2ShiftedWideSymmetricRegenerativeState.rootLower
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState)
    (i : S.Label) :
    16 ^ S.base i ≤ S.root i := by
  rw [S.base_eq i]
  exact (rootDyadicBase_bounds (Odd.pos (S.root_odd i))).1

noncomputable def NDGeom2ShiftedWideSymmetricRegenerativeState.denominator
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState) : ℝ := by
  letI := S.labelFintype
  exact ndGeom2PredictableOuterDenominator
    (Finset.univ : Finset S.Label) S.outerWeight

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricPhysicalScaleIntervalOverlap
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

noncomputable def ndGeom2ShiftedWideSymmetricPhysicalLowerScale
    (b a root : ℕ) : ℝ :=
  ((2 ^ a * 4 ^ b * root : ℕ) : ℝ) /
    ((4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b : ℕ) : ℝ)

noncomputable def ndGeom2ShiftedWideSymmetricPhysicalIntervalMin
    (b root : ℕ) : ℝ :=
  ndGeom2ShiftedWideSymmetricPhysicalLowerScale b 0 root

noncomputable def ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
    (b root : ℕ) : ℝ :=
  ndGeom2ShiftedWideSymmetricPhysicalLowerScale b
    (2 * ndGeom2ShiftedWideSymmetricShiftRadius b) root

theorem ndGeom2ShiftedWideSymmetricPhysicalLowerScale_succ
    (b a root : ℕ) :
    ndGeom2ShiftedWideSymmetricPhysicalLowerScale b (a + 1) root =
      2 * ndGeom2ShiftedWideSymmetricPhysicalLowerScale b a root := by
  unfold ndGeom2ShiftedWideSymmetricPhysicalLowerScale
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add, pow_one]
  ring

theorem exists_ndGeom2ShiftedWideSymmetricPhysicalLowerScale_mem_twoMul
    {b root : ℕ} {X : ℝ} (hX : 0 < X)
    (hmin : ndGeom2ShiftedWideSymmetricPhysicalIntervalMin b root ≤ X)
    (hmax : X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax b root) :
    ∃ a ∈ ndGeom2ShiftedWideSymmetricShiftIndices b,
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalLowerScale b a root ∧
        ndGeom2ShiftedWideSymmetricPhysicalLowerScale b a root < 2 * X := by
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let P : ℕ → Prop := fun a =>
    a ≤ 2 * r ∧ X ≤ ndGeom2ShiftedWideSymmetricPhysicalLowerScale b a root
  have hex : ∃ a, P a := by
    refine ⟨2 * r, le_rfl, ?_⟩
    simpa only [P, r, ndGeom2ShiftedWideSymmetricPhysicalIntervalMax] using hmax
  let a := Nat.find hex
  have ha : P a := Nat.find_spec hex
  refine ⟨a, ?_, ha.2, ?_⟩
  · unfold ndGeom2ShiftedWideSymmetricShiftIndices
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le a, ha.1⟩
  · by_cases ha0 : a = 0
    · have hXlt : X < 2 * X := by linarith
      simpa only [a, ha0,
        ndGeom2ShiftedWideSymmetricPhysicalIntervalMin] using
          hmin.trans_lt hXlt
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      have hprevlt : a - 1 < a := by omega
      have hnot : ¬P (a - 1) := Nat.find_min hex hprevlt
      have hprevBound : a - 1 ≤ 2 * r := by omega
      have hprevNot :
          ¬X ≤ ndGeom2ShiftedWideSymmetricPhysicalLowerScale b (a - 1) root :=
        fun hprev => hnot ⟨hprevBound, hprev⟩
      have hprevLt :
          ndGeom2ShiftedWideSymmetricPhysicalLowerScale b (a - 1) root < X :=
        lt_of_not_ge hprevNot
      have haEq : a = (a - 1) + 1 := by omega
      rw [haEq,
        ndGeom2ShiftedWideSymmetricPhysicalLowerScale_succ]
      linarith

theorem two_pow_nineteen_mul_div_twelve_le_three_pow (m : ℕ) :
    2 ^ ((19 * m) / 12) ≤ 3 ^ m := by
  let q := m / 12
  let r := m % 12
  have hr : r < 12 := by
    dsimp only [r]
    exact Nat.mod_lt _ (by norm_num)
  have hm : m = 12 * q + r := by
    dsimp only [q, r]
    omega
  have hblocks : 2 ^ (19 * q) ≤ 3 ^ (12 * q) := by
    calc
      2 ^ (19 * q) = (2 ^ 19) ^ q := pow_mul 2 19 q
      _ ≤ (3 ^ 12) ^ q :=
        Nat.pow_le_pow_left (by norm_num) q
      _ = 3 ^ (12 * q) := (pow_mul 3 12 q).symm
  have hremainder : 2 ^ ((19 * r) / 12) ≤ 3 ^ r := by
    interval_cases r <;> norm_num
  calc
    2 ^ ((19 * m) / 12) =
        2 ^ (19 * q + (19 * r) / 12) := by
      congr 1
      omega
    _ = 2 ^ (19 * q) * 2 ^ ((19 * r) / 12) := by rw [pow_add]
    _ ≤ 3 ^ (12 * q) * 3 ^ r := Nat.mul_le_mul hblocks hremainder
    _ = 3 ^ (12 * q + r) := by rw [pow_add]
    _ = 3 ^ m := by rw [hm]

theorem nineteen_mul_div_twelve_le_ndBalancedTotal (m : ℕ) :
    (19 * m) / 12 ≤ ndBalancedTotal m := by
  have hmono := Nat.clog_monotone 2
    (two_pow_nineteen_mul_div_twelve_le_three_pow m)
  rw [Nat.clog_pow 2 ((19 * m) / 12) (by norm_num)] at hmono
  exact hmono

theorem three_pow_le_two_pow_twentySeven_mul_add_sixteen_div_seventeen
    (m : ℕ) :
    3 ^ m ≤ 2 ^ ((27 * m + 16) / 17) := by
  let q := m / 17
  let r := m % 17
  have hr : r < 17 := by
    dsimp only [r]
    exact Nat.mod_lt _ (by norm_num)
  have hm : m = 17 * q + r := by
    dsimp only [q, r]
    omega
  have hblocks : 3 ^ (17 * q) ≤ 2 ^ (27 * q) := by
    calc
      3 ^ (17 * q) = (3 ^ 17) ^ q := pow_mul 3 17 q
      _ ≤ (2 ^ 27) ^ q :=
        Nat.pow_le_pow_left (by norm_num) q
      _ = 2 ^ (27 * q) := (pow_mul 2 27 q).symm
  have hremainder : 3 ^ r ≤ 2 ^ ((27 * r + 16) / 17) := by
    interval_cases r <;> norm_num
  calc
    3 ^ m = 3 ^ (17 * q + r) := by rw [hm]
    _ = 3 ^ (17 * q) * 3 ^ r := by rw [pow_add]
    _ ≤ 2 ^ (27 * q) * 2 ^ ((27 * r + 16) / 17) :=
      Nat.mul_le_mul hblocks hremainder
    _ = 2 ^ (27 * q + (27 * r + 16) / 17) := by rw [pow_add]
    _ = 2 ^ ((27 * m + 16) / 17) := by
      congr 1
      omega

theorem seventeen_mul_ndBalancedTotal_le_twentySeven_mul_add_sixteen
    (m : ℕ) :
    17 * ndBalancedTotal m ≤ 27 * m + 16 := by
  have htotal : ndBalancedTotal m ≤ (27 * m + 16) / 17 := by
    apply Nat.clog_le_of_le_pow
    exact
      three_pow_le_two_pow_twentySeven_mul_add_sixteen_div_seventeen m
  omega

theorem oneHundredNinetyThree_mul_base_le_eightHundredFifty_mul_shiftRadius_add
    {b : ℕ} (hb : 200 ≤ b) :
    193 * b ≤
      850 * ndGeom2ShiftedWideSymmetricShiftRadius b + 1080 := by
  let w := ndGeom2ShiftedWideSymmetricWidth b
  let m := ndGeom2ShiftedWideSymmetricMarginNat b
  let c := ndBalancedTotal w
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  have hc : 17 * c ≤ 27 * w + 16 := by
    simpa only [c] using
      seventeen_mul_ndBalancedTotal_le_twentySeven_mul_add_sixteen w
  have hgap :
      ndGeom2ShiftedWideSymmetricGap b + c = 2 * w := by
    dsimp only [c, w]
    unfold ndGeom2ShiftedWideSymmetricGap
    exact Nat.sub_add_cancel
      (ndBalancedTotal_le_two_mul
        (ndGeom2ShiftedWideSymmetricWidth b))
  have hr : r + 2 * m = ndGeom2ShiftedWideSymmetricGap b := by
    simpa only [r, m] using
      ndGeom2ShiftedWideSymmetricShiftRadius_add_two_margin hb
  have hw : 3 * b ≤ 5 * w + 4 := by
    dsimp only [w]
    unfold ndGeom2ShiftedWideSymmetricWidth
    omega
  have hm : 100 * m ≤ b := by
    dsimp only [m]
    unfold ndGeom2ShiftedWideSymmetricMarginNat
    omega
  dsimp only [w, m, c, r] at hc hgap hr hw hm ⊢
  omega

theorem ndGeom2ShiftedWideSymmetric_intervalOverlap_exponent
    {b b' K : ℕ} (hb : 600 ≤ b) (hb' : 200 ≤ b')
    (hK : K ≤ b / 200)
    (hbase : (19 * b) / 12 + 4 * b' < K + 6 * b + 5) :
    K + 1 + 2 * b' <
      ndGeom2ShiftedWideSymmetricShiftRadius b +
        ndGeom2ShiftedWideSymmetricShiftRadius b' +
          (19 * b') / 12 := by
  have hr :=
    oneHundredNinetyThree_mul_base_le_eightHundredFifty_mul_shiftRadius_add
      (show 200 ≤ b by omega)
  have hr' :=
    oneHundredNinetyThree_mul_base_le_eightHundredFifty_mul_shiftRadius_add
      hb'
  have hround : 19 * b ≤ 12 * ((19 * b) / 12) + 11 := by omega
  have hround' : 19 * b' ≤ 12 * ((19 * b') / 12) + 11 := by omega
  have hKmul : 200 * K ≤ b := by omega
  omega

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricPhysicalScaleIntervalAdvance
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

private theorem four_mul_six_pow_le_sixtyFour_pow
    {b : ℕ} (hb : 1 ≤ b) :
    4 * 6 ^ b ≤ 64 ^ b := by
  have hsix : 6 ^ b ≤ 16 ^ b :=
    Nat.pow_le_pow_left (by norm_num) b
  have hfour : 4 ≤ 4 ^ b := by
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < (4 : ℕ)) hb
    simpa only [pow_one] using hpow
  calc
    4 * 6 ^ b ≤ 4 * 16 ^ b := Nat.mul_le_mul_left 4 hsix
    _ ≤ 4 ^ b * 16 ^ b := Nat.mul_le_mul_right (16 ^ b) hfour
    _ = 64 ^ b := by rw [← mul_pow]; norm_num

theorem twoPow_base_le_ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
    {b root : ℕ} (hb : 1 ≤ b) (hroot : 16 ^ b ≤ root) :
    ((2 ^ b : ℕ) : ℝ) ≤
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax b root := by
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  have hr : 2 ^ r ≤ 2 ^ (2 * r) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hscale : 4 * 6 ^ b ≤ 64 ^ b :=
    four_mul_six_pow_le_sixtyFour_pow hb
  have hnat :
      2 ^ b * (4 * 2 ^ r * 3 ^ b) ≤
        2 ^ (2 * r) * 4 ^ b * root := by
    calc
      2 ^ b * (4 * 2 ^ r * 3 ^ b) =
          2 ^ r * (4 * 6 ^ b) := by
        rw [show 6 ^ b = 2 ^ b * 3 ^ b by
          rw [← mul_pow]
          norm_num]
        ring
      _ ≤ 2 ^ (2 * r) * 64 ^ b := Nat.mul_le_mul hr hscale
      _ = 2 ^ (2 * r) * (4 ^ b * 16 ^ b) := by
        rw [← mul_pow]
        norm_num
      _ ≤ 2 ^ (2 * r) * (4 ^ b * root) := by
        gcongr
      _ = 2 ^ (2 * r) * 4 ^ b * root := by ring
  unfold ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
    ndGeom2ShiftedWideSymmetricPhysicalLowerScale
  change
    ((2 ^ b : ℕ) : ℝ) ≤
      ((2 ^ (2 * r) * 4 ^ b * root : ℕ) : ℝ) /
        ((4 * 2 ^ r * 3 ^ b : ℕ) : ℝ)
  apply (le_div_iff₀
    (by positivity : (0 : ℝ) < ((4 * 2 ^ r * 3 ^ b : ℕ) : ℝ))).2
  exact_mod_cast hnat

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideBoundedOvershootRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndGeom2ShiftedWideSymmetricHit_reverse_of_length
    {b a s : ℕ} {rootSide : List ℕ+}
    (hlen : rootSide.length = s)
    (hhit : ndGeom2ShiftedWideSymmetricHit b a s rootSide) :
    ndGeom2ShiftedWideSymmetricHit b a s rootSide.reverse := by
  have htake : rootSide.take s = rootSide := by
    rw [← hlen]
    exact List.take_length
  have htakeReverse : rootSide.reverse.take s = rootSide.reverse := by
    rw [← hlen, ← List.length_reverse]
    exact List.take_length
  unfold ndGeom2ShiftedWideSymmetricHit at hhit ⊢
  rw [htake] at hhit
  rw [htakeReverse, Tao.taoTupleWeight_reverse]
  exact hhit

theorem ndGeom2ShiftedWideSymmetricBoundedOvershoot_reverse
    (b a s K : ℕ) (rootSide : List ℕ+) :
    ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K rootSide.reverse ↔
      ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K rootSide := by
  unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot
  rw [Tao.taoTupleWeight_reverse]

end

end PositiveDensity

end ND

end Erdos1135
end
