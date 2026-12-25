import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
import Mathlib.NumberTheory.Padics.PadicVal.Basic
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
import Conjectures.Collatz.BasinUnitDensity.Density24

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideBoundedOvershootPhysicalIncidence
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

noncomputable def
    ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset
    (b a s K : ℕ) (x : ZMod (3 ^ s)) : Finset (List ℕ+) := by
  classical
  exact
    (Tao.shortValuationLists s
      (ndGeom2ShiftedWideSymmetricBoundedOvershootWordCutoff b a s K)).filter
        fun rootSide =>
          ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
              b a s K rootSide ∧
            Tao.taoSection7OffsetZMod s rootSide = x

theorem
    mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff
    {b a s K : ℕ} {x : ZMod (3 ^ s)} {rootSide : List ℕ+} :
    rootSide ∈
        ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset
          b a s K x ↔
      rootSide.length = s ∧
        ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
            b a s K rootSide ∧
          Tao.taoSection7OffsetZMod s rootSide = x := by
  classical
  constructor
  · intro hword
    rcases Finset.mem_filter.mp hword with ⟨hshort, hevent, hoffset⟩
    rcases Tao.mem_shortValuationLists_iff.mp hshort with ⟨v, rfl⟩
    exact ⟨Tao.BoundedValuationTuple.toList_length v, hevent, hoffset⟩
  · rintro ⟨hlen, hevent, hoffset⟩
    have hweight :
        Tao.taoTupleWeight rootSide <
          ndGeom2ShiftedWideSymmetricBoundedOvershootWordCutoff
            b a s K := by
      have hover := hevent.2
      unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot at hover
      unfold ndGeom2ShiftedWideSymmetricBoundedOvershootWordCutoff
      omega
    let v : Tao.BoundedValuationTuple s
        (ndGeom2ShiftedWideSymmetricBoundedOvershootWordCutoff b a s K) :=
      Tao.BoundedValuationTuple.ofList rootSide hlen hweight
    apply Finset.mem_filter.mpr
    refine ⟨?_, hevent, hoffset⟩
    rw [Tao.mem_shortValuationLists_iff]
    exact ⟨v, (Tao.BoundedValuationTuple.toList_ofList
      rootSide hlen hweight).symm⟩

abbrev NDGeom2ShiftedWideSymmetricRootSideBoundedOvershootWord
    (root b a K : ℕ)
    (s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b) :=
  {rootSide : List ℕ+ // rootSide ∈
    ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset
      b a s.1 K (root : ZMod (3 ^ s.1))}

noncomputable instance instFintypeShiftedWideSymmetricRootSideBoundedOvershootWord
    (root b a K : ℕ)
    (s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b) :
    Fintype
      (NDGeom2ShiftedWideSymmetricRootSideBoundedOvershootWord
        root b a K s) :=
  Fintype.ofFinset
    (ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset
      b a s.1 K (root : ZMod (3 ^ s.1))) (by intro rootSide; rfl)

abbrev NDGeom2PredictableRootSideBoundedOvershootIncidence
    (Label : Type*) (root base shift : Label → ℕ) (K : ℕ) :=
  Σ i : Label,
    Σ s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth (base i),
      NDGeom2ShiftedWideSymmetricRootSideBoundedOvershootWord
        (root i) (base i) (shift i) K s

def ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : Label :=
  z.1

def ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : ℕ :=
  z.2.1.1

def ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : List ℕ+ :=
  z.2.2.1

def ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : List ℕ+ :=
  (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z).reverse

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z ∈
      ndGeom2ShiftedWideSymmetricCrossingSelectedDepths
        (base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) :=
  z.2.1.2

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_word_mem
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z ∈
      ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset
        (base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
        (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) K
        (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) :
          ZMod (3 ^
            ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)) :=
  z.2.2.2

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z).length =
      ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z :=
  (mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mp
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_mem z)).1

theorem
    ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z).length =
      ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z := by
  unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord
  rw [List.length_reverse,
    ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length]

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_firstCrossing
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    ndGeom2ShiftedWideSymmetricFirstCrossingAt
      (base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z) :=
  (mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mp
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_mem z)).2.1.1

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_boundedOvershoot
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    ndGeom2ShiftedWideSymmetricBoundedOvershoot
      (base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) K
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z) :=
  (mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mp
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_mem z)).2.1.2

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_section7Compatible
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) :
        ZMod (3 ^ ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)) =
      Tao.taoSection7OffsetZMod
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z) :=
  (mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mp
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_mem z)).2.2.symm

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_affineCompatible
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) :
        ZMod (3 ^ ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)) =
      Tao.taoAffineOffsetZMod
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z) := by
  rw [ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord]
  rw [Tao.taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length z)]
  exact ndGeom2PredictableRootSideBoundedOvershootIncidence_section7Compatible z

noncomputable def ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : ℝ :=
  (3 : ℝ) ^ ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z *
    ((Tao.geom2PNatListPMF
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z)).toReal

noncomputable def ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (outerWeight : Label → ℝ)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : ℝ :=
  outerWeight (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
    ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z

noncomputable def ndGeom2PredictableRootSideBoundedOvershootIncidenceMass
    {Label : Type*} [Fintype Label]
    (outerWeight : Label → ℝ) (root base shift : Label → ℕ) (K : ℕ) : ℝ :=
  ∑ z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K,
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom_nonneg
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    0 ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z := by
  unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (outerWeight : Label → ℝ) (hweight : ∀ i, 0 ≤ outerWeight i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    0 ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      outerWeight z := by
  unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
  exact mul_nonneg (hweight _)
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom_nonneg z)

def ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) : ℕ :=
  Tao.taoAffineSourceCandidate
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z)
    (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_room
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    2 * 3 ^ ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z <
      root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  exact ndGeom2ShiftedWideSymmetric_two_mul_three_pow_lt_root
    (hbaseNine i)
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z)
    (hrootLower i)

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    Odd (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) ∧
      Tao.taoAffList
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℚ) =
        (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) : ℚ) := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  obtain ⟨source, hAff, _hunique⟩ :=
    Tao.existsUnique_taoAffList_eq_of_affineOffsetZMod
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length z)
      (hrootOdd i)
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_room
        hbaseNine hrootLower z)
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_affineCompatible z)
  have hsource :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z =
        source.1 := by
    unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
    exact Tao.taoAffineSourceCandidate_eq_of_taoAffList_eq
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length z)
      hAff
  rw [hsource]
  exact ⟨source.2, hAff⟩

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    Odd (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) :=
  (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
    hrootOdd hbaseNine hrootLower z).1

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_valuation
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    Tao.syracuseValuationPNatList
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
          hrootOdd hbaseNine hrootLower z) =
      ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z := by
  rcases Tao.taoAffList_oddNat_decode
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z)
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
      (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (hrootOdd _)
      ((ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
        hrootOdd hbaseNine hrootLower z).2) with
    ⟨_hodd, hvalues, _hiterate⟩
  simpa only [
    ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length z]
    using hvalues

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (Tao.syracuse^[
        ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z])
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) =
      root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) := by
  rcases Tao.taoAffList_oddNat_decode
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z)
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
      (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (hrootOdd _)
      ((ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
        hrootOdd hbaseNine hrootLower z).2) with
    ⟨_hodd, _hvalues, hiterate⟩
  simpa only [
    ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length z]
    using hiterate

theorem ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    2 ^ shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
          4 ^ base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
          root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) ≤
        4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius
            (base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) *
          3 ^ base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
          ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∧
      2 ^ ndGeom2ShiftedWideSymmetricShiftRadius
            (base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) *
          3 ^ base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
          ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ≤
        2 * 2 ^ K *
          2 ^ shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
          4 ^ base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) *
          root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let b := base i
  let a := shift i
  let s := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  let rootSide :=
    ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z
  let word :=
    ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z
  have hhitRootSide : ndGeom2ShiftedWideSymmetricHit b a s rootSide :=
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_firstCrossing z).2.1.2
  have hhitWord : ndGeom2ShiftedWideSymmetricHit b a s word := by
    exact ndGeom2ShiftedWideSymmetricHit_reverse_of_length
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length z)
      hhitRootSide
  have hoverWord : ndGeom2ShiftedWideSymmetricBoundedOvershoot b a s K word := by
    exact (ndGeom2ShiftedWideSymmetricBoundedOvershoot_reverse
      b a s K rootSide).2
        (ndGeom2PredictableRootSideBoundedOvershootIncidence_boundedOvershoot z)
  exact shiftedWideSymmetric_affineSource_crossBounds_of_boundedOvershoot
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length z)
    hhitWord hoverWord
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_room
      hbaseNine hrootLower z)
    ((ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
      hrootOdd hbaseNine hrootLower z).2)

theorem ndGeom2PredictableRootSideBoundedOvershootIncidence_ext
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    {z w : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K}
    (hlabel :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel w)
    (hdepth :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth w)
    (hword :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord w) :
    z = w := by
  rcases z with ⟨i, s, zword⟩
  rcases w with ⟨j, t, wword⟩
  change i = j at hlabel
  subst j
  change (s : ℕ) = (t : ℕ) at hdepth
  have hst : s = t := Subtype.ext hdepth
  subst t
  change zword.1 = wword.1 at hword
  have hzw : zword = wword := Subtype.ext hword
  subst wword
  rfl

private theorem ndFiniteFirstHitAt_unique_depth
    {I : Finset ℕ} {Hit : ℕ → List ℕ+ → Prop}
    {s t : ℕ} {full : List ℕ+}
    (hs : ndFiniteFirstHitAt I Hit s full)
    (ht : ndFiniteFirstHitAt I Hit t full) :
    s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact (ht.2.2 s hs.1 hst) hs.2.1
  · exact (hs.2.2 t ht.1 hts) ht.2.1

theorem
    ndGeom2PredictableRootSideBoundedOvershootIncidence_eq_of_label_eq_of_commonPrefix
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    {z w : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K}
    (hlabel :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel w)
    {fullRootSide : List ℕ+}
    (hzPrefix :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z =
        fullRootSide.take
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z))
    (hwPrefix :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord w =
        fullRootSide.take
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth w)) :
    z = w := by
  let iz := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let iw := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel w
  let sz := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  let sw := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth w
  have hzFirstTake :
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths (base iz))
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit
          (base iz) (shift iz)) sz
        (fullRootSide.take sz) := by
    simpa only [iz, sz, ← hzPrefix] using!
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_firstCrossing z)
  have hzFirst :
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths (base iz))
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit
          (base iz) (shift iz)) sz fullRootSide :=
    (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff
      (base iz) (shift iz) sz fullRootSide).mp hzFirstTake
  have hwFirstTake :
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths (base iw))
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit
          (base iw) (shift iw)) sw
        (fullRootSide.take sw) := by
    simpa only [iw, sw, ← hwPrefix] using!
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_firstCrossing w)
  have hwFirst :
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths (base iw))
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit
          (base iw) (shift iw)) sw fullRootSide :=
    (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff
      (base iw) (shift iw) sw fullRootSide).mp hwFirstTake
  have hi : iz = iw := hlabel
  have hwFirst' :
      ndFiniteFirstHitAt
        (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths (base iz))
        (ndGeom2ShiftedWideSymmetricCrossingEligibleHit
          (base iz) (shift iz)) sw fullRootSide := by
    simpa only [hi] using hwFirst
  have hdepth : sz = sw := ndFiniteFirstHitAt_unique_depth hzFirst hwFirst'
  have hdepth' :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth w := by
    simpa only [sz, sw] using hdepth
  have hword :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord w := by
    rw [hzPrefix, hwPrefix, hdepth']
  exact ndGeom2PredictableRootSideBoundedOvershootIncidence_ext
    hlabel hdepth' hword

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideHistoryInjectivity
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

def ndGeom2RootSideCapTail (cap : ℕ → ℕ) : ℕ → ℕ :=
  fun n => cap (n + 1)

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideHistoryPhysicalCollision
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

structure NDGeom2RootSideSyracusePath (source terminal : ℕ) where
  sourceOdd : Odd source
  depth : ℕ
  word : List ℕ+
  word_length : word.length = depth
  valuation_eq :
    Tao.syracuseValuationPNatList depth source sourceOdd = word
  terminal_eq : (Tao.syracuse^[depth]) source = terminal

def NDGeom2RootSideSyracusePath.nil (N : ℕ) (hN : Odd N) :
    NDGeom2RootSideSyracusePath N N where
  sourceOdd := hN
  depth := 0
  word := []
  word_length := rfl
  valuation_eq := rfl
  terminal_eq := by simp

private theorem rootSideSyracuseValuationPNatList_congr_source
    {n M N : ℕ} (hM : Odd M) (hN : Odd N) (hMN : M = N) :
    Tao.syracuseValuationPNatList n M hM =
      Tao.syracuseValuationPNatList n N hN := by
  subst N
  rfl

noncomputable def NDGeom2RootSideSyracusePath.appendRootSideIncidence
    {Label : Type*} {root base shift : Label → ℕ} {K source : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K)
    (p : NDGeom2RootSideSyracusePath source
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) :
    NDGeom2RootSideSyracusePath source
      (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) where
  sourceOdd := p.sourceOdd
  depth := p.depth +
    ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  word := p.word ++
    ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z
  word_length := by
    rw [List.length_append, p.word_length,
      ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length]
  valuation_eq := by
    have htail :
        Tao.syracuseValuationPNatList
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
            ((Tao.syracuse^[p.depth]) source)
            (Tao.syracuse_iterate_odd_trajectory
              p.depth source p.sourceOdd) =
          ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z := by
      exact
        (rootSideSyracuseValuationPNatList_congr_source
          (Tao.syracuse_iterate_odd_trajectory p.depth source p.sourceOdd)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
            hrootOdd hbaseNine hrootLower z)
          p.terminal_eq).trans
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_valuation
              hrootOdd hbaseNine hrootLower z)
    rw [Tao.syracuseValuationPNatList_add, p.valuation_eq, htail]
  terminal_eq := by
    rw [Nat.add_comm, Function.iterate_add_apply, p.terminal_eq,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate
        hrootOdd hbaseNine hrootLower z]

@[simp] theorem NDGeom2RootSideSyracusePath.appendRootSideIncidence_depth
    {Label : Type*} {root base shift : Label → ℕ} {K source : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K)
    (p : NDGeom2RootSideSyracusePath source
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) :
    (p.appendRootSideIncidence hrootOdd hbaseNine hrootLower z).depth =
      p.depth + ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z :=
  rfl

theorem NDGeom2RootSideSyracusePath.word_eq_of_source_depth_eq
    {source₁ source₂ terminal₁ terminal₂ : ℕ}
    (p : NDGeom2RootSideSyracusePath source₁ terminal₁)
    (q : NDGeom2RootSideSyracusePath source₂ terminal₂)
    (hsource : source₁ = source₂) (hdepth : p.depth = q.depth) :
    p.word = q.word := by
  have hp := p.valuation_eq
  have hq := q.valuation_eq
  subst source₂
  rw [hdepth] at hp
  exact hp.symm.trans hq

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideIntervalFirstReachingRootTerminal
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

private theorem rootTerminal_prefixLikelihood_le_terminal_div_source
    (source : ℕ) (hsource : Odd source) (depth : ℕ) :
    ndCommonZOrbitPrefixLikelihood source hsource depth ≤
      (((Tao.syracuse^[depth]) source : ℕ) : ℝ) / (source : ℝ) := by
  let terminal := (Tao.syracuse^[depth]) source
  have hsourcePos : (0 : ℝ) < source := by
    exact_mod_cast Odd.pos hsource
  have hterminalPos : (0 : ℝ) < terminal := by
    exact_mod_cast Odd.pos
      (Tao.syracuse_iterate_odd_trajectory depth source hsource)
  have hfactor :
      ndCommonZOrbitPrefixMass source hsource depth =
        ndCommonZOrbitPrefixLikelihood source hsource depth *
          (1 / (terminal : ℝ)) := by
    have hadd := ndCommonZOrbitPrefixMass_add source hsource depth 0
    simpa only [Nat.add_zero, ndCommonZOrbitPrefixMass_zero, terminal] using
      hadd
  have hmass := ndCommonZOrbitPrefixMass_le_zero source hsource depth
  rw [hfactor, ndCommonZOrbitPrefixMass_zero] at hmass
  apply (le_div_iff₀ hsourcePos).2
  have hscaled := mul_le_mul_of_nonneg_right hmass hterminalPos.le
  calc
    ndCommonZOrbitPrefixLikelihood source hsource depth * (source : ℝ) =
        (ndCommonZOrbitPrefixLikelihood source hsource depth *
            (1 / (terminal : ℝ))) *
          (terminal : ℝ) * (source : ℝ) := by
      field_simp
    _ ≤ (1 / (source : ℝ)) * (terminal : ℝ) * (source : ℝ) := by
      exact mul_le_mul_of_nonneg_right hscaled hsourcePos.le
    _ = (terminal : ℝ) := by field_simp

theorem
    ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom_eq_prefixLikelihood
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z =
      ndCommonZOrbitPrefixLikelihood
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
          hrootOdd hbaseNine hrootLower z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) := by
  have hpmf := Tao.geom2PNatListPMF_apply_length_toReal
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord z)
  rw [ndGeom2PredictableRootSideBoundedOvershootIncidence_chronologicalWord_length
    z] at hpmf
  unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom
    ndCommonZOrbitPrefixLikelihood ndCommonZOrbitPrefixGeomMass
  rw [ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_valuation
    hrootOdd hbaseNine hrootLower z]
  rw [← hpmf]
  unfold
    ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord
  rw [Tao.geom2PNatListPMF_apply_reverse]
  ring

theorem
    ndGeom2PredictableRootSideBoundedOvershootIncidence_source_mul_atom_le_root
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) *
        ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z ≤
      (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) : ℝ) := by
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let depth := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  let terminal :=
    root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
  have hsourceOdd : Odd source := by
    simpa only [source] using
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
        hrootOdd hbaseNine hrootLower z
  have hsourcePos : (0 : ℝ) < source := by
    exact_mod_cast Odd.pos hsourceOdd
  have hlike :=
    rootTerminal_prefixLikelihood_le_terminal_div_source
      source hsourceOdd depth
  have hiterate : (Tao.syracuse^[depth]) source = terminal := by
    simpa only [source, depth, terminal] using
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate
        hrootOdd hbaseNine hrootLower z
  rw [hiterate] at hlike
  rw [ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom_eq_prefixLikelihood
    hrootOdd hbaseNine hrootLower z]
  calc
    (source : ℝ) * ndCommonZOrbitPrefixLikelihood source hsourceOdd depth =
        ndCommonZOrbitPrefixLikelihood source hsourceOdd depth *
          (source : ℝ) := by ring
    _ ≤ ((terminal : ℝ) / (source : ℝ)) * (source : ℝ) :=
      mul_le_mul_of_nonneg_right hlike hsourcePos.le
    _ = (terminal : ℝ) := by field_simp

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideIntervalFirstReachingTerminalSourceClock
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section



set_option maxRecDepth 4096 in
theorem NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideRootUpper
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState)
    (i : S.Label) :
    S.root i < 16 ^ (S.base i + 1) := by
  have hbounds := rootDyadicBase_bounds (Odd.pos (S.root_odd i))
  rw [← S.base_eq i] at hbounds
  exact hbounds.2

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.SyracuseBoundedRealizer
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

def ndThreeUnitResidue {m : ℕ} (x : ZMod (3 ^ m)) : Prop :=
  x.val % 3 ≠ 0

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.A5CoarseUnitSupport
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem ndThreeUnitResidue_of_projection_ne_zero
    {m : ℕ} (hm : 0 < m) (x : ZMod (3 ^ m))
    (hproj : Tao.taoZModThreeProjection (Nat.one_le_iff_ne_zero.mpr hm.ne') x ≠ 0) :
    ndThreeUnitResidue x := by
  unfold ndThreeUnitResidue
  intro hmod
  apply hproj
  rw [Tao.taoZModThreeProjection_eq_natCast_val]
  exact (ZMod.natCast_eq_zero_iff x.val 3).2
    ((Nat.dvd_iff_mod_eq_zero).2 hmod)

theorem taoSection7OffsetZMod_one_ne_zero (as : List ℕ+) :
    Tao.taoSection7OffsetZMod 1 as ≠ 0 := by
  simp [Tao.taoSection7OffsetZMod]
  intro h
  exfalso
  have hdvd : 3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).1 h
  norm_num at hdvd

theorem ndThreeUnitResidue_taoSection7OffsetZMod
    {m : ℕ} (hm : 0 < m) (as : List ℕ+) :
    ndThreeUnitResidue (Tao.taoSection7OffsetZMod m as) := by
  apply ndThreeUnitResidue_of_projection_ne_zero hm
  rw [Tao.taoSection7OffsetZMod_projection_eq_take_of_le]
  exact taoSection7OffsetZMod_one_ne_zero (as.take 1)

theorem syracPMF_toReal_eq_zero_of_not_unit
    {m : ℕ} (hm : 0 < m) (x : ZMod (3 ^ m))
    (hx : ¬ ndThreeUnitResidue x) :
    (Tao.syracPMF m x).toReal = 0 := by
  classical
  rw [Tao.syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod,
    Tao.pmf_map_apply_toReal_tsum]
  calc
    (∑' as : List ℕ+,
        if x = Tao.taoSection7OffsetZMod m as then
          (Tao.geom2PNatListPMF m as).toReal else 0) =
        ∑' _as : List ℕ+, (0 : ℝ) := by
      apply tsum_congr
      intro as
      have hne : x ≠ Tao.taoSection7OffsetZMod m as := by
        intro h
        apply hx
        rw [h]
        exact ndThreeUnitResidue_taoSection7OffsetZMod hm as
      simp [hne]
    _ = 0 := tsum_zero

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2MarkedFirstHitUnitSupportEnergyFloor
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndThreeUnitResidue_iff_isUnit
    {n : ℕ} (hn : 0 < n) (x : ZMod (3 ^ n)) :
    ndThreeUnitResidue x ↔ IsUnit x := by
  constructor
  · intro hx
    have hnot : ¬3 ∣ x.val := by
      intro hdiv
      exact hx (Nat.mod_eq_zero_of_dvd hdiv)
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime x.val (3 ^ n)).2
      (Nat.prime_three.coprime_pow_of_not_dvd hnot)
  · intro hx
    have hxNat : IsUnit (x.val : ZMod (3 ^ n)) := by
      simpa only [ZMod.natCast_zmod_val] using hx
    have hcoprime : Nat.Coprime x.val (3 ^ n) :=
      (ZMod.isUnit_iff_coprime x.val (3 ^ n)).1 hxNat
    have hcoprimeThree : Nat.Coprime x.val 3 :=
      hcoprime.coprime_dvd_right (dvd_pow_self 3 hn.ne')
    have hnot : ¬3 ∣ x.val :=
      Nat.prime_three.coprime_iff_not_dvd.mp hcoprimeThree.symm
    intro hmod
    exact hnot (Nat.dvd_of_mod_eq_zero hmod)

theorem ndThreeUnitResidue_projection_iff
    {s H : ℕ} (hs : 0 < s) (hsH : s ≤ H)
    (y : ZMod (3 ^ H)) :
    ndThreeUnitResidue y ↔
      ndThreeUnitResidue (Tao.taoZModThreeProjection hsH y) := by
  unfold ndThreeUnitResidue
  have h :=
    Tao.zmodThreePowMultiple_projection_iff
      (q := 1) (r := s) (T := H) hs hsH y
  rw [Tao.zmodThreePowMultiple_iff_dvd_val (hs.trans_le hsH),
    Tao.zmodThreePowMultiple_iff_dvd_val hs] at h
  simp only [pow_one] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero] at h
  exact not_congr h

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUnitChildRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndNatCast_eq_reversedPrefixAmbientChild_sourceDigit_of_affine
    {s N M : ℕ} {rootSide : List ℕ+}
    (hlen : rootSide.length = s)
    (hAff : Tao.taoAffList rootSide.reverse (N : ℚ) = (M : ℚ)) :
    (M : ZMod (3 ^ (1 + s))) =
      ndReversedPrefixAmbientChild s rootSide (N : ZMod (3 ^ 1)) := by
  let R := ZMod (3 ^ (1 + s))
  have hhead :
      Tao.taoSection7OffsetPrefix (1 + s) s rootSide =
        Tao.taoAffineOffsetZModAt (1 + s) rootSide.reverse := by
    rw [Tao.taoAffineOffsetZModAt_reverse_eq_offsetPrefix]
    rw [hlen]
  have hprojection :
      Tao.taoZModThreeProjection (show 1 ≤ 1 + s by omega)
          (N : ZMod (3 ^ (1 + s))) =
        (N : ZMod (3 ^ 1)) := by
    exact Tao.taoZModThreeProjection_natCast
      (show 1 ≤ 1 + s by omega) N
  have hscaled :=
    Tao.taoSection6_three_pow_mul_val_eq_three_pow_mul_of_projection_eq
      1 s (N : ZMod (3 ^ (1 + s))) (N : ZMod (3 ^ 1)) hprojection
  have htail :
      Tao.taoSection6AmbientTailEmbed s 1 (Tao.taoTupleWeight rootSide)
          (N : ZMod (3 ^ 1)) =
        (3 : R) ^ s *
          (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) * (N : R) := by
    unfold Tao.taoSection6AmbientTailEmbed
    rw [← ZMod.inv_coe_unit, Tao.taoCor63TwoPowUnit_coe]
    calc
      (3 : R) ^ s * (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) *
          (((N : ZMod (3 ^ 1)).val : ℕ) : R) =
        (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) *
          ((3 : R) ^ s * (((N : ZMod (3 ^ 1)).val : ℕ) : R)) := by ring
      _ = (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) *
          ((3 : R) ^ s * (N : R)) := by rw [hscaled]
      _ = (3 : R) ^ s *
          (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) * (N : R) := by ring
  have hclear :=
    (Tao.taoAffList_eq_nat_iff_cleared rootSide.reverse N M).mp hAff
  have hcast := congrArg (fun x : ℕ => (x : R)) hclear
  have hcast' :
      (3 : R) ^ s * (N : R) + (Tao.taoOffsetNum rootSide.reverse : R) =
        (2 : R) ^ Tao.taoTupleWeight rootSide * (M : R) := by
    dsimp only [R] at hcast ⊢
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast ⊢
    simpa only [List.length_reverse, hlen, Tao.taoTupleWeight_reverse] using hcast
  have hinv := Tao.taoZModThreePow_inv_two_pow_mul
    (1 + s) (Tao.taoTupleWeight rootSide)
  rw [ndReversedPrefixAmbientChild, hhead, htail]
  unfold Tao.taoAffineOffsetZModAt
  calc
    (M : R) = 1 * (M : R) := by ring
    _ = ((((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) *
          ((2 : R) ^ Tao.taoTupleWeight rootSide)) * (M : R) := by
      rw [hinv]
    _ = (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) *
          (((2 : R) ^ Tao.taoTupleWeight rootSide) * (M : R)) := by ring
    _ = (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) *
          ((3 : R) ^ s * (N : R) + (Tao.taoOffsetNum rootSide.reverse : R)) := by
      rw [hcast']
    _ = (Tao.taoOffsetNum rootSide.reverse : R) *
          (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) +
        (3 : R) ^ s *
          (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) * (N : R) := by ring
    _ = (Tao.taoOffsetNum rootSide.reverse : R) *
          (((2 : R) ^ Tao.taoTupleWeight rootSide.reverse)⁻¹) +
        (3 : R) ^ s *
          (((2 : R) ^ Tao.taoTupleWeight rootSide)⁻¹) * (N : R) := by
      rw [Tao.taoTupleWeight_reverse]

theorem
    ndGeom2PredictableRootSideBoundedOvershootIncidence_root_eq_ambientChild_sourceDigit
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hbaseNine : ∀ i, 9 ≤ base i)
    (hrootLower : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root base shift K) :
    (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) :
        ZMod (3 ^
          (1 + ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z))) =
      ndReversedPrefixAmbientChild
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z :
          ZMod (3 ^ 1)) := by
  apply ndNatCast_eq_reversedPrefixAmbientChild_sourceDigit_of_affine
    (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length z)
  simpa only [
    ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord] using
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
      hrootOdd hbaseNine hrootLower z).2

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideKilledLiftHighExitPhysical
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

noncomputable def ndGeom2PredictableRootSideParentSourcePotential
    {Label : Type*} (Labels : Finset Label)
    (outerWeight : Label → ℝ) (root : Label → ℕ) : ℝ :=
  ∑ i ∈ Labels, (root i : ℝ) * outerWeight i

end

end PositiveDensity

end ND

end Erdos1135
end
