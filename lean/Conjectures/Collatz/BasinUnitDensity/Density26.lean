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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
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
import Conjectures.Collatz.BasinUnitDensity.Density25

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorPhysical
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section



set_option maxRecDepth 4096 in
theorem four_mul_threePow_mul_sixteenPow_oneHundredth_le_fourPow
    {b : ℕ} (hb : 200 ≤ b) :
    4 * 3 ^ b * 16 ^ (b / 100) ≤ 4 ^ b := by
  let c := ndBalancedTotal b
  have hthree : 3 ^ b ≤ 2 ^ c := by
    simpa only [c] using three_pow_le_two_pow_ndBalancedTotal b
  have hc := five_mul_ndBalancedTotal_le_eight_mul_add_five b
  have hdiv := Nat.div_mul_le_self b 100
  have hexp : 2 + c + 4 * (b / 100) ≤ 2 * b := by
    dsimp only [c] at hc ⊢
    omega
  calc
    4 * 3 ^ b * 16 ^ (b / 100) ≤
        4 * 2 ^ c * 16 ^ (b / 100) := by gcongr
    _ = 2 ^ (2 + c + 4 * (b / 100)) := by
      norm_num only [pow_add, pow_mul]
    _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 4 ^ b := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]

abbrev NDGeom2PredictableRootSideUniformFloorIncidence
    (Label : Type*) (root : Label → ℕ) (b K : ℕ) :=
  NDGeom2PredictableRootSideBoundedOvershootIncidence
    Label root (fun _ => b)
      (fun _ => ndGeom2ShiftedWideSymmetricShiftRadius b) K

theorem
    ndGeom2PredictableRootSideUniformFloorIncidence_sixteenPow_actualBase_add_oneHundredth_le_source
    {Label : Type*} {root rootBase : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hrootLower : ∀ i, 16 ^ rootBase i ≤ root i)
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    16 ^
        (rootBase
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) +
          b / 100) ≤
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let q := rootBase i
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let M := root i
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hpacketRootLower : ∀ j, 16 ^ b ≤ root j := by
    intro j
    exact
      (Nat.pow_le_pow_right (by norm_num) (hfloor j)).trans
        (hrootLower j)
  have hshell :=
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
      hrootOdd (fun _ => by omega) hpacketRootLower z
  have hscale :
      4 * 2 ^ r * 3 ^ b * 16 ^ (q + b / 100) ≤
        2 ^ r * 4 ^ b * 16 ^ q := by
    calc
      4 * 2 ^ r * 3 ^ b * 16 ^ (q + b / 100) =
          2 ^ r * 16 ^ q * (4 * 3 ^ b * 16 ^ (b / 100)) := by
        rw [pow_add]
        ring
      _ ≤ 2 ^ r * 16 ^ q * 4 ^ b := by
        gcongr
        exact four_mul_threePow_mul_sixteenPow_oneHundredth_le_fourPow hb
      _ = 2 ^ r * 4 ^ b * 16 ^ q := by ring
  have hnumLower :
      2 ^ r * 4 ^ b * 16 ^ q ≤ 2 ^ r * 4 ^ b * M := by
    gcongr
    exact hrootLower i
  have hcross :
      4 * 2 ^ r * 3 ^ b * 16 ^ (q + b / 100) ≤
        4 * 2 ^ r * 3 ^ b * source :=
    hscale.trans (hnumLower.trans (by
      simpa only [i, q, r, M, source] using hshell.1))
  have hdenPos : 0 < 4 * 2 ^ r * 3 ^ b := by positivity
  have hcancel := Nat.le_of_mul_le_mul_left hcross hdenPos
  simpa only [i, q, source] using hcancel

theorem
    ndGeom2PredictableRootSideUniformFloorIncidence_actualBase_add_oneHundredth_le_sourceBase
    {Label : Type*} {root rootBase : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hrootLower : ∀ i, 16 ^ rootBase i ≤ root i)
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    rootBase (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) +
          b / 100 ≤
      ndA5QOneRootDyadicBase
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  let q := rootBase
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hsource :=
    ndGeom2PredictableRootSideUniformFloorIncidence_sixteenPow_actualBase_add_oneHundredth_le_source
      hrootOdd hb hfloor hrootLower z
  have hpow : 2 ^ (4 * (q + b / 100)) ≤ source := by
    calc
      2 ^ (4 * (q + b / 100)) = 16 ^ (q + b / 100) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, pow_mul]
      _ ≤ source := by simpa only [q, source] using hsource
  have hlog : 4 * (q + b / 100) ≤ Nat.log 2 source :=
    Nat.le_log_of_pow_le (by norm_num) hpow
  unfold ndA5QOneRootDyadicBase
  dsimp only [q, source] at hlog ⊢
  omega

theorem
    ndGeom2PredictableRootSideUniformFloorIncidence_floor_add_oneHundredth_le_sourceBase
    {Label : Type*} {root rootBase : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hrootLower : ∀ i, 16 ^ rootBase i ≤ root i)
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    b + b / 100 ≤
      ndA5QOneRootDyadicBase
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  exact (Nat.add_le_add_right
      (hfloor
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (b / 100)).trans
    (ndGeom2PredictableRootSideUniformFloorIncidence_actualBase_add_oneHundredth_le_sourceBase
      hrootOdd hb hfloor hrootLower z)

set_option maxRecDepth 4096 in
theorem shiftedWideUniformFloorPhysicalEdgeDepth_cast_le_twoHundredFifty_mul_logGap
    {b q depth root source : ℕ}
    (hb : 200 ≤ b)
    (hdepthCap : depth ≤ 2 * b + 1)
    (hrootPos : 0 < root)
    (hrootUpper : root < 16 ^ (q + 1))
    (hsourceLower : 16 ^ (q + b / 100) ≤ source) :
    (depth : ℝ) ≤
      250 * (Real.log (source : ℝ) - Real.log (root : ℝ)) := by
  let inc := b / 100
  have hinc : 2 ≤ inc := by
    dsimp only [inc]
    omega
  have harithNat : 3 * depth ≤ 2000 * (inc - 1) := by omega
  have harithReal :
      (3 : ℝ) * (depth : ℝ) ≤ 2000 * ((inc : ℝ) - 1) := by
    have hcast :
        ((3 * depth : ℕ) : ℝ) ≤ ((2000 * (inc - 1) : ℕ) : ℝ) := by
      exact_mod_cast harithNat
    norm_num only [Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ inc)] at hcast
    exact hcast
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    nlinarith [Real.log_two_gt_d9]
  have hlogSixteen : (8 / 3 : ℝ) < Real.log 16 := by
    calc
      (8 / 3 : ℝ) = 4 * (2 / 3 : ℝ) := by ring
      _ < 4 * Real.log 2 :=
        mul_lt_mul_of_pos_left hlogTwo (by norm_num)
      _ = Real.log 16 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        norm_num
  have hincSubNonneg : (0 : ℝ) ≤ (inc : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ inc by omega))
  have hdepthScale :
      (depth : ℝ) ≤ 250 * ((inc : ℝ) - 1) * Real.log 16 := by
    calc
      (depth : ℝ) ≤ 250 * ((inc : ℝ) - 1) * (8 / 3 : ℝ) := by
        nlinarith
      _ ≤ 250 * ((inc : ℝ) - 1) * Real.log 16 := by
        exact mul_le_mul_of_nonneg_left hlogSixteen.le
          (mul_nonneg (by norm_num) hincSubNonneg)
  have hsourcePos : 0 < source :=
    lt_of_lt_of_le (by positivity) hsourceLower
  have hrootLog :
      Real.log (root : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * Real.log 16 := by
    have hmono :
        Real.log (root : ℝ) ≤
          Real.log (((16 ^ (q + 1) : ℕ) : ℝ)) :=
      Real.strictMonoOn_log.monotoneOn
        (by
          change (0 : ℝ) < (root : ℝ)
          exact_mod_cast hrootPos)
        (by
          change (0 : ℝ) < ((16 ^ (q + 1) : ℕ) : ℝ)
          positivity)
        (by exact_mod_cast hrootUpper.le)
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hmono
    rw [Real.log_pow] at hmono
    exact hmono
  have hsourceLog :
      ((q + inc : ℕ) : ℝ) * Real.log 16 ≤ Real.log (source : ℝ) := by
    have hmono :
        Real.log (((16 ^ (q + inc) : ℕ) : ℝ)) ≤
          Real.log (source : ℝ) :=
      Real.strictMonoOn_log.monotoneOn
        (by
          change (0 : ℝ) < ((16 ^ (q + inc) : ℕ) : ℝ)
          positivity)
        (by
          change (0 : ℝ) < (source : ℝ)
          exact_mod_cast hsourcePos)
        (by
          dsimp only [inc]
          exact_mod_cast hsourceLower)
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hmono
    rw [Real.log_pow] at hmono
    exact hmono
  have hgap :
      ((inc : ℝ) - 1) * Real.log 16 ≤
        Real.log (source : ℝ) - Real.log (root : ℝ) := by
    norm_num only [Nat.cast_add, Nat.cast_one] at hrootLog hsourceLog
    nlinarith
  calc
    (depth : ℝ) ≤ 250 * ((inc : ℝ) - 1) * Real.log 16 := hdepthScale
    _ = 250 * (((inc : ℝ) - 1) * Real.log 16) := by ring
    _ ≤ 250 * (Real.log (source : ℝ) - Real.log (root : ℝ)) :=
      mul_le_mul_of_nonneg_left hgap (by norm_num)

theorem
    ndGeom2PredictableRootSideUniformFloorIncidenceDepth_cast_le_twoHundredFifty_mul_log_source_sub_log_root
    {Label : Type*} {root rootBase : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hrootLower : ∀ i, 16 ^ rootBase i ≤ root i)
    (hrootUpper : ∀ i, root i < 16 ^ (rootBase i + 1))
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z : ℝ) ≤
      250 *
        (Real.log
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) -
          Real.log
            (root
              (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) :
              ℝ)) := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let q := rootBase i
  let depth := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hdepthCap : depth ≤ 2 * b + 1 := by
    simpa only [depth, i] using
      ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
        (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z)
  have hrootPos : 0 < root i :=
    lt_of_lt_of_le (by positivity) (hrootLower i)
  have hsourceLower : 16 ^ (q + b / 100) ≤ source := by
    simpa only [i, q, source] using
      (ndGeom2PredictableRootSideUniformFloorIncidence_sixteenPow_actualBase_add_oneHundredth_le_source
        hrootOdd hb hfloor hrootLower z)
  simpa only [depth, source, i, q] using
    (shiftedWideUniformFloorPhysicalEdgeDepth_cast_le_twoHundredFifty_mul_logGap
      hb hdepthCap hrootPos (hrootUpper i) hsourceLower)

set_option maxRecDepth 4096 in
private theorem uniformFloorPhysicalEdgeSource_mem_same_target
    {root source depth : ℕ} {C : ℝ}
    (hC : 250 ≤ C)
    (hrootTarget : root ∈ oddSyracuseLogTimeOneSet C)
    (hsourceOdd : Odd source)
    (hrootSource : root ≤ source)
    (hdepth :
      (depth : ℝ) ≤
        250 * (Real.log (source : ℝ) - Real.log (root : ℝ)))
    (hiterate : (Tao.syracuse^[depth]) source = root) :
    source ∈ oddSyracuseLogTimeOneSet C := by
  have hsourcePos : 0 < source := Odd.pos hsourceOdd
  rcases hrootTarget with ⟨hrootPos, _hrootOdd, m, hmClock, hmOne⟩
  have hlogRootSource :
      Real.log (root : ℝ) ≤ Real.log (source : ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by
        change (0 : ℝ) < (root : ℝ)
        exact_mod_cast hrootPos)
      (by
        change (0 : ℝ) < (source : ℝ)
        exact_mod_cast hsourcePos)
      (by exact_mod_cast hrootSource)
  have hCSub : 0 ≤ C - 250 := sub_nonneg.mpr hC
  refine ⟨hsourcePos, hsourceOdd, depth + m, ?_, ?_⟩
  · rw [Nat.cast_add]
    calc
      (depth : ℝ) + (m : ℝ) ≤
          250 * (Real.log (source : ℝ) - Real.log (root : ℝ)) +
            C * Real.log (root : ℝ) := add_le_add hdepth hmClock
      _ = 250 * Real.log (source : ℝ) +
          (C - 250) * Real.log (root : ℝ) := by ring
      _ ≤ 250 * Real.log (source : ℝ) +
          (C - 250) * Real.log (source : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogRootSource hCSub
        linarith
      _ = C * Real.log (source : ℝ) := by ring
  · rw [Nat.add_comm, Function.iterate_add_apply, hiterate, hmOne]

theorem
    ndGeom2PredictableRootSideUniformFloorIncidenceSource_mem_same_oddSyracuseLogTimeOneSet
    {Label : Type*} {root rootBase : Label → ℕ} {b K : ℕ} {C : ℝ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hrootLower : ∀ i, 16 ^ rootBase i ≤ root i)
    (hrootUpper : ∀ i, root i < 16 ^ (rootBase i + 1))
    (hC : 250 ≤ C)
    (hrootTarget : ∀ i, root i ∈ oddSyracuseLogTimeOneSet C)
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈
      oddSyracuseLogTimeOneSet C := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let q := rootBase i
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hinc : 2 ≤ b / 100 := by omega
  have hsourceLower : 16 ^ (q + b / 100) ≤ source := by
    simpa only [i, q, source] using
      (ndGeom2PredictableRootSideUniformFloorIncidence_sixteenPow_actualBase_add_oneHundredth_le_source
        hrootOdd hb hfloor hrootLower z)
  have hrootSource : root i ≤ source := by
    calc
      root i ≤ 16 ^ (q + 1) := by
        simpa only [q] using (hrootUpper i).le
      _ ≤ 16 ^ (q + b / 100) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ source := hsourceLower
  have hdepth :=
    ndGeom2PredictableRootSideUniformFloorIncidenceDepth_cast_le_twoHundredFifty_mul_log_source_sub_log_root
      hrootOdd hb hfloor hrootLower hrootUpper z
  have hpacketRootLower : ∀ j, 16 ^ b ≤ root j := by
    intro j
    exact
      (Nat.pow_le_pow_right (by norm_num) (hfloor j)).trans
        (hrootLower j)
  have hsourceOdd : Odd source := by
    simpa only [source] using
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
        hrootOdd (fun _ => by omega) hpacketRootLower z
  have hiterate :
      (Tao.syracuse^[ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z])
          source = root i := by
    simpa only [source, i] using
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate
        hrootOdd (fun _ => by omega) hpacketRootLower z)
  exact uniformFloorPhysicalEdgeSource_mem_same_target
    hC (hrootTarget i) hsourceOdd hrootSource
    (by simpa only [source, i] using hdepth) hiterate

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorUnitChildState
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

universe u

noncomputable def
    ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset
    (b a s K : ℕ) (u : ZMod (3 ^ 1))
    (x : ZMod (3 ^ (1 + s))) : Finset (List ℕ+) := by
  classical
  exact
    (Tao.shortValuationLists s
      (ndGeom2ShiftedWideSymmetricBoundedOvershootWordCutoff b a s K)).filter
        fun rootSide =>
          ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
              b a s K rootSide ∧
            ndReversedPrefixAmbientChild s rootSide u = x

theorem
    mem_ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset_iff
    {b a s K : ℕ} {u : ZMod (3 ^ 1)} {x : ZMod (3 ^ (1 + s))}
    {rootSide : List ℕ+} :
    rootSide ∈
        ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset
          b a s K u x ↔
      rootSide.length = s ∧
        ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
            b a s K rootSide ∧
          ndReversedPrefixAmbientChild s rootSide u = x := by
  classical
  constructor
  · intro hword
    rcases Finset.mem_filter.mp hword with ⟨hshort, hevent, hchild⟩
    rcases Tao.mem_shortValuationLists_iff.mp hshort with ⟨v, rfl⟩
    exact ⟨Tao.BoundedValuationTuple.toList_length v, hevent, hchild⟩
  · rintro ⟨hlen, hevent, hchild⟩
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
    refine ⟨?_, hevent, hchild⟩
    rw [Tao.mem_shortValuationLists_iff]
    exact ⟨v, (Tao.BoundedValuationTuple.toList_ofList
      rootSide hlen hweight).symm⟩

abbrev NDGeom2RootSideUnitDigit :=
  {u : ZMod (3 ^ 1) // IsUnit u}

abbrev NDGeom2ShiftedWideSymmetricRootSideUnitChildWord
    (root b a K : ℕ)
    (s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b)
    (u : NDGeom2RootSideUnitDigit) :=
  {rootSide : List ℕ+ // rootSide ∈
    ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset
      b a s.1 K u.1 (root : ZMod (3 ^ (1 + s.1)))}

noncomputable instance instFintypeShiftedWideSymmetricRootSideUnitChildWord
    (root b a K : ℕ)
    (s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b)
    (u : NDGeom2RootSideUnitDigit) :
    Fintype
      (NDGeom2ShiftedWideSymmetricRootSideUnitChildWord root b a K s u) :=
  Fintype.ofFinset
    (ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset
      b a s.1 K u.1 (root : ZMod (3 ^ (1 + s.1))))
    (by intro rootSide; rfl)

abbrev NDGeom2PredictableRootSideUnitChildIncidence
    {Label : Type*} (Labels : Finset Label) (root : Label → ℕ)
    (b a K : ℕ) :=
  Σ i : {i : Label // i ∈ Labels},
    Σ s : NDGeom2ShiftedWideSymmetricBoundedOvershootDepth b,
      Σ u : NDGeom2RootSideUnitDigit,
        NDGeom2ShiftedWideSymmetricRootSideUnitChildWord
          (root i.1) b a K s u

def ndGeom2PredictableRootSideUnitChildIncidenceLabel
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : Label :=
  z.1.1

def ndGeom2PredictableRootSideUnitChildIncidenceDepth
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : ℕ :=
  z.2.1.1

def ndGeom2PredictableRootSideUnitChildIncidenceDigit
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : ZMod (3 ^ 1) :=
  z.2.2.1.1

def ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : List ℕ+ :=
  z.2.2.2.1

noncomputable def ndGeom2PredictableRootSideUnitChildIncidenceAtom
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : ℝ :=
  (3 : ℝ) ^ ndGeom2PredictableRootSideUnitChildIncidenceDepth z *
    ((Tao.geom2PNatListPMF
      (ndGeom2PredictableRootSideUnitChildIncidenceDepth z))
      (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z)).toReal

noncomputable def ndGeom2PredictableRootSideUnitChildIncidenceWeight
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ} (outerWeight : Label → ℝ)
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : ℝ :=
  outerWeight (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) *
    ndGeom2PredictableRootSideUnitChildIncidenceAtom z

noncomputable def ndGeom2PredictableRootSideUnitChildIncidenceMass
    {Label : Type*} (Labels : Finset Label)
    (outerWeight : Label → ℝ) (root : Label → ℕ)
    (b a K : ℕ) : ℝ :=
  ∑ z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K,
    ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z

theorem ndGeom2PredictableRootSideUnitChildIncidenceAtom_nonneg
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    0 ≤ ndGeom2PredictableRootSideUnitChildIncidenceAtom z := by
  unfold ndGeom2PredictableRootSideUnitChildIncidenceAtom
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

theorem ndGeom2PredictableRootSideUnitChildIncidenceWeight_nonneg
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ} (outerWeight : Label → ℝ)
    (hweight : ∀ i ∈ Labels, 0 ≤ outerWeight i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    0 ≤ ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z := by
  unfold ndGeom2PredictableRootSideUnitChildIncidenceWeight
  exact mul_nonneg (hweight z.1.1 z.1.2)
    (ndGeom2PredictableRootSideUnitChildIncidenceAtom_nonneg z)

def ndGeom2PredictableRootSideUnitChildIncidence.toPhysical
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) (fun _ => a) K := by
  let i := ndGeom2PredictableRootSideUnitChildIncidenceLabel z
  let s := z.2.1
  let u := z.2.2.1
  let rootSide := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z
  have hunit :=
    (mem_ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset_iff).1
      z.2.2.2.2
  have hprojection :=
    ndReversedPrefixAmbientChild_projection s.1 rootSide u.1
  have hchild :
      ndReversedPrefixAmbientChild s.1 rootSide u.1 =
        (root i : ZMod (3 ^ (1 + s.1))) := by
    simpa only [i, s, u, rootSide] using! hunit.2.2
  have hoffset :
      Tao.taoSection7OffsetZMod s.1 rootSide =
        (root i : ZMod (3 ^ s.1)) := by
    calc
      Tao.taoSection7OffsetZMod s.1 rootSide =
          Tao.taoZModThreeProjection (show s.1 ≤ 1 + s.1 by omega)
            (ndReversedPrefixAmbientChild s.1 rootSide u.1) :=
        hprojection.symm
      _ = Tao.taoZModThreeProjection (show s.1 ≤ 1 + s.1 by omega)
            (root i : ZMod (3 ^ (1 + s.1))) := by rw [hchild]
      _ = (root i : ZMod (3 ^ s.1)) :=
        Tao.taoZModThreeProjection_natCast
          (show s.1 ≤ 1 + s.1 by omega) (root i)
  refine ⟨i, s, ⟨rootSide, ?_⟩⟩
  exact
    (mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff).2
      ⟨hunit.1, hunit.2.1, hoffset⟩

@[simp] theorem ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_label
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z) =
      ndGeom2PredictableRootSideUnitChildIncidenceLabel z := by
  rfl

@[simp] theorem ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_depth
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z) =
      ndGeom2PredictableRootSideUnitChildIncidenceDepth z := by
  rfl

@[simp] theorem ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_word
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z) =
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z := by
  rfl

theorem ndGeom2PredictableRootSideUnitChildIncidence_sourceDigit_eq
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z) :
        ZMod (3 ^ 1)) =
      ndGeom2PredictableRootSideUnitChildIncidenceDigit z := by
  let physical := ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z
  let s := ndGeom2PredictableRootSideUnitChildIncidenceDepth z
  let rootSide := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z
  let u := z.2.2.1
  have hword :=
    (mem_ndGeom2ShiftedWideSymmetricRootSideUnitChildWordFinset_iff).1
      z.2.2.2.2
  have hrootActual :
      (root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) :
          ZMod (3 ^ (1 + s))) =
        ndReversedPrefixAmbientChild s rootSide u.1 := by
    simpa only [s, rootSide, u] using! hword.2.2.symm
  have hsource :
      (root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) :
          ZMod (3 ^ (1 + s))) =
        ndReversedPrefixAmbientChild s rootSide
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource physical :
            ZMod (3 ^ 1)) := by
    simpa only [physical, s, rootSide] using!
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_root_eq_ambientChild_sourceDigit
        hrootOdd (fun _ => hb) hrootLower physical)
  apply ndReversedPrefixAmbientChild_injective s rootSide
  exact hsource.symm.trans hrootActual

def ndGeom2PredictableRootSideUnitChildIncidenceSource
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) : ℕ :=
  ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
    (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)

theorem ndGeom2PredictableRootSideUnitChildIncidenceSource_odd
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    Odd (ndGeom2PredictableRootSideUnitChildIncidenceSource z) := by
  unfold ndGeom2PredictableRootSideUnitChildIncidenceSource
  exact
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
      hrootOdd (fun _ => hb) hrootLower
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)

noncomputable def
    NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorAllLabels
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState) : Finset S.Label :=
  @Finset.univ S.Label S.labelFintype

def NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextRoot
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState) {b K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      S.rootSideUniformFloorAllLabels S.root b
        (ndGeom2ShiftedWideSymmetricShiftRadius b) K) : ℕ :=
  ndGeom2PredictableRootSideUnitChildIncidenceSource z

def NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextBase
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState) {b K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      S.rootSideUniformFloorAllLabels S.root b
        (ndGeom2ShiftedWideSymmetricShiftRadius b) K) : ℕ :=
  ndA5QOneRootDyadicBase (S.rootSideUniformFloorUnitNextRoot z)

noncomputable def
    NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextWeight
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState) {b K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      S.rootSideUniformFloorAllLabels S.root b
        (ndGeom2ShiftedWideSymmetricShiftRadius b) K) : ℝ :=
  ndGeom2PredictableRootSideUnitChildIncidenceWeight S.outerWeight z

noncomputable def
    NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNext
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState)
    (b K : ℕ) (hb : 200 ≤ b) (hfloor : ∀ i, b ≤ S.base i) :
    NDGeom2ShiftedWideSymmetricRegenerativeState := by
  letI := S.labelFintype
  have hpacketRootLower : ∀ i, 16 ^ b ≤ S.root i := by
    intro i
    exact
      (Nat.pow_le_pow_right (by norm_num) (hfloor i)).trans
        (S.rootLower i)
  exact {
    Label := NDGeom2PredictableRootSideUnitChildIncidence
      S.rootSideUniformFloorAllLabels S.root b
        (ndGeom2ShiftedWideSymmetricShiftRadius b) K
    labelFintype := inferInstance
    root := S.rootSideUniformFloorUnitNextRoot
    base := S.rootSideUniformFloorUnitNextBase
    outerWeight := S.rootSideUniformFloorUnitNextWeight
    weight_nonneg := fun z => by
      unfold
        NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextWeight
      exact ndGeom2PredictableRootSideUnitChildIncidenceWeight_nonneg
        S.outerWeight (fun i _hi => S.weight_nonneg i) z
    root_odd := fun z => by
      unfold
        NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextRoot
      exact ndGeom2PredictableRootSideUnitChildIncidenceSource_odd
        S.root_odd (by omega) hpacketRootLower z
    base_eq := fun _z => rfl
    base_twoHundred := fun z => by
      have hgrowth :=
        ndGeom2PredictableRootSideUniformFloorIncidence_floor_add_oneHundredth_le_sourceBase
          S.root_odd hb hfloor S.rootLower
            (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)
      change 200 ≤ ndA5QOneRootDyadicBase
        (ndGeom2PredictableRootSideUnitChildIncidenceSource z)
      simpa only [ndGeom2PredictableRootSideUnitChildIncidenceSource]
        using hb.trans (show b ≤
          ndA5QOneRootDyadicBase
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
              (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z)) by
                omega) }

theorem
    NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNext_floor_add_oneHundredth_le_base
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState)
    (b K : ℕ) (hb : 200 ≤ b) (hfloor : ∀ i, b ≤ S.base i)
    (z : (S.rootSideUniformFloorUnitNext b K hb hfloor).Label) :
    b + b / 100 ≤
      (S.rootSideUniformFloorUnitNext b K hb hfloor).base z := by
  change NDGeom2PredictableRootSideUnitChildIncidence
    S.rootSideUniformFloorAllLabels S.root b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) K at z
  change b + b / 100 ≤
    ndA5QOneRootDyadicBase
      (ndGeom2PredictableRootSideUnitChildIncidenceSource z)
  simpa only [ndGeom2PredictableRootSideUnitChildIncidenceSource] using
    (ndGeom2PredictableRootSideUniformFloorIncidence_floor_add_oneHundredth_le_sourceBase
      S.root_odd hb hfloor S.rootLower
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z))

theorem
    NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNext_root_mem_same_target
    (S : NDGeom2ShiftedWideSymmetricRegenerativeState)
    (b K : ℕ) (hb : 200 ≤ b) (hfloor : ∀ i, b ≤ S.base i)
    {C : ℝ} (hC : 250 ≤ C)
    (hrootTarget : ∀ i, S.root i ∈ oddSyracuseLogTimeOneSet C) :
    ∀ z : (S.rootSideUniformFloorUnitNext b K hb hfloor).Label,
      (S.rootSideUniformFloorUnitNext b K hb hfloor).root z ∈
        oddSyracuseLogTimeOneSet C := by
  intro z
  change NDGeom2PredictableRootSideUnitChildIncidence
    S.rootSideUniformFloorAllLabels S.root b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) K at z
  change ndGeom2PredictableRootSideUnitChildIncidenceSource z ∈
    oddSyracuseLogTimeOneSet C
  unfold ndGeom2PredictableRootSideUnitChildIncidenceSource
  exact
    (ndGeom2PredictableRootSideUniformFloorIncidenceSource_mem_same_oddSyracuseLogTimeOneSet
      S.root_odd hb hfloor S.rootLower S.rootSideRootUpper hC hrootTarget
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z))

structure NDGeom2ShiftedWideSymmetricRootSideUniformFloorState where
  state : NDGeom2ShiftedWideSymmetricRegenerativeState
  floor : ℕ
  floor_twoHundred : 200 ≤ floor
  floor_le_base : ∀ i, floor ≤ state.base i

noncomputable def
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.denominator
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) : ℝ :=
  U.state.denominator

noncomputable def
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.parentSourcePotential
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) : ℝ :=
  ndGeom2PredictableRootSideParentSourcePotential
    U.state.rootSideUniformFloorAllLabels U.state.outerWeight U.state.root

noncomputable def
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.next
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (K : ℕ) :
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState :=
  { state := U.state.rootSideUniformFloorUnitNext
      U.floor K U.floor_twoHundred U.floor_le_base
    floor := U.floor + U.floor / 100
    floor_twoHundred := by
      have hfloor := U.floor_twoHundred
      omega
    floor_le_base := fun z =>
      U.state.rootSideUniformFloorUnitNext_floor_add_oneHundredth_le_base
        U.floor K U.floor_twoHundred U.floor_le_base z }

theorem
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.twoHundredOne_mul_floor_le_twoHundred_mul_next_floor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (K : ℕ) :
    201 * U.floor ≤ 200 * (U.next K).floor := by
  simp only [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.next]
  have hfloor := U.floor_twoHundred
  have hdiv := Nat.div_add_mod U.floor 100
  omega

noncomputable def
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.iterate
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : ℕ →
      NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
  | 0 => U
  | n + 1 => (U.iterate cap n).next (cap n)

theorem
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.iterate_twoHundredOne_mul_floor_le_twoHundred_mul_next_floor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    201 * (U.iterate cap n).floor ≤
      200 * (U.iterate cap (n + 1)).floor := by
  simpa only [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.iterate]
    using
      (U.iterate cap n).twoHundredOne_mul_floor_le_twoHundred_mul_next_floor
        (cap n)

theorem
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.iterate_root_mem_same_target
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) {C : ℝ} (hC : 250 ≤ C)
    (hrootTarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet C) :
    ∀ n, ∀ z : (U.iterate cap n).state.Label,
      (U.iterate cap n).state.root z ∈ oddSyracuseLogTimeOneSet C := by
  intro n
  induction n with
  | zero =>
      simpa only [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.iterate]
        using hrootTarget
  | succ n ih =>
      simpa only [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.iterate]
        using!
          (U.iterate cap n).state.rootSideUniformFloorUnitNext_root_mem_same_target
            (U.iterate cap n).floor (cap n)
            (U.iterate cap n).floor_twoHundred
            (U.iterate cap n).floor_le_base hC ih

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorUnitChildTerminalPrefixCode
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem ndGeom2PredictableRootSideUnitChildIncidence_ext
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    {z w : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K}
    (hlabel :
      ndGeom2PredictableRootSideUnitChildIncidenceLabel z =
        ndGeom2PredictableRootSideUnitChildIncidenceLabel w)
    (hdepth :
      ndGeom2PredictableRootSideUnitChildIncidenceDepth z =
        ndGeom2PredictableRootSideUnitChildIncidenceDepth w)
    (hdigit :
      ndGeom2PredictableRootSideUnitChildIncidenceDigit z =
        ndGeom2PredictableRootSideUnitChildIncidenceDigit w)
    (hword :
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z =
        ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord w) :
    z = w := by
  rcases z with ⟨i, s, u, zword⟩
  rcases w with ⟨j, t, v, wword⟩
  change i.1 = j.1 at hlabel
  have hij : i = j := Subtype.ext hlabel
  subst j
  change s.1 = t.1 at hdepth
  have hst : s = t := Subtype.ext hdepth
  subst t
  change u.1 = v.1 at hdigit
  have huv : u = v := Subtype.ext hdigit
  subst v
  change zword.1 = wword.1 at hword
  have hzw : zword = wword := Subtype.ext hword
  subst wword
  rfl

theorem ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_injective
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i) :
    Function.Injective
      (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical
        (Labels := Labels) (root := root) (b := b) (a := a) (K := K)) := by
  intro z w hphysical
  have hlabel :
      ndGeom2PredictableRootSideUnitChildIncidenceLabel z =
        ndGeom2PredictableRootSideUnitChildIncidenceLabel w := by
    simpa only [ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_label]
      using congrArg ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel hphysical
  have hdepth :
      ndGeom2PredictableRootSideUnitChildIncidenceDepth z =
        ndGeom2PredictableRootSideUnitChildIncidenceDepth w := by
    simpa only [ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_depth]
      using congrArg ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth hphysical
  have hsource :
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
          (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z) =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
          (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical w) :=
    congrArg ndGeom2PredictableRootSideBoundedOvershootIncidenceSource hphysical
  have hdigit :
      ndGeom2PredictableRootSideUnitChildIncidenceDigit z =
        ndGeom2PredictableRootSideUnitChildIncidenceDigit w := by
    calc
      ndGeom2PredictableRootSideUnitChildIncidenceDigit z =
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
            (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z) :
              ZMod (3 ^ 1)) :=
        (ndGeom2PredictableRootSideUnitChildIncidence_sourceDigit_eq
          hrootOdd hb hrootLower z).symm
      _ =
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
            (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical w) :
              ZMod (3 ^ 1)) := by rw [hsource]
      _ = ndGeom2PredictableRootSideUnitChildIncidenceDigit w :=
        ndGeom2PredictableRootSideUnitChildIncidence_sourceDigit_eq
          hrootOdd hb hrootLower w
  have hword :
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z =
        ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord w := by
    simpa only [ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_word]
      using congrArg
        ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord hphysical
  exact ndGeom2PredictableRootSideUnitChildIncidence_ext
    hlabel hdepth hdigit hword

theorem
    ndGeom2PredictableRootSideUnitChildIncidence_eq_of_label_eq_of_commonPrefix
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    {z w : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K}
    (hlabel :
      ndGeom2PredictableRootSideUnitChildIncidenceLabel z =
        ndGeom2PredictableRootSideUnitChildIncidenceLabel w)
    {fullRootSide : List ℕ+}
    (hzPrefix :
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z =
        fullRootSide.take
          (ndGeom2PredictableRootSideUnitChildIncidenceDepth z))
    (hwPrefix :
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord w =
        fullRootSide.take
          (ndGeom2PredictableRootSideUnitChildIncidenceDepth w)) :
    z = w := by
  apply ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_injective
    hrootOdd hb hrootLower
  apply
    ndGeom2PredictableRootSideBoundedOvershootIncidence_eq_of_label_eq_of_commonPrefix
  · simpa only [ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_label]
      using hlabel
  · simpa only [
      ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_word,
      ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_depth] using hzPrefix
  · simpa only [
      ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_word,
      ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_depth] using hwPrefix

theorem
    ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ}
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).length =
      ndGeom2PredictableRootSideUnitChildIncidenceDepth z := by
  simpa only [
    ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_word,
    ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_depth] using
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z))

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorTerminalHighExitAggregation
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndGeom2PredictableRootSideUnitChildIncidence_source_mul_weight_le_parent
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b a K : ℕ} (outerWeight : Label → ℝ)
    (hweight : ∀ i ∈ Labels, 0 ≤ outerWeight i)
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence
      Labels root b a K) :
    (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ℝ) *
        ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z ≤
      (root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) : ℝ) *
        outerWeight (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) := by
  let physical :=
    ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z
  let i := ndGeom2PredictableRootSideUnitChildIncidenceLabel z
  have hwi : 0 ≤ outerWeight i := hweight z.1.1 z.1.2
  have hedge :=
    ndGeom2PredictableRootSideBoundedOvershootIncidence_source_mul_atom_le_root
      hrootOdd (fun _ => hb) hrootLower physical
  change
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource physical : ℝ) *
        (outerWeight i *
          ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom physical) ≤
      (root i : ℝ) * outerWeight i
  calc
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource physical : ℝ) *
          (outerWeight i *
            ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom physical) =
        outerWeight i *
          ((ndGeom2PredictableRootSideBoundedOvershootIncidenceSource physical : ℝ) *
            ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom physical) := by
      ring
    _ ≤ outerWeight i * (root i : ℝ) :=
      mul_le_mul_of_nonneg_left hedge hwi
    _ = (root i : ℝ) * outerWeight i := by ring

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorTerminalSourceTariff
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem
    ndGeom2PredictableRootSideUniformFloorIncidence_fourPow_mul_root_le_four_mul_threePow_mul_source
    {Label : Type*} {root : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    4 ^ b *
          root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) ≤
      4 * 3 ^ b *
        ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z := by
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  have hshell :=
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
      hrootOdd (fun _ => hb) hrootLower z
  have hscaled :
      2 ^ r *
            (4 ^ b *
              root
                (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) ≤
        2 ^ r *
          (4 * 3 ^ b *
            ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
    simpa only [r, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      hshell.1
  exact Nat.le_of_mul_le_mul_left hscaled (by positivity : 0 < 2 ^ r)

theorem
    ndGeom2PredictableRootSideUniformFloorIncidence_threePow_mul_source_le_twoPow_capSucc_mul_fourPow_mul_root
    {Label : Type*} {root : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUniformFloorIncidence Label root b K) :
    3 ^ b * ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ≤
      2 ^ (K + 1) * 4 ^ b *
        root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) := by
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  have hshell :=
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
      hrootOdd (fun _ => hb) hrootLower z
  have hscaled :
      2 ^ r *
          (3 ^ b *
            ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) ≤
        2 ^ r *
          (2 ^ (K + 1) * 4 ^ b *
            root
              (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)) := by
    simpa only [r, pow_add, pow_one, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hshell.2
  exact Nat.le_of_mul_le_mul_left hscaled (by positivity : 0 < 2 ^ r)

theorem
    ndGeom2PredictableRootSideUnitChildIncidence_fourPow_mul_parent_le_four_mul_threePow_mul_source
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) K) :
    4 ^ b * root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) ≤
      4 * 3 ^ b * ndGeom2PredictableRootSideUnitChildIncidenceSource z := by
  simpa only [ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_label,
    ndGeom2PredictableRootSideUnitChildIncidenceSource] using
      (ndGeom2PredictableRootSideUniformFloorIncidence_fourPow_mul_root_le_four_mul_threePow_mul_source
        hrootOdd hb hrootLower
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z))

theorem
    ndGeom2PredictableRootSideUnitChildIncidence_threePow_mul_source_le_twoPow_capSucc_mul_fourPow_mul_parent
    {Label : Type*} {Labels : Finset Label} {root : Label → ℕ}
    {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i))
    (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b
      (ndGeom2ShiftedWideSymmetricShiftRadius b) K) :
    3 ^ b * ndGeom2PredictableRootSideUnitChildIncidenceSource z ≤
      2 ^ (K + 1) * 4 ^ b *
        root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) := by
  simpa only [ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_label,
    ndGeom2PredictableRootSideUnitChildIncidenceSource] using
      (ndGeom2PredictableRootSideUniformFloorIncidence_threePow_mul_source_le_twoPow_capSucc_mul_fourPow_mul_root
        hrootOdd hb hrootLower
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z))

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorGeometricIntervalStoppingGeometry
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem ndGeom2ShiftedWideSymmetric_geometricIntervalOverlap_exponent
    {b K : ℕ} (hb : 600 ≤ b) (hK : K ≤ b / 200) :
    K + 1 + 2 * (b + b / 100) <
      ndGeom2ShiftedWideSymmetricShiftRadius b +
        ndGeom2ShiftedWideSymmetricShiftRadius (b + b / 100) +
          (19 * (b + b / 100)) / 12 := by
  apply ndGeom2ShiftedWideSymmetric_intervalOverlap_exponent
    hb (by omega) hK
  omega

theorem
    ndGeom2ShiftedWideSymmetric_geometricIntervalMin_lt_intervalMax_of_shellUpper
    {b K M N : ℕ} (hb : 600 ≤ b) (hK : K ≤ b / 200)
    (hM : 0 < M)
    (hsourceUpper :
      3 ^ b * N ≤ 2 ^ (K + 1) * 4 ^ b * M) :
    ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (b + b / 100) N <
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax b M := by
  let b' := b + b / 100
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let r' := ndGeom2ShiftedWideSymmetricShiftRadius b'
  let L' := (19 * b') / 12
  have hexponent : K + 1 + 2 * b' < r + r' + L' := by
    simpa only [b', r, r', L'] using
      ndGeom2ShiftedWideSymmetric_geometricIntervalOverlap_exponent hb hK
  have hbalancedLower' : 2 ^ L' ≤ 3 ^ b' := by
    simpa only [L'] using
      two_pow_nineteen_mul_div_twelve_le_three_pow b'
  have hscaleExponent :
      2 ^ (K + 1) * 4 ^ b' <
        2 ^ (r + r') * 3 ^ b' := by
    calc
      2 ^ (K + 1) * 4 ^ b' = 2 ^ (K + 1 + 2 * b') := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      _ < 2 ^ (r + r' + L') :=
        Nat.pow_lt_pow_right (by norm_num) hexponent
      _ = 2 ^ (r + r') * 2 ^ L' := by rw [pow_add]
      _ ≤ 2 ^ (r + r') * 3 ^ b' :=
        Nat.mul_le_mul_left (2 ^ (r + r')) hbalancedLower'
  have hcross :
      3 ^ b * (4 ^ b' * N) <
        2 ^ (r + r') * 3 ^ b' * (4 ^ b * M) := by
    calc
      3 ^ b * (4 ^ b' * N) = 4 ^ b' * (3 ^ b * N) := by ring
      _ ≤ 4 ^ b' * (2 ^ (K + 1) * 4 ^ b * M) :=
        Nat.mul_le_mul_left (4 ^ b') hsourceUpper
      _ = (2 ^ (K + 1) * 4 ^ b') * (4 ^ b * M) := by ring
      _ < (2 ^ (r + r') * 3 ^ b') * (4 ^ b * M) := by
        exact (Nat.mul_lt_mul_right (by
          exact mul_pos (pow_pos (by norm_num) _) hM)).2 hscaleExponent
  have hcrossReal :
      ((4 ^ b' * N : ℕ) : ℝ) *
          ((4 * 2 ^ r * 3 ^ b : ℕ) : ℝ) <
        ((2 ^ (2 * r) * 4 ^ b * M : ℕ) : ℝ) *
          ((4 * 2 ^ r' * 3 ^ b' : ℕ) : ℝ) := by
    exact_mod_cast (show
      (4 ^ b' * N) * (4 * 2 ^ r * 3 ^ b) <
        (2 ^ (2 * r) * 4 ^ b * M) * (4 * 2 ^ r' * 3 ^ b') by
      calc
        (4 ^ b' * N) * (4 * 2 ^ r * 3 ^ b) =
            4 * 2 ^ r * (3 ^ b * (4 ^ b' * N)) := by ring
        _ < 4 * 2 ^ r *
            (2 ^ (r + r') * 3 ^ b' * (4 ^ b * M)) := by
          exact (Nat.mul_lt_mul_left (by positivity : 0 < 4 * 2 ^ r)).2
            hcross
        _ = (2 ^ (2 * r) * 4 ^ b * M) *
            (4 * 2 ^ r' * 3 ^ b') := by
          norm_num only [pow_add]
          ring)
  unfold ndGeom2ShiftedWideSymmetricPhysicalIntervalMin
    ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
    ndGeom2ShiftedWideSymmetricPhysicalLowerScale
  norm_num only [pow_zero, one_mul]
  change
    ((4 ^ b' * N : ℕ) : ℝ) /
          ((4 * 2 ^ r' * 3 ^ b' : ℕ) : ℝ) <
      ((2 ^ (2 * r) * 4 ^ b * M : ℕ) : ℝ) /
        ((4 * 2 ^ r * 3 ^ b : ℕ) : ℝ)
  exact (div_lt_div_iff₀
    (by positivity : (0 : ℝ) < ((4 * 2 ^ r' * 3 ^ b' : ℕ) : ℝ))
    (by positivity : (0 : ℝ) < ((4 * 2 ^ r * 3 ^ b : ℕ) : ℝ))).2
      hcrossReal

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorIntervalStoppedFlux
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

noncomputable def
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.slowIntervalBelowCutoff
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (X : ℝ) :
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState :=
  { state :=
      { Label := U.state.Label
        labelFintype := U.state.labelFintype
        root := U.state.root
        base := U.state.base
        outerWeight := fun i =>
          if ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
              U.floor (U.state.root i) < X then
            U.state.outerWeight i
          else 0
        weight_nonneg := fun i => by
          split_ifs
          · exact U.state.weight_nonneg i
          · exact le_rfl
        root_odd := U.state.root_odd
        base_eq := U.state.base_eq
        base_twoHundred := U.state.base_twoHundred }
    floor := U.floor
    floor_twoHundred := U.floor_twoHundred
    floor_le_base := U.floor_le_base }

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideUniformFloorGeometricIntervalStoppedFlux
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def geometricIntervalStoppedIterate
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (X : ℝ) : ℕ →
      NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
  | 0 => U.slowIntervalBelowCutoff X
  | n + 1 => ((U.geometricIntervalStoppedIterate cap X n).next
      (cap n)).slowIntervalBelowCutoff X

theorem geometricIntervalStoppedIterate_floor_succ
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (X : ℝ) (n : ℕ) :
    (U.geometricIntervalStoppedIterate cap X (n + 1)).floor =
      (U.geometricIntervalStoppedIterate cap X n).floor +
        (U.geometricIntervalStoppedIterate cap X n).floor / 100 := rfl

theorem geometricIntervalStoppedIterate_floor_eq_iterate
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (X : ℝ) (n : ℕ) :
    (U.geometricIntervalStoppedIterate cap X n).floor =
      (U.iterate cap n).floor := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (U.geometricIntervalStoppedIterate cap X n).floor +
          (U.geometricIntervalStoppedIterate cap X n).floor / 100 = _
      rw [ih]
      rfl

theorem floor_add_two_mul_le_geometricIntervalStoppedIterate_floor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (X : ℝ) (n : ℕ) :
    U.floor + 2 * n ≤ (U.geometricIntervalStoppedIterate cap X n).floor := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      rw [U.geometricIntervalStoppedIterate_floor_succ]
      have hb := (U.geometricIntervalStoppedIterate cap X n).floor_twoHundred
      omega

theorem geometricIntervalStoppedIterate_floor_growth
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (X : ℝ) (n : ℕ) :
    201 * (U.geometricIntervalStoppedIterate cap X n).floor ≤
      200 * (U.geometricIntervalStoppedIterate cap X (n + 1)).floor :=
  (U.geometricIntervalStoppedIterate cap X n).twoHundredOne_mul_floor_le_twoHundred_mul_next_floor
    (cap n)

theorem geometricIntervalStoppedIterate_real_floor_lower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (X : ℝ) (n : ℕ) :
    (U.floor : ℝ) * (201 / 200 : ℝ) ^ n ≤
      ((U.geometricIntervalStoppedIterate cap X n).floor : ℝ) := by
  induction n with
  | zero => simp [geometricIntervalStoppedIterate, slowIntervalBelowCutoff]
  | succ n ih =>
      have hg : 201 * ((U.geometricIntervalStoppedIterate cap X n).floor : ℝ) ≤
          200 * ((U.geometricIntervalStoppedIterate cap X (n + 1)).floor : ℝ) := by
        exact_mod_cast U.geometricIntervalStoppedIterate_floor_growth cap X n
      rw [pow_succ]
      nlinarith

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideGeometricSynchronizedIntervals
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section



namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

set_option maxHeartbeats 400000 in
def rootSpan (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (e : ℕ) : Prop :=
  ∀ i j : U.state.Label, U.state.root i ≤ 2 ^ e * U.state.root j

set_option maxHeartbeats 400000 in
private theorem next_source_upper
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (K : ℕ) (z : (U.next K).state.Label) :
    3 ^ U.floor * (U.next K).state.root z ≤
      2 ^ (K + 1) * 4 ^ U.floor *
        U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) := by
  have hlower : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans
      (U.state.rootLower i)
  exact ndGeom2PredictableRootSideUnitChildIncidence_threePow_mul_source_le_twoPow_capSucc_mul_fourPow_mul_parent
    U.state.root_odd (by have h := U.floor_twoHundred; omega) hlower z

set_option maxHeartbeats 400000 in
private theorem next_source_lower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (K : ℕ) (z : (U.next K).state.Label) :
    4 ^ U.floor *
        U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) ≤
      4 * 3 ^ U.floor * (U.next K).state.root z := by
  have hlower : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans
      (U.state.rootLower i)
  exact ndGeom2PredictableRootSideUnitChildIncidence_fourPow_mul_parent_le_four_mul_threePow_mul_source
    U.state.root_odd (by have h := U.floor_twoHundred; omega) hlower z

set_option maxHeartbeats 400000 in
theorem next_rootSpan
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e : ℕ} (he : U.rootSpan e) (K : ℕ) :
    (U.next K).rootSpan (e + K + 3) := by
  intro z z'
  have h := calc
    3 ^ U.floor * (U.next K).state.root z ≤
        2 ^ (K + 1) * 4 ^ U.floor *
          U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) :=
      U.next_source_upper K z
    _ ≤ 2 ^ (K + 1) * 4 ^ U.floor *
          (2 ^ e * U.state.root
            (ndGeom2PredictableRootSideUnitChildIncidenceLabel z')) :=
      Nat.mul_le_mul_left _ (he _ _)
    _ = 2 ^ (K + 1 + e) * (4 ^ U.floor * U.state.root
          (ndGeom2PredictableRootSideUnitChildIncidenceLabel z')) := by
      rw [pow_add]; ring
    _ ≤ 2 ^ (K + 1 + e) * (4 * 3 ^ U.floor * (U.next K).state.root z') :=
      Nat.mul_le_mul_left _ (U.next_source_lower K z')
    _ = 3 ^ U.floor * (2 ^ (e + K + 3) * (U.next K).state.root z') := by
      have hexp : e + K + 3 = (K + 1 + e) + 2 := by omega
      rw [hexp, pow_add]
      ring
  exact Nat.le_of_mul_le_mul_left h (by positivity)

set_option maxHeartbeats 400000 in
def rootSpanBudget (e : ℕ) (cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  e + ∑ j ∈ Finset.range n, (cap j + 3)

set_option maxHeartbeats 400000 in
theorem iterate_rootSpan
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e : ℕ} (he : U.rootSpan e) (cap : ℕ → ℕ) (n : ℕ) :
    (U.iterate cap n).rootSpan (rootSpanBudget e cap n) := by
  induction n with
  | zero => simpa [iterate, rootSpanBudget] using he
  | succ n ih =>
      simpa [iterate, rootSpanBudget, Finset.sum_range_succ, Nat.add_assoc]
        using (U.iterate cap n).next_rootSpan ih (cap n)

set_option maxHeartbeats 400000 in
theorem rootSpanBudget_le_quadratic
    (e L : ℕ) (cap : ℕ → ℕ) (hc : ∀ n, cap n ≤ L * (n + 1)) (n : ℕ) :
    rootSpanBudget e cap n ≤ (e + L + 3) * (n + 1) ^ 2 := by
  induction n with
  | zero => simp [rootSpanBudget]; omega
  | succ n ih =>
      have hc' := hc n
      have hn : 0 ≤ n := Nat.zero_le n
      simp only [rootSpanBudget, Finset.sum_range_succ] at ih ⊢
      nlinarith

set_option maxHeartbeats 400000 in
private theorem cubic_growth_step (n : ℕ) :
    200 * (n + 1001) ^ 3 ≤ 201 * (n + 1000) ^ 3 := by
  nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]

set_option maxHeartbeats 400000 in
theorem iterate_floor_cubic_lower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    U.floor * (n + 1000) ^ 3 ≤ 1000000000 * (U.iterate cap n).floor := by
  induction n with
  | zero => simp [iterate]; omega
  | succ n ih =>
      have hg := U.iterate_twoHundredOne_mul_floor_le_twoHundred_mul_next_floor cap n
      have hc := Nat.mul_le_mul_left U.floor (cubic_growth_step n)
      have hi := Nat.mul_le_mul_left 201 ih
      have ht := Nat.mul_le_mul_left 1000000000 hg
      nlinarith

set_option maxHeartbeats 400000 in
theorem rootSpanBudget_add_cap_le_floor_div_twoHundred
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (e L : ℕ) (cap : ℕ → ℕ) (hc : ∀ n, cap n ≤ L * (n + 1))
    (n : ℕ) (hn : 1000000000 * (e + L + 3) ≤ n) :
    rootSpanBudget e cap n + cap n ≤ (U.iterate cap n).floor / 200 := by
  let B := e + L + 3
  let t := n + 1000
  have hbudget : rootSpanBudget e cap n + cap n ≤ B * t ^ 2 := by
    have h := rootSpanBudget_le_quadratic e L cap hc (n + 1)
    have hmono : (n + 1 + 1) ^ 2 ≤ t ^ 2 :=
      Nat.pow_le_pow_left (by dsimp [t]; omega) 2
    have h' := h.trans (Nat.mul_le_mul_left (e + L + 3) hmono)
    simp only [rootSpanBudget, Finset.sum_range_succ] at h' ⊢
    dsimp only [B] at h' ⊢
    omega
  have hb := U.floor_twoHundred
  have hg := U.iterate_floor_cubic_lower cap n
  have hl : 200 * t ^ 3 ≤ 1000000000 * (U.iterate cap n).floor :=
    (Nat.mul_le_mul_right (t ^ 3) hb).trans hg
  have ht : 1000000000 * B ≤ t := by dsimp [B, t]; omega
  have hp := Nat.mul_le_mul_right (200 * t ^ 2) ht
  have hscale : 1000000000 * (200 * (B * t ^ 2)) ≤
      200 * t ^ 3 := by
    calc
      _ = (1000000000 * B) * (200 * t ^ 2) := by ring
      _ ≤ t * (200 * t ^ 2) := hp
      _ = _ := by ring
  have hsmall : 200 * (B * t ^ 2) ≤ (U.iterate cap n).floor :=
    Nat.le_of_mul_le_mul_left (hscale.trans hl) (by norm_num)
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 200)).2 (by
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_left 200 hbudget).trans hsmall)

set_option maxHeartbeats 400000 in
theorem next_intervalMin_lt_every_parentIntervalMax
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e K : ℕ} (he : U.rootSpan e)
    (hb : 600 ≤ U.floor) (hbudget : e + K ≤ U.floor / 200)
    (z : (U.next K).state.Label) (i : U.state.Label) :
    ndGeom2ShiftedWideSymmetricPhysicalIntervalMin
        (U.next K).floor ((U.next K).state.root z) <
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i) := by
  have hu := U.next_source_upper K z
  have hs := he (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) i
  have hsource : 3 ^ U.floor * (U.next K).state.root z ≤
      2 ^ ((e + K) + 1) * 4 ^ U.floor * U.state.root i := by
    calc
      _ ≤ 2 ^ (K + 1) * 4 ^ U.floor *
          (2 ^ e * U.state.root i) :=
        hu.trans (Nat.mul_le_mul_left _ hs)
      _ = _ := by
        rw [show e + K + 1 = K + 1 + e by omega, pow_add]
        ring
  exact ndGeom2ShiftedWideSymmetric_geometricIntervalMin_lt_intervalMax_of_shellUpper
    hb hbudget (Odd.pos (U.state.root_odd i)) hsource

set_option maxHeartbeats 400000 in
private theorem floor_add_two_mul_le_iterate_floor
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    U.floor + 2 * n ≤ (U.iterate cap n).floor := by
  simpa only [U.geometricIntervalStoppedIterate_floor_eq_iterate cap 0 n] using
    U.floor_add_two_mul_le_geometricIntervalStoppedIterate_floor cap 0 n

set_option maxHeartbeats 400000 in
theorem iterate_eventual_all_parent_overlap
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e L : ℕ} (he : U.rootSpan e) (cap : ℕ → ℕ)
    (hc : ∀ n, cap n ≤ L * (n + 1))
    (n : ℕ) (hn : 1000000000 * (e + L + 3) ≤ n)
    (z : (U.iterate cap (n + 1)).state.Label)
    (i : (U.iterate cap n).state.Label) :
    ndGeom2ShiftedWideSymmetricPhysicalIntervalMin
        (U.iterate cap (n + 1)).floor
        ((U.iterate cap (n + 1)).state.root z) <
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
        (U.iterate cap n).floor ((U.iterate cap n).state.root i) := by
  have hf := U.floor_add_two_mul_le_iterate_floor cap n
  have hb := U.floor_twoHundred
  exact (U.iterate cap n).next_intervalMin_lt_every_parentIntervalMax
    (U.iterate_rootSpan he cap n) (by omega)
    (U.rootSpanBudget_add_cap_le_floor_div_twoHundred e L cap hc n hn) z i

set_option maxHeartbeats 400000 in
private theorem exists_generation_all_intervalMax_ge
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (N : ℕ) (X : ℝ) :
    ∃ t, ∀ i : (U.iterate cap (N + t)).state.Label,
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
        (U.iterate cap (N + t)).floor
        ((U.iterate cap (N + t)).state.root i) := by
  obtain ⟨t, ht⟩ := exists_nat_gt X
  refine ⟨t, fun i => ?_⟩
  let V := U.iterate cap (N + t)
  have hf : t ≤ V.floor := by
    have h := U.floor_add_two_mul_le_iterate_floor cap (N + t)
    dsimp only [V]
    omega
  have hr : 16 ^ V.floor ≤ V.state.root i :=
    (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base i)).trans
      (V.state.rootLower i)
  have hp : t ≤ 2 ^ V.floor :=
    hf.trans (show V.floor < 2 ^ V.floor from Nat.lt_two_pow_self).le
  have hpReal : (t : ℝ) ≤ ((2 ^ V.floor : ℕ) : ℝ) := by exact_mod_cast hp
  exact ht.le.trans (hpReal.trans
    (twoPow_base_le_ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
      (by have h := V.floor_twoHundred; omega) hr))

set_option maxHeartbeats 400000 in
theorem exists_unstopped_generation_all_intervals_contain
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e L : ℕ} (he : U.rootSpan e) (cap : ℕ → ℕ)
    (hc : ∀ n, cap n ≤ L * (n + 1))
    (N : ℕ) (hN : 1000000000 * (e + L + 3) ≤ N) (X : ℝ)
    (hstart : ∀ i : (U.iterate cap N).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
        (U.iterate cap N).floor ((U.iterate cap N).state.root i) < X) :
    ∃ n, N ≤ n ∧ ∀ i : (U.iterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin
          (U.iterate cap n).floor ((U.iterate cap n).state.root i) < X ∧
        X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
          (U.iterate cap n).floor ((U.iterate cap n).state.root i) := by
  classical
  let P := fun t => ∀ i : (U.iterate cap (N + t)).state.Label,
    X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
      (U.iterate cap (N + t)).floor ((U.iterate cap (N + t)).state.root i)
  have hex : ∃ t, P t := U.exists_generation_all_intervalMax_ge cap N X
  generalize htdef : Nat.find hex = t
  have ht : P t := htdef ▸ Nat.find_spec hex
  cases t with
  | zero =>
      refine ⟨N, le_rfl, fun i => ?_⟩
      have ht' : ∀ i : (U.iterate cap N).state.Label,
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
            (U.iterate cap N).floor ((U.iterate cap N).state.root i) := by
        simpa only [P, Nat.add_zero] using ht
      exact False.elim (not_lt_of_ge (ht' i) (hstart i))
  | succ k =>
      have hnot : ¬ P k := Nat.find_min hex (by omega)
      dsimp only [P] at hnot
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      refine ⟨N + k + 1, by omega, fun i => ?_⟩
      have ht' : ∀ i : (U.iterate cap (N + k + 1)).state.Label,
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
            (U.iterate cap (N + k + 1)).floor
            ((U.iterate cap (N + k + 1)).state.root i) := by
        simpa only [P, Nat.succ_eq_add_one, Nat.add_assoc] using! ht
      exact ⟨(U.iterate_eventual_all_parent_overlap he cap hc
        (N + k) (by omega) i j).trans hj, ht' i⟩

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end
