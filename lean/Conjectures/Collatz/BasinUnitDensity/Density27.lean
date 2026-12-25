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
import Mathlib.Dynamics.PeriodicPts.Defs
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
import Conjectures.Collatz.BasinUnitDensity.Density26

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideCommonFloorFullTerminalPhysical
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

private theorem fullTerminal_power_room {b : ℕ} (hb : 200 ≤ b) :
    4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b *
      16 ^ (b / 100) ≤ 4 ^ b := by
  have h :=
    four_mul_twoPowShiftRadius_mul_threePow_mul_sixteenPow_base_add_oneHundredth_le_sixtyFourPow hb
  have h' : 16 ^ b *
      (4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b * 16 ^ (b / 100)) ≤
      16 ^ b * 4 ^ b := by
    calc
      _ = 4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b *
          16 ^ (b + b / 100) := by rw [pow_add]; ring
      _ ≤ 64 ^ b := h
      _ = _ := by rw [← mul_pow]; norm_num
  exact Nat.le_of_mul_le_mul_left h' (by positivity)

theorem ndGeom2RootSideCommonFloorShifted_sourceLower
    {Label : Type*} {root rootBase shift : Label → ℕ} {b K : ℕ}
    (hodd : ∀ i, Odd (root i)) (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hlower : ∀ i, 16 ^ rootBase i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K) :
    16 ^ (rootBase (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) + b / 100) ≤
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let q := rootBase i
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  have hpacket : ∀ j, 16 ^ b ≤ root j := fun j =>
    (Nat.pow_le_pow_right (by norm_num) (hfloor j)).trans (hlower j)
  have hshell := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
    hodd (fun _ => by omega) hpacket z
  have hscale : 4 * 2 ^ r * 3 ^ b * 16 ^ (q + b / 100) ≤ 4 ^ b * 16 ^ q := by
    calc
      _ = 16 ^ q * (4 * 2 ^ r * 3 ^ b * 16 ^ (b / 100)) := by
        rw [pow_add]; ring
      _ ≤ 16 ^ q * 4 ^ b := Nat.mul_le_mul_left _ (fullTerminal_power_room hb)
      _ = _ := by ring
  have hnum : 4 ^ b * 16 ^ q ≤ 2 ^ shift i * 4 ^ b * root i := by
    calc
      _ ≤ 4 ^ b * root i := Nat.mul_le_mul_left _ (hlower i)
      _ ≤ 2 ^ shift i * (4 ^ b * root i) := by
        simpa using Nat.mul_le_mul_right (4 ^ b * root i) (Nat.one_le_two_pow (n := shift i))
      _ = _ := by ring
  have hcross : 4 * 2 ^ r * 3 ^ b * 16 ^ (q + b / 100) ≤
      4 * 2 ^ r * 3 ^ b * source := hscale.trans (hnum.trans hshell.1)
  exact Nat.le_of_mul_le_mul_left hcross (by positivity)

theorem ndGeom2RootSideCommonFloorShifted_depth_le_logGap
    {Label : Type*} {root rootBase shift : Label → ℕ} {b K : ℕ}
    (hodd : ∀ i, Odd (root i)) (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hlower : ∀ i, 16 ^ rootBase i ≤ root i)
    (hupper : ∀ i, root i < 16 ^ (rootBase i + 1))
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z : ℝ) ≤
      250 * (Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) -
        Real.log (root (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) : ℝ)) := by
  exact shiftedWideUniformFloorPhysicalEdgeDepth_cast_le_twoHundredFifty_mul_logGap
    hb
    (ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z))
    (Odd.pos (hodd _)) (hupper _)
    (ndGeom2RootSideCommonFloorShifted_sourceLower hodd hb hfloor hlower z)

theorem ndGeom2RootSideCommonFloorShifted_source_mem_same_target
    {Label : Type*} {root rootBase shift : Label → ℕ} {b K : ℕ} {C : ℝ}
    (hodd : ∀ i, Odd (root i)) (hb : 200 ≤ b)
    (hfloor : ∀ i, b ≤ rootBase i)
    (hlower : ∀ i, 16 ^ rootBase i ≤ root i)
    (hupper : ∀ i, root i < 16 ^ (rootBase i + 1))
    (hC : 250 ≤ C) (htarget : ∀ i, root i ∈ oddSyracuseLogTimeOneSet C)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈
      oddSyracuseLogTimeOneSet C := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let depth := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
  have hpacket : ∀ j, 16 ^ b ≤ root j := fun j =>
    (Nat.pow_le_pow_right (by norm_num) (hfloor j)).trans (hlower j)
  have hsourceOdd : Odd source :=
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
      hodd (fun _ => by omega) hpacket z
  have hrootSource : root i ≤ source :=
    (hupper i).le.trans ((Nat.pow_le_pow_right (by norm_num)
      (show rootBase i + 1 ≤ rootBase i + b / 100 by omega)).trans
      (ndGeom2RootSideCommonFloorShifted_sourceLower hodd hb hfloor hlower z))
  have hlog : Real.log (root i : ℝ) ≤ Real.log (source : ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by change (0 : ℝ) < root i; exact_mod_cast Odd.pos (hodd i))
      (by change (0 : ℝ) < source; exact_mod_cast Odd.pos hsourceOdd)
      (by exact_mod_cast hrootSource)
  have hdepth := ndGeom2RootSideCommonFloorShifted_depth_le_logGap
    hodd hb hfloor hlower hupper z
  rcases htarget i with ⟨_, _, m, hmclock, hmone⟩
  refine ⟨Odd.pos hsourceOdd, hsourceOdd, depth + m, ?_, ?_⟩
  · have hpay := mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hlog)
    change (depth + m : ℕ) ≤ C * Real.log (source : ℝ)
    rw [Nat.cast_add]
    change (depth : ℝ) ≤ 250 * (Real.log (source : ℝ) - Real.log (root i : ℝ)) at hdepth
    nlinarith only [hdepth, hmclock, hpay]
  · rw [Nat.add_comm, Function.iterate_add_apply]
    have hit : (Tao.syracuse^[depth]) source = root i :=
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_iterate
        hodd (fun _ => by omega) hpacket z
    rw [hit, hmone]

theorem ndGeom2RootSideCommonFloor_capOne_source_bounds
    {Label : Type*} {root shift : Label → ℕ} {b : ℕ}
    (hodd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hlower : ∀ i, 16 ^ b ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift 1) :
    let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z;
    let ell := ndGeom2ShiftedWideSymmetricPhysicalLowerScale b (shift i) (root i);
    ell ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ≤ 16 * ell := by
  let i := ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z
  let source := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let r := ndGeom2ShiftedWideSymmetricShiftRadius b
  let num := 2 ^ shift i * 4 ^ b * root i
  let den := 4 * 2 ^ r * 3 ^ b
  have hden : (0 : ℝ) < (den : ℕ) := by dsimp [den]; positivity
  have h := ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_shell
    hodd (fun _ => hb) hlower z
  change (num : ℝ) / den ≤ source ∧ (source : ℝ) ≤ 16 * ((num : ℝ) / den)
  constructor
  · apply (div_le_iff₀ hden).2
    exact_mod_cast (show num ≤ source * den by simpa only [num, den, r, source, i,
      Nat.mul_comm] using h.1)
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hden).2
    have hu : source * den ≤ 16 * num := by
      have hu' := Nat.mul_le_mul_left 4 h.2
      dsimp only [den, num, r, source, i] at hu' ⊢
      norm_num only [pow_one] at hu'
      nlinarith only [hu']
    exact_mod_cast hu

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def fullTerminalShift
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i))
    (i : U.state.Label) : ℕ :=
  Classical.choose (exists_ndGeom2ShiftedWideSymmetricPhysicalLowerScale_mem_twoMul
    hX (hi i).1.le (hi i).2)

theorem fullTerminalShift_spec
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i))
    (i : U.state.Label) :
    U.fullTerminalShift X hX hi i ∈ ndGeom2ShiftedWideSymmetricShiftIndices U.floor ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalLowerScale U.floor
        (U.fullTerminalShift X hX hi i) (U.state.root i) ∧
      ndGeom2ShiftedWideSymmetricPhysicalLowerScale U.floor
        (U.fullTerminalShift X hX hi i) (U.state.root i) < 2 * X :=
  Classical.choose_spec (exists_ndGeom2ShiftedWideSymmetricPhysicalLowerScale_mem_twoMul
    hX (hi i).1.le (hi i).2)

abbrev FullTerminalIncidence
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i)) :=
  NDGeom2PredictableRootSideBoundedOvershootIncidence U.state.Label U.state.root
    (fun _ => U.floor) (U.fullTerminalShift X hX hi) 1

theorem fullTerminal_source_mem_target_and_window
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i))
    {C : ℝ} (hC : 250 ≤ C)
    (htarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet C)
    (z : U.FullTerminalIncidence X hX hi) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈ oddSyracuseLogTimeOneSet C ∧
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X := by
  have hpacket : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
  have hs := U.fullTerminalShift_spec X hX hi
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
  have hb := ndGeom2RootSideCommonFloor_capOne_source_bounds U.state.root_odd
    (by have h := U.floor_twoHundred; omega) hpacket z
  refine ⟨ndGeom2RootSideCommonFloorShifted_source_mem_same_target
    U.state.root_odd U.floor_twoHundred U.floor_le_base U.state.rootLower
    U.state.rootSideRootUpper hC htarget z, hs.2.1.trans hb.1, ?_⟩
  nlinarith only [hb.2, hs.2.2]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideGeometricFullTerminalCount
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem iterate_succ_eq_tail
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    U.iterate cap (n + 1) = (U.next (cap 0)).iterate (ndGeom2RootSideCapTail cap) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (U.iterate cap (n + 1)).next (cap (n + 1)) =
        ((U.next (cap 0)).iterate (ndGeom2RootSideCapTail cap) n).next (cap (n + 1))
      exact congrArg (fun V => V.next (cap (n + 1))) ih

def forwardIterate (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : ℕ → NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
  | 0 => U
  | n + 1 => (U.next (cap 0)).forwardIterate (ndGeom2RootSideCapTail cap) n

theorem forwardIterate_eq_iterate
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) : U.forwardIterate cap n = U.iterate cap n := by
  induction n generalizing U cap with
  | zero => rfl
  | succ n ih =>
      simp only [forwardIterate, ih]
      exact (U.iterate_succ_eq_tail cap n).symm

def forwardAncestor (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : (n : ℕ) → (U.forwardIterate cap n).state.Label → U.state.Label
  | 0, i => i
  | n + 1, z => ndGeom2PredictableRootSideUnitChildIncidenceLabel
      ((U.next (cap 0)).forwardAncestor (ndGeom2RootSideCapTail cap) n z)

def forwardFirstIncidence (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap (n + 1)).state.Label) :
    (U.next (cap 0)).state.Label :=
  (U.next (cap 0)).forwardAncestor (ndGeom2RootSideCapTail cap) n z

def forwardWord (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : (n : ℕ) → (U.forwardIterate cap n).state.Label → List ℕ+
  | 0, _ => []
  | n + 1, z =>
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord
        (U.forwardFirstIncidence cap n z) ++
      (U.next (cap 0)).forwardWord (ndGeom2RootSideCapTail cap) n z

private theorem packetRootLower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) :
    ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
  (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)

theorem forwardLabel_tail_eq_of_append
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (z w : (U.forwardIterate cap n).state.Label) (tailZ tailW : List ℕ+)
    (ha : U.forwardAncestor cap n z = U.forwardAncestor cap n w)
    (hw : U.forwardWord cap n z ++ tailZ = U.forwardWord cap n w ++ tailW) :
    z = w ∧ tailZ = tailW := by
  induction n generalizing U cap with
  | zero => exact ⟨ha, by simpa [forwardWord] using hw⟩
  | succ n ih =>
      let iz := U.forwardFirstIncidence cap n z
      let iw := U.forwardFirstIncidence cap n w
      have hpz : ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord iz =
          (U.forwardWord cap (n + 1) z ++ tailZ).take
            (ndGeom2PredictableRootSideUnitChildIncidenceDepth iz) := by
        rw [← ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length iz]
        simp only [forwardWord, List.append_assoc, iz, List.take_left]
      have hpw : ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord iw =
          (U.forwardWord cap (n + 1) z ++ tailZ).take
            (ndGeom2PredictableRootSideUnitChildIncidenceDepth iw) := by
        rw [hw, ← ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length iw]
        simp only [forwardWord, List.append_assoc, iw, List.take_left]
      have hf : iz = iw :=
        ndGeom2PredictableRootSideUnitChildIncidence_eq_of_label_eq_of_commonPrefix
          U.state.root_odd (by have h := U.floor_twoHundred; omega)
          U.packetRootLower ha hpz hpw
      have ht : (U.next (cap 0)).forwardWord (ndGeom2RootSideCapTail cap) n z ++ tailZ =
          (U.next (cap 0)).forwardWord (ndGeom2RootSideCapTail cap) n w ++ tailW := by
        change (_ ++ _) ++ tailZ = (_ ++ _) ++ tailW at hw
        change (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord iz ++ _) ++ tailZ =
          (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord iw ++ _) ++ tailW at hw
        rw [hf] at hw
        exact List.append_cancel_left (by simpa only [List.append_assoc] using hw)
      exact ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) z w hf ht

abbrev FullTerminalAt (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ) :=
  NDGeom2PredictableRootSideBoundedOvershootIncidence
    (U.forwardIterate cap n).state.Label (U.forwardIterate cap n).state.root
    (fun _ => (U.forwardIterate cap n).floor) shift K

def fullTerminalAncestor {U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState}
    {cap : ℕ → ℕ} {n : ℕ} {shift : (U.forwardIterate cap n).state.Label → ℕ} {K : ℕ}
    (z : U.FullTerminalAt cap n shift K) : U.state.Label :=
  U.forwardAncestor cap n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)

def fullTerminalWord {U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState}
    {cap : ℕ → ℕ} {n : ℕ} {shift : (U.forwardIterate cap n).state.Label → ℕ} {K : ℕ}
    (z : U.FullTerminalAt cap n shift K) : List ℕ+ :=
  U.forwardWord cap n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) ++
    ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z

theorem fullTerminal_eq_of_ancestor_word_eq
    {U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState}
    {cap : ℕ → ℕ} {n : ℕ} {shift : (U.forwardIterate cap n).state.Label → ℕ} {K : ℕ}
    {z w : U.FullTerminalAt cap n shift K}
    (ha : fullTerminalAncestor z = fullTerminalAncestor w)
    (hw : fullTerminalWord z = fullTerminalWord w) : z = w := by
  have h := U.forwardLabel_tail_eq_of_append cap n
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel w)
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z)
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord w) ha hw
  apply ndGeom2PredictableRootSideBoundedOvershootIncidence_eq_of_label_eq_of_commonPrefix h.1
    (fullRootSide := ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z)
  · rw [← ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length z, List.take_length]
  · rw [h.2, ← ndGeom2PredictableRootSideBoundedOvershootIncidence_word_length w,
      List.take_length]

def fullTerminalPath (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : (n : ℕ) →
    (shift : (U.forwardIterate cap n).state.Label → ℕ) → (K : ℕ) →
    (z : U.FullTerminalAt cap n shift K) →
    NDGeom2RootSideSyracusePath
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
      (U.state.root (fullTerminalAncestor z))
  | 0, _, _, z => by
      let p := NDGeom2RootSideSyracusePath.nil
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd
          U.state.root_odd (fun _ => by have h := U.floor_twoHundred; omega) U.packetRootLower z)
      exact p.appendRootSideIncidence U.state.root_odd
        (fun _ => by have h := U.floor_twoHundred; omega) U.packetRootLower z
  | n + 1, shift, K, z => by
      let first := U.forwardFirstIncidence cap n
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
      let p := (U.next (cap 0)).fullTerminalPath (ndGeom2RootSideCapTail cap) n shift K z
      exact p.appendRootSideIncidence U.state.root_odd
        (fun _ => by have h := U.floor_twoHundred; omega) U.packetRootLower
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical first)

theorem fullTerminalPath_word_eq_reverse
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    (U.fullTerminalPath cap n shift K z).word = (fullTerminalWord z).reverse := by
  induction n generalizing U cap with
  | zero => rfl
  | succ n ih =>
      change ((U.next (cap 0)).fullTerminalPath (ndGeom2RootSideCapTail cap) n shift K z).word ++
          ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord
            (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical
              (U.forwardFirstIncidence cap n
                (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))) = _
      erw [ih]
      simp only [fullTerminalWord, forwardWord,
        ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord,
        List.reverse_append, List.append_assoc]
      rfl

theorem successfulSeed_hit_time_unique
    {source target : ℕ} {d e m : ℕ} (ht : target ≠ 1)
    (hd : (Tao.syracuse^[d]) source = target)
    (he : (Tao.syracuse^[e]) source = target)
    (hm : (Tao.syracuse^[m]) target = 1) : d = e := by
  suffices h : ∀ d e : ℕ, (Tao.syracuse^[d]) source = target →
      (Tao.syracuse^[e]) source = target → d < e → False by
    exact le_antisymm (le_of_not_gt (h e d he hd)) (le_of_not_gt (h d e hd he))
  intro d e hd he hde
  let k := e - d
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hp : (Tao.syracuse^[k]) target = target := by
    have heq : e = k + d := by dsimp [k]; omega
    rw [heq, Function.iterate_add_apply, hd] at he
    exact he
  have hpk : ∀ q, (Tao.syracuse^[q * k]) target = target := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp, ih]
  have hf : Tao.syracuse 1 = 1 := by
    rw [Tao.syracuse_eq_ordCompl_two]
    simpa using Nat.ordCompl_self_pow (p := 2) (k := 2) Nat.prime_two
  have hmk : m ≤ m * k := by simpa using Nat.mul_le_mul_left m hk
  have hlate : (Tao.syracuse^[m * k]) target = 1 := by
    calc
      _ = (Tao.syracuse^[(m * k - m) + m]) target := by rw [Nat.sub_add_cancel hmk]
      _ = (Tao.syracuse^[m * k - m]) ((Tao.syracuse^[m]) target) := by
        rw [Function.iterate_add_apply]
      _ = 1 := by rw [hm, Function.iterate_fixed hf]
  exact ht ((hpk m).symm.trans hlate)

theorem fullTerminal_eq_of_successfulSeed_ancestor_source_eq
    {U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState}
    {cap : ℕ → ℕ} {n : ℕ} {shift : (U.forwardIterate cap n).state.Label → ℕ} {K : ℕ}
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ m : ℕ, (Tao.syracuse^[m]) (U.state.root i) = 1)
    {z w : U.FullTerminalAt cap n shift K}
    (ha : fullTerminalAncestor z = fullTerminalAncestor w)
    (hs : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z =
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource w) : z = w := by
  let p := U.fullTerminalPath cap n shift K z
  let q := U.fullTerminalPath cap n shift K w
  obtain ⟨m, hm⟩ := hseedHitsOne (fullTerminalAncestor z)
  have hq : (Tao.syracuse^[q.depth])
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) =
      U.state.root (fullTerminalAncestor z) := by rw [hs, ha]; exact q.terminal_eq
  have hd := successfulSeed_hit_time_unique (hseedNeOne _) p.terminal_eq hq hm
  have hw := NDGeom2RootSideSyracusePath.word_eq_of_source_depth_eq p q hs hd
  have hpw := U.fullTerminalPath_word_eq_reverse cap n shift K z
  have hqw := U.fullTerminalPath_word_eq_reverse cap n shift K w
  apply fullTerminal_eq_of_ancestor_word_eq ha
  apply List.reverse_injective
  exact hpw.symm.trans (hw.trans hqw)

theorem fullTerminal_source_mul_weight_le_frozenOwner
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) *
        ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
          (U.forwardIterate cap n).state.outerWeight z ≤
      (U.state.root (fullTerminalAncestor z) : ℝ) *
        U.state.outerWeight (fullTerminalAncestor z) := by
  induction n generalizing U cap with
  | zero =>
      have he := ndGeom2PredictableRootSideBoundedOvershootIncidence_source_mul_atom_le_root
        U.state.root_odd (fun _ => by have h := U.floor_twoHundred; omega) U.packetRootLower z
      have h := mul_le_mul_of_nonneg_left he
        (U.state.weight_nonneg (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      change (_ : ℝ) * (_ * _) ≤ _ * _
      simpa only [fullTerminalAncestor, forwardAncestor, forwardIterate,
        mul_assoc, mul_left_comm, mul_comm] using h
  | succ n ih =>
      have ht := ih (U := U.next (cap 0)) (cap := ndGeom2RootSideCapTail cap) shift z
      let first := U.forwardFirstIncidence cap n
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
      have he := ndGeom2PredictableRootSideUnitChildIncidence_source_mul_weight_le_parent
        U.state.outerWeight (fun i _ => U.state.weight_nonneg i) U.state.root_odd
        (by have h := U.floor_twoHundred; omega) U.packetRootLower first
      exact ht.trans he

def fullTerminalSources (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ) : Finset ℕ := by
  classical
  letI := (U.forwardIterate cap n).state.labelFintype
  exact Finset.univ.image
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
      (Label := (U.forwardIterate cap n).state.Label)
      (root := (U.forwardIterate cap n).state.root)
      (base := fun _ => (U.forwardIterate cap n).floor) (shift := shift) (K := K))

def fullTerminalMass (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ) : ℝ := by
  letI := (U.forwardIterate cap n).state.labelFintype
  exact ndGeom2PredictableRootSideBoundedOvershootIncidenceMass
    (U.forwardIterate cap n).state.outerWeight (U.forwardIterate cap n).state.root
    (fun _ => (U.forwardIterate cap n).floor) shift K

theorem fullTerminal_mass_mul_lower_le_frozenPotential_mul_card
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ m : ℕ, (Tao.syracuse^[m]) (U.state.root i) = 1)
    (X : ℝ)
    (hX : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ)) :
    X * U.fullTerminalMass cap n shift K ≤
      U.parentSourcePotential * (U.fullTerminalSources cap n shift K).card := by
  classical
  let := U.state.labelFintype
  let := (U.forwardIterate cap n).state.labelFintype
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  let P := fun i : U.state.Label => (U.state.root i : ℝ) * U.state.outerWeight i
  let cell := fun z : U.FullTerminalAt cap n shift K =>
    (fullTerminalAncestor z, ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
  let sources := U.fullTerminalSources cap n shift K
  have hinj : Function.Injective cell := by
    intro z w h
    exact fullTerminal_eq_of_successfulSeed_ancestor_source_eq hseedNeOne hseedHitsOne
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hsub : Finset.univ.image cell ⊆ Finset.univ.product sources := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  calc
    X * U.fullTerminalMass cap n shift K = ∑ z, X * W z := by
      change X * (∑ z, W z) = _
      rw [Finset.mul_sum]
    _ ≤ ∑ z : U.FullTerminalAt cap n shift K, P (fullTerminalAncestor z) := by
      apply Finset.sum_le_sum
      intro z _
      have hw := ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg
        (U.forwardIterate cap n).state.outerWeight
        (U.forwardIterate cap n).state.weight_nonneg z
      exact (mul_le_mul_of_nonneg_right (hX z) hw).trans
        (U.fullTerminal_source_mul_weight_le_frozenOwner cap n shift K z)
    _ = ∑ c ∈ Finset.univ.image cell, P c.1 := by
      rw [Finset.sum_image]
      exact fun a _ b _ h => hinj h
    _ ≤ ∑ c ∈ Finset.univ.product sources, P c.1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro c _ _
      exact mul_nonneg (Nat.cast_nonneg _) (U.state.weight_nonneg c.1)
    _ = U.parentSourcePotential * (U.fullTerminalSources cap n shift K).card := by
      calc
        _ = ∑ i : U.state.Label, ∑ _s ∈ sources, P i := Finset.sum_product _ _ _
        _ = _ := ?_
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      unfold parentSourcePotential ndGeom2PredictableRootSideParentSourcePotential
        NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorAllLabels
      dsimp only [P, sources]
      ring

theorem fullTerminal_capOne_public_count
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) {C : ℝ} (hC : 250 ≤ C)
    (htarget : ∀ i, U.state.root i ∈ oddSyracuseLogTimeOneSet C)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin
        (U.forwardIterate cap n).floor ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax
        (U.forwardIterate cap n).floor ((U.forwardIterate cap n).state.root i)) :
    let shift := (U.forwardIterate cap n).fullTerminalShift X hX hi;
    let sources := U.fullTerminalSources cap n shift 1;
    (∀ source ∈ sources, source ∈ oddSyracuseLogTimeOneSet C ∧
      X ≤ (source : ℝ) ∧ (source : ℝ) < 32 * X) ∧
    X * U.fullTerminalMass cap n shift 1 ≤ U.parentSourcePotential * sources.card := by
  let V := U.forwardIterate cap n
  let shift := V.fullTerminalShift X hX hi
  have ht : ∀ i, V.state.root i ∈ oddSyracuseLogTimeOneSet C := by
    dsimp only [V]
    rw [U.forwardIterate_eq_iterate cap n]
    exact U.iterate_root_mem_same_target cap hC htarget n
  have hs (z : U.FullTerminalAt cap n shift 1) :=
    V.fullTerminal_source_mem_target_and_window X hX hi hC ht z
  have hn : ∀ i, U.state.root i ≠ 1 := by
    intro i
    have hl := U.packetRootLower i
    have h16 : 16 ≤ 16 ^ U.floor := by
      have hfloor := U.floor_twoHundred
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 16) (show 1 ≤ U.floor by omega)
    omega
  have hh : ∀ i, ∃ m : ℕ, (Tao.syracuse^[m]) (U.state.root i) = 1 := by
    intro i
    obtain ⟨_, _, m, _, hm⟩ := htarget i
    exact ⟨m, hm⟩
  constructor
  · intro source hsource
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hsource
    exact hs z
  · exact U.fullTerminal_mass_mul_lower_le_frozenPotential_mul_card cap n shift 1
      hn hh X (fun z => (hs z).2.1)

theorem frozenSourcePotential_nonneg
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) :
    0 ≤ U.parentSourcePotential := by
  unfold parentSourcePotential ndGeom2PredictableRootSideParentSourcePotential
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (U.state.weight_nonneg i)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.GeneralTargetSeedNonreturn
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

theorem hit_time_unique_of_no_return {α : Type*} {f : α → α}
    {source target : α} {d e : ℕ}
    (hreturn : ∀ k : ℕ, 0 < k → (f^[k]) target ≠ target)
    (hd : (f^[d]) source = target) (he : (f^[e]) source = target) : d = e := by
  suffices h : ∀ d e : ℕ, (f^[d]) source = target →
      (f^[e]) source = target → d < e → False by
    exact le_antisymm (le_of_not_gt (h e d he hd)) (le_of_not_gt (h d e hd he))
  intro d e hd he hde
  apply hreturn (e - d) (by omega)
  have heq : e = (e - d) + d := by omega
  rw [heq, Function.iterate_add_apply, hd] at he
  exact he

theorem exists_bound_predecessor_no_return (f : ℕ → ℕ) (a : ℕ) :
    ∃ B : ℕ, ∀ r : ℕ, B < r → (∃ m : ℕ, (f^[m]) r = a) →
      ∀ k : ℕ, 0 < k → (f^[k]) r ≠ r := by
  classical
  by_cases hperiodic : ∃ p : ℕ, 0 < p ∧ (f^[p]) a = a
  · obtain ⟨p, hp, hpa⟩ := hperiodic
    let B := (Finset.range p).sup (fun j => (f^[j]) a)
    refine ⟨B, ?_⟩
    intro r hr ⟨m, hm⟩ k hk hkr
    have hkp : Function.IsPeriodicPt f k r := hkr
    have hmp : m ≤ m * k := by
      simpa using Nat.mul_le_mul_left m (show 1 ≤ k by omega)
    have hback : (f^[m * k - m]) a = r := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hmp]
      exact hkp.const_mul m
    have hpp : Function.IsPeriodicPt f p a := hpa
    have hres : (f^[(m * k - m) % p]) a = r :=
      (hpp.iterate_mod_apply _).trans hback
    have hle : (f^[(m * k - m) % p]) a ≤ B :=
      Finset.le_sup (f := fun j => (f^[j]) a)
        (Finset.mem_range.mpr (Nat.mod_lt _ hp))
    rw [hres] at hle
    exact (Nat.not_lt_of_ge hle) hr
  · refine ⟨0, ?_⟩
    intro r _ ⟨m, hm⟩ k hk hkr
    apply hperiodic
    have hkp : Function.IsPeriodicPt f k r := hkr
    have ha := hkp.apply_iterate m
    rw [hm] at ha
    exact ⟨k, hk, ha⟩

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullTerminal_eq_of_nonreturningSeed_ancestor_source_eq
    {U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState}
    {cap : ℕ → ℕ} {n : ℕ} {shift : (U.forwardIterate cap n).state.Label → ℕ} {K : ℕ}
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    {z w : U.FullTerminalAt cap n shift K}
    (ha : fullTerminalAncestor z = fullTerminalAncestor w)
    (hs : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z =
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource w) : z = w := by
  let p := U.fullTerminalPath cap n shift K z
  let q := U.fullTerminalPath cap n shift K w
  have hq : (Tao.syracuse^[q.depth])
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) =
      U.state.root (fullTerminalAncestor z) := by rw [hs, ha]; exact q.terminal_eq
  have hd := hit_time_unique_of_no_return (hseed _) p.terminal_eq hq
  have hw := NDGeom2RootSideSyracusePath.word_eq_of_source_depth_eq p q hs hd
  apply fullTerminal_eq_of_ancestor_word_eq ha
  apply List.reverse_injective
  exact (U.fullTerminalPath_word_eq_reverse cap n shift K z).symm.trans
    (hw.trans (U.fullTerminalPath_word_eq_reverse cap n shift K w))

theorem fullTerminal_reaches_target_of_seed_reaches
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K a : ℕ)
    (hseed : ∀ i, Erdos1135.Reaches (U.state.root i) a)
    (z : U.FullTerminalAt cap n shift K) :
    Erdos1135.Reaches (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) a := by
  let p := U.fullTerminalPath cap n shift K z
  have h := Tao.reaches_syracuse_iterate p.sourceOdd p.depth
  rw [p.terminal_eq] at h
  exact h.trans (hseed _)

theorem fullTerminal_weighted_source_charge_of_nonreturningSeed
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseed : ∀ i k, 0 < k → (Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (X : ℝ) (hX : 0 < X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ))
    (psi : ℕ → ℝ) (hp : ∀ x, 0 ≤ psi x) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) ≤
      (U.parentSourcePotential / X) *
        ∑ x ∈ U.fullTerminalSources cap n shift K, psi x := by
  classical
  let := U.state.labelFintype
  let := (U.forwardIterate cap n).state.labelFintype
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  let P := fun i : U.state.Label => (U.state.root i : ℝ) * U.state.outerWeight i
  let cell := fun z : U.FullTerminalAt cap n shift K =>
    (fullTerminalAncestor z, ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
  let sources := U.fullTerminalSources cap n shift K
  have hinj : Function.Injective cell := fun z w h =>
    fullTerminal_eq_of_nonreturningSeed_ancestor_source_eq hseed
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hsub : Finset.univ.image cell ⊆ Finset.univ.product sources := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hmul : X * (∑ z, W z * psi (cell z).2) ≤
      U.parentSourcePotential * ∑ x ∈ sources, psi x := by
    calc
      _ = ∑ z, (X * W z) * psi (cell z).2 := by rw [Finset.mul_sum]; simp [mul_assoc]
      _ ≤ ∑ z, P (cell z).1 * psi (cell z).2 := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_right _ (hp _)
        exact (mul_le_mul_of_nonneg_right (hsource z)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
            (U.forwardIterate cap n).state.weight_nonneg z)).trans
          (U.fullTerminal_source_mul_weight_le_frozenOwner cap n shift K z)
      _ = ∑ c ∈ Finset.univ.image cell, P c.1 * psi c.2 := by
        rw [Finset.sum_image]; exact fun a _ b _ h => hinj h
      _ ≤ ∑ c ∈ Finset.univ.product sources, P c.1 * psi c.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro c _ _
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (U.state.weight_nonneg c.1)) (hp _)
      _ = _ := by
        calc
          _ = ∑ i : U.state.Label, ∑ x ∈ sources, P i * psi x := Finset.sum_product _ _ _
          _ = _ := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
            unfold parentSourcePotential ndGeom2PredictableRootSideParentSourcePotential
              NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorAllLabels
            rfl
  have hdiv := (le_div_iff₀ hX).2 (by simpa [mul_comm] using hmul)
  simpa [W, cell, sources, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.A5HistoricalAdjacentCylinderPreviousPhysicalLowerShellNoGo
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

def ndA5PreviousPhysicalCollapseSource : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * ndA5PreviousPhysicalCollapseSource m + 1

@[simp] theorem ndA5PreviousPhysicalCollapseSource_succ (m : ℕ) :
    ndA5PreviousPhysicalCollapseSource (m + 1) =
      4 * ndA5PreviousPhysicalCollapseSource m + 1 := rfl

theorem three_mul_ndA5PreviousPhysicalCollapseSource_add_one (m : ℕ) :
    3 * ndA5PreviousPhysicalCollapseSource m + 1 = 4 ^ m := by
  induction m with
  | zero => norm_num [ndA5PreviousPhysicalCollapseSource]
  | succ m ih =>
      rw [ndA5PreviousPhysicalCollapseSource_succ, pow_succ]
      omega

theorem ndA5PreviousPhysicalCollapseSource_odd (m : ℕ) :
    Odd (ndA5PreviousPhysicalCollapseSource (m + 1)) := by
  refine ⟨2 * ndA5PreviousPhysicalCollapseSource m, ?_⟩
  rw [ndA5PreviousPhysicalCollapseSource_succ]
  omega

theorem syracuse_ndA5PreviousPhysicalCollapseSource_succ (m : ℕ) :
    Tao.syracuse (ndA5PreviousPhysicalCollapseSource (m + 1)) = 1 := by
  rw [Tao.syracuse_eq_ordCompl_two]
  rw [three_mul_ndA5PreviousPhysicalCollapseSource_add_one]
  rw [show (4 : ℕ) ^ (m + 1) = 2 ^ (2 * (m + 1)) by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]]
  exact Nat.ordCompl_self_pow Nat.prime_two

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricRootSideGeometricHistogramCapacity
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

private theorem histogramPacketRootLower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) :
    ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
  (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)

def forwardRootPath (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) : (n : ℕ) → (z : (U.forwardIterate cap n).state.Label) →
    NDGeom2RootSideSyracusePath ((U.forwardIterate cap n).state.root z)
      (U.state.root (U.forwardAncestor cap n z))
  | 0, z => NDGeom2RootSideSyracusePath.nil _ (U.state.root_odd z)
  | n + 1, z =>
      ((U.next (cap 0)).forwardRootPath (ndGeom2RootSideCapTail cap) n z).appendRootSideIncidence
        U.state.root_odd (fun _ => by have h := U.floor_twoHundred; omega)
        U.histogramPacketRootLower
        (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical
          (U.forwardFirstIncidence cap n z))

theorem forwardRootPath_word_eq_reverse
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap n).state.Label) :
    (U.forwardRootPath cap n z).word = (U.forwardWord cap n z).reverse := by
  induction n generalizing U cap with
  | zero => rfl
  | succ n ih =>
      change ((U.next (cap 0)).forwardRootPath (ndGeom2RootSideCapTail cap) n z).word ++
          ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord
            (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical
              (U.forwardFirstIncidence cap n z)) = _
      erw [ih]
      simp only [forwardWord, List.reverse_append,
        ndGeom2PredictableRootSideBoundedOvershootIncidenceChronologicalWord]
      rfl

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricReferenceDensityTransport
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def ndSyracuseUnitReferenceDensity (q : ℕ) (x : ZMod (3 ^ q)) : ℝ :=
  (2 / 3 : ℝ) * ndSyracuseUniformDensity q x

theorem ndSyracuseUnitReferenceDensity_nonneg (q : ℕ) (x : ZMod (3 ^ q)) :
    0 ≤ ndSyracuseUnitReferenceDensity q x := by
  unfold ndSyracuseUnitReferenceDensity ndSyracuseUniformDensity Tao.syracPMFMassVector
  positivity

theorem unitReferenceDensity_fullL1_eq_twoThirds_oscillation
    {m q : ℕ} (hmq : m ≤ q) :
    ndTernaryUniformMean q (fun x =>
      |ndSyracuseUnitReferenceDensity q x -
        ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmq x)|) =
      (2 / 3 : ℝ) * Tao.syracFineScaleOscillation m q := by
  rw [Tao.syracFineScaleOscillation_eq_sum_abs_sub_uniformLift hmq]
  have hq : (0 : ℝ) < ((3 ^ q : ℕ) : ℝ) := by positivity
  have hpoint (x : ZMod (3 ^ q)) :
      ndSyracuseUnitReferenceDensity q x -
          ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmq x) =
        ((2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ)) *
          (Tao.syracPMFMassVector q x -
            Tao.taoZModPowUniformLift hmq (Tao.syracPMFMassVector m) x) := by
    unfold ndSyracuseUnitReferenceDensity ndSyracuseUniformDensity
      Tao.taoZModPowUniformLift Tao.zmodPowFiberAverageScale
    field_simp
  unfold ndTernaryUniformMean ndTernaryUniformScale
  simp_rw [hpoint, abs_mul, abs_of_nonneg hq.le]
  norm_num only [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← Finset.mul_sum]
  field_simp

def ndReferencePrefixParent (d t : ℕ) (word : List ℕ+)
    (z : ZMod (3 ^ t)) : ZMod (3 ^ (t + d)) :=
  ndCommonZAmbientTailFiberPoint d t (Tao.taoTupleWeight word)
    (Tao.taoSection7OffsetPrefix (t + d) d word) z

theorem ndReferencePrefixParent_injective (d t : ℕ) (word : List ℕ+) :
    Function.Injective (ndReferencePrefixParent d t word) :=
  ndCommonZAmbientTailFiberPoint_injective d t (Tao.taoTupleWeight word) _

theorem ndReferencePrefixParent_offset_append
    (d t : ℕ) (word tail : List ℕ+) (hlen : word.length = d) :
    Tao.taoSection7OffsetZMod (t + d) (word ++ tail) =
      ndReferencePrefixParent d t word (Tao.taoSection7OffsetZMod t tail) := by
  exact Tao.taoSection6OffsetZMod_append_eq_head_add_ambientTail
    d t (Tao.taoTupleWeight word) word tail hlen rfl

private def referenceFinitePush {α β : Type*} [Fintype α]
    (f : α → β) (g : α → ℝ) (y : β) : ℝ := by
  classical
  exact ∑ z, if f z = y then g z else 0

private theorem referenceFinitePush_apply {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) (g : α → ℝ) (z : α) :
    referenceFinitePush f g (f z) = g z := by
  classical
  simp [referenceFinitePush, hf.eq_iff]

private theorem referenceFinitePush_abs {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) (g : α → ℝ) (y : β) :
    |referenceFinitePush f g y| = referenceFinitePush f (fun z => |g z|) y := by
  classical
  by_cases h : ∃ z, f z = y
  · obtain ⟨z, rfl⟩ := h
    rw [referenceFinitePush_apply f hf, referenceFinitePush_apply f hf]
  · have hn : ∀ z, f z ≠ y := by simpa using h
    simp [referenceFinitePush, hn]

private theorem referenceFinitePush_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (g : α → ℝ) :
    (∑ y, referenceFinitePush f g y) = ∑ z, g z := by
  classical
  unfold referenceFinitePush
  rw [Finset.sum_comm]
  simp

private theorem referenceFinitePush_sub {α β : Type*} [Fintype α]
    (f : α → β) (g h : α → ℝ) (y : β) :
    referenceFinitePush f (fun z => g z - h z) y =
      referenceFinitePush f g y - referenceFinitePush f h y := by
  classical
  unfold referenceFinitePush
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> ring

private theorem referenceFinitePush_mul {α β : Type*} [Fintype α]
    (f : α → β) (g : α → ℝ) (c : ℝ) (y : β) :
    referenceFinitePush f (fun z => c * g z) y =
      c * referenceFinitePush f g y := by
  classical
  unfold referenceFinitePush
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> ring

def ndReferenceWordTransport (d t : ℕ) (word : List ℕ+)
    (g : ZMod (3 ^ t) → ℝ) (y : ZMod (3 ^ (t + d))) : ℝ :=
  (3 : ℝ) ^ d * (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) *
    referenceFinitePush (ndReferencePrefixParent d t word) g y

theorem referenceWordTransport_eq_sum
    (d t : ℕ) (word : List ℕ+) (g : ZMod (3 ^ t) → ℝ)
    (y : ZMod (3 ^ (t + d))) :
    ndReferenceWordTransport d t word g y =
      (3 : ℝ) ^ d * (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) *
        ∑ z, if ndReferencePrefixParent d t word z = y then g z else 0 := by
  classical
  simp only [ndReferenceWordTransport, referenceFinitePush]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> rfl

theorem referenceWordTransport_fullL1_eq
    (d t : ℕ) (word : List ℕ+) (g : ZMod (3 ^ t) → ℝ) :
    ndTernaryUniformMean (t + d) (fun y => |ndReferenceWordTransport d t word g y|) =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) *
        ndTernaryUniformMean t (fun z => |g z|) := by
  unfold ndTernaryUniformMean ndTernaryUniformScale ndReferenceWordTransport
  simp_rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (3 : ℝ) ^ d by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) by positivity),
    referenceFinitePush_abs _ (ndReferencePrefixParent_injective d t word)]
  rw [← Finset.mul_sum, referenceFinitePush_sum]
  push_cast
  rw [pow_add]
  field_simp

theorem referenceWordTransport_sub
    (d t : ℕ) (word : List ℕ+) (g h : ZMod (3 ^ t) → ℝ)
    (y : ZMod (3 ^ (t + d))) :
    ndReferenceWordTransport d t word (fun z => g z - h z) y =
      ndReferenceWordTransport d t word g y - ndReferenceWordTransport d t word h y := by
  unfold ndReferenceWordTransport
  rw [referenceFinitePush_sub, mul_sub]

theorem referencePrefix_gatedOptionPMF_apply
    (d t : ℕ) (word : List ℕ+) (hlen : word.length = d)
    (y : ZMod (3 ^ (t + d))) :
    Tao.taoGatedOptionPMF (Tao.geom2PNatListPMF (t + d))
        (fun full => full.take d = word)
        (Tao.taoSection7OffsetZMod (t + d)) (some y) =
      Tao.geom2PNatListPMF d word *
        ((Tao.syracPMF t).map (ndReferencePrefixParent d t word)) y := by
  classical
  let key : List ℕ+ × List ℕ+ → Option (ZMod (3 ^ (t + d))) :=
    fun pair => if pair.1 = word then
      some (ndReferencePrefixParent d t word (Tao.taoSection7OffsetZMod t pair.2))
    else none
  have hkey (full : List ℕ+) :
      Tao.taoGatedOptionKey (fun full => full.take d = word)
          (Tao.taoSection7OffsetZMod (t + d)) full =
        key (full.take d, full.drop d) := by
    unfold Tao.taoGatedOptionKey
    dsimp only [key]
    split_ifs with h
    · congr 1
      calc
        Tao.taoSection7OffsetZMod (t + d) full =
            Tao.taoSection7OffsetZMod (t + d) (word ++ full.drop d) := by
          rw [← h, List.take_append_drop]
        _ = _ := ndReferencePrefixParent_offset_append d t word _ hlen
    · rfl
  have hmap :
      Tao.taoGatedOptionPMF (Tao.geom2PNatListPMF (t + d))
          (fun full => full.take d = word) (Tao.taoSection7OffsetZMod (t + d)) =
        ((Tao.geom2PNatListPMF d).bind fun head =>
          (Tao.geom2PNatListPMF t).map fun tail => (head, tail)).map key := by
    unfold Tao.taoGatedOptionPMF
    have hk : Tao.taoGatedOptionKey (fun full => full.take d = word)
        (Tao.taoSection7OffsetZMod (t + d)) =
        key ∘ (fun full => (full.take d, full.drop d)) := funext hkey
    rw [hk, ← PMF.map_comp]
    have hs := Tao.geom2PNatListPMF_map_take_drop_eq d t
    rw [Nat.add_comm d t] at hs
    rw [hs]
  rw [hmap, PMF.map_bind, PMF.bind_apply, tsum_eq_single word]
  · congr 1
    rw [PMF.map_comp]
    have hk : key ∘ (fun tail => (word, tail)) =
        (fun z => some (ndReferencePrefixParent d t word z)) ∘
          Tao.taoSection7OffsetZMod t := by
      funext tail
      simp [key]
    rw [hk, ← PMF.map_comp,
      ← Tao.syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
    have hk' : (fun z => some (ndReferencePrefixParent d t word z)) =
        some ∘ ndReferencePrefixParent d t word := rfl
    rw [hk', ← PMF.map_comp, PMF.map_apply]
    simp
  · intro head hne
    rw [PMF.map_comp]
    have hk : key ∘ (fun tail => (head, tail)) = fun _ => none := by
      funext tail
      simp [key, hne]
    rw [hk]
    simp [PMF.map_apply]

theorem referencePrefix_gatedSubmass_eq
    (d t : ℕ) (word : List ℕ+) (hlen : word.length = d)
    (y : ZMod (3 ^ (t + d))) :
    Tao.taoGatedSubmass (Tao.geom2PNatListPMF (t + d))
        (fun full => full.take d = word) (Tao.taoSection7OffsetZMod (t + d)) y =
      (Tao.geom2PNatListPMF d word).toReal *
        referenceFinitePush (ndReferencePrefixParent d t word)
          (Tao.syracPMFMassVector t) y := by
  classical
  unfold Tao.taoGatedSubmass
  rw [referencePrefix_gatedOptionPMF_apply d t word hlen, ENNReal.toReal_mul,
    PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · congr 1
    unfold referenceFinitePush Tao.syracPMFMassVector
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : ndReferencePrefixParent d t word z = y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro z _
    split_ifs
    · exact (Tao.syracPMF t).apply_ne_top z
    · exact ENNReal.zero_ne_top

theorem referencePrefix_atom_eq (word : List ℕ+) :
    (Tao.geom2PNatListPMF word.length word).toReal =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) := by
  rw [Tao.geom2PNatListPMF_apply_length_toReal_eq_weight]
  simp [zpow_neg, zpow_natCast, one_div, inv_pow]

theorem referenceWordTransport_density_eq_prefixDensity
    (d t : ℕ) (word : List ℕ+) (hlen : word.length = d)
    (y : ZMod (3 ^ (t + d))) :
    ndReferenceWordTransport d t word (ndSyracuseUnitReferenceDensity t) y =
      ((2 / 3 : ℝ) * ((3 ^ (t + d) : ℕ) : ℝ)) *
        Tao.taoGatedSubmass (Tao.geom2PNatListPMF (t + d))
          (fun full => full.take d = word) (Tao.taoSection7OffsetZMod (t + d)) y := by
  rw [referencePrefix_gatedSubmass_eq d t word hlen]
  have hp : (Tao.geom2PNatListPMF d word).toReal =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) := by
    simpa only [hlen] using referencePrefix_atom_eq word
  rw [hp]
  unfold ndReferenceWordTransport ndSyracuseUnitReferenceDensity ndSyracuseUniformDensity
  simp_rw [← mul_assoc]
  rw [referenceFinitePush_mul]
  push_cast
  rw [show (3 : ℝ) ^ (t + d) = (3 : ℝ) ^ t * (3 : ℝ) ^ d from pow_add 3 t d]
  ring

private def referenceTransportCast (q d t : ℕ) (hq : t + d = q)
    (word : List ℕ+) (g : ZMod (3 ^ t) → ℝ) : ZMod (3 ^ q) → ℝ :=
  hq ▸ ndReferenceWordTransport d t word g

private theorem referenceTransportCast_fullL1_eq
    (q d t : ℕ) (hq : t + d = q) (word : List ℕ+) (g : ZMod (3 ^ t) → ℝ) :
    ndTernaryUniformMean q (fun y => |referenceTransportCast q d t hq word g y|) =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) *
        ndTernaryUniformMean t (fun z => |g z|) := by
  subst q
  exact referenceWordTransport_fullL1_eq d t word g

private theorem referenceTransportCast_sub
    (q d t : ℕ) (hq : t + d = q) (word : List ℕ+)
    (g h : ZMod (3 ^ t) → ℝ) (y : ZMod (3 ^ q)) :
    referenceTransportCast q d t hq word (fun z => g z - h z) y =
      referenceTransportCast q d t hq word g y - referenceTransportCast q d t hq word h y := by
  subst q
  exact referenceWordTransport_sub d t word g h y

private theorem referenceTransportCast_density_eq
    (q d t : ℕ) (hq : t + d = q) (word : List ℕ+) (hlen : word.length = d)
    (y : ZMod (3 ^ q)) :
    referenceTransportCast q d t hq word (ndSyracuseUnitReferenceDensity t) y =
      ((2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ)) *
        Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
          (fun full => full.take d = word) (Tao.taoSection7OffsetZMod q) y := by
  subst q
  exact referenceWordTransport_density_eq_prefixDensity d t word hlen y

def ndReferencePrefixTransportAt (q : ℕ) (word : List ℕ+)
    (hlen : word.length ≤ q) (g : ZMod (3 ^ (q - word.length)) → ℝ) :
    ZMod (3 ^ q) → ℝ :=
  referenceTransportCast q word.length (q - word.length) (Nat.sub_add_cancel hlen) word g

theorem referencePrefixTransportAt_apply_natCast
    (q : ℕ) (word : List ℕ+) (hlen : word.length ≤ q)
    (g : ZMod (3 ^ (q - word.length)) → ℝ) (M : ℕ) :
    ndReferencePrefixTransportAt q word hlen g (M : ZMod (3 ^ q)) =
      ndReferenceWordTransport word.length (q - word.length) word g
        (M : ZMod (3 ^ ((q - word.length) + word.length))) := by
  have hcast (d t q : ℕ) (hq : t + d = q)
      (w : List ℕ+) (f : ZMod (3 ^ t) → ℝ) :
      referenceTransportCast q d t hq w f (M : ZMod (3 ^ q)) =
        ndReferenceWordTransport d t w f (M : ZMod (3 ^ (t + d))) := by
    subst q
    rfl
  exact hcast _ _ _ _ _ _

theorem referencePrefixTransportAt_fullL1_eq
    (q : ℕ) (word : List ℕ+) (hlen : word.length ≤ q)
    (g : ZMod (3 ^ (q - word.length)) → ℝ) :
    ndTernaryUniformMean q (fun y => |ndReferencePrefixTransportAt q word hlen g y|) =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) *
        ndTernaryUniformMean (q - word.length) (fun z => |g z|) := by
  exact referenceTransportCast_fullL1_eq q word.length (q - word.length)
    (Nat.sub_add_cancel hlen) word g

theorem referencePrefixTransportAt_sub
    (q : ℕ) (word : List ℕ+) (hlen : word.length ≤ q)
    (g h : ZMod (3 ^ (q - word.length)) → ℝ) (y : ZMod (3 ^ q)) :
    ndReferencePrefixTransportAt q word hlen (fun z => g z - h z) y =
      ndReferencePrefixTransportAt q word hlen g y -
        ndReferencePrefixTransportAt q word hlen h y := by
  exact referenceTransportCast_sub q word.length (q - word.length)
    (Nat.sub_add_cancel hlen) word g h y

theorem referencePrefixTransportAt_density_eq
    (q : ℕ) (word : List ℕ+) (hlen : word.length ≤ q) (y : ZMod (3 ^ q)) :
    ndReferencePrefixTransportAt q word hlen
        (ndSyracuseUnitReferenceDensity (q - word.length)) y =
      ((2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ)) *
        Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
          (fun full => full.take word.length = word) (Tao.taoSection7OffsetZMod q) y := by
  exact referenceTransportCast_density_eq q word.length (q - word.length)
    (Nat.sub_add_cancel hlen) word rfl y

theorem referencePrefixFamily_density_eq_selected
    {ι : Type*} [Fintype ι] (q : ℕ) (word : ι → List ℕ+)
    (hlen : ∀ i, (word i).length ≤ q)
    (hdisjoint : ∀ i j, i ≠ j → ∀ full : List ℕ+,
      full.take (word i).length = word i → full.take (word j).length = word j → False)
    (y : ZMod (3 ^ q)) :
    (∑ i, ndReferencePrefixTransportAt q (word i) (hlen i)
        (ndSyracuseUnitReferenceDensity (q - (word i).length)) y) =
      ((2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ)) *
        Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
          (fun full => ∃ i, full.take (word i).length = word i)
          (Tao.taoSection7OffsetZMod q) y := by
  classical
  simp_rw [referencePrefixTransportAt_density_eq]
  rw [← Finset.mul_sum]
  congr 1
  symm
  simpa only [Finset.mem_univ, true_and] using
    Tao.taoGatedSubmass_finset_union_eq_sum (Tao.geom2PNatListPMF q)
      (Finset.univ : Finset ι)
      (fun i full => full.take (word i).length = word i)
      (Tao.taoSection7OffsetZMod q)
      (fun i _ j _ hij full hi hj => hdisjoint i j hij full hi hj) y

private theorem referenceUniform_abs_sub_triangle (q : ℕ)
    (f g h : ZMod (3 ^ q) → ℝ) :
    ndTernaryUniformMean q (fun y => |f y - h y|) ≤
      ndTernaryUniformMean q (fun y => |f y - g y|) +
        ndTernaryUniformMean q (fun y => |g y - h y|) := by
  unfold ndTernaryUniformMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by unfold ndTernaryUniformScale; positivity)
  exact Finset.sum_le_sum fun y _ => abs_sub_le (f y) (g y) (h y)

private theorem referenceUniform_abs_sum_le {ι : Type*} [Fintype ι]
    (q : ℕ) (f : ι → ZMod (3 ^ q) → ℝ) :
    ndTernaryUniformMean q (fun y => |∑ i, f i y|) ≤
      ∑ i, ndTernaryUniformMean q (fun y => |f i y|) := by
  unfold ndTernaryUniformMean
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold ndTernaryUniformScale; positivity)
  exact Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _

theorem unitReferenceDensity_fullMean_eq (q : ℕ) :
    ndTernaryUniformMean q (ndSyracuseUnitReferenceDensity q) = 2 / 3 := by
  unfold ndTernaryUniformMean ndTernaryUniformScale ndSyracuseUnitReferenceDensity
    ndSyracuseUniformDensity Tao.syracPMFMassVector
  rw [← Finset.mul_sum, ← Finset.mul_sum, Tao.pmf_sum_toReal]
  field_simp

private theorem referencePrefix_sum_submass_eq_atom
    (q : ℕ) (word : List ℕ+) (hlen : word.length ≤ q) :
    (∑ y : ZMod (3 ^ q), Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
      (fun full => full.take word.length = word) (Tao.taoSection7OffsetZMod q) y) =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight word : ℤ)) := by
  have h := referencePrefixTransportAt_fullL1_eq q word hlen
    (ndSyracuseUnitReferenceDensity (q - word.length))
  simp_rw [referencePrefixTransportAt_density_eq,
    abs_of_nonneg (mul_nonneg
      (show (0 : ℝ) ≤ (2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ) by positivity)
      (Tao.taoGatedSubmass_nonneg _ _ _ _))] at h
  have ht : ndTernaryUniformMean (q - word.length)
      (fun z => |ndSyracuseUnitReferenceDensity (q - word.length) z|) = 2 / 3 := by
    simp_rw [abs_of_nonneg (ndSyracuseUnitReferenceDensity_nonneg _ _)]
    exact unitReferenceDensity_fullMean_eq _
  rw [ht] at h
  unfold ndTernaryUniformMean ndTernaryUniformScale at h
  rw [← Finset.mul_sum] at h
  have hq : ((3 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp at h
  nlinarith

theorem referencePrefixFamily_atom_sum_le_one
    {ι : Type*} [Fintype ι] (q : ℕ) (word : ι → List ℕ+)
    (hlen : ∀ i, (word i).length ≤ q)
    (hdisjoint : ∀ i j, i ≠ j → ∀ full : List ℕ+,
      full.take (word i).length = word i → full.take (word j).length = word j → False) :
    (∑ i, (2 : ℝ) ^ (-(Tao.taoTupleWeight (word i) : ℤ))) ≤ 1 := by
  classical
  let E : List ℕ+ → Prop := fun full => ∃ i, full.take (word i).length = word i
  have hsel (y : ZMod (3 ^ q)) :
      Tao.taoGatedSubmass (Tao.geom2PNatListPMF q) E (Tao.taoSection7OffsetZMod q) y =
        ∑ i, Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
          (fun full => full.take (word i).length = word i) (Tao.taoSection7OffsetZMod q) y := by
    simpa only [E, Finset.mem_univ, true_and] using
      Tao.taoGatedSubmass_finset_union_eq_sum (Tao.geom2PNatListPMF q)
        (Finset.univ : Finset ι) (fun i full => full.take (word i).length = word i)
        (Tao.taoSection7OffsetZMod q)
        (fun i _ j _ hij full hi hj => hdisjoint i j hij full hi hj) y
  have h := Tao.taoGatedSubmass_sum_le_one (Tao.geom2PNatListPMF q) E
    (Tao.taoSection7OffsetZMod q)
  simp_rw [hsel] at h
  rw [Finset.sum_comm] at h
  simpa only [referencePrefix_sum_submass_eq_atom q _ (hlen _)] using h

theorem referenceDensity_selected_defect_fullL1_eq
    (q : ℕ) (E : List ℕ+ → Prop) :
    ndTernaryUniformMean q (fun y =>
      |((2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ)) *
          Tao.taoGatedSubmass (Tao.geom2PNatListPMF q) E (Tao.taoSection7OffsetZMod q) y -
        ndSyracuseUnitReferenceDensity q y|) =
      (2 / 3 : ℝ) * Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q)
        E (Tao.taoSection7OffsetZMod q) := by
  let p := Tao.geom2PNatListPMF q
  let f := Tao.taoSection7OffsetZMod q
  let A : ℝ := (2 / 3 : ℝ) * ((3 ^ q : ℕ) : ℝ)
  have hpoint (y : ZMod (3 ^ q)) :
      A * Tao.taoGatedSubmass p E f y - ndSyracuseUnitReferenceDensity q y =
        -(A * Tao.taoGatedSubmass p (fun full => ¬E full) f y) := by
    have hs := Tao.taoGatedSubmass_map_apply_split p E f y
    have hm : ((p.map f) y).toReal = Tao.syracPMFMassVector q y := by
      rw [← Tao.syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
      rfl
    rw [hm] at hs
    unfold ndSyracuseUnitReferenceDensity ndSyracuseUniformDensity
    dsimp only [A]
    rw [hs]
    ring
  change ndTernaryUniformMean q (fun y =>
    |A * Tao.taoGatedSubmass p E f y - ndSyracuseUnitReferenceDensity q y|) = _
  simp_rw [hpoint, abs_neg,
    abs_of_nonneg (mul_nonneg (show 0 ≤ A by dsimp [A]; positivity)
      (Tao.taoGatedSubmass_nonneg _ _ _ _))]
  unfold ndTernaryUniformMean ndTernaryUniformScale
  rw [← Finset.mul_sum, Tao.taoGatedSubmass_complement_sum_eq_rejectedMass]
  dsimp only [A, p, f]
  field_simp

theorem referencePrefixFamily_lowerTail_fullL1_le
    {ι : Type*} [Fintype ι] (q k ell : ℕ) (word : ι → List ℕ+)
    (hlen : ∀ i, (word i).length ≤ q)
    (hk : ∀ i, k ≤ q - (word i).length) (hell : ell ≤ q)
    (hdisjoint : ∀ i j, i ≠ j → ∀ full : List ℕ+,
      full.take (word i).length = word i → full.take (word j).length = word j → False)
    (eta epsilon : ℝ) (heta : 0 ≤ eta)
    (hmix : ∀ i, Tao.syracFineScaleOscillation k (q - (word i).length) ≤ eta)
    (hellmix : Tao.syracFineScaleOscillation ell q ≤ epsilon) :
    ndTernaryUniformMean q (fun y =>
      |(∑ i, ndReferencePrefixTransportAt q (word i) (hlen i)
          (fun z => ndSyracuseUnitReferenceDensity k
            (Tao.taoZModThreeProjection (hk i) z)) y) -
        ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y)|) ≤
      (2 / 3 : ℝ) * (eta + epsilon +
        Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q)
          (fun full => ∃ i, full.take (word i).length = word i)
          (Tao.taoSection7OffsetZMod q)) := by
  classical
  let low (i : ι) := ndReferencePrefixTransportAt q (word i) (hlen i)
    (fun z => ndSyracuseUnitReferenceDensity k (Tao.taoZModThreeProjection (hk i) z))
  let full (i : ι) := ndReferencePrefixTransportAt q (word i) (hlen i)
    (ndSyracuseUnitReferenceDensity (q - (word i).length))
  let atom (i : ι) := (2 : ℝ) ^ (-(Tao.taoTupleWeight (word i) : ℤ))
  let E : List ℕ+ → Prop := fun w => ∃ i, w.take (word i).length = word i
  let bad := Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q) E (Tao.taoSection7OffsetZMod q)
  have hedge (i : ι) :
      ndTernaryUniformMean q (fun y => |low i y - full i y|) ≤ atom i * ((2 / 3 : ℝ) * eta) := by
    simp only [low, full]
    simp_rw [abs_sub_comm, ← referencePrefixTransportAt_sub]
    rw [referencePrefixTransportAt_fullL1_eq,
      unitReferenceDensity_fullL1_eq_twoThirds_oscillation (hk i)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hmix i) (by norm_num)
  have hsum : (∑ i, atom i) ≤ 1 := referencePrefixFamily_atom_sum_le_one q word hlen hdisjoint
  have hreplace :
      ndTernaryUniformMean q (fun y => |(∑ i, low i y) - ∑ i, full i y|) ≤
        (2 / 3 : ℝ) * eta := by
    simp_rw [← Finset.sum_sub_distrib]
    calc
      ndTernaryUniformMean q (fun y => |∑ i, (low i y - full i y)|) ≤
          ∑ i, ndTernaryUniformMean q (fun y => |low i y - full i y|) :=
        referenceUniform_abs_sum_le q _
      _ ≤ ∑ i, atom i * ((2 / 3 : ℝ) * eta) := Finset.sum_le_sum fun i _ => hedge i
      _ = (∑ i, atom i) * ((2 / 3 : ℝ) * eta) := by rw [Finset.sum_mul]
      _ ≤ 1 * ((2 / 3 : ℝ) * eta) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg (by norm_num) heta)
      _ = _ := one_mul _
  have hreject :
      ndTernaryUniformMean q (fun y => |(∑ i, full i y) - ndSyracuseUnitReferenceDensity q y|) =
        (2 / 3 : ℝ) * bad := by
    simp only [full, referencePrefixFamily_density_eq_selected q word hlen hdisjoint]
    exact referenceDensity_selected_defect_fullL1_eq q E
  have hterminal :
      ndTernaryUniformMean q (fun y => |ndSyracuseUnitReferenceDensity q y -
        ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y)|) ≤
      (2 / 3 : ℝ) * epsilon := by
    rw [unitReferenceDensity_fullL1_eq_twoThirds_oscillation hell]
    exact mul_le_mul_of_nonneg_left hellmix (by norm_num)
  have h1 := referenceUniform_abs_sub_triangle q
    (fun y => ∑ i, low i y) (fun y => ∑ i, full i y)
    (fun y => ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y))
  have h2 := referenceUniform_abs_sub_triangle q
    (fun y => ∑ i, full i y) (ndSyracuseUnitReferenceDensity q)
    (fun y => ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y))
  rw [hreject] at h2
  change ndTernaryUniformMean q (fun y => |(∑ i, low i y) -
    ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y)|) ≤ _
  change _ ≤ (2 / 3 : ℝ) * (eta + epsilon + bad)
  linarith

def ndShiftedReferenceSelectedWords (b a K : ℕ) : Finset (List ℕ+) := by
  classical
  exact (ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b).biUnion fun s =>
    (Finset.univ : Finset (ZMod (3 ^ s))).biUnion fun x =>
      ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset b a s K x

theorem mem_shiftedReferenceSelectedWords_iff (b a K : ℕ) (word : List ℕ+) :
    word ∈ ndShiftedReferenceSelectedWords b a K ↔
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt b a word.length K word := by
  classical
  simp only [ndShiftedReferenceSelectedWords, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff]
  constructor
  · rintro ⟨s, _, x, hlen, hevent, _⟩
    simpa only [hlen] using hevent
  · intro h
    exact ⟨word.length, h.1.1, Tao.taoSection7OffsetZMod word.length word, rfl, h, rfl⟩

theorem shiftedReferenceSelectedWords_length_le_horizon
    (b a K : ℕ) (i : ndShiftedReferenceSelectedWords b a K) :
    i.val.length ≤ ndGeom2ShiftedWideSymmetricHorizon b := by
  have h := (mem_shiftedReferenceSelectedWords_iff b a K i.val).mp i.property
  exact (Finset.mem_Icc.mp h.1.1).2

theorem shiftedReferenceSelectedWords_prefix_disjoint (b a K : ℕ)
    (i j : ndShiftedReferenceSelectedWords b a K) (hij : i ≠ j)
    (full : List ℕ+) (hi : full.take i.val.length = i.val)
    (hj : full.take j.val.length = j.val) : False := by
  have hi0 := ((mem_shiftedReferenceSelectedWords_iff b a K i.val).mp i.property).1
  have hj0 := ((mem_shiftedReferenceSelectedWords_iff b a K j.val).mp j.property).1
  have hi1 := (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a i.val.length full).mp
    (by simpa only [hi] using! hi0)
  have hj1 := (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a j.val.length full).mp
    (by simpa only [hj] using! hj0)
  have heq : i.val.length = j.val.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj1.2.2 _ hi1.1 hlt hi1.2.1
    · exact hi1.2.2 _ hj1.1 hgt hj1.2.1
  apply hij
  apply Subtype.ext
  rw [heq] at hi
  exact hi.symm.trans hj

def ndShiftedReferenceMarkedKernel (b a K k : ℕ) :
    ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k)) → ℝ :=
  fun y => ∑ i : ndShiftedReferenceSelectedWords b a K,
    ndReferencePrefixTransportAt (ndGeom2ShiftedWideSymmetricHorizon b + k) i.val
      (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K i; omega)
      (fun z => ndSyracuseUnitReferenceDensity k
        (Tao.taoZModThreeProjection
          (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K i; omega) z)) y

theorem shiftedReference_quarter_next_conductor_le_two_mul (b : ℕ) :
    ndGeom2ShiftedWideSymmetricHorizon b + (b + b / 100) / 4 ≤ 2 * b := by
  unfold ndGeom2ShiftedWideSymmetricHorizon ndGeom2ShiftedWideSymmetricWidth
  omega

theorem shiftedReference_rejectedMass_eq_one_sub_probability
    (b a K q : ℕ) (hq : ndGeom2ShiftedWideSymmetricHorizon b ≤ q) :
    Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q)
        (fun full => ∃ i : ndShiftedReferenceSelectedWords b a K,
          full.take i.val.length = i.val) (Tao.taoSection7OffsetZMod q) =
      1 - ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability b a K := by
  classical
  let p := Tao.geom2PNatListPMF q
  let I := ndGeom2ShiftedWideSymmetricCrossingSelectedDepths b
  let E : List ℕ+ → Prop := fun full => ∃ i : ndShiftedReferenceSelectedWords b a K,
    full.take i.val.length = i.val
  let G : ℕ → List ℕ+ → Prop := fun s full =>
    (full.take s).length = s ∧
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt b a s K (full.take s)
  have hgate : {full | E full} = ⋃ s ∈ I, {full | G s full} := by
    ext full
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have he := (mem_shiftedReferenceSelectedWords_iff b a K i.val).mp i.property
      refine ⟨i.val.length, he.1.1, ?_⟩
      dsimp only [G]
      rw [hi]
      exact ⟨rfl, he⟩
    · rintro ⟨s, _, hl, he⟩
      have hw : full.take s ∈ ndShiftedReferenceSelectedWords b a K := by
        rw [mem_shiftedReferenceSelectedWords_iff, hl]
        exact he
      exact ⟨⟨full.take s, hw⟩, by simp only [hl]⟩
  have hdis : Set.PairwiseDisjoint (I : Set ℕ) (fun s => {full | G s full}) := by
    intro s _ t _ hne
    change Disjoint {full | G s full} {full | G t full}
    rw [Set.disjoint_left]
    intro full hs ht
    have hs' := (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a s full).mp hs.2.1
    have ht' := (ndFiniteFirstShiftedWideSymmetricCrossing_take_iff b a t full).mp ht.2.1
    rcases lt_or_gt_of_ne hne with hst | hts
    · exact ht'.2.2 _ hs'.1 hst hs'.2.1
    · exact hs'.2.2 _ ht'.1 hts ht'.2.1
  have hfinite (s : ℕ) : p.toOuterMeasure {full | G s full} ≠ ⊤ := by
    apply ne_of_lt
    calc
      p.toOuterMeasure {full | G s full} ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
      _ < ⊤ := ENNReal.one_lt_top
  have hmass (s : ℕ) (hs : s ∈ I) :
      (p.toOuterMeasure {full | G s full}).toReal =
        ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass b a s K := by
    have hsq : s ≤ q := (Finset.mem_Icc.mp hs).2.trans hq
    let J : Set (List ℕ+) := {word | word.length = s ∧
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt b a s K word}
    change (p.toOuterMeasure ((fun full => full.take s) ⁻¹' J)).toReal = _
    rw [geom2PNatListPMF_take_event_outerMeasure_toReal hsq J]
    unfold ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAtMass
    congr 1
    apply (Tao.geom2PNatListPMF s).toOuterMeasure_apply_eq_of_inter_support_eq
    ext word
    constructor
    · rintro ⟨⟨_, he⟩, hp⟩
      exact ⟨he, hp⟩
    · rintro ⟨he, hp⟩
      exact ⟨⟨Tao.geom2PNatListPMF_support_length_eq hp, he⟩, hp⟩
  have hprob : (p.toOuterMeasure {full | E full}).toReal =
      ndGeom2ShiftedWideSymmetricBoundedOvershootCrossingProbability b a K := by
    rw [hgate, Tao.taoPMFToOuterMeasure_biUnion_finset_eq_sum p I _ hdis,
      ENNReal.toReal_sum (fun s _ => hfinite s)]
    exact Finset.sum_congr rfl hmass
  have htotal := Tao.taoGatedSubmass_sum_add_rejected_eq_one p E (Tao.taoSection7OffsetZMod q)
  rw [sum_taoGatedSubmass_eq_sourceEventProbability p E (Tao.taoSection7OffsetZMod q), hprob] at htotal
  change Tao.taoGatedRejectedMass p E (Tao.taoSection7OffsetZMod q) = _
  linarith

end

end Erdos1135.ND.PositiveDensity
end
