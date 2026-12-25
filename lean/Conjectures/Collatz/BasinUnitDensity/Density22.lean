import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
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
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.AddCircle.Real
import Conjectures.Collatz.BasinUnitDensity.Density21

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Section6.UniformLift
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoZModThreeProjection_comp
    {r s n : ℕ} (hrs : r ≤ s) (hsn : s ≤ n) :
    (taoZModThreeProjection hrs).comp (taoZModThreeProjection hsn) =
      taoZModThreeProjection (hrs.trans hsn) := by
  unfold taoZModThreeProjection
  exact ZMod.castHom_comp
    (Nat.pow_dvd_pow 3 hrs) (Nat.pow_dvd_pow 3 hsn)

theorem taoZModThreeProjection_comp_apply
    {r s n : ℕ} (hrs : r ≤ s) (hsn : s ≤ n) (y : ZMod (3 ^ n)) :
    taoZModThreeProjection hrs (taoZModThreeProjection hsn y) =
      taoZModThreeProjection (hrs.trans hsn) y := by
  exact DFunLike.congr_fun (taoZModThreeProjection_comp hrs hsn) y

theorem taoZModThreeProjection_refl (n : ℕ) :
    taoZModThreeProjection (le_refl n) = RingHom.id (ZMod (3 ^ n)) := by
  unfold taoZModThreeProjection
  exact ZMod.castHom_self

@[simp] theorem zmodPowFiberAverageScale_self (n : ℕ) :
    zmodPowFiberAverageScale n n = 1 := by
  unfold zmodPowFiberAverageScale
  field_simp

theorem zmodPowFiberAverageScale_comp (r s n : ℕ) :
    zmodPowFiberAverageScale s n * zmodPowFiberAverageScale r s =
      zmodPowFiberAverageScale r n := by
  unfold zmodPowFiberAverageScale
  have hs : ((3 ^ s : ℕ) : ℝ) ≠ 0 := by positivity
  have hn : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hs, hn]

noncomputable def taoZModPowUniformLift
    {r n : ℕ} (hrn : r ≤ n) (c : ZMod (3 ^ r) → ℝ) :
    ZMod (3 ^ n) → ℝ :=
  fun y => zmodPowFiberAverageScale r n *
    c (taoZModThreeProjection hrn y)

@[simp] theorem taoZModPowUniformLift_refl
    (n : ℕ) (c : ZMod (3 ^ n) → ℝ) :
    taoZModPowUniformLift (le_refl n) c = c := by
  funext y
  simp [taoZModPowUniformLift, taoZModThreeProjection_refl]

theorem taoZModPowUniformLift_sub
    {r n : ℕ} (hrn : r ≤ n)
    (c d : ZMod (3 ^ r) → ℝ) :
    taoZModPowUniformLift hrn (fun x => c x - d x) =
      fun y => taoZModPowUniformLift hrn c y -
        taoZModPowUniformLift hrn d y := by
  funext y
  simp [taoZModPowUniformLift, mul_sub]

theorem taoZModPowUniformLift_trans
    {r s n : ℕ} (hrs : r ≤ s) (hsn : s ≤ n)
    (c : ZMod (3 ^ r) → ℝ) :
    taoZModPowUniformLift hsn (taoZModPowUniformLift hrs c) =
      taoZModPowUniformLift (hrs.trans hsn) c := by
  funext y
  unfold taoZModPowUniformLift
  rw [taoZModThreeProjection_comp_apply hrs hsn]
  rw [← zmodPowFiberAverageScale_comp r s n]
  ring

theorem taoZModThreeProjection_fiber_card
    {r n : ℕ} (hrn : r ≤ n) (x : ZMod (3 ^ r)) :
    Fintype.card {y : ZMod (3 ^ n) |
      taoZModThreeProjection hrn y = x} = 3 ^ (n - r) := by
  let f := (taoZModThreeProjection hrn).toAddMonoidHom
  have hsurj : Function.Surjective f :=
    ZMod.ringHom_surjective (taoZModThreeProjection hrn)
  calc
    Fintype.card {y : ZMod (3 ^ n) |
        taoZModThreeProjection hrn y = x} =
        Fintype.card f.ker := by
      exact Fintype.card_congr (f.fiberEquivKerOfSurjective hsurj x)
    _ = 3 ^ (n - r) := by
      rw [← Nat.card_eq_fintype_card]
      exact zmodPowProjectionKer_card hrn

theorem taoZModPowUniformLift_sum_abs
    {r n : ℕ} (hrn : r ≤ n) (c : ZMod (3 ^ r) → ℝ) :
    (∑ y : ZMod (3 ^ n), |taoZModPowUniformLift hrn c y|) =
      ∑ x : ZMod (3 ^ r), |c x| := by
  classical
  let p : ZMod (3 ^ n) → ZMod (3 ^ r) :=
    fun y => taoZModThreeProjection hrn y
  have hscale : 0 ≤ zmodPowFiberAverageScale r n := by
    unfold zmodPowFiberAverageScale
    positivity
  have hcancel :
      zmodPowFiberAverageScale r n * (3 ^ (n - r) : ℝ) = 1 :=
    zmodPowFiberAverageScale_mul_card hrn
  calc
    (∑ y : ZMod (3 ^ n), |taoZModPowUniformLift hrn c y|) =
        ∑ x : ZMod (3 ^ r),
          ∑ y : {y : ZMod (3 ^ n) | p y = x},
            |taoZModPowUniformLift hrn c y.1| := by
      exact (Fintype.sum_fiberwise p
        (fun y => |taoZModPowUniformLift hrn c y|)).symm
    _ = ∑ x : ZMod (3 ^ r),
        ∑ _y : {y : ZMod (3 ^ n) | p y = x},
          zmodPowFiberAverageScale r n * |c x| := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      have hproj : taoZModThreeProjection hrn y.1 = x := y.2
      simp only [taoZModPowUniformLift, abs_mul,
        abs_of_nonneg hscale, hproj]
    _ = ∑ x : ZMod (3 ^ r),
        ((Fintype.card {y : ZMod (3 ^ n) | p y = x} : ℕ) : ℝ) *
          (zmodPowFiberAverageScale r n * |c x|) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp
    _ = ∑ x : ZMod (3 ^ r), |c x| := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [show Fintype.card {y : ZMod (3 ^ n) | p y = x} =
          3 ^ (n - r) by
        simpa [p] using taoZModThreeProjection_fiber_card hrn x]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      calc
        (3 : ℝ) ^ (n - r) *
            (zmodPowFiberAverageScale r n * |c x|) =
          (zmodPowFiberAverageScale r n * (3 : ℝ) ^ (n - r)) *
            |c x| := by ring
        _ = |c x| := by rw [hcancel, one_mul]

theorem zmodPowFiberSum_syracPMFMassVector_eq_projection
    {r n : ℕ} (hrn : r ≤ n) (y : ZMod (3 ^ n)) :
    zmodPowFiberSum r n (syracPMFMassVector n) y =
      syracPMFMassVector r (taoZModThreeProjection hrn y) := by
  classical
  have hmap :
      (∑ x : ZMod (3 ^ n),
        if taoZModThreeProjection hrn y =
            taoZModThreeProjection hrn x then
          syracPMFMassVector n x else 0) =
        syracPMFMassVector r (taoZModThreeProjection hrn y) := by
    calc
      (∑ x : ZMod (3 ^ n),
          if taoZModThreeProjection hrn y =
              taoZModThreeProjection hrn x then
            syracPMFMassVector n x else 0) =
          (((syracPMF n).map (taoZModThreeProjection hrn))
            (taoZModThreeProjection hrn y)).toReal := by
        rw [pmf_map_apply_toReal_tsum]
        rw [tsum_fintype]
        rfl
      _ = syracPMFMassVector r (taoZModThreeProjection hrn y) := by
        rw [syracPMF_map_taoZModThreeProjection_eq_of_le hrn]
        rfl
  unfold zmodPowFiberSum
  calc
    (∑ x : ZMod (3 ^ n),
        if zmodSameResidueModPow r n x y then
          syracPMFMassVector n x else 0) =
      ∑ x : ZMod (3 ^ n),
        if taoZModThreeProjection hrn y =
            taoZModThreeProjection hrn x then
          syracPMFMassVector n x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [zmodSameResidueModPow_iff_projection_eq hrn]
      by_cases hxy : taoZModThreeProjection hrn x =
          taoZModThreeProjection hrn y
      · rw [ite_eq_left hxy, ite_eq_left hxy.symm]
      · have hyx : ¬taoZModThreeProjection hrn y =
            taoZModThreeProjection hrn x := fun h => hxy h.symm
        rw [ite_eq_right hxy, ite_eq_right hyx]
    _ = syracPMFMassVector r (taoZModThreeProjection hrn y) := hmap

theorem zmodPowFiberAverage_syracPMFMassVector_eq_uniformLift
    {r n : ℕ} (hrn : r ≤ n) :
    zmodPowFiberAverage r n (syracPMFMassVector n) =
      taoZModPowUniformLift hrn (syracPMFMassVector r) := by
  funext y
  unfold zmodPowFiberAverage taoZModPowUniformLift
  rw [zmodPowFiberSum_syracPMFMassVector_eq_projection hrn y]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.AdjacentOneStep
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem syracFineScaleOscillation_eq_sum_abs_sub_uniformLift
    {m n : ℕ} (hmn : m ≤ n) :
    syracFineScaleOscillation m n =
      ∑ y : ZMod (3 ^ n),
        |syracPMFMassVector n y -
          taoZModPowUniformLift hmn (syracPMFMassVector m) y| := by
  unfold syracFineScaleOscillation taoZModPowOscillation
  change
    (∑ y : ZMod (3 ^ n),
      |syracPMFMassVector n y -
        zmodPowFiberAverage m n (syracPMFMassVector n) y|) = _
  rw [zmodPowFiberAverage_syracPMFMassVector_eq_uniformLift hmn]

@[simp] theorem syracFineScaleOscillation_self (n : ℕ) :
    syracFineScaleOscillation n n = 0 := by
  rw [syracFineScaleOscillation_eq_sum_abs_sub_uniformLift (le_refl n)]
  rw [taoZModPowUniformLift_refl]
  simp

theorem sub_uniformLift_trans_pointwise
    {r s n : ℕ} (hrs : r ≤ s) (hsn : s ≤ n)
    (c : ZMod (3 ^ n) → ℝ)
    (d : ZMod (3 ^ s) → ℝ)
    (e : ZMod (3 ^ r) → ℝ) (y : ZMod (3 ^ n)) :
    c y - taoZModPowUniformLift (hrs.trans hsn) e y =
      (c y - taoZModPowUniformLift hsn d y) +
        taoZModPowUniformLift hsn
          (fun x => d x - taoZModPowUniformLift hrs e x) y := by
  rw [congrFun (taoZModPowUniformLift_sub hsn d
    (taoZModPowUniformLift hrs e)) y]
  rw [congrFun (taoZModPowUniformLift_trans hrs hsn e) y]
  ring

theorem sum_abs_sub_uniformLift_trans_le
    {r s n : ℕ} (hrs : r ≤ s) (hsn : s ≤ n)
    (c : ZMod (3 ^ n) → ℝ)
    (d : ZMod (3 ^ s) → ℝ)
    (e : ZMod (3 ^ r) → ℝ) :
    (∑ y : ZMod (3 ^ n),
      |c y - taoZModPowUniformLift (hrs.trans hsn) e y|) ≤
      (∑ x : ZMod (3 ^ s),
        |d x - taoZModPowUniformLift hrs e x|) +
        ∑ y : ZMod (3 ^ n),
          |c y - taoZModPowUniformLift hsn d y| := by
  calc
    (∑ y : ZMod (3 ^ n),
        |c y - taoZModPowUniformLift (hrs.trans hsn) e y|) =
      ∑ y : ZMod (3 ^ n),
        |(c y - taoZModPowUniformLift hsn d y) +
          taoZModPowUniformLift hsn
            (fun x => d x - taoZModPowUniformLift hrs e x) y| := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [sub_uniformLift_trans_pointwise hrs hsn c d e y]
    _ ≤ ∑ y : ZMod (3 ^ n),
        (|c y - taoZModPowUniformLift hsn d y| +
          |taoZModPowUniformLift hsn
            (fun x => d x - taoZModPowUniformLift hrs e x) y|) := by
      apply Finset.sum_le_sum
      intro y hy
      exact abs_add_le _ _
    _ = (∑ y : ZMod (3 ^ n),
          |c y - taoZModPowUniformLift hsn d y|) +
        ∑ y : ZMod (3 ^ n),
          |taoZModPowUniformLift hsn
            (fun x => d x - taoZModPowUniformLift hrs e x) y| := by
      rw [Finset.sum_add_distrib]
    _ = (∑ y : ZMod (3 ^ n),
          |c y - taoZModPowUniformLift hsn d y|) +
        ∑ x : ZMod (3 ^ s),
          |d x - taoZModPowUniformLift hrs e x| := by
      rw [taoZModPowUniformLift_sum_abs]
    _ = (∑ x : ZMod (3 ^ s),
          |d x - taoZModPowUniformLift hrs e x|) +
        ∑ y : ZMod (3 ^ n),
          |c y - taoZModPowUniformLift hsn d y| := by
      rw [add_comm]

theorem syracFineScaleOscillation_le_add
    {r s n : ℕ} (hrs : r ≤ s) (hsn : s ≤ n) :
    syracFineScaleOscillation r n ≤
      syracFineScaleOscillation r s +
        syracFineScaleOscillation s n := by
  rw [syracFineScaleOscillation_eq_sum_abs_sub_uniformLift
      (hrs.trans hsn),
    syracFineScaleOscillation_eq_sum_abs_sub_uniformLift hrs,
    syracFineScaleOscillation_eq_sum_abs_sub_uniformLift hsn]
  exact sum_abs_sub_uniformLift_trans_le hrs hsn
    (syracPMFMassVector n) (syracPMFMassVector s)
      (syracPMFMassVector r)

theorem syracFineScaleOscillation_succ_le_add
    {m n : ℕ} (hmn : m ≤ n) :
    syracFineScaleOscillation m (n + 1) ≤
      syracFineScaleOscillation m n +
        syracFineScaleOscillation n (n + 1) :=
  syracFineScaleOscillation_le_add hmn (Nat.le_succ n)

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.AmbientTailDecay
section
namespace Erdos1135

namespace Tao

noncomputable section

def taoSection6TailDecayDelta (C : ℝ) (B n : ℕ) : ℝ :=
  C * (20 : ℝ) ^ B / (n : ℝ) ^ B

theorem taoSection6TailDecayDelta_nonneg
    {C : ℝ} (hC : 0 ≤ C) (B n : ℕ) :
    0 ≤ taoSection6TailDecayDelta C B n := by
  unfold taoSection6TailDecayDelta
  positivity

theorem syracPMFPrimitivePolynomialDecayAt.dft_taoSection6AmbientTailPMF_le
    {B : ℕ} {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt B C)
    (hC : 0 ≤ C)
    {T k l m : ℕ}
    (hhead : k + 1 ≤ m)
    (hm : 9 * (T + (k + 1)) ≤ 10 * m)
    (hk : 20 * k ≤ 17 * (T + (k + 1)))
    (xi : ZMod (3 ^ (T + (k + 1))))
    (hxi : ¬zmodThreePowMultiple
      (T + (k + 1)) (T + (k + 1) - m) xi) :
    ‖ZMod.dft
        (pmfComplexMass
          (taoSection6AmbientTailPMF (k + 1) T l)) xi‖ ≤
      taoSection6TailDecayDelta C B (T + (k + 1)) := by
  rw [dft_taoSection6AmbientTailPMF]
  obtain ⟨r, j, hj, hrj, hfull, hr, hmkr, hnr, hbound⟩ :=
    hdecay.tail_scaled_frequency_le
      (n := T + (k + 1)) (m := m) (k := k) (T := T) (l := l)
      (by omega) hhead hm hk hxi
  have hn_pos : 0 < T + (k + 1) := by omega
  have hr_real_pos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn_real_pos : 0 < ((T + (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hn_pos
  have hnr_real :
      ((T + (k + 1) : ℕ) : ℝ) ≤ (20 : ℝ) * (r : ℝ) := by
    exact_mod_cast hnr
  have hpow :
      (((T + (k + 1) : ℕ) : ℝ) ^ B) ≤
        (20 : ℝ) ^ B * (r : ℝ) ^ B := by
    calc
      (((T + (k + 1) : ℕ) : ℝ) ^ B) ≤
          ((20 : ℝ) * (r : ℝ)) ^ B := by gcongr
      _ = (20 : ℝ) ^ B * (r : ℝ) ^ B := by rw [mul_pow]
  have hr_pow_pos : 0 < (r : ℝ) ^ B := pow_pos hr_real_pos B
  have hn_pow_pos :
      0 < (((T + (k + 1) : ℕ) : ℝ) ^ B) :=
    pow_pos hn_real_pos B
  calc
    ‖ZMod.dft (pmfComplexMass (syracPMF T))
        (taoSection6TailScaledFrequency
          (by omega : T ≤ T + (k + 1)) l xi)‖ ≤
      C / (r : ℝ) ^ B := hbound
    _ ≤ C * (20 : ℝ) ^ B /
        (((T + (k + 1) : ℕ) : ℝ) ^ B) := by
      apply (div_le_div_iff₀ hr_pow_pos hn_pow_pos).2
      calc
        C * (((T + (k + 1) : ℕ) : ℝ) ^ B) ≤
            C * ((20 : ℝ) ^ B * (r : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left hpow hC
        _ = (C * (20 : ℝ) ^ B) * (r : ℝ) ^ B := by ring
    _ = taoSection6TailDecayDelta C B (T + (k + 1)) := rfl

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.GlobalTypicalEvent
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6GlobalTypical
    (CA : ℝ) (n : ℕ) (full : List ℕ+) : Prop :=
  full.length = n ∧ taoCor63StarInclusiveTypical CA n full

theorem taoSection6GlobalTypical_length
    {CA : ℝ} {n : ℕ} {full : List ℕ+}
    (h : taoSection6GlobalTypical CA n full) :
    full.length = n :=
  h.1

theorem taoSection6GlobalTypical_typical
    {CA : ℝ} {n : ℕ} {full : List ℕ+}
    (h : taoSection6GlobalTypical CA n full) :
    taoCor63StarInclusiveTypical CA n full :=
  h.2

theorem taoSection6IntervalWeight_take_of_le
    (full : List ℕ+) {r i j : ℕ} (hj : j ≤ r) :
    taoSection6IntervalWeight (full.take r) i j =
      taoSection6IntervalWeight full i j := by
  unfold taoSection6IntervalWeight
  rw [List.drop_take, List.take_take]
  rw [Nat.min_eq_left (Nat.sub_le_sub_right hj i)]

theorem taoCor63StarInclusiveTypical_take
    {CA : ℝ} {n r : ℕ} {full : List ℕ+}
    (htyp : taoCor63StarInclusiveTypical CA n full) :
    taoCor63StarInclusiveTypical CA n (full.take r) := by
  intro i j hij hj
  have hjr : j ≤ r := hj.trans (List.length_take_le r full)
  have hjfull : j ≤ full.length := hj.trans (List.length_take_le' r full)
  simpa [taoSection6IntervalWeight_take_of_le full hjr] using
    htyp i j hij hjfull

theorem taoSection6GlobalTypical_take_typical
    {CA : ℝ} {n r : ℕ} {full : List ℕ+}
    (hglobal : taoSection6GlobalTypical CA n full) :
    taoCor63StarInclusiveTypical CA n (full.take r) :=
  taoCor63StarInclusiveTypical_take (taoSection6GlobalTypical_typical hglobal)

theorem taoSection6GlobalTypical_take_length
    {CA : ℝ} {n r : ℕ} {full : List ℕ+}
    (hglobal : taoSection6GlobalTypical CA n full) (hr : r ≤ n) :
    (full.take r).length = r := by
  simp [List.length_take, taoSection6GlobalTypical_length hglobal,
    Nat.min_eq_left hr]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HeadGateIndex
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection6_log_three_div_log_two_lt_eight_fifths :
    Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hlogpow : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlogpow
  have hlog : Real.log (3 : ℝ) < (8 / 5 : ℝ) * Real.log (2 : ℝ) := by
    calc
      Real.log (3 : ℝ) = (5 * Real.log (3 : ℝ)) / 5 := by ring
      _ < (8 * Real.log (2 : ℝ)) / 5 :=
        div_lt_div_of_pos_right hlogpow (by norm_num)
      _ = (8 / 5 : ℝ) * Real.log (2 : ℝ) := by ring
  exact (div_lt_iff₀ hlog2).2 hlog

theorem taoSection6HeadGate_index_le_of_log_budget
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (hlog : 0 < Real.log (n : ℝ))
    (hbudget :
      ((3 / 2 : ℝ) * CA ^ 2 + CA) * Real.log (n : ℝ) ≤
        (3 / 200 : ℝ) * (n : ℝ))
    (hgate : taoSection6HeadGate CA n k l head) :
    20 * k ≤ 17 * n := by
  by_cases hk0 : k = 0
  · omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hlength := taoSection6HeadGate_length hgate
  have htyp := taoSection6HeadGate_typical hgate
  have hcross := (taoSection6HeadGate_crossing hgate).1
  have hprefix :=
    taoCor63StarInclusiveTypical_prefix_lower
      htyp hkpos (by omega : k ≤ head.length)
  rw [taoSection6IntervalWeight_zero_eq_tupleWeight_take] at hprefix
  unfold taoCor63PrefixError at hprefix
  unfold taoCor63StarQ at hcross
  have hmain :
      2 * (k : ℝ) -
          CA * (Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) +
            Real.log (n : ℝ)) ≤
        (n : ℝ) * (Real.log 3 / Real.log 2) -
          CA ^ 2 * Real.log (n : ℝ) :=
    hprefix.trans hcross
  have hx : 0 ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
  have hepsilon : 0 < (1 : ℝ) / (5 * Real.log (n : ℝ)) := by positivity
  have hyoung :=
    young_sqrt_le_epsilon
      (A := CA) (ε := (1 : ℝ) / (5 * Real.log (n : ℝ)))
      (x := (k : ℝ) * Real.log (n : ℝ)) hepsilon hx
  have hyoung' :
      CA * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤
        (k : ℝ) / 10 +
          (5 / 2 : ℝ) * CA ^ 2 * Real.log (n : ℝ) := by
    calc
      CA * Real.sqrt ((k : ℝ) * Real.log (n : ℝ)) ≤
          (((1 : ℝ) / (5 * Real.log (n : ℝ))) / 2) *
              ((k : ℝ) * Real.log (n : ℝ)) +
            CA ^ 2 /
              (2 * ((1 : ℝ) / (5 * Real.log (n : ℝ)))) := hyoung
      _ = (k : ℝ) / 10 +
          (5 / 2 : ℝ) * CA ^ 2 * Real.log (n : ℝ) := by
        field_simp [hlog.ne']
        ring
  have hlinear :
      (19 / 10 : ℝ) * (k : ℝ) ≤
        (n : ℝ) * (Real.log 3 / Real.log 2) +
          ((3 / 2 : ℝ) * CA ^ 2 + CA) * Real.log (n : ℝ) := by
    nlinarith [hmain, hyoung']
  have hnpos : 0 < n := by
    by_contra hn
    have : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [this] at hlog
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hratio :=
    mul_lt_mul_of_pos_left
      taoSection6_log_three_div_log_two_lt_eight_fifths hnreal
  have hupper :
      (n : ℝ) * (Real.log 3 / Real.log 2) +
          ((3 / 2 : ℝ) * CA ^ 2 + CA) * Real.log (n : ℝ) <
        (323 / 200 : ℝ) * (n : ℝ) := by
    nlinarith [hratio, hbudget]
  have hstrict : (20 : ℝ) * (k : ℝ) < 17 * (n : ℝ) := by
    nlinarith [hlinear.trans_lt hupper]
  exact_mod_cast hstrict.le

theorem taoSection6HeadIndex_le_m_of_bounds
    {n k m : ℕ} (hn : 1 ≤ n)
    (hm : 9 * n ≤ 10 * m) (hk : 20 * k ≤ 17 * n) :
    k + 1 ≤ m := by
  omega

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.FirstCrossingPartition
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6PrefixCrossing
    (q : ℝ) (full : List ℕ+) (k : ℕ) : Prop :=
  k < full.length ∧
    ((taoTupleWeight (full.take k) : ℕ) : ℝ) ≤ q ∧
    q < ((taoTupleWeight (full.take (k + 1)) : ℕ) : ℝ)

theorem taoTupleWeight_take_mono
    (full : List ℕ+) {i j : ℕ} (hij : i ≤ j) :
    taoTupleWeight (full.take i) ≤ taoTupleWeight (full.take j) := by
  have h := taoTupleWeight_take_le (full.take j) i
  simpa [List.take_take, Nat.min_eq_left hij] using h

theorem taoSection6PrefixCrossing.eq
    {q : ℝ} {full : List ℕ+} {k₁ k₂ : ℕ}
    (h₁ : taoSection6PrefixCrossing q full k₁)
    (h₂ : taoSection6PrefixCrossing q full k₂) :
    k₁ = k₂ := by
  by_cases hlt : k₁ < k₂
  · have hmono :
        taoTupleWeight (full.take (k₁ + 1)) ≤
          taoTupleWeight (full.take k₂) :=
      taoTupleWeight_take_mono full (Nat.succ_le_of_lt hlt)
    have hmono_real :
        ((taoTupleWeight (full.take (k₁ + 1)) : ℕ) : ℝ) ≤
          ((taoTupleWeight (full.take k₂) : ℕ) : ℝ) := by
      exact_mod_cast hmono
    linarith [h₁.2.2, h₂.2.1]
  · by_cases hgt : k₂ < k₁
    · have hmono :
          taoTupleWeight (full.take (k₂ + 1)) ≤
            taoTupleWeight (full.take k₁) :=
        taoTupleWeight_take_mono full (Nat.succ_le_of_lt hgt)
      have hmono_real :
          ((taoTupleWeight (full.take (k₂ + 1)) : ℕ) : ℝ) ≤
            ((taoTupleWeight (full.take k₁) : ℕ) : ℝ) := by
        exact_mod_cast hmono
      linarith [h₂.2.2, h₁.2.1]
    · omega

theorem existsUnique_taoSection6PrefixCrossing
    {q : ℝ} {full : List ℕ+}
    (hq0 : 0 ≤ q)
    (hqfull : q < ((taoTupleWeight full : ℕ) : ℝ)) :
    ∃! k : ℕ, taoSection6PrefixCrossing q full k := by
  classical
  have hfull : full ≠ [] := by
    intro hnil
    have hbad : q < 0 := by simpa [hnil, taoTupleWeight] using hqfull
    exact (not_lt_of_ge hq0) hbad
  have hlength : 0 < full.length := by
    cases full with
    | nil => exact (hfull rfl).elim
    | cons a as => simp
  let P : ℕ → Prop := fun k =>
    k < full.length ∧
      q < ((taoTupleWeight (full.take (k + 1)) : ℕ) : ℝ)
  have hex : ∃ k, P k := by
    refine ⟨full.length - 1, ?_, ?_⟩
    · exact Nat.sub_lt hlength (by omega)
    · have hlast : full.length - 1 + 1 = full.length := by omega
      simpa [P, hlast] using hqfull
  let K := Nat.find hex
  have hKspec : P K := Nat.find_spec hex
  have hKlower :
      ((taoTupleWeight (full.take K) : ℕ) : ℝ) ≤ q := by
    by_cases hK0 : K = 0
    · rw [hK0]
      simpa [taoTupleWeight] using hq0
    · by_contra hnot
      have hlt : q < ((taoTupleWeight (full.take K) : ℕ) : ℝ) :=
        lt_of_not_ge hnot
      have hpred_lt : K - 1 < K := Nat.sub_lt (Nat.pos_of_ne_zero hK0) (by omega)
      have hpred : P (K - 1) := by
        refine ⟨hpred_lt.trans hKspec.1, ?_⟩
        have hsucc : K - 1 + 1 = K := by omega
        simpa [hsucc] using hlt
      exact (Nat.find_min hex hpred_lt) hpred
  refine ⟨K, ⟨hKspec.1, hKlower, hKspec.2⟩, ?_⟩
  intro k hk
  by_cases hkK : k < K
  · exact ((Nat.find_min hex hkK) ⟨hk.1, hk.2.2⟩).elim
  · by_cases hKk : K < k
    · have hmono :
          taoTupleWeight (full.take (K + 1)) ≤
            taoTupleWeight (full.take k) :=
        taoTupleWeight_take_mono full (Nat.succ_le_of_lt hKk)
      have hmono_real :
          ((taoTupleWeight (full.take (K + 1)) : ℕ) : ℝ) ≤
            ((taoTupleWeight (full.take k) : ℕ) : ℝ) := by
        exact_mod_cast hmono
      linarith [hKspec.2, hk.2.1]
    · omega

theorem taoSection6_one_lt_log_three_div_log_two :
    (1 : ℝ) < Real.log 3 / Real.log 2 := by
  apply (lt_div_iff₀ taoCor63_log_two_pos).2
  simpa using
    (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))

theorem taoSection6GlobalTypical_starQ_crossing_of_log_budget
    {CA : ℝ} {n : ℕ}
    (hCA : 17 ≤ CA) (hn : 2 ≤ n)
    (hbudget :
      ((5 / 2 : ℝ) * CA ^ 2 + CA) * Real.log (n : ℝ) ≤
        (3 / 10 : ℝ) * (n : ℝ))
    {full : List ℕ+}
    (hglobal : taoSection6GlobalTypical CA n full) :
    0 ≤ taoCor63StarQ CA n ∧
      taoCor63StarQ CA n < ((taoTupleWeight full : ℕ) : ℝ) := by
  have hnreal : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog0 : 0 ≤ Real.log (n : ℝ) := hlog.le
  have hCA0 : 0 ≤ CA := by linarith
  have hcoeff : CA ^ 2 ≤ (5 / 2 : ℝ) * CA ^ 2 + CA := by
    nlinarith [sq_nonneg CA]
  have hQbudget : CA ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hlog0
    nlinarith [hmul, hbudget]
  have hratio_lower :=
    mul_lt_mul_of_pos_left taoSection6_one_lt_log_three_div_log_two hnreal
  have hQ0 : 0 ≤ taoCor63StarQ CA n := by
    unfold taoCor63StarQ
    nlinarith
  have hx : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
  have hepsilon : 0 < (1 : ℝ) / (5 * Real.log (n : ℝ)) := by positivity
  have hyoung :=
    young_sqrt_le_epsilon
      (A := CA) (ε := (1 : ℝ) / (5 * Real.log (n : ℝ)))
      (x := (n : ℝ) * Real.log (n : ℝ)) hepsilon hx
  have hyoung' :
      CA * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        (n : ℝ) / 10 +
          (5 / 2 : ℝ) * CA ^ 2 * Real.log (n : ℝ) := by
    calc
      CA * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
          (((1 : ℝ) / (5 * Real.log (n : ℝ))) / 2) *
              ((n : ℝ) * Real.log (n : ℝ)) +
            CA ^ 2 /
              (2 * ((1 : ℝ) / (5 * Real.log (n : ℝ)))) := hyoung
      _ = (n : ℝ) / 10 +
          (5 / 2 : ℝ) * CA ^ 2 * Real.log (n : ℝ) := by
        field_simp [hlog.ne']
        ring
  have herror :
      CA * (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) +
        Real.log (n : ℝ)) ≤ (2 / 5 : ℝ) * (n : ℝ) := by
    nlinarith [hyoung', hbudget]
  have htotal := taoCor63StarInclusiveTypical_total_lower
    (taoSection6GlobalTypical_typical hglobal) (by
      rw [taoSection6GlobalTypical_length hglobal]
      omega)
  rw [taoSection6GlobalTypical_length hglobal] at htotal
  unfold taoCor63PrefixError at htotal
  have hweight :
      (8 / 5 : ℝ) * (n : ℝ) ≤ ((taoTupleWeight full : ℕ) : ℝ) := by
    nlinarith [htotal, herror]
  have hratio_upper :=
    mul_lt_mul_of_pos_left
      taoSection6_log_three_div_log_two_lt_eight_fifths hnreal
  have hQupper : taoCor63StarQ CA n < (8 / 5 : ℝ) * (n : ℝ) := by
    have hsub : 0 ≤ CA ^ 2 * Real.log (n : ℝ) := mul_nonneg (sq_nonneg _) hlog0
    unfold taoCor63StarQ
    nlinarith
  exact ⟨hQ0, hQupper.trans_le hweight⟩

theorem taoSection6HeadGate_of_global_prefixCrossing
    {CA : ℝ} {n k : ℕ} {full : List ℕ+}
    (hglobal : taoSection6GlobalTypical CA n full)
    (hcross : taoSection6PrefixCrossing (taoCor63StarQ CA n) full k) :
    taoSection6HeadGate CA n k
      (taoTupleWeight (full.take (k + 1))) (full.take (k + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · have hkN : k < n := by
      simpa [taoSection6GlobalTypical_length hglobal] using hcross.1
    exact taoSection6GlobalTypical_take_length hglobal (Nat.succ_le_of_lt hkN)
  · exact taoSection6GlobalTypical_take_typical hglobal
  · simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k)] using hcross.2.1
  · exact hcross.2.2

theorem taoSection6HeadGate_weight_lt_two_mul
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (hCA : 17 ≤ CA) (hn : 1 ≤ n)
    (hlog : 4 ≤ Real.log (n : ℝ))
    (hgate : taoSection6HeadGate CA n k l head) :
    l < 2 * n := by
  have hrange := taoSection6HeadGate_starLRange_of_log_ge_four hCA hlog hgate
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hcoeff : -CA ^ 2 + 2 * CA ≤ 0 := by nlinarith
  have hremainder :
      (-CA ^ 2 + 2 * CA) * Real.log (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff hlog0
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hratio := mul_lt_mul_of_pos_left
    taoSection6_log_three_div_log_two_lt_eight_fifths hnreal
  have hlreal : (l : ℝ) < 2 * (n : ℝ) := by
    unfold taoCor63StarLRange taoCor63StarQ at hrange
    nlinarith [hrange.2, hratio, hremainder]
  exact_mod_cast hlreal

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.FixedSliceCollision
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection6FixedSliceOscillation_sq_le
    {B : ℕ} {C : ℝ}
    (hdecay : syracPMFPrimitivePolynomialDecayAt B C)
    (hC : 0 ≤ C)
    {CA : ℝ} {T k l m : ℕ}
    (hmn : m ≤ T + (k + 1))
    (hhead : k + 1 ≤ m)
    (hm : 9 * (T + (k + 1)) ≤ 10 * m)
    (hk : 20 * k ≤ 17 * (T + (k + 1)))
    (hheadL2 :
      (∑ y : ZMod (3 ^ (T + (k + 1))),
        (taoSection6HeadSubmass CA (T + (k + 1)) k l y) ^ 2) ≤
          (1 / 2 : ℝ) ^ l) :
    taoZModPowOscillation m (T + (k + 1))
        (taoSection6GatedSourceSubmass CA T k l) ^ 2 ≤
      (taoSection6TailDecayDelta C B (T + (k + 1))) ^ 2 *
        (((3 ^ (T + (k + 1)) : ℕ) : ℝ)) *
        (1 / 2 : ℝ) ^ l := by
  let tau : ZMod (3 ^ (T + (k + 1))) → ℝ := fun z =>
    (taoSection6AmbientTailPMF (k + 1) T l z).toReal
  have hsource :
      taoSection6GatedSourceSubmass CA T k l =
        taoZModRawConvolution
          (taoSection6HeadSubmass CA (T + (k + 1)) k l) tau := by
    funext x
    simpa [tau] using
      taoSection6GatedSourceSubmass_eq_rawConvolution CA T k l x
  rw [hsource]
  have htail : ∀ xi : ZMod (3 ^ (T + (k + 1))),
      ¬zmodThreePowMultiple
          (T + (k + 1)) (T + (k + 1) - m) xi →
        ‖ZMod.dft (fun x => ((tau x : ℝ) : ℂ)) xi‖ ≤
          taoSection6TailDecayDelta C B (T + (k + 1)) := by
    intro xi hxi
    simpa [tau, pmfComplexMass] using!
      hdecay.dft_taoSection6AmbientTailPMF_le
        hC hhead hm hk xi hxi
  have hcollision :=
    taoZModPowOscillation_rawConvolution_sq_le
      hmn
      (taoSection6HeadSubmass CA (T + (k + 1)) k l)
      tau
      (taoSection6TailDecayDelta_nonneg hC B (T + (k + 1)))
      htail
  calc
    taoZModPowOscillation m (T + (k + 1))
        (taoZModRawConvolution
          (taoSection6HeadSubmass CA (T + (k + 1)) k l)
          tau) ^ 2 ≤
      (taoSection6TailDecayDelta C B (T + (k + 1))) ^ 2 *
        (((3 ^ (T + (k + 1)) : ℕ) : ℝ)) *
        ∑ y : ZMod (3 ^ (T + (k + 1))),
          (taoSection6HeadSubmass CA (T + (k + 1)) k l y) ^ 2 :=
      hcollision
    _ ≤ (taoSection6TailDecayDelta C B (T + (k + 1))) ^ 2 *
        (((3 ^ (T + (k + 1)) : ℕ) : ℝ)) *
        (1 / 2 : ℝ) ^ l := by
      exact mul_le_mul_of_nonneg_left hheadL2
        (mul_nonneg (sq_nonneg _) (by positivity))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HeadEntropyScalar
section
namespace Erdos1135.Tao

noncomputable section

def taoSection6HeadEntropyExponent (CA : ℝ) : ℕ :=
  ⌈CA ^ 2 * Real.log 2⌉₊

def taoSection6HeadEntropyFactor (n l : ℕ) : ℝ :=
  ((3 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ l

private theorem one_div_two_pow_eq_exp_neg_log (l : ℕ) :
    (1 / 2 : ℝ) ^ l = Real.exp (-(l : ℝ) * Real.log 2) := by
  calc
    (1 / 2 : ℝ) ^ l = (1 / 2 : ℝ) ^ (l : ℝ) := by
      exact (Real.rpow_natCast (1 / 2 : ℝ) l).symm
    _ = Real.exp (Real.log (1 / 2 : ℝ) * (l : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ = Real.exp (-(l : ℝ) * Real.log 2) := by
      congr 1
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [Real.log_one, zero_sub]
      ring

theorem taoSection6HeadEntropyFactor_lt_exp
    {CA : ℝ} {n l : ℕ}
    (hl : taoCor63StarQ CA n < (l : ℝ)) :
    taoSection6HeadEntropyFactor n l <
      Real.exp (CA ^ 2 * Real.log (n : ℝ) * Real.log 2) := by
  have hlog_two_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt taoCor63_log_two_pos
  have hmul := mul_lt_mul_of_pos_right hl taoCor63_log_two_pos
  have hQ :
      taoCor63StarQ CA n * Real.log 2 =
        (n : ℝ) * Real.log 3 - CA ^ 2 * Real.log (n : ℝ) * Real.log 2 := by
    rw [taoCor63StarQ]
    field_simp [hlog_two_ne]
  have hexponent :
      (n : ℝ) * Real.log 3 - (l : ℝ) * Real.log 2 <
        CA ^ 2 * Real.log (n : ℝ) * Real.log 2 := by
    rw [hQ] at hmul
    linarith
  rw [taoSection6HeadEntropyFactor]
  rw [show ((3 ^ n : ℕ) : ℝ) = (3 : ℝ) ^ n by norm_num]
  rw [taoCor63_three_pow_eq_exp_log, one_div_two_pow_eq_exp_neg_log]
  rw [← Real.exp_add]
  exact Real.exp_lt_exp.mpr (by linarith)

theorem taoSection6HeadEntropyFactor_lt_pow
    {CA : ℝ} {n l : ℕ}
    (hn : 1 ≤ n)
    (hl : taoCor63StarQ CA n < (l : ℝ)) :
    taoSection6HeadEntropyFactor n l <
      (n : ℝ) ^ taoSection6HeadEntropyExponent CA := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_one
  have hceil :
      CA ^ 2 * Real.log 2 ≤ (taoSection6HeadEntropyExponent CA : ℝ) := by
    exact Nat.le_ceil _
  have hrpow :
      Real.rpow (n : ℝ) (CA ^ 2 * Real.log 2) ≤
        Real.rpow (n : ℝ) (taoSection6HeadEntropyExponent CA : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn_one hceil
  have hexp :
      Real.exp (CA ^ 2 * Real.log (n : ℝ) * Real.log 2) ≤
        (n : ℝ) ^ taoSection6HeadEntropyExponent CA := by
    calc
      Real.exp (CA ^ 2 * Real.log (n : ℝ) * Real.log 2) =
          Real.rpow (n : ℝ) (CA ^ 2 * Real.log 2) := by
        symm
        calc
          Real.rpow (n : ℝ) (CA ^ 2 * Real.log 2) =
              Real.exp (Real.log (n : ℝ) * (CA ^ 2 * Real.log 2)) :=
            Real.rpow_def_of_pos hn_pos _
          _ = Real.exp (CA ^ 2 * Real.log (n : ℝ) * Real.log 2) := by
            congr 1
            ring
      _ ≤ Real.rpow (n : ℝ) (taoSection6HeadEntropyExponent CA : ℝ) := hrpow
      _ = (n : ℝ) ^ taoSection6HeadEntropyExponent CA :=
        Real.rpow_natCast (n : ℝ) (taoSection6HeadEntropyExponent CA)
  exact (taoSection6HeadEntropyFactor_lt_exp hl).trans_le hexp

theorem taoSection6HeadGate_entropyFactor_lt_pow
    {CA : ℝ} {n k l : ℕ} {head : List ℕ+}
    (hn : 1 ≤ n)
    (hhead : taoSection6HeadGate CA n k l head) :
    taoSection6HeadEntropyFactor n l <
      (n : ℝ) ^ taoSection6HeadEntropyExponent CA := by
  apply taoSection6HeadEntropyFactor_lt_pow hn
  simpa [taoSection6HeadGate_weight hhead] using
    (taoSection6HeadGate_crossing hhead).2

end

end Erdos1135.Tao
end

-- Upstream module Erdos1135.Tao.Section6.FixedAmbientSlice
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6FixedAmbientGate
    (CA : ℝ) (n k l : ℕ) (full : List ℕ+) : Prop :=
  full.length = n ∧
    taoSection6HeadGate CA n k l (full.take (k + 1))

noncomputable def taoSection6FixedAmbientPMF
    (CA : ℝ) (n k l : ℕ) : PMF (Option (ZMod (3 ^ n))) :=
  taoGatedOptionPMF
    (geom2PNatListPMF n)
    (taoSection6FixedAmbientGate CA n k l)
    (taoSection7OffsetZMod n)

noncomputable def taoSection6FixedAmbientSubmass
    (CA : ℝ) (n k l : ℕ) (x : ZMod (3 ^ n)) : ℝ :=
  (taoSection6FixedAmbientPMF CA n k l (some x)).toReal

theorem taoSection6FixedAmbientPMF_add_eq_gatedSourcePMF
    (CA : ℝ) (T k l : ℕ) :
    taoSection6FixedAmbientPMF CA (T + (k + 1)) k l =
      taoSection6GatedSourcePMF CA T k l := by
  apply PMF.ext
  intro y
  unfold taoSection6FixedAmbientPMF taoSection6GatedSourcePMF
  unfold taoGatedOptionPMF
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro full
  by_cases hlength : full.length = T + (k + 1)
  · by_cases hgate :
        taoSection6HeadGate CA (T + (k + 1)) k l
          (full.take (k + 1))
    · simp [taoSection6FixedAmbientGate, taoGatedOptionKey, hlength, hgate]
    · simp [taoSection6FixedAmbientGate, taoGatedOptionKey, hlength, hgate]
  · have hzero : geom2PNatListPMF (T + (k + 1)) full = 0 :=
      geom2PNatListPMF_apply_eq_zero_of_length_ne _ _ hlength
    simp [hzero]

theorem taoSection6FixedAmbientSubmass_add_eq_gatedSourceSubmass
    (CA : ℝ) (T k l : ℕ) (x : ZMod (3 ^ (T + (k + 1)))) :
    taoSection6FixedAmbientSubmass CA (T + (k + 1)) k l x =
      taoSection6GatedSourceSubmass CA T k l x := by
  unfold taoSection6FixedAmbientSubmass taoSection6GatedSourceSubmass
  rw [taoSection6FixedAmbientPMF_add_eq_gatedSourcePMF]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.GatePartition
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

abbrev taoSection6LocalGateIndex (n : ℕ) := Fin n × Fin (2 * n)

noncomputable def taoSection6LocalGate
    (CA : ℝ) (n : ℕ) (i : taoSection6LocalGateIndex n)
    (full : List ℕ+) : Prop :=
  taoSection6FixedAmbientGate CA n i.1 i.2 full

noncomputable def taoSection6LocalUnionGate
    (CA : ℝ) (n : ℕ) (full : List ℕ+) : Prop :=
  ∃ i : taoSection6LocalGateIndex n, taoSection6LocalGate CA n i full

noncomputable def taoSection6LocalUnionSubmass
    (CA : ℝ) (n : ℕ) (y : ZMod (3 ^ n)) : ℝ :=
  taoGatedSubmass
    (geom2PNatListPMF n)
    (taoSection6LocalUnionGate CA n)
    (taoSection7OffsetZMod n)
    y

theorem taoSection6FixedAmbientGate_prefixCrossing
    {CA : ℝ} {n k l : ℕ} {full : List ℕ+}
    (hgate : taoSection6FixedAmbientGate CA n k l full) :
    taoSection6PrefixCrossing (taoCor63StarQ CA n) full k := by
  have hlength : full.length = n := hgate.1
  have hhead := hgate.2
  have hheadLength := taoSection6HeadGate_length hhead
  have hk : k < full.length := by
    rw [List.length_take] at hheadLength
    omega
  have hcross := taoSection6HeadGate_crossing hhead
  refine ⟨hk, ?_, ?_⟩
  · simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k)] using hcross.1
  · exact hcross.2

theorem taoSection6LocalGate_index_eq
    {CA : ℝ} {n : ℕ} {i j : taoSection6LocalGateIndex n}
    {full : List ℕ+}
    (hi : taoSection6LocalGate CA n i full)
    (hj : taoSection6LocalGate CA n j full) :
    i = j := by
  have hki := taoSection6FixedAmbientGate_prefixCrossing hi
  have hkj := taoSection6FixedAmbientGate_prefixCrossing hj
  have hk : (i.1 : ℕ) = (j.1 : ℕ) := taoSection6PrefixCrossing.eq hki hkj
  have hwi := taoSection6HeadGate_weight hi.2
  have hwj := taoSection6HeadGate_weight hj.2
  have hl : (i.2 : ℕ) = (j.2 : ℕ) := by
    rw [← hwi, ← hwj, hk]
  exact Prod.ext (Fin.ext hk) (Fin.ext hl)

theorem taoSection6LocalGate_disjoint
    {CA : ℝ} {n : ℕ} {i j : taoSection6LocalGateIndex n}
    (hij : i ≠ j) (full : List ℕ+) :
    ¬ (taoSection6LocalGate CA n i full ∧
      taoSection6LocalGate CA n j full) := by
  rintro ⟨hi, hj⟩
  exact hij (taoSection6LocalGate_index_eq hi hj)

theorem taoSection6FixedAmbientSubmass_eq_gatedSubmass
    (CA : ℝ) (n k l : ℕ) (y : ZMod (3 ^ n)) :
    taoSection6FixedAmbientSubmass CA n k l y =
      taoGatedSubmass
        (geom2PNatListPMF n)
        (taoSection6FixedAmbientGate CA n k l)
        (taoSection7OffsetZMod n) y :=
  rfl

theorem taoSection6LocalUnionSubmass_eq_sum
    (CA : ℝ) (n : ℕ) (y : ZMod (3 ^ n)) :
    taoSection6LocalUnionSubmass CA n y =
      ∑ i : taoSection6LocalGateIndex n,
        taoSection6FixedAmbientSubmass CA n i.1 i.2 y := by
  have hunion :
      taoSection6LocalUnionGate CA n =
        fun full => ∃ i ∈ (Finset.univ : Finset (taoSection6LocalGateIndex n)),
          taoSection6LocalGate CA n i full := by
    funext full
    apply propext
    simp [taoSection6LocalUnionGate]
  unfold taoSection6LocalUnionSubmass
  rw [hunion]
  calc
    taoGatedSubmass
        (geom2PNatListPMF n)
        (fun full => ∃ i ∈ (Finset.univ : Finset (taoSection6LocalGateIndex n)),
          taoSection6LocalGate CA n i full)
        (taoSection7OffsetZMod n) y =
      ∑ i ∈ (Finset.univ : Finset (taoSection6LocalGateIndex n)),
        taoGatedSubmass (geom2PNatListPMF n)
          (taoSection6LocalGate CA n i) (taoSection7OffsetZMod n) y := by
      apply taoGatedSubmass_finset_union_eq_sum
      intro i hi j hj hij full hifull hjfull
      exact (taoSection6LocalGate_disjoint hij full) ⟨hifull, hjfull⟩
    _ = ∑ i : taoSection6LocalGateIndex n,
        taoSection6FixedAmbientSubmass CA n i.1 i.2 y := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (taoSection6FixedAmbientSubmass_eq_gatedSubmass
        CA n i.1 i.2 y).symm

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.EventAggregation
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection6GlobalFailureMass (CA : ℝ) (n : ℕ) : ℝ :=
  ((geom2PNatListPMF n).toOuterMeasure
    {full | ¬ taoSection6GlobalTypical CA n full}).toReal

theorem taoSection6GlobalFailureMass_eq_rejectedMass
    (CA : ℝ) (n : ℕ) :
    taoSection6GlobalFailureMass CA n =
      taoGatedRejectedMass
        (geom2PNatListPMF n)
        (taoSection6GlobalTypical CA n)
        (taoSection7OffsetZMod n) := by
  unfold taoSection6GlobalFailureMass
  rw [taoGatedRejectedMass_eq_toOuterMeasure]

theorem syracFineScaleOscillation_le_localUnion_add_two_rejected
    (CA : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    syracFineScaleOscillation m n ≤
      taoZModPowOscillation m n (taoSection6LocalUnionSubmass CA n) +
        2 * taoGatedRejectedMass
          (geom2PNatListPMF n)
          (taoSection6LocalUnionGate CA n)
          (taoSection7OffsetZMod n) := by
  unfold syracFineScaleOscillation syracPMFMassVector
  rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod]
  exact taoZModPowOscillation_map_le_gated_add_two_rejected
    (geom2PNatListPMF n) (taoSection6LocalUnionGate CA n) hmn
      (taoSection7OffsetZMod n)

theorem taoSection6LocalUnionOscillation_le_sum_sum
    (CA : ℝ) (m n : ℕ) :
    taoZModPowOscillation m n (taoSection6LocalUnionSubmass CA n) ≤
      ∑ k : Fin n, ∑ l : Fin (2 * n),
        taoZModPowOscillation m n
          (taoSection6FixedAmbientSubmass CA n k l) := by
  calc
    taoZModPowOscillation m n (taoSection6LocalUnionSubmass CA n) =
        taoZModPowOscillation m n
          (fun y => ∑ i : taoSection6LocalGateIndex n,
            taoSection6FixedAmbientSubmass CA n i.1 i.2 y) := by
              congr 1
              funext y
              exact taoSection6LocalUnionSubmass_eq_sum CA n y
    _ ≤ ∑ i : taoSection6LocalGateIndex n,
        taoZModPowOscillation m n
          (taoSection6FixedAmbientSubmass CA n i.1 i.2) :=
      taoZModPowOscillation_sum_le_sum m n
        (fun i : taoSection6LocalGateIndex n =>
          taoSection6FixedAmbientSubmass CA n i.1 i.2)
    _ = ∑ k : Fin n, ∑ l : Fin (2 * n),
        taoZModPowOscillation m n
          (taoSection6FixedAmbientSubmass CA n k l) :=
      Fintype.sum_prod_type _

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.Geom2IntervalConcentration
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem geom2PNatListPMF_map_drop_eq (K N : ℕ) :
    (geom2PNatListPMF (K + N)).map (fun full => full.drop K) =
      geom2PNatListPMF N :=
  geom2PNatListPMF_map_drop_low_eq K N

theorem geom2PNatListPMF_map_drop_take_eq_of_add_le
    {i r n : ℕ} (h : i + r ≤ n) :
    (geom2PNatListPMF n).map
        (fun full => (full.drop i).take r) =
      geom2PNatListPMF r := by
  have hi : i ≤ n := le_trans (Nat.le_add_right i r) h
  have hr : r ≤ n - i := Nat.le_sub_of_add_le (by omega)
  calc
    (geom2PNatListPMF n).map (fun full => (full.drop i).take r) =
        ((geom2PNatListPMF n).map (fun full => full.drop i)).map
          (fun block => block.take r) := by
            rw [PMF.map_comp]
            rfl
    _ = ((geom2PNatListPMF (i + (n - i))).map
          (fun full => full.drop i)).map (fun block => block.take r) := by
            rw [Nat.add_sub_of_le hi]
    _ = (geom2PNatListPMF (n - i)).map (fun block => block.take r) := by
      rw [geom2PNatListPMF_map_drop_eq]
    _ = geom2PNatListPMF r := geom2PNatListPMF_map_take_low_eq_of_le hr

noncomputable def taoSection6BlockFailureMass
    (CA : ℝ) (n r : ℕ) : ℝ :=
  ((geom2PNatListPMF r).toOuterMeasure
    {block | taoCor63PrefixError CA n r <
      |taoGeom2CenteredListWeight block|}).toReal

theorem taoSection6BlockFailureMass_le_min
    {CA : ℝ} {n r : ℕ} (hr : 0 < r)
    (herror : 0 < taoCor63PrefixError CA n r) :
    taoSection6BlockFailureMass CA n r ≤
      2 * Real.exp
        (-min
          (taoCor63PrefixError CA n r ^ 2 / (32 * (r : ℝ)))
          (taoCor63PrefixError CA n r / 8)) := by
  unfold taoSection6BlockFailureMass
  exact geom2PNatListPMF_centeredWeight_absTail_le_min hr herror

theorem taoSection6BlockFailureMass_le_exp
    {CA : ℝ} (hCA : 4 ≤ CA) {n r : ℕ} (hn : 2 ≤ n)
    (hr : 0 < r) :
    taoSection6BlockFailureMass CA n r ≤
      2 * Real.exp (-(CA * Real.log (n : ℝ) / 8)) := by
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let s : ℝ := Real.sqrt ((r : ℝ) * Real.log (n : ℝ))
  let lambda : ℝ := taoCor63PrefixError CA n r
  have hCA0 : 0 ≤ CA := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = (r : ℝ) * Real.log (n : ℝ) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    positivity
  have hlambda : lambda = CA * (s + Real.log (n : ℝ)) := by
    rfl
  have hlambda0 : 0 < lambda := by
    rw [hlambda]
    positivity
  have hlambdaLower : CA * s ≤ lambda := by
    rw [hlambda]
    nlinarith [mul_nonneg hCA0 hlog.le]
  have hlambdaSq : (CA * s) ^ 2 ≤ lambda ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCA0 hs0) hlambdaLower 2
  have hCAsq : 4 * CA ≤ CA ^ 2 := by nlinarith
  have hbase :
      4 * CA * ((r : ℝ) * Real.log (n : ℝ)) ≤ (CA * s) ^ 2 := by
    calc
      4 * CA * ((r : ℝ) * Real.log (n : ℝ)) ≤
          CA ^ 2 * ((r : ℝ) * Real.log (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hCAsq
          (mul_nonneg hrR.le hlog.le)
      _ = (CA * s) ^ 2 := by
        rw [mul_pow, hsSq]
  have hquadratic : CA * Real.log (n : ℝ) / 8 ≤
      lambda ^ 2 / (32 * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8)
      (by positivity : (0 : ℝ) < 32 * r)]
    nlinarith [hbase.trans hlambdaSq]
  have hlinear : CA * Real.log (n : ℝ) / 8 ≤ lambda / 8 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8)
      (by norm_num : (0 : ℝ) < 8)]
    rw [hlambda]
    nlinarith [mul_nonneg hCA0 hs0]
  have hmin : CA * Real.log (n : ℝ) / 8 ≤
      min (lambda ^ 2 / (32 * (r : ℝ))) (lambda / 8) :=
    le_min hquadratic hlinear
  calc
    taoSection6BlockFailureMass CA n r ≤
        2 * Real.exp
          (-min (lambda ^ 2 / (32 * (r : ℝ))) (lambda / 8)) := by
      simpa [lambda] using taoSection6BlockFailureMass_le_min hr hlambda0
    _ ≤ 2 * Real.exp (-(CA * Real.log (n : ℝ) / 8)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by linarith)

abbrev taoSection6IntervalIndex (n : ℕ) :=
  Σ q : Fin n, Fin (n - q.1)

namespace taoSection6IntervalIndex

def width {n : ℕ} (u : taoSection6IntervalIndex n) : ℕ := u.1.1 + 1

def start {n : ℕ} (u : taoSection6IntervalIndex n) : ℕ := u.2.1

def block {n : ℕ} (u : taoSection6IntervalIndex n)
    (full : List ℕ+) : List ℕ+ :=
  (full.drop u.start).take u.width

theorem start_add_width_le {n : ℕ} (u : taoSection6IntervalIndex n) :
    u.start + u.width ≤ n := by
  have hq := u.1.2
  have hs := u.2.2
  dsimp [start, width] at *
  omega

theorem width_pos {n : ℕ} (u : taoSection6IntervalIndex n) :
    0 < u.width := by
  simp [width]

end taoSection6IntervalIndex

theorem taoGeom2CenteredListWeight_drop_take
    {full : List ℕ+} {i r n : ℕ} (hlen : full.length = n)
    (hir : i + r ≤ n) :
    taoGeom2CenteredListWeight ((full.drop i).take r) =
      ((taoSection6IntervalWeight full i (i + r) : ℕ) : ℝ) -
        2 * (r : ℝ) := by
  have hi : i ≤ full.length := by omega
  have hr : r ≤ (full.drop i).length := by
    simp [List.length_drop, hlen]
    omega
  have hweight :
      taoTupleWeight ((full.drop i).take r) =
        taoSection6IntervalWeight full i (i + r) := by
    unfold taoTupleWeight taoSection6IntervalWeight
    rw [Nat.add_sub_cancel_left]
    rw [List.bind_eq_flatMap]
    rw [show (fun a : ℕ => a) = id by rfl, List.map_id]
    change
      (List.flatMap (fun a : ℕ+ => [(a : ℕ)])
        ((full.drop i).take r)).sum = _
    rw [← List.map_eq_flatMap]
  unfold taoGeom2CenteredListWeight
  rw [hweight]
  rw [List.length_take_of_le hr]

noncomputable def taoSection6IntervalBad
    (CA : ℝ) (n : ℕ) (u : taoSection6IntervalIndex n)
    (full : List ℕ+) : Prop :=
  taoCor63PrefixError CA n u.width <
    |taoGeom2CenteredListWeight (u.block full)|

theorem geom2PNatListPMF_map_intervalBlock_eq
    {n : ℕ} (u : taoSection6IntervalIndex n) :
    (geom2PNatListPMF n).map u.block =
      geom2PNatListPMF u.width := by
  exact geom2PNatListPMF_map_drop_take_eq_of_add_le u.start_add_width_le

theorem taoSection6IntervalBad_outerMeasure_toReal
    (CA : ℝ) {n : ℕ} (u : taoSection6IntervalIndex n) :
    ((geom2PNatListPMF n).toOuterMeasure
        {full | taoSection6IntervalBad CA n u full}).toReal =
      taoSection6BlockFailureMass CA n u.width := by
  unfold taoSection6BlockFailureMass taoSection6IntervalBad
  rw [← geom2PNatListPMF_map_intervalBlock_eq u]
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem geom2PNatListPMF_wrongLength_outerMeasure_zero (n : ℕ) :
    (geom2PNatListPMF n).toOuterMeasure
        {full : List ℕ+ | full.length ≠ n} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  rw [Set.disjoint_left]
  intro full hsupport hlength
  have hne : geom2PNatListPMF n full ≠ 0 :=
    ((geom2PNatListPMF n).mem_support_iff full).mp hsupport
  exact hne (geom2PNatListPMF_apply_eq_zero_of_length_ne n full hlength)

theorem taoSection6GlobalTypical_compl_subset
    (CA : ℝ) (n : ℕ) :
    {full | ¬ taoSection6GlobalTypical CA n full} ⊆
      {full : List ℕ+ | full.length ≠ n} ∪
        ⋃ u : taoSection6IntervalIndex n,
          {full | taoSection6IntervalBad CA n u full} := by
  intro full hfail
  by_cases hlen : full.length = n
  · right
    have hntyp : ¬ taoCor63StarInclusiveTypical CA n full := by
      intro htyp
      exact hfail ⟨hlen, htyp⟩
    simp only [taoCor63StarInclusiveTypical] at hntyp
    push Not at hntyp
    obtain ⟨i, j, hij, hj, hbad⟩ := hntyp
    let r : ℕ := j - i
    have hr : 0 < r := Nat.sub_pos_of_lt hij
    have hir : i + r = j := Nat.add_sub_of_le hij.le
    let q : Fin n := ⟨r - 1, by omega⟩
    let s : Fin (n - q.1) := ⟨i, by
      dsimp [q]
      omega⟩
    let u : taoSection6IntervalIndex n := ⟨q, s⟩
    apply Set.mem_iUnion.mpr
    refine ⟨u, ?_⟩
    have huwidth : u.width = r := by
      dsimp [u, q, taoSection6IntervalIndex.width]
      omega
    have hustart : u.start = i := by rfl
    change taoCor63PrefixError CA n u.width <
      |taoGeom2CenteredListWeight (u.block full)|
    rw [huwidth]
    rw [show u.block full = (full.drop i).take r by
      simp [taoSection6IntervalIndex.block, hustart, huwidth]]
    rw [taoGeom2CenteredListWeight_drop_take hlen (by omega)]
    simpa [taoCor63PrefixError,
      Real.sqrt_mul (show 0 ≤ (r : ℝ) by positivity), r, hir] using hbad
  · exact Set.mem_union_left _ hlen

theorem taoSection6GlobalFailureMass_le_intervalSum
    (CA : ℝ) (n : ℕ) :
    taoSection6GlobalFailureMass CA n ≤
      ∑ u : taoSection6IntervalIndex n,
        taoSection6BlockFailureMass CA n u.width := by
  let p := geom2PNatListPMF n
  let Wrong : Set (List ℕ+) := {full | full.length ≠ n}
  let Bad : taoSection6IntervalIndex n → Set (List ℕ+) :=
    fun u => {full | taoSection6IntervalBad CA n u full}
  have hnative :
      p.toOuterMeasure {full | ¬ taoSection6GlobalTypical CA n full} ≤
        ∑ u : taoSection6IntervalIndex n, p.toOuterMeasure (Bad u) := by
    calc
      p.toOuterMeasure {full | ¬ taoSection6GlobalTypical CA n full} ≤
          p.toOuterMeasure (Wrong ∪ ⋃ u, Bad u) :=
        p.toOuterMeasure.mono (by
          simpa [p, Wrong, Bad] using
            taoSection6GlobalTypical_compl_subset CA n)
      _ ≤ p.toOuterMeasure Wrong + p.toOuterMeasure (⋃ u, Bad u) :=
        MeasureTheory.measure_union_le _ _
      _ = p.toOuterMeasure (⋃ u, Bad u) := by
        rw [show p.toOuterMeasure Wrong = 0 by
          simpa [p, Wrong] using
            geom2PNatListPMF_wrongLength_outerMeasure_zero n]
        simp
      _ ≤ ∑ u : taoSection6IntervalIndex n, p.toOuterMeasure (Bad u) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
  have htermfinite (u : taoSection6IntervalIndex n) :
      p.toOuterMeasure (Bad u) ≠ ⊤ := by
    apply ne_of_lt
    calc
      p.toOuterMeasure (Bad u) ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (p.toOuterMeasure_apply_eq_one_iff Set.univ).2
        (Set.subset_univ _)
      _ < ⊤ := ENNReal.one_lt_top
  have hfinite :
      (∑ u : taoSection6IntervalIndex n, p.toOuterMeasure (Bad u)) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro u hu
    exact htermfinite u
  have hreal := ENNReal.toReal_mono hfinite hnative
  have hsumReal :
      (∑ u : taoSection6IntervalIndex n, p.toOuterMeasure (Bad u)).toReal =
        ∑ u : taoSection6IntervalIndex n,
          (p.toOuterMeasure (Bad u)).toReal := by
    rw [ENNReal.toReal_sum]
    intro u hu
    exact htermfinite u
  rw [hsumReal] at hreal
  unfold taoSection6GlobalFailureMass
  calc
    ((geom2PNatListPMF n).toOuterMeasure
        {full | ¬ taoSection6GlobalTypical CA n full}).toReal ≤
      ∑ u : taoSection6IntervalIndex n,
        (p.toOuterMeasure (Bad u)).toReal := by
          simpa [ENNReal.toReal_sum] using hreal
    _ = ∑ u : taoSection6IntervalIndex n,
        taoSection6BlockFailureMass CA n u.width := by
      apply Finset.sum_congr rfl
      intro u hu
      simpa [p, Bad] using taoSection6IntervalBad_outerMeasure_toReal CA u

theorem taoSection6IntervalIndex_card_le_sq (n : ℕ) :
    Fintype.card (taoSection6IntervalIndex n) ≤ n ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    ∑ q : Fin n, (n - q.1) ≤ ∑ _q : Fin n, n := by
      apply Finset.sum_le_sum
      intro q hq
      omega
    _ = n ^ 2 := by simp [pow_two]

theorem taoSection6GlobalFailureMass_le_sq_mul_exp
    {CA : ℝ} (hCA : 4 ≤ CA) {n : ℕ} (hn : 2 ≤ n) :
    taoSection6GlobalFailureMass CA n ≤
      (n : ℝ) ^ 2 * (2 * Real.exp (-(CA * Real.log (n : ℝ) / 8))) := by
  let B : ℝ := 2 * Real.exp (-(CA * Real.log (n : ℝ) / 8))
  have hcard :
      ((Fintype.card (taoSection6IntervalIndex n) : ℕ) : ℝ) ≤
        (n : ℝ) ^ 2 := by
    exact_mod_cast taoSection6IntervalIndex_card_le_sq n
  calc
    taoSection6GlobalFailureMass CA n ≤
        ∑ u : taoSection6IntervalIndex n,
          taoSection6BlockFailureMass CA n u.width :=
      taoSection6GlobalFailureMass_le_intervalSum CA n
    _ ≤ ∑ _u : taoSection6IntervalIndex n, B := by
      apply Finset.sum_le_sum
      intro u hu
      exact taoSection6BlockFailureMass_le_exp hCA hn u.width_pos
    _ = ((Fintype.card (taoSection6IntervalIndex n) : ℕ) : ℝ) * B := by
      simp
    _ ≤ (n : ℝ) ^ 2 * B :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n : ℝ) ^ 2 *
        (2 * Real.exp (-(CA * Real.log (n : ℝ) / 8))) := rfl

theorem taoSection6GlobalFailureMass_le_inv_pow
    (A : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    taoSection6GlobalFailureMass (8 * ((A : ℝ) + 4)) n ≤
      1 / (n : ℝ) ^ (A + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hCA : (4 : ℝ) ≤ 8 * ((A : ℝ) + 4) := by nlinarith
  have hexp :
      Real.exp
          (-((8 * ((A : ℝ) + 4)) * Real.log (n : ℝ) / 8)) =
        1 / (n : ℝ) ^ (A + 4) := by
    rw [show
      -((8 * ((A : ℝ) + 4)) * Real.log (n : ℝ) / 8) =
        -(((A + 4 : ℕ) : ℝ) * Real.log (n : ℝ)) by
          push_cast
          ring]
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnR]
    simp [one_div]
  have hpow4 : (0 : ℝ) < (n : ℝ) ^ (A + 4) := pow_pos hnR _
  have hpow1 : (0 : ℝ) < (n : ℝ) ^ (A + 1) := pow_pos hnR _
  have hpowSplit :
      (n : ℝ) ^ (A + 4) =
        (n : ℝ) ^ (A + 1) * (n : ℝ) ^ 3 := by
    rw [show A + 4 = (A + 1) + 3 by omega, pow_add]
  calc
    taoSection6GlobalFailureMass (8 * ((A : ℝ) + 4)) n ≤
        (n : ℝ) ^ 2 *
          (2 * Real.exp
            (-((8 * ((A : ℝ) + 4)) * Real.log (n : ℝ) / 8))) :=
      taoSection6GlobalFailureMass_le_sq_mul_exp hCA hn
    _ = (2 * (n : ℝ) ^ 2) / (n : ℝ) ^ (A + 4) := by
      rw [hexp]
      ring
    _ ≤ 1 / (n : ℝ) ^ (A + 1) := by
      rw [div_le_div_iff₀ hpow4 hpow1]
      have hnTwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hbase : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (n : ℝ)]
      calc
        (2 * (n : ℝ) ^ 2) * (n : ℝ) ^ (A + 1) =
            (n : ℝ) ^ (A + 1) * (2 * (n : ℝ) ^ 2) := by ring
        _ ≤ (n : ℝ) ^ (A + 1) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hbase hpow1.le
        _ = 1 * (n : ℝ) ^ (A + 4) := by rw [hpowSplit]; ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HighRegimeMixing
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection6_box_mul_div_pow_eq
    (A n : ℕ) (D : ℝ) (hn : 1 ≤ n) :
    (((n * (2 * n) : ℕ) : ℝ) *
        (D / (n : ℝ) ^ (A + 3))) =
      (2 * D) / (n : ℝ) ^ (A + 1) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show A + 3 = (A + 1) + 2 by omega, pow_add]
  push_cast
  field_simp [hnR]

theorem taoSection6FixedAmbientOscillation_sum_le
    {CA D : ℝ} {A n m : ℕ} (hn : 1 ≤ n)
    (hslice : ∀ k : Fin n, ∀ l : Fin (2 * n),
      taoZModPowOscillation m n
          (taoSection6FixedAmbientSubmass CA n k l) ≤
        D / (n : ℝ) ^ (A + 3)) :
    (∑ k : Fin n, ∑ l : Fin (2 * n),
      taoZModPowOscillation m n
        (taoSection6FixedAmbientSubmass CA n k l)) ≤
      (2 * D) / (n : ℝ) ^ (A + 1) := by
  let B : ℝ := D / (n : ℝ) ^ (A + 3)
  calc
    (∑ k : Fin n, ∑ l : Fin (2 * n),
        taoZModPowOscillation m n
          (taoSection6FixedAmbientSubmass CA n k l)) ≤
        ∑ _k : Fin n, ∑ _l : Fin (2 * n), B := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      exact hslice k l
    _ = (((n * (2 * n) : ℕ) : ℝ) * B) := by
      simp [Nat.cast_mul]
      ring
    _ = (2 * D) / (n : ℝ) ^ (A + 1) := by
      exact taoSection6_box_mul_div_pow_eq A n D hn

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.InversePowerTail
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem sum_Ico_one_div_succ_sq_le_sub
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ r ∈ Finset.Ico m n,
      1 / (((r + 1 : ℕ) : ℝ) ^ 2)) ≤
      1 / (m : ℝ) - 1 / (n : ℝ) := by
  rw [Finset.sum_Ico_add'
    (fun k : ℕ => 1 / (k : ℝ) ^ 2) m n 1]
  rw [Finset.Ico_add_one_add_one_eq_Ioc]
  simpa only [one_div] using
    (sum_Ioc_inv_sq_le_sub (α := ℝ) (Nat.ne_of_gt hm) hmn)

theorem sum_Ico_one_div_succ_pow_le
    {A m n : ℕ} (hA : 0 < A) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ r ∈ Finset.Ico m n,
      1 / (((r + 1 : ℕ) : ℝ) ^ (A + 1))) ≤
      1 / (m : ℝ) ^ A := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hA)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpoint : ∀ r ∈ Finset.Ico m n,
      1 / (((r + 1 : ℕ) : ℝ) ^ (B + 1 + 1)) ≤
        (1 / (m : ℝ) ^ B) *
          (1 / (((r + 1 : ℕ) : ℝ) ^ 2)) := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hmr : m ≤ r + 1 := hr.1.trans (Nat.le_succ r)
    have hmrR : (m : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast hmr
    have hpow : (m : ℝ) ^ B ≤ ((r + 1 : ℕ) : ℝ) ^ B :=
      pow_le_pow_left₀ hmR.le hmrR B
    have hinv : 1 / (((r + 1 : ℕ) : ℝ) ^ B) ≤
        1 / (m : ℝ) ^ B :=
      one_div_le_one_div_of_le (pow_pos hmR B) hpow
    calc
      1 / (((r + 1 : ℕ) : ℝ) ^ (B + 1 + 1)) =
          (1 / (((r + 1 : ℕ) : ℝ) ^ B)) *
            (1 / (((r + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [show B + 1 + 1 = B + 2 by omega, pow_add]
        ring
      _ ≤ (1 / (m : ℝ) ^ B) *
          (1 / (((r + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
  calc
    (∑ r ∈ Finset.Ico m n,
        1 / (((r + 1 : ℕ) : ℝ) ^ (B + 1 + 1))) ≤
        ∑ r ∈ Finset.Ico m n,
          (1 / (m : ℝ) ^ B) *
            (1 / (((r + 1 : ℕ) : ℝ) ^ 2)) := by
      exact Finset.sum_le_sum hpoint
    _ = (1 / (m : ℝ) ^ B) *
        (∑ r ∈ Finset.Ico m n,
          1 / (((r + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
    _ ≤ (1 / (m : ℝ) ^ B) *
        (1 / (m : ℝ) - 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (sum_Ico_one_div_succ_sq_le_sub hm hmn) (by positivity)
    _ ≤ (1 / (m : ℝ) ^ B) * (1 / (m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sub_le_self _ (by positivity)
      · positivity
    _ = 1 / (m : ℝ) ^ (B + 1) := by
      rw [pow_succ]
      ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.GlobalOscillationBound
section
open scoped BigOperators

open scoped ZMod

namespace Erdos1135

namespace Tao

noncomputable section

theorem syracFineScaleOscillation_le_two
    {m n : ℕ} (hmn : m ≤ n) :
    syracFineScaleOscillation m n ≤ 2 := by
  have hmass :
      (∑ y : ZMod (3 ^ n), |syracPMFMassVector n y|) = 1 := by
    classical
    calc
      (∑ y : ZMod (3 ^ n), |syracPMFMassVector n y|) =
          ∑ y : ZMod (3 ^ n), (syracPMF n y).toReal := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [syracPMFMassVector,
          abs_of_nonneg ENNReal.toReal_nonneg]
      _ = 1 := pmf_sum_toReal (syracPMF n)
  calc
    syracFineScaleOscillation m n =
        taoZModPowOscillation m n (syracPMFMassVector n) := rfl
    _ ≤ 2 * ∑ y : ZMod (3 ^ n), |syracPMFMassVector n y| :=
      taoZModPowOscillation_le_two_mul_sum_abs hmn _
    _ = 2 := by rw [hmass, mul_one]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.AdjacentTelescope
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem syracFineScaleOscillation_le_sum_adjacent
    {m n : ℕ} (hmn : m ≤ n) :
    syracFineScaleOscillation m n ≤
      ∑ r ∈ Finset.Ico m n,
        syracFineScaleOscillation r (r + 1) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      simp
  | succ n hmn ih =>
      calc
        syracFineScaleOscillation m (n + 1) ≤
            syracFineScaleOscillation m n +
              syracFineScaleOscillation n (n + 1) :=
          syracFineScaleOscillation_succ_le_add hmn
        _ ≤ (∑ r ∈ Finset.Ico m n,
              syracFineScaleOscillation r (r + 1)) +
              syracFineScaleOscillation n (n + 1) := add_le_add ih (le_refl _)
        _ = ∑ r ∈ Finset.Ico m (n + 1),
              syracFineScaleOscillation r (r + 1) := by
          rw [Finset.sum_Ico_succ_top hmn]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.HighRegimeAllScale
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

theorem syracFineScaleOscillation_le_of_adjacent_inverse_power
    {A m n : ℕ} {C : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hadj : ∀ r ∈ Finset.Ico m n,
      syracFineScaleOscillation r (r + 1) ≤
        C / (((r + 1 : ℕ) : ℝ) ^ (A + 1))) :
    syracFineScaleOscillation m n ≤ C / (m : ℝ) ^ A := by
  calc
    syracFineScaleOscillation m n ≤
        ∑ r ∈ Finset.Ico m n,
          syracFineScaleOscillation r (r + 1) :=
      syracFineScaleOscillation_le_sum_adjacent hmn
    _ ≤ ∑ r ∈ Finset.Ico m n,
        C / (((r + 1 : ℕ) : ℝ) ^ (A + 1)) := by
      exact Finset.sum_le_sum hadj
    _ = C * (∑ r ∈ Finset.Ico m n,
        1 / (((r + 1 : ℕ) : ℝ) ^ (A + 1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ ≤ C * (1 / (m : ℝ) ^ A) :=
      mul_le_mul_of_nonneg_left
        (sum_Ico_one_div_succ_pow_le hA hm hmn) hC
    _ = C / (m : ℝ) ^ A := by ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Section6.Prop114Assembly
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem syracFineScaleMixingAt_of_large_and_global
    {A M0 : ℕ} {C : ℝ}
    (hlarge : ∀ n m : ℕ, M0 ≤ m → m ≤ n →
      syracFineScaleOscillation m n ≤ C / (m : ℝ) ^ A) :
    syracFineScaleMixingAt A
      (max C (2 * (M0 : ℝ) ^ A)) := by
  intro n m hm hmn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) ^ A := pow_pos hmR A
  by_cases hcut : M0 ≤ m
  · exact (hlarge n m hcut hmn).trans
      (div_le_div_of_nonneg_right
        (le_max_left C (2 * (M0 : ℝ) ^ A)) hden.le)
  · have hmM0 : m ≤ M0 := (Nat.lt_of_not_ge hcut).le
    have hmM0R : (m : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hmM0
    have hpow : (m : ℝ) ^ A ≤ (M0 : ℝ) ^ A :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hmM0R A
    have hscaled : 2 * (m : ℝ) ^ A ≤ 2 * (M0 : ℝ) ^ A :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    exact (syracFineScaleOscillation_le_two hmn).trans <|
      (le_div_iff₀ hden).2 <|
        hscaled.trans (le_max_right C (2 * (M0 : ℝ) ^ A))

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Syracuse.TruncatedValuationTV
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def shortValuationLists (n M : ℕ) : Finset (List ℕ+) := by
  classical
  exact Finset.univ.image
    (BoundedValuationTuple.toList (n := n) (M := M))

theorem mem_shortValuationLists_iff {n M : ℕ} {as : List ℕ+} :
    as ∈ shortValuationLists n M ↔
      ∃ v : BoundedValuationTuple n M,
        as = BoundedValuationTuple.toList v := by
  classical
  simp [shortValuationLists, eq_comm]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.TargetCounting
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open Filter

def oddSyracuseLogTimeOneSet (Csyr : ℝ) : Set ℕ :=
  {N : ℕ | 0 < N ∧ Odd N ∧ ∃ m : ℕ,
    (m : ℝ) ≤ Csyr * Real.log (N : ℝ) ∧
      (Tao.syracuse^[m]) N = 1}

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.A5SupportedTargetCounting
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem finset_card_le_natCount_of_subset_range
    {S : Finset ℕ} {A : Set ℕ} {X : ℕ}
    (hX : S ⊆ Finset.range X) (hA : ↑S ⊆ A) :
    S.card ≤ Terras.natCount A X := by
  classical
  rw [Terras.natCount_eq_count, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro N hN
  exact Finset.mem_filter.mpr ⟨hX hN, hA hN⟩

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.TerminalTotalCancellation
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem summable_pmf_toReal_mul_of_abs_le
    {alpha : Type*} (p : PMF alpha) (phi : alpha → ℝ) (H : ℝ)
    (_hH : 0 ≤ H) (hphi : ∀ x, |phi x| ≤ H) :
    Summable fun x => (p x).toReal * phi x := by
  refine Summable.of_norm_bounded
    ((Tao.taoPMF_summable_toReal p).mul_right H) ?_
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hphi x) ENNReal.toReal_nonneg

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.BoundedPMFDisintegration
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem nd_tsum_pmf_toReal_eq_one
    {alpha : Type*} (p : PMF alpha) :
    (∑' x : alpha, (p x).toReal) = 1 := by
  have h := congrArg ENNReal.toReal (PMF.tsum_coe p)
  rw [ENNReal.tsum_toReal_eq (PMF.apply_ne_top p)] at h
  simpa using h

theorem nd_pmf_bind_apply_toReal_eq_tsum
    {alpha beta : Type*} (p : PMF alpha) (K : alpha → PMF beta)
    (y : beta) :
    ((p.bind K) y).toReal =
      ∑' x, (p x).toReal * (K x y).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro x
    rw [ENNReal.toReal_mul]
  · intro x
    exact ENNReal.mul_ne_top
      (p.apply_ne_top x) ((K x).apply_ne_top y)

theorem summable_pmf_mul_kernel_atom_toReal
    {alpha beta : Type*} (p : PMF alpha) (K : alpha → PMF beta)
    (y : beta) :
    Summable fun x => (p x).toReal * (K x y).toReal := by
  apply Summable.of_nonneg_of_le
  · intro x
    positivity
  · intro x
    have hK : (K x y).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp) ((K x).coe_le_one y)
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hK
  · exact Tao.taoPMF_summable_toReal p

theorem summable_pmf_kernel_product_toReal
    {alpha beta : Type*} (p : PMF alpha) (K : alpha → PMF beta) :
    Summable fun xy : alpha × beta =>
      (p xy.1).toReal * (K xy.1 xy.2).toReal := by
  have hnonneg : ∀ xy : alpha × beta,
      0 ≤ (p xy.1).toReal * (K xy.1 xy.2).toReal := by
    intro xy
    positivity
  rw [summable_prod_of_nonneg hnonneg]
  constructor
  · intro x
    exact (Tao.taoPMF_summable_toReal (K x)).mul_left (p x).toReal
  · have heq : (fun x : alpha =>
        ∑' y : beta, (p x).toReal * (K x y).toReal) =
        (fun x => (p x).toReal) := by
      funext x
      rw [tsum_mul_left, nd_tsum_pmf_toReal_eq_one, mul_one]
    rw [heq]
    exact Tao.taoPMF_summable_toReal p

theorem summable_pmf_kernel_mul_of_abs_le
    {alpha beta : Type*} (p : PMF alpha) (K : alpha → PMF beta)
    (phi : beta → ℝ) (H : ℝ) (_hH : 0 ≤ H)
    (hphi : ∀ y, |phi y| ≤ H) :
    Summable fun xy : alpha × beta =>
      (p xy.1).toReal * (K xy.1 xy.2).toReal * phi xy.2 := by
  let majorant : alpha × beta → ℝ := fun xy =>
    (p xy.1).toReal * (K xy.1 xy.2).toReal * H
  have hmajorant : Summable majorant :=
    (summable_pmf_kernel_product_toReal p K).mul_right H
  refine Summable.of_norm_bounded hmajorant ?_
  intro xy
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (hphi xy.2)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem ndPMFWeightedExpectation_bind_of_abs_le
    {alpha beta : Type*} (p : PMF alpha) (K : alpha → PMF beta)
    (phi : beta → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hphi : ∀ y, |phi y| ≤ H) :
    ndPMFWeightedExpectation (p.bind K) phi =
      ndPMFWeightedExpectation p
        (fun x => ndPMFWeightedExpectation (K x) phi) := by
  have hrow : ∀ y : beta, Summable fun x : alpha =>
      (p x).toReal * (K x y).toReal * phi y := by
    intro y
    exact (summable_pmf_mul_kernel_atom_toReal p K y).mul_right (phi y)
  have hcol : ∀ x : alpha, Summable fun y : beta =>
      (p x).toReal * (K x y).toReal * phi y := by
    intro x
    simpa [mul_assoc] using
      (summable_pmf_toReal_mul_of_abs_le
        (K x) phi H hH hphi).mul_left (p x).toReal
  have hjoint := summable_pmf_kernel_mul_of_abs_le p K phi H hH hphi
  unfold ndPMFWeightedExpectation
  simp_rw [nd_pmf_bind_apply_toReal_eq_tsum]
  calc
    (∑' y : beta,
        (∑' x : alpha, (p x).toReal * (K x y).toReal) * phi y) =
        ∑' y : beta, ∑' x : alpha,
          (p x).toReal * (K x y).toReal * phi y := by
      apply tsum_congr
      intro y
      rw [← tsum_mul_right]
    _ = ∑' x : alpha, ∑' y : beta,
          (p x).toReal * (K x y).toReal * phi y := by
      exact hjoint.tsum_comm' hcol hrow
    _ = ∑' x : alpha, (p x).toReal *
          ∑' y : beta, (K x y).toReal * phi y := by
      apply tsum_congr
      intro x
      rw [← tsum_mul_left]
      simp only [mul_assoc]

theorem ndPMFWeightedExpectation_pure
    {alpha : Type*} (x : alpha) (phi : alpha → ℝ) :
    ndPMFWeightedExpectation (PMF.pure x) phi = phi x := by
  unfold ndPMFWeightedExpectation
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem ndPMFWeightedExpectation_map_of_abs_le
    {alpha beta : Type*} (p : PMF alpha) (f : alpha → beta)
    (phi : beta → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hphi : ∀ y, |phi y| ≤ H) :
    ndPMFWeightedExpectation (p.map f) phi =
      ndPMFWeightedExpectation p (fun x => phi (f x)) := by
  rw [← PMF.bind_pure_comp]
  rw [ndPMFWeightedExpectation_bind_of_abs_le p
    (PMF.pure ∘ f) phi H hH hphi]
  apply tsum_congr
  intro x
  change (p x).toReal *
      ndPMFWeightedExpectation (PMF.pure (f x)) phi =
    (p x).toReal * phi (f x)
  rw [ndPMFWeightedExpectation_pure]

theorem ndPMFWeightedExpectation_const_mul
    {alpha : Type*} (p : PMF alpha) (c : ℝ) (phi : alpha → ℝ) :
    ndPMFWeightedExpectation p (fun x => c * phi x) =
      c * ndPMFWeightedExpectation p phi := by
  unfold ndPMFWeightedExpectation
  calc
    (∑' x, (p x).toReal * (c * phi x)) =
        ∑' x, c * ((p x).toReal * phi x) := by
      apply tsum_congr
      intro x
      ring
    _ = c * ∑' x, (p x).toReal * phi x := by
      rw [tsum_mul_left]

theorem ndPMFWeightedExpectation_geom2_append
    (K N : ℕ) (phi : List ℕ+ → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hphi : ∀ full, |phi full| ≤ H) :
    ndPMFWeightedExpectation (Tao.geom2PNatListPMF (K + N)) phi =
      ndPMFWeightedExpectation (Tao.geom2PNatListPMF K) (fun pre =>
        ndPMFWeightedExpectation (Tao.geom2PNatListPMF N) (fun future =>
          phi (pre ++ future))) := by
  let split : List ℕ+ → List ℕ+ × List ℕ+ := fun full =>
    (full.take K, full.drop K)
  let join : List ℕ+ × List ℕ+ → List ℕ+ := fun pair =>
    pair.1 ++ pair.2
  have hjoin : ∀ full : List ℕ+, join (split full) = full := by
    intro full
    exact List.take_append_drop K full
  have hjoinBound : ∀ pair : List ℕ+ × List ℕ+,
      |phi (join pair)| ≤ H := fun pair => hphi (join pair)
  calc
    ndPMFWeightedExpectation (Tao.geom2PNatListPMF (K + N)) phi =
        ndPMFWeightedExpectation
          ((Tao.geom2PNatListPMF (K + N)).map split)
          (fun pair => phi (join pair)) := by
      rw [ndPMFWeightedExpectation_map_of_abs_le
        (Tao.geom2PNatListPMF (K + N)) split
        (fun pair => phi (join pair)) H hH hjoinBound]
      unfold ndPMFWeightedExpectation
      apply tsum_congr
      intro full
      change ((Tao.geom2PNatListPMF (K + N)) full).toReal * phi full =
        ((Tao.geom2PNatListPMF (K + N)) full).toReal *
          phi (join (split full))
      rw [hjoin]
    _ = ndPMFWeightedExpectation
          ((Tao.geom2PNatListPMF K).bind fun pre =>
            (Tao.geom2PNatListPMF N).map fun future => (pre, future))
          (fun pair => phi (join pair)) := by
      rw [Tao.geom2PNatListPMF_map_take_drop_low_eq]
    _ = ndPMFWeightedExpectation (Tao.geom2PNatListPMF K) (fun pre =>
          ndPMFWeightedExpectation
            ((Tao.geom2PNatListPMF N).map fun future => (pre, future))
            (fun pair => phi (join pair))) := by
      rw [ndPMFWeightedExpectation_bind_of_abs_le
        (Tao.geom2PNatListPMF K)
        (fun pre =>
          (Tao.geom2PNatListPMF N).map fun future => (pre, future))
        (fun pair => phi (join pair)) H hH hjoinBound]
    _ = ndPMFWeightedExpectation (Tao.geom2PNatListPMF K) (fun pre =>
          ndPMFWeightedExpectation (Tao.geom2PNatListPMF N) (fun future =>
            phi (pre ++ future))) := by
      unfold ndPMFWeightedExpectation
      apply tsum_congr
      intro pre
      change ((Tao.geom2PNatListPMF K) pre).toReal *
          ndPMFWeightedExpectation
            ((Tao.geom2PNatListPMF N).map fun future => (pre, future))
            (fun pair => phi (join pair)) =
        ((Tao.geom2PNatListPMF K) pre).toReal *
          ndPMFWeightedExpectation (Tao.geom2PNatListPMF N)
            (fun future => phi (pre ++ future))
      rw [ndPMFWeightedExpectation_map_of_abs_le
        (Tao.geom2PNatListPMF N) (fun future => (pre, future))
        (fun pair => phi (join pair)) H hH hjoinBound]

end

end PositiveDensity

end ND

end Erdos1135
end
