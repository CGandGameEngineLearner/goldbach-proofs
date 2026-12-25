import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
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
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Collatz.BasinUnitDensity.Density22

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZEndpointPrefixFactorization
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndGeom2PNatListMass_append (as bs : List ℕ+) :
    Tao.geom2PNatListMass (as ++ bs) =
      Tao.geom2PNatListMass as * Tao.geom2PNatListMass bs := by
  unfold Tao.geom2PNatListMass
  simp

theorem ndCommonZOrbitPrefixGeomMass_add
    (N : ℕ) (hN : Odd N) (d m : ℕ) :
    ndCommonZOrbitPrefixGeomMass N hN (d + m) =
      ndCommonZOrbitPrefixGeomMass N hN d *
        ndCommonZOrbitPrefixGeomMass ((Tao.syracuse^[d]) N)
          (Tao.syracuse_iterate_odd_trajectory d N hN) m := by
  unfold ndCommonZOrbitPrefixGeomMass
  rw [Tao.syracuseValuationPNatList_add]
  exact ndGeom2PNatListMass_append _ _

noncomputable def ndCommonZOrbitPrefixLikelihood
    (N : ℕ) (hN : Odd N) (d : ℕ) : ℝ :=
  ndCommonZOrbitPrefixGeomMass N hN d * (3 : ℝ) ^ d

theorem ndCommonZOrbitPrefixMass_add
    (N : ℕ) (hN : Odd N) (d m : ℕ) :
    ndCommonZOrbitPrefixMass N hN (d + m) =
      ndCommonZOrbitPrefixLikelihood N hN d *
        ndCommonZOrbitPrefixMass ((Tao.syracuse^[d]) N)
          (Tao.syracuse_iterate_odd_trajectory d N hN) m := by
  unfold ndCommonZOrbitPrefixMass ndCommonZOrbitPrefixLikelihood
    ndCommonZEdgeSourceWeight
  simp only [ndCommonZOrbitEdge_source]
  rw [ndCommonZOrbitPrefixGeomMass_add, pow_add]
  rw [Function.iterate_add_apply]
  have hiter :
      (Tao.syracuse^[d]) ((Tao.syracuse^[m]) N) =
        (Tao.syracuse^[m]) ((Tao.syracuse^[d]) N) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.add_comm]
  rw [hiter]
  ring

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZFullReverseKernel
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndSyracuseFullReverseLabelMass
    (q : ℕ) (x : ZMod (3 ^ (q + 1)))
    (y : ZMod (3 ^ q)) (a : ℕ+) : ℝ :=
  if Tao.syracStep q y a = x then
    (Tao.syracPMF q y).toReal * (Tao.geom2PNat a).toReal
  else 0

theorem ndSyracuseFullReverseLabelMass_nonneg
    (q : ℕ) (x : ZMod (3 ^ (q + 1)))
    (y : ZMod (3 ^ q)) (a : ℕ+) :
    0 ≤ ndSyracuseFullReverseLabelMass q x y a := by
  unfold ndSyracuseFullReverseLabelMass
  split_ifs
  · positivity
  · exact le_rfl

def ndSyracuseFullReversePredecessor (u : ℕ) (a : ℕ+) : ℕ :=
  (2 ^ (a : ℕ) * u - 1) / 3

theorem ndSyracuseFullReverseLabel_modEq
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    3 * y.val + 1 ≡ 2 ^ (a : ℕ) * u [MOD 3 ^ (q + 1)] := by
  let p : ZMod (3 ^ (q + 1)) := (2 : ZMod (3 ^ (q + 1))) ^ (a : ℕ)
  have hpinv : p * p⁻¹ = 1 := by
    rw [mul_comm]
    exact Tao.taoZModThreePow_inv_two_pow_mul (q + 1) (a : ℕ)
  have hcast :
      ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (q + 1))) =
        ((2 ^ (a : ℕ) * u : ℕ) : ZMod (3 ^ (q + 1))) := by
    have hstep' : p⁻¹ *
          ((3 : ZMod (3 ^ (q + 1))) *
            (y.val : ZMod (3 ^ (q + 1))) + 1) =
        (u : ZMod (3 ^ (q + 1))) := by
      simpa [p, Tao.syracStep] using hstep
    calc
      ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (q + 1))) =
          (3 : ZMod (3 ^ (q + 1))) *
            (y.val : ZMod (3 ^ (q + 1))) + 1 := by norm_num
      _ = p * (p⁻¹ *
          ((3 : ZMod (3 ^ (q + 1))) *
            (y.val : ZMod (3 ^ (q + 1))) + 1)) := by
            rw [← mul_assoc, hpinv, one_mul]
      _ = p * (u : ZMod (3 ^ (q + 1))) := by rw [hstep']
      _ = ((2 ^ (a : ℕ) * u : ℕ) : ZMod (3 ^ (q + 1))) := by
            simp [p, Nat.cast_pow, Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

theorem ndSyracuseFullReverseLabel_product_modEq_one
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    2 ^ (a : ℕ) * u ≡ 1 [MOD 3] := by
  have hmod := ndSyracuseFullReverseLabel_modEq q u y a hstep
  have hdivpow : 3 ∣ 3 ^ (q + 1) :=
    dvd_pow_self 3 (by omega)
  have hmod3 := hmod.of_dvd hdivpow
  calc
    2 ^ (a : ℕ) * u ≡ 3 * y.val + 1 [MOD 3] := hmod3.symm
    _ ≡ 1 [MOD 3] := by simp [Nat.ModEq]

theorem ndSyracuseFullReverseLabel_target_pos
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    0 < u := by
  have hprod :=
    ndSyracuseFullReverseLabel_product_modEq_one q u y a hstep
  by_contra hu
  have hu0 : u = 0 := Nat.eq_zero_of_not_pos hu
  subst u
  norm_num [Nat.ModEq] at hprod

theorem three_dvd_ndSyracuseFullReverseNumerator
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    3 ∣ 2 ^ (a : ℕ) * u - 1 := by
  have hprod :=
    ndSyracuseFullReverseLabel_product_modEq_one q u y a hstep
  have hu : 0 < u :=
    ndSyracuseFullReverseLabel_target_pos q u y a hstep
  have hpositive : 1 ≤ 2 ^ (a : ℕ) * u :=
    Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.ne_of_gt hu))
  exact Nat.modEq_zero_iff_dvd.mp
    (by simpa using hprod.sub hpositive (by norm_num) Nat.ModEq.rfl)

theorem ndSyracuseFullReversePredecessor_affine
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    2 ^ (a : ℕ) * u =
      3 * ndSyracuseFullReversePredecessor u a + 1 := by
  have hdvd := three_dvd_ndSyracuseFullReverseNumerator q u y a hstep
  unfold ndSyracuseFullReversePredecessor
  have hmul :
      3 * ((2 ^ (a : ℕ) * u - 1) / 3) =
        2 ^ (a : ℕ) * u - 1 := Nat.mul_div_cancel' hdvd
  have hu : 0 < u :=
    ndSyracuseFullReverseLabel_target_pos q u y a hstep
  have hpositive : 1 ≤ 2 ^ (a : ℕ) * u :=
    Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.ne_of_gt hu))
  omega

theorem ndSyracuseFullReversePredecessor_modEq
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    y.val ≡ ndSyracuseFullReversePredecessor u a [MOD 3 ^ q] := by
  have hmod := ndSyracuseFullReverseLabel_modEq q u y a hstep
  have haffine :=
    ndSyracuseFullReversePredecessor_affine q u y a hstep
  have hplus :
      3 * y.val + 1 ≡
        3 * ndSyracuseFullReversePredecessor u a + 1
          [MOD 3 ^ (q + 1)] := by
    simpa [haffine] using hmod
  have hthree :
      3 * y.val ≡ 3 * ndSyracuseFullReversePredecessor u a
        [MOD 3 ^ (q + 1)] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hplus
  have hpower : 3 ^ (q + 1) = 3 * 3 ^ q := by
    rw [pow_succ']
  rw [hpower] at hthree
  exact Nat.ModEq.mul_left_cancel' (by norm_num) hthree

theorem ndSyracuseFullReversePredecessor_residue
    (q u : ℕ) (y : ZMod (3 ^ q)) (a : ℕ+)
    (hstep : Tao.syracStep q y a =
      (u : ZMod (3 ^ (q + 1)))) :
    (ndSyracuseFullReversePredecessor u a : ZMod (3 ^ q)) = y := by
  rw [← ZMod.natCast_zmod_val y]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (ndSyracuseFullReversePredecessor_modEq q u y a hstep).symm

private theorem ndFullReverse_pmf_bind_apply_toReal_eq_tsum
    {α β : Type*} (p : PMF α) (K : α → PMF β) (z : β) :
    ((p.bind K) z).toReal =
      ∑' u, (p u).toReal * (K u z).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro u
    rw [ENNReal.toReal_mul]
  · intro u
    exact ENNReal.mul_ne_top
      (p.apply_ne_top u) ((K u).apply_ne_top z)

theorem sum_ndSyracuseFullReverseLabelMass_eq_syracPMF
    (q : ℕ) (x : ZMod (3 ^ (q + 1))) :
    (∑ y : ZMod (3 ^ q),
        ∑' a : ℕ+, ndSyracuseFullReverseLabelMass q x y a) =
      (Tao.syracPMF (q + 1) x).toReal := by
  rw [Tao.syracPMF]
  rw [ndFullReverse_pmf_bind_apply_toReal_eq_tsum]
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro y _hy
  rw [Tao.pmf_map_apply_toReal_tsum]
  unfold ndSyracuseFullReverseLabelMass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  by_cases h : x = Tao.syracStep q y a
  · simp only [h, ite_true]
  · have h' : Tao.syracStep q y a ≠ x := by
      exact fun hx => h hx.symm
    simp [h, h']

theorem summable_ndSyracuseFullReverseLabelMass
    (q u : ℕ) (y : ZMod (3 ^ q)) :
    Summable fun a : ℕ+ =>
      ndSyracuseFullReverseLabelMass q
        (u : ZMod (3 ^ (q + 1))) y a := by
  apply Summable.of_nonneg_of_le
  · exact fun a => ndSyracuseFullReverseLabelMass_nonneg q
      (u : ZMod (3 ^ (q + 1))) y a
  · intro a
    unfold ndSyracuseFullReverseLabelMass
    split_ifs
    · exact le_rfl
    · positivity
  · exact (Tao.pmf_summable_toReal Tao.geom2PNat).mul_left
      (Tao.syracPMF q y).toReal

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.GatedFiberCovariance
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem sum_taoGatedSubmass_eq_sourceEventProbability
    {alpha beta : Type*} [Fintype beta]
    (p : PMF alpha) (G : alpha → Prop) (f : alpha → beta) :
    (∑ y, Tao.taoGatedSubmass p G f y) =
      (p.toOuterMeasure {a | G a}).toReal := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hfinite (S : Set alpha) : p.toOuterMeasure S ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      p.toOuterMeasure S ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ S)
      _ = 1 := huniv
  have hpartitionEnn :
      p.toOuterMeasure {a | G a} +
          p.toOuterMeasure {a | ¬ G a} = 1 := by
    rw [p.toOuterMeasure_apply, p.toOuterMeasure_apply]
    calc
      (∑' a, {a | G a}.indicator p a) +
          ∑' a, {a | ¬ G a}.indicator p a =
          ∑' a, ({a | G a}.indicator p a +
            {a | ¬ G a}.indicator p a) := tsum_add.symm
      _ = ∑' a, p a := by
        apply tsum_congr
        intro a
        by_cases ha : G a <;> simp [ha]
      _ = 1 := p.tsum_coe
  have hpartitionReal := congrArg ENNReal.toReal hpartitionEnn
  rw [ENNReal.toReal_add (hfinite {a | G a})
      (hfinite {a | ¬ G a}), ENNReal.toReal_one] at hpartitionReal
  have htotal := Tao.taoGatedSubmass_sum_add_rejected_eq_one p G f
  rw [Tao.taoGatedRejectedMass_eq_toOuterMeasure] at htotal
  linarith

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZKCapLongTailFiberCentering
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

noncomputable def ndCommonZAmbientTailFiberPoint
    (d q l : ℕ) (base : ZMod (3 ^ (q + d)))
    (z : ZMod (3 ^ q)) : ZMod (3 ^ (q + d)) :=
  base + Tao.taoSection6AmbientTailEmbed d q l z

theorem ndCommonZAmbientTailEmbed_projection_eq_zero
    (d q l : ℕ) (z : ZMod (3 ^ q)) :
    Tao.taoZModThreeProjection (show d ≤ q + d by omega)
        (Tao.taoSection6AmbientTailEmbed d q l z) = 0 := by
  unfold Tao.taoSection6AmbientTailEmbed
  rw [map_mul, map_mul, Tao.taoZModThreeProjection_three_pow]
  have hpow : (3 : ZMod (3 ^ d)) ^ d = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (ZMod.natCast_pow_eq_zero_of_le 3 (Nat.le_refl d))
  rw [hpow]
  simp

theorem ndCommonZAmbientTailEmbed_injective (d q l : ℕ) :
    Function.Injective (Tao.taoSection6AmbientTailEmbed d q l) := by
  intro z w hzw
  let u : (ZMod (3 ^ (q + d)))ˣ := Tao.taoCor63TwoPowUnit (q + d) l
  have hscaled :
      (3 : ZMod (3 ^ (q + d))) ^ d *
          (z.val : ZMod (3 ^ (q + d))) =
        (3 : ZMod (3 ^ (q + d))) ^ d *
          (w.val : ZMod (3 ^ (q + d))) := by
    change
      (3 : ZMod (3 ^ (q + d))) ^ d *
          ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d))) *
            (z.val : ZMod (3 ^ (q + d))) =
        (3 : ZMod (3 ^ (q + d))) ^ d *
          ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d))) *
            (w.val : ZMod (3 ^ (q + d))) at hzw
    have hunit :
        (u : ZMod (3 ^ (q + d))) *
          ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d))) =
            1 := by simp
    calc
      (3 : ZMod (3 ^ (q + d))) ^ d *
          (z.val : ZMod (3 ^ (q + d))) =
          1 * ((3 : ZMod (3 ^ (q + d))) ^ d *
            (z.val : ZMod (3 ^ (q + d)))) := by ring
      _ = ((u : ZMod (3 ^ (q + d))) *
            ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d)))) *
          ((3 : ZMod (3 ^ (q + d))) ^ d *
            (z.val : ZMod (3 ^ (q + d)))) := by rw [hunit]
      _ = (u : ZMod (3 ^ (q + d))) *
          ((3 : ZMod (3 ^ (q + d))) ^ d *
            ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d))) *
              (z.val : ZMod (3 ^ (q + d)))) := by ring
      _ = (u : ZMod (3 ^ (q + d))) *
          ((3 : ZMod (3 ^ (q + d))) ^ d *
            ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d))) *
              (w.val : ZMod (3 ^ (q + d)))) := by rw [hzw]
      _ = ((u : ZMod (3 ^ (q + d))) *
            ((u⁻¹ : (ZMod (3 ^ (q + d)))ˣ) : ZMod (3 ^ (q + d)))) *
          ((3 : ZMod (3 ^ (q + d))) ^ d *
            (w.val : ZMod (3 ^ (q + d)))) := by ring
      _ = (3 : ZMod (3 ^ (q + d))) ^ d *
          (w.val : ZMod (3 ^ (q + d))) := by rw [hunit]; ring
  have hmod :
      3 ^ d * z.val ≡ 3 ^ d * w.val [MOD 3 ^ (q + d)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hscaled
  have hpow : 3 ^ (q + d) = 3 ^ d * 3 ^ q := by
    rw [pow_add, Nat.mul_comm]
  have hmod' :
      3 ^ d * z.val ≡ 3 ^ d * w.val [MOD 3 ^ d * 3 ^ q] := by
    rw [← hpow]
    exact hmod
  have hval : z.val ≡ w.val [MOD 3 ^ q] :=
    Nat.ModEq.mul_left_cancel' (pow_ne_zero d (by decide : 3 ≠ 0)) hmod'
  have hcast : (z.val : ZMod (3 ^ q)) = (w.val : ZMod (3 ^ q)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hval
  calc
    z = (z.val : ZMod (3 ^ q)) := (ZMod.natCast_zmod_val z).symm
    _ = (w.val : ZMod (3 ^ q)) := hcast
    _ = w := ZMod.natCast_zmod_val w

theorem ndCommonZAmbientTailFiberPoint_projection
    (d q l : ℕ) (base : ZMod (3 ^ (q + d))) (z : ZMod (3 ^ q)) :
    Tao.taoZModThreeProjection (show d ≤ q + d by omega)
        (ndCommonZAmbientTailFiberPoint d q l base z) =
      Tao.taoZModThreeProjection (show d ≤ q + d by omega) base := by
  unfold ndCommonZAmbientTailFiberPoint
  rw [map_add, ndCommonZAmbientTailEmbed_projection_eq_zero, add_zero]

theorem ndCommonZAmbientTailFiberPoint_injective
    (d q l : ℕ) (base : ZMod (3 ^ (q + d))) :
    Function.Injective (ndCommonZAmbientTailFiberPoint d q l base) := by
  intro z w hzw
  unfold ndCommonZAmbientTailFiberPoint at hzw
  apply ndCommonZAmbientTailEmbed_injective d q l
  exact add_left_cancel hzw

theorem ndCommonZHeadPrefix_projection_eq_offset
    (d q : ℕ) (head : List ℕ+) :
    Tao.taoZModThreeProjection (show d ≤ q + d by omega)
        (Tao.taoSection7OffsetPrefix (q + d) d head) =
      Tao.taoSection7OffsetZMod d head := by
  rw [Tao.taoSection7OffsetZMod_eq_offsetPrefix]
  unfold Tao.taoSection7OffsetPrefix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  unfold Tao.taoSection7OffsetSummand
  rw [map_mul, Tao.taoZModThreeProjection_three_pow,
    Tao.taoZModThreeProjection_inv_two_pow]

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZProjectionEnergyBound
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndTernaryUniformScale (q : ℕ) : ℝ :=
  1 / ((3 ^ q : ℕ) : ℝ)

def ndTernaryUniformMean (q : ℕ) (f : ZMod (3 ^ q) → ℝ) : ℝ :=
  ndTernaryUniformScale q * ∑ x, f x

def ndSyracuseUniformDensity (q : ℕ) (x : ZMod (3 ^ q)) : ℝ :=
  ((3 ^ q : ℕ) : ℝ) * Tao.syracPMFMassVector q x

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.ReversedPrefixPredictableSibling
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

noncomputable def ndReversedPrefixAmbientChild
    (q : ℕ) (pre : List ℕ+) (z : ZMod (3 ^ 1)) :
    ZMod (3 ^ (1 + q)) :=
  Tao.taoSection7OffsetPrefix (1 + q) q pre +
    Tao.taoSection6AmbientTailEmbed q 1 (Tao.taoTupleWeight pre) z

theorem ndReversedPrefixAmbientHead_projection
    (q : ℕ) (pre : List ℕ+) :
    Tao.taoZModThreeProjection (show q ≤ 1 + q by omega)
        (Tao.taoSection7OffsetPrefix (1 + q) q pre) =
      Tao.taoSection7OffsetZMod q pre := by
  rw [Tao.taoSection7OffsetZMod_eq_offsetPrefix]
  unfold Tao.taoSection7OffsetPrefix
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  unfold Tao.taoSection7OffsetSummand
  rw [map_mul, Tao.taoZModThreeProjection_three_pow,
    Tao.taoZModThreeProjection_inv_two_pow]

theorem ndAmbientTailEmbed_one_projection_eq_zero
    (q l : ℕ) (z : ZMod (3 ^ 1)) :
    Tao.taoZModThreeProjection (show q ≤ 1 + q by omega)
        (Tao.taoSection6AmbientTailEmbed q 1 l z) = 0 := by
  unfold Tao.taoSection6AmbientTailEmbed
  rw [map_mul, map_mul, Tao.taoZModThreeProjection_three_pow]
  have hpow : (3 : ZMod (3 ^ q)) ^ q = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (ZMod.natCast_pow_eq_zero_of_le 3 (Nat.le_refl q))
  rw [hpow]
  simp

theorem ndReversedPrefixAmbientChild_projection
    (q : ℕ) (pre : List ℕ+) (z : ZMod (3 ^ 1)) :
    Tao.taoZModThreeProjection (show q ≤ 1 + q by omega)
        (ndReversedPrefixAmbientChild q pre z) =
      Tao.taoSection7OffsetZMod q pre := by
  unfold ndReversedPrefixAmbientChild
  rw [map_add, ndReversedPrefixAmbientHead_projection,
    ndAmbientTailEmbed_one_projection_eq_zero, add_zero]

theorem ndAmbientTailEmbed_one_injective (q l : ℕ) :
    Function.Injective (Tao.taoSection6AmbientTailEmbed q 1 l) := by
  intro z w hzw
  let u : (ZMod (3 ^ (1 + q)))ˣ := Tao.taoCor63TwoPowUnit (1 + q) l
  have hscaled :
      (3 : ZMod (3 ^ (1 + q))) ^ q *
          (z.val : ZMod (3 ^ (1 + q))) =
        (3 : ZMod (3 ^ (1 + q))) ^ q *
          (w.val : ZMod (3 ^ (1 + q))) := by
    change
      (3 : ZMod (3 ^ (1 + q))) ^ q *
          ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q))) *
            (z.val : ZMod (3 ^ (1 + q))) =
        (3 : ZMod (3 ^ (1 + q))) ^ q *
          ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q))) *
            (w.val : ZMod (3 ^ (1 + q))) at hzw
    have hunit :
        (u : ZMod (3 ^ (1 + q))) *
          ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q))) = 1 := by
      simp
    calc
      (3 : ZMod (3 ^ (1 + q))) ^ q *
          (z.val : ZMod (3 ^ (1 + q))) =
          1 * ((3 : ZMod (3 ^ (1 + q))) ^ q *
            (z.val : ZMod (3 ^ (1 + q)))) := by ring
      _ = ((u : ZMod (3 ^ (1 + q))) *
            ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q)))) *
          ((3 : ZMod (3 ^ (1 + q))) ^ q *
            (z.val : ZMod (3 ^ (1 + q)))) := by rw [hunit]
      _ = (u : ZMod (3 ^ (1 + q))) *
          ((3 : ZMod (3 ^ (1 + q))) ^ q *
            ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q))) *
              (z.val : ZMod (3 ^ (1 + q)))) := by ring
      _ = (u : ZMod (3 ^ (1 + q))) *
          ((3 : ZMod (3 ^ (1 + q))) ^ q *
            ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q))) *
              (w.val : ZMod (3 ^ (1 + q)))) := by rw [hzw]
      _ = ((u : ZMod (3 ^ (1 + q))) *
            ((u⁻¹ : (ZMod (3 ^ (1 + q)))ˣ) : ZMod (3 ^ (1 + q)))) *
          ((3 : ZMod (3 ^ (1 + q))) ^ q *
            (w.val : ZMod (3 ^ (1 + q)))) := by ring
      _ = (3 : ZMod (3 ^ (1 + q))) ^ q *
          (w.val : ZMod (3 ^ (1 + q))) := by rw [hunit]; ring
  have hmod :
      3 ^ q * z.val ≡ 3 ^ q * w.val [MOD 3 ^ (1 + q)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hscaled
  have hpow : 3 ^ (1 + q) = 3 ^ q * 3 := by
    rw [Nat.add_comm]
    exact pow_succ 3 q
  have hmod' :
      3 ^ q * z.val ≡ 3 ^ q * w.val [MOD 3 ^ q * 3] := by
    rw [← hpow]
    exact hmod
  have hval : z.val ≡ w.val [MOD 3] :=
    Nat.ModEq.mul_left_cancel' (pow_ne_zero q (by decide : 3 ≠ 0)) hmod'
  have hcast : (z.val : ZMod (3 ^ 1)) = (w.val : ZMod (3 ^ 1)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    simpa using hval
  calc
    z = (z.val : ZMod (3 ^ 1)) := (ZMod.natCast_zmod_val z).symm
    _ = (w.val : ZMod (3 ^ 1)) := hcast
    _ = w := ZMod.natCast_zmod_val w

theorem ndReversedPrefixAmbientChild_injective
    (q : ℕ) (pre : List ℕ+) :
    Function.Injective (ndReversedPrefixAmbientChild q pre) := by
  intro z w hzw
  unfold ndReversedPrefixAmbientChild at hzw
  have htail :
      Tao.taoSection6AmbientTailEmbed q 1 (Tao.taoTupleWeight pre) z =
        Tao.taoSection6AmbientTailEmbed q 1 (Tao.taoTupleWeight pre) w := by
    exact add_left_cancel hzw
  exact ndAmbientTailEmbed_one_injective q (Tao.taoTupleWeight pre) htail

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZEndpointAdaptiveCanonicalTotal
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem two_pow_clog_two_le_two_mul
    {A : ℕ} (hA : 0 < A) :
    2 ^ Nat.clog 2 A ≤ 2 * A := by
  by_cases hAone : A = 1
  · subst A
    norm_num
  · have hAgt : 1 < A := by omega
    have hkpos : 0 < Nat.clog 2 A :=
      Nat.clog_pos (by norm_num) hAgt
    have hpred :
        2 ^ (Nat.clog 2 A).pred < A :=
      Nat.pow_pred_clog_lt_self 2 hAgt
    have hk :
        (Nat.clog 2 A).pred + 1 = Nat.clog 2 A :=
      Nat.succ_pred_eq_of_pos hkpos
    rw [← hk, pow_succ]
    nlinarith

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZBalancedChainFirstEntryEnergyNoRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndBalancedTotal (j : ℕ) : ℕ := Nat.clog 2 (3 ^ j)

@[simp] theorem ndBalancedTotal_zero : ndBalancedTotal 0 = 0 := by
  simp [ndBalancedTotal]

theorem three_pow_le_two_pow_ndBalancedTotal (j : ℕ) :
    3 ^ j ≤ 2 ^ ndBalancedTotal j := by
  exact Nat.le_pow_clog (by norm_num) _

theorem two_pow_ndBalancedTotal_le_two_mul_three_pow (j : ℕ) :
    2 ^ ndBalancedTotal j ≤ 2 * 3 ^ j := by
  apply two_pow_clog_two_le_two_mul
  positivity

theorem ndBalancedTotal_le_two_mul (j : ℕ) :
    ndBalancedTotal j ≤ 2 * j := by
  apply Nat.clog_le_of_le_pow
  calc
    3 ^ j ≤ 4 ^ j := by
      gcongr
      norm_num
    _ = (2 ^ 2) ^ j := by norm_num
    _ = 2 ^ (2 * j) := by rw [pow_mul]

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2OneLawAlignedRenewalReturnRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators Topology

noncomputable section

private noncomputable def oneLawIndicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem abs_oneLawIndicator_le_one (P : Prop) :
    |oneLawIndicator P| ≤ 1 := by
  classical
  by_cases hP : P <;> simp [oneLawIndicator, hP]

def ndFiniteFirstHitAt
    {Omega : Type*} (I : Finset ℕ) (Hit : ℕ → Omega → Prop)
    (r : ℕ) (omega : Omega) : Prop :=
  r ∈ I ∧ Hit r omega ∧
    ∀ s ∈ I, s < r → ¬ Hit s omega

def ndFiniteAnyHit
    {Omega : Type*} (I : Finset ℕ) (Hit : ℕ → Omega → Prop)
    (omega : Omega) : Prop :=
  ∃ r ∈ I, Hit r omega

private theorem exists_unique_ndFiniteFirstHitAt
    {Omega : Type*} (I : Finset ℕ) (Hit : ℕ → Omega → Prop)
    {omega : Omega} (h : ndFiniteAnyHit I Hit omega) :
    ∃! r, ndFiniteFirstHitAt I Hit r omega := by
  classical
  let P : ℕ → Prop := fun r => r ∈ I ∧ Hit r omega
  have hP : ∃ r, P r := by
    simpa only [P, ndFiniteAnyHit] using h
  let r0 := Nat.find hP
  have hr0 : P r0 := Nat.find_spec hP
  refine ⟨r0, ?_, ?_⟩
  · refine ⟨hr0.1, hr0.2, ?_⟩
    intro s hsI hsr0 hsHit
    exact (Nat.find_min hP hsr0) ⟨hsI, hsHit⟩
  · intro r hr
    have hr0le : r0 ≤ r :=
      Nat.find_min' hP ⟨hr.1, hr.2.1⟩
    by_contra hne
    have hr0ne : r0 ≠ r := fun h => hne h.symm
    have hr0lt : r0 < r := lt_of_le_of_ne hr0le hr0ne
    exact hr.2.2 r0 hr0.1 hr0lt hr0.2

private theorem ndPMFWeightedExpectation_finset_sum_bounded
    {Omega ι : Type*} (p : PMF Omega) (S : Finset ι)
    (phi : ι → Omega → ℝ) (H : ι → ℝ)
    (hH : ∀ i ∈ S, 0 ≤ H i)
    (hphi : ∀ i ∈ S, ∀ omega, |phi i omega| ≤ H i) :
    ndPMFWeightedExpectation p (fun omega => ∑ i ∈ S, phi i omega) =
      ∑ i ∈ S, ndPMFWeightedExpectation p (phi i) := by
  classical
  unfold ndPMFWeightedExpectation
  calc
    (∑' omega, (p omega).toReal * ∑ i ∈ S, phi i omega) =
        ∑' omega, ∑ i ∈ S, (p omega).toReal * phi i omega := by
      apply tsum_congr
      intro omega
      rw [Finset.mul_sum]
    _ = ∑ i ∈ S, ∑' omega, (p omega).toReal * phi i omega := by
      rw [Summable.tsum_finsetSum]
      intro i hi
      exact summable_pmf_toReal_mul_of_abs_le
        p (phi i) (H i) (hH i hi) (hphi i hi)

private theorem ndPMFWeightedExpectation_indicator_eq_outerMass
    {Omega : Type*} (p : PMF Omega) (P : Omega → Prop) :
    ndPMFWeightedExpectation p (fun omega => oneLawIndicator (P omega)) =
      (p.toOuterMeasure {omega | P omega}).toReal := by
  classical
  unfold ndPMFWeightedExpectation
  rw [Tao.pmfOuterMass_toReal_eq_tsum_indicator]
  apply tsum_congr
  intro omega
  by_cases hP : P omega <;>
    simp [oneLawIndicator, Set.indicator, hP]

theorem sum_firstHit_pmfEventMass_eq_anyHit
    {Omega : Type*} (p : PMF Omega) (I : Finset ℕ)
    (Hit : ℕ → Omega → Prop) :
    (∑ r ∈ I,
        (p.toOuterMeasure
          {omega | ndFiniteFirstHitAt I Hit r omega}).toReal) =
      (p.toOuterMeasure {omega | ndFiniteAnyHit I Hit omega}).toReal := by
  classical
  have hpoint : (fun omega =>
      ∑ r ∈ I, oneLawIndicator (ndFiniteFirstHitAt I Hit r omega)) =
      fun omega => oneLawIndicator (ndFiniteAnyHit I Hit omega) := by
    funext omega
    by_cases hAny : ndFiniteAnyHit I Hit omega
    · rcases exists_unique_ndFiniteFirstHitAt I Hit hAny with
        ⟨r0, hr0, hunique⟩
      have hsum :
          (∑ r ∈ I,
            oneLawIndicator (ndFiniteFirstHitAt I Hit r omega)) =
            oneLawIndicator (ndFiniteFirstHitAt I Hit r0 omega) := by
        apply Finset.sum_eq_single r0
        · intro r hrI hne
          have hnot : ¬ ndFiniteFirstHitAt I Hit r omega := by
            intro hr
            exact hne (hunique r hr)
          simp [oneLawIndicator, hnot]
        · intro hnotMem
          exact (hnotMem hr0.1).elim
      rw [hsum]
      simp [oneLawIndicator, hAny, hr0]
    · have hnot : ∀ r ∈ I, ¬ ndFiniteFirstHitAt I Hit r omega := by
        intro r hrI hr
        exact hAny ⟨r, hrI, hr.2.1⟩
      rw [show oneLawIndicator (ndFiniteAnyHit I Hit omega) = 0 by
        simp [oneLawIndicator, hAny]]
      apply Finset.sum_eq_zero
      intro r hr
      simp [oneLawIndicator, hnot r hr]
  calc
    (∑ r ∈ I,
        (p.toOuterMeasure
          {omega | ndFiniteFirstHitAt I Hit r omega}).toReal) =
        ndPMFWeightedExpectation p (fun omega =>
          ∑ r ∈ I, oneLawIndicator
            (ndFiniteFirstHitAt I Hit r omega)) := by
      rw [ndPMFWeightedExpectation_finset_sum_bounded
        p I
        (fun r omega => oneLawIndicator
          (ndFiniteFirstHitAt I Hit r omega))
        (fun _ => 1) (by simp) (by
          intro r _hr omega
          exact abs_oneLawIndicator_le_one _)]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [ndPMFWeightedExpectation_indicator_eq_outerMass]
    _ = ndPMFWeightedExpectation p
          (fun omega => oneLawIndicator (ndFiniteAnyHit I Hit omega)) := by
      rw [hpoint]
    _ = (p.toOuterMeasure
          {omega | ndFiniteAnyHit I Hit omega}).toReal :=
      ndPMFWeightedExpectation_indicator_eq_outerMass _ _

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2OneLawGaussianFirstHitRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

theorem ndBalancedTotal_add_le (a b : ℕ) :
    ndBalancedTotal (a + b) ≤
      ndBalancedTotal a + ndBalancedTotal b := by
  apply Nat.clog_le_of_le_pow
  calc
    3 ^ (a + b) = 3 ^ a * 3 ^ b := by rw [pow_add]
    _ ≤ 2 ^ ndBalancedTotal a * 2 ^ ndBalancedTotal b :=
      Nat.mul_le_mul
        (three_pow_le_two_pow_ndBalancedTotal a)
        (three_pow_le_two_pow_ndBalancedTotal b)
    _ = 2 ^ (ndBalancedTotal a + ndBalancedTotal b) := by
      rw [pow_add]

theorem three_pow_le_two_pow_balancedReturnExponent (m : ℕ) :
    3 ^ m ≤ 2 ^ ((8 * m + 5) / 5) := by
  let q := m / 5
  let r := m % 5
  have hr : r < 5 := by
    dsimp only [r]
    exact Nat.mod_lt _ (by norm_num)
  have hm : m = 5 * q + r := by
    dsimp only [q, r]
    omega
  have hblocks : 3 ^ (5 * q) ≤ 2 ^ (8 * q) := by
    simpa using
      (Tao.three_pow_five_mul_add_le_two_pow_eight_mul_add q 0)
  have hremainder : 3 ^ r ≤ 2 ^ ((8 * r + 5) / 5) := by
    interval_cases r <;> norm_num
  calc
    3 ^ m = 3 ^ (5 * q + r) := by rw [hm]
    _ = 3 ^ (5 * q) * 3 ^ r := by rw [pow_add]
    _ ≤ 2 ^ (8 * q) * 2 ^ ((8 * r + 5) / 5) :=
      Nat.mul_le_mul hblocks hremainder
    _ = 2 ^ (8 * q + (8 * r + 5) / 5) := by rw [pow_add]
    _ = 2 ^ ((8 * m + 5) / 5) := by
      congr 1
      omega

theorem five_mul_ndBalancedTotal_le_eight_mul_add_five (m : ℕ) :
    5 * ndBalancedTotal m ≤ 8 * m + 5 := by
  have htotal : ndBalancedTotal m ≤ (8 * m + 5) / 5 := by
    apply Nat.clog_le_of_le_pow
    exact three_pow_le_two_pow_balancedReturnExponent m
  omega

noncomputable def ndGeom2PredictableOuterDenominator
    {Label : Type*} (Labels : Finset Label) (outerWeight : Label → ℝ) : ℝ :=
  ∑ label ∈ Labels, outerWeight label

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2OneLawGaussianBaseAdaptiveFirstHitRate
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

theorem two_pow_add_half_le_three_pow (j : ℕ) :
    2 ^ (j + j / 2) ≤ 3 ^ j := by
  let q := j / 2
  let r := j % 2
  have hr : r < 2 := by
    dsimp only [r]
    exact Nat.mod_lt _ (by norm_num)
  have hj : j = 2 * q + r := by
    dsimp only [q, r]
    omega
  have hblock : 8 ^ q ≤ 9 ^ q := Nat.pow_le_pow_left (by norm_num) q
  have htail : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by norm_num) r
  calc
    2 ^ (j + j / 2) = 2 ^ (3 * q + r) := by
      congr 1
      omega
    _ = 2 ^ (3 * q) * 2 ^ r := by rw [pow_add]
    _ = 8 ^ q * 2 ^ r := by
      rw [show 2 ^ (3 * q) = 8 ^ q by
        calc
          2 ^ (3 * q) = (2 ^ 3) ^ q := pow_mul 2 3 q
          _ = 8 ^ q := by norm_num]
    _ ≤ 9 ^ q * 3 ^ r := Nat.mul_le_mul hblock htail
    _ = 3 ^ (2 * q + r) := by
      rw [pow_add]
      rw [show 3 ^ (2 * q) = 9 ^ q by
        calc
          3 ^ (2 * q) = (3 ^ 2) ^ q := pow_mul 3 2 q
          _ = 9 ^ q := by norm_num]
    _ = 3 ^ j := by rw [hj]

theorem add_half_le_ndBalancedTotal (j : ℕ) :
    j + j / 2 ≤ ndBalancedTotal j := by
  have hmono := Nat.clog_monotone 2 (two_pow_add_half_le_three_pow j)
  rw [Nat.clog_pow 2 (j + j / 2) (by norm_num)] at hmono
  exact hmono

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.A5HistoricalAdjacentCylinderQOneRootDyadicPhysicalCensus
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

noncomputable section

def ndA5QOneRootDyadicBase (u : ℕ) : ℕ :=
  Nat.log 2 u / 4

theorem sixteen_pow_rootDyadicBase_le
    {u : ℕ} (hu : 0 < u) :
    16 ^ ndA5QOneRootDyadicBase u ≤ u := by
  let k := Nat.log 2 u
  let b := ndA5QOneRootDyadicBase u
  have hfour : 4 * b ≤ k := by
    dsimp only [b, ndA5QOneRootDyadicBase, k]
    omega
  have hpow : 2 ^ k ≤ u := by
    simpa only [k] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hu)
  calc
    16 ^ b = 2 ^ (4 * b) := by
      calc
        16 ^ b = (2 ^ 4) ^ b := by norm_num
        _ = 2 ^ (4 * b) := (pow_mul 2 4 b).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hfour
    _ ≤ u := hpow

theorem lt_sixteen_pow_rootDyadicBase_add_one
    {u : ℕ} (_hu : 0 < u) :
    u < 16 ^ (ndA5QOneRootDyadicBase u + 1) := by
  let k := Nat.log 2 u
  let b := ndA5QOneRootDyadicBase u
  have hk : k + 1 ≤ 4 * (b + 1) := by
    dsimp only [b, ndA5QOneRootDyadicBase, k]
    omega
  have hlog : u < 2 ^ (k + 1) := by
    simpa only [k, Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) u
  calc
    u < 2 ^ (k + 1) := hlog
    _ ≤ 2 ^ (4 * (b + 1)) :=
      Nat.pow_le_pow_right (by norm_num) hk
    _ = 16 ^ (b + 1) := by
      calc
        2 ^ (4 * (b + 1)) = (2 ^ 4) ^ (b + 1) :=
          pow_mul 2 4 (b + 1)
        _ = 16 ^ (b + 1) := by norm_num

theorem rootDyadicBase_bounds
    {u : ℕ} (hu : 0 < u) :
    16 ^ ndA5QOneRootDyadicBase u ≤ u ∧
      u < 16 ^ (ndA5QOneRootDyadicBase u + 1) :=
  ⟨sixteen_pow_rootDyadicBase_le hu,
    lt_sixteen_pow_rootDyadicBase_add_one hu⟩

theorem six_mul_nine_pow_lt_sixteen_pow
    {b : ℕ} (hb : 4 ≤ b) :
    6 * 9 ^ b < 16 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b _hb ih =>
      calc
        6 * 9 ^ (b + 1) = 9 * (6 * 9 ^ b) := by
          rw [pow_succ]
          ring
        _ < 9 * 16 ^ b :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < (9 : ℕ))).2 ih
        _ < 16 * 16 ^ b :=
          (Nat.mul_lt_mul_right (by positivity : 0 < 16 ^ b)).2 (by norm_num)
        _ = 16 ^ (b + 1) := by
          rw [pow_succ]
          ring

end

end PositiveDensity

end ND

end Erdos1135
end

-- Upstream module Erdos1135.ND.PositiveDensity.CommonZLongRangeCoordinateCapFirstBad
section
namespace Erdos1135

namespace ND

namespace PositiveDensity

open scoped BigOperators

noncomputable section

def ndPNatAddNat (cap : ℕ) (a : ℕ+) : ℕ+ :=
  ⟨cap + (a : ℕ), by
    have ha : 0 < (a : ℕ) := a.2
    omega⟩

@[simp] theorem ndPNatAddNat_coe (cap : ℕ) (a : ℕ+) :
    (ndPNatAddNat cap a : ℕ) = cap + (a : ℕ) :=
  rfl

def ndGeom2PNatTailShiftEquiv (cap : ℕ) :
    ℕ+ ≃ {a : ℕ+ // cap < (a : ℕ)} :=
  { toFun := fun a =>
      ⟨ndPNatAddNat cap a, by
        change cap < cap + (a : ℕ)
        have ha : 0 < (a : ℕ) := a.2
        omega⟩
    invFun := fun a =>
      ⟨(a.1 : ℕ) - cap, Nat.sub_pos_of_lt a.2⟩
    left_inv := by
      intro a
      apply Subtype.ext
      change cap + (a : ℕ) - cap = (a : ℕ)
      omega
    right_inv := by
      intro a
      apply Subtype.ext
      apply Subtype.ext
      change cap + ((a.1 : ℕ) - cap) = (a.1 : ℕ)
      omega }

theorem geom2PNat_tailShift_apply_toReal
    (cap : ℕ) (a : ℕ+) :
    (Tao.geom2PNat (ndPNatAddNat cap a)).toReal =
      (1 / 2 : ℝ) ^ cap * (Tao.geom2PNat a).toReal := by
  rw [Tao.geom2PNat_apply_toReal, Tao.geom2PNat_apply_toReal]
  simp only [ndPNatAddNat_coe, pow_add]

theorem ndPMFWeightedExpectation_geom2_tail_indicator_eq_shift
    (cap : ℕ) (F : ℕ+ → ℝ) :
    ndPMFWeightedExpectation Tao.geom2PNat (fun a =>
        {b : ℕ+ | cap < (b : ℕ)}.indicator F a) =
      (1 / 2 : ℝ) ^ cap *
        ndPMFWeightedExpectation Tao.geom2PNat (fun a =>
          F (ndPNatAddNat cap a)) := by
  classical
  let Tail : Set ℕ+ := {a | cap < (a : ℕ)}
  let f : ℕ+ → ℝ := fun a =>
    (Tao.geom2PNat a).toReal * Tail.indicator F a
  have hsupp : Function.support f ⊆ Tail := by
    intro a ha
    by_contra htail
    have hfzero : f a = 0 := by
      unfold f
      rw [Set.indicator_of_notMem htail]
      simp
    exact ha hfzero
  let e := ndGeom2PNatTailShiftEquiv cap
  calc
    ndPMFWeightedExpectation Tao.geom2PNat (fun a =>
        {b : ℕ+ | cap < (b : ℕ)}.indicator F a) =
        ∑' a : ℕ+, f a := by
      rfl
    _ = ∑' a : {a : ℕ+ // a ∈ Tail}, f a.1 :=
      (tsum_subtype_eq_of_support_subset
        (f := f) (s := Tail) hsupp).symm
    _ = ∑' a : {a : ℕ+ // a ∈ Tail},
        (Tao.geom2PNat a.1).toReal * F a.1 := by
      apply tsum_congr
      intro a
      have ha : a.1 ∈ Tail := a.2
      simp only [f]
      rw [Set.indicator_of_mem ha]
    _ = ∑' a : ℕ+,
        (Tao.geom2PNat (e a).1).toReal * F (e a).1 := by
      exact
        (e.tsum_eq (fun a : {a : ℕ+ // a ∈ Tail} =>
          (Tao.geom2PNat a.1).toReal * F a.1)).symm
    _ = ∑' a : ℕ+,
        (1 / 2 : ℝ) ^ cap *
          ((Tao.geom2PNat a).toReal * F (ndPNatAddNat cap a)) := by
      apply tsum_congr
      intro a
      change
        (Tao.geom2PNat (ndPNatAddNat cap a)).toReal *
            F (ndPNatAddNat cap a) =
          (1 / 2 : ℝ) ^ cap *
            ((Tao.geom2PNat a).toReal * F (ndPNatAddNat cap a))
      rw [geom2PNat_tailShift_apply_toReal]
      ring
    _ = (1 / 2 : ℝ) ^ cap *
        ndPMFWeightedExpectation Tao.geom2PNat (fun a =>
          F (ndPNatAddNat cap a)) := by
      rw [tsum_mul_left]
      rfl

end

end PositiveDensity

end ND

end Erdos1135
end
