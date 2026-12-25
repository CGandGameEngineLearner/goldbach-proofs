module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.L2Point
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.MeasureMassUnivIntegrableData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem valueEqZero_601 (F : L2Point L) : l2Dist F F = 0 := le_antisymm (by
  simpa using rankBound_6 le_rfl (valueEqZero_266 F le_rfl) (valueEqZero_266 F le_rfl))
  (valueNonneg_85 F F)
theorem addCommLeAntisymmEq (F G : L2Point L) : l2Dist F G = l2Dist G F := by simp only [l2Dist, add_comm]
private theorem fEqG_43 {F G : L2Point L} (h : l2Dist F G ≤ 0) : F = G :=
  L2Point.ext (RealValuedLattice.aEqB_5 (le_antisymm
    ((rankBound_4 F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (RealValuedLattice.valueNonneg_8 _ _)))
theorem addBound_437 (F G H : L2Point L) : l2Dist F H ≤ l2Dist F G + l2Dist G H := by
  rcases le_or_gt (l2Dist F G) 0 with h₁ | h₁
  · rw [fEqG_43 h₁, valueEqZero_601, zero_add]
  rcases le_or_gt (l2Dist G H) 0 with h₂ | h₂
  · rw [fEqG_43 h₂, valueEqZero_601, add_zero]
  exact addBound_215 F G H h₁ h₂
theorem fEqG_28 {F G : L2Point L} (h : l2Dist F G = 0) : F = G := fEqG_43 h.le
instance : MetricSpace (L2Point L) where
  dist := l2Dist
  dist_self := valueEqZero_601
  dist_comm := addCommLeAntisymmEq
  dist_triangle := addBound_437
  eq_of_dist_eq_zero := fEqG_28
theorem distEqIoi (F G : L2Point L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r)) := rfl
theorem univEqENNReal (F G : L2Point L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftLattice.rank L) ∧
    (∀ r, shiftedRelativeRank F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, shiftedRelativeRank G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (existsMassInt F G).imp fun _ h => ⟨h.mass, h.maxIdentity_2, h.maxIdentity_15, h.powEqIoi_2⟩
theorem integrableOnIoi (F G : L2Point L) : IntegrableOn (shiftedRelativeRank F G) (Set.Ioi 0) := integrableOnIoi_2 F G
theorem rankBound (F G : L2Point L) : RealValuedLattice.rankDistance F.pt G.pt ≤ √(ShiftLattice.rank L) * dist F G := rankBound_4 F G
theorem continuousIntegralIdentity : Continuous (integralIdentity : L2Point L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftLattice.rank L)) fun F G =>
    (RealValuedLattice.subBound F.pt G.pt).trans (rankBound F G)).continuous
theorem distIdentity_67 (s : ℝ) (F G : L2Point L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [distEqIoi, shiftedRelativeRank, shiftIdentity_2, ShiftLattice.shiftIdentity_5 _ s, ShiftLattice.relIdentity_14]
theorem distIdentity_43 (s : ℝ) (F G : L2Point L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.integralIdentity - G.integralIdentity) + s ^ 2 * ShiftLattice.rank L :=
  shiftEqIntegralIdentity s F G
theorem distEqIoi_2 (F H : L2Point L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)) := by
  have low : ∀ β, val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt) = shiftedRelativeRank F H (-β) := fun β => by
    rw [shiftedRelativeRank, ← ShiftLattice.relIdentity_14 β, ← ShiftLattice.shift_add, add_neg_cancel, ShiftLattice.shiftEqA, RealValuedLattice.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (shiftedRelativeRank F H), neg_zero, show dist F H ^ 2 = _ from powEqIoi_2 F H,
    integral_add (integrableOnIoi F H) (integrableOnIoi H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem distLeRank {F G : L2Point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftLattice.rank L) :=
  rankBound_6 hδ (RealValuedLattice.relEqZero h₁) (RealValuedLattice.relEqZero h₂)
variable {L' : Type*} [Lattice L'] [ShiftLattice L']
theorem isometryInProof_7 (f : L → L') (hi hvImpl hs hb) : Isometry (chainInfEqLeft f hi hvImpl hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [distEqIoi, shiftedRelativeRank, chainInfEqLeft, ← hs, RealValuedLattice.rel, ← hi, hvImpl]
end L2Point

end ArithmeticProofFramework
