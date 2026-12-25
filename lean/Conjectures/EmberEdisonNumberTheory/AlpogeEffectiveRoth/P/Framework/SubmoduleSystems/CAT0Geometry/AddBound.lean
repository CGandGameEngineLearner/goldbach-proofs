module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.L2Point
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.ConvexOnUniv

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open RealValuedLattice ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : L2Point L)

theorem valueNonneg_284 (r : ℝ) : 0 ≤ shiftedRelativeRank F G r := relNonneg _ _

theorem antitoneInProof_16 : Antitone (shiftedRelativeRank F G) := fun _ _ h => relBound _ (G.monotoneGtShift h)

theorem addBound_423 (r r' : ℝ) : shiftedRelativeRank F H (r + r') ≤ shiftedRelativeRank F G r + shiftedRelativeRank G H r' := by
  have := relBound_2 F.pt (ShiftLattice.shift r G.pt) (ShiftLattice.shift (r + r') H.pt)
  rwa [shift_add, relIdentity_14, ← shift_add] at this

theorem integralIdentityIdentity_17 (r : ℝ) : shiftedRelativeRank F G (-r) = shiftedRelativeRank G F r + (F.integralIdentity - G.integralIdentity) + r * rank L := by
  have h := subEqRel F.pt (ShiftLattice.shift (-r) G.pt)
  have back : ShiftLattice.shift r (ShiftLattice.shift (-r) G.pt) = G.pt := by rw [shiftIdentity_5, shiftEqA_2]
  rw [val_shift, ← relIdentity_14 r (ShiftLattice.shift (-r) G.pt), back] at h
  simp only [shiftedRelativeRank, integralIdentity]
  linarith

theorem valueEqZero_266 {r : ℝ} (hr : 0 ≤ r) : shiftedRelativeRank F F r = 0 := relEqZero (F.chain r hr)

theorem subLeRank {r r' : ℝ} (h : r ≤ r') : shiftedRelativeRank F G r - shiftedRelativeRank F G r' ≤ (r' - r) * rank L := by
  have h₁ := addBound_423 F G G r' (-(r' - r))
  rw [integralIdentityIdentity_17, valueEqZero_266 G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuousInProof_38 : Continuous (shiftedRelativeRank F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg rankNonneg dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [subLeRank F G h]
  · linarith [antitoneInProof_16 F G h]

theorem shiftBound_3 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ' G.pt) + val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ G.pt) ≤
    val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ' G.pt) + val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) := by
  have hF := F.monotoneGtShift hβ
  have hG := G.monotoneGtShift hγ
  rw [← val_sup_add_val_inf, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (strictMonotoneLe (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem shiftEqIntegralIdentity_2 (β γ : ℝ) : val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) =
    F.integralIdentity + β * rank L - shiftedRelativeRank F G (γ - β) := by
  rw [shiftedRelativeRank, ← relIdentity_14 β, ← shift_add, add_sub_cancel, rel, val_shift, integralIdentity, sub_sub_cancel]

theorem convexOnIci : ConvexOn ℝ univ (shiftedRelativeRank F G) := by
  refine convexOnUniv_2 (continuousInProof_38 F G) fun r h pos => ?_
  have := shiftBound_3 F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [shiftEqIntegralIdentity_2, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrableOnGtIoi_11 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrableOnIoi_2 : IntegrableOn (shiftedRelativeRank F G) (Ioi 0) := by
  have mulMemOfReal : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrableOnGtIoi_11 F.integrableOn_rel_pt_shift_base mulMemOfReal).add (integrableOnGtIoi_11 G.integrableOn_rel_base_shift_pt mulMemOfReal)).mono_nonneg
    (continuousInProof_38 F G).aestronglyMeasurable (.of_forall (valueNonneg_284 F G)) (.of_forall fun r => ?_)
  have := addBound_423 F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendstoAtTop_11 : Tendsto (shiftedRelativeRank F G) atTop (𝓝 0) :=
  tendstoAtTop_10 (antitoneInProof_16 F G) (valueNonneg_284 F G) (integrableOnIoi_2 F G)

theorem tendstoGtRank : Tendsto (fun r => shiftedRelativeRank F G r + r * rank L) atBot (𝓝 (F.integralIdentity - G.integralIdentity)) := by
  have := ((tendstoAtTop_11 G F).comp tendsto_neg_atBot_atTop).add_const (F.integralIdentity - G.integralIdentity)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := integralIdentityIdentity_17 F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem valueNonneg_85 : 0 ≤ l2Dist F G := Real.sqrt_nonneg _

theorem powEqIoi_2 : l2Dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (valueNonneg_284 F G r) (valueNonneg_284 G F r)))

theorem powBoundInProof_851 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    l2Dist F H ^ 2 ≤ l2Dist F G ^ 2 / t + l2Dist G H ^ 2 / t' := by
  have int : ∀ F G : L2Point L, IntegrableOn (fun r => shiftedRelativeRank F G r + shiftedRelativeRank G F r) (Ioi 0) := fun F G =>
    (integrableOnIoi_2 F G).add (integrableOnIoi_2 G F)
  have scale : ∀ (F G : L2Point L) {t : ℝ}, 0 < t →
      l2Dist F G ^ 2 / t = 2 * ∫ r in Ioi 0, (shiftedRelativeRank F G (t * r) + shiftedRelativeRank G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => shiftedRelativeRank F G r + shiftedRelativeRank G F r) 0 ht, mul_zero, powEqIoi_2, smul_eq_mul]
    ring
  have i₁ := integrableOnGtIoi_11 (int F G) ht
  have i₂ := integrableOnGtIoi_11 (int G H) ht'
  rw [scale F G ht, scale G H ht', powEqIoi_2, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := addBound_423 F G H (t * r) (t' * r)
  have h₂ := addBound_423 H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem addBound_215 (h₁ : 0 < l2Dist F G) (h₂ : 0 < l2Dist G H) : l2Dist F H ≤ l2Dist F G + l2Dist G H := by
  have pos := add_pos h₁ h₂
  have := powBoundInProof_851 F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end L2Point
end ArithmeticProofFramework
