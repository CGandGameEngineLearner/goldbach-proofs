module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoAtTop

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

@[ext] structure L2Point (L : Type*) [Lattice L] [ShiftLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftLattice.shift s pt
  integrableOn_rel_pt_shift_base : IntegrableOn (fun r => RealValuedLattice.rel pt (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0)
  integrableOn_rel_base_shift_pt : IntegrableOn (fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r pt)) (Set.Ioi 0)
namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]
def shiftedRelativeRank (F G : L2Point L) (r : ℝ) : ℝ := RealValuedLattice.rel F.pt (ShiftLattice.shift r G.pt)
def l2Dist (F G : L2Point L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r))
theorem integrableOnGtRel_7 : IntegrableOn
    (fun r => RealValuedLattice.rel (ShiftLattice.base : L) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (RealValuedLattice.relEqZero (ShiftLattice.base_le_shift r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : L2Point L := ⟨ShiftLattice.base, ShiftLattice.base_le_shift, integrableOnGtRel_7, integrableOnGtRel_7⟩
def integralIdentity (F : L2Point L) : ℝ := val F.pt
end L2Point
namespace ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem shiftEqA (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem shiftEqA_2 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shiftEqA]
theorem shiftIdentity_5 (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem relIdentity_14 (s : ℝ) (a b : L) : RealValuedLattice.rel (shift s a) (shift s b) = RealValuedLattice.rel a b := by
  simp only [RealValuedLattice.rel, ← OrderIso.map_inf, val_shift]; ring
theorem rankNonneg : 0 ≤ rank L := by
  have := RealValuedLattice.strictMonotoneLe (base_le_shift (L := L) 1 zero_le_one)
  rw [val_shift] at this; linarith
end ShiftLattice
namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem monotoneGtShift (F : L2Point L) : Monotone fun s => ShiftLattice.shift s F.pt := fun s t h => by
  have := (ShiftLattice.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← ShiftLattice.shift_add, add_sub_cancel] at this
private theorem antitoneGtRel (a : L) (G : L2Point L) : Antitone fun r => RealValuedLattice.rel a (ShiftLattice.shift r G.pt) :=
  fun _ _ h => RealValuedLattice.relBound a (G.monotoneGtShift h)
theorem integrableOnGtRel_4 (s : ℝ) (F : L2Point L) :
    IntegrableOn (fun r => RealValuedLattice.rel (ShiftLattice.shift s F.pt) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r (ShiftLattice.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (integrableOnGtIoi_3 (antitoneGtRel F.pt o) F.integrableOn_rel_pt_shift_base (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (ShiftLattice.relIdentity_14 s _ _).symm.trans ?_
    rw [← ShiftLattice.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← ShiftLattice.shift_add] using integrableOnGtIoi_3 (antitoneGtRel _ F) F.integrableOn_rel_base_shift_pt s
def shift (s : ℝ) (F : L2Point L) : L2Point L where
  pt := ShiftLattice.shift s F.pt
  chain t ht := by rw [ShiftLattice.shiftIdentity_5]; exact (ShiftLattice.shift s).monotone (F.chain t ht)
  integrableOn_rel_pt_shift_base := (integrableOnGtRel_4 s F).1
  integrableOn_rel_base_shift_pt := (integrableOnGtRel_4 s F).2
@[simp] theorem shiftIdentity_2 (s : ℝ) (F : L2Point L) : (F.shift s).pt = ShiftLattice.shift s F.pt := rfl
@[simp] theorem baseIdentity_4 : (o : L2Point L).pt = ShiftLattice.base := rfl
theorem integralIdentityIdentity_9 (s : ℝ) (F : L2Point L) : (F.shift s).integralIdentity = F.integralIdentity + s * ShiftLattice.rank L := ShiftLattice.val_shift s F.pt
theorem integrableOnGtRel_3 {F G : L2Point L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => RealValuedLattice.rel a (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r a) = RealValuedLattice.rel (ShiftLattice.shift (-r) o.pt) a :=
    fun r => by rw [← ShiftLattice.relIdentity_14 (-r), ShiftLattice.shiftEqA_2, baseIdentity_4]
  have anti : Antitone fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r a) := fun r r' h => by
    simpa only [back] using RealValuedLattice.relBound_3 (o.monotoneGtShift (neg_le_neg h)) a
  exact ⟨G.integrableOn_rel_pt_shift_base.mono_nonneg (antitoneGtRel a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => RealValuedLattice.relNonneg _ _) (.of_forall fun _ => RealValuedLattice.relBound_3 h₂ _),
    F.integrableOn_rel_base_shift_pt.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => RealValuedLattice.relNonneg _ _)
      (.of_forall fun r => RealValuedLattice.relBound _ ((ShiftLattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ShiftLattice L']
def chainInfEqLeft (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (hvImpl : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ShiftLattice.shift s a) = ShiftLattice.shift s (f a)) (hb : f ShiftLattice.base = ShiftLattice.base)
    (F : L2Point L) : L2Point L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  integrableOn_rel_pt_shift_base := by simpa only [← hb, ← hs, RealValuedLattice.rel, ← hi, hvImpl] using F.integrableOn_rel_pt_shift_base
  integrableOn_rel_base_shift_pt := by simpa only [← hb, ← hs, RealValuedLattice.rel, ← hi, hvImpl] using F.integrableOn_rel_base_shift_pt
end L2Point

end ArithmeticProofFramework
