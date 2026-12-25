module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.Isometry

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem integrableOnGtShift (F H : L2Point L) :
    IntegrableOn (fun β => val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (shiftedRelativeRank F H) (Ioi (-0)) := by rw [neg_zero]; exact integrableOnIoi F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : ShiftLattice.shift β (ShiftLattice.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shiftEqA]
  dsimp only
  rw [shiftedRelativeRank, ← relIdentity_14 β, back, RealValuedLattice.rel, inf_comm]

theorem distEqShift (F H H' : L2Point L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : L2Point L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt)) (Ioi 0) :=
    fun H => integrableOnIoi H F
  have e₁ : EqOn (fun β => (val (ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt)) -
      (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ ShiftLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrableOnGtShift F H').sub (integrableOnGtShift F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrableOnGtShift F H') (integrableOnGtShift F H), integral_sub (high H') (high H), sub_div,
    distEqIoi_2, distEqIoi_2]
  ring

end L2Point
end ArithmeticProofFramework
