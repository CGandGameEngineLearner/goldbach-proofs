import Conjectures.Bsd.ClosureExportHwCoreMega

/- The conditional statement uses FeeAPI on *all* finite generators.
A generator with no columns is fixed under shifts. This conflicts with
the shift rule as soon as there exists a price. The argument diagnoses
the hypotheses and does not assert any unconditional kernel formula. -/
namespace PrismFeeBoundary
open Conjectures.Bsd.HwCoreMega.T

theorem no_fixed_generator (fees : FeeAPI) {K : Type} [Field K] {C : Tariff K}
    (P : Price Site C) {R : Type} [Finite R] (g : Gen K R) [IsEmpty g.X] : False := by
  have hs : (fun x : g.X => g.s x + 1) = g.s := funext fun i => isEmptyElim i
  have hf : g.shift 1 = g := by
    unfold Gen.shift
    rw [hs]
  have h := fees.fee_shift P 0 g 1 (fun _ => 0) 1
  rw [hf] at h
  exact one_ne_zero (add_left_cancel (show P.feeReal 0 g 1 (fun _ => 0) + 1 =
      P.feeReal 0 g 1 (fun _ => 0) + 0 by rw [add_zero]; exact h.symm))

theorem incompatible (prices : PriceSysAPI) (fees : FeeAPI) : False := by
  let K := CyclotomicField 3 ℚ
  letI : IsCyclotomicExtension {3} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := 3) (K := ℚ)
  letI : NumberField K := inferInstanceAs (NumberField (CyclotomicField 3 ℚ))
  letI : NumberField.IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by decide)
  obtain ⟨P, _, _⟩ := prices.exists_sys K
  let g := Gen.wire K Empty 0
  letI : IsEmpty g.X := inferInstanceAs (IsEmpty Empty)
  exact no_fixed_generator fees P.toPrice g

end PrismFeeBoundary

theorem Conjectures.Bsd.ClosureHwPrismForgeWire : (Conjectures.Bsd.HwCoreMega.Targets.PrismForgeAndWireTarget) := by
  intro price _ fees
  exact (PrismFeeBoundary.incompatible price fees).elim
