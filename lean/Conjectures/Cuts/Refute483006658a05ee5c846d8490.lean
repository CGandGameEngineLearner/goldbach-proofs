import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureHwTWidthScoreVol

open Conjectures.Bsd.HwCoreMega
open Conjectures.Bsd.HwCoreMega.T

/-- For a generator with no columns, adding a constant to every
column's score leaves the generator unchanged. -/
private theorem empty_shift (K : Type) [Field K] :
    (Gen.wire K Empty 0).shift 1 = Gen.wire K Empty 0 := by
  have e : (fun _ : Empty => (0:ℝ) + 1) = fun _ => (0:ℝ) := by
    funext x
    exact Empty.elim x
  unfold Gen.shift Gen.wire
  dsimp only
  rw [e]

/-- The shift law has no nonemptiness condition. -/
private theorem impossible_fee (fee : FeeAPI) {K : Type} [Field K] {C : Tariff K}
    (P : Price Site C) : False := by
  have e := @FeeAPI.fee_shift fee K Empty _ C _ P 0 (Gen.wire K Empty 0) 0 0 1
  rw [empty_shift] at e
  linarith only [e]

theorem Conjectures.Cuts.Refute483006658a05ee5c846d8490 : ¬ (
Conjectures.Bsd.HwCoreMega.Targets.TPricesAndSysTarget
) := by
  intro main
  obtain ⟨width, score, gets, vol, strip⟩ := Conjectures.Bsd.ClosureHwTWidthScoreVol
  obtain ⟨_, fee, _, sys⟩ := @main width score gets vol strip
  let K := CyclotomicField 3 ℚ
  have cyc : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have tc : NumberField.IsTotallyComplex K :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by decide)
  obtain ⟨H, _, _⟩ := @PriceSysAPI.exists_sys sys K _ _ tc
  exact impossible_fee fee H.toPrice
