import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Iterate

/- Final assembly, adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble.lean, Apache-2.0. The auxiliary modules specify the sources of the individual stages. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

variable {c : Scale}

/-- Plug together one stage of advancement -/
theorem advance
    (large : radixFee (radixD c.M) ≤ c.r0)
    (π : c.Partition) (s : Stage c)
    (box : Box s.layout s.focus) :
    Advance π s := by
  intro r
  obtain ⟨m⟩ := mid s r large
  let g := Splice.spliced π (Substitute.cell m box)
  refine ⟨Compile.rep g, g.part s.Waste, g.saving, fun x => ?_⟩
  rw [Compile.rep_eval]
  exact g.near x

theorem speed (large : radixFee (radixD c.M) ≤ c.r0) (boxed : Boxed c) : c.Speed := by
  obtain ⟨layout, boxes⟩ := boxed
  apply iterate layout
  rintro π s rfl
  obtain ⟨box⟩ := boxes s.focus
  exact advance large π s box

open Filter

theorem fromBoxes (box : BoxAPI) : SpeedAPI := by
  constructor
  intro k hk fail
  have all := box.boxes k hk fail
  unfold Scale.Large at all ⊢
  refine all.mono fun M hm => ?_
  refine (hm.and (eventually_ge_atTop (radixFee (radixD M)))).mono ?_
  rintro R₀ ⟨h₀,bound⟩
  refine h₀.mono fun R hr => hr.mono fun dS hd => ?_
  intro t tk tm t₀ tr td
  refine speed ?_ (hd t tk tm t₀ tr td)
  rw [t.r0_eq, tm, t₀]
  exact bound.trans Nat.lt_two_pow_self.le

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

theorem Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1 : (Conjectures.Bsd.ShaFlatsIndstepV1.Speed.BoxAPI → Conjectures.Bsd.ShaFlatsIndstepV1.SpeedAPI) := by
  exact Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble.fromBoxes
