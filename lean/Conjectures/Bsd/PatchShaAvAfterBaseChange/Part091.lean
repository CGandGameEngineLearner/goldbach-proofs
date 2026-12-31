import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part090
-- SPDX-License-Identifier: Apache-2.0

-- Top
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Top.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

namespace OAI.NumberTheory.RFS
namespace Assembly

set_option maxRecDepth 21000 in
set_option maxHeartbeats 3700000 in
theorem impossibleVBc  (init : InitialTheory) (ops : OpsTheory)
    (edges : EdgeCollisionVBc) (acv : AccessVBc) : ArenaTheoryBc := by

  have _ := init
  have _ := ops
  have _ := acv
  obtain ⟨C, -, hstart⟩ := InitialTheory.start
  refine ⟨⟨1e30 * C, ?_⟩⟩
  intro u hu K nf gal arena hasKit q hq

  obtain ⟨sp, sp₁, sp₂⟩ := spectator
  let a : ActDataVBc u := { sp with K, arena }
  obtain ⟨S₀, hmenu, ho⟩ := hstart a.script ⟨arena.imag, sp₁, sp₂⟩ sp.room

  obtain ⟨kit⟩ := hasKit sp
  obtain ⟨ac, hactive⟩ := AccessVBc.activate a kit
  have hi : ∃ m : Requested a.script targetMenu, ∀ q, ac.bill q (hereVBc m.val).budget ≤ 1 := by
    refine ⟨⟨S₀, by rw [hmenu]; exact le_top⟩, fun s => ?_⟩
    rw [bill_hereVBc]
    exact ac.opening hu ho s
  obtain ⟨m, T, approx⟩ := Tensorization.tensorize
    (OpsTheory.space (D := a.script) a.arena.unram targetMenu_countable)
    ac.bill ac.isFee hi

  exact contradictionVBc edges approx (hactive m.val m.prop T q hq)

end Assembly
end OAI.NumberTheory.RFS
end
