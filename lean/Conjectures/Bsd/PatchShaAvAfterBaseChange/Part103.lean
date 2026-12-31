import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part101
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part102
-- SPDX-License-Identifier: Apache-2.0

-- Complete
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.Complete.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

namespace OAI.NumberTheory.RFS.Jets

variable {u : ParamV}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2700000 in
private lemma specs {D : ActDataVBc u} {s : ℝ} (W : WorkshopVBc D s) (F : Raw.Factory D.arena)
    {M : Type} (l : LayoutVBc u M) (S : SwitchV D.arena M) :
    SpecsVBc W F.arch l S (W.hub F l S) where
  eligible σ := W.eligible F l S (fun i => F.site_zBc S i σ) σ _
  onPool σ := W.onPool F l S (fun i => F.site_zBc S i σ) σ
  clears := W.clears F l S
  idle h σ := W.idle F l S σ (by simp [h])
  inactive σ h := W.idle F l S σ (fun i => S.z_off i σ h)
  ram _ hot w := W.ram F l S w hot
  atP σ := W.center_at F l S σ _ (fun i => F.site_zBc S i σ)
  bridge := W.bridge F l S

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2700000 in
theorem suppliedKitBc (D : ActDataVBc u) (h : D.arena.SuppliedBc) :
    Nonempty (MatrixKitVBc D) := by
  obtain ⟨F⟩ := Conjectures.Bsd.FiniteCalibrationBc.build D.arena h
  exact ⟨F.arch,h.2,fun W _ l S => ⟨_,specs W F l S⟩⟩

end OAI.NumberTheory.RFS.Jets

namespace Conjectures.Bsd.ShaAvArenaV2
open OAI.NumberTheory.RFS
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2700000 in
theorem scalarKitsBc (arena : OAI.NumberTheory.RFS.ArenaTheoryBc) : FiniteArenaBc := by
  obtain ⟨C,h⟩ := arena.limit
  refine ⟨⟨C,fun u hu K nf gal B hB => h u hu K B (fun sp => ?_)⟩⟩
  exact OAI.NumberTheory.RFS.Jets.suppliedKitBc ({sp with K, arena := B} : OAI.NumberTheory.RFS.ActDataVBc u) hB
end Conjectures.Bsd.ShaAvArenaV2
end
