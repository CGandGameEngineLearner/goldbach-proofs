import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part036
-- SPDX-License-Identifier: Apache-2.0

-- DescentData
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.DescentData.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

variable (u : ParamV)

def fullVBc := tilt (rowsVBc u)
def halfVBc : Fin (rowsVBc u) → ℝ := (1/2 : ℝ) • fullVBc u

variable {u}
  {D : ActDataVBc u} {S : Square D.script}
  (t : Tape S) (m : Meter (F t.Cut))
  (J : ArchKitVBc D.arena) {s : ℝ} (W : WorkshopVBc D s)
  {M : Type} (l : LayoutVBc u M)

structure StartVBc (Y Y₀ : F t.Cut) : Prop where
  candidate : Candidate t m W.port Y₀
  close : dist Y₀ (clip Y (-C0Bc) C0Bc) ≤ mistVBc u
  spread_le : spread t.ht Y₀ ≤ fundVBc u s * mistVBc u ^ 2

variable [t.Register]

def blocksVBc := t.blocks W.coarseProbe

def TVBc (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) := warp (t.act (W.testO J l i β axis))

def stepVBc (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) :=
  (blocksVBc t W).step (fullVBc u) (TVBc t J W l i β axis)

def movementVBc (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut) (o : Fin (rowsVBc u) → ℝ) :=
  let H := (blocksVBc t W).add z o
  dist (TVBc t J W l i β axis H) H

structure ComparatorVBc (Y X : F t.Cut) : Prop where
  close : dist X (clip Y (-C0Bc) C0Bc) ≤ mistVBc u
  symm : Symmetric t l.y.bits X
  motion (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementVBc t J W l i β axis X (halfVBc u) ≤ tolVBc u

def StepChargeVBc : Prop :=
  ∀ (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut),
    SimpleOn {U | t.Small U} z → InCap (-C0Bc) C0Bc z → (blocksVBc t W).Fits z →
      let z' := stepVBc t J W l i β axis z
      let R := (blocksVBc t W).flag (fullVBc u)
      spread t.ht z' ≤ spread t.ht z +
        fundVBc u s * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z' R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R + tolVBc u)

end OAI.NumberTheory.RFS.Arch
end
end

-- DescentStep
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.DescentStep.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Pas Jets Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

variable {u : ParamV} {D : ActDataVBc u} {S : Square D.script}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Arch.FrameVBc.Valid.auto {d : ℕ} [NeZero d] {F : Arch.FrameVBc D d} {c : ℝ}
    (h : F.Valid c) (t : Tape S) [t.Register]
    {I : Set ℕ} {g : u.GridBc d → Gate} (hg : ∀ q, (g q).On I) :
    t.Auto I (F.test g) := by
  let H : Subgroup Gate :=
    { carrier := {g | g.On I}
      mul_mem' := fun ha hb => Gate.On.mul ha hb
      one_mem' := Gate.on_one _
      inv_mem' := fun ha => Gate.On.inv ha }
  have he := h.eligible (H := H) hg
  exact ⟨h.test_good g, he.supp, he.act t⟩

variable (t : Tape S) [t.Register]
  (J : ArchKitVBc D.arena) {s : ℝ} (W : WorkshopVBc D s)
  {M : Type} (l : LayoutVBc u M)
  (i : Fin u.capBc) (β : M → ℤ) (axis : Fin u.dim)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Jets.WorkshopVBc.testO_auto : t.Auto l.bits (W.testO J l i β axis) := by
  rw [WorkshopVBc.testO_eq]
  exact (W.frameO_valid J i axis).auto t (fun _ => l.shift_on _)

namespace Arch

omit [t.Register] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma isometry_TVBc : Isometry (TVBc t J W l i β axis) := isometry_warp _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma T_flagVBc :
    TVBc t J W l i β axis ((blocksVBc t W).flag (fullVBc u)) = (blocksVBc t W).flag (fullVBc u) :=
  (W.testO_tri J l i β axis).offset (W.testO_good ..).rat t (rowsVBc u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cap_stepVBc {a b : ℝ} {z : F t.Cut} (h : InCap a b z) :
    InCap a b (stepVBc t J W l i β axis z) := by
  refine Blocks.cap_step _ _ _ (warp_mono _) ?_ h
  intro c
  exact (warp_shift ..).trans (congrArg (shift · c) (T_flagVBc ..))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma simpleOn_stepVBc (U : Set t.Cut) (base : IsBasisLattice U)
    (hb : ∀ k, (blocksVBc t W).block k ∈ U)
    (hT : Set.MapsTo (t.act (W.testO J l i β axis)).map U U)
    {z : F t.Cut} (hz : SimpleOn U z) :
    SimpleOn U (stepVBc t J W l i β axis z) := by
  refine Blocks.simpleOn_step _ base hb _ (fun x h => ?_) hz
  exact h.warp hT

variable {t W} {m : Meter (F t.Cut)} {z : F t.Cut}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Clean.fitsVBc {T₀} (h : Clean t m W.port T₀ z) :
    (blocksVBc t W).Fits z :=
  fun r => ((h.fresh r).sub hpSnd).split (bucket _ _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Symmetric.fitsVBc {I} (h : Symmetric t I z) :
    (blocksVBc t W).Fits z :=
  fun r => (t.blocks_split ..).mpr fun _ =>
    h.pure (Op.good_block ..) (Op.cost_block ..).le (Op.pure_block ..) r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Candidate.after_stepVBc (h : Candidate t m W.port z) :
    Candidate t m W.port (stepVBc t J W l i β axis z) := by
  obtain ⟨I,hI⟩ := h.recipe
  let I' := I ∪ l.bits
  have recp : SimpleOn {U | t.Recipe m I' U} (stepVBc t J W l i β axis z) := by
    refine simpleOn_stepVBc t J W l i β axis _ (Tape.qhG ..)
      (fun _ => Tape.Recipe.proj (Op.good_block ..) (Op.pure_block ..) (Op.block_idem ..))
      (fun _ hx => Tape.Recipe.map ((W.testO_auto t J l i β axis).mono ?_) hx)
      ⟨h.simple, fun r => (hI r).mono ?_⟩
    · exact Finset.coe_subset.mpr Finset.subset_union_right
    · exact Finset.coe_subset.mpr Finset.subset_union_left
  refine ⟨recp.simple, cap_stepVBc t J W l i β axis h.cap, ⟨I', recp.mem⟩, ?_⟩
  obtain ⟨B,u,hB,hu⟩ := h.spare
  refine ⟨B,u,hB,fun q hq => ?_⟩
  obtain ⟨ho,hf⟩ := hu q hq
  refine ⟨ho, (simpleOn_stepVBc t J W l i β axis _ (t.basis_fresh q) ?_
    (fun _ hx => Tape.Fresh.map hx (W.testO_good ..).rat (W.testO_onPort ..) ho)
    ⟨h.simple, hf⟩).mem⟩
  intro k
  unfold blocksVBc
  rw [t.blocks_block, ← Hom.map_top]
  exact Tape.Fresh.top.map (Op.rat_block ..) (.block ..) (ho.sub_right hpSnd)

end Arch
end OAI.NumberTheory.RFS
end
end
