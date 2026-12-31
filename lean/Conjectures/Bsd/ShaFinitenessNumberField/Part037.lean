import Conjectures.Bsd.ShaFinitenessNumberField.Part036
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

def fullV := tilt (rowsV u)
def halfV : Fin (rowsV u) → ℝ := (1/2 : ℝ) • fullV u

variable {u}
  {D : ActDataV u} {S : Square D.script}
  (t : Tape S) (m : Meter (F t.Cut))
  (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
  {M : Type} (l : LayoutV u M)

structure StartV (Y Y₀ : F t.Cut) : Prop where
  candidate : Candidate t m W.port Y₀
  close : dist Y₀ (clip Y (-C0) C0) ≤ mistV u
  spread_le : spread t.ht Y₀ ≤ fundV u s * mistV u ^ 2

variable [t.Register]

def blocksV := t.blocks W.coarseProbe

def TV (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) := warp (t.act (W.testO J l i β axis))

def stepV (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) :=
  (blocksV t W).step (fullV u) (TV t J W l i β axis)

def movementV (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut) (o : Fin (rowsV u) → ℝ) :=
  let H := (blocksV t W).add z o
  dist (TV t J W l i β axis H) H

structure ComparatorV (Y X : F t.Cut) : Prop where
  close : dist X (clip Y (-C0) C0) ≤ mistV u
  symm : Symmetric t l.y.bits X
  motion (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementV t J W l i β axis X (halfV u) ≤ tolV u

def StepChargeV : Prop :=
  ∀ (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut),
    SimpleOn {U | t.Small U} z → InCap (-C0) C0 z → (blocksV t W).Fits z →
      let z' := stepV t J W l i β axis z
      let R := (blocksV t W).flag (fullV u)
      spread t.ht z' ≤ spread t.ht z +
        fundV u s * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z' R - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair z R + tolV u)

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

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Arch.FrameV.Valid.auto {d : ℕ} [NeZero d] {F : Arch.FrameV D d} {c : ℝ}
    (h : F.Valid c) (t : Tape S) [t.Register]
    {I : Set ℕ} {g : u.Grid d → Gate} (hg : ∀ q, (g q).On I) :
    t.Auto I (F.test g) := by
  let H : Subgroup Gate :=
    { carrier := {g | g.On I}
      mul_mem' := fun ha hb => Gate.On.mul ha hb
      one_mem' := Gate.on_one _
      inv_mem' := fun ha => Gate.On.inv ha }
  have he := h.eligible (H := H) hg
  exact ⟨h.test_good g, he.supp, he.act t⟩

variable (t : Tape S) [t.Register]
  (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
  {M : Type} (l : LayoutV u M)
  (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Jets.WorkshopV.testO_auto : t.Auto l.bits (W.testO J l i β axis) := by
  rw [WorkshopV.testO_eq]
  exact (W.frameO_valid J i axis).auto t (fun _ => l.shift_on _)

namespace Arch

omit [t.Register] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma isometry_TV : Isometry (TV t J W l i β axis) := isometry_warp _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma T_flagV :
    TV t J W l i β axis ((blocksV t W).flag (fullV u)) = (blocksV t W).flag (fullV u) :=
  (W.testO_tri J l i β axis).offset (W.testO_good ..).rat t (rowsV u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cap_stepV {a b : ℝ} {z : F t.Cut} (h : InCap a b z) :
    InCap a b (stepV t J W l i β axis z) := by
  refine Blocks.cap_step _ _ _ (warp_mono _) ?_ h
  intro c
  exact (warp_shift ..).trans (congrArg (shift · c) (T_flagV ..))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma simpleOn_stepV (U : Set t.Cut) (base : IsBasisLattice U)
    (hb : ∀ k, (blocksV t W).block k ∈ U)
    (hT : Set.MapsTo (t.act (W.testO J l i β axis)).map U U)
    {z : F t.Cut} (hz : SimpleOn U z) :
    SimpleOn U (stepV t J W l i β axis z) := by
  refine Blocks.simpleOn_step _ base hb _ (fun x h => ?_) hz
  exact h.warp hT

variable {t W} {m : Meter (F t.Cut)} {z : F t.Cut}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Clean.fitsV {T₀} (h : Clean t m W.port T₀ z) :
    (blocksV t W).Fits z :=
  fun r => ((h.fresh r).sub hpSnd).split (bucket _ _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Symmetric.fitsV {I} (h : Symmetric t I z) :
    (blocksV t W).Fits z :=
  fun r => (t.blocks_split ..).mpr fun _ =>
    h.pure (Op.good_block ..) (Op.cost_block ..).le (Op.pure_block ..) r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma Candidate.after_stepV (h : Candidate t m W.port z) :
    Candidate t m W.port (stepV t J W l i β axis z) := by
  obtain ⟨I,hI⟩ := h.recipe
  let I' := I ∪ l.bits
  have recp : SimpleOn {U | t.Recipe m I' U} (stepV t J W l i β axis z) := by
    refine simpleOn_stepV t J W l i β axis _ (Tape.qhG ..)
      (fun _ => Tape.Recipe.proj (Op.good_block ..) (Op.pure_block ..) (Op.block_idem ..))
      (fun _ hx => Tape.Recipe.map ((W.testO_auto t J l i β axis).mono ?_) hx)
      ⟨h.simple, fun r => (hI r).mono ?_⟩
    · exact Finset.coe_subset.mpr Finset.subset_union_right
    · exact Finset.coe_subset.mpr Finset.subset_union_left
  refine ⟨recp.simple, cap_stepV t J W l i β axis h.cap, ⟨I', recp.mem⟩, ?_⟩
  obtain ⟨B,u,hB,hu⟩ := h.spare
  refine ⟨B,u,hB,fun q hq => ?_⟩
  obtain ⟨ho,hf⟩ := hu q hq
  refine ⟨ho, (simpleOn_stepV t J W l i β axis _ (t.basis_fresh q) ?_
    (fun _ hx => Tape.Fresh.map hx (W.testO_good ..).rat (W.testO_onPort ..) ho)
    ⟨h.simple, hf⟩).mem⟩
  intro k
  unfold blocksV
  rw [t.blocks_block, ← Hom.map_top]
  exact Tape.Fresh.top.map (Op.rat_block ..) (.block ..) (ho.sub_right hpSnd)

end Arch
end OAI.NumberTheory.RFS
end
end
