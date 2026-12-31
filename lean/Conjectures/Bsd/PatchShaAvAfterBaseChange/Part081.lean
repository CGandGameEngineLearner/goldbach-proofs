import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part080
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part079
-- SPDX-License-Identifier: Apache-2.0

-- Geometry
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Geometry.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable  {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)
variable {q : V → Fin u.d → u.ΓBc} {l : LayoutVBc u (WordVBc u n k)} {e : Fin u.d → ℤ}
variable (hb : ∀ v, Balanced (tagsVBc (q v) e ∘ l.mark))
include hb

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ch_testRVBc (v) : s.meter.Ch l.mark.bits (testRVBc s q l e v) :=
  (s.meter.ch_read (hb v) (l.mark.dep.map _)).dil _

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma shift_testRVBc (f : WordVBc u n k → u.ΓBc) (v) :
    s.meter.act (l.shift f) (testRVBc s q l e v) = testRVBc s q l e v := by
  unfold testRVBc
  rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read _ (hb v) (hb v) (by simp)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma invariant_leafVBc (τ a) :
    Invariant s.meter (movesVBc l τ) (s.leaf (testRVBc s q l e) a) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [Site.leaf, Meter.act, gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q => dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act, gateAct_dil, ← Meter.act, shift_testRVBc s hb]

variable {s} (T : TensorModel s)

include T in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma orthogonal_leafVBc (a) :
    pair (s.leaf (testRVBc s q l e) a) (signalVBc s l) = 0 := by
  have h : T.block.On l.mark.bits (s.leaf (testRVBc s q l e) a) :=
    (T.price_on (fun v => (ch_testRVBc s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signalVBc ..)), len_signalVBc, mul_zero]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma invariant_phiVBc (τ) :
    Invariant s.meter (movesVBc l τ) (T.phi (testRVBc s q l e)) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testRVBc s hb]

end Assembly
end OAI.NumberTheory.RFS
end
end

-- Leaf
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Leaf.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P087 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal


variable {u : ParamV} {a : ActDataVBc u} {n k : ℕ}

structure LeafVBc (a : ActDataVBc u) (n k : ℕ) extends ExperimentVBc a n k where
  S : Model a.script
  menu : targetMenu ≤ S.menu
  T : TensorModel (hereVBc S)
  time : ℚ

namespace LeafVBc
variable (x : LeafVBc a n k)

abbrev scene : SceneVBc a where
  S := x.S
  menu := x.menu
  q := x.time
  M := WordVBc u n k
  α := TagsVBc u n k
  l := x.l
  tag := x.read
  balanced := x.balanced
  entropy_lo := x.entropy.1
  entropy_hi := x.entropy.2

abbrev site := hereVBc x.S
abbrev s := scale x.time

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma pos : 0 < x.s := scale_pos _

abbrev signal : x.S.State := signalVBc x.site x.l

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma show_signal :
    x.scene.showFlag x.signal = dil (shrinkVBc u) (x.scene.showFlag x.scene.signal) := by
  have e : x.signal = dil (shrinkVBc u) x.scene.signal :=
    (dil_dil (by unfold shrinkVBc; positivity) (by positivity) _).symm
  rw [e]
  exact (x.S.embed_realize x.scene.slot).toPush.push_dil ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma len_signal : len x.signal = 0 :=
  Assembly.len_signalVBc x.site x.l

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma cheap_signal : Lives x.S.cheapLattice x.signal := by
  apply Lives.dil
  exact x.S.cheap_read _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma near : Near x.site x.time (x.test x.site) x.scene.dose.Q x.scene.cash := by
  have e (v) : x.scene.target v = dil x.s (x.test x.site v) := by
    unfold SceneVBc.target SceneVBc.marker Meter.f ExperimentVBc.test testRVBc multiplierVBc Param.ratio
    rw [dil_dil (by have := u.P_posBc; have := u.L_posBc; have := scale_pos x.scene.q; positivity) (by positivity), dil_dil x.pos.le (by have := u.P_posBc; have := u.L_posBc; have := u.h_posBc; positivity)]
    rw [show scale x.scene.q = x.s from rfl, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,u.rbase_hBc]
    rfl
  apply Near.of_forall
  intro v
  rw [← e]
  refine (x.scene.near v).trans ?_
  rw [show x.scene.q = x.time from rfl]
  have := u.P_posBc
  have := scale_pos x.time
  field_simp
  nlinarith [u.ubPBc,u.P_posBc,scale_pos x.time]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma signal_fee : (∑ v, v.weight * pair (x.scene.dose.Q v) x.signal) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have marker : x.T.block.On x.l.mark.bits (x.scene.marker v) :=
    x.T.ch_on (x.scene.S.meter.ch_f u.rbaseBc (x.scene.balanced v) (x.scene.l.mark.dep.map _))
  have on : x.T.block.On x.l.mark.bits (x.scene.dose.Q v) :=
    ((marker.dil _).shift _).round _
  refine mul_eq_zero_of_right _ ?_
  refine (x.T.block.pair_eq (Finset.disjoint_coe.mpr x.l.disj.symm) on
    (x.T.ch_on (ch_signalVBc x.site x.l))).trans ?_
  exact mul_eq_zero_of_right _ x.len_signal

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma event_fixed (i : Step n k) (b : Bool) (w) :
    x.scene.dose.Fixed ((x.event i b).gate w) := by
  apply x.scene.fixed
  exact x.l.mark_shift _

end LeafVBc
end Assembly
end OAI.NumberTheory.RFS
end
end
