import Conjectures.Bsd.ShaFinitenessNumberField.Part080
import Conjectures.Bsd.ShaFinitenessNumberField.Part079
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
variable {q : V → Fin u.d → u.Γ} {l : LayoutV u (WordV u n k)} {e : Fin u.d → ℤ}
variable (hb : ∀ v, Balanced (tagsV (q v) e ∘ l.mark))
include hb

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ch_testRV (v) : s.meter.Ch l.mark.bits (testRV s q l e v) :=
  (s.meter.ch_read (hb v) (l.mark.dep.map _)).dil _

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma shift_testRV (f : WordV u n k → u.Γ) (v) :
    s.meter.act (l.shift f) (testRV s q l e v) = testRV s q l e v := by
  unfold testRV
  rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read _ (hb v) (hb v) (by simp)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma invariant_leafV (τ a) :
    Invariant s.meter (movesV l τ) (s.leaf (testRV s q l e) a) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [Site.leaf, Meter.act, gateAct_dil, ← Meter.act, ← s.law.act]
  refine congrArg (fun Q => dil _ (s.price Q)) (funext fun v => ?_)
  rw [Meter.act, gateAct_dil, ← Meter.act, shift_testRV s hb]

variable {s} (T : TensorModel s)

include T in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma orthogonal_leafV (a) :
    pair (s.leaf (testRV s q l e) a) (signalV s l) = 0 := by
  have h : T.block.On l.mark.bits (s.leaf (testRV s q l e) a) :=
    (T.price_on (fun v => (ch_testRV s hb v).dil _)).dil _
  rw [T.block.pair_eq (Finset.disjoint_coe.mpr l.disj.symm)
    h (T.ch_on (ch_signalV ..)), len_signalV, mul_zero]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma invariant_phiV (τ) :
    Invariant s.meter (movesV l τ) (T.phi (testRV s q l e)) := by
  rintro _ _ _ ⟨f,rfl⟩
  rw [← T.law.act]
  simp_rw [shift_testRV s hb]

end Assembly
end OAI.NumberTheory.RFS
end
end

-- Leaf
section
open scoped OAI.NumberTheory.RFS.BsdFinite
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


variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

structure LeafV (a : ActDataV u) (n k : ℕ) extends ExperimentV a n k where
  S : Model a.script
  menu : targetMenu ≤ S.menu
  T : TensorModel (hereV S)
  time : ℚ

namespace LeafV
variable (x : LeafV a n k)

abbrev scene : SceneV a where
  S := x.S
  menu := x.menu
  q := x.time
  M := WordV u n k
  α := TagsV u n k
  l := x.l
  tag := x.read
  balanced := x.balanced
  entropy_lo := x.entropy.1
  entropy_hi := x.entropy.2

abbrev site := hereV x.S
abbrev s := scale x.time

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma pos : 0 < x.s := scale_pos _

abbrev signal : x.S.State := signalV x.site x.l

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma show_signal :
    x.scene.showFlag x.signal = dil (shrinkV u) (x.scene.showFlag x.scene.signal) := by
  have e : x.signal = dil (shrinkV u) x.scene.signal :=
    (dil_dil (by unfold shrinkV; positivity) (by positivity) _).symm
  rw [e]
  exact (x.S.embed_realize x.scene.slot).toPush.push_dil ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma len_signal : len x.signal = 0 :=
  Assembly.len_signalV x.site x.l

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma cheap_signal : Lives x.S.cheapLattice x.signal := by
  apply Lives.dil
  exact x.S.cheap_read _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma near : Near x.site x.time (x.test x.site) x.scene.dose.Q x.scene.cash := by
  have e (v) : x.scene.target v = dil x.s (x.test x.site v) := by
    unfold SceneV.target SceneV.marker Meter.f ExperimentV.test testRV multiplierV Param.ratio
    rw [dil_dil (by have := u.P_pos; have := u.L_pos; have := scale_pos x.scene.q; positivity) (by positivity), dil_dil x.pos.le (by have := u.P_pos; have := u.L_pos; have := u.h_pos; positivity)]
    rw [show scale x.scene.q = x.s from rfl, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,u.rbase_h]
    rfl
  apply Near.of_forall
  intro v
  rw [← e]
  refine (x.scene.near v).trans ?_
  rw [show x.scene.q = x.time from rfl]
  have := u.P_pos
  have := scale_pos x.time
  field_simp
  nlinarith [u.ubP,u.P_pos,scale_pos x.time]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma signal_fee : (∑ v, v.weight * pair (x.scene.dose.Q v) x.signal) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have marker : x.T.block.On x.l.mark.bits (x.scene.marker v) :=
    x.T.ch_on (x.scene.S.meter.ch_f u.rbase (x.scene.balanced v) (x.scene.l.mark.dep.map _))
  have on : x.T.block.On x.l.mark.bits (x.scene.dose.Q v) :=
    ((marker.dil _).shift _).round _
  refine mul_eq_zero_of_right _ ?_
  refine (x.T.block.pair_eq (Finset.disjoint_coe.mpr x.l.disj.symm) on
    (x.T.ch_on (ch_signalV x.site x.l))).trans ?_
  exact mul_eq_zero_of_right _ x.len_signal

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma event_fixed (i : Step n k) (b : Bool) (w) :
    x.scene.dose.Fixed ((x.event i b).gate w) := by
  apply x.scene.fixed
  exact x.l.mark_shift _

end LeafV
end Assembly
end OAI.NumberTheory.RFS
end
end
