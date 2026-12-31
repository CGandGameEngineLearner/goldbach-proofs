import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part081
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part084
-- SPDX-License-Identifier: Apache-2.0

-- Harvest
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Harvest.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P108 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal


variable {u : ParamV} {a : ActDataVBc u} {n k : ℕ}

namespace LeafVBc
variable (x : LeafVBc a n k)

def gap (i : Step n k) (b : Bool) (M N : x.scene.Cut) : ℝ :=
  ∑ w ∈ (x.event i b).ev,
    dist (x.scene.dose.bar x.scene.slot w u.P
      ((x.scene.P.vert (Op.gate ((x.event i b).gate w))).map M))
      (x.scene.dose.bar x.scene.slot w u.P N)

def toll (i : Step n k) (b : Bool) (M N : x.scene.Cut) : ℝ :=
  proxyVBc u x.s a.script.g (x.event i b).ev.card
    (x.scene.dose.cost x.scene.slot M)
    (x.scene.dose.cost x.scene.slot N)
    (x.gap i b M N)

def credit (M : x.scene.Cut) := pair (indic M) (x.scene.showFlag x.signal)

open MeasureTheory


set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma window_size : volume.real window ≤ 1e21 := by
  norm_num [window,Real.volume_real_Ioc,Param.C0]

variable {J K : x.scene.Flag}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma credit_integral (hj : x.scene.Test J) :
    (∫ t in window, x.credit (cut J t)) = pair J (x.scene.showFlag x.signal) := by
  rw [← spread_pair,
    hj.simple.spread_eq (by simp) hj.cap, ind_top, pair_anchor_left,
    (x.S.embed_realize x.scene.slot).len_push, x.len_signal]
  simp only [mul_zero, zero_add]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma cost_small (hj : x.scene.Test J) :
    SmallIntegral window (fun t => x.scene.dose.cost x.scene.slot (cut J t)) (u.X ^ 52 * x.s) :=
  ⟨hj.simple.integrableOn _, hj.cost.trans
    (by
        change scale x.scene.q * _ ≤ _ * scale x.scene.q
        rw [mul_comm _ (scale x.scene.q)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.X0Bc (by decide)) (scale_pos _).le)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma toll_small (hj : x.scene.Test J) (hk : x.scene.Test K)
    {i} (b) (h : x.scene.Tracks J (x.switch i) K) :
    SmallIntegral window (fun t => x.toll i b (cut J t) (cut K t)) (x.s / (u.Y : ℝ) ^ 15) := by
  refine proxy_smallVBc window_size x.pos a.script.g_pos (x.event i b).card_pos
    (x.event i b).mass (x.cost_small hj) (x.cost_small hk) ?_
  simp_rw [gap, dist_comm _ (x.scene.dose.bar _ _ _ (cut K _))]
  have t := discrepancyVBc (x.event i b).ne x.pos window ?_ (h _ _ (x.realizes i b))
  · convert t using 1
    funext w
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [x.scene.cut_screen, x.scene.cut_screen, SceneVBc.targetFlag, BAction.cut_route]
    rfl
  · intro w
    rw [rate_F, (x.scene.grade w).total_eq]
    have e : total x.scene.Cut = _ := x.scene.vol
    change u.P * total x.scene.Cut ≤ _
    rw [e, actSlot_width]
    change u.P * (x.s * _) ≤ _
    rw [mul_comm x.s u.P]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right x.pos.le (by norm_num)) u.P_posBc.le

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma harvest (h : x.scene.Active) :
    ∃ (M : x.scene.Cut) (N : Step n k → x.scene.Cut),
      x.scene.S.Mask x.scene.slot M ∧ (∀ i, x.scene.S.Mask x.scene.slot (N i)) ∧
      AheadVBc (targetVBc u) x.s (x.credit M) (fun i b => x.toll i b M (N i)) := by
  obtain ⟨J,hj,sig,tr⟩ := h
  choose K hk track using (fun i => tr (x.switch i))
  obtain ⟨t,-,good⟩ := aheadVBc measurableSet_Ioc window_size x.dim x.pos
    (hj.simple.integrableOn x.credit)
    (by
      have nn : 0 ≤ shrinkVBc u := by unfold shrinkVBc; positivity
      rw [x.credit_integral hj, x.show_signal, pair_dil_right nn]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left sig nn)
      change x.s / _ ≤ shrinkVBc u * (x.s / _)
      rw [shrinkVBc, div_mul_div_comm, one_mul, ← pow_add])
    (fun i b => x.toll_small hj (hk i) b (track i))
  exact ⟨_, _, hj.mask t, fun i => (hk i).mask t, good⟩

end LeafVBc
end Assembly
end OAI.NumberTheory.RFS
end
end

-- Project
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Project.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal

variable {u : ParamV} {a : ActDataVBc u} {n k : ℕ}


namespace ExperimentVBc
variable (x : ExperimentVBc a n k) (S : Model a.script) {d : ℝ}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cheap {A y} (h : S.meter.Ch A y) (t) : S.Cheap (cut y t) := by
  obtain ⟨z,_,rfl⟩ := h
  rw [Meter.eval, Meter.act, cut_gateAct, S.action]
  exact Tape.Cheap.motion (S.cheap_dial _ t) _

def projection (hd : 0 < d) (q : Nat.Primes) :
    Projection S.meter x.moves (S.V d).obj.Cut d where
  read := S.readout q d
  grade := S.grade_readout q hd.le
  add h h' := S.push_readout_cadd q hd.le (cheap S h) (cheap S h')
  gate g y z := by
    rw [Meter.act, S.action, S.push_readout_motion q hd.le, S.push_readout_motion q hd.le,
      pair_gateAct]
  dom := {z | (S.V d).Good z}
  lattice := (S.V d).lattice_good
  top_mem := (S.V d).good_top
  bot_mem := (S.V d).good_bot
  mem _ := (S.neutral_readout ..).good
  link i b := ((x.event i b).probe S.toCabinet d).link
  free i b y z h := by
    apply (x.event i b).free _ _ (S.neutral_readout ..) (S.neutral_readout ..)
    intro w _
    rw [← S.readout_motion, ← S.action, h ((x.event i b).gate w) (x.allowed i b w)]

def family (hd : 0 < d) : Family S.meter x.moves where
  d := d
  pos := hd
  M := (S.V d).obj.Cut
  proj := x.projection S hd
  limit := S.dist_push_readout_tendsto hd.le

end ExperimentVBc
end Assembly
end OAI.NumberTheory.RFS
end
end

-- Transform
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Transform.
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
open Terminal Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u

variable [FlagTheory.{u}] {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M]
    {m : Meter (F L)} {moves : Moves n k} {d : ℝ}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
theorem AheadVBc.won {v s z : ℝ} {c : Step n k → Bool → ℝ}
    (h : AheadVBc v s z c) (hs : 0 < s)
    (p : Projection m moves M d)
    {S H : F L} (tr : len S = 0)
    {x : F M} {y : Step n k → F M} {b : ℝ}
    (hx : SimpleOn p.dom x) (hy : ∀ i, SimpleOn p.dom (y i))
    (close : dist (shift x b) (dil s (p.showFlag H)) ≤ √d * s)
    (sig : z * d ≤ pair x (p.showFlag S))
    (cost : ∀ i t, (p.link i t).cost x (y i) ≤ c i t * d) :
    p.Won S H v := by
  have pos := inv_pos.mpr hs
  refine ⟨dil s⁻¹ (shift x b), fun i => dil s⁻¹ (shift (y i) b),
    (hx.shift _).dil _, fun i => ((hy i).shift _).dil _, ?_, ?_⟩
  · rw [← inv_dil_dil hs (p.showFlag H), dist_dil pos.le, inv_mul_le_iff₀ hs, mul_comm]
    exact close
  have ht : len (p.showFlag S) = 0 := by
    rw [Projection.showFlag, p.grade.len_push, tr, mul_zero]
  simp only [Projection.merit, pair_dil_left pos.le, pair_shift_left, ht, mul_zero, add_zero, Link.cost_dil _ pos, Link.cost_shift, ← Finset.mul_sum]
  have sum_le : ∑ i, ∑ t, (p.link i t).cost x (y i) ≤ (∑ i, ∑ t, c i t) * d := by
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => cost i t
  rw [mul_left_comm _ s⁻¹, mul_left_comm width, ← mul_sub, le_inv_mul_iff₀ hs]
  unfold AheadVBc at h
  linarith only [mul_le_mul_of_nonneg_right h p.grade.nonneg,
    mul_le_mul_of_nonneg_left sum_le width_pos.le,
    mul_le_mul_of_nonneg_left sig (Nat.cast_nonneg (α := ℝ) n)]

end Assembly
end OAI.NumberTheory.RFS
end
end
