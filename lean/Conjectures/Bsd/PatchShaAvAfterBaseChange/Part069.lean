import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part066
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P112
-- SPDX-License-Identifier: Apache-2.0

-- Account
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Account.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC

structure AccountVBc {u : ParamV} (d : ActDataVBc u) where
  bill : ℚ → (Fee d.script → ℝ) → ℝ
  isFee q : IsFee (bill q)
  congr {q f f'} :
    (∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) → bill q f = bill q f'
  opening {C f} :
    1e30 * C ≤ u.L → Opening C d.script f → ∀ q, bill q f ≤ 1

end OAI.NumberTheory.RFS
end

-- ActivationInterface
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Interface.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter MeasureTheory Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
open scoped BigOperators

namespace Activation

namespace SceneVBc


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

structure Test (J : c.Flag) : Prop where
  simple : Simple J
  cap : InCap (-(2*C0Bc)) (2*C0Bc) J
  mask (t) : c.S.Mask c.slot (cut J t)
  cost : (∫ t in window, c.dose.cost c.slot (cut J t))
    ≤ scale c.q * u.X ^ 51

def targetFlag (sh : c.M → u.ΓBc) (J₀ : c.Flag) :=
  c.P.route (fun _ => c.l.shift sh) J₀

def Tracks (J₀ : c.Flag) (s : SwitchV d.arena c.M) (J : c.Flag) : Prop :=
  ∀ ev sh, s.Realizes ev sh c.tag →
    (𝔼 w ∈ ev, dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀)) ^ 2)
      ≤ scale c.q * u.P / u.L ^ (0.01:ℝ)

def Active : Prop :=
  ∃ J₀, c.Test J₀ ∧
    scale c.q / (u.Y : ℝ) ^ 3 ≤ pair J₀ (c.showFlag c.signal) ∧
    ∀ s, ∃ J, c.Test J ∧ c.Tracks J₀ s J

end SceneVBc
end Activation

class ActivationTheoryVBc    : Prop where
  activate {u : ParamV} (d : ActDataVBc u) (kit : Jets.MatrixKitVBc d) :
    ∃ ac : AccountVBc d, ∀ c : Activation.SceneVBc d,
      c.Tensor → ac.bill c.q c.S.fee ≤ 21 → c.Active

end OAI.NumberTheory.RFS
end
end

-- Depth
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Depth.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

open Budget Filter Topology
variable (N : ℕ) [NeZero N]

def ledge (i : Fin (N+1)) : c.Cut := c.S.suffix c.slot (thinner c.q N i)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ledge_zero : c.ledge N 0 = ⊤ := by simp [ledge,thinner]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma last : thinner c.q N (Fin.last N) = some (actSlot c.q) := by
  rw [thinner, dite_eq_left (by simpa using NeZero.pos N)]
  congr 1
  refine OAI.NumberTheory.RankCircuits.Square.Stamp.ext rfl rfl ?_
  simp [thinSlot]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ledge_last : c.ledge N (Fin.last N) = ⊥ := by
  rw [ledge, last]
  exact c.S.suffix_self c.slot

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma ledge_anti : Antitone (c.ledge N) := by
  intro i j h
  unfold ledge
  cases hi : thinner c.q N i with
  | none => simp
  | some t =>
    let ti : c.S.menu := ⟨t, c.menu (thinner_spec _ _ _ _ hi).1⟩
    cases hj : thinner c.q N j with
    | none =>
      rw [thinner] at hi hj
      split at hi
      · rw [dite_eq_left ((by assumption : 0 < i.val).trans_le h)] at hj; cases hj
      · cases hi
    | some v =>
      let tj : c.S.menu := ⟨v, c.menu (thinner_spec _ _ _ _ hj).1⟩
      refine c.S.suffix_anti (show ti.val.Thin tj.val from ?_)
        (show tj.val.Thin c.slot.val from (thinner_spec _ _ _ _ hj).2)
      change t.Thin v
      unfold thinner at hi hj
      split at hi <;> cases hi
      split at hj <;> cases hj
      refine ⟨rfl, ?_⟩
      simp only [thinSlot]
      gcongr
      · exact (scale_pos _).le
      · exact h

def depth : c.Flag :=
  assemble _ (c.ledge N ∘ mark u.rbaseBc N)

omit   [NeZero N] in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma mark_left (u : ParamV) (t : ℝ) :
    ∀ᶠ r in 𝓝[≤] t, mark u.rbaseBc N r = mark u.rbaseBc N t := by
  have h : Tendsto (fun r => N * u.L * r) (𝓝[≤] t) (𝓝[≤] (N * u.L * t)) :=
    (continuousWithinAt_id.const_mul _).tendsto_nhdsWithin
      (fun _ h => mul_le_mul_of_nonneg_left (show _ ≤ t from h)
        (show 0 ≤ N * u.L by have := u.L_posBc; positivity))
  filter_upwards [tendsto_pure.mp ((tendsto_ceil_left_pure_ceil _).comp h)] with r hr
  rw [← u.rbase_LBc] at hr
  exact Fin.ext (congrArg (fun i : ℤ => min N i.toNat) hr)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma edge_left (t : ℝ) (ht : t ≤ 0) :
    c.ledge N (mark u.rbaseBc N t) = ⊤ := by
  rw [show mark u.rbaseBc N t = 0 by
    apply Fin.ext
    change min N ⌈_⌉₊ = 0
    rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by have := u.rbaseBc.L_pos; positivity) ht), Nat.min_zero], ledge_zero]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma edge_right (t : ℝ) (ht : 1 / u.L < t) :
    c.ledge N (mark u.rbaseBc N t) = ⊥ := by
  rw [show mark u.rbaseBc N t = Fin.last N by
    apply Fin.ext
    exact min_eq_left (Nat.le_ceil _ |>.trans' (by
      rw [mul_assoc,u.rbase_LBc]
      exact le_mul_of_one_le_right (by positivity)
        ((div_lt_iff₀' u.L_posBc).mp ht).le) |> Nat.cast_le.mp), ledge_last]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cut_depth (t : ℝ) : cut (c.depth N) t = c.ledge N (mark u.rbaseBc N t) := by
  refine congrFun (cut_assemble (isFil_bounded _ (fun _ _ h =>
    c.ledge_anti N (monotone_mark u.rbaseBc N h)) ?_ _ _ (c.edge_left N) (c.edge_right N))) t
  intro t
  exact (tendsto_pure.mpr ((mark_left N u t).mono fun _ => congrArg (c.ledge N))).mono_right
    (pure_le_nhds _)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma simple_depth : Simple (c.depth N) :=
  (Set.finite_range (c.ledge N)).subset (by
    rintro _ ⟨_,rfl⟩; rw [cut_depth]; apply Set.mem_range_self)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cap_depth : InCap 0 (1/u.L) (c.depth N) :=
  ⟨anchor_le_iff.mpr ((c.cut_depth N _).trans (c.edge_left _ _ le_rfl)),
    le_anchor_iff.mpr fun _ h => (c.cut_depth N _).trans (c.edge_right _ _ h)⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma stable_depth {T : d.script.Bop} (h : T.Rat) (t) :
    (c.P.act T).Stable (cut (c.depth N) t) := by
  rw [cut_depth]
  exact c.S.act_suffix _ _ h

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma warp_depth {T : d.script.Bop} (h : T.Rat) :
    warp (c.P.act T) (c.depth N) = c.depth N :=
  warp_eq (c.stable_depth N h)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma unwarp_depth {T : d.script.Bop} (h : T.Rat) :
    unwarp (c.P.act T) (c.depth N) = c.depth N :=
  unwarp_eq (c.stable_depth N h)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma fresh_depth (w : Jets.WorkshopVBc d (scale c.q)) (t) :
    c.P.Fresh w.probe (cut (c.depth N) t) :=
  fun _ h _ _ => c.stable_depth N h t

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end
