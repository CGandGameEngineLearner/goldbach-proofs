import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part059
-- SPDX-License-Identifier: Apache-2.0

-- Score
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Score.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P062 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Chi
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (u : ParamV) (q : ℚ)

def multVBc := scale q * u.P * u.L

def cashVBc := multVBc u q * u.P

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma mult_posVBc : 0 < multVBc u q := mul_pos (mul_pos (scale_pos q) u.P_posBc) u.L_posBc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma cash_posVBc : 0 < cashVBc u q := mul_pos (mult_posVBc ..) u.P_posBc

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma has_gridVBc : ∃ g : Levels,
    g.lo = -(2 * cashVBc u q) ∧ g.hi = 0 ∧ g.mesh ≤ scale q / u.P ^ 2 :=
  Levels.exists_fine (neg_nonpos.mpr (mul_nonneg zero_le_two (cash_posVBc ..).le))
    (div_pos (scale_pos q) (pow_pos u.P_posBc _))

def gridVBc := (has_gridVBc u q).choose

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma loVBc : (gridVBc u q).lo = -(2 * cashVBc u q) := (has_gridVBc u q).choose_spec.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma hiVBc : (gridVBc u q).hi = 0 := (has_gridVBc u q).choose_spec.2.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma meshVBc : (gridVBc u q).mesh ≤ scale q / u.P ^ 2 := (has_gridVBc u q).choose_spec.2.2

def pullVBc (t : ℝ) : ℝ := (t + cashVBc u q) / multVBc u q

universe v
variable {X : Type v} [Flags X]

def chargeVBc (x : X) := (gridVBc u q).round (shift (dil (multVBc u q) x) (-cashVBc u q))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma supports_chargeVBc (x : X) : (gridVBc u q).Supports (chargeVBc u q x) :=
  (gridVBc u q).supports_round _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma cut_chargeVBc (x : X) (i : Fin (gridVBc u q).n) :
    cut (chargeVBc u q x) (gridVBc u q i.succ) = cut x (pullVBc u q (gridVBc u q i.succ)) := by
  rw [chargeVBc, Levels.cut_round, cut_shift, cut_dil (mult_posVBc ..), sub_neg_eq_add]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2300000 in
lemma nearVBc [FlagTheory.{v}] {α : Type*} (m : Meter X) {r : TapeBits → α} (hr : Balanced r)
    (h : u.h ≤ Real.log (Nat.card α)) (k : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h)
    (one : rate X = 1) :
    dist (shift (chargeVBc u q (m.f u.rbaseBc r)) (cashVBc u q))
        (dil (multVBc u q) (m.f u.rbaseBc r)) ≤ scale q / u.P := by
  rw [dist_shift_left]
  refine (dist_triangle _ _ _).trans
    ((add_le_add_left ((gridVBc u q).dist_round_clip _) _).trans ?_)
  rw [loVBc, hiVBc, one, Real.sqrt_one, one_mul,
    show -(2*cashVBc u q) = multVBc u q * -u.P + (-cashVBc u q) by unfold cashVBc; ring,
    show 0 = multVBc u q * u.P + (-cashVBc u q) by unfold cashVBc; ring,
    ← shift_clip, ← dil_clip (mult_posVBc u q).le, dist_shift, dist_dil (mult_posVBc u q).le,
    dist_comm]
  have hg := gaussian_clip_weighted (m.law_f u.rbaseBc hr) rate_nonneg u.P_posBc
  rw [u.rbase_hBc, one, Real.coe_toNNReal _ (by (have:=u.h_posBc;positivity))] at hg
  (have hp:=u.P_posBc;have hq:=scale_pos q;have hl:=u.L_posBc;have hh:=u.h_posBc
   have dd:dist (m.f u.rbaseBc r) (clip (m.f u.rbaseBc r) (-u.P) u.P)≤1000*u.L^2/u.P^3:=by
     apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
     have v:Real.log (Nat.card α)/u.h≤u.L :=
       ((div_le_iff₀ hh).mpr k).trans ((Real.rpow_le_rpow_of_exponent_le u.L0Bc (show (0.001:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _))
     refine hg.trans (le_trans (b:=1*(1e6*u.L^4/u.P^6)) ?_ (le_of_eq (by ring)))
     exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hh.le.trans h) hh.le) v 4) (by norm_num)) (by positivity)) zero_le_one
   have lim:2000*(u.L*u.L^2)≤u.P:=by
     refine le_trans (b:=2000*u.L^3) ?_ ((u.coefLNBc (j:=4) (by decide) (by norm_num)).trans (u.LpowPBc (by norm_num)))
     exact le_of_eq (by ring)
   refine (add_le_add (meshVBc u q) (mul_le_mul_of_nonneg_left dd (mult_posVBc u q).le)).trans ?_
   unfold multVBc
   field_simp
   linarith only [lim,u.ubPBc])
end Chi
end OAI.NumberTheory.RFS
end
end

-- Dose
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Dose.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cheap_marker (v) : Lives c.S.cheapLattice (c.marker v) := by
  unfold marker Meter.f
  apply Lives.dil
  exact c.S.cheap_read _

def dose : c.S.Dose d.arena.p where
  active := d.arena.unram
  g := Chi.gridVBc u c.q
  Q v := Chi.chargeVBc u c.q (c.marker v)
  supports _ := Chi.supports_chargeVBc ..
  hi := Chi.hiVBc ..
  cheap v := (((c.cheap_marker v).dil _).shift _).round _

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cut_dose (v) (i : Fin c.dose.g.n) :
    cut (c.dose.Q v) (c.dose.g i.succ) = cut (c.marker v) (Chi.pullVBc u c.q (c.dose.g i.succ)) :=
  Chi.cut_chargeVBc ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cash_eq : c.cash = Chi.cashVBc u c.q := by unfold cash Chi.cashVBc Chi.multVBc; ring

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma near (v) :
    dist (shift (c.dose.Q v) c.cash) (c.target v) ≤ scale c.q / u.P := by
  rw [c.cash_eq]
  exact Chi.nearVBc _ _ c.S.meter (c.balanced v) c.entropy_lo c.entropy_hi c.S.rate_state

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma act_marker {g : Gate} (h : ∀ x, c.l.mark (g x) = c.l.mark x) (v) :
    c.S.meter.act g (c.marker v) = c.marker v :=
  c.S.meter.act_f _ g (c.balanced v) (c.balanced v) (by simp [h])

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma fixed {g : Gate} (h : ∀ x, c.l.mark (g x) = c.l.mark x) : c.dose.Fixed g := by
  intro v
  rw [← c.S.action]
  change push (c.S.meter.action g) (Chi.chargeVBc _ _ (c.marker v)) =
    Chi.chargeVBc u c.q (c.marker v)
  have p := (c.S.meter.action g).toPush
  rw [Chi.chargeVBc, p.push_round, p.push_shift, p.push_dil, show push _ _ =
    c.S.meter.act g (c.marker v) from rfl, c.act_marker h]

end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end

-- Pair
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Pair.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

structure Duo where
  v : VPlace d.K d.arena.p
  neg : c.S.State
  ch : c.S.meter.Ch c.l.mark.bits neg
  zero : cadd (c.marker v) neg = 0
  g : FinEmb d.K d.arena.p → d.script.Br → Gate
  hg (w σ) : (g w σ).On c.l.mark.bits
  tag (w σ x) : c.key w σ (c.l.mark (g w σ x)) = c.tag v (c.l.mark x)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma marker_dep (v) : DependsOn (c.tag v ∘ c.l.mark) c.l.mark.bits :=
  c.l.mark.dep.map _

instance avBc065Line228 : Nonempty c.Duo := by
  obtain ⟨v⟩ : Nonempty (VPlace d.K d.arena.p) := inferInstance
  obtain ⟨y,hy,h⟩ := (c.ch_marker v).exists_opp
  choose g hg tag using fun w σ => (c.balanced (VPlace.mk ((w : FinEmb d.K d.arena.p).comp
    (σ : d.script.Br)))).exists_gate_on (c.balanced v) (c.marker_dep _) (c.marker_dep _)
  exact ⟨v,y,hy,h,g,hg,tag⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma norm_ch {x : c.S.State} (hx : c.S.meter.Ch c.l.mark.bits x)
    (hs : size x ^ 2 = Real.log (Nat.card c.α) / u.h) : Chi.Normal u.rbaseBc x := by
  obtain ⟨z,-,rfl⟩ := hx
  rw [c.S.meter.size_eval_sq, c.S.rate_state, one_mul] at hs
  refine ⟨_, ?_, ?_, c.S.meter.law_eval z⟩ <;>
    rw [Real.coe_toNNReal _ (varianceBits_nonneg _), hs]
  · exact (one_le_div u.h_posBc).mpr c.entropy_lo
  · rw [u.rbase_LBc]; exact (div_le_iff₀ u.h_posBc).mpr c.entropy_hi

namespace Duo
variable {c} (m : c.Duo)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma opp : Chi.Opp u.rbaseBc (c.marker m.v) m.neg := by
  have s : size (c.marker m.v) ^ 2 = Real.log (Nat.card c.α) / u.h := by
    rw [marker, c.S.meter.size_f_sq u.rbaseBc (c.balanced _), c.S.rate_state, one_mul, u.rbase_hBc]
  have h := dist_cadd_left (c.marker m.v) m.neg
  rw [m.zero, dist_origin_left] at h
  refine ⟨c.norm_ch (c.ch_marker _) s, c.norm_ch m.ch (h ▸ s), m.zero, ?_⟩
  rw [s, c.S.rate_state, one_mul, u.rbase_LBc]
  exact (div_le_iff₀ u.h_posBc).mpr c.entropy_hi

abbrev src : c.Flag := c.showFlag (c.marker m.v)
abbrev dst : c.Flag := c.showFlag m.neg

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma source : Chi.Opp u.rbaseBc m.src m.dst :=
  m.opp.transport (c.S.embed_realize _)

def fst (w : FinEmb d.K d.arena.p) : c.Flag := c.P.route (m.g w) m.src
def snd (w : FinEmb d.K d.arena.p) : c.Flag := c.P.route (m.g w) m.dst

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma destination (w) : Chi.Opp u.rbaseBc (m.fst w) (m.snd w) :=
  m.source.transport (warpIso _).embed

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cheapNeg : Lives c.S.cheapLattice m.neg := by
  obtain ⟨z,-,e⟩ := m.ch
  rw [← e]
  exact fun t => c.S.cheap_eval ..

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma send (w σ) :
    c.S.meter.act (m.g w σ) (c.marker m.v) = c.marker (VPlace.mk (w.comp σ)) := by
  refine c.S.meter.act_f _ _ (c.balanced _) (c.balanced _) fun x y => ?_
  change _ ↔ c.key w σ (c.l.mark (m.g w σ x)) = c.key w σ (c.l.mark (m.g w σ y))
  rw [m.tag, m.tag]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma conjugate (w a) :
    c.ripple w a * m.g w = m.g w * (fun σ => c.l.shift (a σ ∘ c.tag m.v)) := by
  funext σ
  rw [Pi.mul_apply, Pi.mul_apply, ripple]
  have e := c.l.y.dep.gate_eq (m.hg w σ) (Finset.disjoint_coe.mpr c.l.disj)
  apply Gate.ext
  intro x
  rw [Gate.mul_apply, Gate.mul_apply]
  apply c.l.y.eq_of_eq_and_out
  · rw [c.l.y_shift, e, e, c.l.y_shift, Function.comp_apply, m.tag]
    rfl
  · intro i hi
    rw [c.l.shift_out _ _ hi]
    by_cases j : i ∈ (c.l.mark.bits : Set ℕ)
    · exact (m.hg w σ).agree (c.l.mark.eq_iff.mp (c.l.mark_shift _ _).symm) i j
    rw [(m.hg w σ).out _ j, (m.hg w σ).out _ j, c.l.shift_out _ _ hi]

variable {Y : c.Flag}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma orthos (seed : c.Pulse Y) (w) : pair (m.snd w) Y = 0 ∧ pair Y (m.fst w) = 0 := by
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm, ← seed.fixed _ (m.hg w), snd, fst, c.P.pair_route, c.P.pair_route]
  exact ⟨seed.ortho m.ch, seed.ortho (c.ch_marker _)⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma absorb (seed : c.Pulse Y) (w a) :
    dist (c.P.route (c.ripple w a) (cadd Y (m.fst w))) (cadd Y (m.fst w)) ^ 2 ≤
      scale c.q / u.L ^ (0.2:ℝ) := by
  rw [← seed.fixed _ (m.hg w), fst, ← c.P.route_cadd, ← c.P.route_mul,
    m.conjugate, c.P.route_mul, c.P.dist_route]
  exact seed.absorb ..

end Duo
end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end
