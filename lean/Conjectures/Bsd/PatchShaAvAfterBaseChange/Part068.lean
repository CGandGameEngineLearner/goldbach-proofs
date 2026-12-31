import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part067
-- SPDX-License-Identifier: Apache-2.0

-- Cover
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Cover.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P123 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
namespace Plate
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable{D:Script}{W:WC D.wt}[W.Sound]{s:Stamp}(P:Plate D W s)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma nfComplBc {A B} (h:IsCompl A B) (ha:P.Cal A) (hb:P.Cal B) (u) {x:ℝ} (hx:0<=x):
  let L:=P.base u
  let R:=P.shift u x L
  len ((P.red u A).cut L R)+len ((P.red u B).cut L R)=len (⊤ : (L.window R).Cut):=by
 have e:=len_val A B
 rw [h.inf_eq_bot,h.sup_eq_top,len_bot,zero_add] at e
 have k {C} (hc:P.Cal C):=P.idx_shift u hc.stable x (P.base u)
 have r:∀ C (hc:P.Cal C),len ((P.red u C).cut (P.base u) (P.shift u x (P.base u))) =
   s.rate*len C*x:=by
  intro C hc
  simpa only [hc.eq,Tower.Sub.idx_of_le _ (P.shift_pos u hx),W.unit,div_one] using k hc
 dsimp only
 rw [r A ha,r B hb, ← add_mul, ← mul_add, <- e, <- r ⊤ P.calibrated,P.red_top]
 simp
end Plate

namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

def dive : ℝ := max 0 (- (actSlot c.q).lo d.arena.p (- (3*c.cash)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma dive_nn : 0 ≤ c.dive := le_max_left ..

variable (w : FinEmb d.K d.arena.p)

def wind (a) := warpIso ((c.day w).see (d.script.gates (c.ripple w a)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma wind_safe (a σ) : c.ripple w a σ ∈ (c.day w).safe :=
  fun z => c.l.mark_shift _ z

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma wind_iris (a x) :
    (c.day w).iris (c.P.route (c.ripple w a) x) =
      push (c.wind w a) ((c.day w).iris x) :=
  (c.day w).iris_route (c.wind_safe w a) x

abbrev cover (x : ℝ) := (c.day w).film (c.R w x)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma cover_fixed (a x) : c.wind w a (c.cover w x) = c.cover w x := by
  have h := (c.day w).sees_gates (c.wind_safe w a)
  have k := (c.day w).valid_gates (c.wind_safe w a)
  rw [wind, warpIso, dite_eq_left h, Stage.Obj.Hom.rIso_apply]
  refine Stage.Obj.Hom.Stable.map_eq ?_ h.1
  refine (c.day w).map_film_le k ?_
  have sends := c.full.sends_base_unram (u:=⟨d.arena.p,w⟩) k.rat d.arena.unram k.integral
  intro y hy
  rw [R, c.P.mem_shift, ← Tower.Hom.mul_apply,
    ← (c.P.hot_commute_power _ k.rat _).eq, Tower.Hom.mul_apply]
  exact sends hy

namespace Duo
variable {c} {w} {m : c.Duo} {t x : ℝ}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma Sampler.gap_le (h : m.Sampler w t x) :
    gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t := by
  have bot : (c.L w).down c.dive ≤ c.R w x := by
    refine ((c.L w).down_anti ?_).trans (c.P.shift_hi _ x)
    exact (neg_le_neg ((actSlot _).lo_mono _ (neg_le_neg h.bound))).trans (le_max_right _ _)
  rw [← m.col_dest]
  exact Chi.leak_long h.weighted (m.shrink w) bot _ (B := m.B w t)
    (c.P.nfComplBc ((m.destination w).compl t) (m.calA w t) (m.calB w t) _ h.nonneg)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma Sampler.miss (h : m.Sampler w t x) {y}
    (k : m.Sampler w (t + 10/u.L) y) :
    (c.day w).trace (cut (m.fst w) (t + 10/u.L)) ⊓ c.cover w x = ⊥ := by
  suffices c.R w x ≤ (c.R w y).down u.P from k.weighted.shield u.P this
  have z : 8 * scale c.q * u.P ≤ x-y := by
    have e : 10/u.L * Chi.multVBc u c.q = 10 * scale c.q * u.P := by
      have := u.L_posBc.ne'
      unfold Chi.multVBc; field_simp
    linarith only [h.lo,k.hi,e,show scale c.q ≤ 2 * scale c.q * u.P by nlinarith only [u.ubPBc,u.P_posBc,scale_pos c.q]]
  unfold R
  rw [← c.P.shift_down, show x = y+(x-y) by ring, c.P.shift_add]
  exact c.P.shift_mono _ _ ((c.P.shift_lo ..).trans ((c.L w).down_anti (lo_large c.q z)))

end Duo

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma rate_flag : rate c.Flag = scale c.q * 0.1 := by
  rw [c.embed.toGrade.rate_eq (X := c.S.State) (Y := c.Flag), c.S.rate_state, mul_one,
    actSlot_width]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma bar_rate_le : rate (F (c.day w).bar.Cut) ≤ scale c.q * u.P := by
  rw [(c.day w).grade.rate_eq (X := c.Flag), c.rate_flag,
    show (c.day w).depth = u.P from rfl]
  nlinarith only [u.ubPBc,u.P_posBc,scale_pos c.q]

namespace Duo
variable {c} (m : c.Duo)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma shield (t : ℝ) (ht : t ∈ band u.rbaseBc) :
    ∃ x, gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t ∧
      len ((c.day w).trace (cut (m.fst w) t) ⊓ c.cover w x)
        ≤ scale c.q * u.P / u.L ^ (0.9:ℝ) := by
  have hl:=u.L_posBc
  have z : scope u.rbaseBc ≤ u.L := by
    rw [scope,u.rbase_LBc]
    exact (Real.rpow_le_rpow_of_exponent_le u.L0Bc (show (0.1:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)
  have a:=u.coefLNBc (i:=1) (j:=2) (c:=2) (by decide) (by norm_num)
  rw [pow_one] at a
  have b:=a.trans (u.LpowPBc (by norm_num))
  have k₀:10/u.L≤1:=(div_le_one hl).mpr (by linarith only [u.ubLBc])
  have k₁ : 0 ≤ 10/u.L := by positivity
  obtain ⟨x,h⟩ := m.sample w (t := t) ⟨by linarith only [ht.1,z,b,u.L0Bc], by linarith only [ht.2,z,b,u.L0Bc]⟩
  obtain ⟨y,k⟩ := m.sample w (t := t+10/u.L) ⟨by linarith only [ht.1,z,b,u.L0Bc,k₁], by linarith only [ht.2,z,b,u.L0Bc,k₀]⟩
  refine ⟨x,h.gap_le,?_⟩
  have le : t ≤ t + 10/u.L := le_add_of_nonneg_right k₁

  let a (r) := (c.day w).trace (cut (m.fst w) r)
  have e := gap_inf_right_le (a t) (a (t+10/u.L)) (c.cover w x)
  have e' := (sub_le_gap _ _).trans e
  rw [h.miss k, len_bot, sub_zero, gap, inf_eq_right.mpr
    ((c.day w).trace_mono (antitone_cut (m.fst w) le))] at e'
  refine e'.trans ?_
  dsimp only [a]
  rw [(c.day w).len_trace, (c.day w).len_trace, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((m.destination w).forward.bounds le)
    (c.day w).depth_nn).trans ?_
  rw [c.rate_flag, show (c.day w).depth = u.P from rfl, add_sub_cancel_left]
  have hp:=u.P_posBc
  have sq:=scale_pos c.q
  have e:=div_le_div_of_nonneg_left (mul_pos sq hp).le (Real.rpow_pos_of_pos hl (0.9:ℝ)) ((Real.rpow_le_rpow_of_exponent_le u.L0Bc (show (0.9:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
lemma leakage (a) :
    Leakage u.rbaseBc (scale c.q * u.P) ((c.day w).iris (m.fst w)) ((c.day w).iris (m.snd w))
      (c.wind w a) (m.col c.dive_nn w) where
  nonneg := by have := scale_pos c.q; have := u.P_posBc; positivity
  auto := (c.wind w a).embed
  tail_f := ((m.destination w).forward.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by have := u.rbaseBc.L_pos; positivity))
  tail_n := ((m.destination w).back.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by have := u.rbaseBc.L_pos; positivity))
  center := (m.destination w).center (c.day w).grade
  integrable := m.col_int ..
  shield t ht := by
    rw [(c.day w).cut_iris, (c.day w).cut_iris]
    obtain ⟨x,k⟩ := m.shield w t ht
    exact ⟨Chi.qRj (Y := F (c.day w).bar.Cut) (c.day w).grade
      ((m.destination w).compl t), _, c.cover_fixed w a x, by simpa only [u.rbase_LBc] using k⟩

end Duo
end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end

-- Quiet
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Quiet.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped BigOperators



namespace Activation.SceneVBc
variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

def Quiet (Y : c.Flag) : Prop :=
  ∃ ε : FinEmb d.K d.arena.p → ℝ,
    (∀ w, 0 ≤ ε w) ∧
    (𝔼 w, ε w) ≤ scale c.q * u.X ^ 10 ∧
    ∀ w a, dist (c.screen w (c.P.route (c.ripple w a) Y)) (c.screen w Y) ^ 2 ≤
      scale c.q * u.P / u.L ^ (0.1:ℝ) + ε w

end Activation.SceneVBc

class PulseTheoryVBc : Prop where
  quiet {u : ParamV} {d : ActDataVBc u} {c : Activation.SceneVBc d}
    (low : (c.P.can (actSlot c.q).width).mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y

end OAI.NumberTheory.RFS
end
end

-- ChiQuiet
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Chi.Quiet.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P125 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

namespace Activation.SceneVBc
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma quiet (low : c.initial.mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y := by
  obtain ⟨m⟩ : Nonempty c.Duo := inferInstance
  refine ⟨_, fun w => mul_nonneg u.L_posBc.le (m.leakage w 0).leak_nonneg,
    m.leak_ave _ low, fun w a => ?_⟩
  rw [← c.iris_day, ← c.iris_day, c.wind_iris]
  have o := m.destination w
  obtain ⟨n,p⟩ := m.orthos seed w
  have sq:=scale_pos c.q
  have hp:=u.P_posBc
  have hl:=u.L_posBc
  refine ((m.leakage w a).transport_push (c.day w).grade o.eq n p ?_ ?_).trans
    (add_le_add (by
      rw [u.rbase_LBc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le u.L0Bc (by norm_num))) (by rw [u.rbase_LBc]))
  · rw [size_sq_cadd, p, show (c.day w).depth = u.P from rfl]
    have k := o.small
    rw [c.rate_flag,u.rbase_LBc] at k
    have a:=u.rbaseBc.coefL (a:=0.02) (c:=1e10) (by norm_num) (by norm_num)
    have z:=u.rbaseBc.slackL sq.le 0.001 0.02 1 (by norm_num) (by norm_num)
    simp only [u.rbase_LBc] at a z
    have b:=mul_le_mul_of_nonneg_left a sq.le
    rw [u.rbase_LBc,mul_comm (scale c.q) u.P,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [seed.size_sq,k,b,sq,z]
  · dsimp only
    change dist (push _ ((c.day w).iris _) : F (c.day w).bar.Cut) _ ^ 2 ≤ _
    rw [← c.wind_iris]
    refine ((c.day w).dist_sq ..).trans ?_
    rw [show (c.day w).depth = u.P from rfl]
    refine (mul_le_mul_of_nonneg_left (m.absorb seed w a) hp.le).trans ?_
    rw [u.rbase_LBc,←mul_div_assoc,mul_comm u.P]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le u.L0Bc (by norm_num))

end Activation.SceneVBc

instance avBc068Line311   : PulseTheoryVBc where
  quiet low _ seed := Activation.SceneVBc.quiet _ low seed

end OAI.NumberTheory.RFS
end
end
