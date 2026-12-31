import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part030
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part037
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part040
-- SPDX-License-Identifier: Apache-2.0

-- Foil
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Foil.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV ProbabilityTheory Photon Jets

variable (u : ParamV)

def ribbonVBc := Levels.uniform (rowsVBc u) (-C0Bc) (bevelVBc u) (bevel_posVBc u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_loVBc : (ribbonVBc u).lo = -C0Bc := Levels.uniform_lo ..

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_hiVBc : (ribbonVBc u).hi = C0Bc := by
  rw [ribbonVBc, Levels.uniform_hi, bevelVBc]
  have : (rowsVBc u : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (rowsVBc u)
  field_simp
  ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_meshVBc : (ribbonVBc u).mesh ≤ bevelVBc u :=
  Levels.mesh_le _ (bevel_posVBc u).le fun _ => (Levels.uniform_jump ..).le

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_valVBc (i : Fin (ribbonVBc u).n) :
    ribbonVBc u i.succ = C0Bc - i.rev.val * bevelVBc u := by
  nth_rw 1 [← ribbon_hiVBc u]
  change -C0Bc + i.succ.val * bevelVBc u = -C0Bc + rowsVBc u * bevelVBc u - _
  have hi : i.rev.val + i.succ.val = rowsVBc u := by
    change _ = (ribbonVBc u).n
    rw [Fin.val_rev, Fin.val_succ]
    omega
  rw [show (rowsVBc u : ℝ) = i.rev.val + (i.succ.val : ℝ) by exact_mod_cast hi.symm]
  ring

namespace Canvas

variable {u}
    {D : ActDataVBc u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsVBc u) (widthVBc u s)) {M : Type}

def stripCutVBc (m : Meter (F t.Cut)) (l : LayoutVBc u M) (i : Fin (ribbonVBc u).n) :=
  c.taper (rowsVBc u) i.rev.val (cut (c.photoVBc m l) (ribbonVBc u i.succ))

def foilVBc (m : Meter (F t.Cut)) (l : LayoutVBc u M) :=
  (ribbonVBc u).flagF (c.stripCutVBc m l)

variable (l : LayoutVBc u M)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_supportsVBc : (ribbonVBc u).Supports (c.foilVBc m l) :=
  (ribbonVBc u).supports_flag _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma cap_foilVBc : InCap (-C0Bc) C0Bc (c.foilVBc m l) := by
  simpa only [ribbon_loVBc,ribbon_hiVBc] using (c.ribbon_supportsVBc l (m := m)).cap

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma stripCut_antiVBc : Antitone (c.stripCutVBc m l) := by
  intro i j hij
  refine c.taper_mono (antitone_cut _ ((ribbonVBc u).strictMono.monotone
    (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev]; omega) ?_
  exact c.back_imageVBc hm (orbit_centerVBc l) _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma cut_foilVBc (i) :
    cut (c.foilVBc m l) (ribbonVBc u i.succ) = c.stripCutVBc m l i :=
  (ribbonVBc u).cut_flag (c.stripCut_antiVBc hm l) i

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma stable_foilVBc {f : D.script.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
    (h : ∀ r, t.Stable f (cut (c.photoVBc m l) r)) :
    ∀ r, t.Stable f (cut (c.foilVBc m l) r) := by
  refine (c.ribbon_supportsVBc l).cases_cut (t.stable_top _) (t.stable_bot _) ?_
  intro i
  rw [c.cut_foilVBc hm]
  exact c.stable_taper hf hz (i.rev.isLt.le.trans (rows_leVBc u)) (h _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma symmetric_foilVBc : Symmetric t l.y.bits (c.foilVBc m l) where
  gate _ hg := c.stable_foilVBc hm l (Op.good_gate _) (Op.cost_gate ..).le
    (c.gate_imageVBc hm (orbit_centerVBc l) (center_depVBc ..) hg)
  pure _ hf hz hp := c.stable_foilVBc hm l hf hz (c.pure_imageVBc hm (orbit_centerVBc l) hf hp hz)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma taper_cutVBc {r : ℝ} (h : -C0Bc < r) (h' : r ≤ C0Bc) :
    ∃ (a : ℝ) (p : ℕ), cut (c.foilVBc m l) r =
        c.taper (rowsVBc u) p (cut (c.photoVBc m l) a) ∧
      p ≤ rowsVBc u ∧ a = C0Bc - p * bevelVBc u ∧ r ≤ a ∧ a ≤ r + bevelVBc u := by
  obtain ⟨i,hil,hir⟩ := (ribbonVBc u).exists_Ioc (by rwa [ribbon_loVBc]) (by rwa [ribbon_hiVBc])
    (t := r)
  rw [(c.ribbon_supportsVBc l).gap i hil hir,c.cut_foilVBc hm]
  refine ⟨_,_,rfl,i.rev.isLt.le,ribbon_valVBc u i,hir,?_⟩
  linarith only [hil,(show _ - _ ≤ _ from ((ribbonVBc u).jump_le i).trans (ribbon_meshVBc u))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma dist_foilVBc : dist (c.foilVBc m l) (clip (c.photoVBc m l) (-C0Bc) C0Bc) ≤ seedErrVBc u := by
  have hl : -C0Bc ≤ C0Bc := neg_le_self (by norm_num [C0Bc])
  refine (dist_of_cuts hl (c.cap_foilVBc l) (inCap_clip _ hl)
    (ε := rowsVBc u / (cellsVBc u : ℝ) + bevelVBc u) ?_).trans ?_
  · intro r hr
    obtain ⟨a,p,e,hp,-,ha,h'⟩ := c.taper_cutVBc hm l hr.1 hr.2
    rw [e,cut_clip,ite_eq_right hr.1.not_ge, ite_eq_left hr.2]
    refine (dist_triangle _ (cut (c.photoVBc m l) a) _).trans (add_le_add
      (c.dist_taper (rows_leVBc u) hp (c.back_imageVBc hm (orbit_centerVBc l) ..)) ?_)
    rw [dist_comm]
    exact (gaussian_cut_lip (v := 2) (by norm_num) (c.law_imageVBc hm (orbit_centerVBc l))
      ha).trans (by linarith only [h'])
  · rw [sub_neg_eq_add]
    exact foil_boundVBc u

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end

-- Clip
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Clip and ShaFiniteness.Flags.Action.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Meter.Splits

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe v

private lemma gateAct_clip {X : Type v} [Flags X] [FlagTheory.{v}]
    (ρ : GateAction (Obj X)) (g : Gate) (x : X) (a b : ℝ) :
    gateAct ρ g (clip x a b) = clip (gateAct ρ g x) a b :=
  (ρ g).toPush.push_clip ..

variable {L : Type v} [RankLat L] [FlagTheory.{v}] {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
private lemma clip_mix (b : Blocks L ι) (x : ι → F L) (a c : ℝ) :
    clip (b.mix x) a c = b.mix (fun i => clip (x i) a c) :=
  ((b.fits_mix _).clip a c).ext_restr (b.fits_mix _) (by simp)

variable {α β : Type*} {m : Meter (F L)} {b : Blocks L ι}
    (hm : m.Splits b)

include hm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma size_mix_actBc (g : ι → Gate) {x : F L} (hx : b.Fits x) :
    size (b.mix (fun i => m.act (g i) x)) = size x := by
  simpa [size, act, b.fits_zero.mix_const] using hm.dist_mix_act g hx b.fits_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma pair_mix_actBc (g : ι → Gate) {x y : F L} (hx : b.Fits x) (hy : b.Fits y) :
    pair (b.mix (fun i => m.act (g i) x)) (b.mix (fun i => m.act (g i) y)) = pair x y := by
  rw [pair, pair, hm.size_mix_actBc g hx, hm.size_mix_actBc g hy, hm.dist_mix_act g hx hy]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma clip_mix_fBc [Nonempty ι] (hrate : rate (F L) = 1)
    (u : Param) (a c : ℝ) {r : ι → TapeBits → α} {s : ι → TapeBits → β}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i x y, r i x = r i y → s i x = s i y) :
    let coarse := b.mix (fun i => m.f u (s i))
    let fine := b.mix (fun i => m.f u (r i))
    pair coarse (clip coarse a c) ≤ pair fine (clip coarse a c) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  choose e he using fun i => (hr i).eq_of_finer (hs i) (h i)
  obtain ⟨p,-⟩ := (hs i₀).exists_reg (dependsOn_univ _)
  obtain ⟨q,d⟩ := ((hr i₀).equiv (e i₀)).snd.exists_reg_fresh p.bits
  let both : TapeBits → _ := fun w => (p w, q w)
  have hb : Balanced both := (p.prod q d.symm).balanced
  choose g hg using fun i => ((hr i).equiv (e i)).exists_gate hb
  have er (i) : m.f u (r i) = m.act (g i) (m.f u both) := by
    refine (m.act_f u _ hb (hr i) (fun x y => ?_)).symm
    rw [← hg i, ← hg i, (e i).injective.eq_iff]
  have es (i) : m.f u (s i) = m.act (g i) (m.f u p) := by
    refine (m.act_f u _ p.balanced (hs i) (fun x y => ?_)).symm
    rw [← he i, ← he i, hg, hg]
  dsimp only
  rw [funext er, funext es, clip_mix]
  simp_rw [act, ← gateAct_clip]
  have fits := (hm.fits_f u p).clip a c
  rw [hm.pair_mix_actBc g (hm.fits_f u _) fits, hm.pair_mix_actBc g (hm.fits_f u _) fits,
    m.f_prod u hb]
  have independent : pair (m.f u q) (clip (m.f u p) a c) = 0 := by
    rw [pair_eq_prod₂ hrate, len_f, zero_mul]
    intro s t
    rw [cut_clip]
    split_ifs
    · rw [inf_top_eq, len_top, total_obj, hrate, mul_one]
    · exact (m.ch_f u q.balanced q.dep).len_inf (m.ch_f u p.balanced p.dep)
        hrate (Finset.disjoint_coe.mpr d) s t
    · rw [inf_bot_eq, RankLat.len_bot, mul_zero]
  simpa only [independent, add_zero] using pair_cadd (m.f u p) (m.f u q) (clip (m.f u p) a c)

end OAI.NumberTheory.RFS.Meter.Splits
end
