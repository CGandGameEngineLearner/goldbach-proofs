import Conjectures.Bsd.ShaFinitenessNumberField.Part030
import Conjectures.Bsd.ShaFinitenessNumberField.Part037
import Conjectures.Bsd.ShaFinitenessNumberField.Part040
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

def ribbonV := Levels.uniform (rowsV u) (-C0) (bevelV u) (bevel_posV u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_loV : (ribbonV u).lo = -C0 := Levels.uniform_lo ..

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_hiV : (ribbonV u).hi = C0 := by
  rw [ribbonV, Levels.uniform_hi, bevelV]
  have : (rowsV u : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (rowsV u)
  field_simp
  ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_meshV : (ribbonV u).mesh ≤ bevelV u :=
  Levels.mesh_le _ (bevel_posV u).le fun _ => (Levels.uniform_jump ..).le

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_valV (i : Fin (ribbonV u).n) :
    ribbonV u i.succ = C0 - i.rev.val * bevelV u := by
  nth_rw 1 [← ribbon_hiV u]
  change -C0 + i.succ.val * bevelV u = -C0 + rowsV u * bevelV u - _
  have hi : i.rev.val + i.succ.val = rowsV u := by
    change _ = (ribbonV u).n
    rw [Fin.val_rev, Fin.val_succ]
    omega
  rw [show (rowsV u : ℝ) = i.rev.val + (i.succ.val : ℝ) by exact_mod_cast hi.symm]
  ring

namespace Canvas

variable {u}
    {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) {M : Type}

def stripCutV (m : Meter (F t.Cut)) (l : LayoutV u M) (i : Fin (ribbonV u).n) :=
  c.taper (rowsV u) i.rev.val (cut (c.photoV m l) (ribbonV u i.succ))

def foilV (m : Meter (F t.Cut)) (l : LayoutV u M) :=
  (ribbonV u).flagF (c.stripCutV m l)

variable (l : LayoutV u M)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma ribbon_supportsV : (ribbonV u).Supports (c.foilV m l) :=
  (ribbonV u).supports_flag _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma cap_foilV : InCap (-C0) C0 (c.foilV m l) := by
  simpa only [ribbon_loV,ribbon_hiV] using (c.ribbon_supportsV l (m := m)).cap

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma stripCut_antiV : Antitone (c.stripCutV m l) := by
  intro i j hij
  refine c.taper_mono (antitone_cut _ ((ribbonV u).strictMono.monotone
    (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev]; omega) ?_
  exact c.back_imageV hm (orbit_centerV l) _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma cut_foilV (i) :
    cut (c.foilV m l) (ribbonV u i.succ) = c.stripCutV m l i :=
  (ribbonV u).cut_flag (c.stripCut_antiV hm l) i

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma stable_foilV {f : D.script.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
    (h : ∀ r, t.Stable f (cut (c.photoV m l) r)) :
    ∀ r, t.Stable f (cut (c.foilV m l) r) := by
  refine (c.ribbon_supportsV l).cases_cut (t.stable_top _) (t.stable_bot _) ?_
  intro i
  rw [c.cut_foilV hm]
  exact c.stable_taper hf hz (i.rev.isLt.le.trans (rows_leV u)) (h _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma symmetric_foilV : Symmetric t l.y.bits (c.foilV m l) where
  gate _ hg := c.stable_foilV hm l (Op.good_gate _) (Op.cost_gate ..).le
    (c.gate_imageV hm (orbit_centerV l) (center_depV ..) hg)
  pure _ hf hz hp := c.stable_foilV hm l hf hz (c.pure_imageV hm (orbit_centerV l) hf hp hz)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma taper_cutV {r : ℝ} (h : -C0 < r) (h' : r ≤ C0) :
    ∃ (a : ℝ) (p : ℕ), cut (c.foilV m l) r =
        c.taper (rowsV u) p (cut (c.photoV m l) a) ∧
      p ≤ rowsV u ∧ a = C0 - p * bevelV u ∧ r ≤ a ∧ a ≤ r + bevelV u := by
  obtain ⟨i,hil,hir⟩ := (ribbonV u).exists_Ioc (by rwa [ribbon_loV]) (by rwa [ribbon_hiV])
    (t := r)
  rw [(c.ribbon_supportsV l).gap i hil hir,c.cut_foilV hm]
  refine ⟨_,_,rfl,i.rev.isLt.le,ribbon_valV u i,hir,?_⟩
  linarith only [hil,(show _ - _ ≤ _ from ((ribbonV u).jump_le i).trans (ribbon_meshV u))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma dist_foilV : dist (c.foilV m l) (clip (c.photoV m l) (-C0) C0) ≤ seedErrV u := by
  have hl : -C0 ≤ C0 := neg_le_self (by norm_num [C0])
  refine (dist_of_cuts hl (c.cap_foilV l) (inCap_clip _ hl)
    (ε := rowsV u / (cellsV u : ℝ) + bevelV u) ?_).trans ?_
  · intro r hr
    obtain ⟨a,p,e,hp,-,ha,h'⟩ := c.taper_cutV hm l hr.1 hr.2
    rw [e,cut_clip,ite_eq_right hr.1.not_ge, ite_eq_left hr.2]
    refine (dist_triangle _ (cut (c.photoV m l) a) _).trans (add_le_add
      (c.dist_taper (rows_leV u) hp (c.back_imageV hm (orbit_centerV l) ..)) ?_)
    rw [dist_comm]
    exact (gaussian_cut_lip (v := 2) (by norm_num) (c.law_imageV hm (orbit_centerV l))
      ha).trans (by linarith only [h'])
  · rw [sub_neg_eq_add]
    exact foil_boundV u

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
lemma size_mix_act (g : ι → Gate) {x : F L} (hx : b.Fits x) :
    size (b.mix (fun i => m.act (g i) x)) = size x := by
  simpa [size, act, b.fits_zero.mix_const] using hm.dist_mix_act g hx b.fits_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma pair_mix_act (g : ι → Gate) {x y : F L} (hx : b.Fits x) (hy : b.Fits y) :
    pair (b.mix (fun i => m.act (g i) x)) (b.mix (fun i => m.act (g i) y)) = pair x y := by
  rw [pair, pair, hm.size_mix_act g hx, hm.size_mix_act g hy, hm.dist_mix_act g hx hy]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2100000 in
lemma clip_mix_f [Nonempty ι] (hrate : rate (F L) = 1)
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
  rw [hm.pair_mix_act g (hm.fits_f u _) fits, hm.pair_mix_act g (hm.fits_f u _) fits,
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
