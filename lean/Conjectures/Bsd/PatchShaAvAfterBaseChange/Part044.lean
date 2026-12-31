import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part039
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part041
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part042
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part043
-- SPDX-License-Identifier: Apache-2.0

-- Seed
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Seed.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV ProbabilityTheory Photon Jets

variable {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsVBc u) (widthVBc u s)) (J : ArchKitVBc D.arena)
    (W : WorkshopVBc D s)
    {M : Type} (l : LayoutVBc u M)

namespace Canvas

open Pas

include hm

variable {Y : F t.Cut} (hy : dist (c.photoVBc m l) Y ≤ 4 * seedErrVBc u)

include hy

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma correlationVBc : 1 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0Bc) C0Bc) (m.f u.rbaseBc l.y) := by
  let X := c.photoVBc m l
  let Z := clip X (-C0Bc) C0Bc
  let Yc := clip Y (-C0Bc) C0Bc
  let F := m.f u.rbaseBc l.y
  have hx := orbit_centerVBc (D := D) l
  have hb := c.prism_splitsVBc hm

  have mono : Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z X ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z F := by
    rw [pair_comm Z, pair_comm Z]
    unfold F
    rw [← (hb.fits_f u.rbaseBc l.y).mix_const]
    refine hb.clip_mix_fBc t.B8 u.rbaseBc (-C0Bc) C0Bc
      (fun _ => l.y.balanced) (fun v => hx.bin_balanced (D.lens v)) ?_
    intro v x y h
    simp only [binVBc, centerVBc, h]
  have law : displ 0 X = gaussianReal 0 2 := c.law_imageVBc hm hx
  have sz : size X ^ 2 = 2 := c.size_imageVBc hm hx
  have loss : 2 - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z X ≤ 1/2 := by
    nth_rw 1 [← sz, ← pair_self]
    refine (abs_le.mp (abs_pair_sub_left X Z X)).2.trans ?_
    refine (mul_le_mul (tail (show 0 < C0Bc by norm_num [C0Bc]) law)
      (le_of_sq_le_sq (sz.trans_le (show (2:ℝ) ≤ 2 ^ 2 by norm_num)) (by norm_num))
      (size_nonneg _) (by positivity)).trans (by rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 2), Real.sqrt_le_iff]; norm_num [C0Bc])

  have sizeF : size F ≤ u.Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [m.size_f_sq u.rbaseBc l.y.balanced, t.B8, ← ParamV.gBc,u.rbase_hBc]
    exact size_stepVBc u
  have err : Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z F - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Yc F ≤ 1/2 := by
    refine (abs_le.mp (abs_pair_sub_left Z Yc F)).2.trans ?_
    refine (mul_le_mul ((dist_clip_le ..).trans hy) sizeF
      (size_nonneg _) (by have := u.L_posBc; unfold seedErrVBc; positivity)).trans (by exact seed_sizeVBc u)
  change 1 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Yc F
  linarith only [mono, loss, err]

variable {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B)
    (ho : hpOrth W.port q) (hs : SourceVBc m l q Y s)
include ho hs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma seedVBc : SeedVBc t m J W l Y where
  source := by
    obtain ⟨z,f,hz,hf,-,-,e⟩ := hs
    exact ⟨z,f,hz,hf,e⟩
  recipe_Y := hs.recipe
  fresh_Y := hs.fresh hm ho
  size_Y := by
    have hx : size (c.photoVBc m l) ≤ 3/2 :=
      le_of_sq_le_sq ((c.size_imageVBc hm (orbit_centerVBc l)).trans_le (by norm_num)) (by positivity)
    exact (size_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le hy) hx).trans
      (by linarith only [show 4 * seedErrVBc u ≤ 1/2 by exact seed_errorVBc u]))
  correlation := c.correlationVBc hm l hy
  absorb q hq a := c.absorbVBc hm l q hq a hy
  testF β hβ x := by
    refine (dist_triangle4 ..).trans ((add_le_add (add_le_add
      ((dist_warp ..).trans_le ((dist_comm ..).trans_le hy))
      (c.testF_photoVBc hm J W l β hβ x))
      ((dist_gateAct ..).trans_le hy)).trans (by exact seed_motionVBc u))

omit hy

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma start_roundVBc (hB : SmallPort B D.n) : StartVBc t m W Y ((ribbonVBc u).round Y) := by
  have h := (ribbonVBc u).supports_round Y
  refine ⟨⟨h.simple, by simpa only [ribbon_loVBc,ribbon_hiVBc,C0Bc,Param.C0] using h.cap,
    ⟨l.y.bits,h.cases_cut .top .bot (fun i => ?_)⟩, ?_⟩, ?_, ?_⟩
  · rw [Levels.cut_round]
    exact hs.recipe _
  · refine ⟨_, hpPair W.port q ho,
      ((pool_smallVBc _ _ _ D.large W.pos).prod (u.k_sizedBc D.large W.pos).small).prod hB,
      fun p hp => ⟨?_, h.cases_cut .top .bot (fun i => ?_)⟩⟩
    · simpa using hp.sub_right hpFst
    · rw [Levels.cut_round]
      exact hs.fresh hm (by simpa using hp.sub_right hpSnd) _
  · have d := (ribbonVBc u).dist_round_clip Y
    rw [t.B8,Real.sqrt_one,one_mul,ribbon_loVBc,ribbon_hiVBc] at d
    exact d.trans ((ribbon_meshVBc u).trans (by exact bevel_mistVBc u))
  · rw [h.spread_eq t.ht_bot,t.ht_top,mul_zero,zero_add]
    simp_rw [Levels.cut_round]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs.ht hm W.pos.le _)
      ((ribbonVBc u).jump_pos i).le).trans ?_
    rw [← Finset.sum_mul,Levels.sum_jump,ribbon_loVBc,ribbon_hiVBc,sub_neg_eq_add]
    exact start_spreadVBc u W.pos

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
