import Conjectures.Bsd.ShaFinitenessNumberField.Part039
import Conjectures.Bsd.ShaFinitenessNumberField.Part041
import Conjectures.Bsd.ShaFinitenessNumberField.Part042
import Conjectures.Bsd.ShaFinitenessNumberField.Part043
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

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)
    (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M)

namespace Canvas

open Pas

include hm

variable {Y : F t.Cut} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u)

include hy

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma correlationV : 1 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (m.f u.rbase l.y) := by
  let X := c.photoV m l
  let Z := clip X (-C0) C0
  let Yc := clip Y (-C0) C0
  let F := m.f u.rbase l.y
  have hx := orbit_centerV (D := D) l
  have hb := c.prism_splitsV hm

  have mono : Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z X ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z F := by
    rw [pair_comm Z, pair_comm Z]
    unfold F
    rw [← (hb.fits_f u.rbase l.y).mix_const]
    refine hb.clip_mix_f t.B8 u.rbase (-C0) C0
      (fun _ => l.y.balanced) (fun v => hx.bin_balanced (D.lens v)) ?_
    intro v x y h
    simp only [binV, centerV, h]
  have law : displ 0 X = gaussianReal 0 2 := c.law_imageV hm hx
  have sz : size X ^ 2 = 2 := c.size_imageV hm hx
  have loss : 2 - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z X ≤ 1/2 := by
    nth_rw 1 [← sz, ← pair_self]
    refine (abs_le.mp (abs_pair_sub_left X Z X)).2.trans ?_
    refine (mul_le_mul (tail (show 0 < C0 by norm_num [C0]) law)
      (le_of_sq_le_sq (sz.trans_le (show (2:ℝ) ≤ 2 ^ 2 by norm_num)) (by norm_num))
      (size_nonneg _) (by positivity)).trans (by rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 2), Real.sqrt_le_iff]; norm_num [C0])

  have sizeF : size F ≤ u.Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [m.size_f_sq u.rbase l.y.balanced, t.B8, ← ParamV.g,u.rbase_h]
    exact size_stepV u
  have err : Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Z F - Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Yc F ≤ 1/2 := by
    refine (abs_le.mp (abs_pair_sub_left Z Yc F)).2.trans ?_
    refine (mul_le_mul ((dist_clip_le ..).trans hy) sizeF
      (size_nonneg _) (by have := u.L_pos; unfold seedErrV; positivity)).trans (by exact seed_sizeV u)
  change 1 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair Yc F
  linarith only [mono, loss, err]

variable {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B)
    (ho : hpOrth W.port q) (hs : SourceV m l q Y s)
include ho hs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma seedV : SeedV t m J W l Y where
  source := by
    obtain ⟨z,f,hz,hf,-,-,e⟩ := hs
    exact ⟨z,f,hz,hf,e⟩
  recipe_Y := hs.recipe
  fresh_Y := hs.fresh hm ho
  size_Y := by
    have hx : size (c.photoV m l) ≤ 3/2 :=
      le_of_sq_le_sq ((c.size_imageV hm (orbit_centerV l)).trans_le (by norm_num)) (by positivity)
    exact (size_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le hy) hx).trans
      (by linarith only [show 4 * seedErrV u ≤ 1/2 by exact seed_errorV u]))
  correlation := c.correlationV hm l hy
  absorb q hq a := c.absorbV hm l q hq a hy
  testF β hβ x := by
    refine (dist_triangle4 ..).trans ((add_le_add (add_le_add
      ((dist_warp ..).trans_le ((dist_comm ..).trans_le hy))
      (c.testF_photoV hm J W l β hβ x))
      ((dist_gateAct ..).trans_le hy)).trans (by exact seed_motionV u))

omit hy

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma start_roundV (hB : SmallPort B D.n) : StartV t m W Y ((ribbonV u).round Y) := by
  have h := (ribbonV u).supports_round Y
  refine ⟨⟨h.simple, by simpa only [ribbon_loV,ribbon_hiV,C0,Param.C0] using h.cap,
    ⟨l.y.bits,h.cases_cut .top .bot (fun i => ?_)⟩, ?_⟩, ?_, ?_⟩
  · rw [Levels.cut_round]
    exact hs.recipe _
  · refine ⟨_, hpPair W.port q ho,
      ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small).prod hB,
      fun p hp => ⟨?_, h.cases_cut .top .bot (fun i => ?_)⟩⟩
    · simpa using hp.sub_right hpFst
    · rw [Levels.cut_round]
      exact hs.fresh hm (by simpa using hp.sub_right hpSnd) _
  · have d := (ribbonV u).dist_round_clip Y
    rw [t.B8,Real.sqrt_one,one_mul,ribbon_loV,ribbon_hiV] at d
    exact d.trans ((ribbon_meshV u).trans (by exact bevel_mistV u))
  · rw [h.spread_eq t.ht_bot,t.ht_top,mul_zero,zero_add]
    simp_rw [Levels.cut_round]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs.ht hm W.pos.le _)
      ((ribbonV u).jump_pos i).le).trans ?_
    rw [← Finset.sum_mul,Levels.sum_jump,ribbon_loV,ribbon_hiV,sub_neg_eq_add]
    exact start_spreadV u W.pos

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
