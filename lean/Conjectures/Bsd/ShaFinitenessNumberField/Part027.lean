import Conjectures.Bsd.ShaFinitenessNumberField.Part026
-- SPDX-License-Identifier: Apache-2.0

-- ImageMatch
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.ImageMatch.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS.Arch

open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV ProbabilityTheory Photon

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {d k : ℕ} [NeZero d] [NeZero k]
    (L : FrameV D d) {hd : d ∣ u.D} {hk : k ∣ u.D} (hb : u.R ∣ k)
    (p : PatternV u.dim hd hk)

namespace Canvas

abbrev WindowV (D : ActDataV u) (d : ℕ) := D.View × u.Grid d

def pixelsAtV (m : Meter (F t.Cut)) (p : PatternV u.dim hd hk) (f : WindowV D d → u.Grid u.D)
    (z : WindowV D d) := pixelV m (p.pos (f z)) z.1

def shiftAtV (hd : d ∣ u.D) (x : u.Grid u.D) (z : WindowV D d) :=
  GridV.inc hd z.2 + x

def labelAtV (s : D.View → u.Grid d → u.Grid u.D) (z : WindowV D d) :=
  (projectV (D.lens z.1)).symm (s z.1 z.2)

include hb
omit  [NeZero d] [NeZero k] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma orbit_posV (x) : OrbitV (bins_dvdV u) (p.pos x) := (p.orbit x).mono hb
include hm

omit [NeZero d] [NeZero k] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
private lemma move_pixelV (x : u.Grid u.D) (r) (z : WindowV D d) :
    t.motion (p.gate z.2) (cut (pixelV m (p.pos x) z.1) r) =
      cut (pixelsAtV m p (shiftAtV hd x) z) r := by
  rw [t.motion_apply, ← hm.NS, pixelsAtV, pixelV, pixelV,
    m.act_f_eq u.rbase ((orbit_posV hb p x).bin_balanced _)]
  exact congrArg (fun f => cut (m.f u.rbase f) r) (funext fun w => p.bin_gate _ _ _ w)

omit [NeZero k] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma bend_imageV (x : u.Grid u.D) (r) :
    (t.act (L.bend p.gate)).map (cut (c.imageV m (p.pos x)) r) =
      cut ((c.mesh L.point).blocks.mix (pixelsAtV m p (shiftAtV hd x))) r := by
  have hx := orbit_posV hb p x
  rw [imageV, Blocks.cut_mix,
    c.bend_glueV _ _ (fun v => cheap_pixelV hm hx v r) (fun v => inv_pixelV hm hx v r),
    Blocks.cut_mix]
  exact congrArg _ (funext (move_pixelV hm hb p x r))

variable {C R : ℝ} (hC : ∀ w, |(p.b w : ℝ)| ≤ C)

include hC

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma near_labelV {x : u.Grid u.D} {s} (h : FrameV.Nearby D s x R) (r) :
    dist ((t.act (L.bend p.gate)).map (cut (c.imageV m (p.pos x)) r))
      ((c.mesh L.point).blocks.glue (fun z => cut (pixelsAtV m p (labelAtV s) z) r)) ≤
      fractureV u k C R := by
  have bal (f : WindowV D d → u.Grid u.D) (z : WindowV D d) :=
    (orbit_posV hb p (f z)).bin_balanced (D.lens z.1)
  have spl := c.mesh_splitsV hm L.point
  rw [c.bend_imageV hm L hb p, ← Blocks.cut_mix]
  refine gaussian_cut_le (v := 2) (by norm_num) (law_mixV spl (bal _)) (law_mixV spl (bal _))
    t.B8 (Real.sqrt_nonneg _) ?_ r
  refine le_trans ?_ ((Real.sqrt_le_iff.mp le_rfl).2)
  refine mul_le_mul_of_nonneg_left
    (dist_mixV hm spl (bal _) (bal _) (fun z => ?_)) (by norm_num)
  refine p.prob_ne_bin hb _ hC ?_
  rw [labelAtV, ← project_valV _ ((projectV _).symm _), AddEquiv.apply_symm_apply,
    shiftAtV, AddSubgroup.coe_add, GridV.coe_inc]
  exact h z.1 z.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma image_matchV {x : u.Grid u.D} {ε : ℝ} (h : L.Localized x w ε R) :
    ∃ rel, Paint.Sharp (D := D.script) (ι := u.Grid d) L.point rel (wet D.script L.raw) w ε ∧
      ∀ a b : ℝ, b ≤ a →
      c.MatchV L p.gate rel (cut (c.imageV m p.start) a) (cut (c.imageV m (p.pos x)) b)
        (fractureV u k C R) := by
  obtain ⟨s,t',hs,ht,hl⟩ := h
  refine ⟨_,hl,fun a b hab => ?_⟩
  rw [← p.pos_zero]
  refine ⟨_,_,?_,?_,?_, c.near_labelV hm L hb p hC (x := 0) hs a,
    c.near_labelV hm L hb p hC ht b⟩
  · exact fun _ => cheap_pixelV hm (orbit_posV hb p _) _ _
  · exact fun _ => inv_pixelV hm (orbit_posV hb p _) _ _
  · intro v i j hij
    simp only [pixelsAtV,labelAtV,hij]
    exact antitone_cut _ hab

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end

-- TorDist
section
/- SPDX-License-Identifier: Apache-2.0
A bound for the distance of the two Gaussian flags, using a common
estimate for the two tails and a separate estimate for the cut error. -/
noncomputable section
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
namespace OAI.NumberTheory.RFS.Arch
variable (u : ParamV)

lemma rowFractionV : (rowsV u : ℝ) / cellsV u ≤ torFluxV u := by
  have hc : 0 < (cellsV u : ℝ) := by exact_mod_cast NeZero.pos _
  have h := u.L_pos
  rw [torFluxV, div_le_div_iff₀ hc (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.L0 (by decide : (30:ℕ) ≤ 70))
    (Nat.cast_nonneg _)).trans (cells_boundsV u).1

private lemma gaussianTailV {L : ℝ} (h : 1e95 ≤ L) :
    √(16000000 / L ^ 6) ≤ 1 / L ^ 2 / 4 := by
  have hp : 0 < L := by linarith only [h]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  field_simp
  nlinarith only [h]

private lemma gaussianCoreV {L E : ℝ} (h : 1e95 ≤ L) (he : E ≤ 5 / L ^ 30) :
    √((L + L) * ((L + L) * (2 * E))) ≤ 1 / L ^ 2 / 2 := by
  have hp : 0 < L := by linarith only [h]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he zero_le_two)
      (add_pos hp hp).le) (add_pos hp hp).le) ?_
  rw [← two_mul]
  field_simp
  have h' : L ≤ L^24 := le_self_pow₀ (by linarith only [h]) (by decide)
  linarith only [h,h']

lemma tor_distV {r : ℝ} (he : r ≤ torFluxV u) :
    √(16000000 / u.L ^ 6) +
    √((u.L + u.L) * ((u.L + u.L) * (2 * (torFluxV u + r + r +
      (rowsV u:ℝ) / cellsV u + (rowsV u:ℝ) / cellsV u)))) +
    √(16000000 / u.L ^ 6) ≤ torStepV u := by
  have h := rowFractionV u
  have hε : torFluxV u + r + r + (rowsV u:ℝ) / cellsV u + (rowsV u:ℝ) / cellsV u ≤
      5 / u.L^30 := by
    unfold torFluxV at *
    linear_combination 2 * he + 2 * h
  unfold torStepV
  linarith only [gaussianTailV u.ubL, gaussianCoreV u.ubL hε]

end OAI.NumberTheory.RFS.Arch
end
end
