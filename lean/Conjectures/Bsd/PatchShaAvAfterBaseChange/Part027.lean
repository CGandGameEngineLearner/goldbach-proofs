import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part026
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

variable {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {d k : ℕ} [NeZero d] [NeZero k]
    (L : FrameVBc D d) {hd : d ∣ u.D} {hk : k ∣ u.D} (hb : u.RBc ∣ k)
    (p : PatternVBc u.dim hd hk)

namespace Canvas

abbrev WindowVBc (D : ActDataVBc u) (d : ℕ) := D.View × u.GridBc d

def pixelsAtVBc (m : Meter (F t.Cut)) (p : PatternVBc u.dim hd hk) (f : WindowVBc D d → u.GridBc u.D)
    (z : WindowVBc D d) := pixelVBc m (p.pos (f z)) z.1

def shiftAtVBc (hd : d ∣ u.D) (x : u.GridBc u.D) (z : WindowVBc D d) :=
  GridV.inc hd z.2 + x

def labelAtVBc (s : D.View → u.GridBc d → u.GridBc u.D) (z : WindowVBc D d) :=
  (projectVBc (D.lens z.1)).symm (s z.1 z.2)

include hb
omit  [NeZero d] [NeZero k] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma orbit_posVBc (x) : OrbitVBc (bins_dvdVBc u) (p.pos x) := (p.orbit x).mono hb
include hm

omit [NeZero d] [NeZero k] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
private lemma move_pixelV (x : u.GridBc u.D) (r) (z : WindowVBc D d) :
    t.motion (p.gate z.2) (cut (pixelVBc m (p.pos x) z.1) r) =
      cut (pixelsAtVBc m p (shiftAtVBc hd x) z) r := by
  rw [t.motion_apply, ← hm.NS, pixelsAtVBc, pixelVBc, pixelVBc,
    m.act_f_eq u.rbaseBc ((orbit_posVBc hb p x).bin_balanced _)]
  exact congrArg (fun f => cut (m.f u.rbaseBc f) r) (funext fun w => p.bin_gate _ _ _ w)

omit [NeZero k] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma bend_imageVBc (x : u.GridBc u.D) (r) :
    (t.act (L.bend p.gate)).map (cut (c.imageVBc m (p.pos x)) r) =
      cut ((c.mesh L.point).blocks.mix (pixelsAtVBc m p (shiftAtVBc hd x))) r := by
  have hx := orbit_posVBc hb p x
  rw [imageVBc, Blocks.cut_mix,
    c.bend_glueVBc _ _ (fun v => cheap_pixelVBc hm hx v r) (fun v => inv_pixelVBc hm hx v r),
    Blocks.cut_mix]
  exact congrArg _ (funext (move_pixelV hm hb p x r))

variable {C R : ℝ} (hC : ∀ w, |(p.b w : ℝ)| ≤ C)

include hC

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma near_labelVBc {x : u.GridBc u.D} {s} (h : FrameVBc.Nearby D s x R) (r) :
    dist ((t.act (L.bend p.gate)).map (cut (c.imageVBc m (p.pos x)) r))
      ((c.mesh L.point).blocks.glue (fun z => cut (pixelsAtVBc m p (labelAtVBc s) z) r)) ≤
      fractureVBc u k C R := by
  have bal (f : WindowVBc D d → u.GridBc u.D) (z : WindowVBc D d) :=
    (orbit_posVBc hb p (f z)).bin_balanced (D.lens z.1)
  have spl := c.mesh_splitsVBc hm L.point
  rw [c.bend_imageVBc hm L hb p, ← Blocks.cut_mix]
  refine gaussian_cut_le (v := 2) (by norm_num) (law_mixVBc spl (bal _)) (law_mixVBc spl (bal _))
    t.B8 (Real.sqrt_nonneg _) ?_ r
  refine le_trans ?_ ((Real.sqrt_le_iff.mp le_rfl).2)
  refine mul_le_mul_of_nonneg_left
    (dist_mixVBc hm spl (bal _) (bal _) (fun z => ?_)) (by norm_num)
  refine p.prob_ne_bin hb _ hC ?_
  rw [labelAtVBc, ← project_valVBc _ ((projectVBc _).symm _), AddEquiv.apply_symm_apply,
    shiftAtVBc, AddSubgroup.coe_add, GridV.coe_incBc]
  exact h z.1 z.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma image_matchVBc {x : u.GridBc u.D} {ε : ℝ} (h : L.Localized x w ε R) :
    ∃ rel, Paint.Sharp (D := D.script) (ι := u.GridBc d) L.point rel (wet D.script L.raw) w ε ∧
      ∀ a b : ℝ, b ≤ a →
      c.MatchVBc L p.gate rel (cut (c.imageVBc m p.start) a) (cut (c.imageVBc m (p.pos x)) b)
        (fractureVBc u k C R) := by
  obtain ⟨s,t',hs,ht,hl⟩ := h
  refine ⟨_,hl,fun a b hab => ?_⟩
  rw [← p.pos_zero]
  refine ⟨_,_,?_,?_,?_, c.near_labelVBc hm L hb p hC (x := 0) hs a,
    c.near_labelVBc hm L hb p hC ht b⟩
  · exact fun _ => cheap_pixelVBc hm (orbit_posVBc hb p _) _ _
  · exact fun _ => inv_pixelVBc hm (orbit_posVBc hb p _) _ _
  · intro v i j hij
    simp only [pixelsAtVBc,labelAtVBc,hij]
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

lemma rowFractionVBc : (rowsVBc u : ℝ) / cellsVBc u ≤ torFluxVBc u := by
  have hc : 0 < (cellsVBc u : ℝ) := by exact_mod_cast NeZero.pos _
  have h := u.L_posBc
  rw [torFluxVBc, div_le_div_iff₀ hc (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.L0Bc (by decide : (30:ℕ) ≤ 70))
    (Nat.cast_nonneg _)).trans (cells_boundsVBc u).1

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

lemma tor_distVBc {r : ℝ} (he : r ≤ torFluxVBc u) :
    √(16000000 / u.L ^ 6) +
    √((u.L + u.L) * ((u.L + u.L) * (2 * (torFluxVBc u + r + r +
      (rowsVBc u:ℝ) / cellsVBc u + (rowsVBc u:ℝ) / cellsVBc u)))) +
    √(16000000 / u.L ^ 6) ≤ torStepVBc u := by
  have h := rowFractionVBc u
  have hε : torFluxVBc u + r + r + (rowsVBc u:ℝ) / cellsVBc u + (rowsVBc u:ℝ) / cellsVBc u ≤
      5 / u.L^30 := by
    unfold torFluxVBc at *
    linear_combination 2 * he + 2 * h
  unfold torStepVBc
  linarith only [gaussianTailV u.ubLBc, gaussianCoreV u.ubLBc hε]

end OAI.NumberTheory.RFS.Arch
end
end
