import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part034
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part037
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part038
-- SPDX-License-Identifier: Apache-2.0

-- Enlarge
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Enlarge.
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
    {M : Type} (l : LayoutVBc u M)

open Pas

namespace Canvas

private abbrev baseV (D : ActDataVBc u) (l : LayoutVBc u M) :=
  fun w => snapVBc (seedGrid_dvdVBc u) (centerVBc D.arena l w)

private abbrev initialV (D : ActDataVBc u) (l : LayoutVBc u M) :=
  fun w => GridV.inc (seedGrid_dvdVBc u) (baseV D l w)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma base_balV : Balanced (baseV D l) :=
  ((center_orbitVBc ..).mono (seedGrid_dvdVBc u)).snap_balanced

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma startV :
    dist (c.imageVBc m (initialV D l)) (m.f u.rbaseBc (baseV D l)) ≤ seedErrVBc u := by
  have hx : OrbitVBc (seedGrid_dvdVBc u) (initialV D l) :=
    coarse_orbitVBc _ (l.y.relabel D.arena.iso.toEquiv)
  have e : c.focusVBc m (fun _ => initialV D l) = m.f u.rbaseBc (baseV D l) := by
    refine Eq.trans ?_ ((c.prism_splitsVBc hm).fits_f u.rbaseBc (baseV D l)).mix_const
    exact congrArg c.prism.blocks.mix (funext fun v => m.f_congr u.rbaseBc
      (hx.bin_balanced (D.lens v)) (base_balV (D := D) l)
      (fun x y => by simp [binVBc,initialV,project_incVBc]))
  rw [← e]
  exact c.dist_image_focusVBc hm hx

variable {j : (fixed ℕ)}

omit hm in
def SourceVBc {B : NSA.Obj.{0}} (m : Meter (F t.Cut)) (l : LayoutVBc u M) (q : HP D.S B)
    (Y : F t.Cut) (b : ℝ) : Prop :=
  ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧ OnPort q f ∧
    f.cost D.n ≤ b ∧ Y = warp (t.act f) (m.eval z)

include J

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma enlargeVBc (hs : 0 < s) (hj : Sized D.n j (seedScaleVBc u s))
    (q : HP D.S (HCoordVBc u (seedGridVBc u) j)) :
    ∃ Y, SourceVBc m l q Y s ∧ dist (c.photoVBc m l) Y ≤ 4 * seedErrVBc u := by
  let P n x := ∃ Y, SourceVBc m l q Y ((n : ℕ) * (2 * seedScaleVBc u s * u.L^1000)) ∧
    dist (c.imageVBc m x) Y ≤ seedErrVBc u + n * torStepVBc u
  suffices h : P (2 * u.dim * seedBitsVBc u) (centerVBc D.arena l) by
    obtain ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ := h
    exact ⟨Y,⟨z,f,hz,hf,hq,hc.trans (by exact seed_costVBc u hs),e⟩,hd.trans (by exact seed_distVBc u)⟩
  refine scheduleVBc (seedGrid_dvdVBc u) (seedBits_specVBc u) (l.y.relabel D.arena.iso.toEquiv) P ?_ ?_
  · have hb : m.Ch l.y.bits (m.f u.rbaseBc (baseV D l)) :=
      m.ch_f u.rbaseBc (base_balV (D := D) l) ((center_depVBc ..).map _)
    obtain ⟨z,hz,he⟩ := hb
    refine ⟨m.f u.rbaseBc (baseV D l),⟨z,1,hz,.one,.one,by simp, by rw [t.act_one,warp_one]; exact he.symm⟩,?_⟩
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact c.startV hm l
  · rintro n p hg hb ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ x
    obtain ⟨x,rfl⟩ := D.arena.iso.surjective x
    let g := (FrameVBc.tor J q x).test p.gate
    have hv := FrameVBc.tor_valid J q (seedGrid_dvdVBc u) (seed_fitsVBc u hs).1 hj x
    have ha : t.Auto l.y.bits g := hv.auto t hg
    have hon : OnPort q g := ⟨_,FrameVBc.tor_eq ..⟩
    refine ⟨warp (t.act g) Y, ⟨z,g*f,hz,ha.mul hf,hon.mul hq,
      (ha.good.cost_mul_le hf.good).trans ((add_le_add (hv.test_cost p.gate) hc).trans
        (le_of_eq (by push_cast; ring))), ?_⟩, ?_⟩
    · rw [e,t.act_mul ha.rat hf.rat,warp_mul ha.bij hf.bij]

    · have h := c.dist_torVBc hm J (dvd_seedGridVBc u) le_rfl p (C := 1) zero_lt_one
        (fun w => by exact_mod_cast hb w) (seed_fitsVBc u hs)
        (by unfold span; exact seed_spanVBc u hs) q hj x
      refine (dist_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le h)
        ((dist_warp ..).trans_le hd)).trans (le_of_eq (by push_cast; ring)))

omit J

variable {A B : NSA.Obj.{0}} {q : HP D.S B} {l} {Y : F t.Cut} {b : ℝ}

omit hm [t.Valid] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma SourceVBc.recipe (h : SourceVBc m l q Y b) (r) :
    t.Recipe m l.y.bits (cut Y r) := by
  obtain ⟨z,f,hz,hf,-,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact .map hf (.ray hz r)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma SourceVBc.ht (h : SourceVBc m l q Y b) (hb : 0 ≤ b) (r) :
    t.ht (cut Y r) ≤ b := by
  obtain ⟨z,f,-,hf,-,hc,rfl⟩ := h
  rw [cut_warp hf.bij]
  have he := hm.cheap_eval z r
  refine (t.ht_map_le hf.good he.small).trans ?_
  rw [he.ht,zero_add]
  nth_rw 1 [show b = b * 1 from (mul_one b).symm]
  exact mul_le_mul hc ((len_mono le_top).trans_eq t.len_top) (Cut.len_nonneg _) hb

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma SourceVBc.fresh [HIdx A] [HIdx B] (h : SourceVBc m l q Y b) {p : HP D.S A}
    (ho : hpOrth p q) (r) :
    t.Fresh p (cut Y r) := by
  obtain ⟨z,f,-,hf,hq,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact ((hm.Ef z r).fresh p).map hf.rat hq ho

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
