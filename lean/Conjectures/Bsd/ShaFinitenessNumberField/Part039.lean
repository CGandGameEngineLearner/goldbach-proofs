import Conjectures.Bsd.ShaFinitenessNumberField.Part034
import Conjectures.Bsd.ShaFinitenessNumberField.Part037
import Conjectures.Bsd.ShaFinitenessNumberField.Part038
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

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)
    {M : Type} (l : LayoutV u M)

open Pas

namespace Canvas

private abbrev baseV (D : ActDataV u) (l : LayoutV u M) :=
  fun w => snapV (seedGrid_dvdV u) (centerV D.arena l w)

private abbrev initialV (D : ActDataV u) (l : LayoutV u M) :=
  fun w => GridV.inc (seedGrid_dvdV u) (baseV D l w)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma base_balV : Balanced (baseV D l) :=
  ((center_orbitV ..).mono (seedGrid_dvdV u)).snap_balanced

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma startV :
    dist (c.imageV m (initialV D l)) (m.f u.rbase (baseV D l)) ≤ seedErrV u := by
  have hx : OrbitV (seedGrid_dvdV u) (initialV D l) :=
    coarse_orbitV _ (l.y.relabel D.arena.iso.toEquiv)
  have e : c.focusV m (fun _ => initialV D l) = m.f u.rbase (baseV D l) := by
    refine Eq.trans ?_ ((c.prism_splitsV hm).fits_f u.rbase (baseV D l)).mix_const
    exact congrArg c.prism.blocks.mix (funext fun v => m.f_congr u.rbase
      (hx.bin_balanced (D.lens v)) (base_balV (D := D) l)
      (fun x y => by simp [binV,initialV,project_incV]))
  rw [← e]
  exact c.dist_image_focusV hm hx

variable {j : (fixed ℕ)}

omit hm in
def SourceV {B : NSA.Obj.{0}} (m : Meter (F t.Cut)) (l : LayoutV u M) (q : HP D.S B)
    (Y : F t.Cut) (b : ℝ) : Prop :=
  ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧ OnPort q f ∧
    f.cost D.n ≤ b ∧ Y = warp (t.act f) (m.eval z)

include J

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma enlargeV (hs : 0 < s) (hj : Sized D.n j (seedScaleV u s))
    (q : HP D.S (HCoordV u (seedGridV u) j)) :
    ∃ Y, SourceV m l q Y s ∧ dist (c.photoV m l) Y ≤ 4 * seedErrV u := by
  let P n x := ∃ Y, SourceV m l q Y ((n : ℕ) * (2 * seedScaleV u s * u.L^1000)) ∧
    dist (c.imageV m x) Y ≤ seedErrV u + n * torStepV u
  suffices h : P (2 * u.dim * seedBitsV u) (centerV D.arena l) by
    obtain ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ := h
    exact ⟨Y,⟨z,f,hz,hf,hq,hc.trans (by exact seed_costV u hs),e⟩,hd.trans (by exact seed_distV u)⟩
  refine scheduleV (seedGrid_dvdV u) (seedBits_specV u) (l.y.relabel D.arena.iso.toEquiv) P ?_ ?_
  · have hb : m.Ch l.y.bits (m.f u.rbase (baseV D l)) :=
      m.ch_f u.rbase (base_balV (D := D) l) ((center_depV ..).map _)
    obtain ⟨z,hz,he⟩ := hb
    refine ⟨m.f u.rbase (baseV D l),⟨z,1,hz,.one,.one,by simp, by rw [t.act_one,warp_one]; exact he.symm⟩,?_⟩
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact c.startV hm l
  · rintro n p hg hb ⟨Y,⟨z,f,hz,hf,hq,hc,e⟩,hd⟩ x
    obtain ⟨x,rfl⟩ := D.arena.iso.surjective x
    let g := (FrameV.tor J q x).test p.gate
    have hv := FrameV.tor_valid J q (seedGrid_dvdV u) (seed_fitsV u hs).1 hj x
    have ha : t.Auto l.y.bits g := hv.auto t hg
    have hon : OnPort q g := ⟨_,FrameV.tor_eq ..⟩
    refine ⟨warp (t.act g) Y, ⟨z,g*f,hz,ha.mul hf,hon.mul hq,
      (ha.good.cost_mul_le hf.good).trans ((add_le_add (hv.test_cost p.gate) hc).trans
        (le_of_eq (by push_cast; ring))), ?_⟩, ?_⟩
    · rw [e,t.act_mul ha.rat hf.rat,warp_mul ha.bij hf.bij]

    · have h := c.dist_torV hm J (dvd_seedGridV u) le_rfl p (C := 1) zero_lt_one
        (fun w => by exact_mod_cast hb w) (seed_fitsV u hs)
        (by unfold span; exact seed_spanV u hs) q hj x
      refine (dist_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le h)
        ((dist_warp ..).trans_le hd)).trans (le_of_eq (by push_cast; ring)))

omit J

variable {A B : NSA.Obj.{0}} {q : HP D.S B} {l} {Y : F t.Cut} {b : ℝ}

omit hm [t.Valid] in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma SourceV.recipe (h : SourceV m l q Y b) (r) :
    t.Recipe m l.y.bits (cut Y r) := by
  obtain ⟨z,f,hz,hf,-,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact .map hf (.ray hz r)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma SourceV.ht (h : SourceV m l q Y b) (hb : 0 ≤ b) (r) :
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
lemma SourceV.fresh [HIdx A] [HIdx B] (h : SourceV m l q Y b) {p : HP D.S A}
    (ho : hpOrth p q) (r) :
    t.Fresh p (cut Y r) := by
  obtain ⟨z,f,-,hf,hq,-,rfl⟩ := h
  rw [cut_warp hf.bij]
  exact ((hm.Ef z r).fresh p).map hf.rat hq ho

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
