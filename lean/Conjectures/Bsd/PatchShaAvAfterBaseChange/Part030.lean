import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part027
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part028
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part029
-- SPDX-License-Identifier: Apache-2.0

-- ImageTor
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.ImageTor.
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

namespace Canvas

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_torVBc {d k : ℕ} [NeZero d] [NeZero k] {hd : d ∣ u.D} {hk : k ∣ u.D}
    (hb : u.RBc ∣ k) (hk' : seedGridVBc u ≤ k) (p : PatternVBc u.dim hd hk)
    {C a : ℝ} (hC : 0 < C) (hb' : ∀ w, |(p.b w : ℝ)| ≤ C)
    (h : LocFitsVBc u (widthVBc u s) d a (torRadiusVBc u C))
    (hc : 2 * a * u.L^1000 ≤ c.span (rowsVBc u))
    {j : (fixed ℕ)} (q : Pas.HP D.S (HCoordVBc u d j)) (hj : Sized D.n j a)
    (x : u.ΓBc) :
    dist (warp (t.act ((FrameVBc.tor J q x).test p.gate)) (c.imageVBc m p.start))
      (c.imageVBc m (p.pos (D.arena.iso x))) ≤ torStepVBc u := by
  obtain ⟨_,hsharp,hmatch⟩ := c.image_matchVBc hm _ hb p hb'
    (x := D.arena.iso x) (FrameVBc.localized_tor J h q hd hj x)
  have hv := FrameVBc.tor_valid J q hd h.1 hj x
  have ho := orbit_posVBc hb p (D.arena.iso x)

  have hg r := (hmatch r r le_rfl).gap_raw (rows_leVBc u) (c.back_imageVBc hm ho _ _)
    hv.good hv.pure (hv.cost.trans hc) hsharp
  have hu := (hv.eligible (H := ⊤) (g := p.gate) (fun _ => trivial)).act t
  rw [show (FrameVBc.tor J q x).twist _ _ = (FrameVBc.tor J q x).test p.gate from rfl] at hg
  simp_rw [← cut_warp hu] at hg
  refine (dist_gaussian u.L_posBc
    ?_ (c.law_imageVBc hm ho) hg).trans ?_
  · simpa [c.law_imageVBc hm (p.start_orbit.mono hb)] using
      displ_warp (t.act ((FrameVBc.tor J q x).test p.gate)) 0 (c.imageVBc m p.start)
  · simp only [sub_neg_eq_add]
    have he := tor_fractureVBc u hk' hC
    generalize fractureVBc u k C (torRadiusVBc u C) = r at he ⊢
    exact tor_distVBc u he

variable (W : WorkshopVBc D s) {M : Type} (l : LayoutVBc u M)

def photoVBc (m : Meter (F t.Cut)) (l : LayoutVBc u M) := c.imageVBc m (centerVBc D.arena l)

omit hm  in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma orbit_centerVBc : OrbitVBc (bins_dvdVBc u) (centerVBc D.arena l) :=
  (center_orbitVBc ..).mono (bins_dvdVBc u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma testF_photoVBc (β : M → ℤ) (hβ : ∀ i, |β i| ≤ u.r) (x : u.ΓBc) :
    dist (warp (t.act (W.testF J l β x)) (c.photoVBc m l))
      (m.act (l.shift (fun i => β i • x)) (c.photoVBc m l)) ≤ torStepVBc u := by
  rw [W.testF_eq, photoVBc, c.act_imageVBc hm (orbit_centerVBc l),
    ← funext (layout_posVBc D.arena l (u.lvl_dvdBc none) β x)]
  refine c.dist_torVBc hm J (bins_dvdVBc u) (Nat.le_of_dvd u.D_posBc (seedGrid_dvdVBc u)) (layoutPatternVBc D.arena l _ β)
    (C := u.X) u.X_posBc ?_ (fek_fitsVBc u W.pos) ?_
    (W.station none) (u.j_sizedBc D.large W.pos none) x
  · intro w
    show |(β (l.mark w) : ℝ)| ≤ u.r
    exact_mod_cast hβ _
  · simp only [span]
    exact span_boundVBc u W.pos

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
