import Conjectures.Bsd.ShaFinitenessNumberField.Part027
import Conjectures.Bsd.ShaFinitenessNumberField.Part028
import Conjectures.Bsd.ShaFinitenessNumberField.Part029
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

variable {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)

namespace Canvas

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_torV {d k : ℕ} [NeZero d] [NeZero k] {hd : d ∣ u.D} {hk : k ∣ u.D}
    (hb : u.R ∣ k) (hk' : seedGridV u ≤ k) (p : PatternV u.dim hd hk)
    {C a : ℝ} (hC : 0 < C) (hb' : ∀ w, |(p.b w : ℝ)| ≤ C)
    (h : LocFitsV u (widthV u s) d a (torRadiusV u C))
    (hc : 2 * a * u.L^1000 ≤ c.span (rowsV u))
    {j : (fixed ℕ)} (q : Pas.HP D.S (HCoordV u d j)) (hj : Sized D.n j a)
    (x : u.Γ) :
    dist (warp (t.act ((FrameV.tor J q x).test p.gate)) (c.imageV m p.start))
      (c.imageV m (p.pos (D.arena.iso x))) ≤ torStepV u := by
  obtain ⟨_,hsharp,hmatch⟩ := c.image_matchV hm _ hb p hb'
    (x := D.arena.iso x) (FrameV.localized_tor J h q hd hj x)
  have hv := FrameV.tor_valid J q hd h.1 hj x
  have ho := orbit_posV hb p (D.arena.iso x)

  have hg r := (hmatch r r le_rfl).gap_raw (rows_leV u) (c.back_imageV hm ho _ _)
    hv.good hv.pure (hv.cost.trans hc) hsharp
  have hu := (hv.eligible (H := ⊤) (g := p.gate) (fun _ => trivial)).act t
  rw [show (FrameV.tor J q x).twist _ _ = (FrameV.tor J q x).test p.gate from rfl] at hg
  simp_rw [← cut_warp hu] at hg
  refine (dist_gaussian u.L_pos
    ?_ (c.law_imageV hm ho) hg).trans ?_
  · simpa [c.law_imageV hm (p.start_orbit.mono hb)] using
      displ_warp (t.act ((FrameV.tor J q x).test p.gate)) 0 (c.imageV m p.start)
  · simp only [sub_neg_eq_add]
    have he := tor_fractureV u hk' hC
    generalize fractureV u k C (torRadiusV u C) = r at he ⊢
    exact tor_distV u he

variable (W : WorkshopV D s) {M : Type} (l : LayoutV u M)

def photoV (m : Meter (F t.Cut)) (l : LayoutV u M) := c.imageV m (centerV D.arena l)

omit hm  in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma orbit_centerV : OrbitV (bins_dvdV u) (centerV D.arena l) :=
  (center_orbitV ..).mono (bins_dvdV u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma testF_photoV (β : M → ℤ) (hβ : ∀ i, |β i| ≤ u.r) (x : u.Γ) :
    dist (warp (t.act (W.testF J l β x)) (c.photoV m l))
      (m.act (l.shift (fun i => β i • x)) (c.photoV m l)) ≤ torStepV u := by
  rw [W.testF_eq, photoV, c.act_imageV hm (orbit_centerV l),
    ← funext (layout_posV D.arena l (u.lvl_dvd none) β x)]
  refine c.dist_torV hm J (bins_dvdV u) (Nat.le_of_dvd u.D_pos (seedGrid_dvdV u)) (layoutPatternV D.arena l _ β)
    (C := u.X) u.X_pos ?_ (fek_fitsV u W.pos) ?_
    (W.station none) (u.j_sized D.large W.pos none) x
  · intro w
    show |(β (l.mark w) : ℝ)| ≤ u.r
    exact_mod_cast hβ _
  · simp only [span]
    exact span_boundV u W.pos

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
