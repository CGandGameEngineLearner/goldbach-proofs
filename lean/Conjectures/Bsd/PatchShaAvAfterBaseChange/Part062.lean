import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part061
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part023
-- SPDX-License-Identifier: Apache-2.0

-- Pad
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Pad.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Pas Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets

namespace Arch.PreparedVBc

variable  {u : ParamV} {D : ActDataVBc u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitVBc D.arena}
    {W : WorkshopVBc D s} {M : Type} {l : LayoutVBc u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : PreparedVBc t m J W l N y z)

def padded (_p : PreparedVBc t m J W l N y z) : F t.Cut := z ⊔ W.shelf t N

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma simple_padded : Simple p.padded :=
  p.simple.sup ((t.blocks (W.bins N)).simple_flag _)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma cap_padded : InCap (-C0Bc) C0Bc p.padded :=
  ⟨p.cap.1.trans le_sup_left, sup_le p.cap.2 (W.shelf_cap t N).2⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma recipe_padded : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧
    ∀ r, t.Recipe m I (cut p.padded r) := by
  obtain ⟨I,hI,hz⟩ := p.recipe_Z
  refine ⟨I,hI,fun r => ?_⟩
  rw [padded, cut_sup, WorkshopVBc.shelf, t.cut_offset]
  exact (hz r).sup (.proj (Op.good_blocks ..) (Op.pure_blocks ..) (Op.mask_idem _))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma fresh_shelf (r) : t.Fresh W.probe (cut (W.shelf t N) r) := by
  rw [WorkshopVBc.shelf, t.cut_offset, ← Obj.Hom.map_top]
  exact Tape.Fresh.top.map (Op.rat_blocks ..) (.blocks ..) W.orth_fl.symm

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma fresh_padded (r) : t.Fresh W.probe (cut p.padded r) := by
  rw [padded, cut_sup]
  exact ((p.fresh_Z _).sub _).sup (fresh_shelf _)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma close_padded : dist p.padded (clip y (-C0Bc) C0Bc) ≤ 1/u.L + fogVBc u := by
  have h := dist_sup_left_le z (W.shelf t N) (anchor (-C0Bc))
  rw [sup_eq_left.mpr p.cap.1] at h
  exact (dist_triangle ..).trans (add_le_add (h.trans (W.dist_shelf t N)) p.close)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma height_padded (hm : t.Calibrated m) :
    spread t.ht p.padded ≤ s * u.L ^ 4 := by
  refine le_trans ?_ p.height
  rw [p.simple_padded.spread_eq t.ht_bot p.cap_padded, p.simple.spread_eq t.ht_bot p.cap]
  apply add_le_add (le_refl _)
  refine MeasureTheory.integral_mono (p.simple_padded.integrableOn _)
    (p.simple.integrableOn _) (fun r => ?_)
  change t.ht (cut p.padded r) ≤ _
  rw [padded, cut_sup]
  have hz := (p.recipe_Z.choose_spec.2 r).small hm
  have hs : t.Cheap (cut (W.shelf t N) r) := by
    rw [WorkshopVBc.shelf, t.cut_offset, ← Obj.Hom.map_top]
    exact t.cheap_top.map (Op.good_blocks ..) (Op.cost_blocks ..).le
  refine (le_add_of_nonneg_left (hz.inf hs.small).ht_nonneg).trans ?_
  exact (t.ht_submodular hz hs.small).trans_eq (by rw [hs.ht, add_zero])

def padOffset := cadd p.padded (W.offset t N)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma padOffset_eq :
    p.padOffset = cadd z (W.offset t N) ⊔ W.rail t N := by
  let b := t.blocks (W.label N)
  have hz : b.Fits z := fun r => ((p.fresh_Z r).sub hpSnd).split _
  have hs : b.Fits (W.shelf t N) := fun r => (fresh_shelf r).split _
  unfold padOffset padded WorkshopVBc.rail
  change cadd _ (b.flag _) = cadd _ (b.flag _) ⊔ cadd _ (b.flag _)
  rw [← (hz.sup hs).add_eq_cadd, hz.qec hs, hz.add_eq_cadd, hs.add_eq_cadd]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma padOffset_le : p.padOffset ≤ shift (W.offset t N) C0Bc :=
  (cadd_mono p.cap_padded.2 le_rfl).trans_eq (anchor_cadd ..)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma padOffset_cap : InCap (-C0Bc + -r0Bc) C0Bc p.padOffset := by
  have hr : InCap (-r0Bc) 0 (W.offset t N) :=
    (t.blocks (W.label N)).mix_cap fun i =>
      ⟨anchor_mono (tilt_large i).le, anchor_mono (tilt_nonpos i)⟩
  simpa only [padOffset, add_zero] using Activation.cap_cadd p.cap_padded hr

end Arch.PreparedVBc
end OAI.NumberTheory.RFS
end
end

-- Mount
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Mount.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P104 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory



namespace Activation.SceneVBc

variable {u : ParamV} {d : ActDataVBc u} {c : SceneVBc d}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma balance_view {x} (hx : c.S.Fine x) :
    c.critical.balance (c.S.view c.slot x) ≤ c.critical.mass + c.S.tape.ht x := by
  have h := c.S.valid_nil.price hx c.slot
  rw [c.S.tape.deg_nil, mul_neg] at h
  change -((actSlot c.q).nu * _) ≤ c.critical.price _ at h
  rw [WC.Bundle.balance, sub_eq_add_neg]
  exact add_le_add le_rfl ((neg_le.mp h).trans
    (mul_le_of_le_one_left hx.small.ht_nonneg ((actSlot_nu_bounds c.q).2.trans (by norm_num))))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma tally_balance {x : F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Exposes c.slot x X)
    (k : Simple x) (b : InCap (-C0Bc) C0Bc x) (hx : ∀ r, c.S.Fine (cut x r)) :
    tally c.critical.balance X (-C0Bc) C0Bc ≤ (C0Bc - -C0Bc) * c.critical.mass +
      spread c.S.tape.ht x := by
  rw [k.spread_eq c.S.tape.ht_bot b, c.S.tape.ht_top, mul_zero, zero_add,
    ← tally_const x _ (by norm_num [C0Bc])]
  unfold tally
  rw [← integral_add (k.integrableOn fun _ => c.critical.mass) (k.integrableOn _)]
  refine integral_mono ((h.simple k).integrableOn _)
    (k.integrableOn fun x => c.critical.mass + c.S.tape.ht x) ?_
  intro r
  dsimp only
  rw [h.shows]
  exact balance_view (hx r)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma exposes_offset (c : SceneVBc d) (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N] :
    c.S.Exposes c.slot (w.offset c.S.tape N) (c.offset w N) := by
  refine FinSum.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [WorkshopVBc.offset, Tape.cut_offset, ← Obj.Hom.map_top]
    exact c.S.good_top.map (Op.rat_blocks ..)
  · rw [c.cut_offset, WorkshopVBc.offset, Tape.cut_offset, ← Obj.Hom.map_top,
      ← Obj.Hom.map_top, c.S.tie.view_map _ c.S.good_top (Op.rat_blocks ..), c.S.view_top]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma mount  {w : WorkshopVBc d (scale c.q)} {J : ArchKitVBc d.arena}
    {N : ℕ} [NeZero N] {y z : F c.S.tape.Cut}
    (p : Arch.PreparedVBc c.S.tape c.S.raw J w c.l N y z)
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (ends : ∀ Y, c.S.Exposes c.slot (clip y (-C0Bc) C0Bc) Y → c.AtEnds w J Y)
    (path : ∀ X, c.S.Exposes c.slot p.padOffset X → c.AtPaths w J X) :
    ∃ Y Z, c.Primer w J N Y Z := by
  obtain ⟨Y,h⟩ := FinSum.exists_exposes c.slot (fun r => (p.recipe_Y r).fine.good)
  obtain ⟨I,dI,g⟩ := p.recipe_padded
  obtain ⟨Z,k⟩ := FinSum.exists_exposes c.slot (fun r => (g r).fine.good)
  refine ⟨Y,Z, pulse p.toSeedVBc h T, correlation p.toSeedVBc h T, ends _ (h.clip ..), ?_,
    k.simple p.simple_padded, k.cap (by norm_num [C0Bc]) p.cap_padded, ?_, ?_, ⟨I,dI,?_⟩, ?_,
    path _ (k.cadd (c.exposes_offset w N))⟩
  · rw [k.dist_sq_eq (h.clip ..)]
    exact (c.slot_sum_le (fun _ => pow_le_pow_left₀ dist_nonneg p.close_padded 2)).trans
      (by
        have hl:=u.L_posBc
        have sq:=scale_pos c.q
        have e:1/u.L≤Arch.fogVBc u:=one_div_le_one_div_of_le (by positivity)
          ((Real.rpow_le_rpow_of_exponent_le u.L0Bc (show (1/10:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _))
        have b:Arch.fogVBc u≤1:=by
          unfold Arch.fogVBc
          exact (div_le_one (by positivity)).mpr (Real.one_le_rpow u.L0Bc (by norm_num))
        have a:(1/u.L+Arch.fogVBc u)^2≤4*Arch.fogVBc u:=by
          have h:0≤1/u.L:=by positivity
          nlinarith only [h,e,b]
        rw [←mul_one_div (scale c.q), ←show Arch.fogVBc u=1/u.L^(0.1:ℝ) by
          rw [Arch.fogVBc,show (1/10:ℝ)=0.1 by norm_num]]
        linarith only [mul_le_mul_of_nonneg_left a sq.le,mul_nonneg sq.le ((by positivity:0≤1/u.L).trans e)])
  · intro r
    rw [k.shows]
    exact .view (g r).fine
  · intro r
    rw [k.shows]
    intro _ a b e
    exact c.S.tie.stable_view_bop _ (k.good 1 r) a fun σ =>
      p.fresh_padded _ (a σ) (b σ) (e σ)
  · intro r
    rw [k.shows]
    exact uncolored_recipe T dI (g r)
  · exact (tally_balance k p.simple_padded p.cap_padded (fun r => (g r).fine)).trans
      (by
        have sq:=scale_pos c.q
        have a:=(u.coefLNBc (i:=4) (j:=5) (c:=2*C0Bc+1) (by decide) (by norm_num[C0Bc])).trans (u.LpowXBc (by norm_num))
        linarith only [mul_le_mul_of_nonneg_left low (by norm_num[C0Bc]:0≤C0Bc - -C0Bc),
          mul_le_mul_of_nonneg_left a sq.le,p.height_padded (c.S.calibrated T.tensor)])

end Activation.SceneVBc
end OAI.NumberTheory.RFS
end
end

-- Railing
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Railing.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

noncomputable section

namespace OAI.NumberTheory.RFS.Arch.PreparedVBc

open OAI.NumberTheory.RankCircuits EC Pas Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets

variable  {u : ParamV} {D : ActDataVBc u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitVBc D.arena}
    {W : WorkshopVBc D s} {M : Type} {l : LayoutVBc u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : PreparedVBc t m J W l N y z) {Q : D.script.R}

include p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma stable_cadd (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : TriVBc W Q)
    (a : ℝ) : t.Stable Q (cut (cadd z (W.offset t N)) a) := by
  have b : IsSublattice {X | t.Stable Q X} :=
    { supClosed := fun _ h _ k => Tape.Stable.sup h k
      infClosed := fun _ h _ k => Tape.Stable.inf h k }
  exact (SimpleOn.cadd ⟨p.simple, fun a => p.fresh_Z a hr hp hq⟩
    ⟨(t.blocks (W.label N)).simple_flag _,
      t.specAction.stable_flag hr fun _ _ _ => ht.tilt N⟩ b).mem a

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma warp_side (h : SideVBc W Q) :
    warp (t.act Q) p.padOffset = p.padOffset := by
  rw [p.padOffset_eq, zM5, warp_eq (p.stable_cadd h.onPort h.pure h.rat h.tri),
    WorkshopVBc.warp_rail t N h.rat h.tri h.diag]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma test_pad (i : Fin u.capBc) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (axis : Fin u.dim) :
    dist (warp (t.act (W.testO J l i β axis)) p.padOffset) p.padOffset ≤ 1 / u.P ^ (8*A) := by
  rw [p.padOffset_eq, zM5, WorkshopVBc.warp_rail t N
    (W.testO_eligible ..).rat (W.testO_tri J l i β axis) (W.testO_diag J l i β axis)]
  exact (dist_sup_right_le ..).trans (p.testO i β hβ axis)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma send_total (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : TriVBc W Q)
    (hh : TotalVBc W Q) (a : ℝ) :
    (t.act Q).map (cut p.padOffset a) ≤ cut p.padOffset (a - I8 N) := by
  rw [p.padOffset_eq, cut_sup, cut_sup, Hom.map_sup]
  refine sup_le_sup ?_ (WorkshopVBc.send_rail t N hr ht hh a)
  exact le_trans (p.stable_cadd hq hp hr ht a) ((isFil_cut _).anti (sub_le_self _ (Mo _)))

variable {X X' : D.script.R}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma step_overflow (h : Eligible D.n l.safe X) (h' : Eligible D.n l.safe X')
    (tx : TriVBc W X) (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n) (ht : TriVBc W Q)
    (hh : TotalVBc W Q) (he : OverflowVBc W (X'-Q*X)) :
    gap (unwarp (t.act X) p.padOffset) (unwarp (t.act X') p.padOffset) ≤ I8 N := by
  let x := unwarp (t.act X) p.padOffset
  have le : x ≤ shift (W.offset t N) C0Bc := by
    have h0 := unwarp_mono (t.act X) p.padOffset_le
    rw [← tx.offset h.rat, ← warp_shift, unwarp_warp] at h0
    exact h0
  suffices g : warp (t.act X') x ≤ shift p.padOffset (I8 N) by
    rw [← gap_warp (t.act X'), warp_unwarp, gap_eq_sup, sub_le_iff_le_add]
    exact (len_mono (sup_le g (le_shift _ (Mo _)))).trans
      (by rw [len_shift, t.B8]; simp [add_comm])
  refine le_iff_cut.mpr (fun a => ?_)
  have e := h'.rat.sub (hr.mul h.rat)
  rw [cut_warp (h'.act t), cut_shift, ← sub_add_cancel X' (Q*X), t.act_add e (hr.mul h.rat)]
  apply Hom.add_map_le
  · refine ((Hom.map_mono _ (cut_mono le a)).trans (WorkshopVBc.send_overflow t N e he a)).trans
      (cut_mono ?_ _)
    rw [p.padOffset_eq]; exact le_sup_right
  · rw [t.act_mul hr h.rat, Hom.mul_map, ← cut_warp (h.act t)]
    rw [show warp (t.act X) x = p.padOffset from warp_unwarp ..]
    exact p.send_total hq hp hr ht hh a

end OAI.NumberTheory.RFS.Arch.PreparedVBc
end
end
