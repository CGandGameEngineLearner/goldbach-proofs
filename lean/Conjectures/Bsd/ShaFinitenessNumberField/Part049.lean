import Conjectures.Bsd.ShaFinitenessNumberField.Part041
import Conjectures.Bsd.ShaFinitenessNumberField.Part045
import Conjectures.Bsd.ShaFinitenessNumberField.Part046
import Conjectures.Bsd.ShaFinitenessNumberField.Part047
import Conjectures.Bsd.ShaFinitenessNumberField.Part048
-- SPDX-License-Identifier: Apache-2.0

-- FormalLens
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Lens.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2.Jets (LocalizesV)
/- The explicit transfer over the scalar model also adapts the Apache-2.0 proof
in CGandGameEngineLearner/goldbach-proofs, HilbertRationalRankAlgorithm.P124.
That file credits openai/math, the goldbach-proofs contributors and
cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

open OAI.NumberTheory OAI.NumberTheory.RankCircuits EC NSA Pas NumberField

namespace OAI.NumberTheory.RFS

variable {u : ParamV}

namespace Arch.FrameV
open Jets Paint
variable {D : ActDataV u} {d : ℕ} {w ε R : ℝ}

variable [NeZero d] {j k : (fixed ℕ)} (J : ArchKitV D.arena)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 900000 in
private lemma inflate_formalV {U : Type} [Fintype U] [Nonempty U]
    {s : ℝ} (hs : 0 < s) (n j k : ℕ)
    (p : Port U (Conjectures.Bsd.ShaAvArenaV2.Jets.CoordV u u.D j × Fin k))
    (axis : Fin u.dim)
    (hl : (n : ℝ) * (s * u.P^Param.C / (u.D:ℝ)^2) ≤ (j : ℝ))
    (ht : (k : ℝ) ≤ 2 * (n * (s * u.L^2)))
    (hp : ∀ k (e : Fin u.dim), Conjectures.Bsd.ShaAvArenaV2.Jets.FormalGoodV
      D.arena u.D j k (J.formal u.D j k e)) :
    LocalizesV D.arena (fun x => ((p.sub Port.fst).get x).1) 0 (fluxV u)
      ((n : ℝ) * (10 * widthV u s)) (radiusV u) (p.infM (J.formal u.D j k axis)) := by
  have lower := tau_lowerV u hs hl
  have bound := tau_probeV u hs hl ht
  have locForm := (hp k axis).loc bound
  have easy := weakenLocalV locForm lower (le_refl _)
  have full := inflateLocalV easy p
  unfold fluxV radiusV
  exact full

private def allPortsV (d : ℕ) (w ε R : ℝ) (j k : (fixed ℕ)) (axis : Fin u.dim) : Prop :=
  (by refine Pin21.pred (adB1 (adB1 (adB1 start D.n) j) k) ?_; exact fun ρ => ∀ (U : Type) [Fintype U] (_ : Nonempty U)
        (p : Port U (Conjectures.Bsd.ShaAvArenaV2.Jets.CoordV u d ρ.1.2 × Fin ρ.2)),
        LocalizesV D.arena (fun x => ((p.sub Port.fst).get x).1) 0 ε
          ((ρ.1.1.2:ℝ) * (10 * w)) R
          (p.infM (J.formal d ρ.1.2 ρ.2 axis)))

set_option maxRecDepth 19000 in
set_option maxHeartbeats 750000 in
private lemma at_all_portsV {s : ℝ} (hs : 0 < s)
    (hj : Sized D.n j (s * u.P^Param.C / (u.D:ℝ)^2))
    (hk : Sized D.n k (s*u.L^2)) (axis : Fin u.dim) : allPortsV J u.D (widthV u s) (fluxV u) (radiusV u) j k axis := by
  have hl := hj.lower
  have ht := hk.upper
  have hp := hj.dyadic_atTop J.formal_good
  let C := adB1 (adB1 (adB1 start D.n) j) k
  have vn : Pin21.Val C D.n (a:=fun _=>ℕ) (fun ρ => ρ.1.1.2) := prev (prev here)
  have vj : Pin21.Val C j (a:=fun _=>ℕ) (fun ρ => ρ.1.2) := prev here
  have vk : Pin21.Val C k (a:=fun _=>ℕ) (fun ρ => ρ.2) := here
  have vn' := mapV (u:=fun z : ℕ => (z:ℝ)) vn
  have vj' := mapV (u:=fun z : ℕ => (z:ℝ)) vj
  have vk' := mapV (u:=fun z : ℕ => (z:ℝ)) vk
  have vlo := stepTruth (mapV₂ (u:=fun x y : ℝ => x ≤ y)
    (mapV₂ (u:=fun x y : ℝ => x*y) vn' (constV (x:=s * u.P^Param.C / (u.D:ℝ)^2))) vj')
  have vhi := stepTruth (mapV₂ (u:=fun x y : ℝ => x ≤ y) vk'
    (mapV₂ (u:=fun x y : ℝ => x*y) (constV (x:=(2:ℝ)))
     (mapV₂ (u:=fun x y : ℝ => x*y) vn' (constV (x:=s*u.L^2)))))
  revert hl ht hp
  refine Claim.use (C:=C) ?_ ?_
  · constructor
    apply impV vlo
    apply impV vhi
    apply impV
    all_goals
      repeat' first
        | exact here | exact vj | exact vn
        | apply emptyV | apply pushV
        | apply propV
  intro ρ hl ht hp U sizeI ne p
  let _ := ne
  exact inflate_formalV (D:=D) (U:=U) J hs ρ.1.1.2 ρ.1.2 ρ.2 p axis hl ht hp


open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Tiny Filter
open Conjectures.Bsd.ShaAvArenaV2.Jets (CoordV)
omit [NeZero d] in
set_option maxRecDepth 26000 in
set_option maxHeartbeats 1200000 in
private lemma ports_localV (p : HP D.S (ProdObj (HCoordV u d j) (HFin k)))
    (axis : Fin u.dim) (hf : allPortsV J d w ε R j k axis) :
    localMatrixV (readPoint (hpSub p hpFst)) 0 w ε R
      (Op.inflate p (J.formalOp d j k axis)).matrix D.n D.arena := by
  simp only [ArchKitV.formalOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  let C := adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) D.n) j) k) p
  obtain ⟨r,y,v⟩ := C.ok
  let S := fun i => (y i).1.1.1.1.1.2
  let sz := fun i => (y i).1.1.1.1.2
  let n := fun i => (y i).1.1.1.2
  let x := fun i => (y i).1.1.2
  let z := fun i => (y i).1.2
  have hs : Rep r D.S S := v.1.1.1.1.1.2
  have hn : Rep r D.n n := v.1.1.1.2
  have hx : Rep r j x := v.1.1.2
  have hz : Rep r k z := v.1.2
  have hA : Rep r (HCoordV u d j) (fun i => CoordV u d (x i)) :=
    rep_prod (rep_std _ (GridV u.dim d)) (rep_prod (rep_hfin (NSA.Lift.rep_map (fun m => m^(u.dim+1)) hx)) (rep_hfin hx))
  have hB := rep_hfin hz
  have hAB := rep_prod hA hB
  let P : ∀ i, Port (S i) (CoordV u d (x i) × Fin (z i)) := fun i => (y i).2
  have hp : Rep r p P := v.2
  have hf1 : Rep r (hpFst (A:=HCoordV u d j) (B:=HFin k))
      (fun i => (Port.fst : Port (CoordV u d (x i) × Fin (z i)) (CoordV u d (x i)))) := by
    exact zr (zm (zm zk hA) hB)
  have hsub : Rep r (hpSub p hpFst) (fun i => (P i).sub Port.fst) := by
    exact zr (zm (zm (zm (zm (zm zk hs) hAB) hA) hp) hf1)
  have ht : Rep r (readPoint (hpSub p hpFst)) (fun i a => (((P i).sub Port.fst).get a).1) := by
    exact zr (zm (zm (zm zk hs) hx) hsub)
  let M : HMatrix (ProdObj (HCoordV u d j) (HFin k)) (ProdObj (HCoordV u d j) (HFin k)) D.K :=
    (by refine (imB1 (adB1 (adB1 start j) k) _).pick ?_; exact (fun ρ => J.formal d ρ.1.2 ρ.2 axis))
  have hm : Rep r M (fun i => J.formal d (x i) (z i) axis) := by exact zr (zm (zm zk hx) hz)
  have hq : Rep r (hpInflate p M) (fun i => (P i).infM (J.formal d (x i) (z i) axis)) := by
    exact zr (zm (zm (zm (zm zk hs) hAB) hp) hm)
  have he := (tr_nonempty _ _ hs).mp (inferInstance : Nonempty D.S)
  have hw := (tr_readProp _ _ _ _ (zm (zm (zm zk hn) hx) hz)).mp hf
  refine (tr_readProp _ _ _ _ (zm (zm (zm (zm (zm zk hs) v.1.1.1.1.2) ht) hq) hn)).mpr ?_
  exact (he.and hw).mono fun i h => @h.2 (S i) (sz i) h.1 (P i)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 750000 in
lemma localized_formal {s : ℝ} (hs : 0 < s)
    (p : HP D.S (ProdObj (HCoordV u d j) (HFin k))) (hd : d = u.D)
    (hj : Sized D.n j (s * u.P^Param.C / (u.D:ℝ)^2))
    (hk : Sized D.n k (s*u.L^2)) (axis : Fin u.dim) :
    Localized (formal J p axis) 0 (widthV u s) (fluxV u) (radiusV u) := by
  subst d
  apply matrix_localizedV (width_posV u hs).le
  exact ports_localV J p axis (at_all_portsV J hs hj hk axis)

end Arch.FrameV
end OAI.NumberTheory.RFS
end
end

-- FoilMove
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.FoilMove.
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

omit [t.Valid]  in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma taper_paymentV (hs : 0 < s) {a b x y : ℝ} {p q : ℕ}
    (ha : a = C0 - p * bevelV u) (hb : b = C0 - q * bevelV u)
    (hx : x ≤ a) (hy : b ≤ y + bevelV u) (h : blurV u ≤ x-y) :
    b ≤ a ∧ p ≤ q ∧ fundV u s * (2*(x-y)) ≤ c.span (q-p) := by
  have h₁ : 2 * bevelV u ≤ blurV u := by exact bevel_blurV u
  have h₂ : b ≤ a := by linarith only [hx,hy,h,h₁,bevel_posV u]
  have hpq : p ≤ q := by
    rw [ha,hb,sub_le_sub_iff_left,mul_le_mul_iff_of_pos_right (bevel_posV u)] at h₂
    exact_mod_cast h₂
  have hpx : 2*(x-y) ≤ (↑(q-p) : ℝ) * (4 * bevelV u) := by
    rw [Nat.cast_sub hpq]
    linarith only [ha,hb,hx,hy,h,h₁]
  refine ⟨h₂,hpq,(mul_le_mul_of_nonneg_left hpx (fund_posV _ hs).le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact taper_boundV u hs) (by positivity)

variable {M : Type} (l : LayoutV u M)

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma gap_foilV (hs : 0 < s)
    {d : ℕ} [NeZero d] {L : FrameV D d} {g : u.Grid d → Gate} {rel}
    (he : ∀ a b, b ≤ a →
      c.MatchV L g rel (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u))
    {x y} (h : blurV u ≤ x-y)
    {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure)
    (hc : f.cost D.n ≤ fundV u s * (2*(x-y)))
    (hl : Paint.Sharp (D := D.script) (ι := u.Grid d) L.point rel (wet D.script f) (widthV u s) (fluxV u)) :
    gap ((t.act (L.twist g f)).map (cut (c.foilV m l) x)) (cut (c.foilV m l) y) ≤
      fluxV u + fluxV u + fluxV u := by
  have hxy : y ≤ x := sub_nonneg.mp (le_trans (by have hp := u.P_pos; unfold blurV; positivity) h)
  rcases le_or_gt y (-C0) with hy|hy
  · rw [(c.cap_foilV l).cut_top hy,gap_of_le le_top]
    have := u.P_pos; unfold fluxV; positivity
  rcases lt_or_ge C0 x with hx|hx
  · rw [(c.cap_foilV l).cut_bot hx,Hom.map_bot,gap_of_le bot_le]
    have := u.P_pos; unfold fluxV; positivity
  obtain ⟨a,p,ex,-,ha,hx',-⟩ := c.taper_cutV hm l (hy.trans_le hxy) hx
  obtain ⟨b,q,ey,hq,hb,-,hy'⟩ := c.taper_cutV hm l hy (hxy.trans hx)
  obtain ⟨hab,hpq,hc'⟩ := c.taper_paymentV hs ha hb hx' hy' h
  rw [ex,ey]
  exact (he a b hab).gap_taper (rows_leV u) hpq hq hf hp (hc.trans hc') hl

variable (W : WorkshopV D s) (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)
    (hβ : ∀ z, |β z| ≤ u.r)
include hβ

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma formal_matchV :
    ∃ rel, Paint.Sharp (D := D.script) (ι := u.Grid (u.lvl (some i))) (W.frameO J i axis).point rel (wet D.script (W.frameO J i axis).raw)
        (widthV u s) (fluxV u) ∧
      ∀ a b, b ≤ a →
        c.MatchV (W.frameO J i axis) (gatesV D.arena l (u.lvl_dvd _) β) rel
          (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u) := by
  have loc : (W.frameO J i axis).Localized 0 (widthV u s) (fluxV u) (radiusV u) :=
    FrameV.localized_formal J W.pos (W.both (some i)) rfl
      (u.j_sized D.large W.pos (some i)) (u.k_sized D.large W.pos) axis
  obtain ⟨rel,h₁,h₂⟩ := c.image_matchV hm _ (bins_dvdV u)
    (layoutPatternV D.arena l (u.lvl_dvd _) β) (C := u.X)
    (fun w => by show |(β (l.mark w) : ℝ)| ≤ u.r; exact_mod_cast hβ _) (x := 0) loc
  refine ⟨rel,h₁,fun a b hab => ?_⟩
  rw [PatternV.pos_zero] at h₂
  have he : fractureV u u.D u.X (radiusV u) ≤ fluxV u := by exact formal_fractureV u
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := h₂ a b hab
  exact ⟨U,V,hU,hU',hUV,hX.trans he,hY.trans he⟩

open Op

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
private lemma gap_cellV (j k : Fin (rowsV u)) (r : ℝ) :
    gap (((t.tiles W.coarseProbe).cell (t.act (W.testO J l i β axis)) j k).map
      (cut (c.foilV m l) (r - halfV u k))) (cut (c.foilV m l) (r - blurV u - halfV u j)) ≤
      fluxV u + fluxV u + fluxV u := by
  have eqn : (t.tiles W.coarseProbe).cell (t.act (W.testO J l i β axis)) j k =
      t.act (block W.coarseProbe j * W.testO J l i β axis * block W.coarseProbe k) := by
    rw [t.act_mul ((rat_block ..).mul (W.testO_good ..).rat) (rat_block ..),
      t.act_mul (rat_block ..) (W.testO_good ..).rat]
    rfl
  rw [eqn]
  rcases lt_or_ge k j with h|h
  · rw [(W.testO_flow ..).zero h,t.act_zero,Hom.zero_map,gap_of_le bot_le]
    have := u.P_pos; unfold fluxV; positivity
  rw [W.testO_eq, ← FrameV.twist_block]
  obtain ⟨rel,hl,he⟩ := c.formal_matchV hm J l W i β axis hβ
  have hv := W.frameO_valid J i axis
  refine c.gap_foilV hm l W.pos he ?_ (((good_block ..).mul hv.good).mul (good_block ..))
    (((pure_block ..).mul hv.pure).mul (pure_block ..))
    ((W.frameO_flow .. |>.cost h).trans ?_) ?_
  · simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul]
    linarith only [tilt_strictAnti.antitone h]

  · rw [depthV,depthV,← mul_sub,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (fund_posV _ W.pos).le
    simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul]
    linarith only [show 0 ≤ blurV u by have hp := u.P_pos; unfold blurV; positivity]
  · rw [wet_mul _ ((pure_block ..).mul hv.pure) (pure_block ..),
      wet_mul _ (pure_block ..) hv.pure]
    exact (hl.mask_left _).mask_right _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma movement_foilV : movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u := by
  let z := (blocksV t W).add (c.foilV m l) (halfV u)
  let f := t.act (W.testO J l i β axis)
  have cap : InCap (-r0) r0 z := by
    apply Blocks.mix_cap
    have hr : 2*C0 ≤ r0 := by norm_num [r0,C0]
    intro j
    refine ((c.cap_foilV l).shift _).mono ?_ ?_ <;>
      simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul] <;>
      linarith only [hr,show -r0 < tilt _ j from tilt_large j,tilt_nonpos j]
  have hg (r) : gap (cut (warp f z) r) (cut z (r-blurV u)) ≤
      rowsV u * ((rowsV u : ℝ) * (fluxV u + fluxV u + fluxV u)) := by
    dsimp only [f,z]
    rw [cut_warp (W.testO_auto t J l i β axis).bij,Blocks.cut_add,Blocks.cut_add]
    rw [show blocksV t W = (t.tiles W.coarseProbe).blocks from rfl]
    refine ((t.tiles W.coarseProbe).gap_glue ..).trans
      ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        c.gap_cellV hm J l W i β axis hβ j k r).trans ?_)
    simp [mul_add]
  refine (dist_of_leakage (neg_le_self (by norm_num [r0,C0])) (cap.warp f) cap t.B8
    (len_warp _ _) (by have hp := u.P_pos; unfold blurV; positivity) hg).trans ?_
  rw [sub_neg_eq_add]
  exact leakage_boundV u

omit hβ in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3700000 in
lemma comparator_foilV {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u) :
    ComparatorV t J W l Y (c.foilV m l) where
  symm := c.symmetric_foilV hm l
  motion := c.movement_foilV hm J l W
  close := (dist_triangle ..).trans ((add_le_add (c.dist_foilV hm l)
    ((dist_clip_le ..).trans hy)).trans (by exact mist_boundV u))

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end
