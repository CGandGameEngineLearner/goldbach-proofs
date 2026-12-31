import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part071
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part072
-- SPDX-License-Identifier: Apache-2.0

-- Canonical
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Canonical.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P118 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

open MeasureTheory

variable (v : VoucherVBc d c.q)

private abbrev ask (t) := (v.plan.ramp t).probe v.plan.ok

private def shrunk : c.P.toBoard.Bases := c.S.shrink c.slot (ask c v 0)

open Classical in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma harness : HarnessVBc c.P v.w.gauge (shrunk c v) where
  ok := v.w.gauge.ok
  fin := c.S.shrink_fin ..
  le m := c.S.shrink_le _ _ m
  ram m := c.S.ram_le_shrink _ _ m
  extra _ i hi _ hx :=
    ((c.S.mem_shrink _ (ask c v 0)).mp hx).2 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)


set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma ramp_web (t) :
    cut (c.ramp v.w v.N) t =
      c.S.web c.slot (ask c v t).block (ask c v t).thinner := by
  rw [ramp, offset, ← (c.fits_depth v.w v.N).add_eq_cadd, Blocks.cut_add, Blocks.glue]
  refine iSup_congr fun i => ?_
  rw [c.rack_inf v.w v.N (c.fresh_depth v.N v.w _), c.cut_depth]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma uses_ticket :
    tally (c.critical.receipt (shrunk c v) (HarnessVBc.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.ramp v.w v.N)) (-(4*C0Bc)) (2*C0Bc) =
      v.plan.ticket c.S.fee := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [cut_warp (v.w.gauge.ok.bijective _), ramp_web]
  exact (c.S.fee_extra (s := c.slot) (p := ask c v t)
    ((v.plan.valid t).mono c.menu)).symm

variable {c}  {J : ArchKitVBc d.arena} {Y Z : c.Flag}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma input (h : c.Primer v.w J v.N Y Z) :
    tally (c.critical.receipt (shrunk c v) (HarnessVBc.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (-3*C0Bc) (2*C0Bc) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee := by
  have rg := (v.w.gauge.ok.Ggood 0).rat
  have s := (h.masked_load.push_act rg).stock
  have le := (harness c v).le
  calc
    _ ≤ tally (c.critical.receipt (shrunk c v) (HarnessVBc.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (C0Bc + -(4*C0Bc)) (C0Bc + 2*C0Bc) :=
      tally_sub_le s.simple (fun t => c.funded.receipt_nonneg le (s.mem t))
        (by norm_num [C0Bc]) (by norm_num [C0Bc])
    _ ≤ tally c.critical.balance Z (-C0Bc) C0Bc + _ := by
      rw [h.load_ramp, warp_cadd, c.gauge_fix v.w v.w.gauge.ok h.fresh]
      exact c.funded.tally_receipt le h.masked.stock
        ((c.masked_ramp ..).push_act rg).stock h.cap
        (((c.cap_ramp ..).warp _).2.trans (anchor_mono (by simp only [C0Bc]; have := u.L_posBc; field_simp; nlinarith [u.ubLBc,u.L_posBc])))
        (by norm_num [C0Bc]) (by norm_num [C0Bc])
    _ ≤ _ := add_le_add h.cost (uses_ticket c v).le

variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma launch_bridge (h : c.Primer v.w J v.N Y Z) (spec : SpecsVBc v.w J c.l s T) :
    BridgeVBc c.P s v.w.gauge T (c.load v.w v.N Z) := by
  intro m hot
  obtain ⟨X,p,j,o,r⟩ := spec.ram m.1 hot m.2
  have e := fun σ => (p σ).finalEligible
  exact ⟨X, fun σ => (e σ).rat, fun σ => (j σ).1.integral, c.full.uT e, o,
    h.path_load (c.operator spec).rat p, r⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma output (h : c.Primer v.w J v.N Y Z) (spec : SpecsVBc v.w J c.l s T) :
    tally c.critical.balance
        (warp (c.P.act (v.w.gauge.G 0)) (cadd (c.printFlag v.N T Z) (c.offset v.w v.N)))
        (-3*C0Bc) (2*C0Bc) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee + scale c.q * u.X ^ 40 := by
  have op := c.operator spec
  rw [← op.unwarp_load v.N]
  have vol : c.P.obj.vol ≤ scale c.q := c.vol.le.trans (by
    rw [actSlot_width]; exact mul_le_of_le_one_right (scale_pos _).le (by norm_num))
  refine (launchVBc c.P c.full vol (harness c v) (launch_bridge v h spec)
    op.bijective op.rat (op.commute (v.w.gauge.ok.Gpure 0) (fun σ => ⟨_,rfl⟩))
    ?_ ((h.masked_load.push_act (v.w.gauge.ok.Ggood 0).rat).stock)).trans
    (add_le_add (input v h) le_rfl)
  refine (c.full.clears op.rat (by have := scale_pos c.q; have := zero_lt_one.trans u.X1Bc; positivity) spec.clears _).mono ?_
  have hc : c.P.capacity = (actSlot c.q).nu := by
    rw [Plate.capacity, c.vol]
    exact (actSlot c.q).rate_mul
  rw [hc, mul_right_comm]
  exact mul_le_of_le_one_left (by have := scale_pos c.q; have := zero_lt_one.trans u.X1Bc; positivity) (by linarith [(actSlot_nu_bounds c.q).2])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Primer.canonical (h : c.Primer v.w J v.N Y Z)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsVBc v.w J c.l s T) :
    tally c.critical.balance (c.printFlag v.N T Z) (-(2*C0Bc)) (2*C0Bc) ≤
      scale c.q * u.X ^ 41 := by
  have op := c.operator spec
  refine (c.exhibit v.w v.N v.w.gauge.ok v.dvd v.many
    (h.masked_print op.rat).stock (op.fresh h.fresh_work)).trans ?_
  refine (mul_le_mul_of_nonneg_left (output v h spec) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ticket) le_rfl)
    (by norm_num)).trans ?_
  have sq:=scale_pos c.q
  have a:=u.LpowXBc (n:=4) (by decide)
  have b:=le_self_pow₀ u.X0Bc (by decide:40≠0)
  linarith only [mul_le_mul_of_nonneg_left a sq.le,mul_le_mul_of_nonneg_left b sq.le,
    mul_le_mul_of_nonneg_left (u.coefXBc (i:=40) (j:=41) (c:=192) (by decide) (by norm_num)) sq.le]

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- White
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.White.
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
namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma fixed_target {g} (h : g ∈ c.l.safe) (v) :
    c.S.meter.act g (c.target v) = c.target v := by
  rw [target, Meter.act, gateAct_dil]
  exact congrArg (dil _) (c.act_marker h v)



set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma near_price :
    dist (shift c.dose.price c.cash) (c.S.price c.target) ≤ scale c.q / u.P := by
  have h := c.S.dist_price_le d.arena.unram (fun v => shift (c.dose.Q v) c.cash) c.target
  rw [c.S.price_shift d.arena.unram, ← Finset.sum_mul, VPlace.sum_weight, one_mul] at h
  refine h.trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (c.near v) (VPlace.weight_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma fixed_price {g} (h : g ∈ c.l.safe) :
    c.S.meter.act g (c.S.price c.target) = c.S.price c.target :=
  (c.S.price_law d.arena.unram).act c.target g |>.symm.trans
    (congrArg _ (funext <| c.fixed_target h))

def White (X : c.Cut) : Prop :=
  ∀ {x : c.S.State}, c.site.Marker c.l.mark.bits x →
    (∀ g ∈ c.l.safe, c.S.meter.act g x = x) → pair (c.showFlag x) (indic X) = 0

variable {c} {X : c.Cut}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Uncolored.white {I} (h : c.Uncolored I c.l.mark.bits X) : c.White X :=
  fun hx _ => h.zero hx

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma white_unwarp {z : c.Flag} (hz : ∀ t, c.White (cut z t))
    {B : d.script.Bop} (hr : B.Rat) (hs : B.Safe c.l.safe)
    (hb : Function.Bijective (c.P.act B)) (t) :
    c.White (cut (unwarp (c.P.act B) z) t) := by
  intro x hx hi
  rw [← pair_warp (c.P.act B), c.warp_show hr hs hi, warp_indic hb, ← cut_warp hb, warp_unwarp]
  exact hz t hx hi

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma White.zero_target (h : c.White X) (v) :
    pair (c.showFlag (c.target v)) (indic X) = 0 :=
  h (.ch (c.ch_target v)) fun _ hg => c.fixed_target hg v

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma White.zero_price (h : c.White X) :
    pair (c.showFlag (c.S.price c.target)) (indic X) = 0 :=
  h ⟨c.target,c.ch_target,rfl⟩ fun _ hg => c.fixed_price hg


set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma error {x y : c.S.State}
    (h : pair (c.showFlag x) (indic X) = 0)
    (d : dist (shift y c.cash) x ≤ scale c.q / u.P) :
    |pair (c.showFlag y) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) := by
  have hp := abs_pair_sub_left (c.showFlag (shift y c.cash)) (c.showFlag x) (indic X)
  rw [h, sub_zero] at hp
  rw [← show len (indic X) = len X from len_ind _, ← pair_shift_left, ← c.show_shift]
  apply hp.trans
  refine le_of_sq_le_sq ?_ (mul_nonneg (actSlot _).width_pos.le (div_nonneg (scale_pos c.q).le u.P_posBc.le))
  rw [mul_pow, c.dist_sq_show, show size (indic X) ^ 2 = len X from size_sq_ind _]
  have : len X ≤ (actSlot c.q).width := (len_le_total X).trans_eq c.vol
  calc
    _ ≤ (actSlot c.q).width * (scale c.q / u.P) ^ 2 * (actSlot c.q).width := by
      have := len_nonneg X
      have := (actSlot c.q).width_pos
      gcongr
    _ = _ := by ring

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma White.error_charge (h : c.White X) (v) :
    |pair (c.showFlag (c.dose.Q v)) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) :=
  error (h.zero_target v) (c.near v)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma White.error_quote (h : c.White X) :
    |pair (c.dose.quoteOn c.slot) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) :=
  error h.zero_price c.near_price

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- FinishCost
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.FinishCost.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P118 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

open Jets MeasureTheory

variable {c} 

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma White.paid {X : c.Cut} (h : c.White X) (hx : c.S.Mask c.slot X) :
    c.S.paid c.S.view c.dose.hist c.slot X ≤
      (actSlot c.q).rate * (c.cash * len X + (actSlot c.q).width * (scale c.q / u.P)) := by
  refine (c.dose.paid_bound hx).trans (mul_le_mul_of_nonneg_left ?_
    (actSlot c.q).rate_pos.le)
  have one (v) : -Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.showFlag (c.dose.Q v)) (indic X) ≤
      c.cash * len X + (actSlot c.q).width * (scale c.q / u.P) := by
    linarith only [(abs_le.mp (h.error_charge v)).1]
  refine (Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (one v) (VPlace.weight_pos v).le)).trans_eq ?_
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma White.cost {X : c.Cut} (h : c.White X) (hx : c.S.Mask c.slot X) :
    c.dose.cost c.slot X ≤ c.critical.balance X + scale c.q / u.P := by
  let r := (actSlot c.q).rate
  let m := (actSlot c.q).width
  let e := scale c.q / u.P
  let p := Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.dose.quoteOn c.slot) (indic X)
  let b := c.S.paid c.S.view c.dose.hist c.slot X
  have price : c.critical.price X = (c.dose.can c.slot m).price X + b :=
    c.S.price_paid c.S.view c.dose.hist c.slot _ hx.good
  have qp : p ≤ m * e - c.cash * len X :=
    le_sub_iff_add_le.mpr (abs_le.mp h.error_quote).2
  have err : b + r * p ≤ e := calc
    _ ≤ _ := add_le_add (h.paid hx)
      (mul_le_mul_of_nonneg_left qp (actSlot c.q).rate_pos.le)
    _ = (2 * (r*m)) * e := by dsimp [r,m,e]; ring
    _ ≤ e := mul_le_of_le_one_left (by unfold e; exact div_nonneg (scale_pos c.q).le u.P_posBc.le) (by
      unfold r m
      rw [(actSlot c.q).rate_mul]
      linarith [(actSlot_nu_bounds c.q).2])
  change c.critical.mass - (c.dose.can c.slot m).price X + r * p ≤
    c.critical.mass - c.critical.price X + e
  rw [price]
  linarith only [err]

variable (v : VoucherVBc d c.q) {J : ArchKitVBc d.arena} {Y Z : c.Flag}
variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Primer.test (h : c.Primer v.w J v.N Y Z) (tensor : c.Tensor)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsVBc v.w J c.l s T) :
    c.Test (c.printFlag v.N T Z) := by
  have op := c.operator spec
  have m := h.masked_print op.rat
  refine ⟨m.simple, h.cap_print T, m.mem, ?_⟩
  have white (t) : c.White (cut (c.printFlag v.N T Z) t) := by
    obtain ⟨_,_,w⟩ := h.clean_work tensor
    exact white_unwarp (fun _ => (w _).white) op.rat (fun σ => (op.eligible σ).supp) op.bijective _
  refine (tally_mono m.simple m.simple (g := fun X => c.critical.balance X + scale c.q / u.P)
    (fun t _ => White.cost (white t) (m.mem _))).trans ?_
  refine (tally_add m.simple c.critical.balance (fun _ => scale c.q / u.P) _ _).le.trans ?_
  rw [tally_const _ _ (by norm_num [Param.C0])]
  refine (add_le_add (h.canonical v ticket spec) le_rfl).trans ?_
  have sq:=scale_pos c.q
  have hp:=u.P_posBc
  rw [← mul_div_assoc (2*Param.C0 - -(2*Param.C0)),mul_comm _ (scale c.q),mul_div_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ sq.le
  have hv:(2*Param.C0 - -(2*Param.C0))/u.P≤1:=(div_le_one hp).mpr (by norm_num[Param.C0];linarith only[u.ubPBc])
  linarith only [hv,u.coefXBc (i:=41) (j:=51) (c:=2) (by decide) (by norm_num),one_le_pow₀ u.X0Bc (n:=41)]

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end
