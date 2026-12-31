import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P12Transfer
import Conjectures.Bsd.ShaFinitenessNumberField.Part074
import Conjectures.Bsd.ShaFinitenessNumberField.Part073
-- SPDX-License-Identifier: Apache-2.0

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Day
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Day.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P102 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneV
open OAI.NumberTheory.RankCircuits EC

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

variable (w : FinEmb d.K d.arena.p)

set_option maxRecDepth 16000 in
def day9 : c.P.Eye where
  family := c.S.bases c.dose.hist c.slot
  v := ⟨_,w⟩
  depth := u.P
  precision := 9 * scale c.q * u.P
  safe := c.l.safe
  depth_nn := u.P_pos.le
  precision_nn := (by have := u.P_pos; have := scale_pos c.q; positivity)
  power := fun _ hx =>
    Tower.Lat.down_anti _ (lo_large c.q
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 9) (scale_pos c.q).le)
        (u.P_pos.le)))
      ((c.dose.valid.plate c.slot).pow_lo ⟨_,w⟩ _ hx)
  sends h :=
    c.dose.valid.current.sends_bases_unram c.slot h.rat (c.honors h.rat h.safe _)
      d.arena.unram h.integral

end OAI.NumberTheory.RFS.Activation.SceneV
end
end

-- Operator
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Operator.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
set_option maxRecDepth 15000 in
lemma operator9 {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : Specs9 w J c.l s T) : c.Operator w T :=
  ⟨h.eligible,h.onPool⟩

end OAI.NumberTheory.RFS.Activation.SceneV
end
end

-- Beacon
section
open scoped OAI.NumberTheory.RFS.BsdFinite
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Beacon.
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

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Jets

set_option maxRecDepth 18000 in
lemma idle9 {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : Specs9 w J c.l s T) (zero : s.z = 0) (N) [NeZero N] (Z : c.Flag) :
    c.printFlag N T Z = c.baseFlag N Z := by
  apply (isometry_warp (c.P.act T)).injective
  rw [printFlag, warp_unwarp, baseFlag, show T = d.script.gates (permV d c.l)⁻¹ from
    funext (h.idle zero), ← BAction.route, ← c.P.route_mul, inv_mul_cancel, BAction.route_one]

end OAI.NumberTheory.RFS.Activation.SceneV
end
end

/-! Adapted from Conjectures.Bsd.ShaFinitenessNumberField.
The scalar construction below uses precision 9 times scale times P
for the transferred matrix data. The rest of the argument is imported. -/

-- Canonical
section
open scoped OAI.NumberTheory.RFS.BsdFinite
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

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open MeasureTheory

variable (v : VoucherV d c.q)

private abbrev ask (t) := (v.plan.ramp t).probe v.plan.ok

private def shrunk : c.P.toBoard.Bases := c.S.shrink c.slot (ask c v 0)

open Classical in
set_option maxRecDepth 18000 in
private lemma harness : HarnessV c.P v.w.gauge (shrunk c v) where
  ok := v.w.gauge.ok
  fin := c.S.shrink_fin ..
  le m := c.S.shrink_le _ _ m
  ram m := c.S.ram_le_shrink _ _ m
  extra _ i hi _ hx :=
    ((c.S.mem_shrink _ (ask c v 0)).mp hx).2 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

set_option maxRecDepth 18000 in
private lemma ramp_web (t) :
    cut (c.ramp v.w v.N) t =
      c.S.web c.slot (ask c v t).block (ask c v t).thinner := by
  rw [ramp, offset, ← (c.fits_depth v.w v.N).add_eq_cadd, Blocks.cut_add, Blocks.glue]
  refine iSup_congr fun i => ?_
  rw [c.rack_inf v.w v.N (c.fresh_depth v.N v.w _), c.cut_depth]
  rfl

set_option maxRecDepth 18000 in
private lemma uses_ticket :
    tally (c.critical.receipt (shrunk c v) (HarnessV.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.ramp v.w v.N)) (-(4*C0)) (2*C0) =
      v.plan.ticket c.S.fee := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [cut_warp (v.w.gauge.ok.bijective _), ramp_web]
  exact (c.S.fee_extra (s := c.slot) (p := ask c v t)
    ((v.plan.valid t).mono c.menu)).symm

variable {c}  {J : ArchKitV d.arena} {Y Z : c.Flag}

set_option maxRecDepth 18000 in
private lemma input (h : c.Primer v.w J v.N Y Z) :
    tally (c.critical.receipt (shrunk c v) (HarnessV.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee := by
  have rg := (v.w.gauge.ok.Ggood 0).rat
  have s := (h.masked_load.push_act rg).stock
  have le := (harness c v).le
  calc
    _ ≤ tally (c.critical.receipt (shrunk c v) (HarnessV.fin (harness c v))) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (C0 + -(4*C0)) (C0 + 2*C0) :=
      tally_sub_le s.simple (fun t => c.funded.receipt_nonneg le (s.mem t))
        (by norm_num [C0]) (by norm_num [C0])
    _ ≤ tally c.critical.balance Z (-C0) C0 + _ := by
      rw [h.load_ramp, warp_cadd, c.gauge_fix v.w v.w.gauge.ok h.fresh]
      exact c.funded.tally_receipt le h.masked.stock
        ((c.masked_ramp ..).push_act rg).stock h.cap
        (((c.cap_ramp ..).warp _).2.trans (anchor_mono (by simp only [C0]; have := u.L_pos; field_simp; nlinarith [u.ubL,u.L_pos])))
        (by norm_num [C0]) (by norm_num [C0])
    _ ≤ _ := add_le_add h.cost (uses_ticket c v).le

variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

set_option maxRecDepth 18000 in
private lemma launch_bridge (h : c.Primer v.w J v.N Y Z) (spec : Specs9 v.w J c.l s T) :
    BridgeV c.P s v.w.gauge T (c.load v.w v.N Z) := by
  intro m hot
  obtain ⟨X,p,j,o,r⟩ := spec.ram m.1 hot m.2
  have e := fun σ => (p σ).finalEligible
  exact ⟨X, fun σ => (e σ).rat, fun σ => (j σ).1.integral, c.full.uT e, o,
    h.path_load (c.operator9 spec).rat p, r⟩

set_option maxRecDepth 18000 in
private lemma output (h : c.Primer v.w J v.N Y Z) (spec : Specs9 v.w J c.l s T) :
    tally c.critical.balance
        (warp (c.P.act (v.w.gauge.G 0)) (cadd (c.printFlag v.N T Z) (c.offset v.w v.N)))
        (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.plan.ticket c.S.fee + scale c.q * u.X ^ 40 := by
  have op := c.operator9 spec
  rw [← op.unwarp_load v.N]
  have vol : c.P.obj.vol ≤ scale c.q := c.vol.le.trans (by
    rw [actSlot_width]; exact mul_le_of_le_one_right (scale_pos _).le (by norm_num))
  refine (launchV c.P c.full vol (harness c v) (launch_bridge v h spec)
    op.bijective op.rat (op.commute (v.w.gauge.ok.Gpure 0) (fun σ => ⟨_,rfl⟩))
    ?_ ((h.masked_load.push_act (v.w.gauge.ok.Ggood 0).rat).stock)).trans
    (add_le_add (input v h) le_rfl)
  refine (c.full.clears op.rat (by have := scale_pos c.q; have := zero_lt_one.trans u.X1; positivity) spec.clears _).mono ?_
  have hc : c.P.capacity = (actSlot c.q).nu := by
    rw [Plate.capacity, c.vol]
    exact (actSlot c.q).rate_mul
  rw [hc, mul_right_comm]
  exact mul_le_of_le_one_left (by have := scale_pos c.q; have := zero_lt_one.trans u.X1; positivity) (by linarith [(actSlot_nu_bounds c.q).2])

set_option maxRecDepth 18000 in
lemma Primer.canonical9 (h : c.Primer v.w J v.N Y Z)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : Specs9 v.w J c.l s T) :
    tally c.critical.balance (c.printFlag v.N T Z) (-(2*C0)) (2*C0) ≤
      scale c.q * u.X ^ 41 := by
  have op := c.operator9 spec
  refine (c.exhibit v.w v.N v.w.gauge.ok v.dvd v.many
    (h.masked_print op.rat).stock (op.fresh h.fresh_work)).trans ?_
  refine (mul_le_mul_of_nonneg_left (output v h spec) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ticket) le_rfl)
    (by norm_num)).trans ?_
  have sq:=scale_pos c.q
  have a:=u.LpowX (n:=4) (by decide)
  have b:=le_self_pow₀ u.X0 (by decide:40≠0)
  linarith only [mul_le_mul_of_nonneg_left a sq.le,mul_le_mul_of_nonneg_left b sq.le,
    mul_le_mul_of_nonneg_left (u.coefX (i:=40) (j:=41) (c:=192) (by decide) (by norm_num)) sq.le]

end OAI.NumberTheory.RFS.Activation.SceneV
end
end
-- FinishCost
section
open scoped OAI.NumberTheory.RFS.BsdFinite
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

namespace OAI.NumberTheory.RFS.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Jets MeasureTheory

variable {c}
variable (v : VoucherV d c.q) {J : ArchKitV d.arena} {Y Z : c.Flag}
variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

set_option maxRecDepth 18000 in
lemma Primer.test9 (h : c.Primer v.w J v.N Y Z) (tensor : c.Tensor)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : Specs9 v.w J c.l s T) :
    c.Test (c.printFlag v.N T Z) := by
  have op := c.operator9 spec
  have m := h.masked_print op.rat
  refine ⟨m.simple, h.cap_print T, m.mem, ?_⟩
  have white (t) : c.White (cut (c.printFlag v.N T Z) t) := by
    obtain ⟨_,_,w⟩ := h.clean_work tensor
    exact white_unwarp (fun _ => (w _).white) op.rat (fun σ => (op.eligible σ).supp) op.bijective _
  refine (tally_mono m.simple m.simple (g := fun X => c.critical.balance X + scale c.q / u.P)
    (fun t _ => White.cost (white t) (m.mem _))).trans ?_
  refine (tally_add m.simple c.critical.balance (fun _ => scale c.q / u.P) _ _).le.trans ?_
  rw [tally_const _ _ (by norm_num [Param.C0])]
  refine (add_le_add (h.canonical9 v ticket spec) le_rfl).trans ?_
  have sq:=scale_pos c.q
  have hp:=u.P_pos
  rw [← mul_div_assoc (2*Param.C0 - -(2*Param.C0)),mul_comm _ (scale c.q),mul_div_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ sq.le
  have hv:(2*Param.C0 - -(2*Param.C0))/u.P≤1:=(div_le_one hp).mpr (by norm_num[Param.C0];linarith only[u.ubP])
  linarith only [hv,u.coefX (i:=41) (j:=51) (c:=2) (by decide) (by norm_num),one_le_pow₀ u.X0 (n:=41)]

end OAI.NumberTheory.RFS.Activation.SceneV
end
end
