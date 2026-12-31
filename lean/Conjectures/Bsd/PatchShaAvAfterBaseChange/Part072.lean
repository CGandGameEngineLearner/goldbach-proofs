import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part067
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part060
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part069
-- SPDX-License-Identifier: Apache-2.0

-- Launch
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Launch.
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

namespace OAI.NumberTheory.RFS

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Function Filter Activation MeasureTheory

namespace Activation

variable {u : ParamV} {D : ActDataVBc u}
variable {M : Type} {q : ℚ}
variable {W : WC D.script.wt} [W.Sound]
variable (P : Plate D.script W (actSlot q))

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private lemma rrV (D : Script) (q r) : (actSlot q).ram D r = 6 * diffLog D.K r := by
  rw [OAI.NumberTheory.RankCircuits.Square.Stamp.ram, actSlot_t, actSlot_a,
    mul_right_comm, mul_div_cancel_right₀ _ (scale_pos q).ne']

structure HarnessVBc (g : Gauge D.script) (L : P.Bases) : Prop where
  ok : g.OK
  fin : ∀ᶠ v in cofinite, L v = P.base v
  le (v) : L v ≤ P.base v
  ram (v) : (P.enf v).down ((actSlot q).ram D.script v.1) ≤ L v
  extra (v) : ∀ i ∈ rows D.script, (P.hot v (g.extra i)).Sends (L v) (P.base v)

def BridgeVBc (S : SwitchV D.arena M) (g : Gauge D.script) (B : D.script.Bop)
    (Ω : F P.obj.Cut) : Prop :=
  ∀ (v : FinPlace D.K), D.arena.Hot v.1 →
    ∃ X : D.script.Bop, X.Rat ∧ X.IntegralAt v.2 ∧ Bijective (P.act X) ∧
      (¬S.Involved v.2 → X = B) ∧
      gap (unwarp (P.act B) Ω) (unwarp (P.act X) Ω) ≤ fringeVBc u q ∧
      ∃ C : ℕ → D.script.Bop, (∀ i, (C i).Local v.2 ∧ (C i).BlockConst v.2) ∧
        (∑ i ∈ rows D.script, C i * g.G i) * X = g.G 0

variable {S : SwitchV D.arena M} {g : Gauge D.script} {B : D.script.Bop}
variable {L : P.Bases} {Ω : F P.obj.Cut}

open Classical in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private lemma local_tallyV
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : HarnessVBc P g L)
    (br : BridgeVBc P S g B Ω)
    {x y : F P.obj.Cut}
    (hx : Simple x) (hy : Simple y)
    (ox : x = warp (P.act (g.G 0)) (unwarp (P.act B) Ω))
    (oy : y = warp (P.act (g.G 0)) Ω)
    (v : FinPlace D.K) :
    (∫ t in Set.Ioc (-3*C0Bc) (2*C0Bc),
      (P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t))) ≤ interestVBc q S v := by
  let δ := (actSlot q).ram D.script v.1
  have hr : δ = 6 * diffLog D.K v.1 := rrV _ _ _
  have nn : 0 ≤ δ := hr.symm ▸ (mul_nonneg (by norm_num) (diffLog_nonneg ..))
  let I := Set.Ioc (-3*C0Bc) (2*C0Bc)
  have hint : Integrable (fun t =>
      P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t)) (volume.restrict I) :=
    (hx.integrableOn (P.gainAt v _)).sub (hy.integrableOn (P.gainAt v _))
  by_cases hot : D.arena.Hot v.1
  · obtain ⟨X,a,b,bx,off,close,C,c,id⟩ := br v hot
    let z := unwarp (P.act X) Ω
    let r := warp (P.act (g.G 0)) z

    have k t : (P.act X).map (cut z t) ≤ cut Ω t := by
      rw [cut_unwarp bx, Hom.map_comap_of_surjective bx.2]
    calc
      _ ≤ ∫ t in I, δ * gap (cut x t) (cut r t) := by
        refine integral_mono hint
          (((integrable_gap_cut x r).const_mul δ).restrict) (fun t => ?_)
        rw [oy, cut_warp (hl.ok.bijective _), cut_warp (hl.ok.bijective _)]
        exact P.gainAt_inertia v full nn (hl.ram _) (hl.le _) hl.ok _ (hl.extra _)
          a b (k t) _ c id
      _ ≤ δ * gap x r := by
        rw [integral_const_mul, ← integral_gap_cut]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gap_cut ..)
          (.of_forall fun _ => gap_nonneg ..)) nn
      _ ≤ interestVBc q S v := by
        rw [interest_hotVBc _ _ hot, ← hr, ox, gap_warp]
        refine mul_le_mul_of_nonneg_left ?_ nn
        split
        · exact close
        · rename_i h
          rw [← off h, gap_self]
  · calc
      _ ≤ ∫ _ : ℝ in I, δ * scale q := by
        refine integral_mono hint (integrable_const _) (fun t => ?_)
        refine (sub_le_self _ ?_).trans
          ((P.gainAt_can_le v full nn _).trans
            (mul_le_mul_of_nonneg_left ((cut x t).len_le_vol.trans vol) nn))
        exact Tower.Sub.idx_nonneg _ ((hl.le _).trans (P.le_enf v))

      _ = interestVBc q S v := by
        have vI : volume.real I = 5*C0Bc := by
          rw [Real.volume_real_Ioc]; norm_num [C0Bc]
        rw [setIntegral_const, vI, smul_eq_mul, hr]
        by_cases h : v.1 ∈ D.arena.exc
        · rw [interest_excVBc _ _ h]; ring
        · have unram : Unram D.K v.1 := by_contra fun e => hot ⟨h,e⟩
          rw [interest_unramVBc _ _ unram, unram.diffLog_eq]; ring

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem launchVBc
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : HarnessVBc P g L)
    (br : BridgeVBc P S g B Ω)
    (b : Bijective (P.act B)) (rb : B.Rat)
    (bc : Commute B (g.G 0))
    {w : ℝ} (low : (P.sep w).Fee (P.sep w) (P.act B) (scale q * u.X ^ 39))
    (tin : SimpleOn (P.can w).stock (warp (P.act (g.G 0)) Ω)) :
    tally (P.can w).balance
        (warp (P.act (g.G 0)) (unwarp (P.act B) Ω)) (-3*C0Bc) (2*C0Bc) ≤
      tally ((P.can w).receipt L hl.fin)
        (warp (P.act (g.G 0)) Ω) (-3*C0Bc) (2*C0Bc) + scale q * u.X ^ 40 := by
  obtain ⟨I,hI⟩ := D.script.zd6 (P.enf_fin.and hl.fin)
  have e := unwarp_warp_commute (P.act_commute rb (hl.ok.Ggood 0).rat bc) Ω
  rw [← e]
  have hx := tin.simple.unwarp (P.act B)
  refine (WC.Bundle.tally_transfer (A := P.can w)
    (L := L) (l := hl.fin) low b.2 _ hI hx tin
    (fun t => (cut_unwarp b _ t).symm)
    (by norm_num [C0Bc]) (interestVBc q S)
    (fun v _ => local_tallyV P full vol hl br hx tin.simple e rfl v)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl
    ((add_le_add le_rfl (interest_sumVBc q S I)).trans (by
      have hh := (u.LpowXBc (n:=3) (by norm_num)).trans
        ((by simpa only [pow_one] using pow_le_pow_right₀ u.X0Bc (show 1 ≤ 39 by decide)) : u.X ≤ u.X^39)
      have sq := scale_pos q
      unfold C0Bc
      linarith only [mul_le_mul_of_nonneg_left hh sq.le,mul_le_mul_of_nonneg_left
        (u.coefXBc (i:=39) (j:=40) (c:=5e20+1) (by decide) (by norm_num)) sq.le]))

end Activation
end OAI.NumberTheory.RFS
end
end

-- Exhibit
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Exhibit.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)
variable (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N]

open Stage.Obj OAI.NumberTheory.RankCircuits.NSA

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma gauge_stable (ok : w.gauge.OK) {X : c.Cut} (h : c.P.Fresh w.probe X) :
    (c.P.act (w.gauge.G 0)).Stable X :=
  h (ok.Ggood 0).rat (ok.Gpure 0) fun _ => ⟨_, rfl⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma gauge_fix (ok : w.gauge.OK) {x : c.Flag} (h : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp (c.P.act (w.gauge.G 0)) x = x :=
  warp_eq fun t => c.gauge_stable w ok (h t)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma separates_racks : (c.racks w N).Separates c.critical.stock c.critical.debt :=
  (c.P.block_ortho _).separates (c.S.integral_block c.slot _ _) (c.P.sum_block _)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma rack_inf {X : c.Cut} (h : c.P.Fresh w.probe X) (i) :
    (c.racks w N).block i ⊓ X = (c.P.block (w.label N) i).map X :=
  (inf_comm ..).trans
    (Hom.map_eq_inf ((c.P.block_ortho _).sq i)
      (h.vert (Op.rat_block ..) (Op.pure_block ..) (.block ..))).symm

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma equal_rack_fee (dvd : std N ∣ u.kBc d.n (scale c.q))
    {X : c.Cut} (h : c.P.Fresh w.probe X) (i j) :
    c.critical.debt ((c.racks w N).block i ⊓ X) =
    c.critical.debt ((c.racks w N).block j ⊓ X) := by
  obtain ⟨π,e,hp⟩ := Op.perm_bucket (K := d.K) (G := Gate) w.probe dvd i j
  rw [c.rack_inf w N h, c.rack_inf w N h]
  exact congrArg Neg.neg (c.S.price_block_eq c.slot (w.label N) e
    (h.vert (Op.rat_perm ..) (Op.pure_perm ..) hp) _)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma gauge_pres (ok : w.gauge.OK) (i) :
    (c.P.act (w.gauge.G 0)).map ((c.racks w N).block i) ≤
      (c.racks w N).mask (Set.Ici i) := by
  rw [← Blocks.mask_singleton]
  refine c.P.map_blocks_mask (ok.Ggood 0).rat fun σ x y g hn => ?_
  have h := w.gauge.triangular σ hn
  change hval (w.probe y) ≤ hval (w.probe x) at h
  unfold WorkshopVBc.label
  (revert h; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start d.n) d.S) w.probe) x) y) _).use ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,U⟩,pr⟩,x⟩,y⟩ h)
  exact fun he => le_trans (Set.mem_singleton_iff.mp he).ge (bucketStd_mono h)


set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma many_small (dvd : 64 ∣ N) :
    ∃ I : Finset (Fin N), Fintype.card (Fin N) ≤ 64 * I.card ∧
      ∀ i ∈ I, -3*Param.C0 ≤ -(2*Param.C0) + tilt N i ∧ 2*Param.C0 + tilt N i ≤ 2*Param.C0 := by
  let j : Fin N := ⟨N/64, Nat.div_lt_self (NeZero.pos N) (by decide)⟩
  refine ⟨Finset.Iio j, ?_, ?_⟩
  · rw [Fintype.card_fin, Fin.card_Iio]
    exact (Nat.mul_div_cancel' dvd).ge
  intro i hi
  refine ⟨?_, add_le_of_nonpos_right (tilt_nonpos _)⟩
  have h : 64 * i.val ≤ N := (Nat.mul_le_mul_left 64
    ((Finset.mem_Iio.mp hi).le : i.val ≤ N/64)).trans (Nat.mul_div_le _ _)
  have : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold tilt Param.r0 Param.C0
  field_simp
  linarith [show 64 * (i.val:ℝ) ≤ N by exact_mod_cast h]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma exhibit (ok : w.gauge.OK) (dvd : std N ∣ u.kBc d.n (scale c.q)) (many : 64 ∣ N)
    {x : c.Flag} (hx : SimpleOn c.critical.stock x) (h : ∀ t, c.P.Fresh w.probe (cut x t)) :
    tally c.critical.balance x (-(2*Param.C0)) (2*Param.C0) ≤
      64 * tally c.critical.balance
        (warp (c.P.act (w.gauge.G 0)) (cadd x (c.offset w N))) (-3*Param.C0) (2*Param.C0) := by
  have k := c.fits_racks w N h
  rw [offset, ← k.add_eq_cadd, c.critical.balance_eq]
  obtain ⟨I,hi,ht⟩ := many_small N many
  have b := ok.bijective c.P.toBAction
  unfold warp warpIso
  rw [dite_eq_left b]
  let _ : LinearOrder (Fin N) := inferInstanceAs (LinearOrder (Fin N)ᵒᵈ)
  refine tally_extract c.goodCost (c.separates_racks w N) hx k
    (fun t i j => (c.equal_rack_fee w N dvd (h t) i j).le)
    (Hom.rIso _ b).embed ?_ (c.gauge_pres w N ok)
    (fun t => (c.gauge_stable w ok (h t)).map_eq b.1) (tilt N) _ _ _ _ I hi ht
  intro X
  exact (c.full.rational (ok.Ggood 0).rat _ _).map

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Voucher
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Voucher.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS.Activation

open OAI.NumberTheory.RankCircuits EC NSA Growth
open Gauge.Ramp Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

variable {u : ParamV}

structure VoucherVBc (d : ActDataVBc u) (q : ℚ) where
  w : Jets.WorkshopVBc d (scale q)
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ w.gauge.J
  fine : u.P ^ (100 * Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A) ≤ (N : ℝ) * slack d.script

instance voucherPosBc : rankInstanceType (@VoucherVBc.pos) := @VoucherVBc.pos

namespace VoucherVBc

variable (d : ActDataVBc u) (q : ℚ)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma sized : Sized d.n (u.kBc d.n (scale q)) (scale q * u.L ^ 2) :=
  u.k_sizedBc d.large (scale_pos q)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P099 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
private lemma fineAux (x:ℝ):∃ m:ℕ,x<=((64*2^m:ℕ):ℝ):=by
 obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt x (show (1:ℝ)<2 by norm_num)
 refine ⟨m,hm.le.trans ?_⟩
 push_cast
 exact le_mul_of_one_le_left (by positivity) (by norm_num)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2900000 in
instance avBc072Line335 : Nonempty (VoucherVBc d q) := by
  let w := Classical.choice (Jets.WorkshopVBc.nonempty d (scale_pos q))
  obtain ⟨m, hm⟩ := fineAux
    (u.P ^ (100 * Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A) / slack d.script)
  let N := 64 * 2 ^ m
  have hp : PowTwo (std N) := PowTwo.std
    ⟨6 + m, by rw [pow_add]; rfl⟩
  have : NeZero N := ⟨by dsimp [N]; positivity⟩
  refine ⟨⟨w, N, dvd_mul_right .., ?_, ?_⟩⟩
  · refine hp.dvd (sized d q).dyadic ?_
    change std N ≤ u.kBc d.n (scale q)
    suffices h : std (N : ℝ) ≤ (u.kBc d.n (scale q) : (fixed ℝ)) by
      apply (hnatCast_le (α:=ℝ)).mp
      simpa only [hnatCast_std,std_natCast] using h
    exact (Much.lt_of_mod (Sized.large (sized d q)) ((trop_std ↑N).1)
      (trop_hnatCast (u.kBc d.n (scale q)))).le
  · rw [← div_le_iff₀ (slack_pos _)]
    exact hm

variable {d q}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma mesh_large (v : VoucherVBc d q) : u.P ^ (100*Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A) ≤ v.N :=
  v.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2900000 in
def plan (v : VoucherVBc d q) : Budget.Plan u.rbaseBc d.script q where
  g := v.w.gauge
  ok := v.w.gauge.ok
  lo := by rw [u.rbase_LBc]; exact (sized d q).lower
  hi := by
    rw [u.rbase_LBc]
    refine (sized d q).upper.trans_eq ?_
    rw [std_mul (2:ℝ),std_ofNat]
    change 2 * (hnatCast d.n * _) = hnatCast d.n * _
    ring
  N := v.N
  many := v.many
  dvd := v.dvd
  fine := by
    have hr : u.rbaseBc.P ≤ u.P := by rw [Param.P,u.rbase_XBc]; exact u.P_boundsBc.1
    exact (pow_le_pow_left₀ u.rbaseBc.P_pos.le hr _).trans v.fine

end VoucherVBc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2900000 in
def accountVBc {d : ActDataVBc u} (v : ∀ q, VoucherVBc d q) : AccountVBc d where
  bill q := (v q).plan.bill
  isFee q := (v q).plan.bill_isFee
  congr {_} := (v _).plan.bill_congr
  opening hC ho q := (v q).plan.opening (by rwa [u.rbase_LBc]) ho

end OAI.NumberTheory.RFS.Activation
end
end
