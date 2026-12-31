import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part071
-- SPDX-License-Identifier: Apache-2.0

-- Beacon
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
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

namespace OAI.NumberTheory.RFS.Activation.SceneVBc

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

open Jets

def baseFlag (N : ℕ) [NeZero N] (Z : c.Flag) :=
  c.P.route (permVBc d c.l) (c.work N Z)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma idle {w : WorkshopVBc d (scale c.q)} {J : ArchKitVBc d.arena}
    {s} {T} (h : SpecsVBc w J c.l s T) (zero : s.z = 0) (N) [NeZero N] (Z : c.Flag) :
    c.printFlag N T Z = c.baseFlag N Z := by
  apply (isometry_warp (c.P.act T)).injective
  rw [printFlag, warp_unwarp, baseFlag, show T = d.script.gates (permVBc d c.l)⁻¹ from
    funext (h.idle zero), ← BAction.route, ← c.P.route_mul, inv_mul_cancel, BAction.route_one]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma work_move (N : ℕ) [NeZero N] (Z : c.Flag) :
    dist Z (c.work N Z) ≤ √(scale c.q) / u.L := by
  rw [work, dist_comm, dist_cadd_left]
  have k := c.cap_depth N
  have h := dist_mono_left k.1 k.2
  rw [anchor_zero, dist_comm, ← size, dist_comm, ← size, size_anchor,
    abs_of_nonneg (by have := u.L_posBc; positivity), show rate c.Flag = _ from
      (rate_F _).trans c.vol, actSlot_width] at h
  rw [mul_one_div] at h
  exact h.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [scale_pos c.q])) u.L_posBc.le)

variable  {c} {w : WorkshopVBc d (scale c.q)} {N : ℕ} [NeZero N]
variable {J : ArchKitVBc d.arena} {Y Z : c.Flag}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Primer.close_work (h : c.Primer w J N Y Z) :
    dist (clip Y (-C0Bc) C0Bc) (c.work N Z) ≤ √(scale c.q) / u.L^(0.04:ℝ) := by
  refine (dist_triangle _ Z _).trans ?_
  rw [dist_comm _ Z]
  have sq:=scale_pos c.q
  have hl:=u.L_posBc
  have h1:=u.rbaseBc.slackDivL (Real.sqrt_nonneg (scale c.q)) 0.05 0.04 2 (by norm_num) (by norm_num)
  have h2:=u.rbaseBc.slackDivL (Real.sqrt_nonneg (scale c.q)) 1 0.04 2 (by norm_num) (by norm_num)
  rw [u.rbase_LBc] at h1
  rw [u.rbase_LBc,Real.rpow_one] at h2
  have e:dist Z (clip Y (-C0Bc) C0Bc) ≤ √(scale c.q)/u.L^(0.05:ℝ):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt sq.le,pow_two (u.L^(0.05:ℝ)),←Real.rpow_add hl,
      show (0.05:ℝ)+0.05=0.1 by norm_num]
    exact h.close
  linarith only [e,h1,h2,c.work_move N Z]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in

private lemma beacon_scales (u : ParamV) :
    100 * (u.Y:ℝ)^2 ≤ u.L^(0.04:ℝ) := by
  have tL : (u.t:ℝ) ≤ u.L := by
    have hL : u.L = 100 * u.h := by unfold ParamV.L Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.L; ring
    have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eqBc]
    rw [hL, show u.h = Real.log u.X from rfl,hr,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    nlinarith only [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) u.t]
  have ye : (u.Y:ℝ) ≤ u.L^(0.01:ℝ) :=
    (show (u.Y:ℝ) ≤ (u.t:ℝ)^(1e-8:ℝ) from u.y_small).trans
      ((Real.rpow_le_rpow (by positivity) tL (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le u.L0Bc (by norm_num)))
  have s := u.rbaseBc.slackL (by norm_num : (0:ℝ)≤1) (0.01+0.01) 0.04 100 (by norm_num) (by norm_num)
  rw [u.rbase_LBc,one_mul,one_mul,Real.rpow_add u.L_posBc] at s
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) ye) (by norm_num)).trans s

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in

private lemma beacon_ratio (u : ParamV) : 1 / (u.Y:ℝ) ≤ √u.h / √u.gBc := by
  have hp : (0:ℝ) < u.Y := by exact_mod_cast u.Y_posBc
  have hs : (u.stepsBc:ℝ) ≤ u.Y := by exact_mod_cast u.steps_boundsBc.2
  have h1 : (1:ℝ) ≤ u.Y := by exact_mod_cast u.Y_posBc
  have hh := u.h_posBc
  have hg := u.g_posBc
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,one_pow,Real.sq_sqrt hh.le,Real.sq_sqrt hg.le,
    div_le_div_iff₀ (by positivity) hg,one_mul,u.g_eqBc,mul_comm u.h]
  exact mul_le_mul_of_nonneg_right (hs.trans (le_self_pow₀ h1 (by decide))) hh.le


set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Primer.signal_base (h : c.Primer w J N Y Z) :
    scale c.q / (u.Y : ℝ)^3 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.baseFlag N Z) (c.showFlag c.signal) := by
  let x := c.S.meter.f u.rbaseBc c.l.y
  have r := c.l.y.balanced
  have sc : c.signal = dil (√u.h / √u.gBc) x := by
    unfold signal x Meter.f
    rw [dil_dil (by positivity) u.rbaseBc.ratio_pos.le]
    congr 1
    unfold Param.ratio
    rw [u.rbase_hBc]
    have := u.h_posBc
    have := u.g_posBc
    field_simp
  rw [sc, c.show_dil, pair_dil_right (by positivity)]
  let R := c.P.route (permVBc d c.l) (clip Y (-C0Bc) C0Bc)
  have sz : size (c.showFlag x) ≤ u.Y * √(scale c.q) := by
    have : size x ^ 2 = u.gBc / u.h := by
      unfold x
      rw [c.S.meter.size_f_sq _ r, c.S.rate_state, one_mul]
      rw [u.rbase_hBc]
      rfl
    rw [c.size_show, actSlot_width]
    apply le_of_sq_le_sq _ (by positivity)
    have sq:=scale_pos c.q
    have hp : (1:ℝ) ≤ u.Y := by exact_mod_cast u.Y_posBc
    have hs : (u.stepsBc:ℝ) ≤ u.Y := by exact_mod_cast u.steps_boundsBc.2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt sq.le,this,u.g_eqBc,
      mul_div_cancel_right₀ _ u.h_posBc.ne',mul_comm _ (scale c.q),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      (hs.trans (le_self_pow₀ hp (by decide)))) sq.le
  have err : Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair R (c.showFlag x) -
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.baseFlag N Z) (c.showFlag x) ≤ (scale c.q / u.Y) * 0.01 := by
    refine (le_abs_self _).trans ((abs_pair_sub_left ..).trans ?_)
    unfold R
    rw [baseFlag, c.P.dist_route]
    refine (mul_le_mul h.close_work sz (size_nonneg _) (by have := u.L_posBc; positivity)).trans ?_
    have sq:=scale_pos c.q
    have hy : (0:ℝ) < u.Y := by exact_mod_cast u.Y_posBc
    have hl:=u.L_posBc
    rw [div_mul_eq_mul_div,← mul_assoc,mul_comm (√(scale c.q)) (u.Y:ℝ), mul_assoc,
      ←pow_two,Real.sq_sqrt sq.le,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hy]
    linarith only [mul_le_mul_of_nonneg_left (beacon_scales u) sq.le]
  have k : (scale c.q / u.Y) * 0.1 ≤ Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair R (c.showFlag x) := by
    rw [div_mul_eq_mul_div, ← actSlot_width]
    exact h.correlation
  refine le_trans (b := (√u.h / √u.gBc) * ((scale c.q / u.Y) * 0.09)) ?_ ?_
  · have sq:=scale_pos c.q
    have hy : (0:ℝ) < u.Y := by exact_mod_cast u.Y_posBc
    have hyb : (100:ℝ) ≤ u.Y := by
      refine le_trans ?_ u.y_big
      linarith only [Real.add_one_le_exp (1e100:ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (beacon_ratio u) (by positivity))
    field_simp
    linarith only [hyb]
  exact mul_le_mul_of_nonneg_left (by linarith only [err,k]) (by positivity)

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Bandwidth
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Bandwidth.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

noncomputable section
namespace OAI.NumberTheory.RFS.Jets

open OAI.NumberTheory.RankCircuits NSA Growth Pas Op EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma band_leVBc (u : ParamV) {n : (fixed ℕ)} (hn : (Much 2 1 (n : (fixed ℝ)))) (hs : 0 < s) :
    (band n s : (fixed ℝ)) ≤ std (21 / u.L ^ 2) * (u.kBc n s : (fixed ℝ)) := by
  have e := Yt u.rbaseBc hn hs
  rw [Param.k,u.rbase_LBc] at e
  exact e

section

variable {S : Obj.{0}} [HIdx S] {k : (fixed ℕ)}
    (p : HP S (HFin k)) (h : (fixed ℕ))
    {K G : Type} [Field K] [Group G]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma high_rankV [Nonempty S] {r : ℝ} (hr : 0 ≤ r)
    (hk : (h:(fixed ℝ)) ≤ std r * k) :
    (mask (V8 p h) : Op S K G).rank ≤ r := by
  rw [V8, ← inflate_mask, rank_inflate]
  refine ((rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  rw [rawRank_mask, ZW]
  (revert hk; refine (askSt (adB1 (adB1 start h) k) _).use ?_; rintro ⟨⟨_,h⟩,k⟩ hk)
  refine div_le_of_le_mul₀ (by positivity) hr (le_trans ?_ hk)
  exact_mod_cast show (Nat.card {x : Fin k // x.val < h}) ≤ h by
    simpa using Nat.card_le_card_of_injective
      (fun x : {x : Fin k // x.val < h} => (⟨x.val.val, x.property⟩ : Fin h))
      (fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val h) e)))

end

variable (W : WorkshopVBc D s)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma WorkshopVBc.high_rank :
    (mask (V8 W.probe (band D.n s)) : D.script.R).rank ≤ 21 / u.L ^ 2 :=
  Jets.high_rankV _ _ (by positivity) (band_leVBc u (Fits.large D.S) W.pos)

variable {N : ℕ} [NeZero N]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma bucket_boundV {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (Param.r0*d + Param.r0/N) := by
  have hk := Fin.pos x
  have hr : 0 < Param.r0 := by norm_num [Param.r0,Param.C0]
  have : -(Param.r0 * y.val / k) ≤ -(Param.r0 * x.val / k) + Param.r0*d := by field_simp; linarith
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma WorkshopVBc.band_tilt (fine : u.P ^ (100*Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A) ≤ N) {x y : D.S}
    (h : hval (W.probe x) ≤ hval (W.probe y) + band D.n s) :
    let b := W.label N
    (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.S) b) y) x) ?_; exact (fun ρ => tilt N (ρ.1.1.2 ρ.1.2) ≤ tilt N (ρ.1.1.2 ρ.2) + 1/u.L)) := by
  have bh := band_leVBc u (Fits.large D.S (n := D.n)) W.pos
  have c : Param.r0 * (21 / u.L ^ 2) + Param.r0 / N ≤ 1 / u.L := by
    have hl := u.L_posBc
    have hp := u.P_posBc
    have k : u.L^2 ≤ N := ((u.LpowPBc (by norm_num)).trans
      ((by simpa only [pow_one] using pow_le_pow_right₀ u.P0Bc (show 1 ≤ 100*Param.A by norm_num [Param.A])) : u.P ≤ u.P^(100*Param.A))).trans fine
    refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num [Param.C0,Param.r0]) (by positivity) k)).trans ?_
    field_simp
    norm_num [Param.C0,Param.r0]
    linarith only [u.ubLBc]
  unfold label
  generalize W.probe = p at h ⊢
  dsimp only
  (revert bh h; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) x) y) _).use ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,U⟩,p⟩,x⟩,y⟩ bh h)
  refine (bucket_boundV _ _ (21 / u.L ^ 2) ?_).trans (add_le_add le_rfl c)
  exact le_trans (by exact_mod_cast h) (add_le_add le_rfl bh)

end OAI.NumberTheory.RFS.Jets
end
end

-- Recenter
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Recenter.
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
variable (w : WorkshopVBc d (scale c.q)) (N : ℕ) [NeZero N]
variable (m : FinEmb d.K d.arena.p)


def mist : ℝ := √(scale c.q * u.P) / u.L ^ (0.03:ℝ)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma day_rate :
    rate (F (c.day m).bar.Cut) = u.P * (actSlot c.q).width := by
  rw [rate_F, (c.day m).grade.total_eq]
  exact congrArg (u.P * ·) c.vol

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma iris_cap {a b} {x : c.Flag} (hx : InCap a b x) : InCap a b ((Board.Eye.iris (c.day m)) x) :=
  Cross.Run.push_cap (c.day m).grade.toPush hx

structure Translation (V : d.script.Bop) : Prop where
  ok (σ) : TranslateVBc w (d.script.emb m σ) (V σ)

namespace Translation

variable {c w m} {V : d.script.Bop} (h : c.Translation w m V)
include h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma pure : V.Pure := fun σ => (h.ok σ).pure

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma turn : (c.day m).Turn V :=
  (c.day m).turn (fun σ => (h.ok σ).rat) (h.pure.safe _)
    (fun σ => Op.Supported.mono (h.ok σ).inv_pure
      (Set.singleton_subset_iff.mpr c.l.safe.one_mem))
    (fun σ => (h.ok σ).unit) (fun σ => (h.ok σ).here)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma fixes {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) x) = (Board.Eye.iris (c.day m)) x := by
  refine warp_eq fun t => ?_
  rw [(c.day m).cut_iris]
  exact (c.day m).map_trace_le h.turn.valid
    (hx t h.turn.valid.rat h.pure (fun σ => (h.ok σ).onPort))

variable {N}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma motion_offset (fine : u.P ^ (100*A) ≤ N) :
    dist (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.offset w N))) ((Board.Eye.iris (c.day m)) (c.offset w N)) ≤ c.mist := by
  have cap := c.iris_cap m (c.cap_offset w N)
  have leak (t) : gap (cut (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.offset w N))) t) (cut ((Board.Eye.iris (c.day m)) (c.offset w N)) (t - 1 / u.L)) ≤ 0 := by
    rw [cut_warp h.turn.bijective]
    apply le_of_eq
    apply gap_of_le
    refine (c.day m).qUe h.turn.valid (fun σ => ?_) t
    obtain ⟨Q,_,_,d,k⟩ := (h.ok σ).narrow
    exact ⟨Q,d, fun x y g e => w.band_tilt fine (k x y g e)⟩
  refine le_of_sq_le_sq ?_ (by unfold mist; have := u.L_posBc; positivity)
  refine (Arch.dist_sq_of_leakage (by norm_num [Param.r0,Param.C0,r0Bc,C0Bc]) (cap.warp _) cap
    (by simp) (by have := u.L_posBc; positivity) leak).trans ?_
  rw [c.day_rate, actSlot_width, mul_zero, zero_add]
  have sq:=scale_pos c.q
  have hp:=u.P_posBc
  have hl:=u.L_posBc
  rw [mist,div_pow,Real.sq_sqrt (mul_pos sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl]
  have e:=u.rbaseBc.slackDivL (mul_pos sq hp).le 1 (0.03+0.03) (2*r0Bc*0.1)
    (by norm_num) (by norm_num[r0Bc,C0Bc])
  rw [u.rbase_LBc,Real.rpow_one] at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma motion (fine : u.P ^ (100*A) ≤ N)
    {x : c.Flag} (hx : ∀ t, c.P.Fresh w.probe (cut x t)) :
    dist (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N)))) ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N))) ≤ c.mist := by
  have he : (Board.Eye.iris (c.day m)) (cadd x (c.offset w N)) = cadd ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) (c.offset w N)) :=
    (c.day m).Gf (c.fits_racks w N hx) _
  rw [he, warp_cadd, h.fixes hx]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, zero_add]
  exact h.motion_offset fine

end Translation

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma iris_cancel {x y : c.Flag}
    (hx : ∀ t, c.P.Fresh w.probe (cut x t))
    (hy : ∀ t, c.P.Fresh w.probe (cut y t)) :
    dist ((Board.Eye.iris (c.day m)) (cadd x (c.offset w N))) ((Board.Eye.iris (c.day m)) (cadd y (c.offset w N))) = dist ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) y) :=
  (c.day m).qva (c.fits_racks w N hx) (c.fits_racks w N hy) _

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end
