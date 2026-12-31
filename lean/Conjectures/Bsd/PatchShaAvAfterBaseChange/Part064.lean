import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part063
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part057
-- SPDX-License-Identifier: Apache-2.0

-- Primed
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Primed.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P109 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets



namespace Activation.SceneVBc

variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma transported_unwarp {x} {X : c.Flag} (h : c.S.Exposes c.slot x X)
    {b : d.script.Bop} (hb : ∀ σ, Eligible d.n c.l.safe (b σ)) :
    c.S.Transport c.slot (fun σ => unwarp (c.S.tape.act (b σ)) x) (unwarp (c.P.act b) X) :=
  h.unwarped (fun σ => (hb σ).rat) (fun σ => (hb σ).act _)
    (c.full.uT hb)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma sum_rare {f : d.script.Br → ℝ} {I : Finset d.script.Br}
    (hI : (1 - 1 / u.X) * (Nat.card d.script.Br : ℝ) ≤ I.card)
    (lo : ∀ σ ∈ I, f σ ≤ (Arch.fogVBc u + 1 / u.P ^ (8*A)) ^ 2)
    (hi : ∀ σ, f σ ≤ 16) :
    c.slot.val.width / d.script.g * ∑ σ, f σ ≤ scale c.q / u.L ^ (0.1:ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, d.script.card_br] at hI
  have e : (I.card : ℝ) + (Iᶜ.card : ℝ) = d.script.g := by
    rw [← Nat.cast_add, Finset.card_add_card_compl, d.script.card_br]
  have h : (I.card : ℝ) ≤ d.script.g := e ▸ le_add_of_nonneg_right (by positivity)
  have k : (Iᶜ.card : ℝ) ≤ 1 / u.X * d.script.g := by linarith
  rw [← Finset.sum_add_sum_compl I]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (Finset.sum_le_sum lo) (Finset.sum_le_sum (fun σ _ => hi σ)))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change (actSlot c.q).width / _ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg _))
      (mul_le_mul_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 16)))
    (div_nonneg (actSlot c.q).width_pos.le d.script.g_pos.le)).trans ?_
  rw [mul_comm (1 / u.X) _, mul_assoc d.script.g, ← mul_add, ← mul_assoc,
    div_mul_cancel₀ _ d.script.g_pos.ne', actSlot_width]
  have sq:=scale_pos c.q
  have hl:=u.L_posBc
  have hp:=u.P_posBc
  have hx:=u.X_posBc
  have hf:Arch.fogVBc u≤1:=(div_le_one (by positivity)).mpr (Real.one_le_rpow u.L0Bc (by norm_num))
  have h0:0≤Arch.fogVBc u:=by unfold Arch.fogVBc;positivity
  have t:4*(1/u.X)≤Arch.fogVBc u:=by
    refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hl u.LXBc) (by norm_num:(0:ℝ)≤4)).trans ?_
    simpa only [u.rbase_LBc,Real.rpow_one,Arch.fogVBc] using
      u.rbaseBc.slackDivL zero_le_one 1 (1/10) 4 (by norm_num) (by norm_num)
  have p0:0≤1/u.P^(8*A):=by positivity
  have k:=one_div_le_one_div_of_le hx (u.XPBc.trans (le_self_pow₀ u.P0Bc (by norm_num [A]:8*A≠0)))
  have a:(Arch.fogVBc u+1/u.P^(8*A))^2≤4*Arch.fogVBc u:=by nlinarith only [t,h0,hf,p0,k]
  rw [←mul_one_div (scale c.q), ← show Arch.fogVBc u=1/u.L^(0.1:ℝ) by
    rw [Arch.fogVBc,show (1/10:ℝ)=0.1 by norm_num]]
  linarith only [mul_le_mul_of_nonneg_left a sq.le,mul_le_mul_of_nonneg_left t sq.le,mul_nonneg sq.le h0]

variable {c} {w : WorkshopVBc d (scale c.q)} {J : ArchKitVBc d.arena}
    {y z : F c.S.tape.Cut}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma ends
    (p : Arch.SeedVBc c.S.tape c.S.raw J w c.l y) (hm : c.S.tape.Calibrated c.S.raw)
    (Y : c.Flag) (h : c.S.Exposes c.slot (clip y (-C0Bc) C0Bc) Y) :
    c.AtEnds w J Y := by
  intro s b G I hI hb k
  rw [(transported_unwarp c h hb).dist_sq_eq (c.transported_route h G)]
  refine sum_rare c hI (fun σ hσ => ?_) (fun σ => ?_)
  · rcases k σ hσ with ⟨_,a,e⟩ | ⟨eb,f,e⟩
    · exact pow_le_pow_left₀ dist_nonneg (p.endpoint hm a e) _
    · rw [eb, e, p.endpoint_dummy hm, dist_self, zero_pow (by decide)]
      exact sq_nonneg _
  · rw [warp_clip, unwarp_clip, show (16:ℝ) = (2+2)^2 by norm_num]
    refine pow_le_pow_left₀ dist_nonneg ((dist_clip_le ..).trans ((dist_triangle _ 0 _).trans ?_)) _
    rw [dist_comm 0, ← size, ← size, size_unwarp, size_warp]
    exact add_le_add p.size_Y p.size_Y

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma paths {N : ℕ} [NeZero N] (fine : u.P ^ (100*A) ≤ N)
    (p : Arch.PreparedVBc c.S.tape c.S.raw J w c.l N y z)
    (X : c.Flag) (h : c.S.Exposes c.slot p.padOffset X) :
    c.AtPaths w J X := by
  intro s b b' k
  have hb (σ) : Eligible d.n c.l.safe (b σ) := by
    obtain ⟨f,h₀,_,a,_⟩ := (k σ).via
    rw [← h₀]
    exact (a 0).1
  rw [(transported_unwarp c h hb).gap_eq
    (transported_unwarp c h fun σ => (k σ).finalEligible)]
  exact (c.slot_sum_le (fun σ => p.path fine (k σ))).trans (by have:=u.P_posBc; have:=scale_pos c.q; field_simp; linarith)

end Activation.SceneVBc

open Activation.SceneVBc

instance primerTheoryVBc   : PrimerTheoryVBc where
  primer c w J N _ fine T low := by
    have cal := c.S.calibrated T.tensor
    obtain ⟨_,_,p⟩ := ArchTheoryVBc.prepare c.S.tape c.S.raw J w c.l N cal fine
    exact mount p T low (ends p.toSeedVBc cal) (paths fine p)

end OAI.NumberTheory.RFS
end
end
