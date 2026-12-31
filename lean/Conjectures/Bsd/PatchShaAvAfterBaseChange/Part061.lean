import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part060
-- SPDX-License-Identifier: Apache-2.0

-- Display
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Display.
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

open OAI.NumberTheory.RankCircuits EC Jets Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR


variable {u : ParamV} {d : ActDataVBc u} (c : SceneVBc d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma exposes_raw (x : c.S.State) :
    c.S.Exposes c.slot (c.S.rawFlag x) (c.showFlag x) := by
  refine FinSum.exposes_of (fun t => ?_) (fun t => ?_)
  · rw [c.S.cut_rawFlag]; exact c.S.good _
  · rw [c.S.cut_rawFlag]; exact c.cut_show ..

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma exposes_f {α : Type} (r : TapeBits → α) :
    c.S.Exposes c.slot (c.S.raw.f u.rbaseBc r) (c.showFlag (c.S.meter.f u.rbaseBc r)) := by
  have e : c.S.raw.f u.rbaseBc r = c.S.rawFlag (c.S.meter.f u.rbaseBc r) := by
    rw [Meter.f, c.S.read_raw]
    exact (c.S.states.embed.toPush.push_dil _ _).symm
  rw [e]; exact c.exposes_raw _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma transported_route {x : d.script.Br → F c.S.tape.Cut} {X : c.Flag}
    (h : c.S.Transport c.slot x X) (g : d.script.Br → Gate) :
    c.S.Transport c.slot (fun σ => warp (c.S.tape.act (Op.gate (g σ))) (x σ))
      (c.P.route g X) :=
  h.warped (d.script.rat_gates g) (fun _ => c.S.tape.act_gate_bijective _)
    (c.P.gates_bijective g)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma slot_sum_le {f : d.script.Br → ℝ} {C : ℝ} (h : ∀ σ, f σ ≤ C) :
    c.slot.val.width / d.script.g * ∑ σ, f σ ≤ scale c.q * 0.1 * C := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => h σ))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d.script.card_br,
    ← mul_assoc, div_mul_cancel₀ _ d.script.g_pos.ne']
  change (actSlot c.q).width * _ ≤ _
  rw [actSlot_width]

variable {c} {w : WorkshopVBc d (scale c.q)} {J : ArchKitVBc d.arena}
variable {y : F c.S.tape.Cut} {Y : c.Flag}
variable (p : Arch.SeedVBc c.S.tape c.S.raw J w c.l y) (h : c.S.Exposes c.slot y Y)
include p h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma pair_dummy  (T : c.Tensor) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip y (-C0Bc) C0Bc) (c.S.raw.f u.rbaseBc c.l.dummy) = 0 := by
  apply (mul_eq_zero.mp (show c.slot.val.width * _ = 0 from ?_)).resolve_left
    c.slot.val.width_pos.ne'
  rw [← (h.clip ..).pairwise (c.exposes_f _)]
  refine Uncolored.flag (I := c.l.y.bits) (fun t => ?_)
    (.ch (c.S.meter.ch_f _ c.l.dummy.balanced c.l.dummy.dep))
  rw [cut_clip]
  split_ifs
  · exact .top
  · rw [h.shows]
    exact uncolored_recipe T c.l.dummy_disjoint_y.symm (p.recipe_Y t)
  · exact .bot

open Classical in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
private lemma pair_perm  (T : c.Tensor) (σ : d.script.Br) :
    (if σ ∈ d.arena.active then (1 : ℝ) else 0) ≤
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (warp (c.S.tape.act (Op.gate (permVBc d c.l σ))) (clip y (-C0Bc) C0Bc))
        (c.S.raw.f u.rbaseBc c.l.y) := by
  have eq (r : Reg u.ΓBc) (hk : ∀ x z, r x = r z ↔
      c.l.y (permVBc d c.l σ x) = c.l.y (permVBc d c.l σ z)) :
      warp (c.S.tape.act (Op.gate (permVBc d c.l σ))) (c.S.raw.f u.rbaseBc r) =
      c.S.raw.f u.rbaseBc c.l.y := by
    rw [← (c.S.calibrated T.tensor).act]
    exact c.S.raw.act_f _ _ r.balanced c.l.y.balanced hk
  split
  · rename_i ha
    rw [← eq c.l.y (by simp [permVBc, ha]), pair_warp]
    exact p.correlation
  · rename_i ha
    rw [← eq c.l.dummy (by simp [permVBc, ha]), pair_warp, pair_dummy p h T]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma correlation  (T : c.Tensor) :
    (actSlot c.q).width / u.Y ≤
      Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (c.P.route (permVBc d c.l) (clip Y (-C0Bc) C0Bc)) (c.showFlag (c.S.meter.f u.rbaseBc c.l.y)) := by
  classical
  rw [(c.transported_route (h.clip ..) _).pair_eq (c.exposes_f _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun σ _ => pair_perm p h T σ))
    (div_nonneg c.slot.val.width_pos.le d.script.g_pos.le))
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have n : (Nat.card d.script.Br : ℝ) ≤ u.Y * (d.arena.active.card : ℝ) := d.arena.active_many
  rw [Nat.card_eq_fintype_card, d.script.card_br] at n
  change c.slot.val.width / _ ≤ _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by exact_mod_cast u.Y_posBc) d.script.g_pos, mul_assoc,
    mul_comm _ (u.Y : ℝ)]
  exact mul_le_mul_of_nonneg_left n c.slot.val.width_pos.le

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma pulse  (T : c.Tensor) : c.Pulse Y where
  size_sq := by
    rw [← pair_self, h.pairwise h, pair_self]
    change (actSlot c.q).width * _ ≤ _
    rw [actSlot_width]
    have := size_nonneg y
    have := p.size_Y
    have sq:=scale_pos c.q
    have hh:size y ^ 2 ≤ 4 := by nlinarith only [size_nonneg y,p.size_Y]
    linarith only [mul_le_mul_of_nonneg_left hh sq.le,sq]
  fixed g hg := by
    have e (σ) : warp (c.S.tape.act (Op.gate (g σ))) y = y :=
      warp_eq fun t => (p.recipe_Y t).zDj (c.S.calibrated T.tensor)
        (hg σ) (Finset.disjoint_coe.mpr c.l.disj)
    have hh := c.transported_route h g
    simp only [e] at hh
    exact hh.unique h
  ortho hx := by
    refine Uncolored.flag (I := c.l.y.bits) (fun t => ?_) (.ch hx)
    rw [h.shows]
    exact uncolored_recipe T c.l.disj (p.recipe_Y t)
  absorb v a := by
    have k := h.cadd (c.exposes_f (c.tag v ∘ c.l.mark))
    let g (σ) := c.l.shift (a σ ∘ c.tag v)
    refine ((c.transported_route k g).dist_sq_eq k).trans_le ?_
    refine (c.slot_sum_le (C := (Arch.fogVBc u)^2) (fun σ => ?_)).trans (by
      have sq:=scale_pos c.q
      have hl:=u.L_posBc
      rw [Arch.fogVBc,div_pow,one_pow,pow_two (u.L^(1/10:ℝ)), ← Real.rpow_add hl,
        show (1/10:ℝ)+1/10=0.2 by norm_num]
      field_simp
      norm_num)
    rw [← (c.S.calibrated T.tensor).act]
    exact pow_le_pow_left₀ dist_nonneg
      (p.absorb (c.tag v) (c.balanced v) (a σ)) _

end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end

-- Ledge
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Ledge.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P104 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Jets

open OAI.NumberTheory.RankCircuits NSA EC Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR

section
variable (N : ℕ)

variable [NeZero N] {j k : ℕ}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma grade_approxV (i : Fin j) (p : Fin k) :
    let a := Param.C0 - Param.r0 * (↑(j - i.val + p.val : ℕ) / k)
    let b := tilt N (bucketStd N k p)
    a ≤ ledge N (mB N k i) + b ∧
      ledge N (mB N k i) + b ≤ max (-Param.C0 + b) (a + I8 N) := by
  have hb := bucketStd_tilt_bounds N p
  rw [mul_div_assoc] at hb
  dsimp only
  rw [Nat.cast_add, mB, add_div]
  split
  · rename_i h
    rw [ledge, ← max_add_add_right]
    have hi := bucketStd_tilt_bounds N (⟨_, h⟩ : Fin k)
    dsimp at hi
    rw [mul_div_assoc] at hi
    refine ⟨le_max_of_le_right ?_, max_le_max_left _ ?_⟩
    · linarith
    · unfold I8; linarith
  · rename_i h
    have hi : Param.r0 ≤ Param.r0 * (↑(j - i.val : ℕ) / k) :=
      le_mul_of_one_le_right (by norm_num [Param.r0,Param.C0])
        ((one_le_div (by exact_mod_cast Fin.pos p : 0 < (k : ℝ))).mpr (by
          exact_mod_cast le_of_not_gt h))
    rw [ledge]
    exact ⟨by linarith only [hb.1, hi, show 2*Param.C0 ≤ Param.r0 from by norm_num [Param.r0,Param.C0]], le_max_left ..⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma total_boundV (i i' : Fin j) (p p' : Fin k) (hp : p'.val ≤ p.val)
    (h : i.val + p'.val ≤ i'.val + p.val) :
    ledge N (mB N k i) + tilt N (bucketStd N k p) ≤
      ledge N (mB N k i') + tilt N (bucketStd N k p') + I8 N := by
  refine (grade_approxV N i p).2.trans (max_le ?_ (add_le_add_left ?_ _))
  · exact (add_le_add (HU N _).1
      (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (le_add_of_nonneg_right (Mo N))
  · refine le_trans ?_ (grade_approxV N i' p').1
    have : 0 ≤ Param.r0 := by norm_num [Param.r0,Param.C0]
    gcongr Param.C0 - Param.r0 * (?_ / _)
    exact_mod_cast show j - i'.val + p'.val ≤ j - i.val + p.val by omega

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma overflow_boundV (i' : Fin j) (p p' : Fin k)
    (h : j + p'.val ≤ i'.val + p.val) :
    tilt N (bucketStd N k p) + Param.C0 ≤
      ledge N (mB N k i') + tilt N (bucketStd N k p') + I8 N := by
  have e := (bucketStd_tilt_bounds N p).2
  rw [mul_div_assoc] at e
  refine le_trans ?_ (add_le_add_left (grade_approxV N i' p').1 _)
  have : 0 ≤ Param.r0 := by norm_num [Param.r0,Param.C0]
  have : Param.r0 * (↑(j - i'.val + p'.val : ℕ) / k) ≤ Param.r0 * (p.val / k) := by gcongr; omega
  unfold I8; linarith [show 0 ≤ Param.r0 / (N : ℝ) by positivity]

section

variable  {D : Script} {S : Square D}
    (t : Tape S) [t.Register] {α β : Type} [Fintype α] [Fintype β]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma offset_eqV {b : Arr (D.S) (fixed α)} {c : Arr (D.S) (fixed β)}
    {s : α → ℝ} {r : β → ℝ} (h : ∀ x : D.S, (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.S) b) x) c) ?_; exact (fun ρ => s (ρ.1.1.2 ρ.1.2) = r (ρ.2 ρ.1.2)))) :
    t.offset b s = t.offset c r := by
  refine dist_le_zero.mp (t.Ic le_rfl ?_)
  (revert h; refine (askSt (adB1 (adB1 (adB1 start D.S) b) c) _).use ?_; rintro ⟨⟨⟨_,I⟩,b⟩,c⟩ h)
  intro x
  rw [h, sub_self, abs_zero]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma offset_addV (b : Arr (D.S) (fixed α)) (s r : α → ℝ) :
    cadd (t.offset b s) (t.offset b r) = t.offset b (fun i => s i + r i) := by
  let B := t.blocks b
  refine ((B.fits_flag s).cadd (B.fits_flag r)).ext_restr (B.fits_flag _) (fun i => ?_)
  erw [(B.fits_flag s).restr_cadd (B.fits_flag r), B.restr_flag, B.restr_flag, B.restr_flag]
  rw [cadd_anchor, anchor, shift_shift]; rfl

end

end

open Pas

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ}

namespace WorkshopVBc

variable  (W : WorkshopVBc D s)
    {S : Square D.script} (t : Tape S) [t.Register] (N : ℕ) [NeZero N]

def bins : Arr (D.S) (fixed (Option (Fin N))) :=
  icomp (qNh N _ (u.kBc D.n s)) (hpGet W.fl)

def shelf : F t.Cut := t.offset (W.bins N) (ledge N)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma shelf_cap : InCap (-Param.C0) Param.C0 (W.shelf t N) :=
  (t.blocks (W.bins N)).mix_cap fun i =>
    ⟨anchor_mono (HU N i).1, anchor_mono (HU N i).2⟩

def rail := cadd (W.shelf t N) (W.offset t N)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma rail_eq : W.rail t N =
    t.offset (zck (W.bins N) (W.label N)) (fun i => ledge N i.1 + tilt N i.2) := by
  rw [rail, shelf, offset, ← offset_addV t (zck (W.bins N) (W.label N))
     (fun i => ledge N i.1) (fun i => tilt N i.2)]
  congr 1 <;> apply offset_eqV
  all_goals
    generalize W.bins N = b
    generalize W.label N = c
    (refine (askSt (adB1 (adB1 (adB1 start D.S) b) c) _).use ?_; rintro ⟨⟨⟨_,I⟩,b⟩,c⟩)
    intro; trivial

variable {W} {f : D.script.R}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma send_rail (hf : f.Rat D.n) (ht : TriVBc W f) (hh : TotalVBc W f) (a : ℝ) :
    (t.act f).map (cut (W.rail t N) a) ≤ cut (W.rail t N) (a - I8 N) := by
  rw [rail_eq]
  unfold Tape.offset
  rw [Blocks.cut_flag, Blocks.cut_flag]
  refine t.specAction.map_blocks_mask hf fun x y g he => ?_
  have h := hh x y g he
  have k := ht x y g he
  unfold bins label
  generalize W.fl = p at h ⊢
  generalize W.probe = q at h k ⊢
  revert h k
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) y) q) x) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨_,n⟩,I⟩,p⟩,y⟩,q⟩,x⟩)
  intro h k hy
  exact sub_le_iff_le_add.mpr (le_trans hy (total_boundV N _ _ _ _ k h))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma send_overflow (hf : f.Rat D.n) (hh : OverflowVBc W f) (a : ℝ) :
    (t.act f).map (cut (shift (W.offset t N) Param.C0) a) ≤ cut (W.rail t N) (a - I8 N) := by
  rw [rail_eq, cut_shift]
  unfold offset Tape.offset
  rw [Blocks.cut_flag, Blocks.cut_flag]
  refine t.specAction.map_blocks_mask hf fun x y g he => ?_
  have h := hh x y g he
  unfold bins label
  generalize W.fl = p at h ⊢
  generalize W.probe = q at h ⊢
  revert h
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) q) x) p) y) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨_,n⟩,I⟩,q⟩,x⟩,p⟩,y⟩)
  intro h hy
  exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hy).trans (overflow_boundV N _ _ _ h))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma stable_shelf (hf : f.Rat D.n)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) (a : ℝ) :
    t.Stable f (cut (W.shelf t N) a) := by
  refine t.specAction.stable_flag hf (fun x y g he => ?_) a
  have h := hd x y g he
  unfold bins
  generalize W.fl = p at h ⊢
  (revert h; refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) x) y) _).use ?_; rintro ⟨⟨⟨⟨⟨_,n⟩,I⟩,p⟩,x⟩,y⟩ h)
  change p.get x = p.get y at h
  simp [h]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma warp_rail (hf : f.Rat D.n) (ht : TriVBc W f)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) :
    warp (t.act f) (W.rail t N) = W.rail t N := by
  rw [rail, warp_cadd, ht.offset hf, warp_eq (stable_shelf t N hf hd)]

end WorkshopVBc
end OAI.NumberTheory.RFS.Jets
end
end

-- LedgeSize
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.LedgeSize.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

/- Portions are also adapted from CGandGameEngineLearner/goldbach-proofs,
HilbertRationalRankAlgorithm.P104 (Apache 2.0), with credit to openai/math,
the goldbach-proofs contributors and cadamcat/tate-shafarevich-finiteness-lean4. -/
noncomputable section

namespace OAI.NumberTheory.RFS.Jets.WorkshopVBc

open OAI.NumberTheory.RankCircuits EC NSA Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Conjectures.Bsd.SeedC03.HeckeWeil.AR Op

variable {u : ParamV} {D : ActDataVBc u} {s : ℝ} (W : WorkshopVBc D s)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma count_tail (j k N : ℕ) [NeZero N] :
    Nat.card {i : Fin j // mB N k i ≠ none} ≤ k := by
  have h (i : {i : Fin j // mB N k i ≠ none}) : j - i.val.val < k := by
    by_contra e
    exact i.property (by rw [mB, dite_eq_right e])
  refine le_trans (Nat.card_le_card_of_injective (fun i => (⟨_,h i⟩ : Fin k))
    (fun i i' e => Subtype.ext (Fin.ext ?_))) (Nat.card_fin k).le
  have : j - i.val.val = j - i'.val.val := Fin.mk.inj e
  omega

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
private lemma tail_rank (N : ℕ) [NeZero N] :
    (blocks (W.bins N) {i | i ≠ none} : D.script.R).rank ≤ 2 / u.L ^ 3 := by
  rw [bins, ← inflate_blocks, rank_inflate]
  refine ((rank_hasSt _).le (M3 _)).mpr (.of_le ?_)
  have hj := (u.j_sizedBc D.large W.pos none).lower
  have hk := (u.k_sizedBc D.large W.pos).upper
  unfold blocks
  rw [rawRank_mask]
  (revert hj hk; refine (askSt (adB1 start D.n) _).use ?_; rintro ⟨_,capture⟩ hj hk)

  rw [Nat.card_fin]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_tail _ _ N)) (by positivity)).trans ?_
  rw [ParamV.jScaleBc] at hj ⊢
  have hl := u.L_posBc
  have hs := W.pos
  push_cast at hk
  have hx : (0 : ℝ) < upDy ((capture:ℝ) * (s*u.L^5)) := by
    obtain ⟨i,hi⟩ : ∃ i : ℕ, upDy ((capture:ℝ) * (s*u.L^5)) = 2^i := (upDySpec _).2.1
    rw [hi]
    positivity
  rw [div_le_div_iff₀ hx (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_pos hl 3).le,hj]

variable  {S : Square D.script} (t : Tape S) [t.Register]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2300000 in
lemma dist_shelf (N : ℕ) [NeZero N] :
    dist (W.shelf t N) (anchor (-Param.C0)) ≤ 1 / u.L := by
  classical
  let b := t.blocks (W.bins N)
  let I := {i : Option (Fin N) | i ≠ none}
  have tail : len (b.mask I) ≤ 2 / u.L ^ 3 := by
    unfold b
    rw [t.blocks_mask, t.len_act_range (rat_blocks ..) (pure_blocks ..)]
    exact W.tail_rank N
  apply le_of_sq_le_sq _ (by have := u.L_posBc; positivity)
  change dist (b.flag _) _ ^ 2 ≤ _
  rw [(b.fits_flag _).dist_sq (b.fits_anchor _)]
  refine le_trans (b := len (b.mask I) * (2 * Param.C0)^2) ?_ (by have hl := u.L_posBc; refine (mul_le_mul_of_nonneg_right tail (sq_nonneg _)).trans ?_; field_simp; norm_num [Param.C0]; linarith only [u.ubLBc])
  rw [b.len_mask, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [b.restr_flag, restr_anchor, dist_anchor, mul_pow, Real.sq_sqrt rate_nonneg,
    rate_F, total_Iic]
  have he := HU N i
  split
  · refine mul_le_mul_of_nonneg_left ?_ (len_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith)) _
  · rename_i hi
    rw [not_not.mp hi, ledge]
    simp

end OAI.NumberTheory.RFS.Jets.WorkshopVBc
end
end
