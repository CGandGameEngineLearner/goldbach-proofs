import Conjectures.Bsd.ShaFinitenessNumberField.Part030
import Conjectures.Bsd.ShaFinitenessNumberField.Part031
import Conjectures.Bsd.ShaFinitenessNumberField.Part032
import Conjectures.Bsd.ShaFinitenessNumberField.Part033
-- SPDX-License-Identifier: Apache-2.0

-- Focus
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Focus.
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

def focusV (m : Meter (F t.Cut)) (x : D.View → TapeBits → u.Grid u.D) :=
  c.prism.blocks.mix fun v => m.f u.rbase (binV (seedGrid_dvdV u) (D.lens v) (x v))

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_focusV {x : D.View → TapeBits → u.Grid u.D}
    (hx : ∀ v, OrbitV (seedGrid_dvdV u) (x v)) :
    dist (c.prism.blocks.mix (fun v => pixelV m (x v) v)) (c.focusV m x) ≤ seedErrV u := by
  apply le_of_sq_le_sq _ (by have := u.L_pos; unfold seedErrV; positivity)
  rw [dist_comm,focusV]
  simp only [pixelV]
  rw [(c.prism_splitsV hm).dist_mix_f_sq u.rbase (fun v => (hx v).bin_balanced _)
    (fun v => ((hx v).mono (dvd_seedGridV u)).bin_balanced _)
    (fun v => bin_finerV (dvd_seedGridV u) _ _ (x v)),
    t.B8,one_mul,grid_logV,grid_logV,← mul_sub,u.rbase_h]
  exact variance_gapV u

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_image_focusV {x : TapeBits → u.Grid u.D} (hx : OrbitV (seedGrid_dvdV u) x) :
    dist (c.imageV m x) (c.focusV m (fun _ => x)) ≤ seedErrV u :=
  c.dist_focusV hm (fun _ => hx)

variable {M : Type} (l : LayoutV u M) {α : Type}

def twitchV (D : ActDataV u) (l : LayoutV u M) (f : M → u.Γ) (v : D.View) :=
  shiftCenterV D.arena l (roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ f)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_twitchV (f : M → u.Γ) :
    dist (m.act (l.shift f) (c.photoV m l)) (c.focusV m (twitchV D l f)) ≤
      seedErrV u + seedErrV u := by
  let x := shiftCenterV D.arena l f
  have hx : OrbitV (dvd_refl u.D) x := shiftCenter_orbitV ..
  have hy (v) : OrbitV (dvd_refl u.D) (twitchV D l f v) := shiftCenter_orbitV ..
  have ea : m.act (l.shift f) (c.photoV m l) = c.imageV m x :=
    c.act_imageV hm (orbit_centerV l) _
  rw [ea]
  refine (dist_triangle ..).trans (add_le_add ?_
    (c.dist_focusV hm (fun v => (hy v).mono (seedGrid_dvdV u))))
  refine (dist_mixV hm (c.prism_splitsV hm)
    (fun v => (hx.mono (bins_dvdV u)).bin_balanced (D.lens v))
    (fun v => ((hy v).mono (bins_dvdV u)).bin_balanced (D.lens v))
    (fun v => hx.prob_ne_bin (bins_dvdV u) (D.lens v)
      (y := twitchV D l f v) (rounded_distV D.arena l (seedGrid_dvdV u) _ f))).trans ?_
  exact twitch_boundV u

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cadd_focusV (x : D.View → TapeBits → u.Grid u.D) (z : TapeBits → α) :
    cadd (c.focusV m x) (m.f u.rbase z) =
      c.prism.blocks.mix (fun v =>
        cadd (m.f u.rbase (binV (seedGrid_dvdV u) (D.lens v) (x v))) (m.f u.rbase z)) := by
  have h := c.prism_splitsV hm
  rw [Blocks.mix_cadd, (h.fits_f u.rbase z).mix_const]
  · rfl
  · exact fun _ => h.fits_f u.rbase _
  · exact fun _ => h.fits_f u.rbase _

variable (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.Γ)

include hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cadd_twitchV :
    cadd (c.focusV m (fun _ => centerV D.arena l)) (m.f u.rbase (q ∘ l.mark)) =
      cadd (c.focusV m (twitchV D l (a ∘ q))) (m.f u.rbase (q ∘ l.mark)) := by
  rw [c.cadd_focusV hm, c.cadd_focusV hm]
  refine congrArg _ (funext fun v => ?_)
  let shift := roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ (a ∘ q)
  have hx := balanced_bin_jointV D.arena l (seedGrid_dvdV u) (D.lens v) hq
  have hy := balanced_shift_jointV D.arena l (seedGrid_dvdV u) (D.lens v) hq shift
  exact (m.f_prod u.rbase hx).symm.trans ((m.f_congr u.rbase hx hy
    (rounded_joint_iffV D.arena l (seedGrid_dvdV u) _ q a)).trans (m.f_prod u.rbase hy))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma absorbV {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u) :
    let H := cadd Y (m.f u.rbase (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogV u := by
  let Z := m.f u.rbase (q ∘ l.mark)
  let g := l.shift (a ∘ q)
  have e : m.act g Z = Z :=
    (m.act_f_eq u.rbase hq g).trans (congrArg (m.f u.rbase) (funext fun _ => by simp [g]))
  have d (x y) : dist (cadd x Z) (cadd y Z) ≤ dist x y := by
    simpa using dist_cadd_le x Z y Z
  have d₁ := (c.dist_image_focusV hm
    ((center_orbitV D.arena l).mono (seedGrid_dvdV u)))
  have d₂ := c.dist_twitchV hm l (a ∘ q)
  have d₃ : dist (m.act g Y) (m.act g (c.photoV m l)) ≤ 4 * seedErrV u := by
    rw [Meter.act,dist_gateAct,dist_comm]
    exact hy
  show dist (m.act g (cadd Y Z)) (cadd Y Z) ≤ _
  rw [show m.act g (cadd Y Z) = cadd (m.act g Y) (m.act g Z) from gateAct_cadd .., e]
  let F := c.focusV m (fun _ => centerV D.arena l)
  have left : dist (cadd (m.act g Y) Z) (cadd F Z) ≤
      4 * seedErrV u + (seedErrV u + seedErrV u) := by
    dsimp only [F,Z]
    rw [c.cadd_twitchV hm l q hq a]
    exact (d ..).trans ((dist_triangle ..).trans (add_le_add d₃ d₂))
  have right : dist (cadd F Z) (cadd Y Z) ≤ seedErrV u + 4 * seedErrV u :=
    (d ..).trans ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le d₁) hy))
  exact (dist_triangle ..).trans ((add_le_add left right).trans (absorb_boundV u))

end Canvas
end OAI.NumberTheory.RFS.Arch
end
end

-- Schedule
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Arch.Schedule.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
noncomputable section

namespace OAI.NumberTheory.RFS.Photon

open OAI.NumberTheory.RankCircuits

variable {dim d D : ℕ} [NeZero d] [NeZero D] (h : d ∣ D)

private lemma binaryV {α A : Type*} [AddCommGroup A] (P : ℕ → (α → A) → Prop)
    (step : ∀ {n} {f : α → A}, P n f → ∀ (b : α → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t))
    {n : ℕ} {f : α → A} (hf : P n f)
    (k : ℕ) (m : α → ℕ) (hm : ∀ x, m x < 2^k) (t : A) :
    P (n+k) (fun x => f x + m x • t) := by
  induction k generalizing m t with
  | zero =>
    simpa [show ∀ x, m x = 0 by simpa using hm]
  | succ k ih =>
    have hb : ∀ x, |((m x % 2 : ℕ) : ℤ)| ≤ 1 := by intro x; rw [abs_le]; omega
    have p := ih (fun x => m x / 2)
      (fun x => by simpa [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ] using hm x)
      ((2:ℕ) • t)

    rw [show (fun x => f x + m x • t) =
        (fun x => f x + (m x / 2) • (2:ℕ) • t + ((m x % 2 : ℕ) : ℤ) • t) by
      funext x
      rw [natCast_zsmul, add_assoc, ← mul_smul, ← add_smul,
        show m x / 2 * 2 + m x % 2 = m x by omega]]
    exact step p _ hb t

private lemma binary_gridV {k : ℕ} (hD : D ≤ 2^k)
    (P : ℕ → (GridV dim D → GridV dim D) → Prop) (hzero : P 0 0)
    (step : ∀ {n} {f : GridV dim D → GridV dim D}, P n f → ∀ (b : GridV dim D → ℤ), (∀ x, |b x| ≤ 1) →
      ∀ t, P (n+1) (fun x => f x + b x • t)) :
    P (2*dim*k) id := by
  let e := GridV.ofCoord (n := D) (dim := dim)
  let f (s : Finset (Fin (2*dim))) (x : GridV dim D) :=
    e (fun j => if j ∈ s then e.symm x j else 0)
  have good (s) : P (s.card*k) (f s) := by
    induction s using Finset.induction with
    | empty =>
      rw [show f ∅ = 0 by funext; simp [f, ← Pi.zero_def]]
      simpa
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
      have next := binaryV P step ih k (fun x => (e.symm x i).val)
        (fun x => (ZMod.val_lt _).trans_le hD)
        (e (fun j => if j = i then 1 else 0))
      convert next using 1
      funext x
      apply e.symm.injective
      funext j
      by_cases h : j = i
      · subst j
        simp only [f, map_add, map_nsmul, e.symm_apply_apply, Pi.add_apply, Pi.smul_apply]
        simp [hi]
      · simp [f, h]
  simpa [show f Finset.univ = id by funext; simp [f]] using good Finset.univ

def residueV (y : GridV dim D) : GridV dim D := y - GridV.inc h (snapV h y)

lemma residue_addV (y : GridV dim D) (q : GridV dim d) :
    residueV h (y + GridV.inc h q) = residueV h y := by
  simp only [residueV, snap_addV, map_add, add_sub_add_right_eq_sub]

def patternPermV (v : GridV dim D → GridV dim d) : Equiv.Perm (GridV dim D) where
  toFun y := y + GridV.inc h (-(v (residueV h y)))
  invFun y := y + GridV.inc h (v (residueV h y))
  left_inv y := by dsimp only; rw [residue_addV, map_neg, neg_add_cancel_right]
  right_inv y := by dsimp only; rw [residue_addV, map_neg, add_neg_cancel_right]

namespace ScheduleV

variable (r : Reg (GridV dim D)) (f : GridV dim D → GridV dim D) (b : GridV dim D → ℤ)

def pos (w : TapeBits) := GridV.inc h (snapV h (r w)) + f (residueV h (r w))

lemma pos_orbit : OrbitV h (pos h r f) where
  loc := ⟨r.bits, fun _ _ hxy => by rw [pos, pos, r.dep hxy]⟩
  move q := by
    refine ⟨(r.gate (patternPermV h (fun _ => q)))⁻¹, fun w => ?_⟩
    rw [pos, pos, Reg.gate_inv_apply]
    change GridV.inc h (snapV h (r w + GridV.inc h q)) + f (residueV h (r w + GridV.inc h q)) = _
    rw [residue_addV, snap_addV, map_add, add_right_comm]

lemma pos_step (t : GridV dim D) :
    (fun w => pos h r f w + b (residueV h (r w)) • t) =
      pos h r (fun x => f x + b x • t) := by funext; rw [pos, pos, add_assoc]

lemma patternPerm_inv (v : GridV dim D → GridV dim d) (x : GridV dim D) :
    (patternPermV h v)⁻¹ x = x + GridV.inc h (v (residueV h x)) := rfl

def pattern : PatternV dim h h where
  start := pos h r f
  b w := b (residueV h (r w))
  gate q := r.gate (patternPermV h (fun x => b x • q))
  orbit z := by rw [pos_step]; exact pos_orbit ..
  action q w := by
    rw [pos, pos, Reg.gate_inv_apply, patternPerm_inv, residue_addV,
      snap_addV, map_add, add_right_comm, map_zsmul]
  keep q w := by rw [Reg.gate_inv_apply, patternPerm_inv, residue_addV]

end ScheduleV

open ScheduleV in
lemma scheduleV {k : ℕ} (hD : D ≤ 2^k) (r : Reg (GridV dim D))
    (P : ℕ → (TapeBits → GridV dim D) → Prop)
    (start : P 0 (fun w => GridV.inc h (snapV h (r w))))
    (step : ∀ n (p : PatternV dim h h), (∀ q, (p.gate q).On r.bits) →
      (∀ w, |p.b w| ≤ 1) → P n p.start → ∀ t, P (n+1) (p.pos t)) :
    P (2*dim*k) r := by
  rw [show (r : TapeBits → GridV dim D) = pos h r id by funext; simp [pos, residueV]]
  refine binary_gridV hD (fun n f => P n (pos h r f)) ?_ ?_
  · rw [show pos h r 0 = _ from funext (fun _ => add_zero _)]
    exact start
  · intro n f hf b hb t
    rw [← pos_step]
    exact step n (pattern h r f b) (fun q => r.gate_on _) (fun w => hb _) hf t

lemma coarse_orbitV (r : Reg (GridV dim D)) : OrbitV h (fun w => GridV.inc h (snapV h (r w))) := by
  convert ScheduleV.pos_orbit h r 0 using 1
  funext; simp [ScheduleV.pos]

end OAI.NumberTheory.RFS.Photon
end
end
