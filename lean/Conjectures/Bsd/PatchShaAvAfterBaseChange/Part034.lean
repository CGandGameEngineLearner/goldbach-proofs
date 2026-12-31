import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part030
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part031
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part032
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part033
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

variable {u : ParamV} {D : ActDataVBc u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsVBc u) (widthVBc u s)) (J : ArchKitVBc D.arena)

namespace Canvas

def focusVBc (m : Meter (F t.Cut)) (x : D.View → TapeBits → u.GridBc u.D) :=
  c.prism.blocks.mix fun v => m.f u.rbaseBc (binVBc (seedGrid_dvdVBc u) (D.lens v) (x v))

include hm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_focusVBc {x : D.View → TapeBits → u.GridBc u.D}
    (hx : ∀ v, OrbitVBc (seedGrid_dvdVBc u) (x v)) :
    dist (c.prism.blocks.mix (fun v => pixelVBc m (x v) v)) (c.focusVBc m x) ≤ seedErrVBc u := by
  apply le_of_sq_le_sq _ (by have := u.L_posBc; unfold seedErrVBc; positivity)
  rw [dist_comm,focusVBc]
  simp only [pixelVBc]
  rw [(c.prism_splitsVBc hm).dist_mix_f_sq u.rbaseBc (fun v => (hx v).bin_balanced _)
    (fun v => ((hx v).mono (dvd_seedGridVBc u)).bin_balanced _)
    (fun v => bin_finerVBc (dvd_seedGridVBc u) _ _ (x v)),
    t.B8,one_mul,grid_logVBc,grid_logVBc,← mul_sub,u.rbase_hBc]
  exact variance_gapVBc u

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_image_focusVBc {x : TapeBits → u.GridBc u.D} (hx : OrbitVBc (seedGrid_dvdVBc u) x) :
    dist (c.imageVBc m x) (c.focusVBc m (fun _ => x)) ≤ seedErrVBc u :=
  c.dist_focusVBc hm (fun _ => hx)

variable {M : Type} (l : LayoutVBc u M) {α : Type}

def twitchVBc (D : ActDataVBc u) (l : LayoutVBc u M) (f : M → u.ΓBc) (v : D.View) :=
  shiftCenterVBc D.arena l (roundedVBc D.arena (seedGrid_dvdVBc u) (D.lens v) ∘ f)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma dist_twitchVBc (f : M → u.ΓBc) :
    dist (m.act (l.shift f) (c.photoVBc m l)) (c.focusVBc m (twitchVBc D l f)) ≤
      seedErrVBc u + seedErrVBc u := by
  let x := shiftCenterVBc D.arena l f
  have hx : OrbitVBc (dvd_refl u.D) x := shiftCenter_orbitVBc ..
  have hy (v) : OrbitVBc (dvd_refl u.D) (twitchVBc D l f v) := shiftCenter_orbitVBc ..
  have ea : m.act (l.shift f) (c.photoVBc m l) = c.imageVBc m x :=
    c.act_imageVBc hm (orbit_centerVBc l) _
  rw [ea]
  refine (dist_triangle ..).trans (add_le_add ?_
    (c.dist_focusVBc hm (fun v => (hy v).mono (seedGrid_dvdVBc u))))
  refine (dist_mixVBc hm (c.prism_splitsVBc hm)
    (fun v => (hx.mono (bins_dvdVBc u)).bin_balanced (D.lens v))
    (fun v => ((hy v).mono (bins_dvdVBc u)).bin_balanced (D.lens v))
    (fun v => hx.prob_ne_bin (bins_dvdVBc u) (D.lens v)
      (y := twitchVBc D l f v) (rounded_distVBc D.arena l (seedGrid_dvdVBc u) _ f))).trans ?_
  exact twitch_boundVBc u

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cadd_focusVBc (x : D.View → TapeBits → u.GridBc u.D) (z : TapeBits → α) :
    cadd (c.focusVBc m x) (m.f u.rbaseBc z) =
      c.prism.blocks.mix (fun v =>
        cadd (m.f u.rbaseBc (binVBc (seedGrid_dvdVBc u) (D.lens v) (x v))) (m.f u.rbaseBc z)) := by
  have h := c.prism_splitsVBc hm
  rw [Blocks.mix_cadd, (h.fits_f u.rbaseBc z).mix_const]
  · rfl
  · exact fun _ => h.fits_f u.rbaseBc _
  · exact fun _ => h.fits_f u.rbaseBc _

variable (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.ΓBc)

include hq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma cadd_twitchVBc :
    cadd (c.focusVBc m (fun _ => centerVBc D.arena l)) (m.f u.rbaseBc (q ∘ l.mark)) =
      cadd (c.focusVBc m (twitchVBc D l (a ∘ q))) (m.f u.rbaseBc (q ∘ l.mark)) := by
  rw [c.cadd_focusVBc hm, c.cadd_focusVBc hm]
  refine congrArg _ (funext fun v => ?_)
  let shift := roundedVBc D.arena (seedGrid_dvdVBc u) (D.lens v) ∘ (a ∘ q)
  have hx := balanced_bin_jointVBc D.arena l (seedGrid_dvdVBc u) (D.lens v) hq
  have hy := balanced_shift_jointVBc D.arena l (seedGrid_dvdVBc u) (D.lens v) hq shift
  exact (m.f_prod u.rbaseBc hx).symm.trans ((m.f_congr u.rbaseBc hx hy
    (rounded_joint_iffVBc D.arena l (seedGrid_dvdVBc u) _ q a)).trans (m.f_prod u.rbaseBc hy))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3300000 in
lemma absorbVBc {Y} (hy : dist (c.photoVBc m l) Y ≤ 4 * seedErrVBc u) :
    let H := cadd Y (m.f u.rbaseBc (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogVBc u := by
  let Z := m.f u.rbaseBc (q ∘ l.mark)
  let g := l.shift (a ∘ q)
  have e : m.act g Z = Z :=
    (m.act_f_eq u.rbaseBc hq g).trans (congrArg (m.f u.rbaseBc) (funext fun _ => by simp [g]))
  have d (x y) : dist (cadd x Z) (cadd y Z) ≤ dist x y := by
    simpa using dist_cadd_le x Z y Z
  have d₁ := (c.dist_image_focusVBc hm
    ((center_orbitVBc D.arena l).mono (seedGrid_dvdVBc u)))
  have d₂ := c.dist_twitchVBc hm l (a ∘ q)
  have d₃ : dist (m.act g Y) (m.act g (c.photoVBc m l)) ≤ 4 * seedErrVBc u := by
    rw [Meter.act,dist_gateAct,dist_comm]
    exact hy
  show dist (m.act g (cadd Y Z)) (cadd Y Z) ≤ _
  rw [show m.act g (cadd Y Z) = cadd (m.act g Y) (m.act g Z) from gateAct_cadd .., e]
  let F := c.focusVBc m (fun _ => centerVBc D.arena l)
  have left : dist (cadd (m.act g Y) Z) (cadd F Z) ≤
      4 * seedErrVBc u + (seedErrVBc u + seedErrVBc u) := by
    dsimp only [F,Z]
    rw [c.cadd_twitchVBc hm l q hq a]
    exact (d ..).trans ((dist_triangle ..).trans (add_le_add d₃ d₂))
  have right : dist (cadd F Z) (cadd Y Z) ≤ seedErrVBc u + 4 * seedErrVBc u :=
    (d ..).trans ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le d₁) hy))
  exact (dist_triangle ..).trans ((add_le_add left right).trans (absorb_boundVBc u))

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

def residueVBc (y : GridV dim D) : GridV dim D := y - GridV.inc h (snapVBc h y)

lemma residue_addVBc (y : GridV dim D) (q : GridV dim d) :
    residueVBc h (y + GridV.inc h q) = residueVBc h y := by
  simp only [residueVBc, snap_addVBc, map_add, add_sub_add_right_eq_sub]

def patternPermVBc (v : GridV dim D → GridV dim d) : Equiv.Perm (GridV dim D) where
  toFun y := y + GridV.inc h (-(v (residueVBc h y)))
  invFun y := y + GridV.inc h (v (residueVBc h y))
  left_inv y := by dsimp only; rw [residue_addVBc, map_neg, neg_add_cancel_right]
  right_inv y := by dsimp only; rw [residue_addVBc, map_neg, add_neg_cancel_right]

namespace ScheduleV

variable (r : Reg (GridV dim D)) (f : GridV dim D → GridV dim D) (b : GridV dim D → ℤ)

def posBc (w : TapeBits) := GridV.inc h (snapVBc h (r w)) + f (residueVBc h (r w))

lemma pos_orbitBc : OrbitVBc h (posBc h r f) where
  loc := ⟨r.bits, fun _ _ hxy => by rw [posBc, posBc, r.dep hxy]⟩
  move q := by
    refine ⟨(r.gate (patternPermVBc h (fun _ => q)))⁻¹, fun w => ?_⟩
    rw [posBc, posBc, Reg.gate_inv_apply]
    change GridV.inc h (snapVBc h (r w + GridV.inc h q)) + f (residueVBc h (r w + GridV.inc h q)) = _
    rw [residue_addVBc, snap_addVBc, map_add, add_right_comm]

lemma pos_stepBc (t : GridV dim D) :
    (fun w => posBc h r f w + b (residueVBc h (r w)) • t) =
      posBc h r (fun x => f x + b x • t) := by funext; rw [posBc, posBc, add_assoc]

lemma patternPerm_invBc (v : GridV dim D → GridV dim d) (x : GridV dim D) :
    (patternPermVBc h v)⁻¹ x = x + GridV.inc h (v (residueVBc h x)) := rfl

def patternBc : PatternVBc dim h h where
  start := posBc h r f
  b w := b (residueVBc h (r w))
  gate q := r.gate (patternPermVBc h (fun x => b x • q))
  orbit z := by rw [pos_stepBc]; exact pos_orbitBc ..
  action q w := by
    rw [posBc, posBc, Reg.gate_inv_apply, patternPerm_invBc, residue_addVBc,
      snap_addVBc, map_add, add_right_comm, map_zsmul]
  keep q w := by rw [Reg.gate_inv_apply, patternPerm_invBc, residue_addVBc]

end ScheduleV

open ScheduleV in
lemma scheduleVBc {k : ℕ} (hD : D ≤ 2^k) (r : Reg (GridV dim D))
    (P : ℕ → (TapeBits → GridV dim D) → Prop)
    (start : P 0 (fun w => GridV.inc h (snapVBc h (r w))))
    (step : ∀ n (p : PatternVBc dim h h), (∀ q, (p.gate q).On r.bits) →
      (∀ w, |p.b w| ≤ 1) → P n p.start → ∀ t, P (n+1) (p.pos t)) :
    P (2*dim*k) r := by
  rw [show (r : TapeBits → GridV dim D) = posBc h r id by funext; simp [posBc, residueVBc]]
  refine binary_gridV hD (fun n f => P n (posBc h r f)) ?_ ?_
  · rw [show posBc h r 0 = _ from funext (fun _ => add_zero _)]
    exact start
  · intro n f hf b hb t
    rw [← pos_stepBc]
    exact step n (patternBc h r f b) (fun q => r.gate_on _) (fun w => hb _) hf t

lemma coarse_orbitVBc (r : Reg (GridV dim D)) : OrbitVBc h (fun w => GridV.inc h (snapVBc h (r w))) := by
  convert ScheduleV.pos_orbitBc h r 0 using 1
  funext; simp [ScheduleV.posBc]

end OAI.NumberTheory.RFS.Photon
end
end
