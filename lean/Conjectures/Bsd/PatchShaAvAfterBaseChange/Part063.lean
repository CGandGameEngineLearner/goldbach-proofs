import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part062
-- SPDX-License-Identifier: Apache-2.0

-- Path
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Path.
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

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits EC Pas Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

variable [t.Register] {f g : D.R}

variable {t}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma Turn.nearVBc (h : t.Turn f) (k : t.Turn g) {u : ParamV}
    (e : Jets.Low D.n (tinyVBc u) (f-g)) {x : F t.Cut} (c : InCap (-C0Bc + -r0Bc) C0Bc x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ≤ 1 / u.P ^ (8*A) := by
  have e' : Jets.Low D.n (Jets.tiny u.rbigBc) (f-g) := by
    rw [Jets.tiny,u.rbig_PBc]
    exact e
  have z := h.near k (u := u.rbigBc) e' c
  rw [u.rbig_PBc] at z
  exact z

end Tape

namespace Arch.PreparedVBc

variable  {u : ParamV} {D : ActDataVBc u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitVBc D.arena}
    {W : WorkshopVBc D s} {M : Type} {l : LayoutVBc u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : PreparedVBc t m J W l N y z) {R R' : D.script.R}

variable (fine : u.P ^ (100*A) ≤ N) {swt : SwitchV D.arena M}

include fine

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma step (h : Eligible D.n l.safe R) (h' : Eligible D.n l.safe R')
    (tx : TriVBc W R) (k : StepVBc W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (7*A) := by
  rcases k with ⟨i,axis,P,Q,a,b,e⟩ | ⟨Q,a,b,c,d,e,f⟩
  · rw [← gap_warp (t.act R'), warp_unwarp]
    refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
    rw [t.B8, Real.sqrt_one, one_mul]
    have s := t.oY a.toPlain
    have q := t.oY b.toPlain
    have j := t.eR (W.testO_eligible J l i (swt.β (some i)) axis)
    have r := t.eR h
    have near := (t.eR h').nearVBc (((s.mul j).mul q).mul r)
      e (p.padOffset_cap.unwarp (t.act R))
    rw [((s.mul j).mul q).warp_mul r, warp_unwarp, (s.mul j).warp_mul q, p.warp_side b,
      s.warp_mul j] at near
    have le := (dist_warp (t.act P) _ _).trans_le
      (p.test_pad i _ (swt.β_bound (some i)) axis)
    rw [p.warp_side a] at le
    exact (dist_triangle ..).trans ((add_le_add near le).trans (by rw [←add_div]; exact u.divPBc (by norm_num [A]) (by norm_num)))
  · exact (p.step_overflow h h' tx a b c d e f).trans (by
      have hp:=u.P_posBc
      rw [I8,←mul_div_assoc]
      exact (div_le_div_of_nonneg_left (by norm_num[Param.r0,Param.C0]) (by positivity) fine).trans
        (u.divPBc (by norm_num[A]) (by norm_num[Param.r0,Param.C0])))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma path (h : CloseVBc W J l swt R R') :
    gap (unwarp (t.act R) p.padOffset) (unwarp (t.act R') p.padOffset) ≤
      1 / u.P ^ (2*A) := by
  obtain ⟨X,rfl,rfl,a,b⟩ := h.via
  let g (i) := unwarp (t.act (X i)) p.padOffset
  have k i (hi : i ≤ 2*u.dim*(u.capBc+1)) : gap (g 0) (g i) ≤ i * (1 / u.P ^ (7*A)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (gap_triangle ..).trans (add_le_add (ih (by omega))
        (p.step fine (a _).1 (a _).1 (a _).2 (b _ (by omega))))
  exact (k _ le_rfl).trans (by
    have hp:=u.P_posBc
    have hd : (u.dim : ℝ) ≤ u.P^A := by
      have lr:1 ≤ Real.log u.RBc :=
        (Real.one_le_rpow u.L0Bc (by norm_num)).trans u.R_boundsBc.1
      have dh:(u.dim:ℝ) ≤ u.h := by
        rw [u.h_eqBc]; exact le_mul_of_one_le_right (by positivity) lr
      have dL : u.h ≤ u.L := by
        rw [show u.L = 100 * u.h by unfold ParamV.L Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.L; ring]
        exact le_mul_of_one_le_left u.h_posBc.le (by norm_num)
      exact ((dh.trans dL).trans u.LPBc).trans (le_self_pow₀ u.P0Bc (by norm_num[A]))
    have hcap:=one_le_pow₀ u.P0Bc (n:=A)
    push_cast
    rw [u.cap_realBc, mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ 2*u.P^A*(u.P^A+u.P^A)*u.P^(2*A) := by gcongr
      _ = 4*u.P^(A+A+2*A) := by rw [pow_add,pow_add];ring
      _ ≤ _ := u.coefPBc (by norm_num[A]) (by norm_num))

end Arch.PreparedVBc
end OAI.NumberTheory.RFS
end
end

-- Endgame
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Endgame.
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

namespace OAI.NumberTheory.RFS.Arch.SeedVBc

open OAI.NumberTheory.RankCircuits EC Pas Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets

variable  {u : ParamV} {D : ActDataVBc u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKitVBc D.arena}
    {W : WorkshopVBc D s} {M : Type} {l : LayoutVBc u M} {y : F t.Cut}

variable (p : SeedVBc t m J W l y)

include p

omit [t.Valid] in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma warp_pool {P : D.script.R} (h : Plain D.n W.pool P) : warp (t.act P) y = y :=
  warp_eq fun r => ((p.fresh_Y r).sub hpFst) h.rat h.pure h.onPort

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma endpoint (hm : t.Calibrated m) {swt : SwitchV D.arena M}
    {σ w} {X : D.script.R} (h : EndpointVBc W J l swt σ w X)
    {G} (hG : G = permVBc D l σ * l.shift (fun m => -(∑ i, swt.β i m • w i))) :
    dist (unwarp (t.act X) (clip y (-C0Bc) C0Bc)) (warp (t.act (Op.gate G)) (clip y (-C0Bc) C0Bc))
      ≤ fogVBc u + 1 / u.P ^ (8*A) := by
  let T := W.testF J l (swt.β none) (w none)
  let g := l.shift (fun m => swt.β none m • w none)
  have tg := t.kY g⁻¹
  have tt : t.Turn T := t.eR (W.testF_eligible ..)
  obtain ⟨P,Q,a,b,e⟩ := h.approx
  have gi : l.shift (fun m => -(swt.β none m • w none)) = g⁻¹ :=
    l.shift_neg (fun m => swt.β none m • w none)
  rw [gi, mul_assoc X, ← Op.gate_mul, ← hG] at e
  have tp := t.oY a
  have tq := t.oY b
  have tx := t.eR h.eligible
  have tk := tp.mul (tg.mul tt)
  rw [← dist_warp (t.act X), warp_unwarp, ← tx.warp_mul (t.kY G)]
  have c : InCap (-C0Bc + -r0Bc) C0Bc (clip y (-C0Bc) C0Bc) :=
    (inCap_clip y (by norm_num[C0Bc] : -C0Bc ≤ C0Bc)).mono (by norm_num[C0Bc,r0Bc]) le_rfl
  refine (dist_triangle ..).trans (add_le_add ?_ ((dist_comm ..).trans_le
    ((tx.mul (t.kY G)).nearVBc (tk.mul tq) e c)))
  rw [warp_clip, dist_comm]
  refine (dist_clip_le ..).trans ?_
  rw [tk.warp_mul tq, p.warp_pool b, tp.warp_mul (tg.mul tt)]
  have le : dist (warp (t.act T) y) (warp (t.act (Op.gate g)) y) ≤ fogVBc u := by
    rw [← hm.act]
    exact p.testF _ (swt.β_bound none) _
  rw [← dist_warp (t.act (Op.gate g⁻¹)), ← tg.warp_mul (t.kY g),
    ← tg.warp_mul tt, ← Op.gate_mul, inv_mul_cancel, Op.gate_one, t.act_one, warp_one,
    ← dist_warp (t.act P), p.warp_pool a] at le
  exact le

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2300000 in
lemma endpoint_dummy (hm : t.Calibrated m) (f) :
    unwarp (t.act (Op.gate l.dummyGate)) (clip y (-C0Bc) C0Bc) =
    warp (t.act (Op.gate (l.shift f * l.dummyGate))) (clip y (-C0Bc) C0Bc) := by
  apply (isometry_warp (t.act (Op.gate l.dummyGate))).injective
  have e : l.dummyGate * (l.shift f * l.dummyGate) = l.spare.shift f := by
    rw [l.shift_dummyGate]
    nth_rw 1 [← l.inv_dummyGate]
    exact inv_mul_cancel_left ..
  rw [warp_unwarp, ← (t.kY _).warp_mul (t.kY _),
    ← Op.gate_mul, e, warp_clip]
  have h : warp (t.act (Op.gate (l.spare.shift f))) y = y :=
    warp_eq fun r => (p.recipe_Y r).zDj hm (l.spare.shift_on f)
      (Finset.disjoint_coe.mpr l.spare_disjoint_y.symm)
  rw [h]

end OAI.NumberTheory.RFS.Arch.SeedVBc
end
end
