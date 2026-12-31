import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part088
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part081
-- SPDX-License-Identifier: Apache-2.0

-- AssemblySchedule
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Schedule.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open NFCertBc

open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable  {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeVBc
variable (c : CodeVBc u k) (s : Site w B) (l : LayoutVBc u (WordVBc u n k))

def endpoint (j : Fin (n+1)) : s.X :=
  dil (normerVBc u) (s.meter.read (c.tRead l j))

def moving (j : Fin n) (i : Fin (k+1)) : s.X :=
  dil (normerVBc u) (s.meter.read (c.midRead l j i))

def base (j : Fin (n+1)) : s.X :=
  dil (normerVBc u) (s.meter.read (c.r l j))

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma endpoint_add (j) :
    c.endpoint s l j = cadd (c.base s l j) (signalVBc s l) := by
  unfold endpoint base signalVBc
  rw [← dil_cadd]
  exact congrArg _ (s.meter.read_prod (c.balanced_t l j))

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma moving_tail (j i) :
    dist (c.moving s l j i) (trim (c.base s l j.castSucc) (c.moving s l j i)) ≤ tailVBc u := by
  have joint : s.meter.read (c.midRead l j i) =
      cadd (s.meter.read (c.r l j.castSucc)) (s.meter.read (c.minus l j i)) :=
    s.meter.read_prod (c.balanced_mid l j i)
  unfold moving base
  rw [joint, dil_cadd]
  exact dist_trim_leVBc s _ (c.balanced_minus l j i)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma span : dist (c.endpoint s l (Fin.last n)) (c.endpoint s l 0) = shrinkVBc u * √n := by
  have refines (x y) (h : c.tRead l (Fin.last n) x = c.tRead l (Fin.last n) y) :
      c.tRead l 0 x = c.tRead l 0 y := by
    simp only [tRead, r, Function.comp_apply, pref_last,
      Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  have card :
      (Nat.card (Pref u n k (Fin.last n) × u.ΓBc) : ℝ) =
        (Nat.card (Pref u n k 0 × u.ΓBc) : ℝ) * (Nat.card u.ΓBc : ℝ)^n := by
    unfold Pref
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Fin.val_last, Fin.val_zero,
      pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
    ring
  have h₁ : (Nat.card (Pref u n k 0 × u.ΓBc) : ℝ) ≠ 0 := by
    exact_mod_cast (c.balanced_t l 0).card_pos.ne'
  have h₂ : (Nat.card u.ΓBc : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold endpoint
  rw [dist_dil normer_posVBc.le, normerVBc, mul_assoc]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, s.meter.dist_read_sq (c.balanced_t l _) (c.balanced_t l _) refines,
    card, Real.log_mul h₁ (pow_ne_zero _ h₂), Real.log_pow, add_sub_cancel_left, s.normalized,
    inv_pow, Real.sq_sqrt u.g_posBc.le, ← ParamV.gBc, Real.sq_sqrt (by positivity)]
  rw [one_mul, mul_left_comm, inv_mul_cancel₀ u.g_posBc.ne', mul_one]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma reset (j) :
    cadd (c.moving s l j (Fin.last k)) (signalVBc s l) = c.endpoint s l j.succ := by
  obtain ⟨e,he⟩ := c.renewal l j
  have joint := (c.balanced_t l j.succ).equiv e
  simp_rw [he] at joint
  have read := s.meter.read_equiv (c.balanced_t l j.succ) e
  simp_rw [he] at read
  rw [s.meter.read_prod joint] at read
  unfold moving signalVBc endpoint
  rw [← dil_cadd, read]

def schedule : Schedule s.meter (movesVBc l c.τ) (signalVBc s l) where
  T := c.endpoint s l
  D := c.moving s l
  A j := c.base s l j.castSucc
  ch_S := (ch_signalVBc s l).mono (subset_univ _)
  ch_D j i := (s.meter.ch_read (c.balanced_mid l j i) (dependsOn_univ _)).dil _
  start j := by rw [moving, mid_zero, endpoint]
  renew := c.reset s l
  span := by rw [c.span s l]; exact mul_le_of_le_one_left (by positivity) (by exact (Classical.byContradiction fun ζcontra => let z0:=@NFCertBc.scale 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1 : ℝ);let z1:=@NFCertBc.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0;let z2:=@NFCertBc.scale 4 z1;let z3:=Real.log (1 : ℝ);let z4:=@NFCertBc.scale 1 z3;let z5:=(z2 + z4);let z6:=(z0 + z5);let z7:=(((u.Y) : ℕ) : ℝ);let z8:=Real.log (z7 ^ 4);let z9:=@NFCertBc.scale 1 z8;let zA:=Real.log z7;let zB:=@NFCertBc.scale 4 zA;let zC:=(z9 + zB);let zD:=((z7 ^ 4)⁻¹);let zE:=Real.log zD;let zF:=@NFCertBc.scale 1 zE;let zG:=Real.exp z1;let zH:=Real.log zG;let zI:=@NFCertBc.scale 4 zH;let zJ:=(zF + zI);let zK:=(zC + zJ);let zL:=(z6 + zK);let zM:=@NFCertBc.scale 0 (1 : ℝ);let zN:=(zM + z5);let zO:=@NFCertBc.scale 0 zA;let zP:=(z9 + zO);let zQ:=@NFCertBc.scale 0 zE;let zR:=@NFCertBc.scale 8 zH;let zS:=(zQ + zR);let zT:=(zP + zS);let zU:=(zN + zT);let zV:=(zQ + zI);let zW:=(zP + zV);let zX:=(z6 + zW);let zY:=@NFCertBc.scale 2 z8;let zZ:=(zY + zO);let za:=(zZ + zJ);let zb:=(z6 + za);let zc:=(zP + zJ);let zd:=(z6 + zc);let ze:=yf3 4 zc zK z6 zA (yf2 4 zP zC zJ zA (yf3 4 zO zB z9 zA (yf0 0 4 zA)));let zf:=yf2 1 z9 zY zO z8 (yf0 1 1 z8);let zg:=(zZ + zV);let zh:=(z6 + zg);let zi:=yf0 0 1 zE;let zj:=@NFCertBc.scale 8 z1;let zk:=(zj + z4);let zl:=(zM + zk);let zm:=(zl + zW);let zn:=(zN + zW);let zo:=@NFCertBc.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1 : ℝ);let zp:=@NFCertBc.scale 1 z1;let zq:=yf0 0 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1 : ℝ);let zr:=yf2 4 zN zl zW z1 (yf3 4 z5 zk zM z1 (yf2 4 z2 zj z4 z1 (yf0 4 4 z1)));let zs:=yf0 4 4 zH;let zt:=yf9 zX zm zU (yf7 4 zX zn zm zo zp (yf6 4 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zn zX (1 : ℝ) (yf2 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zN z6 zW (1 : ℝ) (yf2 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zM z0 z5 (1 : ℝ) zq))) (yf6 4 1 zn zm z1 zr) (yf14 zp zo (yf120 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) (yf7 4 zm zn zU z1 zH zr (yf3 4 zW zT zN zH (yf3 4 zV zS zP zH (yf3 4 zI zR zQ zH zs))) (yf14 zH z1 (NFCertBc.Verified.mk (Real.log_exp z1))));let zu:=@NFCertBc.scale 2 z3;let zv:=(z2 + zu);let zw:=(z0 + zv);let zx:=(zw + zT);let zy:=(zM + zv);let zz:=(zy + zT);let z10:=yf3 1 z4 zu z2 z3 (yf0 1 1 z3);let z11:=yf10 zU zz zx (yf7 1 zU zU zz (0 : ℝ) z3 (yf1 1 zU) (yf2 1 zN zy zT z3 (yf3 1 z5 zv zM z3 z10)) (yf14 z3 (0 : ℝ) (NFCertBc.Verified.mk Real.log_one))) (yf8 39999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 zz zz zx (0 : ℝ) (1 : ℝ) (yf1 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zz) (yf2 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zy zw zT (1 : ℝ) (yf2 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zM z0 zv (1 : ℝ) zq)) yf121);let z12:=(zF + zR);let z13:=(zP + z12);let z14:=(z6 + z13);let z15:=(z7 ^ (4 : ℕ));let z16:=((1 : ℝ) * (z15⁻¹));let z17:=(HMul.hMul : ℝ → ℝ → ℝ);let z18:=yf27 (1 : ℝ);let z19:=(((4 : ℕ) : ℕ) : ℝ);let z1A:=(z7 ^ z19);let z1B:=@NFCertBc.NormLemma.qp 3 0;let z1C:=(HPow.hPow : ℝ → ℝ → ℝ);let z1D:=yf27 z7;let z1E:=yf8 0 zx (z6 + zT) z14 z3 zE (yf2 1 z6 zw zT z3 (yf3 1 z5 zv z0 z3 z10)) (yf3 1 zT z13 z6 zE (yf3 1 zS z12 zP zE (yf2 1 zQ zF zR zE zi))) (yf143 (1 : ℝ) zD yf121 (yf17 zD (1 : ℝ) (NFCertBc.denied (yf108 _ _ (yf96 (shrinkVBc u) (1 : ℝ) zD (1 : ℝ) (yf28 ((1 : ℝ) / z15) z16 zD (yf60 (1 : ℝ) z15) (yf28 z16 ((1 : ℝ) * zD) zD (yf30 z17 (1 : ℝ) (1 : ℝ) (z15⁻¹) zD z18 (yf29 (Inv.inv : ℝ → ℝ) z15 (z7 ^ 4) (yf28 z15 z1A (z7 ^ 4) (yf61 z7 (4 : ℕ)) (yf28 z1A (z7 ^ z1B) (z7 ^ 4) (yf30 z1C z7 z7 z19 z1B z1D (yf22 3)) (yf52 z7 3))))) (yf43 zD))) z18) (NFCertBc.Verified.mk ζcontra)))));let z1F:=(1e100 : ℝ);let z1G:=((1 : ℕ) : ℝ);let z1H:=((10 : ℝ) ^ 100);let z1I:=(z1G * z1H);let z1J:=((100 : ℕ) : ℝ);let z1K:=((10 : ℝ) ^ z1J);let z1L:=@NFCertBc.NormLemma.qp 9 0;let z1M:=@NFCertBc.NormLemma.qp 99 0;let z1N:=(z1L ^ z1M);let z1O:=yf142 zG z7 (NFCertBc.Verified.mk (Real.exp_pos z1)) (yf107 _ _ (yf96 (Real.exp z1F) z7 zG z7 (yf29 Real.exp z1F z1 (yf28 z1F z1I z1 (yf93 1 100) (yf28 z1I ((1 : ℝ) * z1) z1 (yf30 z17 z1G (1 : ℝ) z1H z1 (yf22 0) (yf28 z1H z1K z1 (yf61 (10 : ℝ) 100) (yf28 z1K z1N z1 (yf30 z1C (10 : ℝ) z1L z1J z1M (yf22 9) (yf22 99)) (yf28 z1N (z1L ^ 100) z1 (yf52 z1L 99) (yf26 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 (NFCertBc.Verified.mk (Eq.refl true))))))) (yf43 z1)))) z1D) (NFCertBc.Verified.mk (u.y_big)));NFCertBc.finish (yf15 zL (yf10 zL zU zL (yf9 zL zX zU (yf9 zL zb zX (yf7 1 zL zd zb zB z8 (yf6 1 4 zd zL zA ze) (yf3 1 zc za z6 z8 (yf2 1 zP zZ zJ z8 zf)) (yf14 z8 zB (yf163 z7 4))) (yf7 1 zb zh zX zE (-z8) (yf3 1 zg za z6 zE (yf3 1 zV zJ zZ zE (yf2 1 zQ zF zI zE zi))) (yf5 1 zh zX z8 (yf3 1 zW zg z6 z8 (yf2 1 zP zZ zV z8 zf))) (yf13 zE (-z8) (NFCertBc.Verified.mk (Real.log_inv (z7 ^ 4)))))) zt) (yf12 zU zx zL z11 (yf11 zx z14 zL z1E (yf7 4 z14 zd zL zH zA (yf3 4 zc z13 z6 zH (yf3 4 zJ z12 zP zH (yf3 4 zI zR zF zH zs))) ze z1O)))))))
  tail_le j i := (c.moving_tail s l j i).trans tail_boundVBc
  exists_move _ _ _ := range_nonempty _
  step_D j i b g hg := by
    unfold moving
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g
      (c.balanced_mid l _ _) (c.balanced_mid l _ _)
      (c.step_mid l j i b g hg)]
  step_A j i b g hg := by
    unfold base
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g (c.balanced_r l _)
      (c.balanced_r l j.castSucc) (by simp [c.fixed_r l j i b g hg])]

end CodeVBc
end Assembly
end OAI.NumberTheory.RFS
end
end

-- Identity
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Assembly.Identity.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open NFCertBc

open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV IsEdgeV)

noncomputable section

namespace OAI.NumberTheory.RFS

namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable  {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeVBc
variable {s : Site w B} (c : CodeVBc u k) (T : TensorModel s)
  (q : V → Fin u.d → u.ΓBc) (e : Fin u.d → ℤ)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma endpoint_pair (l : LayoutVBc u (WordVBc u n k))
    (hb : ∀ v, Balanced (tagsVBc (q v) e ∘ l.mark)) (j) :
    pair (T.phi (testRVBc s q l e)) (c.endpoint s l j) =
      (multiplierVBc u * normerVBc u) *
        pair (T.phi (fun v => s.meter.read (tagsVBc (q v) e ∘ l.mark)))
          (s.meter.read (c.r l j)) := by
  have hD := Finset.disjoint_coe.mpr l.disj.symm
  have hA : T.block.On l.mark.bits (c.base s l j) :=
    T.ch_on ((s.meter.ch_read (c.balanced_r l j) (c.dep_r l j)).dil _)

  have split := T.block.pair_rect hD (T.phi_on (ch_testRVBc s hb)) (T.block.on_zero _)
    hA (T.ch_on (ch_signalVBc ..))
  rw [len_signalVBc, len_zero, pair_zero_left, cadd_zero, mul_zero, zero_mul, add_zero, add_zero, add_zero] at split
  rw [endpoint_add, split]
  unfold testRVBc base
  rw [T.dilate, pair_dil_left (by exact (Classical.byContradiction fun ζcontra => let z0:=((((u.base).r) : ℕ) : ℝ);let z1:=Real.log z0;let z2:=Real.sqrt z1;let z3:=yf157 z2;let z4:=(z1 * (u.P));let z5:=((z2⁻¹) * z4);let z6:=@NFCertBc.NormLemma.qp 99 0;let z7:=(z6 * z5);let z8:=((u.P) * (u.L));let z9:=Real.sqrt (u.h);let zA:=(100 : ℝ);let zB:=(z1 * zA);let zC:=((u.P) * zB);let zD:=(zC * (z2⁻¹));let zE:=(z6 * z4);let zF:=(zE * (z2⁻¹));let zG:=(HMul.hMul : ℝ → ℝ → ℝ);let zH:=(z6 * z1);let zI:=((u.P) * zH);let zJ:=yf27 (u.P);let zK:=yf22 99;let zL:=(z4 * (z2⁻¹));let zM:=yf17 (0 : ℝ) z5 (fun ξh4 => (yf118 (0 : ℝ) z7 (yf204 z5 z7 (yf155 99 0 z5) ξh4) (yf17 (0 : ℝ) z7 (NFCertBc.denied (yf108 _ _ (yf96 (0 : ℝ) (multiplierVBc u) (0 : ℝ) z7 (yf27 (0 : ℝ)) (yf28 (z8 / z9) zD z7 (yf60 z8 z9) (yf28 zD zF z7 (yf30 zG zC zE (z2⁻¹) (z2⁻¹) (yf28 zC zI zE (yf30 zG (u.P) (u.P) zB zH zJ (yf28 zB (z1 * z6) zH (yf30 zG z1 z1 zA z6 (yf27 z1) zK) (yf44 z1 z6))) (yf28 zI (zH * (u.P)) zE (yf44 (u.P) zH) (yf47 z6 z1 (u.P)))) (yf27 (z2⁻¹))) (yf28 zF (z6 * zL) z7 (yf47 z6 z4 (z2⁻¹)) (yf30 zG z6 z6 zL z5 (yf27 z6) (yf44 z4 (z2⁻¹))))))) (NFCertBc.Verified.mk ζcontra))))));let zN:=yf17 (0 : ℝ) z4 (fun ξh3 => (yf118 (0 : ℝ) z5 (yf144 (z2⁻¹) z4 (yf204 z2 (z2⁻¹) z3 (NFCertBc.Verified.mk (Real.sqrt_nonneg z1))) ξh3) zM));let zO:=(z0 ^ 100);let zP:=(100 : ℕ);let zQ:=((u.X) ^ zP);let zR:=((zP : ℕ) : ℝ);let zS:=(z0 ^ zR);NFCertBc.finish (yf19 (0 : ℝ) z2 (yf17 z2 (0 : ℝ) (fun ξh1 => (yf118 (z2⁻¹) (0 : ℝ) (yf205 z2 (z2⁻¹) z3 ξh1) (yf17 (z2⁻¹) (0 : ℝ) (fun ξh2 => (yf118 (0 : ℝ) z5 (yf145 (z2⁻¹) z4 ξh2 (yf16 z4 (0 : ℝ) zN)) zM)))))) (yf173 z1 (yf16 z1 (0 : ℝ) (yf17 (0 : ℝ) z1 (fun ξh5 => (yf118 (0 : ℝ) z4 (yf144 z1 (u.P) ξh5 (yf9 (0 : ℝ) zO (u.P) (yf159 z0 50) (yf107 _ _ (yf96 zQ (u.P) zO (u.P) (yf28 zQ zS zO (yf61 (u.X) zP) (yf28 zS (z0 ^ z6) zO (yf30 (HPow.hPow : ℝ → ℝ → ℝ) z0 z0 zR z6 (yf27 z0) zK) (yf52 z0 99))) zJ) (NFCertBc.Verified.mk (And.left (u.P_boundsBc)))))) zN)))))))), pair_dil_right normer_posVBc.le,
    mul_assoc]

variable (b : BatchVBc u n k)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma start_read :
    s.meter.read (c.r b.l 0) = s.meter.read (fun x i => (b.packet i).m x) :=
  s.meter.read_congr (c.balanced_r _ _) b.m_bal fun x y => by
    simp [r, pref_zero_iff, b.locs_eq]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma stop_read :
    s.meter.read (c.r b.l (Fin.last n)) = s.meter.read (fun x i => (b.packet i).full x) :=
  s.meter.read_congr (c.balanced_r _ _) b.full_bal fun x y => by
    simp [r, pref_last, b.mark]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
theorem identity (edges : EdgeCollisionVBc) (p : PacketVBc u) :
    pair (T.phi (testRVBc s q b.l e)) (c.endpoint s b.l (Fin.last n)) -
      pair (T.phi (testRVBc s q b.l e)) (c.endpoint s b.l 0) =
    (multiplierVBc u * normerVBc u) * (n * k * T.digitVBc q p e) := by
  have ep := c.endpoint_pair T q e b.l (fun _ => b.balanced ..)
  rw [ep, ep, ← mul_sub, stop_read, start_read]
  congr 1
  simp_rw [b.tag_eq]
  rw [T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => PacketVBc.balanced_tag ..)
        (fun _ _ => PacketVBc.tag_dep ..) (fun _ => Reg.balanced _) (fun _ => Reg.dep _),
    T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => PacketVBc.balanced_tag ..)
        (fun _ _ => PacketVBc.tag_dep ..) (fun _ => Reg.balanced _) b.m_dep,
    ← Finset.sum_sub_distrib]
  change ∑ i, T.digitVBc q (b.packet i) e = _
  simp_rw [fun i => edges.digit_eq T q (b.packet i) p e]
  simp [Step]

end CodeVBc
end Assembly
end OAI.NumberTheory.RFS
end
end

-- Tail
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Terminal.Tail.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/

namespace OAI.NumberTheory.RFS

namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

variable [FlagTheory.{u}]
variable {n k : ℕ} {L M : Type u} [RankLat L] [RankLat M] {m : Meter (F L)}
variable {moves : Moves n k} {d : ℝ} {S H : F L}

open Filter Topology

namespace Schedule
variable (s : Schedule m moves S)
variable {τ : ℝ} (ht : ∀ j i, dist (s.D j i) (s.C j i) ≤ τ)
include ht
variable (p : Projection m moves M d)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2700000 in
lemma step_bound_of_tailBc (invariant : Invariant m moves H) {x y : F M}
    (hx : SimpleOn p.dom x) (hy : SimpleOn p.dom y)
    {r} (gap : dist x (p.showFlag H) ≤ r) (j : Fin n) (i : Fin k) :
    pair x (p.showFlag (s.D j i.castSucc)) - pair x (p.showFlag (s.D j i.succ)) ≤
      width * (∑ b, (p.link (j,i) b).cost x y) + 2 * (r * √d * τ) := by
  have change_trim : pair x (p.showFlag (s.C j i.castSucc)) - pair x (p.showFlag (s.C j i.succ)) ≤
      width * ∑ b, (p.link (j,i) b).cost x y := by
    have f := (abs_le.mp ((s.short p j i false).bound hx hy)).2
    have t := (abs_le.mp ((s.short p j i true).bound hx hy)).1
    rw [side_false] at f
    rw [side_true] at t
    rw [Fintype.sum_bool]
    linarith
  have four (a) :
      |cross x (p.showFlag H) (p.showFlag (s.D j a)) (p.showFlag (s.C j a))| ≤ r * √d * τ := by
    rw [mul_assoc]
    exact (abs_cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left (ht j a) (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  obtain ⟨g,hg⟩ := s.exists_move j i true
  have gate (z) :
      pair (p.showFlag (m.act g H)) (p.showFlag (m.act g z)) =
        pair (p.showFlag H) (p.showFlag z) := p.gate ..

  rw [invariant _ _ _ hg] at gate
  have gD := gate (s.D j (side i true))
  have gC := gate (s.C j (side i true))
  rw [s.step_D j i true g hg, side_true] at gD
  rw [s.step_C j i true g hg, side_true] at gC
  have f := (abs_le.mp (four i.castSucc)).2
  have t := (abs_le.mp (four i.succ)).1
  rw [cross_eq, gC, gD] at f
  rw [cross_eq] at t
  linarith only [f,t,change_trim]

variable {p}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2700000 in
theorem carries_bound_of_tailBc (invariant : Invariant m moves H)
    {r value} (h : p.Carries S (p.showFlag H) r value) :
    value ≤ pair (p.showFlag H) (p.showFlag (s.T (Fin.last n))) -
      pair (p.showFlag H) (p.showFlag (s.T 0)) +
      n * k * (2 * (r * √d * τ)) + r * √d * √n := by
  obtain ⟨x,y,hx,hy,gap,credit⟩ := h
  let f z := pair x (p.showFlag z)
  let bill step := ∑ b, (p.link step b).cost x (y step)

  let err := 2 * (r * √d * τ)
  have block (j : Fin n) :
      f (s.T j.castSucc) - f (s.T j.succ) ≤ width * (∑ i, bill (j,i)) + k * err - f S := by
    have a : f (s.D j 0) - f (s.D j (Fin.last k)) ≤ width * (∑ i, bill (j,i)) + k * err := by
      rw [← sum_steps (fun i => f (s.D j i)), show (k : ℝ) * err = ∑ _ : Fin k, err by simp,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => s.step_bound_of_tailBc ht p invariant hx (hy _) gap j i
    have b : f (s.D j (Fin.last k)) + f S ≤ f (s.T j.succ) := by
      rw [← s.renew j]
      unfold f Projection.showFlag
      rw [p.add (s.ch_D _ _) s.ch_S, pair_comm, pair_comm x _, pair_comm x _]
      exact pair_cadd ..
    rw [s.start] at a
    linarith only [a,b]
  have total : f (s.T 0) - f (s.T (Fin.last n)) ≤
      width * (∑ step, bill step) + n * (k * err) - n * f S := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ => block j)
    rw [sum_steps (fun j => f (s.T j)), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum] at a
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using a

  have four : cross x (p.showFlag H) (p.showFlag (s.T (Fin.last n)))
      (p.showFlag (s.T 0)) ≤ r * √d * √n := by
    rw [mul_assoc]
    exact (cross_le ..).trans (mul_le_mul gap ((p.dist_le ..).trans
      (mul_le_mul_of_nonneg_left s.span (Real.sqrt_nonneg d)))
      dist_nonneg (dist_nonneg.trans gap))
  rw [cross_eq] at four
  dsimp only [f, err] at total
  apply credit.trans
  change n * pair x (p.showFlag S) - width * ∑ step, bill step ≤ _
  linarith only [four,total]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2700000 in
theorem won_bound_of_tailBc {f : Family m moves} {v : ℝ} {nearby : F L}
    (invariant : Invariant m moves H) (approx : dist nearby H ≤ 1)
    (win : f.Won S nearby v) :
    v ≤ s.gain H + n * k * (6 * τ) + 3 * √n := by
  have lim := (((f.pair_limit H (s.T (Fin.last n))).sub (f.pair_limit H (s.T 0))).add_const
    (f.d * (n * k * (6 * τ)))).add_const (f.d * (3 * √n))
  rw [← mul_sub, ← mul_add, ← mul_add] at lim
  apply le_of_mul_le_mul_left _ f.pos
  apply ge_of_tendsto lim
  filter_upwards [win _ (Real.sqrt_pos.mpr f.pos)] with q h

  have close := ((f.proj q).dist_le nearby H).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) approx)
  have a := s.carries_bound_of_tailBc ht invariant (r := 3 * √f.d) (h.change (by linarith) le_rfl)
  rw [mul_assoc 3 (√f.d) (√f.d), Real.mul_self_sqrt f.pos.le] at a
  linarith only [a]

variable {α : Type*}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2700000 in
theorem switching_of_tailBc (leaf : α → F L) (good : α → Prop) [DecidablePred good]
    (leaf_invariant : ∀ a, Invariant m moves (leaf a)) (orthog : ∀ a, pair (leaf a) S = 0)
    (invariant : Invariant m moves H)
    (tree : Blend α) (approx : dist (tree.eval leaf) H ≤ 1)
    (many : 9 / 10 ≤ tree.avg (fun a => if good a then 1 else 0))
    {v : ℝ} (hv : 0 < v) (avail : Winnable m moves S leaf good v) :
    0.8 * v ≤ s.gain H + n * k * (6 * τ) + 3 * √n := by
  let indicator a := if good a then (1 : ℝ) else 0
  have key (t : Blend α) : ∃ req : Finset α, ∀ f : Family m moves,
      (∀ a ∈ req, good a → ∀ᶠ q in cofinite, (f.proj q).Won S (leaf a) v) →
        f.Won S (t.eval leaf) ((2 * t.avg indicator - 1) * v) := by
    induction t with

    | leaf a =>
      refine ⟨{a}, fun f h => Family.won_of_eventually ?_⟩
      by_cases ha : good a
      · norm_num [Blend.avg, indicator, ha]
        exact h a (by simp) ha
      · exact .of_forall fun q => (f.proj q).fallback f.pos (leaf_invariant a) (orthog a)
          (by simpa [Blend.avg, indicator, ha] using hv)
    | fork l r u hl hr =>
      obtain ⟨A,hA⟩ := hl
      obtain ⟨B,hB⟩ := hr
      classical
      refine ⟨A ∪ B, fun f h => ?_⟩
      rw [Blend.avg, Blend.eval]
      convert (hA f (fun a ha => h a (Finset.mem_union_left _ ha))).interpolate
        (hB f (fun a ha => h a (Finset.mem_union_right _ ha))) u using 1
      ring
  obtain ⟨req,hr⟩ := key tree
  obtain ⟨f,hf⟩ := avail req
  apply le_trans _ (s.won_bound_of_tailBc ht invariant approx (hr f hf))
  change 9 / 10 ≤ tree.avg indicator at many
  exact mul_le_mul_of_nonneg_right (by linarith) hv.le

end Schedule
end Terminal
end OAI.NumberTheory.RFS
end
