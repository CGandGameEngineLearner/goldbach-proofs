import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part060
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part069
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part070
-- SPDX-License-Identifier: Apache-2.0

-- Compile
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Activation.Compile.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open NFCertBc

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

def work (Z : c.Flag) := cadd Z (c.depth N)
def ramp := cadd (c.depth N) (c.offset w N)
def load (Z : c.Flag) := cadd (c.work N Z) (c.offset w N)
def printFlag (T : d.script.Bop) (Z : c.Flag) := unwarp (c.P.act T) (c.work N Z)

variable {c w} in
set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma Operator.unwarp_load {T : d.script.Bop} (h : c.Operator w T) (Z : c.Flag) :
    unwarp (c.P.act T) (c.load w N Z) = cadd (c.printFlag N T Z) (c.offset w N) := by
  rw [load, unwarp_cadd, h.unwarp_offset N]; rfl

abbrev Masked (x : c.Flag) := SimpleOn (c.S.masks c.slot) x

variable {c} in
set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma Masked.stock {x : c.Flag} (h : c.Masked x) : SimpleOn c.critical.stock x :=
  ⟨h.1, fun t => (FinSum.Mask.good (h.mem t)).can _⟩

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked_offset : c.Masked (c.offset w N) := by
  refine ⟨c.simple_offset .., fun t => ?_⟩
  rw [cut_offset]
  exact FinSum.Mask.range (d.script.rat_lift (Op.rat_blocks ..))

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked_depth : c.Masked (c.depth N) := by
  refine ⟨c.simple_depth .., fun t => ?_⟩
  rw [cut_depth]
  exact c.S.mask_suffix _ _

variable {c} in
set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma Masked.sum {x y : c.Flag} (hx : c.Masked x) (hy : c.Masked y) :
    c.Masked (cadd x y) :=
  hx.cadd hy (c.S.basis_masks _).toIsSublattice

variable {c} in
set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma Masked.push_act {x : c.Flag} (hx : c.Masked x) {T : d.script.Bop} (r : T.Rat) :
    c.Masked (warp (c.P.act T) x) :=
  hx.warp fun _ h => FinSum.Mask.map h r

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked_ramp : c.Masked (c.ramp w N) :=
  (c.masked_depth N).sum (c.masked_offset w N)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma cap_ramp : InCap (-r0Bc) (1/u.L) (c.ramp w N) := by
  simpa [ramp] using cap_cadd (c.cap_depth N) (c.cap_offset w N)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma fits_depth : (c.racks w N).Fits (c.depth N) :=
  c.fits_racks w N (c.fresh_depth N w)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma uncolored_suffix  (I) (t) :
    c.Uncolored I c.l.mark.bits (c.S.suffix c.slot t) := by
  refine Uncolored.factor (fun g _ =>
    c.S.act_suffix _ _ (d.script.rat_lift (Op.rat_gate g))) (Fee.keep c.S.menu c.slot.val t)
    (fun Z => ?_)
  rw [inf_comm]
  exact c.S.len_suffix_inf _ _ _ ((c.S.good Z).resizes_view _)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma uncolored_depth  (I) (t) : c.Uncolored I c.l.mark.bits (cut (c.depth N) t) := by
  rw [cut_depth]
  exact c.uncolored_suffix _ _

namespace Primer

variable {c w N}  {J : ArchKitVBc d.arena} {Y Z : c.Flag}
variable (h : c.Primer w J N Y Z)
include h

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked : c.Masked Z := ⟨h.simple,h.mask⟩

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked_work : c.Masked (c.work N Z) := h.masked.sum (c.masked_depth _)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked_load : c.Masked (c.load w N Z) := h.masked_work.sum (c.masked_offset ..)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma masked_print {T : d.script.Bop} (r : T.Rat) : c.Masked (c.printFlag N T Z) :=
  h.masked_work.unwarp fun _ hx => FinSum.Mask.comap hx r

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma cap_work : InCap (-(2*C0Bc)) (2*C0Bc) (c.work N Z) := by
  have hh := cap_cadd h.cap (c.cap_depth N)
  exact ⟨(anchor_mono (by norm_num [C0Bc])).trans hh.1, hh.2.trans (anchor_mono (by exact (Classical.byContradiction fun ζcontra => let z0:=@NFCertBc.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 (1 : ℝ);let z1:=@NFCertBc.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0;let z2:=@NFCertBc.scale 40960000 z1;let z3:=(z0 + z2);let z4:=@NFCertBc.NormLemma.qp 1 0;let z5:=Real.log z4;let z6:=@NFCertBc.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182710200000 z5;let z7:=Real.log (1 : ℝ);let z8:=@NFCertBc.scale 122880000 z7;let z9:=(z6 + z8);let zA:=(z3 + z9);let zB:=((u.base).r);let zC:=((zB : ℕ) : ℝ);let zD:=Real.log zC;let zE:=Real.log zD;let zF:=@NFCertBc.scale 40960000 zE;let zG:=@NFCertBc.NormLemma.qp 99 0;let zH:=(zG * zD);let zI:=Real.log zH;let zJ:=@NFCertBc.scale 40960000 zI;let zK:=(zF + zJ);let zL:=Real.log zG;let zM:=@NFCertBc.scale 40960000 zL;let zN:=Real.log (zH⁻¹);let zO:=@NFCertBc.scale 40960000 zN;let zP:=(zM + zO);let zQ:=(zK + zP);let zR:=(zA + zQ);let zS:=Real.log z5;let zT:=@NFCertBc.scale 40960000 zS;let zU:=((u.base).t);let zV:=((zU : ℕ) : ℝ);let zW:=(z5 * zV);let zX:=Real.log zW;let zY:=@NFCertBc.scale 40960000 zX;let zZ:=(zT + zY);let za:=Real.log zV;let zb:=@NFCertBc.scale 40960000 za;let zc:=Real.exp z1;let zd:=Real.log zc;let ze:=@NFCertBc.scale 40960000 zd;let zf:=(zb + ze);let zg:=(zZ + zf);let zh:=@NFCertBc.NormLemma.qp 199999999999999999999 0;let zi:=Real.log zh;let zj:=@NFCertBc.scale 40960000 zi;let zk:=Real.log (@NFCertBc.NormLemma.qp 95367431640624 0);let zl:=@NFCertBc.scale 40960000 zk;let zm:=(zj + zl);let zn:=Real.log (@NFCertBc.NormLemma.qp 24 0);let zo:=@NFCertBc.scale 450560000 zn;let zp:=Real.log (@NFCertBc.NormLemma.qp 3 0);let zq:=@NFCertBc.scale 40960000 zp;let zr:=(zo + zq);let zs:=(zm + zr);let zt:=(zg + zs);let zu:=(zR + zt);let zv:=@NFCertBc.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 (1 : ℝ);let zw:=(zv + z2);let zx:=@NFCertBc.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000 z5;let zy:=@NFCertBc.scale 163840000 z7;let zz:=(zx + zy);let z10:=(zw + zz);let z11:=@NFCertBc.scale 0 zI;let z12:=(zF + z11);let z13:=@NFCertBc.scale 81920000 zL;let z14:=@NFCertBc.scale 0 zN;let z15:=(z13 + z14);let z16:=(z12 + z15);let z17:=(z10 + z16);let z18:=@NFCertBc.scale 81920000 zd;let z19:=(zb + z18);let z1A:=(zZ + z19);let z1B:=@NFCertBc.scale 81920000 zi;let z1C:=(z1B + zl);let z1D:=@NFCertBc.scale 0 zn;let z1E:=(z1D + zq);let z1F:=(z1C + z1E);let z1G:=(z1A + z1F);let z1H:=(z17 + z1G);let z1I:=@NFCertBc.scale 245760000 z7;let z1J:=(z6 + z1I);let z1K:=(zw + z1J);let z1L:=(zM + z14);let z1M:=(z12 + z1L);let z1N:=(z1K + z1M);let z1O:=(z1A + zs);let z1P:=(z1N + z1O);let z1Q:=@NFCertBc.scale 81920000 z1;let z1R:=(zv + z1Q);let z1S:=(z1R + z9);let z1T:=(z1S + z1M);let z1U:=(z1T + zt);let z1V:=(zA + z1M);let z1W:=(z1V + zt);let z1X:=(zK + z1L);let z1Y:=(zA + z1X);let z1Z:=(z1Y + zt);let z1a:=yf3 40960000 z14 zO zM zN (yf0 0 40960000 zN);let z1b:=yf0 0 40960000 zI;let z1c:=(zw + z9);let z1d:=(z1c + z1M);let z1e:=(z1d + zt);let z1f:=@NFCertBc.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1 : ℝ);let z1g:=@NFCertBc.scale 1 z1;let z1h:=yf2 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 z1c zA z1M (1 : ℝ) (yf2 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zw z3 z9 (1 : ℝ) (yf2 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 zv z0 z2 (1 : ℝ) (yf0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1 : ℝ))));let z1i:=yf2 40960000 z1d z1T zt z1 (yf2 40960000 z1c z1S z1M z1 (yf2 40960000 zw z1R z9 z1 (yf3 40960000 z2 z1Q zv z1 (yf0 40960000 40960000 z1))));let z1j:=yf9 zu z1W z1U (yf7 40960000 zu z1Z z1W zN (-zI) (yf2 40960000 z1Y zR zt zN (yf3 40960000 z1X zQ zA zN (yf3 40960000 z1L zP zK zN z1a))) (yf5 40960000 z1Z z1W zI (yf2 40960000 z1V z1Y zt zI (yf3 40960000 z1M z1X zA zI (yf2 40960000 z12 zK z1L zI (yf3 40960000 z11 zJ zF zI z1b))))) (yf13 zN (-zI) (NFCertBc.Verified.mk (Real.log_inv zH)))) (yf7 40960000 z1W z1e z1U z1f z1g (yf6 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 z1e z1W (1 : ℝ) (yf2 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 z1d z1V zt (1 : ℝ) z1h)) (yf6 40960000 1 z1e z1U z1 z1i) (yf14 z1g z1f (yf120 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)));let z1k:=(z1d + z1O);let z1l:=yf0 40960000 40960000 zd;let z1m:=@NFCertBc.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000 z5;let z1n:=@NFCertBc.scale 204800000 z7;let z1o:=(z1m + z1n);let z1p:=(zw + z1o);let z1q:=(z1p + z1M);let z1r:=@NFCertBc.scale 40960000 zn;let z1s:=(z1r + zq);let z1t:=(z1C + z1s);let z1u:=(z1A + z1t);let z1v:=(z1q + z1u);let z1w:=(z1m + z1I);let z1x:=(zw + z1w);let z1y:=(z1x + z1M);let z1z:=@NFCertBc.scale 0 zk;let z20:=(z1B + z1z);let z21:=(z20 + zr);let z22:=(z1A + z21);let z23:=(z1y + z22);let z24:=(zj + z1z);let z25:=(z24 + zr);let z26:=(z1A + z25);let z27:=(z1y + z26);let z28:=@NFCertBc.scale 21 z5;let z29:=(z28 + zk);let z2A:=(z1N + z26);let z2B:=yf0 0 40960000 zk;let z2C:=yf0 40960000 40960000 zi;let z2D:=NFCertBc.Verified.mk (Eq.refl true);let z2E:=yf7 40960000 z1P z27 z23 z29 zi (yf4 40960000 z27 z2A z1P z28 zk (yf6 40960000 21 z27 z2A z5 (yf2 860160000 z1y z1N z26 z5 (yf2 860160000 z1x z1K z1M z5 (yf3 860160000 z1w z1J zw z5 (yf2 860160000 z1m z6 z1I z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181850040000 860160000 z5)))))) (yf3 40960000 z26 z1O z1N zk (yf3 40960000 z25 zs z1A zk (yf2 40960000 z24 zm zr zk (yf3 40960000 z1z zl zj zk z2B))))) (yf3 40960000 z26 z22 z1y zi (yf3 40960000 z25 z21 z1A zi (yf2 40960000 z24 z20 zr zi (yf2 40960000 zj z1B z1z zi z2C)))) (yf14 zi z29 (yf180 199999999999999999999 1 21 95367431640624 z2D));let z2F:=(z20 + z1s);let z2G:=(z1A + z2F);let z2H:=(z1q + z2G);let z2I:=@NFCertBc.scale 10 zn;let z2J:=(z2I + z7);let z2K:=(z1q + z22);let z2L:=yf7 40960000 z23 z2H z1v z2J zk (yf4 40960000 z2H z2K z23 z2I z7 (yf6 40960000 10 z2H z2K zn (yf3 409600000 z2G z22 z1q zn (yf3 409600000 z2F z21 z1A zn (yf3 409600000 z1s zr z20 zn (yf2 409600000 z1r zo zq zn (yf0 40960000 409600000 zn)))))) (yf2 40960000 z1q z1y z22 z7 (yf2 40960000 z1p z1x z1M z7 (yf3 40960000 z1o z1w zw z7 (yf3 40960000 z1n z1I z1m z7 (yf0 204800000 40960000 z7)))))) (yf3 40960000 z2G z1u z1q zk (yf3 40960000 z2F z1t z1A zk (yf2 40960000 z20 z1C z1s zk (yf3 40960000 z1z zl z1B zk z2B)))) (yf14 zk z2J (yf180 95367431640624 24 10 0 z2D));let z2M:=(z1p + z16);let z2N:=@NFCertBc.scale 0 zp;let z2O:=(z1D + z2N);let z2P:=(z1C + z2O);let z2Q:=(z1A + z2P);let z2R:=(z2M + z2Q);let z2S:=(z1q + z2Q);let z2T:=@NFCertBc.scale 1 zn;let z2U:=(z2T + zp);let z2V:=(z1r + z2N);let z2W:=(z1C + z2V);let z2X:=(z1A + z2W);let z2Y:=(z1q + z2X);let z2Z:=yf0 0 40960000 zp;let z2a:=yf2 40960000 zM z13 z14 zL (yf0 40960000 40960000 zL);let z2b:=(z17 + z2Q);let z2c:=@NFCertBc.scale 2 z5;let z2d:=(z2c + z7);let z2e:=(z1m + zy);let z2f:=(zw + z2e);let z2g:=(z2f + z16);let z2h:=(z2g + z2Q);let z2i:=yf7 40960000 z2R z2b z1H z2d zp (yf4 40960000 z2b z2h z2R z2c z7 (yf6 40960000 2 z2b z2h z5 (yf2 81920000 z17 z2g z2Q z5 (yf2 81920000 z10 z2f z16 z5 (yf3 81920000 zz z2e zw z5 (yf2 81920000 zx z1m zy z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000 81920000 z5)))))) (yf2 40960000 z2g z2M z2Q z7 (yf2 40960000 z2f z1p z16 z7 (yf3 40960000 z2e z1o zw z7 (yf3 40960000 zy z1n z1m z7 (yf0 163840000 40960000 z7)))))) (yf3 40960000 z2Q z1G z17 zp (yf3 40960000 z2P z1F z1A zp (yf3 40960000 z2O z1E z1C zp (yf3 40960000 z2N zq z1D zp z2Z)))) (yf14 zp z2d (yf180 3 1 2 0 z2D));let z2j:=yf9 zu z1P z1H (yf9 zu z1U z1P z1j (yf9 z1U z1k z1P (yf7 40960000 z1U z1e z1k z1 zd z1i (yf3 40960000 zt z1O z1d zd (yf2 40960000 zg z1A zs zd (yf3 40960000 zf z19 zZ zd (yf3 40960000 ze z18 zb zd z1l)))) (yf14 zd z1 (NFCertBc.Verified.mk (Real.log_exp z1)))) (yf7 122880000 z1k z1k z1P (0 : ℝ) z7 (yf1 122880000 z1k) (yf2 122880000 z1d z1N z1O z7 (yf2 122880000 z1c z1K z1M z7 (yf3 122880000 z9 z1J zw z7 (yf3 122880000 z8 z1I z6 z7 (yf0 122880000 122880000 z7))))) (yf14 z7 (0 : ℝ) (NFCertBc.Verified.mk Real.log_one))))) (yf9 z1P z1v z1H (yf9 z1P z23 z1v z2E z2L) (yf9 z1v z2R z1H (yf7 40960000 z1v z2S z2R z2U zL (yf4 40960000 z2S z2Y z1v z2T zp (yf6 40960000 1 z2S z2Y zn (yf3 40960000 z2Q z2X z1q zn (yf3 40960000 z2P z2W z1A zn (yf3 40960000 z2O z2V z1C zn (yf2 40960000 z1D z1r z2N zn (yf0 0 40960000 zn)))))) (yf3 40960000 z2X z1u z1q zp (yf3 40960000 z2W z1t z1A zp (yf3 40960000 z2V z1s z1C zp (yf3 40960000 z2N zq z1r zp z2Z))))) (yf2 40960000 z1q z2M z2Q zL (yf3 40960000 z1M z16 z1p zL (yf3 40960000 z1L z15 z12 zL z2a))) (yf14 zL z2U (yf180 99 24 1 3 z2D))) z2i));let z2k:=@NFCertBc.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020184679630000 z5;let z2l:=(z2k + zy);let z2m:=(z3 + z2l);let z2n:=@NFCertBc.scale 0 zE;let z2o:=(z2n + zJ);let z2p:=(z2o + z1L);let z2q:=(z2m + z2p);let z2r:=@NFCertBc.scale 0 zS;let z2s:=@NFCertBc.scale 81920000 zX;let z2t:=(z2r + z2s);let z2u:=@NFCertBc.scale 0 za;let z2v:=(z2u + z18);let z2w:=(z2t + z2v);let z2x:=(z2w + z1F);let z2y:=(z2q + z2x);let z2z:=(z10 + z2p);let z30:=(z2z + z2x);let z31:=(z2z + z1G);let z32:=(z2n + z11);let z33:=(z32 + z1L);let z34:=(z10 + z33);let z35:=(z34 + z1G);let z36:=(zL + zE);let z37:=(z32 + z15);let z38:=(z10 + z37);let z39:=yf0 0 40960000 zE;let z3A:=@NFCertBc.scale 693300000000000000000000 (1 : ℝ);let z3B:=@NFCertBc.NormLemma.qp 99999999999999999999 0;let z3C:=@NFCertBc.scale 1 z3B;let z3D:=@NFCertBc.scale 1 (zH⁻¹);let z3E:=(z3C + z3D);let z3F:=(z3A + z3E);let z3G:=(z3B + (zH⁻¹));let z3H:=@NFCertBc.scale 1 z3G;let z3I:=@NFCertBc.scale 1 zh;let z3J:=@NFCertBc.scale 1000000000000000000000000 z5;let z3K:=(z3I + z3J);let z3L:=(z3H + z3K);let z3M:=(z3F + z3L);let z3N:=@NFCertBc.scale 693200000000000000000000 (1 : ℝ);let z3O:=@NFCertBc.scale 2 (zH⁻¹);let z3P:=(z3C + z3O);let z3Q:=(z3N + z3P);let z3R:=@NFCertBc.scale 0 z3G;let z3S:=@NFCertBc.scale 2 zh;let z3T:=(z3S + z3J);let z3U:=(z3R + z3T);let z3V:=(z3Q + z3U);let z3W:=@NFCertBc.scale 693100000000000000000000 (1 : ℝ);let z3X:=(z3W + z3E);let z3Y:=(z3H + z3T);let z3Z:=(z3X + z3Y);let z3a:=(z3X + z3L);let z3b:=@NFCertBc.scale 200000000000000000000 (1 : ℝ);let z3c:=yf0 1 1 zh;let z3d:=yf2 1 z3I z3S z3J zh z3c;let z3e:=yf14 z3I z3b (yf120 199999999999999999999 0);let z3f:=@NFCertBc.scale 0 z3B;let z3g:=(z3f + z3D);let z3h:=(z3N + z3g);let z3i:=(z3h + z3Y);let z3j:=(z3W + z3g);let z3k:=(z3j + z3Y);let z3l:=@NFCertBc.scale 100000000000000000000 (1 : ℝ);let z3m:=yf2 1 z3f z3C z3D z3B (yf0 0 1 z3B);let z3n:=yf13 z3C z3l (yf120 99999999999999999999 0);let z3o:=(z3h + z3U);let z3p:=yf0 0 1 z3G;let z3q:=(z3N + z3E);let z3r:=yf3 1 z3D z3O z3C (zH⁻¹) (yf0 1 1 (zH⁻¹));let z3s:=yf13 z3G z3G (yf27 z3G);let z3t:=yf9 z3M z3Z z3V (yf7 1 z3M z3a z3Z z3b z3I (yf6 1 200000000000000000000 z3a z3M (1 : ℝ) (yf2 200000000000000000000 z3X z3F z3L (1 : ℝ) (yf2 200000000000000000000 z3W z3A z3E (1 : ℝ) (yf0 693100000000000000000000 200000000000000000000 (1 : ℝ))))) (yf6 1 1 z3a z3Z zh (yf3 1 z3L z3Y z3X zh (yf3 1 z3K z3T z3H zh z3d))) z3e) (yf9 z3Z z3i z3V (yf7 1 z3Z z3k z3i z3C z3l (yf6 1 1 z3k z3Z z3B (yf2 1 z3j z3X z3Y z3B (yf3 1 z3g z3E z3W z3B z3m))) (yf6 1 100000000000000000000 z3k z3i (1 : ℝ) (yf2 100000000000000000000 z3j z3h z3Y (1 : ℝ) (yf2 100000000000000000000 z3W z3N z3g (1 : ℝ) (yf0 693100000000000000000000 100000000000000000000 (1 : ℝ))))) z3n) (yf7 1 z3i z3o z3V z3G z3G (yf3 1 z3U z3Y z3h z3G (yf2 1 z3R z3H z3T z3G z3p)) (yf4 1 z3o (z3q + z3U) z3V z3B (zH⁻¹) (yf2 1 z3h z3q z3U z3B (yf3 1 z3g z3E z3N z3B z3m)) (yf2 1 z3q z3Q z3U (zH⁻¹) (yf3 1 z3E z3P z3N (zH⁻¹) z3r))) z3s));let z3u:=(z3l + z3P);let z3v:=@NFCertBc.scale 2000000000000000000000000 z5;let z3w:=(z3I + z3v);let z3x:=(z3H + z3w);let z3y:=(z3u + z3x);let z3z:=(z3Q + z3L);let z40:=(z3R + z3K);let z41:=Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.C0Bc;let z42:=((1 : ℝ) / (u.L));let z43:=(1e20 : ℝ);let z44:=((1 : ℕ) : ℝ);let z45:=((10 : ℝ) ^ 20);let z46:=(z44 * z45);let z47:=(HMul.hMul : ℝ → ℝ → ℝ);let z48:=((20 : ℕ) : ℝ);let z49:=((10 : ℝ) ^ z48);let z4A:=@NFCertBc.NormLemma.qp 9 0;let z4B:=@NFCertBc.NormLemma.qp 19 0;let z4C:=(z4A ^ z4B);let z4D:=(HPow.hPow : ℝ → ℝ → ℝ);let z4E:=yf28 z43 z46 z3B (yf93 1 20) (yf28 z46 ((1 : ℝ) * z3B) z3B (yf30 z47 z44 (1 : ℝ) z45 z3B (yf22 0) (yf28 z45 z49 z3B (yf61 (10 : ℝ) 20) (yf28 z49 z4C z3B (yf30 z4D (10 : ℝ) z4A z48 z4B (yf22 9) (yf22 19)) (yf28 z4C (z4A ^ 20) z3B (yf52 z4A 19) (yf26 9 0 20 99999999999999999999 0 z2D))))) (yf43 z3B));let z4F:=(100 : ℝ);let z4G:=(zD * z4F);let z4H:=((1 : ℝ) * (z4G⁻¹));let z4I:=yf22 99;let z4J:=yf17 z3G zh (NFCertBc.denied (yf108 _ _ (yf96 (z41 + z42) ((2 : ℝ) * z41) z3G zh (yf30 (HAdd.hAdd : ℝ → ℝ → ℝ) z43 z3B z42 (zH⁻¹) z4E (yf28 z42 z4H (zH⁻¹) (yf60 (1 : ℝ) (u.L)) (yf28 z4H ((1 : ℝ) * (zH⁻¹)) (zH⁻¹) (yf30 z47 (1 : ℝ) (1 : ℝ) (z4G⁻¹) (zH⁻¹) (yf27 (1 : ℝ)) (yf29 (Inv.inv : ℝ → ℝ) z4G zH (yf28 z4G (zD * zG) zH (yf30 z47 zD zD z4F zG (yf27 zD) z4I) (yf44 zD zG)))) (yf43 (zH⁻¹))))) (yf28 ((2 : ℝ) * z43) (z4 * z3B) zh (yf30 z47 (2 : ℝ) z4 z43 z3B (yf22 1) z4E) (yf24 1 0 99999999999999999999 0 199999999999999999999 0 z2D))) (NFCertBc.Verified.mk ζcontra)));let z4K:=(z3u + z3L);let z4L:=@NFCertBc.scale 6931 (1 : ℝ);let z4M:=@NFCertBc.scale 10000 z5;let z4N:=yf6 100000000000000000000 10000 z4K z3y z5 (yf3 1000000000000000000000000 z3L z3x z3u z5 (yf3 1000000000000000000000000 z3K z3w z3H z5 (yf3 1000000000000000000000000 z3J z3v z3I z5 (yf0 1000000000000000000000000 1000000000000000000000000 z5))));let z4O:=(z3A + z3P);let z4P:=(z4O + z3L);let z4Q:=@NFCertBc.scale 6932 (1 : ℝ);let z4R:=yf17 (zH⁻¹) (0 : ℝ) (fun ξh2 => (yf15 z3M (yf10 z3M z3V z3M z3t (yf12 z3V z3y z3M (yf12 z3V z3z z3y (yf8 0 z3V (z3Q + z40) z3z zh z3G (yf3 1 z40 z3U z3Q zh (yf3 1 z3K z3T z3R zh z3d)) (yf3 1 z40 z3L z3Q z3G (yf2 1 z3R z3H z3K z3G z3p)) z4J) (yf8 99999999999999999999 z3z z4K z3y z4L z4M (yf6 100000000000000000000 6931 z4K z3z (1 : ℝ) (yf2 693100000000000000000000 z3u z3Q z3L (1 : ℝ) (yf2 693100000000000000000000 z3l z3N z3P (1 : ℝ) (yf0 100000000000000000000 693100000000000000000000 (1 : ℝ))))) z4N yf177)) (yf11 z3y z4P z3M (yf8 99999999999999999999 z3y z4K z4P z4M z4Q z4N (yf6 100000000000000000000 6932 z4K z4P (1 : ℝ) (yf2 693200000000000000000000 z3u z4O z3L (1 : ℝ) (yf2 693200000000000000000000 z3l z3A z3P (1 : ℝ) (yf0 100000000000000000000 693200000000000000000000 (1 : ℝ))))) yf178) (yf7 1 z4P z3M z3M (zH⁻¹) (0 : ℝ) (yf2 1 z3F z4O z3L (zH⁻¹) (yf3 1 z3E z3P z3A (zH⁻¹) z3r)) (yf1 1 z3M) ξh2))))));let z4S:=yf17 zH (0 : ℝ) (fun ξh1 => (yf118 (zH⁻¹) (0 : ℝ) (yf205 zH (zH⁻¹) (yf157 zH) ξh1) z4R));let z4T:=(z2r + zY);let z4U:=(z4T + z2v);let z4V:=(z4U + z1F);let z4W:=(z2z + z4V);let z4X:=(zS + za);let z4Y:=(zZ + z2v);let z4Z:=(z4Y + z1F);let z4a:=yf2 40960000 z2r zT zY zS (yf0 0 40960000 zS);let z4b:=yf0 0 40960000 za;let z4c:=yf3 40960000 zY z2s z2r zX (yf0 40960000 40960000 zX);let z4d:=@NFCertBc.scale 100 zD;let z4e:=@NFCertBc.scale 1 zH;let z4f:=(z4d + z4e);let z4g:=@NFCertBc.scale 100 zW;let z4h:=(z4 ^ zV);let z4i:=Real.log z4h;let z4j:=@NFCertBc.scale 100 z4i;let z4k:=(z4g + z4j);let z4l:=(z4f + z4k);let z4m:=@NFCertBc.scale 200 zD;let z4n:=@NFCertBc.scale 0 zH;let z4o:=(z4m + z4n);let z4p:=@NFCertBc.scale 200 zW;let z4q:=@NFCertBc.scale 0 z4i;let z4r:=(z4p + z4q);let z4s:=(z4o + z4r);let z4t:=(z4o + z4k);let z4u:=(z4d + z4n);let z4v:=(z4u + z4k);let z4w:=yf0 0 1 zH;let z4x:=yf0 100 100 zD;let z4y:=(z4g + z4q);let z4z:=yf3 100 z4q z4j z4g z4i (yf0 0 100 z4i);let z50:=yf2 100 z4g z4p z4q zW (yf0 100 100 zW);let z51:=yf21 1 0;let z52:=yf169 z4 zV zW (yf44 zV z5) (yf16 (0 : ℝ) z4 z51);let z53:=(z4m + z4e);let z54:=(z53 + z4r);let z55:=(z53 + z4y);let z56:=yf165 z4 zV z51;let z57:=((2 : ℕ) ^ zU);let z58:=(((2 : ℕ) : ℕ) : ℝ);let z59:=(z58 ^ zU);let z5A:=yf27 zV;let z5B:=yf107 _ _ (yf101 zB z57 zC z4h (yf27 zC) (yf28 ((z57 : ℕ) : ℝ) z59 z4h (yf73 (2 : ℕ) zU) (yf28 z59 (z58 ^ zV) z4h (yf61 z58 zU) (yf30 z4D z58 z4 zV zV (yf22 1) z5A)))) (NFCertBc.Verified.mk ((u.base).r_eqBc));let z5C:=yf14 zC z4h z5B;let z5D:=yf17 zW (0 : ℝ) (fun ξh3 => (yf15 z4l (yf10 z4l z4s z4l (yf9 z4l z4t z4s (yf7 1 z4l z4v z4t z4e z4d (yf6 1 1 z4v z4l zH (yf2 1 z4u z4f z4k zH (yf3 1 z4n z4e z4d zH z4w))) (yf6 1 100 z4v z4t zD (yf2 100 z4u z4o z4k zD (yf2 100 z4d z4m z4n zD z4x))) (yf13 z4e z4d (yf156 99 0 zD))) (yf7 100 z4t (z4o + z4y) z4s z4i zW (yf3 100 z4y z4k z4o z4i z4z) (yf3 100 z4y z4r z4o zW z50) (yf13 z4i zW z52))) (yf11 z4s z54 z4l (yf8 0 z4s z4s z54 (0 : ℝ) zH (yf1 1 z4s) (yf2 1 z4o z53 z4r zH (yf3 1 z4n z4e z4m zH z4w)) z4S) (yf9 z54 z55 z4l (yf7 100 z54 z55 z55 zW (0 : ℝ) (yf3 100 z4y z4r z53 zW z50) (yf1 100 z55) ξh3) (yf7 100 z55 (z4f + z4y) z4l zD z4i (yf2 100 z4f z53 z4y zD (yf2 100 z4d z4m z4e zD z4x)) (yf3 100 z4y z4k z4f z4i z4z) (yf142 zC z4h (yf11 (0 : ℝ) z4h zC z56 z5C) (yf13 zC z4h z5B))))))));let z5E:=yf9 z1H z31 z30 (yf7 40960000 z1H z35 z31 z36 zI (yf4 40960000 z35 (z38 + z1G) z1H zL zE (yf2 40960000 z34 z38 z1G zL (yf3 40960000 z33 z37 z10 zL (yf3 40960000 z1L z15 z32 zL z2a))) (yf2 40960000 z38 z17 z1G zE (yf3 40960000 z37 z16 z10 zE (yf2 40960000 z32 z12 z15 zE (yf2 40960000 z2n zF z11 zE z39))))) (yf2 40960000 z34 z2z z1G zI (yf3 40960000 z33 z2p z10 zI (yf2 40960000 z32 z2o z1L zI (yf3 40960000 z11 zJ z2n zI z1b)))) (yf14 zI z36 (yf152 zG zD z4S))) (yf7 40960000 z31 z4W z30 z4X zX (yf4 40960000 z4W (z2z + z4Z) z31 zS za (yf3 40960000 z4V z4Z z2z zS (yf2 40960000 z4U z4Y z1F zS (yf2 40960000 z4T zZ z2v zS z4a))) (yf3 40960000 z4Z z1G z2z za (yf2 40960000 z4Y z1A z1F za (yf3 40960000 z2v z19 zZ za (yf2 40960000 z2u zb z18 za z4b))))) (yf3 40960000 z4V z2x z2z zX (yf2 40960000 z4U z2w z1F zX (yf2 40960000 z4T z2t z2v zX z4c))) (yf14 zX z4X (yf152 z5 zV z5D)));let z5F:=@NFCertBc.scale 0 (1 : ℝ);let z5G:=(z5F + z2);let z5H:=@NFCertBc.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040364355440000 z5;let z5I:=(z5H + zy);let z5J:=(z5G + z5I);let z5K:=(z5J + z2p);let z5L:=(z5K + z2x);let z5M:=(z5G + zz);let z5N:=(z5M + z2p);let z5O:=(z5N + z2x);let z5P:=yf2 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5N z2z z2x (1 : ℝ) (yf2 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5M z10 z2p (1 : ℝ) (yf2 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5G zw zz (1 : ℝ) (yf2 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5F zv z2 (1 : ℝ) (yf0 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 (1 : ℝ)))));let z5Q:=yf2 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 z5M z5J z2p z5 (yf3 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 zz z5I z5G z5 (yf2 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 zx z5H zy z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020181768120000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 z5)));let z5R:=(z5G + z2l);let z5S:=(z5R + z2p);let z5T:=(z5S + z2x);let z5U:=yf2 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020179675810000 z5R z5J z2p z5 (yf3 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020179675810000 z2l z5I z5G z5 (yf2 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020179675810000 z2k z5H zy z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020184679630000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020179675810000 z5)));let z5V:=yf2 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5S z2q z2x (1 : ℝ) (yf2 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5R z2m z2p (1 : ℝ) (yf2 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5G z3 z2l (1 : ℝ) (yf2 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 z5F z0 z2 (1 : ℝ) (yf0 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013988551271492 (1 : ℝ)))));let z5W:=yf12 z30 z5L z2y (yf8 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002018258731 z30 z5O z5L z4L z4M (yf6 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002018258732 6931 z5O z30 (1 : ℝ) z5P) (yf6 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002018258732 10000 z5O z5L z5 (yf2 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 z5N z5K z2x z5 z5Q)) yf177) (yf8 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002017967580 z5L z5T z2y z4M z4Q (yf6 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002017967581 10000 z5T z5L z5 (yf2 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020179675810000 z5S z5K z2x z5 z5U)) (yf6 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002017967581 6932 z5T z2y (1 : ℝ) z5V) yf178);let z5X:=@NFCertBc.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 z5;let z5Y:=(z5X + zy);let z5Z:=(z3 + z5Y);let z5a:=(z5Z + z2p);let z5b:=(z2t + zf);let z5c:=(z1C + zr);let z5d:=(z5b + z5c);let z5e:=(z5a + z5d);let z5f:=(z2w + z5c);let z5g:=(z5a + z5f);let z5h:=(z5a + z2x);let z5i:=yf7 110000 z2y z5h z5g (@NFCertBc.scale 19021 z5) (@NFCertBc.scale 4096 zn) (yf6 110000 19021 z5h z2y z5 (yf2 2092310000 z5a z2q z2x z5 (yf2 2092310000 z5Z z2m z2p z5 (yf3 2092310000 z5Y z2l z3 z5 (yf2 2092310000 z5X z2k zy z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 2092310000 z5)))))) (yf6 110000 4096 z5h z5g zn (yf3 450560000 z2x z5f z5a zn (yf3 450560000 z1F z5c z2w zn (yf3 450560000 z1E zr z1C zn (yf2 450560000 z1D zo zq zn (yf0 0 450560000 zn)))))) (yf181 1 24 19021 4096 z2D);let z5j:=(z2u + ze);let z5k:=(z2t + z5j);let z5l:=(z5k + z5c);let z5m:=(1e100 : ℝ);let z5n:=((10 : ℝ) ^ 100);let z5o:=(z44 * z5n);let z5p:=((100 : ℕ) : ℝ);let z5q:=((10 : ℝ) ^ z5p);let z5r:=(z4A ^ zG);let z5s:=yf7 40960000 z5g (z5a + z5l) z5e zd za (yf3 40960000 z5l z5f z5a zd (yf2 40960000 z5k z2w z5c zd (yf3 40960000 z5j z2v z2t zd (yf3 40960000 ze z18 z2u zd z1l)))) (yf3 40960000 z5l z5d z5a za (yf2 40960000 z5k z5b z5c za (yf3 40960000 z5j zf z2t za (yf2 40960000 z2u zb ze za z4b)))) (yf142 zc zV (NFCertBc.Verified.mk (Real.exp_pos z1)) (yf107 _ _ (yf96 (Real.exp z5m) zV zc zV (yf29 Real.exp z5m z1 (yf28 z5m z5o z1 (yf93 1 100) (yf28 z5o ((1 : ℝ) * z1) z1 (yf30 z47 z44 (1 : ℝ) z5n z1 (yf22 0) (yf28 z5n z5q z1 (yf61 (10 : ℝ) 100) (yf28 z5q z5r z1 (yf30 z4D (10 : ℝ) z4A z5p zG (yf22 9) z4I) (yf28 z5r (z4A ^ 100) z1 (yf52 z4A 99) (yf26 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 z2D))))) (yf43 z1)))) z5A) (NFCertBc.Verified.mk ((u.base).t_big))));let z5t:=@NFCertBc.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000 z5;let z5u:=(z5t + zy);let z5v:=(z3 + z5u);let z5w:=(z2o + zP);let z5x:=(z5v + z5w);let z5y:=(z5b + zs);let z5z:=(z5x + z5y);let z60:=(z5a + z5y);let z61:=@NFCertBc.scale 1 z5;let z62:=(z61 + zN);let z63:=(z5v + z2p);let z64:=(z63 + z5y);let z65:=((0 : ℝ) < (zH⁻¹));let z66:=@NFCertBc.scale 2 z3B;let z67:=(z3b + z66);let z68:=@NFCertBc.scale 2 z3G;let z69:=(z68 + z3S);let z6A:=(z3O + z69);let z6B:=(z67 + z6A);let z6C:=(z3b + z3f);let z6D:=@NFCertBc.scale 3 zh;let z6E:=(z68 + z6D);let z6F:=(z3O + z6E);let z6G:=(z6C + z6F);let z6H:=(z5F + z66);let z6I:=(z6H + z6F);let z6J:=(z6H + z6A);let z6K:=yf0 0 200000000000000000000 (1 : ℝ);let z6L:=(z5F + z3f);let z6M:=(z6L + z6F);let z6N:=yf0 0 2 z3B;let z6O:=@NFCertBc.scale 4 (zH⁻¹);let z6P:=(z3R + z6D);let z6Q:=(z6O + z6P);let z6R:=(z67 + z6Q);let z6S:=(z3O + z6P);let z6T:=(z6C + z6S);let z6U:=yf0 0 2 z3G;let z6V:=yf0 2 2 (zH⁻¹);let z6W:=(z68 + z3I);let z6X:=(z6O + z6W);let z6Y:=(z67 + z6X);let z6Z:=(z3R + z3I);let z6a:=(z6O + z6Z);let z6b:=(z3O + z6W);let z6c:=(z67 + z6b);let z6d:=yf17 z3O zh (fun ξh4 => (yf15 z6B (yf10 z6B z6G z6B (yf9 z6B z6I z6G (yf7 1 z6B z6J z6I z3b z3I (yf6 1 200000000000000000000 z6J z6B (1 : ℝ) (yf2 200000000000000000000 z6H z67 z6A (1 : ℝ) (yf2 200000000000000000000 z5F z3b z66 (1 : ℝ) z6K))) (yf6 1 1 z6J z6I zh (yf3 1 z6A z6F z6H zh (yf3 1 z69 z6E z3O zh (yf3 1 z3S z6D z68 zh (yf0 2 1 zh))))) z3e) (yf7 2 z6I z6M z6G z3C z3l (yf6 2 1 z6M z6I z3B (yf2 2 z6L z6H z6F z3B (yf3 2 z3f z66 z5F z3B z6N))) (yf6 2 100000000000000000000 z6M z6G (1 : ℝ) (yf2 200000000000000000000 z6L z6C z6F (1 : ℝ) (yf2 200000000000000000000 z5F z3b z3f (1 : ℝ) z6K))) z3n)) (yf10 z6G z6R z6B (yf7 2 z6G z6T z6R z3G z3G (yf3 2 z6S z6F z6C z3G (yf3 2 z6P z6E z3O z3G (yf2 2 z3R z68 z6D z3G z6U))) (yf4 2 z6T (z67 + z6S) z6R z3B (zH⁻¹) (yf2 2 z6C z67 z6S z3B (yf3 2 z3f z66 z3b z3B z6N)) (yf3 2 z6S z6Q z67 (zH⁻¹) (yf2 2 z3O z6O z6P (zH⁻¹) z6V))) z3s) (yf11 z6R z6Y z6B (yf8 1 z6R (z67 + z6a) z6Y zh z3G (yf3 2 z6a z6Q z67 zh (yf3 2 z6Z z6P z6O zh (yf3 2 z3I z6D z3R zh (yf0 1 2 zh)))) (yf3 2 z6a z6X z67 z3G (yf3 2 z6Z z6W z6O z3G (yf2 2 z3R z68 z3I z3G z6U))) z4J) (yf7 1 z6Y z6c z6B z3O zh (yf6 1 2 z6c z6Y (zH⁻¹) (yf3 2 z6b z6X z67 (zH⁻¹) (yf2 2 z3O z6O z6W (zH⁻¹) z6V))) (yf3 1 z6b z6A z67 zh (yf3 1 z6W z69 z3O zh (yf3 1 z3I z3S z68 zh z3c))) ξh4))))));let z6e:=yf8 40959999 z5e z60 z5z zi z62 (yf3 40960000 z5y z5d z5a zi (yf3 40960000 zs z5c z5b zi (yf2 40960000 zm z1C zr zi (yf2 40960000 zj z1B zl zi z2C)))) (yf4 40960000 z60 z64 z5z z61 zN (yf6 40960000 1 z60 z64 z5 (yf2 40960000 z5a z63 z5y z5 (yf2 40960000 z5Z z5v z2p z5 (yf3 40960000 z5Y z5u z3 z5 (yf2 40960000 z5X z5t zy z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182587320000 40960000 z5)))))) (yf2 40960000 z63 z5x z5y zN (yf3 40960000 z2p z5w z5v zN (yf3 40960000 z1L zP z2o zN z1a)))) (yf188 ((0 : ℝ) < zh) zh zi (yf182 zh) z65 z3O z62 (yf186 z65 (zH⁻¹) zN (yf182 (zH⁻¹)) 1) (yf21 199999999999999999999 0) z6d);let z6f:=(z5v + zQ);let z6g:=(z4T + zf);let z6h:=(z6g + zs);let z6i:=(z6f + z6h);let z6j:=@NFCertBc.scale 1 zD;let z6k:=@NFCertBc.scale 1 zW;let z6l:=@NFCertBc.scale 1 z4i;let z6m:=(z6k + z6l);let z6n:=(z6j + z6m);let z6o:=@NFCertBc.scale 0 zW;let z6p:=@NFCertBc.scale 2 z4i;let z6q:=(z6o + z6p);let z6r:=(z6j + z6q);let z6s:=(z6o + z6l);let z6t:=(z6j + z6s);let z6u:=yf3 1 z6s z6m z6j zW (yf2 1 z6o z6k z6l zW (yf0 0 1 zW));let z6v:=yf3 1 z6s z6q z6j z4i (yf3 1 z6l z6p z6o z4i (yf0 1 1 z4i));let z6w:=@NFCertBc.scale 2 zD;let z6x:=(z6w + z6s);let z6y:=yf2 1 z6j z6w z6s zD (yf0 1 1 zD);let z6z:=(z5t + z8);let z70:=(z3 + z6z);let z71:=(z70 + zQ);let z72:=(z71 + z6h);let z73:=(z2c + zS);let z74:=(zR + z6h);let z75:=((0 : ℝ) < z5);let z76:=@NFCertBc.scale 4 z5;let z77:=@NFCertBc.scale 30718192 (1 : ℝ);let z78:=@NFCertBc.scale 44320000 z5;let z79:=(z77 + z78);let z7A:=@NFCertBc.scale 88640000 z5;let z7B:=(z5F + z7A);let z7C:=(z5F + z78);let z7D:=@NFCertBc.scale 30715692 (1 : ℝ);let z7E:=@NFCertBc.scale 44330000 z5;let z7F:=(z7D + z7E);let z7G:=(z5F + z7E);let z7H:=(z7D + z78);let z7I:=yf18 z76 (1 : ℝ) (fun ξh6 => (yf15 z79 (yf12 z79 z7B z79 (yf8 4431 z79 z7C z7B z4L z4M (yf6 4432 6931 z7C z79 (1 : ℝ) (yf2 30718192 z5F z77 z78 (1 : ℝ) (yf0 0 30718192 (1 : ℝ)))) (yf6 4432 10000 z7C z7B z5 (yf3 44320000 z78 z7A z5F z5 (yf0 44320000 44320000 z5))) yf177) (yf12 z7B z7F z79 (yf8 4430 z7B z7G z7F z4M z4Q (yf6 4431 10000 z7G z7B z5 (yf3 44310000 z7E z7A z5F z5 (yf0 44330000 44310000 z5))) (yf6 4431 6932 z7G z7F (1 : ℝ) (yf2 30715692 z5F z7D z7E (1 : ℝ) (yf0 0 30715692 (1 : ℝ)))) yf178) (yf8 2499 z7F z7H z79 z76 (1 : ℝ) (yf6 2500 4 z7H z7F z5 (yf3 10000 z78 z7E z7D z5 (yf0 44320000 10000 z5))) (yf2 2500 z7D z77 z78 (1 : ℝ) (yf0 30715692 2500 (1 : ℝ))) ξh6)))));let z7J:=yf7 40960000 z6i z72 zu z7 z73 (yf2 40960000 z71 z6f z6h z7 (yf2 40960000 z70 z5v zQ z7 (yf3 40960000 z6z z5u z3 z7 (yf3 40960000 z8 zy z5t z7 (yf0 122880000 40960000 z7))))) (yf4 40960000 z72 z74 zu z2c zS (yf6 40960000 2 z72 z74 z5 (yf2 81920000 z71 zR z6h z5 (yf2 81920000 z70 zA zQ z5 (yf3 81920000 z6z z9 z3 z5 (yf2 81920000 z5t z6 z8 z5 (yf0 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020182628280000 81920000 z5)))))) (yf3 40960000 z6h zt zR zS (yf2 40960000 z6g zg zs zS (yf2 40960000 z4T zZ zf zS z4a)))) (yf187 ((0 : ℝ) < (1 : ℝ)) (1 : ℝ) z7 (yf182 (1 : ℝ)) z75 z76 z73 (yf186 z75 z5 zS (yf182 z5) 2) yf121 z7I);let z7K:=yf9 z5z z6i zu (yf7 40960000 z5z (z5x + z6h) z6i zX zE (yf3 40960000 z6h z5y z5x zX (yf2 40960000 z6g z5b zs zX (yf2 40960000 z4T z2t zf zX z4c))) (yf2 40960000 z5x z6f z6h zE (yf3 40960000 z5w zQ z5v zE (yf2 40960000 z2o zK zP zE (yf2 40960000 z2n zF zJ zE z39)))) (yf187 ((0 : ℝ) < zW) zW zX (yf182 zW) ((0 : ℝ) < zD) zD zE (yf182 zD) z5D (yf18 zD zW (fun ξh5 => (yf15 z6n (yf10 z6n z6r z6n (yf7 1 z6n z6t z6r zW z4i z6u z6v (yf14 z4i zW z52)) (yf10 z6r z6x z6n (yf7 1 z6r z6t z6x z4i zD z6v z6y (yf142 z4h zC z56 z5C)) (yf8 0 z6x z6t z6n zD zW z6y z6u ξh5)))))))) z7J;NFCertBc.finish (yf15 zu (yf10 zu z1H zu z2j (yf12 z1H z2y zu (yf10 z1H z30 z2y z5E z5W) (yf10 z2y z5e zu (yf9 z2y z5g z5e z5i z5s) (yf11 z5e z5z zu z6e z7K))))))))⟩

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma cap_load : InCap (-(2*C0Bc) - r0Bc) (2*C0Bc) (c.load w N Z) := by
  simpa only [load, add_zero, sub_eq_add_neg] using cap_cadd h.cap_work (c.cap_offset w N)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma cap_print (T) : InCap (-(2*C0Bc)) (2*C0Bc) (c.printFlag N T Z) := h.cap_work.unwarp _

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma fresh_work (t) : c.P.Fresh w.probe (cut (c.work N Z) t) := by
  have b := (c.P.basis_fresh w.probe).toIsSublattice
  exact (SimpleOn.cadd ⟨h.simple,h.fresh⟩ ⟨c.simple_depth _,c.fresh_depth _ w⟩ b).mem t

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma clean_work (T : c.Tensor) :
    ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧
      ∀ t, c.Uncolored I c.l.mark.bits (cut (c.work N Z) t) := by
  obtain ⟨I,d,z⟩ := h.clean
  refine ⟨I,d,?_⟩
  exact (SimpleOn.cadd ⟨h.simple,z⟩ ⟨c.simple_depth _,c.uncolored_depth _ I⟩
    (Uncolored.basis T d).toIsSublattice).mem

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma load_ramp : c.load w N Z = cadd Z (c.ramp w N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  simpa only [load, ramp, work, offset, l.add_eq_cadd, (k.cadd l).add_eq_cadd]
    using (k.cadd_add_right l (tilt N)).symm

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma load_depth : c.load w N Z = cadd (cadd Z (c.offset w N)) (c.depth N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  rw [load, work, cadd_comm Z, cadd_comm _ (c.depth N), offset, ← k.add_eq_cadd,
    l.cadd_add_right k, (l.cadd k).add_eq_cadd]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 8000000 in
lemma path_load {s : SwitchV d.arena c.M} {X X' : d.script.Bop}
    (r : X.Rat) (p : ∀ σ, CloseVBc w J c.l s (X σ) (X' σ)) :
    gap (unwarp (c.P.act X) (c.load w N Z)) (unwarp (c.P.act X') (c.load w N Z)) ≤
      scale c.q / u.P ^ (2*A) := by
  rw [h.load_depth, unwarp_cadd, unwarp_cadd (c.P.act X'),
    c.unwarp_depth _ r, c.unwarp_depth _ (fun σ => (p σ).finalEligible.rat)]
  refine le_trans ?_ (h.paths s X X' p)
  suffices ∀ x y z : c.Flag, gap (cadd x z) (cadd y z) ≤ gap x y from this _ _ _
  intro x y z
  have l : cadd (x ⊓ y) z ≤ cadd x z ⊓ cadd y z :=
    le_inf (cadd_mono inf_le_left le_rfl) (cadd_mono inf_le_right le_rfl)
  have g := len_mono l
  rw [len_cadd] at g
  rw [gap_eq, gap_eq x, len_cadd]
  linarith only [g]

end Primer
end OAI.NumberTheory.RFS.Activation.SceneVBc
end
end
