import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part008
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P079
-- SPDX-License-Identifier: Apache-2.0

-- Rbase
section
/- SPDX-License-Identifier: Apache-2.0
Relating the standard scale parameters to the two scripts in the rational proof. -/

noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
open OAI.NumberTheory
export Param (a A B C C0Bc r0Bc pow2Aux)

variable (u : ParamV)
def rbaseBc : RFS.Param := ⟨u.t, u.t_bigBc⟩
def rbigBc : RFS.Param := ⟨u.big.t, u.big.t_big⟩

@[simp] lemma rbase_tBc : u.rbaseBc.t = u.t := rfl
@[simp] lemma rbase_rBc : u.rbaseBc.r = u.r := by rw [RFS.Param.r_eq, u.r_eqBc, u.rbase_tBc]
@[simp] lemma rbase_XBc : u.rbaseBc.X = u.X := congrArg Nat.cast u.rbase_rBc
@[simp] lemma rbase_hBc : u.rbaseBc.h = u.h := congrArg Real.log u.rbase_XBc
@[simp] lemma rbase_LBc : u.rbaseBc.L = u.L := congrArg (· * (100 : ℝ)) u.rbase_hBc

@[simp] lemma rbig_tBc : u.rbigBc.t = u.big.t := rfl
@[simp] lemma rbig_rBc : u.rbigBc.r = u.big.r := by rw [RFS.Param.r_eq, u.big.r_eqBc, u.rbig_tBc]
@[simp] lemma rbig_XBc : u.rbigBc.X = u.big.X := congrArg Nat.cast u.rbig_rBc
@[simp] lemma rbig_PBc : u.rbigBc.P = u.P := congrArg (· ^ (100 : ℕ)) u.rbig_XBc
@[simp] lemma rbig_DBc : u.rbigBc.D = u.D := by rw [RFS.Param.D_dyadic, u.rbig_tBc]; exact u.big.D_dyadicBc.symm
@[simp] lemma rbig_WBc : u.rbigBc.W = u.W := by rw [RFS.Param.W_dyadic, u.rbig_tBc]; exact u.big.W_dyadicBc.symm
@[simp] lemma rbig_dBc : u.rbigBc.d = u.d := by rw [RFS.Param.d_dyadic, u.rbig_tBc]; exact u.big.d_dyadicBc.symm

lemma ubhBc : 1e95 ≤ u.h := u.rbaseBc.ubh.trans_eq u.rbase_hBc
lemma ubLBc : 1e95 ≤ u.L := u.rbaseBc.ubL.trans_eq u.rbase_LBc
lemma ubXBc : 1e95 ≤ u.X := u.rbaseBc.ubX.trans_eq u.rbase_XBc
lemma ubPBc : 1e95 ≤ u.P := u.rbigBc.ubP.trans_eq u.rbig_PBc
lemma L0Bc : 1 ≤ u.L := u.rbaseBc.L0.trans_eq u.rbase_LBc
lemma X0Bc : 1 ≤ u.X := u.rbaseBc.X0.trans_eq u.rbase_XBc
lemma P0Bc : 1 ≤ u.P := u.rbigBc.P0.trans_eq u.rbig_PBc
lemma L1Bc : 1 < u.L := u.rbaseBc.L1.trans_eq u.rbase_LBc
lemma X1Bc : 1 < u.X := u.rbaseBc.X1.trans_eq u.rbase_XBc
set_option maxRecDepth 8192 in
lemma P1Bc : 1 < u.P := u.rbigBc.P1.trans_eq u.rbig_PBc
lemma LXBc : u.L ≤ u.X := by simpa only [rbase_LBc, rbase_XBc] using u.rbaseBc.LX
lemma XPBc : u.X ≤ u.P := (le_self_pow₀ u.X0Bc (by decide : (100 : ℕ) ≠ 0)).trans u.P_boundsBc.1
lemma LPBc : u.L ≤ u.P := u.LXBc.trans u.XPBc

lemma LpowXBc {n : ℕ} (hn : n ≤ 10^40) : u.L ^ n ≤ u.X := by
  simpa only [rbase_LBc, rbase_XBc] using u.rbaseBc.LpowX hn
lemma LpowPBc {n : ℕ} (hn : n ≤ 10^40) : u.L ^ n ≤ u.P := (u.LpowXBc hn).trans u.XPBc
lemma coefLNBc {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 1e95) : c * u.L ^ i ≤ u.L ^ j := by
  simpa only [rbase_LBc] using u.rbaseBc.coefLN h hc
lemma coefXBc {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 1e95) : c * u.X ^ i ≤ u.X ^ j := by
  simpa only [rbase_XBc] using u.rbaseBc.coefX h hc
lemma coefPBc {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 1e95) : c * u.P ^ i ≤ u.P ^ j := by
  simpa only [rbig_PBc] using u.rbigBc.coefP h hc
lemma divPBc {i j : ℕ} {c : ℝ} (h : j < i) (hc : c ≤ 1e95) : c / u.P ^ i ≤ 1 / u.P ^ j := by
  simpa only [rbig_PBc] using u.rbigBc.divP h hc
end Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
end
end
