import Conjectures.Bsd.ShaFinitenessNumberField.Part008
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P079
-- SPDX-License-Identifier: Apache-2.0

-- Rbase
section
/- SPDX-License-Identifier: Apache-2.0
Relating the standard scale parameters to the two scripts in the rational proof. -/

noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
open OAI.NumberTheory
export Param (a A B C C0 r0 pow2Aux)

variable (u : ParamV)
def rbase : RFS.Param := ⟨u.t, u.t_big⟩
def rbig : RFS.Param := ⟨u.big.t, u.big.t_big⟩

@[simp] lemma rbase_t : u.rbase.t = u.t := rfl
@[simp] lemma rbase_r : u.rbase.r = u.r := by rw [RFS.Param.r_eq, u.r_eq, u.rbase_t]
@[simp] lemma rbase_X : u.rbase.X = u.X := congrArg Nat.cast u.rbase_r
@[simp] lemma rbase_h : u.rbase.h = u.h := congrArg Real.log u.rbase_X
@[simp] lemma rbase_L : u.rbase.L = u.L := congrArg (· * (100 : ℝ)) u.rbase_h

@[simp] lemma rbig_t : u.rbig.t = u.big.t := rfl
@[simp] lemma rbig_r : u.rbig.r = u.big.r := by rw [RFS.Param.r_eq, u.big.r_eq, u.rbig_t]
@[simp] lemma rbig_X : u.rbig.X = u.big.X := congrArg Nat.cast u.rbig_r
@[simp] lemma rbig_P : u.rbig.P = u.P := congrArg (· ^ (100 : ℕ)) u.rbig_X
@[simp] lemma rbig_D : u.rbig.D = u.D := by rw [RFS.Param.D_dyadic, u.rbig_t]; exact u.big.D_dyadic.symm
@[simp] lemma rbig_W : u.rbig.W = u.W := by rw [RFS.Param.W_dyadic, u.rbig_t]; exact u.big.W_dyadic.symm
@[simp] lemma rbig_d : u.rbig.d = u.d := by rw [RFS.Param.d_dyadic, u.rbig_t]; exact u.big.d_dyadic.symm

lemma ubh : 1e95 ≤ u.h := u.rbase.ubh.trans_eq u.rbase_h
lemma ubL : 1e95 ≤ u.L := u.rbase.ubL.trans_eq u.rbase_L
lemma ubX : 1e95 ≤ u.X := u.rbase.ubX.trans_eq u.rbase_X
lemma ubP : 1e95 ≤ u.P := u.rbig.ubP.trans_eq u.rbig_P
lemma L0 : 1 ≤ u.L := u.rbase.L0.trans_eq u.rbase_L
lemma X0 : 1 ≤ u.X := u.rbase.X0.trans_eq u.rbase_X
lemma P0 : 1 ≤ u.P := u.rbig.P0.trans_eq u.rbig_P
lemma L1 : 1 < u.L := u.rbase.L1.trans_eq u.rbase_L
lemma X1 : 1 < u.X := u.rbase.X1.trans_eq u.rbase_X
set_option maxRecDepth 8192 in
lemma P1 : 1 < u.P := u.rbig.P1.trans_eq u.rbig_P
lemma LX : u.L ≤ u.X := by simpa only [rbase_L, rbase_X] using u.rbase.LX
lemma XP : u.X ≤ u.P := (le_self_pow₀ u.X0 (by decide : (100 : ℕ) ≠ 0)).trans u.P_bounds.1
lemma LP : u.L ≤ u.P := u.LX.trans u.XP

lemma LpowX {n : ℕ} (hn : n ≤ 10^40) : u.L ^ n ≤ u.X := by
  simpa only [rbase_L, rbase_X] using u.rbase.LpowX hn
lemma LpowP {n : ℕ} (hn : n ≤ 10^40) : u.L ^ n ≤ u.P := (u.LpowX hn).trans u.XP
lemma coefLN {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 1e95) : c * u.L ^ i ≤ u.L ^ j := by
  simpa only [rbase_L] using u.rbase.coefLN h hc
lemma coefX {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 1e95) : c * u.X ^ i ≤ u.X ^ j := by
  simpa only [rbase_X] using u.rbase.coefX h hc
lemma coefP {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 1e95) : c * u.P ^ i ≤ u.P ^ j := by
  simpa only [rbig_P] using u.rbig.coefP h hc
lemma divP {i j : ℕ} {c : ℝ} (h : j < i) (hc : c ≤ 1e95) : c / u.P ^ i ≤ 1 / u.P ^ j := by
  simpa only [rbig_P] using u.rbig.divP h hc
end Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
end
end
