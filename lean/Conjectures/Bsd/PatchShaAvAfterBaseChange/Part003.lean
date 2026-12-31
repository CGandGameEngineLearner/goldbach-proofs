import Conjectures.Bsd.ShaAvCoarseApproximation
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part002
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M11aSpecGlue
-- SPDX-License-Identifier: Apache-2.0

-- RawBridge
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the faithful base-change Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/

/- Modified from ShaAvArenaV2BridgeNoSimpleBad.M11bBridgeNoSimpleBad,
   importing M11aSpecGlue and using only finite packets. -/
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.Bridge

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvBridgeV1 Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvBridgeV1.SF Conjectures.Bsd.ShaAvBridgeV1.Metric
open Filter Real Module
local instance nfMetricKitBc : MetricKit := Conjectures.Bsd.ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond
local instance nfArchKitBc : ArchTorusKit := Conjectures.Bsd.ShaAvTorusV1.archTorusKit_uncond
local instance nfTorKitBc : TorusKit := Conjectures.Bsd.ShaAvTorusV1.torusKit_uncond

local instance (priority := low) avAddLocalBc (X : AV) : AddCommGroup X.pts := X.add
local instance (priority := low) avFinLocalBc (X : AV) : Fintype X.ι := X.fin

/-! ## Elementary ParamV power bounds -/

section ParamBounds
variable (u : ParamV)

private lemma real_pow_pos' {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < x ^ n := pow_pos hx n

private lemma real_pow_le_pow_right' {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (h : m ≤ n) :
    x ^ m ≤ x ^ n := pow_le_pow_right₀ hx h

private lemma real_pow_add' {x : ℝ} (_hx : 0 < x) (m n : ℕ) :
    x ^ (m + n) = x ^ m * x ^ n := pow_add x m n

private lemma real_pow_mul' {x : ℝ} (_hx : 0 < x) (m n : ℕ) :
    x ^ (m * n) = (x ^ m) ^ n := pow_mul x m n

lemma pv_t_ge_100Bc : 100 ≤ u.t := by
  have h1 : (100 : ℝ) ≤ Real.exp 1e100 := by
    have := Real.add_one_le_exp (1e100 : ℝ); linarith
  have h2 : (100 : ℝ) ≤ (u.t : ℝ) := h1.trans u.base.t_big
  exact_mod_cast h2

lemma pv_X_ge_16Bc : (16 : ℝ) ≤ u.X := by
  have ht : 4 ≤ u.t := le_trans (by decide : 4 ≤ 100) (pv_t_ge_100Bc u)
  have hr : 2 ^ 4 ≤ u.r := Nat.pow_le_pow_right (by decide) ht
  change (16 : ℝ) ≤ (u.r : ℝ)
  exact_mod_cast hr

lemma pv_X_ge_2Bc : (2 : ℝ) ≤ u.X := by linarith [pv_X_ge_16Bc u]

lemma pv_P_eq_XBc : u.P = u.X ^ (100 * (1 + u.dim)) := pv_P_eq u

lemma pv_X_pow_100_le_PBc : u.X ^ 100 ≤ u.P := by
  rw [pv_P_eq_XBc]
  exact real_pow_le_pow_right' (by linarith [pv_X_ge_2Bc u]) (Nat.le_mul_of_pos_right 100 (by omega))

lemma pv_P_ge_16Bc : (16 : ℝ) ≤ u.P := by
  have h1 : u.X ≤ u.X ^ 100 := by
    simpa [pow_one] using real_pow_le_pow_right' (by linarith [pv_X_ge_2Bc u]) (by decide : 1 ≤ 100)
  linarith [pv_X_ge_16Bc u, pv_X_pow_100_le_PBc u]

lemma pv_P_ge_2Bc : (2 : ℝ) ≤ u.P := by linarith [pv_P_ge_16Bc u]
lemma pv_P_ge_1Bc : (1 : ℝ) ≤ u.P := by linarith [pv_P_ge_16Bc u]

lemma pv_d_realBc : (u.d : ℝ) = u.P ^ 100 := by
  change ((2 ^ (10000 * u.big.t) : ℕ) : ℝ) = (u.big.X ^ 100) ^ 100
  rw [← pow_mul]
  have hr : ((2 ^ u.big.t : ℕ) : ℝ) = u.big.X := rfl
  rw [← hr, ← Nat.cast_pow, ← pow_mul]
  congr 2; ring

lemma pv_W_realBc : (u.W : ℝ) = u.P ^ 60001 := by
  change ((2 ^ (6000100 * u.big.t) : ℕ) : ℝ) = (u.big.X ^ 100) ^ 60001
  rw [← pow_mul]
  have hr : ((2 ^ u.big.t : ℕ) : ℝ) = u.big.X := rfl
  rw [← hr, ← Nat.cast_pow, ← pow_mul]
  congr 2; ring

lemma pv_D_realBc : (u.D : ℝ) = u.P ^ Param.B := by
  change ((2 ^ (100 * Param.B * u.big.t) : ℕ) : ℝ) = (u.big.X ^ 100) ^ Param.B
  rw [← pow_mul]
  have hr : ((2 ^ u.big.t : ℕ) : ℝ) = u.big.X := rfl
  rw [← hr, ← Nat.cast_pow, ← pow_mul]
  congr 2; ring

private lemma pv_P_pos' (u : ParamV) : 0 < u.P := by
  rw [pv_P_eq_XBc]; exact pow_pos (pv_X_pos u) _

set_option maxRecDepth 4096 in
lemma pv_f_posBc : 0 < u.f :=
  div_pos (real_pow_pos' (pv_X_pos u) 60) (pv_P_pos' u)

set_option maxRecDepth 4096 in
lemma pv_d_le_P_101Bc : (u.d : ℝ) + 1 ≤ u.P ^ 101 := by
  have hP := pv_P_pos' u
  have h2 := pv_P_ge_2Bc u
  rw [pv_d_realBc, real_pow_add' hP 100 1, pow_one]
  have h1 : (1 : ℝ) ≤ u.P ^ 100 := by
    simpa [pow_zero] using real_pow_le_pow_right' (pv_P_ge_1Bc u) (Nat.zero_le 100)
  nlinarith

set_option maxRecDepth 4096 in
lemma pv_bits_boundBc {c : ℤ} (hc : |c| ≤ (u.W : ℤ)) :
    (c : ℝ) ^ 2 * (u.P ^ 2 / (u.D : ℝ) ^ 2) ≤ 1 / (u.D : ℝ) := by
  have hP := pv_P_pos' u
  have hD : (0 : ℝ) < u.D := by exact_mod_cast pv_D_pos u
  have hc2 : (c : ℝ) ^ 2 ≤ (u.W : ℝ) ^ 2 := by
    rw [← sq_abs (c : ℝ)]
    have hca : |(c : ℝ)| ≤ (u.W : ℝ) := by exact_mod_cast hc
    exact pow_le_pow_left₀ (abs_nonneg _) hca 2
  calc (c : ℝ) ^ 2 * (u.P ^ 2 / (u.D : ℝ) ^ 2)
      ≤ (u.W : ℝ) ^ 2 * (u.P ^ 2 / (u.D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hc2 (by positivity)
    _ = (u.P ^ 60001) ^ 2 * u.P ^ 2 / (u.D : ℝ) ^ 2 := by rw [pv_W_realBc]; ring
    _ = u.P ^ 120004 / (u.D : ℝ) ^ 2 := by
        rw [← real_pow_mul' hP 60001 2, ← real_pow_add' hP]
    _ ≤ (u.D : ℝ) / (u.D : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        rw [pv_D_realBc]
        exact pow_le_pow_right₀ (pv_P_ge_1Bc u) (by unfold Param.B; norm_num)
    _ = 1 / (u.D : ℝ) := by field_simp [hD.ne']

set_option maxRecDepth 4096 in
lemma pv_vertical_boundBc : (u.d : ℝ) * (1 / (u.D : ℝ)) ≤ 1 := by
  have hD : (0 : ℝ) < u.D := by exact_mod_cast pv_D_pos u
  rw [mul_one_div, div_le_one hD, pv_d_realBc, pv_D_realBc]
  exact pow_le_pow_right₀ (pv_P_ge_1Bc u) (by unfold Param.B; norm_num)

set_option maxRecDepth 4096 in
lemma pv_allowance_none_boundBc : 2 * (1 + u.X ^ 20) ≤ u.X ^ 22 := by
  have hx := pv_X_pos u
  have hx2 := pv_X_ge_2Bc u
  have h1 : (1 : ℝ) ≤ u.X ^ 20 := by
    simpa [pow_zero] using real_pow_le_pow_right' (by linarith : (1 : ℝ) ≤ u.X) (Nat.zero_le 20)
  have h4 : (4 : ℝ) ≤ u.X ^ 2 := by nlinarith
  rw [show (22 : ℕ) = 20 + 2 by decide, real_pow_add' hx 20 2]
  nlinarith

private lemma pv_allowance_some_aux {P D : ℝ} {b n : ℕ} (hb : b = n + n) (hn : 1 ≤ n)
    (hP : 0 < P) (hP16 : 16 ≤ P) (hD : 0 < D) (hDP : D = P ^ b) :
    2 * (1 / D + 1 / D) ≤ 1 / P ^ n := by
  have hP1 : (0 : ℝ) < P ^ n := pow_pos hP n
  rw [show 2 * (1 / D + 1 / D) = 4 / D by ring, div_le_div_iff₀ hD hP1, one_mul, hDP, hb, pow_add]
  have h4 : (4 : ℝ) ≤ P ^ n := by
    have h1 : P ≤ P ^ n := by
      have h := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hn
      rwa [pow_one] at h
    linarith
  exact mul_le_mul_of_nonneg_right h4 hP1.le

set_option maxRecDepth 4096 in
lemma pv_allowance_some_boundBc : 2 * (1 / (u.D : ℝ) + 1 / (u.D : ℝ)) ≤ 1 / u.P ^ 100000000 := by
  have h := @pv_allowance_some_aux u.P (u.D : ℝ) Param.B 100000000
    (by unfold Param.B; norm_num) (by omega)
    (pv_P_pos' u) (pv_P_ge_16Bc u) (by exact_mod_cast pv_D_pos u) (pv_D_realBc u)
  exact h

private lemma pv_pay_aux {P : ℝ} (hP16 : 16 ≤ P) {q : ℕ} (hq : 2 ≤ q) :
    2 * (Real.log q + P ^ 110) ≤ P ^ 111 * (Real.log q / 2) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogq : (1 / 2 : ℝ) ≤ Real.log q :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  have h110 : (1 : ℝ) ≤ P ^ 110 := one_le_pow₀ (by linarith)
  have hterm1 : Real.log q ≤ Real.log q * P ^ 110 :=
    le_mul_of_one_le_right (by linarith) h110
  have hterm2 : P ^ 110 ≤ 2 * (Real.log q * P ^ 110) := by
    have := mul_le_mul_of_nonneg_right hlogq (by linarith : 0 ≤ P ^ 110)
    linarith
  have hsum : 2 * (Real.log q + P ^ 110) ≤ 6 * (Real.log q * P ^ 110) := by linarith
  have hrhs : 6 * (Real.log q * P ^ 110) ≤ P ^ 111 * (Real.log q / 2) := by
    rw [show (111 : ℕ) = 110 + 1 by decide, pow_add, pow_one]
    have hnn : 0 ≤ Real.log q * P ^ 110 := mul_nonneg (by linarith) (by linarith)
    calc 6 * (Real.log q * P ^ 110)
        ≤ (P / 2) * (Real.log q * P ^ 110) := mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = P ^ 110 * P * (Real.log q / 2) := by ring
  exact hsum.trans hrhs

lemma pv_pay_boundBc {q : ℕ} (hq : 2 ≤ q) :
    2 * (Real.log q + u.P ^ 110) ≤ u.P ^ 111 * (Real.log q / 2) :=
  pv_pay_aux (pv_P_ge_16Bc u) hq

set_option maxRecDepth 4096 in
lemma pv_light_boundBc : u.P ^ 111 * (((u.d : ℝ) + 1) * u.P ^ 900) ≤ u.P ^ Param.A := by
  have hP := pv_P_pos' u
  have hle : u.P ^ 111 * (((u.d : ℝ) + 1) * u.P ^ 900) ≤ u.P ^ 111 * (u.P ^ 101 * u.P ^ 900) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pv_d_le_P_101Bc u) (pow_nonneg hP.le 900))
      (pow_nonneg hP.le 111)
  have heq : u.P ^ 111 * (u.P ^ 101 * u.P ^ 900) = u.P ^ 1112 := by
    rw [← pow_add, ← pow_add]
  exact hle.trans (heq.trans_le (pow_le_pow_right₀ (pv_P_ge_1Bc u) (by unfold Param.A; norm_num)))

set_option maxRecDepth 4096 in
lemma pv_event_bound1Bc : (2 * u.P / u.X ^ 60)⁻¹ ≤ u.f - (u.P ^ 100)⁻¹ := by
  have hP := pv_P_pos' u
  have hx60 := real_pow_pos' (pv_X_pos u) 60
  have hf := pv_f_posBc u
  have heq : (2 * u.P / u.X ^ 60)⁻¹ = u.f / 2 := by
    unfold ParamV.f; field_simp [hP.ne', hx60.ne']
  rw [heq]
  have hle : (u.P ^ 100)⁻¹ ≤ u.f / 2 := by
    unfold ParamV.f
    rw [show u.X ^ 60 / u.P / 2 = u.X ^ 60 / (2 * u.P) by ring,
      inv_eq_one_div, div_le_div_iff₀ (real_pow_pos' hP 100) (by positivity), one_mul]
    have hxp : u.X ^ 60 ≤ u.P :=
      (real_pow_le_pow_right' (by linarith [pv_X_ge_2Bc u]) (by decide : 60 ≤ 100)).trans
        (pv_X_pow_100_le_PBc u)
    have h2P : 2 * u.P ≤ u.P ^ 2 := by nlinarith [pv_P_ge_2Bc u]
    have hP99 : u.P ^ 2 * u.P ≤ u.P ^ 100 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (pv_P_ge_1Bc u) (by decide : 3 ≤ 100)
    calc 2 * u.P ≤ u.P ^ 2 := h2P
      _ ≤ u.P ^ 2 * u.P := le_mul_of_one_le_right (sq_nonneg _) (pv_P_ge_1Bc u)
      _ ≤ u.P ^ 100 := hP99
      _ ≤ u.X ^ 60 * u.P ^ 100 := le_mul_of_one_le_left (real_pow_pos' hP 100).le (by
          simpa [pow_zero] using real_pow_le_pow_right' (by linarith [pv_X_ge_2Bc u]) (Nat.zero_le 60))
  linarith

set_option maxRecDepth 4096 in
lemma pv_event_bound2Bc : (u.P ^ 100)⁻¹ ≤ 1 / u.X := by
  have hP := pv_P_pos' u
  have hx := pv_X_pos u
  have hx1 : (1 : ℝ) ≤ u.X := by linarith [pv_X_ge_2Bc u]
  rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hP 100) hx, one_mul, one_mul]
  have hXP : u.X ≤ u.P := by
    have h1 : u.X ≤ u.X ^ 100 := by
      have h := pow_le_pow_right₀ hx1 (by decide : 1 ≤ 100)
      rwa [pow_one] at h
    exact h1.trans (pv_X_pow_100_le_PBc u)
  have hPP : u.P ≤ u.P ^ 100 := by
    have h := pow_le_pow_right₀ (pv_P_ge_1Bc u) (by decide : 1 ≤ 100)
    rwa [pow_one] at h
  exact hXP.trans hPP

private lemma pv_input_hard_aux {P : ℝ} (hP : 0 < P) (hP2 : 2 ≤ P)
    {d M : ℕ} (hd : (d : ℝ) = P ^ 100) (hm : 0 < M) (hlo : 2 * P ^ 101 ≤ Real.log M)
    {c : ℤ} (hc : c ≠ 0) (hcb : |c| < 2 ^ d) :
    Real.exp (P ^ 101) ≤ (M : ℝ) / (c.natAbs : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hm
  have hcp : (0 : ℝ) < c.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hc
  have hc_le : (c.natAbs : ℝ) ≤ Real.exp (P ^ 100) := by
    have h1 : (c.natAbs : ℝ) ≤ (2 : ℝ) ^ d := by
      have : (c.natAbs : ℤ) ≤ 2 ^ d := by
        rw [← Int.abs_eq_natAbs]; exact hcb.le
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [h2] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [hd]
    exact mul_le_of_le_one_right (pow_nonneg hP.le 100) hlog2
  rw [le_div_iff₀ hcp]
  calc Real.exp (P ^ 101) * (c.natAbs : ℝ)
      ≤ Real.exp (P ^ 101) * Real.exp (P ^ 100) :=
        mul_le_mul_of_nonneg_left hc_le (Real.exp_pos _).le
    _ = Real.exp (P ^ 101 + P ^ 100) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * P ^ 101) := by
        apply Real.exp_le_exp.mpr
        have h100 : P ^ 100 ≤ P ^ 101 :=
          pow_le_pow_right₀ (by linarith) (by decide : 100 ≤ 101)
        linarith
    _ ≤ Real.exp (Real.log M) := Real.exp_le_exp.mpr hlo
    _ = (M : ℝ) := Real.exp_log hMp

set_option maxRecDepth 4096 in
lemma pv_input_hard_boundBc {M : ℕ} (hm : 0 < M) (hlo : 2 * u.P ^ 101 ≤ Real.log M)
    {c : ℤ} (hc : c ≠ 0) (hcb : |c| < 2 ^ u.d) :
    Real.exp (u.P ^ 101) ≤ (M : ℝ) / (c.natAbs : ℝ) :=
  pv_input_hard_aux (pv_P_pos' u) (pv_P_ge_2Bc u) (pv_d_realBc u) hm hlo hc hcb

end ParamBounds

/-! ## Bridge.Plane -/

section Plane
open scoped Classical

variable {X : AV} {K L : Amb}

private def planeLine (j : X.ι) (s : X.ι → ℂ) : X.ι → ℂ :=
  letI : AddCommGroup X.pts := X.add
  letI := X.fin
  s + Pi.single j (1 - s ⬝ᵥ X.coord 0)

private lemma planeLine_pole {j : X.ι} (hj : letI : AddCommGroup X.pts := X.add; X.coord 0 j = 1)
    (hx : letI : AddCommGroup X.pts := X.add; X.toPV.Rat K 0)
    (s : X.ι → ℂ) (hj' : s j = 0)
    (hs : ∀ i, s i ∈ K) (hb : ∀ (w : World) i, w.v (s i) ≤ 1) :
    MX.Pole X K (planeLine j s) := by
  let : AddCommGroup X.pts := X.add
  let := X.fin
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [planeLine, Pi.add_apply, Pi.single_apply]
    refine K.add_mem (hs _) ?_
    split
    · exact K.sub_mem K.one_mem (K.sum_mem fun k _ => K.mul_mem (hs k) (hx k))
    · exact K.zero_mem
  · rw [planeLine, add_dotProduct, single_dotProduct, hj, mul_one]; ring
  · intro w i
    have card : (1 : ℝ) ≤ (Fintype.card X.ι : ℝ) := by
      have : Nonempty X.ι := ⟨j⟩
      exact_mod_cast Fintype.card_pos (α := X.ι)
    have hd : w.v (s ⬝ᵥ X.coord 0) ≤ w.loss (Fintype.card X.ι) * X.toPV.size w 0 := by
      rw [← Finset.card_univ]
      refine v_sum w _ _ (pv_size_pos X.toPV w 0).le ?_
      intro k _
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.v.nonneg _) (hb w k)).trans (pv_le_size X.toPV w 0 k)
    rw [planeLine, Pi.add_apply, Pi.single_apply]
    split
    · next he =>
        rw [he, hj', zero_add]
        refine (v_sub w _ _).trans ?_
        rw [show w.loss (2 * (Fintype.card X.ι : ℝ)) =
          w.loss 2 * w.loss (Fintype.card X.ι) by cases w <;> simp [World.loss], mul_assoc]
        refine mul_le_mul_of_nonneg_left (max_le ?_ hd) (loss_nonneg w (by norm_num))
        rw [map_one]
        exact one_le_mul_of_one_le_of_one_le (loss_one_le w card) (pv_one_le_size X.toPV w 0)
    · rw [add_zero]
      exact (hb w i).trans (by
        cases w with
        | inf _ =>
          change 1 ≤ (2 * (Fintype.card X.ι : ℝ)) * X.toPV.size _ 0
          exact one_le_mul_of_one_le_of_one_le (by linarith) (pv_one_le_size X.toPV _ 0)
        | fin _ =>
          change 1 ≤ 1 * X.toPV.size _ 0
          simpa using pv_one_le_size X.toPV _ 0)

private def planeColors (j : X.ι) (x : X.pts) : Option X.ι → ℂ
  | none => X.coord x j
  | some i => letI : AddCommGroup X.pts := X.add; X.coord x i - X.coord 0 i * X.coord x j

private lemma planePalette {j : X.ι} {x : X.pts}
    (hz : letI : AddCommGroup X.pts := X.add; X.toPV.Rat K 0) (hx : X.toPV.Rat K x) :
    ∀ i, planeColors j x i ∈ K
  | none => hx j
  | some i => K.sub_mem (hx i) (K.mul_mem (hz i) (hx j))

private def planeDegree (X : AV) : Option X.ι → ℕ :=
  letI := X.fin
  fun
  | none => 0
  | some i => (Fintype.equivFin _ i).val + 1

private def planeCoeff (j : X.ι) (ζ : ℂ) (i : X.ι) : ℂ :=
  if i = j then 0 else ζ ^ planeDegree X (some i)

private lemma eval_planeLine {j : X.ι}
    (hj : letI : AddCommGroup X.pts := X.add; X.coord 0 j = 1) (x : X.pts) (ζ : ℂ) :
    letI := X.fin
    planeLine j (planeCoeff j ζ) ⬝ᵥ X.coord x = ∑ i, ζ ^ planeDegree X i * planeColors j x i := by
  let : AddCommGroup X.pts := X.add
  let := X.fin
  rw [planeLine, add_dotProduct, single_dotProduct, Fintype.sum_option,
    planeDegree, pow_zero, one_mul, planeColors, sub_mul, one_mul,
    ← add_sub_assoc, add_sub_right_comm, add_comm]
  congr 1
  unfold dotProduct
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_sub, planeColors, planeCoeff]
  split
  · next h => simp [h, hj]
  · rfl

private lemma plane_size_le {j : X.ι} {x : X.pts}
    {w : World} [Ultra w.v] {r : ℝ}
    (hz : letI : AddCommGroup X.pts := X.add; X.toPV.size w 0 ≤ 1)
    (h : ∀ i, w.v (planeColors j x i) ≤ r) :
    X.toPV.size w x ≤ r := by
  let : AddCommGroup X.pts := X.add
  let := X.fin
  have : Nonempty X.ι := ⟨j⟩
  refine sup_le_of_nonempty w fun i => ?_
  have eq : X.coord x i = planeColors j x (some i) + X.coord 0 i * planeColors j x none :=
    (sub_add_cancel ..).symm
  rw [eq]
  refine (v_add w _ _).trans ?_
  rw [loss_ultra w, one_mul, map_mul]
  exact max_le (h _) ((mul_le_of_le_one_left (w.v.nonneg _)
    ((pv_le_size X.toPV w 0 i).trans hz)).trans (h none))

lemma planeBc [NumberField L] [IsGalois ℚ L] (d : X.Defined L)
    (T : Finset Nat.Primes) (Z : Set X.pts) (hf : Z.Finite)
    (hr : ∀ x ∈ Z, X.toPV.Rat L x) (n : ℕ) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (b : X.ι → ℂ),
      L ≤ K ∧ MX.Pole X K b ∧ (∀ q ∈ T, SF.Spec.Calm L K q) ∧
      ∀ q, q ∈ T ∨ ¬ Unram K q → ∀ e : Pad q,
        letI : Fact q.val.Prime := ⟨q.property⟩
        LargeResidue K e n ∧
        (letI : AddCommGroup X.pts := X.add; letI := X.fin; X.toPV.size (.fin e) 0 ≤ 1 → ∀ x ∈ Z,
          X.toPV.size (.fin e) x ≤ (World.fin e).v (b ⬝ᵥ X.coord x)) := by
  let : AddCommGroup X.pts := X.add
  let := X.fin
  obtain ⟨j, hj, _⟩ := X.normalized 0
  have inj : Function.Injective (planeDegree X) := by
    rintro (_ | i) (_ | k) h
    · rfl
    · simp [planeDegree] at h
    · simp [planeDegree] at h
    · simp [planeDegree] at h
      exact congrArg some ((@Fintype.equivFin X.ι X.fin).injective (Fin.ext h))
  obtain ⟨K, _, _, ζ, le, mem, ⟨m, hm, eq⟩, calm, hv⟩ :=
    pole T _ (hf.image (planeColors j))
      (by rintro _ ⟨x, hx, rfl⟩; exact planePalette (av_defined_rat_zero X d) (hr _ hx)) _ inj n
  refine ⟨K, inferInstance, inferInstance, planeLine j (planeCoeff j ζ), le, ?_, calm, ?_⟩
  · refine planeLine_pole hj (fun i => le (av_defined_rat_zero X d i)) _
      (by simp [planeCoeff]) ?_ ?_
    · intro i
      unfold planeCoeff
      split
      · exact K.zero_mem
      · exact pow_mem mem _
    · intro w i
      have : w.v ζ ≤ 1 := by
        apply le_of_pow_le_pow_left₀ hm.ne' zero_le_one
        rw [← map_pow, eq, map_one, one_pow]
      unfold planeCoeff
      split
      · simp
      · rw [map_pow]
        exact pow_le_one₀ (w.v.nonneg _) this
  · intro q hq e
    have : Fact q.val.Prime := ⟨q.property⟩
    have : Ultra (World.fin e).v := ultra_fin e
    obtain ⟨hl, ha⟩ := hv q hq e
    refine ⟨hl, fun hz x hx => plane_size_le (j := j) hz fun i => ?_⟩
    rw [eval_planeLine hj]
    exact ha _ ⟨x, hx, rfl⟩ i

end Plane

/-! ## Bridge.Catalog -/

section CatalogBc

/-- Metric and height facts used below, in addition to MetricKit. -/
structure FactsBc (X : AV) : Prop where
  move : ∀ {q} (e e' : Pad q) {g : AutC}, X.Stable g →
    (letI : Fact q.val.Prime := ⟨q.property⟩; ∀ z, ‖e' (g z)‖ = ‖e z‖) → ∀ x y,
    X.toPV.chord (.fin e') (X.toPV.act g x) (X.toPV.act g y) = X.toPV.chord (.fin e) x y
  inertia : ∀ {q} (e : Pad q) {x g}, X.toPV.Rat alg x → X.Stable g → g ∈ SF.inertia e →
    X.toPV.chord (.fin e) (X.toPV.act g x) x < 1
  zero : letI : AddCommGroup X.pts := X.add; X.height 0 = 0
  act : ∀ {g x}, X.Stable g → X.toPV.Rat alg x → X.height (X.toPV.act g x) = X.height x
  sub : ∀ {x y}, X.toPV.Rat alg x → X.toPV.Rat alg y →
    letI : AddCommGroup X.pts := X.add; X.height (x - y) ≤ 2 * (X.height x + X.height y)
  tors : ∀ {x y} (n : ℕ), X.toPV.Rat alg x → X.toPV.Rat alg y → 0 < n →
    letI : AddCommGroup X.pts := X.add; n • y = 0 → X.height (x + y) = X.height x
  zsmul : ∀ (c : ℤ) {x}, X.toPV.Rat alg x →
    letI : AddCommGroup X.pts := X.add; X.height (c • x) = (c : ℝ) ^ 2 * X.height x
  sum : ∀ {d : ℕ} {x : Fin d → X.pts}, (∀ i, X.toPV.Rat alg (x i)) →
    letI : AddCommGroup X.pts := X.add; X.height (∑ i, x i) ≤ d * ∑ i, X.height (x i)

abbrev MarkBc (X : AV) (u : ParamV) :=
  letI : AddCommGroup X.pts := X.add; pΓ u ≃+ X.torsion u.D

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : MarkBc X u}

def markBc (m : MarkBc X u) :
    letI : AddCommGroup X.pts := X.add; pΓ u →+ X.pts :=
  letI : AddCommGroup X.pts := X.add
  (X.torsion u.D).subtype.comp m.toAddMonoidHom

lemma mark_torsBc (m : MarkBc X u) (t : pΓ u) :
    letI : AddCommGroup X.pts := X.add; u.D • markBc m t = 0 :=
  (m t).2

structure GoodBc (X : AV) (F : Amb) [NumberField F] (q : Nat.Primes) : Prop where
  odd : q.val ≠ 2
  slack : ∀ e : Pad q, X.slack.toFun (.fin e) = 1
  unram : Unram F q

def nearBc (X : AV) (e : Pad p) : @AddSubgroup X.pts X.add.toAddGroup :=
  letI : AddCommGroup X.pts := X.add
  haveI : Ultra (World.fin e).v := ultra_fin e
  { carrier := {x | (⨆ z : X.pts, X.toPV.chord (.fin e) (x + z) z) < 1},
    zero_mem' := by
      have : ∀ z : X.pts, X.toPV.chord (.fin e) (0 + z) z = 0 := fun z => by
        rw [zero_add, pv_chord_self]
      change (⨆ z : X.pts, X.toPV.chord (.fin e) (0 + z) z) < 1
      simp_rw [this]
      rw [ciSup_const]
      exact zero_lt_one,
    neg_mem' := fun {x} hx => by
      have heq : (⨆ z : X.pts, X.toPV.chord (.fin e) (-x + z) z) =
          ⨆ z : X.pts, X.toPV.chord (.fin e) (x + z) z := by
        refine le_antisymm ?_ ?_
        · refine ciSup_le fun z => ?_
          rw [pv_chord_comm]
          have := le_ciSup (f := fun z' : X.pts => X.toPV.chord (.fin e) (x + z') z')
            ⟨1, Set.forall_mem_range.mpr fun _ => by simpa [loss_ultra] using pv_chord_le X.toPV (.fin e) _ _⟩ (-x + z)
          rwa [show x + (-x + z) = z by abel] at this
        · refine ciSup_le fun z => ?_
          rw [pv_chord_comm]
          have := le_ciSup (f := fun z' : X.pts => X.toPV.chord (.fin e) (-x + z') z')
            ⟨1, Set.forall_mem_range.mpr fun _ => by simpa [loss_ultra] using pv_chord_le X.toPV (.fin e) _ _⟩ (x + z)
          rwa [show -x + (x + z) = z by abel] at this
      change (⨆ z : X.pts, X.toPV.chord (.fin e) (-x + z) z) < 1
      rw [heq]; exact hx, add_mem' := fun {x y} hx hy => by
      have hbd : ∀ w : X.pts, (⨆ z : X.pts, X.toPV.chord (.fin e) (w + z) z) ≤ 1 := fun w =>
        ciSup_le fun z => by simpa [loss_ultra] using pv_chord_le X.toPV (.fin e) _ _
      have hbdd : ∀ w : X.pts, BddAbove (Set.range fun z : X.pts => X.toPV.chord (.fin e) (w + z) z) :=
        fun w => ⟨1, Set.forall_mem_range.mpr fun _ => by simpa [loss_ultra] using pv_chord_le X.toPV (.fin e) _ _⟩
      have hle : (⨆ z : X.pts, X.toPV.chord (.fin e) (x + y + z) z) ≤
          max (⨆ z : X.pts, X.toPV.chord (.fin e) (x + z) z)
              (⨆ z : X.pts, X.toPV.chord (.fin e) (y + z) z) := by
        refine ciSup_le fun z => ?_
        calc X.toPV.chord (.fin e) (x + y + z) z
            ≤ max (X.toPV.chord (.fin e) (x + (y + z)) (y + z))
                  (X.toPV.chord (.fin e) (y + z) z) := by
                rw [add_assoc]; exact pv_chord_triangle_ultra X.toPV (.fin e) _ (y + z) _
          _ ≤ max (⨆ z' : X.pts, X.toPV.chord (.fin e) (x + z') z')
                  (⨆ z' : X.pts, X.toPV.chord (.fin e) (y + z') z') :=
                max_le_max (le_ciSup (hbdd x) (y + z)) (le_ciSup (hbdd y) z)
      exact hle.trans_lt (max_lt hx hy) }

def redBc (e : Pad p) :
    letI : AddCommGroup X.pts := X.add
    X.pts →+ (X.pts ⧸ nearBc X e) :=
  letI : AddCommGroup X.pts := X.add
  QuotientAddGroup.mk' (nearBc X e)

private lemma chord_add_right_good [X.Algebraic] [X.Standard]
    {e : Pad p} (hs : X.slack.toFun (.fin e) = 1) (x y z : X.pts) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.chord (.fin e) (x + z) (y + z) = X.toPV.chord (.fin e) x y := by
  let : AddCommGroup X.pts := X.add
  apply le_antisymm
  · have h := (av_metricLaws X (.fin e)).add x z y z
    rw [hs, one_mul, pv_chord_self, max_eq_left (pv_chord_nonneg X.toPV (.fin e) x y)] at h
    exact h
  · have h := (av_metricLaws X (.fin e)).add (x + z) (-z) (y + z) (-z)
    rw [hs, one_mul, pv_chord_self, max_eq_left (pv_chord_nonneg X.toPV (.fin e) _ _), add_neg_cancel_right, add_neg_cancel_right] at h
    exact h

lemma red_eqBc [X.Algebraic] [X.Standard]
    {e : Pad p} (hs : X.slack.toFun (.fin e) = 1) (x y : X.pts) :
    redBc e x = redBc e y ↔ X.toPV.chord (.fin e) x y < 1 := by
  let : AddCommGroup X.pts := X.add
  rw [← sub_eq_zero, ← map_sub, redBc, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change (⨆ z : X.pts, X.toPV.chord (.fin e) ((x - y) + z) z) < 1 ↔ _
  have hconst : ∀ z : X.pts, X.toPV.chord (.fin e) ((x - y) + z) z = X.toPV.chord (.fin e) x y := by
    intro z
    have h1 := chord_add_right_good hs (x - y) 0 z
    rw [zero_add] at h1
    have h2 := chord_add_right_good hs (x - y) 0 y
    rw [sub_add_cancel, zero_add] at h2
    exact h1.trans h2.symm
  simp [hconst]

/-- Reduction after subtracting the local center. -/
def StampBc (m : MarkBc X u) (e : Pad p) (T : @Twist F X.pts X.add (X.auto d))
    (x : X.pts) (t : pΓ u) : Prop :=
  letI : AddCommGroup X.pts := X.add
  redBc e (x - T.ctr e) = redBc e (markBc m t)

def RatesBc (p : Nat.Primes) (m : MarkBc X u) (T : @Twist F X.pts X.add (X.auto d))
    (L : Amb) [NumberField L] (x : X.pts) : Requests u → Prop
  | .inl _ => Often L (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ t, @StampBc X F d u p m e T x t)
  | .inr j => ∀ ℓ, Often L u.f (fun e : Pad p => @StampBc X F d u p m e T x (j.shift ℓ))

def targetHeightBc : Requests u → ℝ
  | .inl _ => u.P ^ 2 / (u.D : ℝ) ^ 2
  | .inr _ => u.X ^ 20

/-- All requests and responses. -/
structure CatalogBc (d : X.Defined F) (S : Finset Nat.Primes) (p : Nat.Primes) (m : MarkBc X u) where
  T : @Twist F X.pts X.add (X.auto d)
  period : ℕ
  timing : Timing S u p period
  killed : @Twist.Killed F X.pts X.add (X.auto d) T period
  L : Requests u → Amb
  nf : ∀ i, NumberField (L i)
  point : Requests u → X.pts
  fine (i) : @Approx.Fine X F d S u p (@twistScale F X.pts X.add (X.auto d) T (scale i)) (L i) (nf i) (point i)
  bound (i) : X.height (point i) ≤ targetHeightBc i
  rates (i) : @RatesBc X F d u p m (@twistScale F X.pts X.add (X.auto d) T (scale i)) (L i) (nf i) (point i) i
  code : Encoding u

lemma catalogBc [X.Algebraic] [X.Standard]
    {T : @Twist F X.pts X.add (X.auto d)} {M : ℕ} (m : MarkBc X u)
    (ht : Timing S u p M) (hk : @Twist.Killed F X.pts X.add (X.auto d) T M)
    (hs : ∀ e : Pad p, X.slack.toFun (.fin e) = 1)
    (out : ∀ i : Requests u, @Approx.Output X F d S u p (@twistScale F X.pts X.add (X.auto d) T (scale i))) :
    Nonempty (CatalogBc d S p m) := by
  let : AddCommGroup X.pts := X.add
  have eq (e : Pad p) (T' : @Twist F X.pts X.add (X.auto d)) (x : X.pts) (t : pΓ u) :
      StampBc m e T' x t ↔ X.toPV.chord (.fin e) x (T'.ctr e + markBc m t) < 1 := by
    rw [StampBc, map_sub, sub_eq_iff_eq_add, ← map_add, red_eqBc (hs e), add_comm]
  have get (i : Requests u) :
      ∃ (L : Amb) (hL : NumberField L) (x : X.pts),
        @Approx.Fine X F d S u p (twistScale T (scale i)) L hL x ∧
        X.height x ≤ targetHeightBc i ∧
        @RatesBc X F d u p m (twistScale T (scale i)) L hL x i := by
    have hh := out i
    cases i with
    | inl i =>
      obtain ⟨L, hL, x, f, b, a⟩ := hh.1
      refine ⟨L, hL, x, f, b, often_imp (by let := hL; exact a) le_rfl ?_⟩
      rintro e ⟨τ, hτ, he⟩
      obtain ⟨t, ht⟩ := m.surjective ⟨_, hτ⟩
      refine ⟨t, ?_⟩
      rwa [eq, show markBc m t = τ from congrArg Subtype.val ht]
    | inr j =>
      obtain ⟨L, hL, x, f, b, a, c⟩ := hh.2 _ (mark_torsBc m j.τ)
      refine ⟨L, hL, x, f, b, ?_⟩
      rintro (_ | _)
      · simpa only [eq, Job.shift, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero] using a
      · simpa only [eq, Job.shift, ↓reduceIte] using c
  choose L nf x f b a using get
  exact ⟨⟨T, M, ht, hk, L, nf, x, f, b, a, (encoding u).some⟩⟩

namespace CatalogBc

variable (C : CatalogBc d S p m)

lemma source (i : Requests u) : @Source S u p (C.L i) (C.nf i) := by
  let : NumberField (C.L i) := C.nf i
  exact ⟨(C.fine i).unram, (C.fine i).logdeg, (C.fine i).disc, (C.fine i).exc⟩

def Holds (K : Amb) : Prop := ∀ i, C.L i ≤ K

lemma Holds.le {C : CatalogBc d S p m} {K : Amb} (h : C.Holds K) : F ≤ K := by
  let : NumberField (C.L (.inl ⟨0, pv_d_pos u⟩)) := C.nf _
  exact (C.fine (.inl ⟨0, pv_d_pos u⟩)).le.trans (h _)

lemma Holds.grid {C : CatalogBc d S p m} {K : Amb} (h : C.Holds K) (t : pΓ u) :
    X.toPV.Rat K (markBc m t) := by
  let : NumberField (C.L (.inl ⟨0, pv_d_pos u⟩)) := C.nf _
  exact fun k => h _ ((C.fine (.inl ⟨0, pv_d_pos u⟩)).grid _ (mark_torsBc _ _) k)

lemma Holds.fix {C : CatalogBc d S p m} {K : Amb} (h : C.Holds K) (t : pΓ u) :
    (X.auto d).Defined K (markBc m t) :=
  (av_auto_defined_of_le X d h.le).mpr (h.grid t)

end CatalogBc

/-! ## Bridge.Terms -/

def jobRestrictBc (j : Job u) : Option (Fin u.d) → Requests u
  | none => .inr j
  | some i => .inl i

namespace CatalogBc

variable (C : CatalogBc d S p m)

def twist (i : Requests u) : @Twist F X.pts X.add (X.auto d) :=
  letI : AddCommGroup X.pts := X.add
  twistScale C.T (scale i)

def ordinary (r : Row u) : @Term F X.pts X.add (X.auto d) :=
  letI : AddCommGroup X.pts := X.add
  { T := twistScale (C.twist (.inl r.i)) r.c
    hor := r.c • C.point (.inl r.i)
    ver := r.c • C.point (.inl r.i) + markBc m r.t }

def fekete (j : Job u) : @Term F X.pts X.add (X.auto d) :=
  letI : AddCommGroup X.pts := X.add
  { T := C.twist (.inr j)
    hor := C.point (.inr j)
    ver := ∑ i, j.edge i • C.point (.inl i) }

def terms (j : Job u) : pIndex u → @Term F X.pts X.add (X.auto d)
  | none => C.fekete j
  | some k => C.ordinary (C.code.row k)

lemma defined (i : Requests u) :
    letI : AddCommGroup X.pts := X.add
    (C.twist i).toAction.Defined (C.L i) (C.point i) := by
  let : AddCommGroup X.pts := X.add
  let : NumberField (C.L i) := C.nf i
  exact (C.fine i).defined

lemma ordinary_over (r : Row u) :
    letI : AddCommGroup X.pts := X.add
    (C.ordinary r).T.toAction.Defined (C.L (.inl r.i)) (C.ordinary r).hor := by
  let : AddCommGroup X.pts := X.add
  intro g hg
  simp only [ordinary, twistScale_act, C.defined _ g hg]

lemma over_terms (j : Job u) (k : pIndex u) :
    letI : AddCommGroup X.pts := X.add
    ∃ i, (C.terms j k).T.toAction.Defined (C.L (jobRestrictBc j i)) (C.terms j k).hor := by
  let : AddCommGroup X.pts := X.add
  cases k with
  | none => exact ⟨none, C.defined (.inr j)⟩
  | some k => exact ⟨some _, C.ordinary_over (C.code.row k)⟩

lemma killed_terms (j : Job u) (k : pIndex u) :
    @Twist.Killed F X.pts X.add (X.auto d) (C.terms j k).T C.period := by
  let : AddCommGroup X.pts := X.add
  cases k with
  | none => exact twistKilled_scale C.killed _
  | some _ => exact twistKilled_scale (twistKilled_scale C.killed _) _

lemma hor {K : Amb} (h : C.Holds K) (j : Job u) (k : pIndex u) :
    letI : AddCommGroup X.pts := X.add
    (C.terms j k).T.toAction.Defined K (C.terms j k).hor := by
  let : AddCommGroup X.pts := X.add
  obtain ⟨i, hd⟩ := C.over_terms j k
  let : NumberField (C.L (jobRestrictBc j i)) := C.nf _
  exact defined_mono hd (h _)

lemma ver {K : Amb} (h : C.Holds K) (j : Job u) (k : pIndex u) :
    letI : AddCommGroup X.pts := X.add
    (C.terms j k).T.toAction.Defined K (C.terms j k).ver := by
  let : AddCommGroup X.pts := X.add
  cases k with
  | none =>
    intro g hg
    have hsum : (X.auto d).act g (∑ i, j.edge i • C.point (.inl i)) =
        ∑ i, j.edge i • (X.auto d).act g (C.point (.inl i)) := by
      let f : X.pts →+ X.pts := GAction.actHom (X.auto d) g
      change f (∑ i, j.edge i • C.point (.inl i)) = ∑ i, j.edge i • f (C.point (.inl i))
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_zsmul f _ _
    simp only [terms, fekete, twist, twist_act_apply, hsum, twistScale_coc,
      scale, Sum.elim_inr, Job.weight, Finset.sum_smul, mul_smul,
      ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    let : NumberField (C.L (.inl i)) := C.nf _
    have he := C.defined (.inl i) g (Fixes.mono hg (h _))
    rwa [twist, twist_act_apply, twistScale_coc] at he
  | some k =>
    exact twist_defined_add_auto (C.hor h j (some k)) (h.fix _)

def Z : Set X.pts :=
  letI : AddCommGroup X.pts := X.add
  Set.range (markBc m) ∪ ⋃ (j : Job u) (k : pIndex u), Set.range (C.terms j k).arg

lemma full (x : X.pts) (hx : letI : AddCommGroup X.pts := X.add; u.D • x = 0) : x ∈ C.Z := by
  let : AddCommGroup X.pts := X.add
  obtain ⟨t, ht⟩ := m.surjective ⟨_, hx⟩
  exact .inl ⟨t, congrArg Subtype.val ht⟩

lemma mem {K : Amb} [NumberField K] (j : Job u) (k : pIndex u) (σ : Gal(K/ℚ)) :
    letI : AddCommGroup X.pts := X.add
    (C.terms j k).z σ ∈ C.Z := by
  let : AddCommGroup X.pts := X.add
  unfold Term.z
  split
  · exact .inr (Set.mem_iUnion₂.mpr ⟨j, k, _, rfl⟩)
  · exact C.full _ (smul_zero _)

lemma rat {K : Amb} [NumberField K] [IsGalois ℚ K] (h : C.Holds K) :
    ∀ z ∈ C.Z, X.toPV.Rat K z := by
  let : AddCommGroup X.pts := X.add
  rintro z (⟨t, rfl⟩ | hz)
  · exact h.grid t
  · obtain ⟨j, k, g, rfl⟩ := Set.mem_iUnion₂.mp hz
    exact (av_auto_defined_of_le X d h.le).mp
      ((C.terms j k).arg_defined (C.hor h j k) (C.ver h j k) g)

lemma finite : C.Z.Finite := by
  let : AddCommGroup X.pts := X.add
  have : Finite (Job u) := jobFinite u
  refine (Set.finite_range _).union
    (Set.finite_iUnion fun j => Set.finite_iUnion fun k => ?_)
  obtain ⟨i, hd⟩ := C.over_terms j k
  have : NumberField (C.L (jobRestrictBc j i)) := C.nf _
  apply ((smooth_finite_orbit (defined_smooth hd) F).image ((C.terms j k).ver - ·)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g⁻¹, (g⁻¹).property, rfl⟩, rfl⟩

section Heights
variable (facts : FactsBc X)
include facts

private lemma bits (i : Fin u.d) (c : ℤ) (hc : |c| ≤ (u.W : ℤ)) :
    letI : AddCommGroup X.pts := X.add
    X.height (c • C.point (.inl i)) ≤ 1 / (u.D : ℝ) := by
  let : AddCommGroup X.pts := X.add
  let : NumberField (C.L (.inl i)) := C.nf _
  rw [facts.zsmul _ (C.fine _).algebraic]
  calc (c : ℝ) ^ 2 * X.height (C.point (.inl i))
      ≤ (c : ℝ) ^ 2 * targetHeightBc (.inl i) :=
        mul_le_mul_of_nonneg_left (C.bound _) (sq_nonneg _)
    _ = (c : ℝ) ^ 2 * (u.P ^ 2 / (u.D : ℝ) ^ 2) := rfl
    _ ≤ 1 / (u.D : ℝ) := pv_bits_boundBc u hc

variable [NumberField F]

omit facts in
private lemma scaled_alg (i : Fin u.d) (c : ℤ) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.Rat alg (c • C.point (.inl i)) := by
  let : AddCommGroup X.pts := X.add
  let : NumberField (C.L (.inl i)) := C.nf _
  rw [← av_auto_smooth_iff X d]
  have hsm : (X.auto d).toAction.Smooth (C.point (.inl i)) :=
    (av_auto_smooth_iff X d).mpr (C.fine (.inl i)).algebraic
  obtain ⟨L, hL, hdef⟩ := hsm
  refine ⟨L, hL, fun g hg => ?_⟩
  change (X.auto d).act g (c • C.point (.inl i)) = c • C.point (.inl i)
  rw [gact_zsmul, hdef g hg]

set_option maxRecDepth 4096 in
private lemma vertical (j : Job u) : X.height (C.fekete j).ver ≤ 1 := by
  let : AddCommGroup X.pts := X.add
  simp only [fekete]
  refine (facts.sum fun i => C.scaled_alg i (j.edge i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun i _ => C.bits facts i _ ((j.valid.1 i).trans (by exact_mod_cast pv_W_pos u)))
      (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD : (0 : ℝ) < u.D := by exact_mod_cast pv_D_pos u
  rw [show (u.d : ℝ) * ((u.d : ℝ) * (1 / (u.D : ℝ))) = (u.d : ℝ) ^ 2 / (u.D : ℝ) by ring,
    div_le_one hD, pv_d_realBc, pv_D_realBc, ← pow_mul]
  exact pow_le_pow_right₀ (pv_P_ge_1Bc u) (by unfold Param.B; norm_num)

private lemma arg_height (t : @Term F X.pts X.add (X.auto d)) {n : ℕ} (hn : 0 < n)
    (k : @Twist.Killed F X.pts X.add (X.auto d) t.T n)
    (h : t.T.toAction.Smooth t.hor) (v : t.T.toAction.Smooth t.ver) (g : fixer F) :
    letI : AddCommGroup X.pts := X.add
    X.height (t.arg g) ≤ 2 * (X.height t.ver + X.height t.hor) := by
  let : AddCommGroup X.pts := X.add
  have rat {x : X.pts} (hx : t.T.toAction.Smooth x) : X.toPV.Rat alg x :=
    (av_auto_smooth_iff X d).mp ((twist_smooth_iff t.T).mp hx)
  refine (facts.sub (rat v) (rat (smooth_act h g⁻¹))).trans ?_
  rw [twist_act_apply, add_comm (t.T.coc _), facts.tors n
    ((av_auto_smooth_iff X d).mp (smooth_act ((twist_smooth_iff t.T).mp h) _))
    ((av_auto_smooth_iff X d).mp (twist_coc_smooth t.T _)) hn (k _),
    av_auto_act, facts.act (d (g⁻¹).property) (rat h)]

set_option maxRecDepth 4096 in
lemma height {K : Amb} [NumberField K] (h : C.Holds K) (j : Job u) (k : pIndex u) (σ : Gal(K/ℚ)) :
    letI : AddCommGroup X.pts := X.add
    X.height ((C.terms j k).z σ) ≤ pAllowance u k := by
  let : AddCommGroup X.pts := X.add
  unfold Term.z
  split
  · have hp : 0 < C.period := p.property.pos.trans_le C.timing.ple
    have : NumberField K := ‹NumberField K›
    refine (arg_height facts _ hp (C.killed_terms j k)
      (defined_smooth (C.hor h j k)) (defined_smooth (C.ver h j k)) _).trans ?_
    cases k with
    | none =>
      rw [terms, pAllowance]
      have hv := C.vertical facts j
      have hb : X.height (C.fekete j).hor ≤ u.X ^ 20 := C.bound (.inr j)
      linarith [pv_allowance_none_boundBc u]
    | some k =>
      simp only [terms, ordinary, pAllowance]
      rw [facts.tors _ (C.scaled_alg _ _) (fun i => le_alg K (h.grid _ i)) (pv_D_pos u) (mark_torsBc ..)]
      have hb := C.bits facts (C.code.row k).i _ (C.code.row k).bound
      linarith [pv_allowance_some_boundBc u]
  · rw [facts.zero]
    cases k <;> rw [pAllowance]
    · exact (real_pow_pos' (pv_X_pos u) 22).le
    · exact div_nonneg zero_le_one (pow_nonneg (pv_P_pos' u).le _)

end Heights
end CatalogBc
end CatalogBc

/-! ## Bridge.Stamps -/

section Stamps
variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : MarkBc X u}
variable {K : Amb} [NumberField K] {e : Pad p}
variable {T : @Twist F X.pts X.add (X.auto d)} {P : X.pts} {x : pΓ u}

lemma StampBc.scale (h : StampBc m e T P x) (n : ℤ) :
    letI : AddCommGroup X.pts := X.add
    StampBc m e (twistScale T n) (n • P) (n • x) := by
  let : AddCommGroup X.pts := X.add
  rw [StampBc] at h ⊢
  rw [twistScale_ctr, ← smul_sub, map_zsmul, h, map_zsmul, map_zsmul]

lemma StampBc.offset (h : StampBc m e T P x) (y : pΓ u) :
    letI : AddCommGroup X.pts := X.add
    StampBc m e T (P + markBc m y) (x + y) := by
  let : AddCommGroup X.pts := X.add
  rw [StampBc] at h ⊢
  rw [add_sub_right_comm, map_add, h, map_add, map_add]

section Move
variable (facts : FactsBc X) (hs : ∀ e : Pad p, X.slack.toFun (.fin e) = 1)
variable [X.Standard] [X.Algebraic]
include facts hs

lemma StampBc.move (h : StampBc m e T P x) {e' : Pad p} (g : fixer F)
    (hi : letI : Fact p.val.Prime := ⟨p.property⟩; ∀ z, ‖e' (g.val z)‖ = ‖e z‖) {y : pΓ u}
    (hy : (X.auto d).act g (markBc m x) = markBc m y) :
    StampBc m e' T (T.act g P) y := by
  let : AddCommGroup X.pts := X.add
  rw [StampBc, red_eqBc (hs _)] at h ⊢
  rwa [← hy, ← T.cov e e' g hi, twist_sub_act T, av_auto_act,
    facts.move e e' (d g.property) hi]

lemma hitBc (t : @Term F X.pts X.add (X.auto d)) (g : fixer F) {e' : Pad p}
    (he : letI : Fact p.val.Prime := ⟨p.property⟩; ∀ z, ‖e (g.val z)‖ = ‖e' z‖) {v w y : pΓ u}
    (ver : StampBc m e' t.T t.ver v) (hor : StampBc m e t.T t.hor w)
    (hy : (X.auto d).act g (markBc m y) = markBc m w) :
    letI : AddCommGroup X.pts := X.add
    X.toPV.chord (.fin e') (t.arg g - markBc m (v - y)) 0 < 1 := by
  let : AddCommGroup X.pts := X.add
  have : Fact p.val.Prime := ⟨p.property⟩
  have hi (z : ℂ) : ‖e' ((g⁻¹).val z)‖ = ‖e z‖ :=
    (he _).symm.trans (by change ‖e (g.val (g.val.symm z))‖ = _; simp)
  have h' := hor.move facts hs g⁻¹ hi (y := y) (by rw [← hy, act_inv_act])
  rw [← chord_add_right_good (hs _) (t.arg g - markBc m (v - y)) 0 (markBc m (v - y)),
    sub_add_cancel, zero_add, ← red_eqBc (hs _), Term.arg,
    show t.ver - t.T.act g⁻¹ t.hor = (t.ver - t.T.ctr e') - (t.T.act g⁻¹ t.hor - t.T.ctr e') by abel,
    map_sub]
  rw [show redBc e' (t.ver - t.T.ctr e') = redBc e' (markBc m v) from ver,
    show redBc e' (t.T.act g⁻¹ t.hor - t.T.ctr e') = redBc e' (markBc m y) from h',
    ← map_sub, ← map_sub]

private lemma place_choice (le : F ≤ K) (hd : T.toAction.Defined K P)
    (hx : ∀ t, (X.auto d).Defined K (markBc m t)) (v : VPlace K p) :
    ∃ x : pΓ u, ∀ e : Pad p, v = VPlace.mk (padRes K e) →
      (∃ y, StampBc m e T P y) → StampBc m e T P x := by
  by_cases h : ∃ (e : Pad p), v = VPlace.mk (padRes K e) ∧ ∃ x, StampBc m e T P x
  · obtain ⟨e, rfl, x, he⟩ := h
    refine ⟨x, fun e' he' _ => ?_⟩
    obtain ⟨g, hg, hi⟩ := Pad.absTransport K e e' fun z hz => by
      have : Fact p.val.Prime := ⟨p.property⟩
      exact congrFun (Quotient.exact he') ⟨z, hz⟩
    let i : fixer F := ⟨g, Fixes.mono hg le⟩
    have he := he.move facts hs i hi (hx x i hg)
    rwa [hd i hg] at he
  · exact ⟨0, fun e he h' => (h ⟨e, he, h'⟩).elim⟩

end Move

namespace CatalogBc
variable (C : CatalogBc d S p m)

def Success (e : Pad p) (q : Fin u.d → pΓ u) : Prop :=
  ∀ i, StampBc m e (C.twist (.inl i)) (C.point (.inl i)) (q i)

def Flash (j : Job u) (ℓ : Bool) (e : Pad p) : Prop :=
  StampBc m e (C.twist (.inr j)) (C.point (.inr j)) (j.shift ℓ)

variable {C} {q : Fin u.d → pΓ u}

lemma Success.ver (h : C.Success e q) (j : Job u) (k : pIndex u) :
    StampBc m e (C.terms j k).T (C.terms j k).ver (C.code.ver j q k) := by
  let : AddCommGroup X.pts := X.add
  cases k with
  | none =>
    simp only [terms, fekete, twist, Encoding.ver, StampBc, twistScale_ctr, scale,
      Sum.elim_inr, Job.weight, Finset.sum_smul, mul_smul,
      ← Finset.sum_sub_distrib, ← smul_sub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact congrArg _ (h i)
  | some k => exact ((h (C.code.row k).i).scale _).offset _

lemma Success.hor (h : C.Success e q) {j : Job u} {ℓ : Bool} (hf : C.Flash j ℓ e) (k : pIndex u) :
    StampBc m e (C.terms j k).T (C.terms j k).hor (C.code.hor j q ℓ k) := by
  cases k with
  | none => exact hf
  | some k => exact (h (C.code.row k).i).scale _

lemma Holds.flash (h : C.Holds K) (j : Job u) (ℓ : Bool) :
    Often K u.f (C.Flash j ℓ) := by
  let := C.nf (.inr j)
  exact often_mono (C.rates (.inr j) ℓ) (h _)

variable [X.Standard] [X.Algebraic]
set_option maxRecDepth 4096 in
lemma Holds.success (facts : FactsBc X) (hs : ∀ e : Pad p, X.slack.toFun (.fin e) = 1)
    (h : C.Holds K) :
    ∃ q : VPlace K p → Fin u.d → pΓ u,
      Often K (1 - (u.P ^ 100)⁻¹) (fun e => C.Success e (q (VPlace.mk (padRes K e)))) := by
  choose q hq using fun (v : VPlace K p) i =>
    place_choice facts hs h.le (defined_mono (C.defined (.inl i)) (h _)) h.fix v
  have f (i : Fin u.d) : Often K (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ y : pΓ u, StampBc m e (C.twist (.inl i)) (C.point (.inl i)) y) := by
    let := C.nf (.inl i)
    exact often_imp (often_mono (C.rates (.inl i)) (h _)) le_rfl fun _ => id
  refine ⟨q, often_imp (Spec.every f) (sub_le_sub le_rfl ?_)
    (fun e he i => hq _ i e rfl (he i))⟩
  have hP := pv_P_pos' u
  have h200 : u.P ^ 200 = u.P ^ 100 * u.P ^ 100 := by
    rw [← pow_add]
  rw [Fintype.card_fin, pv_d_realBc, h200, mul_inv]
  have h100 := (pow_pos hP 100).ne'
  rw [mul_inv_cancel_left₀ h100]

end CatalogBc
end Stamps

/-! ## Bridge.Estimates -/

section Estimates
open scoped BigOperators Classical
variable {u : ParamV}

set_option maxRecDepth 4096 in
lemma term_payBc {K L F : Amb} [NumberField K] [NumberField L] [NumberField F]
    {q : Nat.Primes} {θ : ℂ} {X : Type*} [AddCommGroup X] {A : GAction F X}
    (t : @Term F X _ A) (le : F ≤ K) (h : t.T.toAction.Defined L t.hor)
    (r : Ready u K θ L) (hq : Unram F q)
    {σ τ : Gal(K/ℚ)} (e : Pad q)
    (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    diffLog K q ≤ u.P ^ 111 * localDiff L e := by
  have : Pads := pads
  obtain ⟨_, g, hg, nf⟩ := t.movement le hq r.le h hi hne
  have hn : ¬ Unram L q := fun hu => nf (Pads.unram_iff_inertia.mp hu e g hg)
  have lb : Real.log q.val / 2 ≤ localDiff L e :=
    Ram.diff_lb ⟨Ram.mk L ⟨g, hg⟩, fun he => nf (Ram.mk_eq_one.mp he)⟩
  apply (r.protect q hn).2.trans
  exact (pv_pay_boundBc u q.property.two_le).trans
    (mul_le_mul_of_nonneg_left lb (real_pow_pos' (pv_P_pos' u) 111).le)

set_option maxRecDepth 4096 in
lemma light_boundBc {K F : Amb} [NumberField K] [NumberField F] {θ : ℂ}
    {X : Type*} [AddCommGroup X] {A : GAction F X}
    (t : pIndex u → @Term F X _ A) (le : F ≤ K)
    {ι : Type} [Finite ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (small : Nat.card ι ≤ u.d + 1)
    (r : ∀ i, Ready u K θ (L i))
    (h : ∀ j, ∃ i, (t j).T.toAction.Defined (L i) (t j).hor)
    (s : Finset Nat.Primes) (hs : ∀ q ∈ s, Unram F q) :
    (∑ q ∈ s, diffLog K q * (Finset.univ.sum fun w : FinEmb K q =>
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ (t i).z σ ≠ (t i).z τ then (1 : ℝ) else 0) /
          (Nat.card (FinEmb K q) : ℝ))
      ≤ u.P ^ Param.A := by
  let := Fintype.ofFinite ι
  have hconv : ∀ q ∈ s,
      diffLog K q * (Finset.univ.sum fun w : FinEmb K q =>
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ (t i).z σ ≠ (t i).z τ then (1 : ℝ) else 0) /
          (Nat.card (FinEmb K q) : ℝ) =
      diffLog K q * 𝔼 w : FinEmb K q,
        if ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ (t i).z σ ≠ (t i).z τ then (1 : ℝ) else 0 := by
    intro q _
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Nat.card_eq_fintype_card, mul_div_assoc]
  rw [Finset.sum_congr rfl hconv]
  refine le_trans (b := ∑ q ∈ s, u.P ^ 111 * ∑ i, diffLog (L i) q) ?_ ?_
  · apply Finset.sum_le_sum
    intro q hq
    conv_rhs =>
      arg 2
      arg 2
      ext i
      rw [Ram.diffLog_avg_up _ (IntermediateField.inclusion (r i).le).toRingHom]
    rw [← Finset.expect_sum_comm, Finset.mul_expect, Finset.mul_expect]
    refine Finset.expect_le_expect fun w _ => ?_
    obtain ⟨e, rfl⟩ := padRes_surjective K q w
    change _ ≤ u.P ^ 111 * ∑ i, localDiff (L i) e
    have hP := (real_pow_pos' (pv_P_pos' u) 111).le
    split
    · next hex =>
        rw [mul_one]
        obtain ⟨j, σ, τ, hi, hne⟩ := hex
        obtain ⟨i, hh⟩ := h j
        exact (term_payBc (t j) le hh (r i) (hs q hq) e hi hne).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => Ram.diff_nonneg (L i) e) (Finset.mem_univ i)) hP)
    · rw [mul_zero]
      exact mul_nonneg hP (Finset.sum_nonneg fun _ _ => Ram.diff_nonneg _ _)
  · rw [← Finset.mul_sum, Finset.sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => (Spec.sum_diffLog_le (L i) _).trans (r i).disc)
      (real_pow_pos' (pv_P_pos' u) 111).le) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hsm : (Nat.card ι : ℝ) ≤ (u.d : ℝ) + 1 := by exact_mod_cast small
    have hP900 : (0 : ℝ) ≤ u.P ^ 900 := pow_nonneg (pv_P_pos' u).le 900
    have hP111 : (0 : ℝ) ≤ u.P ^ 111 := pow_nonneg (pv_P_pos' u).le 111
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsm hP900) hP111).trans
      (pv_light_boundBc u)

set_option maxRecDepth 4096 in
lemma event_realizesBc {K : Amb} [NumberField K] [IsGalois ℚ K] {B : ArenaV u K} {M : Type}
    (S : SwitchV B M)
    (sh : FinEmb K B.p → M → pΓ u) (tag : VPlace K B.p → M → pΓ u)
    {f g : Pad B.p → Prop}
    (hf : Often K (1 - (u.P ^ 100)⁻¹) f)
    (hg : Often K u.f g)
    (h : ∀ (e : Pad B.p) (σ : Gal(K/ℚ)), f e → g e → f ((Spec.above σ).trans e) →
      S.CanShift (padRes K e) σ (tag (VPlace.mk (padRes K ((Spec.above σ).trans e))))
        (sh (padRes K e))) :
    ∃ ev, S.Realizes ev sh tag := by
  have ev : Often K (2 * u.P / u.X ^ 60)⁻¹ (fun e => f e ∧ g e) :=
    often_imp (Spec.both hf hg) (pv_event_bound1Bc u) (fun _ => id)
  have ok : Often K (1 - 1 / u.X) f :=
    often_imp hf (sub_le_sub le_rfl (pv_event_bound2Bc u)) (fun _ => id)
  obtain ⟨s, hs, hs'⟩ := ev
  refine ⟨s, ?_, ?_⟩
  · have hc : Fintype.card (FinEmb K B.p) = Module.finrank ℚ K :=
      (congrArg (@Fintype.card (FinEmb K B.p)) (Subsingleton.elim _ _)).trans
        (NumberField.Embeddings.card K (Cp B.p))
    rw [Nat.card_eq_fintype_card, hc, mul_comm]
    have hpos : 0 < 2 * u.P / u.X ^ 60 :=
      div_pos (mul_pos (by norm_num) (pv_P_pos' u)) (pow_pos (pv_X_pos u) 60)
    exact (inv_mul_le_iff₀ hpos).mp hs
  · intro w hw
    obtain ⟨e, rfl⟩ := padRes_surjective _ _ w
    obtain ⟨s', hs, hh⟩ := Spec.branches ok e
    exact ⟨s', hs, fun σ hσ => Spec.vertical_res e σ ▸
      h e σ (hs' e hw).1 (hs' e hw).2 (hh _ hσ)⟩

end Estimates

/-! ## Bridge.Realize -/

section Realize
variable {X : AV} {F : Amb} {d : X.Defined F} [NumberField F] {A : MX.DynData X}
local instance (priority := low) dynNumLocalBc {X : AV} (A : MX.DynData X) : NumberField A.K := A.num
local instance (priority := low) dynGalLocalBc {X : AV} (A : MX.DynData X) : IsGalois ℚ A.K := A.gal

private lemma int_poly {q : Nat.Primes} (e : Pad q) (P : Polynomial ℂ)
    (h : ∀ i, ‖e (P.coeff i)‖ ≤ 1) (n i : ℕ) :
    ‖e ((P.comp (Polynomial.X ^ n - 1)).coeff i)‖ ≤ 1 := by
  have : Fact q.val.Prime := ⟨q.property⟩
  let R := Subring.comap e.toRingHom (cpInt q).toSubring
  have hh : (P.coeffs : Set ℂ) ⊆ R := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    exact h k
  have he : ((P.toSubring R hh).comp (Polynomial.X ^ n - 1)).map R.subtype =
      P.comp (Polynomial.X ^ n - 1) := by simp [Polynomial.map_comp]
  rw [← he, Polynomial.coeff_map]
  exact (((P.toSubring R hh).comp (Polynomial.X ^ n - 1)).coeff i).property

private lemma opens_expand {K : Amb} [NumberField K] {q : Nat.Primes} {θ : ℂ}
    (h : SF.Spec.Opens K q θ) (e : Pad q) (z : AutC) {x : ℂ}
    (hx : x ∈ Ram.loc K e) (hi : ‖e x‖ ≤ 1) :
    ∃ P : Polynomial ℂ, (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ g ∈ SF.inertia e, P.eval (g (z θ)) = g x := by
  have : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨n, hn⟩ := h
  obtain ⟨P, hP, hval⟩ := (hn e z).expand hx hi
  refine ⟨_, int_poly e P hP n, fun g hg => ?_⟩
  have t := hval (Ram.mk K ⟨g, hg⟩)
  rw [Ram.rep_mk _ (hn e z).mem, Ram.rep_mk _ hx] at t
  simpa using t

private lemma follows_open {q : Nat.Primes} (le : F ≤ A.K) (hu : Unram F q)
    (t : @Term F X.pts X.add (X.auto d)) (h : t.T.toAction.Defined A.K t.hor)
    (w : FinEmb A.K q) (τ : @AlgEquiv ℚ A.K A.K _ _ _ _ _)
    (ht : letI := A.num; τ ∈ active F A.K)
    (ho : SF.Spec.Opens A.K q A.theta) :
    A.Follows w τ t.z := by
  let := A.num; let := A.gal
  let : AddCommGroup X.pts := X.add
  have : Fact q.val.Prime := ⟨q.property⟩
  have : Pads := pads
  obtain ⟨e, he⟩ := padRes_surjective A.K _ (w.comp τ)
  obtain ⟨g, hτ, hg⟩ := Spec.lifts_vertical he
  have ctr : padQ e ≤ Ram.loc A.K e :=
    (le_sup_left : padQ e ≤ ur e).trans Ram.ur_le_loc
  refine ⟨e, RingHom.congr_fun he, Ram.loc A.K e, Ram.le_loc,
    t.T.ctr e - t.T.act (branch F τ)⁻¹ t.hor, ?_, g, hτ, ?_, ?_⟩
  · rw [← av_auto_defined_of_le X d (le.trans Ram.le_loc)]
    exact twist_defined_sub_twist (defined_mono (t.T.defined_ctr e) ctr)
      (defined_mono (t.conjugate h _) Ram.le_loc)
  · intro σ hi
    obtain ⟨hin, hc⟩ := hg σ hi
    have hf := Pads.unram_iff_inertia.mp hu e _ hin
    exact ⟨d hf, t.difference h ((active_both le hu hi).mpr ht) ht e
      (g := ⟨_, hf⟩) hin hc⟩
  · intro x hx hi
    obtain ⟨P, hP, hv⟩ := opens_expand ho e (Spec.above τ)⁻¹ hx hi
    refine ⟨P, hP, fun σ hσ => ?_⟩
    obtain ⟨hin, hc⟩ := hg σ hσ
    have cv := hc.mul (Spec.covers_above τ).inv
    rw [mul_inv_cancel_right] at cv
    have hh : g σ ((Spec.above τ)⁻¹ A.theta) = A.h σ := cv A.theta
    rw [← hh]
    exact hv _ hin

private lemma follows {q : Nat.Primes} (le : F ≤ A.K) (hu : Unram F q)
    (t : @Term F X.pts X.add (X.auto d)) {L : Amb} [NumberField L]
    (h : t.T.toAction.Defined L t.hor)
    (r : letI := A.num; Ready A.u A.K A.theta L)
    (w : FinEmb A.K q) (τ : @AlgEquiv ℚ A.K A.K _ _ _ _ _) :
    letI := A.num
    (∀ σ, IsInertia w (σ * τ⁻¹) → t.z σ = t.z τ) ∨ A.Follows w τ t.z := by
  let := A.num; let := A.gal
  have : Pads := pads
  obtain ⟨e, rfl⟩ := padRes_surjective _ _ w
  apply or_iff_not_imp_left.mpr
  intro hn
  push Not at hn
  obtain ⟨σ, hi, hne⟩ := hn
  obtain ⟨ht, g, hg, nf⟩ := t.movement le hu r.le h hi hne
  exact follows_open le hu t (defined_mono h r.le) _ _ ht
    (r.protect q (fun hu' => nf (Pads.unram_iff_inertia.mp hu' e g hg))).1

structure CompatibleBc (A : MX.DynData X) (C : CatalogBc d A.exc A.p A.tor) : Prop where
  good : ∀ q ∉ A.exc, GoodBc X F q
  ready : ∀ i, letI := A.num; letI := C.nf i; Ready A.u A.K A.theta (C.L i)
  subset : C.Z ⊆ A.Z
  active_eq : letI := A.num; A.active = active F A.K
  mark_act (σ t) :
    markBc A.tor (A.action σ t) = (X.auto d).act (branch F σ) (markBc A.tor t)

namespace CompatibleBc
variable {C : CatalogBc d A.exc A.p A.tor} (facts : FactsBc X)

lemma holds (c : CompatibleBc A C) : C.Holds A.K :=
  fun i => by let := A.num; let := C.nf i; exact (c.ready i).le

lemma good_p (c : CompatibleBc A C) : GoodBc X F A.p :=
  c.good _ C.timing.clean

variable [X.Algebraic] {M : Type}
include facts

private lemma switch (c : CompatibleBc A C) (j : Job A.u)
    (β : pIndex A.u → M → ℤ) (hb : ∀ i m, |β i m| ≤ A.u.r) :
    letI := A.num; letI := A.gal
    ∃ S : SwitchV A.arena M, S.β = β ∧ S.z = fun i => (C.terms j i).z := by
  let := A.num; let := A.gal
  refine ⟨⟨β, hb, fun i => (C.terms j i).z, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro i σ h
    exact (C.terms j i).z_off (c.active_eq ▸ h)
  · refine ⟨fun i σ => c.subset (C.mem j i σ), C.height facts c.holds j, ?_⟩
    intro q hq w τ i
    obtain ⟨idx, h⟩ := C.over_terms j i
    let := C.nf (jobRestrictBc j idx)
    exact follows c.holds.le (c.good q hq.1).unram _ h (c.ready _) w τ
  · intro s hs
    let : ∀ i, NumberField (C.L (jobRestrictBc j i)) := fun i => C.nf _
    exact light_boundBc (C.terms j) c.holds.le (fun i => C.L (jobRestrictBc j i))
      (by simp [Nat.card_eq_fintype_card]) (fun i => c.ready _) (C.over_terms j) s
      (fun q hq => (c.good q (hs q hq).1).unram)

variable [X.Standard]

private lemma shift (c : CompatibleBc A C) (j : Job A.u)
    (S : SwitchV A.arena M) {β : pIndex A.u → M → ℤ}
    (hb : S.β = β) (hz : S.z = fun i => (C.terms j i).z)
    (e : Pad A.p) (σ : @AlgEquiv ℚ A.K A.K _ _ _ _ _) (tag sh : M → pΓ A.u)
    (v w : pIndex A.u → pΓ A.u)
    (sv : letI := A.num; letI := A.gal;
      ∀ i, StampBc A.tor ((Spec.above σ).trans e) (C.terms j i).T (C.terms j i).ver (v i))
    (sw : ∀ i, StampBc A.tor e (C.terms j i).T (C.terms j i).hor (w i))
    (hv : ∀ m, tag m = ∑ i, β i m • v i)
    (hw : ∀ m, sh m = ∑ i, β i m • w i) :
    letI := A.num; letI := A.gal
    S.CanShift (padRes A.K e) σ tag sh := by
  let := A.num; let := A.gal
  let : AddCommGroup X.pts := X.add
  intro ha
  have ha' : σ ∈ active F A.K := c.active_eq ▸ ha
  refine ⟨fun i => v i - (A.arena.action σ).symm (w i),
    ⟨(Spec.above σ).trans e, RingHom.congr_fun (Spec.vertical_res e σ), ?_⟩,
    A.arena.action σ, ?_⟩
  · intro i
    rw [hz]
    dsimp only
    rw [(C.terms j i).z_on ha']
    refine hitBc facts c.good_p.slack (C.terms j i) (branch F σ)
      (fun z => by rw [branch_on ha']; rfl)
      (sv i) (sw i) (y := (A.action σ).symm (w i)) ?_
    rw [← c.mark_act, AddEquiv.apply_symm_apply]
  · intro m
    rw [hb, hv, hw]
    simp only [smul_sub, Finset.sum_sub_distrib, map_neg, map_sub, map_sum,
      map_zsmul, AddEquiv.apply_symm_apply]
    abel

lemma prepared (c : CompatibleBc A C) :
    letI := A.num; letI := A.gal; ∃ q, A.arena.Prepared q := by
  let := A.num; let := A.gal
  obtain ⟨q, hq⟩ := c.holds.success facts c.good_p.slack
  refine ⟨q, ?_⟩
  intro e he τ M x z b
  let j : Job A.u := ⟨e, he, τ⟩
  obtain ⟨β, hb, hw, hv⟩ := C.code.keys j x z b
  obtain ⟨S, hβ, hz⟩ := c.switch facts j β hb
  refine ⟨S, fun ℓ => event_realizesBc S _ _ hq (c.holds.flash j ℓ) ?_⟩
  intro pad σ ok flash ok'
  exact c.shift facts j S hβ hz pad σ _ _ _ _
    (ok'.ver j) (ok.hor flash) (hv _) (hw _ _)

end CompatibleBc
end Realize

/-! ## Bridge.Stage -/

section Stage
variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : MarkBc X u}

private def permute {n : ℕ} (f : letI : AddCommGroup X.pts := X.add; X.pts ≃+ X.pts) :
    letI : AddCommGroup X.pts := X.add; X.torsion n ≃+ X.torsion n :=
  letI : AddCommGroup X.pts := X.add
  { toFun := fun x => ⟨f x, by
      have hx : n • x.val = 0 := x.2
      exact (map_nsmul f n x.val).symm.trans (by rw [hx, map_zero])⟩
    invFun := fun x => ⟨f.symm x, by
      have hx : n • x.val = 0 := x.2
      exact (map_nsmul f.symm n x.val).symm.trans (by rw [hx, map_zero])⟩
    left_inv := fun x => Subtype.ext (f.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (f.apply_symm_apply x)
    map_add' := fun x y => Subtype.ext (map_add f x.val y.val) }

private def stageAction {K : Amb} [NumberField K] (d : X.Defined F) (m : MarkBc X u)
    (σ : Gal(K/ℚ)) : pΓ u ≃+ pΓ u :=
  letI : AddCommGroup X.pts := X.add
  m.trans ((permute (X := X) (d (branch F σ).property |> fun hs =>
    { toFun := X.toPV.act (branch F σ).val
      invFun := X.toPV.act (branch F σ).val⁻¹
      left_inv := fun x => act_inv_act (X.auto d).toAction (branch F σ) x
      right_inv := fun x => act_act_inv (X.auto d).toAction (branch F σ) x
      map_add' := hs.act_add })).trans m.symm)

private lemma stageAction_eq {K : Amb} [NumberField K] (d : X.Defined F) (m : MarkBc X u)
    (σ : Gal(K/ℚ)) (t : pΓ u) :
    markBc m (stageAction d m σ t) = (X.auto d).act (branch F σ) (markBc m t) :=
  letI : AddCommGroup X.pts := X.add
  congrArg Subtype.val (m.apply_symm_apply _)

private lemma stageResidue {K : Amb} {q : Nat.Primes} {e : Pad q} {n : ℕ}
    (h : LargeResidue K e n) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    ∃ S : Finset ℂ, n < S.card ∧
      (∀ x ∈ S, x ∈ K ∧ ‖e x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖e (x - y)‖ = 1 := by
  have : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨S, hf, hn, hs, hp⟩ := h
  exact ⟨hf.toFinset, hn.trans_eq (Set.ncard_eq_toFinset_card _ hf),
    fun _ hx => hs _ (hf.mem_toFinset.mp hx),
    fun _ hx _ hy => hp (hf.mem_toFinset.mp hx) (hf.mem_toFinset.mp hy)⟩

variable [X.Standard] [X.Algebraic] [NumberField F]

private lemma stageAction_inertia {K : Amb} [NumberField K] (facts : FactsBc X)
    {C : CatalogBc d S p m} (h : C.Holds K)
    {q : Nat.Primes} (good : GoodBc X F q) {w : FinEmb K q} {σ τ : Gal(K/ℚ)}
    (hi : IsInertia w (σ * τ⁻¹)) :
    stageAction d m σ = stageAction d m τ := by
  let : AddCommGroup X.pts := X.add
  refine AddEquiv.ext fun t => m.injective (Subtype.ext ?_)
  change markBc m _ = markBc m _
  rw [stageAction_eq, stageAction_eq]
  refine branch_inertia h.le good.unram (h.fix t) ?_ hi
  intro e g i hg
  have heq : ‖e ((u.D : ℕ) : ℂ)‖ = 1 := by
    have : Fact q.val.Prime := ⟨q.property⟩
    rw [map_natCast, cp_norm_nat_unit, pv_D_dyadic u]
    exact fun hd => good.odd ((Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).mp
      (q.property.dvd_of_dvd_pow hd))
  have hn : (World.fin e).v u.D = 1 := heq
  have hx := smooth_act (defined_smooth (h.fix t)) i
  have : Ultra (World.fin e).v := ultra_fin e
  have hlt : X.toPV.chord (.fin e) ((X.auto d).act g ((X.auto d).act i (markBc m t)))
      ((X.auto d).act i (markBc m t)) < 1 :=
    facts.inertia e ((av_auto_smooth_iff X d).mp hx) (d g.property) hg
  have hns : u.D • (X.auto d).act g ((X.auto d).act i (markBc m t)) =
      u.D • (X.auto d).act i (markBc m t) := by
    rw [← gact_nsmul, ← gact_nsmul, mark_torsBc, gact_zero, gact_zero]
  have hcd := (av_metricLaws X (.fin e)).nsmul (good.slack e) u.D hn
    ((X.auto d).act g ((X.auto d).act i (markBc m t)) - (X.auto d).act i (markBc m t))
    (by
      have heq := chord_add_right_good (good.slack e)
        ((X.auto d).act g ((X.auto d).act i (markBc m t)) - (X.auto d).act i (markBc m t)) 0
        ((X.auto d).act i (markBc m t))
      rw [sub_add_cancel, zero_add] at heq
      rw [← heq]; exact hlt)
  rw [smul_sub, hns, sub_self, pv_chord_self] at hcd
  have hcd' := chord_add_right_good (good.slack e)
    ((X.auto d).act g ((X.auto d).act i (markBc m t)) - (X.auto d).act i (markBc m t)) 0
    ((X.auto d).act i (markBc m t))
  rw [sub_add_cancel, zero_add] at hcd'
  exact (pv_chord_eq_zero X.toPV (.fin e)).mp (hcd'.trans hcd.symm)

lemma stageBc (facts : FactsBc X)
    (good : ∀ q ∉ S, GoodBc X F q) (imag : Complex.I ∈ F)
    (dim : u.dim = X.g) (many : Module.finrank ℚ F ≤ u.Y) (hr : Room S u)
    (C : CatalogBc d S p m) :
    ∃ A : MX.DynData X, A.u = u ∧ F ≤ A.K ∧
      (∀ q ∈ A.need, q ∉ S) ∧
      (letI := A.num; letI := A.gal; ∃ q, A.arena.Prepared q) := by
  let : ∀ i, NumberField (C.L i) := C.nf
  have : Finite (Job u) := jobFinite u
  have : Finite (Requests u) := inferInstance
  have : Nonempty (Requests u) := ⟨.inl ⟨0, pv_d_pos u⟩⟩
  obtain ⟨K₁, _, _, T, θ, h₁, hp, mem, unit, arch, rel⟩ :=
    launch hr C.L C.source
  change C.Holds K₁ at h₁
  have d₁ : X.Defined K₁ := fun _ hg => d (Fixes.mono hg h₁.le)
  let : AddCommGroup X.pts := X.add
  let Z := ⋃ k ∈ Set.Iic u.D, (fun z : X.pts => k • z) '' C.Z
  have hf : Z.Finite := (Set.finite_Iic _).biUnion fun _ _ => C.finite.image _
  have hz : ∀ z ∈ Z, X.toPV.Rat K₁ z := by
    intro z hz
    obtain ⟨_, _, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hz
    exact av_defined_rat_nsmul X d₁ _ (C.rat h₁ x hx)
  obtain ⟨K, _, _, b, le, pole, calm, hv⟩ := planeBc d₁ T Z hf hz C.Z.ncard
  obtain ⟨unram, exc, ready⟩ := rel K calm
  have h : C.Holds K := fun i => (h₁ i).trans le
  have out q (hq : q ∈ @MX.needed K _ p S) : q ∉ S := by
    rcases hq with rfl | hq
    · exact C.timing.clean
    · exact hq.1
  have usePole q (hq : q ∈ @MX.needed K _ p S) : q ∈ T ∨ ¬ Unram K q :=
    Or.imp (fun he : q = p => he.symm ▸ hp) And.right hq
  let A : MX.DynData X := {
    u, dim, K
    num := inferInstance
    gal := inferInstance
    defined := fun _ hg => d (Fixes.mono hg h.le)
    p
    p_large := C.timing.low
    p_small := C.timing.high
    unram
    imag := ⟨⟨_, h.le imag⟩, Subtype.ext Complex.I_sq⟩
    theta := ⟨θ, le mem⟩
    theta_unit := fun q v => by
      have : Fact q.val.Prime := ⟨q.property⟩
      obtain ⟨e, rfl⟩ := padRes_surjective _ _ v
      exact unit q e
    theta_arch := fun v => by
      obtain ⟨g, hg⟩ := embC_surjective K v.toRatAlgHom
      exact le_of_eq_of_le (congrArg _ (AlgHom.congr_fun hg _).symm) (arch g)
    exc := S
    exc_cost := exc
    active := active F K
    active_many := by exact_mod_cast (active_many h.le).trans (Nat.mul_le_mul_right _ many)
    active_inertia := fun q hq _ _ _ => active_both h.le (good q hq).unram
    action := stageAction d m
    action_inertia := fun q hq _ _ _ => stageAction_inertia facts h (good q hq)
    tor := m
    Z := C.Z
    finite := C.finite
    rat := C.rat h
    full := C.full
    b, pole
    avoid := fun q hq e k hk z hz => by
      have : Fact q.val.Prime := ⟨q.property⟩
      apply (hv q (usePole q hq) e).2
      · have hw := av_weight_upper X (.fin e) 0
        rw [av_weight_zero X (.fin e), one_mul, good q (out q hq) |>.slack e] at hw
        exact hw
      · exact Set.mem_iUnion₂.mpr ⟨k, Nat.le_of_dvd (pv_D_pos u) hk, z, hz, rfl⟩
    largeResidue := fun q hq e => stageResidue (hv q (usePole q hq) e).1
  }
  have c : CompatibleBc A C := ⟨good, ready, Set.Subset.rfl, rfl, stageAction_eq d m⟩
  exact ⟨A, rfl, h.le, out, c.prepared facts⟩

end Stage

/-! ## Bridge.Contradiction -/

section Contradiction

variable {X : AV} {F : Amb} {d : X.Defined F}

private def marking {u : ParamV} (dim : u.dim = X.g) : MarkBc X u := by
  unfold MarkBc pΓ
  rw [dim]
  exact (avTorsionEquiv X u.D (pv_D_pos u)).symm

/-- Hardness of nonzero multiples, with allowance for the reduction in period. -/
def HardScaledBc (T : @Twist F X.pts X.add (X.auto d)) (M : ℕ) : Prop :=
  ∀ a : ℤ, a ≠ 0 → @Twist.Hard F X.pts X.add (X.auto d) (twistScale T a) (M / (a.natAbs : ℝ))

set_option maxRecDepth 4096 in
private lemma timing_input {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {M : ℕ}
    (s : Timing S u p M) {T : @Twist F X.pts X.add (X.auto d)}
    (hard : HardScaledBc T M) (k : @Twist.Killed F X.pts X.add (X.auto d) T M) (i : Requests u) :
    @Approx.Input X F d S u p M (twistScale T (scale i)) where
  clean := s.clean
  low := s.low
  high := s.high
  ple := s.ple
  logM := s.hi
  killed := twistKilled_scale k _
  hard := by
    intro x Z h
    apply le_trans _ (hard _ (scale_bounds i).1 x Z h)
    have hm : 0 < M := p.property.pos.trans_le s.ple
    exact pv_input_hard_boundBc u hm s.lo (scale_bounds i).1 (scale_bounds i).2

private lemma clean_primes (X : AV) (F : Amb) [NumberField F] :
    ∀ᶠ q in cofinite, GoodBc X F q := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have ne : ∀ᶠ q in cofinite, q ≠ p2 := by simp
  filter_upwards [ne, X.slack.cofinite', cofinite_unram F] with q h hs hu
  exact ⟨fun he => h (Subtype.ext he), hs, hu⟩

set_option maxRecDepth 4096 in
lemma boundedBc
    (theory : Approximation) (draw : FiniteDrawBc) (arena : FiniteArenaBc)
    [X.Standard] [X.Simple] [NumberField F] (d : X.Defined F) (facts : FactsBc X) :
    ∃ (L : Amb) (_ : NumberField L) (le : F ≤ L), ∀ᶠ M in atTop,
      ∀ T : @Twist L X.pts X.add (X.auto (fun _ hg => d (Fixes.mono hg le))),
        @Twist.Killed L X.pts X.add (X.auto (fun _ hg => d (Fixes.mono hg le))) T M →
        ¬ HardScaledBc (d := fun _ hg => d (Fixes.mono hg le)) T M := by
  classical
  have : X.Algebraic := ⟨F, inferInstance, d⟩
  have pos : 0 < X.g := (av_g_pos_iff X).mpr AV.Simple.nontrivial
  have : NeZero X.g := ⟨pos.ne'⟩
  obtain ⟨F₀, _, approx⟩ := Approximation.requests X
  have : NumberField (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)) :=
    numberField_adjoin (Set.finite_singleton _) (by
      rintro _ rfl
      refine mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩)
      · exact Polynomial.monic_X_pow_add_C 1 (by decide : 2 ≠ 0)
      · simp)
  let L : Amb := F ⊔ F₀ ⊔ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  have imag : Complex.I ∈ L := IntermediateField.adjoin_simple_le_iff.mp le_sup_right
  have le : F ≤ L := le_sup_left.trans le_sup_left
  refine ⟨L, inferInstance, le, ?_⟩
  have dl : X.Defined L := fun _ hg => d (Fixes.mono hg le)
  obtain ⟨S₀, ha⟩ := approx L (le_sup_right.trans le_sup_left) dl
  obtain ⟨S₁, hm⟩ := FiniteDrawBc.kit X L dl
  obtain ⟨S₂, hg⟩ := out_finset (clean_primes X L)
  obtain ⟨R, hn⟩ := FiniteArenaBc.limit
  let S := S₀ ∪ S₁ ∪ S₂
  have sub₀ : S₀ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have sub₁ : S₁ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have good : ∀ q ∉ S, GoodBc X L q :=
    fun q h => hg q fun hq => h (Finset.mem_union_right _ hq)
  have aux : ∀ᶠ u in largeV X.g,
      R ≤ u.L ∧ u.dim = X.g ∧ Module.finrank ℚ L ≤ u.Y ∧ Room S u :=
    (pv_tendsto_L.eventually (eventually_ge_atTop _)).and
      (pv_eventually_dim.and
        ((pv_tendsto_Y.eventually (eventually_ge_atTop _)).and (room S X.g)))
  filter_upwards [timing pos S ((ha S sub₀).and (hm.and aux))] with M h T k hard
  obtain ⟨u, ⟨request, kit, big, dim, many, hr⟩, p, s⟩ := h
  obtain ⟨C⟩ := catalogBc (marking dim) s k (good p s.clean).slack
    (fun i => request p M _ (timing_input s hard k i))
  obtain ⟨A, he, leL, cleanA, q, prepared⟩ := stageBc facts good imag dim many hr C
  have has := kit A he leL (fun q hq hq' => cleanA q hq (sub₁ hq'))
  let := A.num; let := A.gal
  exact hn A.u (he.symm ▸ big) A.K A.arena has q prepared

end Contradiction

/-! ## Bridge.noSimpleBad — exact `Conjectures.Bsd.ShaAvArenaV2.ViaFiniteArenaBc` -/

private lemma facts_of_metric (X : AV) [X.Standard] [X.Algebraic] : FactsBc X where
  move e e' g hg h x y := by
    have : Fact ‹Nat.Primes›.val.Prime := ⟨‹Nat.Primes›.property⟩
    rw [pv_stable_chord_act X.toPV hg.toStable]
    have hrat : ∀ z : X.pts, X.toPV.Rat (⊤ : Amb) z := fun _ _ => IntermediateField.mem_top
    exact pv_rat_chord_eq X.toPV (wact (.fin e') g) (hrat x) (hrat y) (fun z _ => h z)
  inertia e _ _ hx hg hi := pv_chord_inertia X.toPV (fun i => alg_le_padAlg e (hx i)) hg.toStable hi
  zero := av_height_zero X
  act hg hx := av_stable_height_act X hg hx
  sub := av_height_sub_le X
  tors n hx hy hn e := by
    let : AddCommGroup X.pts := X.add
    exact av_height_add_tors X hx hy (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, e⟩)
  zsmul c _ hx := av_height_zsmul X c hx
  sum h := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      av_height_sum_le X (s := Finset.univ) fun i _ => h i

private lemma hard_of_twist {X : AV} {F : Amb} {d : X.Defined F}
    (T : @Twist F X.pts X.add (X.auto d)) : HardScaledBc T T.period := by
  intro a ha
  apply twist_hard (twistScale T a)
  have pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  rw [div_le_iff₀' (by exact_mod_cast pos)]
  exact_mod_cast twist_period_le_scale T ha

/-- Exact proof of `Conjectures.Bsd.ShaAvArenaV2.ViaFiniteArenaBc`. -/
theorem bridge_no_simple_bad_finiteBc : ViaFiniteArenaBc := by
  intro _ _ _ theory draw arena
  refine ⟨fun X _ _ F _ d u => ?_⟩
  let : AddCommGroup X.pts := X.add
  have : X.Algebraic := ⟨F, inferInstance, d⟩
  obtain ⟨L, _, le, h⟩ := boundedBc theory draw arena d (facts_of_metric X)
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  have u' : @GAction.Unbounded L X.pts X.add (gactionRest (X.auto d) le) :=
    unbounded_extend u le
  obtain ⟨T, ht⟩ := u' N
  obtain ⟨U, eq, k⟩ := twist_exists_normalized T (av_auto_regular X (fun _ hg => d (Fixes.mono hg le)))
  exact h U.period (eq.symm ▸ ht) U k (hard_of_twist U)

end Conjectures.Bsd.ShaAvBridgeV1.Bridge
end
end
