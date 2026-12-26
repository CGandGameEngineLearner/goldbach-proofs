import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M09DeployScanScriptBlocks
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P02TreeScanTableValidator
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P06DigitLineBlockSeedBusesFormat
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P07MapsStageOrderRunStock
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P08DesignFileStartCompSurvey

/-!
`Press` Wave 5 (`P09`): `Index`, `Ribbon`, `Package`, `Bench`.
Source attribution: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Index,Ribbon,Package,Bench}.lean`.
-/

noncomputable section

open Finset
open scoped Classical
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Circuit

/-! ## 0. Shared Scale, Format, and Circuit Helpers for `P09` and `P10` -/

namespace P09Aux

lemma two_mul_pow2 (n : ℕ) : 2 * 2 ^ n = 2 ^ (n + 1) := (pow_succ' 2 n).symm
lemma four_mul_pow2 (n : ℕ) : 4 * 2 ^ n = 2 ^ (2 + n) := by rw [pow_add]; ring
lemma eight_mul_pow2 (n : ℕ) : 8 * 2 ^ n = 2 ^ (3 + n) := by rw [pow_add]; ring
lemma t32_mul_pow2 (n : ℕ) : 32 * 2 ^ n = 2 ^ (5 + n) := by rw [pow_add]; ring
lemma t128_mul_pow2 (n : ℕ) : 128 * 2 ^ n = 2 ^ (7 + n) := by rw [pow_add]; ring
lemma t256_mul_pow2 (n : ℕ) : 256 * 2 ^ n = 2 ^ (8 + n) := by rw [pow_add]; ring

lemma M_le_dp (c : Scale) : c.M ≤ c.dp := by
  have hS := ScaleAux.S_ge c
  have hR := ScaleAux.R_ge c
  have hR0 := ScaleAux.R0_ge c
  have hM := ScaleAux.M_ge c
  have hdS := ScaleAux.dS_ge c
  rw [c.dp_eq]
  exact Nat.le_mul_of_pos_right c.M (by omega)

lemma M_le_p (c : Scale) : c.M ≤ c.p := by
  have h1 := M_le_dp c
  rw [c.p_eq]
  exact h1.trans Nat.lt_two_pow_self.le

lemma R_le_dp (c : Scale) : c.R ≤ c.dp := by
  have := ScaleAux.dS_ge c
  have := ScaleAux.S_ge c
  have := ScaleAux.dp_ge c
  omega

lemma M_le_r (c : Scale) : c.M ≤ c.r := by
  have := ScaleAux.R0_ge c
  have := ScaleAux.R_ge c
  have h1 : c.M ≤ c.R := by omega
  rw [c.r_eq]
  exact h1.trans Nat.lt_two_pow_self.le

lemma two_k_le_r (c : Scale) : 2 * c.k ≤ c.r := by
  have hk := c.k_upper
  have hR0 := ScaleAux.R0_ge c
  have hR := ScaleAux.R_ge c
  have hM := ScaleAux.M_ge c
  have h1 : 2 * c.k ≤ c.R := by omega
  rw [c.r_eq]
  exact h1.trans Nat.lt_two_pow_self.le

lemma two_k_le_p (c : Scale) : 2 * c.k ≤ c.p := by
  have h1 := two_k_le_r c
  have h2 := R_le_dp c
  rw [c.r_eq] at h1
  rw [c.p_eq]
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

lemma dp_ge_1000 (c : Scale) : 1000 ≤ c.dp := by
  have := ScaleAux.dp_ge c; have := ScaleAux.S_ge c; have := ScaleAux.dS_ge c
  have := ScaleAux.R_ge c; have := ScaleAux.R0_ge c; have := ScaleAux.M_ge c; omega

lemma dH_le_dT (c : Scale) : c.dH ≤ c.dT := by
  have := c.dH_eq
  have := ScaleAux.dT_ge c
  omega

lemma dT_le_h_div (c : Scale) : 1000 * c.dT ≤ c.h := by
  have := ScaleAux.h_ge c
  omega

lemma dp_le_dJ (c : Scale) : 100000 * c.dp ≤ c.dJ := by
  have := ScaleAux.dJ_ge c
  omega

lemma E_exp_ge_dH (c : Scale) : c.dH ≤ c.dT + (c.h + 10000 * c.dp - 4 * c.S) := by
  have := dH_le_dT c
  omega

lemma E_div_H_pow2 (c : Scale) :
    c.E / c.H = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH) := by
  rw [ScaleAux.E_pow2 c, c.H_eq]
  exact Nat.pow_div (E_exp_ge_dH c) (by decide)

lemma E_div_H_pos (c : Scale) : 0 < c.E / c.H := by
  rw [E_div_H_pow2 c]
  exact pow_pos (by decide) _

lemma H_dvd_E (c : Scale) : c.H ∣ c.E := by
  rw [ScaleAux.E_pow2 c, c.H_eq]
  exact pow_dvd_pow 2 (E_exp_ge_dH c)

lemma E_div_H_mul_H (c : Scale) : c.E / c.H * c.H = c.E :=
  Nat.div_mul_cancel (H_dvd_E c)

lemma toll_pow2 (c : Scale) (g : ℕ) :
    toll c g = 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + g * c.dp) := by
  unfold toll
  rw [E_div_H_pow2 c, ← pow_add]

lemma toll_pos (c : Scale) (g : ℕ) : 0 < toll c g := by
  rw [toll_pow2 c g]
  exact pow_pos (by decide) _

lemma toll_mono (c : Scale) {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : toll c g₁ ≤ toll c g₂ := by
  rw [toll_pow2 c g₁, toll_pow2 c g₂]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right c.dp h
  omega

lemma toll_mul_pow2_le (c : Scale) {a b g : ℕ} (hab : a + b ≤ g) :
    toll c a * 2 ^ (b * c.dp) ≤ toll c g := by
  rw [toll_pow2 c a, toll_pow2 c g, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right c.dp hab
  rw [add_mul] at this
  omega

lemma graphSize_le (c : Scale) : c.graphSize ≤ c.E / c.H * c.p := by
  unfold Scale.graphSize Scale.graphExp
  rw [E_div_H_pow2 c, ScaleAux.E_pow2 c, c.s_eq, c.H_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, ← pow_add,
    Nat.pow_div (by have := E_exp_ge_dH c; omega) (by decide),
    c.p_eq, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := ScaleAux.dp_ge c
  have := E_exp_ge_dH c
  omega

lemma card_B_le {c : Scale} (f : Format c) : Nat.card f.B ≤ c.E / c.H * c.p ^ 2 := by
  calc Nat.card f.B ≤ f.progress * c.graphSize := f.bases
    _ ≤ c.p * (c.E / c.H * c.p) := Nat.mul_le_mul f.early (graphSize_le c)
    _ = c.E / c.H * c.p ^ 2 := by ring

lemma card_B_le_toll {c : Scale} (f : Format c) : Nat.card f.B ≤ toll c 2 := by
  have h := card_B_le f
  unfold toll
  rw [c.p_eq, ← pow_mul, mul_comm c.dp 2] at h
  exact h

lemma card_Arc_le {c : Scale} (f : Format c) : Nat.card (f.B × f.D) ≤ c.E / c.H * c.p ^ 3 := by
  rw [Nat.card_prod]
  calc Nat.card f.B * Nat.card f.D
      ≤ (c.E / c.H * c.p ^ 2) * c.p := Nat.mul_le_mul (card_B_le f) (f.dirs.trans (M_le_p c))
    _ = c.E / c.H * c.p ^ 3 := by ring

lemma card_Arc_le_toll {c : Scale} (f : Format c) : Nat.card (f.B × f.D) ≤ toll c 3 := by
  have h := card_Arc_le f
  unfold toll
  rw [c.p_eq, ← pow_mul, mul_comm c.dp 3] at h
  exact h

lemma lo_add_block_eq' (c : Scale) : lo c + block c = c.dH - 20 * c.dp := by
  unfold lo hi block
  rw [FlatsIndstepDeployApiV1.shield_eq]
  have := c.dH_eq
  have := ScaleAux.dJ_ge c
  omega

lemma card_lo_mul_L (c : Scale) : Fintype.card (Vec (lo c)) * L c = c.q := by
  rw [card_vec, L, ← pow_add, lo_add_block_eq' c, ScaleAux.q_pow2 c]

lemma card_X_eq {c : Scale} (f : Format c) : Nat.card f.X = 2 ^ (f.n + lo c) := by
  change Nat.card (Vec f.n × Vec (lo c)) = _
  rw [Nat.card_prod, card_vector, card_vector, ← pow_add]

lemma card_X_le_q_div_p300 {c : Scale} (f : Format c) :
    Nat.card f.X ≤ c.q / c.p ^ shield 300 := by
  rw [card_X_eq f, ScaleAux.q_pow2 c, c.p_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul,
    Nat.pow_div (by have := c.dH_eq; have := ScaleAux.dJ_ge c; omega) (by decide)]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := f.high
  have h2 := lo_add_block_eq' c
  unfold hi at h1
  unfold block at h2
  rw [FlatsIndstepDeployApiV1.shield_eq] at h2
  have := c.dH_eq
  have := ScaleAux.dJ_ge c
  omega

lemma card_X_le_q {c : Scale} (f : Format c) : Nat.card f.X ≤ c.q :=
  (card_X_le_q_div_p300 f).trans (Nat.div_le_self _ _)

lemma loadCap_le {c : Scale} (f : Format c) : f.loadCap ≤ c.p ^ 2002 := by
  unfold Format.loadCap
  rw [FlatsIndstepDeployApiV1.shield_eq]
  calc f.progress * c.p ^ 2001 ≤ c.p * c.p ^ 2001 := Nat.mul_le_mul_right _ f.early
    _ = c.p ^ 2002 := by ring

lemma strip_pow2 (c : Scale) : strip c = 2 ^ (2 * c.dT - 13 * c.dp) := by
  unfold strip
  rw [c.T_eq, c.p_eq, ← pow_mul, ← pow_mul, mul_comm c.dT 2, mul_comm c.dp 13]
  exact Nat.pow_div (by have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega) (by decide)

lemma rent_pow2 (c : Scale) : rent c = 2 ^ (2 * c.dT - 5 * c.dp) := by
  unfold rent
  rw [c.T_eq, c.p_eq, ← pow_mul, ← pow_mul, mul_comm c.dT 2, mul_comm c.dp 5]
  exact Nat.pow_div (by have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega) (by decide)

lemma innerFill_pow2 (c : Scale) : c.innerFill = 2 ^ (2 * c.dT - 2000 * c.R) := by
  unfold Scale.innerFill
  rw [c.T_eq, c.r_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, ← pow_mul, mul_comm c.dT 2, mul_comm c.R 2000]
  exact Nat.pow_div (by
    have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := ScaleAux.dp_ge c
    have := ScaleAux.S_ge c; have := ScaleAux.dS_ge c; omega) (by decide)

lemma floorAt_p_pow2 (c : Scale) : floorAt c c.p = 2 ^ (2 * c.dT - 12 * c.dp) := by
  unfold floorAt
  rw [c.p_eq, strip_pow2 c, ← pow_add]
  congr 1
  have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega

lemma room_ge_pow2 (c : Scale) :
    2 ^ (2 * c.dT - 2000 * c.R - 1) ≤ c.innerFill - floorAt c c.p := by
  rw [innerFill_pow2 c, floorAt_p_pow2 c]
  have h1 : 2000 * c.R + 1 ≤ 12 * c.dp := by
    have := ScaleAux.dS_ge c; have := ScaleAux.S_ge c; have := ScaleAux.dp_ge c
    have := dp_ge_1000 c; omega
  have h2 : 2 * c.dT - 12 * c.dp ≤ 2 * c.dT - 2000 * c.R - 1 := by
    have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega
  have h3 : 2 ^ (2 * c.dT - 12 * c.dp) ≤ 2 ^ (2 * c.dT - 2000 * c.R - 1) :=
    Nat.pow_le_pow_right (by decide) h2
  have h4 : 2 ^ (2 * c.dT - 2000 * c.R) = 2 * 2 ^ (2 * c.dT - 2000 * c.R - 1) := by
    have hpos : 1 ≤ 2 * c.dT - 2000 * c.R := by
      have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := R_le_dp c; omega
    conv_lhs => rw [show 2 * c.dT - 2000 * c.R = (2 * c.dT - 2000 * c.R - 1) + 1 by omega,
      pow_succ, mul_comm]
  omega

lemma room_pos (c : Scale) : 0 < c.innerFill - floorAt c c.p :=
  lt_of_lt_of_le (pow_pos (by decide) _) (room_ge_pow2 c)

lemma P_div_q_div_T_pow2 (c : Scale) :
    c.P / c.q / c.T = 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) := by
  rw [ScaleAux.P_pow2 c, ScaleAux.q_pow2 c, c.T_eq]
  have h1 : c.dH - 20 * c.dp ≤ c.h + 10000 * c.dp - 4 * c.S := by
    have := dH_le_dT c; have := dT_le_h_div c; have := ScaleAux.dp_ge c; omega
  have h2 : c.dT ≤ c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) := by
    have := dH_le_dT c; have := dT_le_h_div c; have := ScaleAux.dp_ge c; omega
  rw [Nat.pow_div h1 (by decide), Nat.pow_div h2 (by decide)]

lemma pageCount_ge (c : Scale) :
    2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT + 1) ≤ c.pageCount := by
  unfold Scale.pageCount
  rw [P_div_q_div_T_pow2 c, pow_succ, mul_comm _ 2]
  have hk := c.k_lower
  have h1 : 2 ≤ 2 * c.k := by omega
  exact Nat.mul_le_mul_right _ h1

lemma pageCount_le (c : Scale) :
    c.pageCount ≤ 2 ^ (c.dp + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT)) := by
  unfold Scale.pageCount
  rw [P_div_q_div_T_pow2 c, pow_add]
  have h1 := two_k_le_p c
  rw [c.p_eq] at h1
  exact Nat.mul_le_mul_right _ h1

lemma volume_eq (c : Scale) : volume c = c.pageCount * c.innerFill * c.q := by
  unfold volume SiteBit Scale.Inner
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]

lemma volume_le_E (c : Scale) : volume c ≤ c.E := by
  rw [volume_eq c]
  unfold Scale.pageCount
  rw [P_div_q_div_T_pow2 c, innerFill_pow2 c, ScaleAux.q_pow2 c, ScaleAux.E_pow2 c]
  have h2k := two_k_le_r c
  rw [c.r_eq] at h2k
  calc 2 * c.k * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) *
        2 ^ (2 * c.dT - 2000 * c.R) * 2 ^ (c.dH - 20 * c.dp)
      ≤ 2 ^ c.R * 2 ^ (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) *
        2 ^ (2 * c.dT - 2000 * c.R) * 2 ^ (c.dH - 20 * c.dp) := by gcongr
    _ = 2 ^ (c.R + (c.h + 10000 * c.dp - 4 * c.S - (c.dH - 20 * c.dp) - c.dT) +
        (2 * c.dT - 2000 * c.R) + (c.dH - 20 * c.dp)) := by rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S)) := by
        apply Nat.pow_le_pow_right (by decide)
        have := dH_le_dT c; have := dT_le_h_div c; have := ScaleAux.dp_ge c
        have := ScaleAux.dJ_ge c; have := c.dH_eq; have := R_le_dp c
        omega

lemma dp_mul_lt_h (c : Scale) (a : ℕ) (ha : a ≤ 2 ^ 35) : a * c.dp ≤ c.h / 8 := by
  have hdp : c.dp ≤ 2 ^ c.dp := Nat.lt_two_pow_self.le
  have hdp2 := dp_ge_1000 c
  have h2 : 8 * (a * c.dp) ≤ 2 ^ (38 + c.dp) := by
    calc 8 * (a * c.dp) ≤ 2 ^ 3 * (2 ^ 35 * 2 ^ c.dp) := by gcongr; decide
      _ = 2 ^ (38 + c.dp) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have h3 : 2 ^ (38 + c.dp) ≤ c.h := by
    rw [ScaleAux.h_pow2 c]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma radius_lt_two_pow_2h (c : Scale) :
    4 * radius c + 4 * c.shellExp + 4 * c.E < 2 ^ (2 * c.h) := by
  unfold radius Scale.shellExp
  have h1 : c.E * c.H ^ 20 ≤ 2 ^ (c.h + c.h / 2) := by
    rw [ScaleAux.E_pow2 c, c.H_eq, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := dH_le_dT c; have := dT_le_h_div c
    have := dp_mul_lt_h c 10000 (by decide)
    omega
  have h2 : c.r ^ 3 * c.E ≤ 2 ^ (c.h + c.h / 2) := by
    rw [c.r_eq, ScaleAux.E_pow2 c, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := R_le_dp c; have := dT_le_h_div c
    have := dp_mul_lt_h c 10003 (by decide)
    omega
  have h3 : c.E ≤ 2 ^ (c.h + c.h / 2) := by
    rw [ScaleAux.E_pow2 c]
    apply Nat.pow_le_pow_right (by decide)
    have := dT_le_h_div c; have := dp_mul_lt_h c 10000 (by decide)
    omega
  have h4 : 12 * 2 ^ (c.h + c.h / 2) < 2 ^ (2 * c.h) := by
    have hh : 100 ≤ c.h := by
      have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
      have := dp_ge_1000 c; omega
    calc 12 * 2 ^ (c.h + c.h / 2) < 2 ^ 4 * 2 ^ (c.h + c.h / 2) := by gcongr; decide
      _ = 2 ^ (4 + (c.h + c.h / 2)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * c.h) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma sortCost_le_toll (c : Scale) {k n w a b g : ℕ}
    (hk : k ≤ 1000) (ha : a ≤ 10 ^ 9)
    (hn : n ≤ toll c a) (hw : w ≤ 2 ^ (b * c.dp))
    (hg : a + b + 40000 ≤ g) :
    2 ^ k * sortCost n w ≤ toll c g := by
  unfold sortCost
  rw [FlatsIndstepDeployApiV1.shield_eq, toll_pow2 c g]
  have hdp100 := dp_ge_1000 c
  set e0 := c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH
  have hn' : n ≤ 2 ^ (e0 + a * c.dp) := by rwa [toll_pow2 c a] at hn
  have h1n : 1 + n ≤ 2 ^ (1 + e0 + a * c.dp) := by
    have hpos : 1 ≤ 2 ^ (e0 + a * c.dp) := Nat.one_le_pow _ _ (by decide)
    rw [show 1 + e0 + a * c.dp = (e0 + a * c.dp) + 1 by omega, pow_succ]
    omega
  have hclog : Nat.clog 2 n ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    refine hn'.trans (Nat.pow_le_pow_right (by decide) ?_)
    dsimp only [e0]
    have := dT_le_h_div c
    have := dp_mul_lt_h c (10000 + a) (by omega)
    have := ScaleAux.dp_ge c
    have hmul : (10000 + a) * c.dp = 10000 * c.dp + a * c.dp := by ring
    omega
  have h1c : 1 + Nat.clog 2 n ≤ 2 ^ (10002 * c.dp) := by
    have hh : c.h = 2 ^ (10000 * c.dp) := ScaleAux.h_pow2 c
    have h4 : 1 + 2 * c.h ≤ 4 * c.h := by have := ScaleAux.h_pos c; omega
    calc 1 + Nat.clog 2 n ≤ 1 + 2 * c.h := by omega
      _ ≤ 4 * 2 ^ (10000 * c.dp) := by rw [← hh]; exact h4
      _ = 2 ^ (2 + 10000 * c.dp) := by rw [P09Aux.four_mul_pow2]
      _ ≤ 2 ^ (10002 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1cw : 1 + Nat.clog 2 n + w ≤ 2 ^ (1 + (10002 + b) * c.dp) := by
    have hle1 : 2 ^ (10002 * c.dp) ≤ 2 ^ ((10002 + b) * c.dp) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hle2 : 2 ^ (b * c.dp) ≤ 2 ^ ((10002 + b) * c.dp) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    rw [show 1 + (10002 + b) * c.dp = (10002 + b) * c.dp + 1 by omega, pow_succ]
    omega
  calc 2 ^ k * (2 ^ 64 * (1 + n) * (1 + Nat.clog 2 n) ^ 2 * (1 + Nat.clog 2 n + w))
      ≤ 2 ^ 1000 * (2 ^ 64 * 2 ^ (1 + e0 + a * c.dp) * (2 ^ (10002 * c.dp)) ^ 2 *
          2 ^ (1 + (10002 + b) * c.dp)) := by gcongr
    _ = 2 ^ (1000 + 64 + (1 + e0 + a * c.dp) + 2 * (10002 * c.dp) + (1 + (10002 + b) * c.dp)) := by
        rw [← pow_mul, mul_comm (10002 * c.dp) 2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
    _ ≤ 2 ^ (e0 + g * c.dp) := by
        apply Nat.pow_le_pow_right (by decide)
        have hmul : (a + b + 40000) * c.dp ≤ g * c.dp := Nat.mul_le_mul_right c.dp hg
        have hlin1 : (a + b + 40000) * c.dp = a * c.dp + b * c.dp + 40000 * c.dp := by ring
        have hlin2 : (10002 + b) * c.dp = 10002 * c.dp + b * c.dp := by ring
        have : 1066 ≤ 9994 * c.dp := by omega
        omega

lemma signed_equiv_cost {σ : Type} {D : Deck σ} {m k : ℕ} {x : σ → Signed m}
    (h : Cost D x k) : Cost D (fun s => Signed.equiv m (x s)) k := h

lemma signed_symm_cost {σ : Type} {D : Deck σ} {m k : ℕ} {x : σ → Fin (2 * m + 1)}
    (h : Cost D x k) : Cost D (fun s => (Signed.equiv m).symm (x s)) k := by
  change Cost D (fun s => Signed.equiv m ((Signed.equiv m).symm (x s))) k
  exact CostAux.congr h (fun s => ((Signed.equiv m).apply_symm_apply (x s)).symm)

lemma option_map_gates {α β : Type} [Bus α] [Finite (Bus.Pin α)] [Bus β] [Finite (Bus.Pin β)]
    {f : α → β} {l : ℕ} (hf : Gates f l) :
    Gates (Option.map f) (l + 4 * (width β + 1)) := by
  let D0 := Deck.own (Option α)
  have hp : Cost D0 (fun x : Option α => x.isSome = true) 0 :=
    CostAux.map (CostAux.map (CostAux.own (Option α)) GatesAux.isSome) GatesAux.true_eq
  have ha : Cost (deckPull D0 Subtype.val)
      (fun t : {x : Option α // x.isSome = true} => some (f (t.1.get t.2))) l := by
    have hget := CostAux.get (fun t : {x : Option α // x.isSome = true} => t.2)
      (CostAux.pull (CostAux.own (Option α)) Subtype.val)
    have hmap := CostAux.map hget hf
    have hsome := CostAux.map hmap GatesAux.someOpt
    exact CostAux.le hsome (by omega)
  have hb : Cost (deckPull D0 Subtype.val)
      (fun _ : {x : Option α // ¬(x.isSome = true)} => (none : Option β)) 0 :=
    CostAux.const _ none
  have h := CostAux.ditePin
    (fun (x : Option α) (hx : x.isSome = true) => some (f (x.get hx)))
    (fun _ _ => (none : Option β)) hp ha hb
  rw [width_option] at h
  exact CostAux.congr (CostAux.le h (by omega)) (by rintro (_ | a) <;> rfl)

lemma width_inner_le (c : Scale) : width c.Inner ≤ 3 * c.h := by
  unfold Scale.Inner Scale.Page
  rw [width_prod, FlatsIndstepDeployApiV1.width_fin, FlatsIndstepDeployApiV1.width_fin]
  have h1 : Nat.clog 2 c.pageCount ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    refine (pageCount_le c).trans (Nat.pow_le_pow_right (by decide) ?_)
    have := dp_mul_lt_h c 10001 (by decide)
    omega
  have h2 : Nat.clog 2 c.innerFill ≤ c.h := by
    apply ScaleAux.clog_le_of_le_pow
    rw [innerFill_pow2 c]
    apply Nat.pow_le_pow_right (by decide)
    have := dT_le_h_div c; omega
  omega

lemma width_outer_le (c : Scale) : width c.Outer ≤ 3 * c.h := by
  unfold Scale.Outer Scale.Page
  rw [width_prod, FlatsIndstepDeployApiV1.width_fin, FlatsIndstepDeployApiV1.width_fin]
  have h1 : Nat.clog 2 c.pageCount ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    refine (pageCount_le c).trans (Nat.pow_le_pow_right (by decide) ?_)
    have := dp_mul_lt_h c 10001 (by decide)
    omega
  have h2 : Nat.clog 2 c.extFill ≤ c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have hle : c.extFill ≤ c.T ^ 2 := Nat.sub_le _ _
    refine hle.trans ?_
    rw [c.T_eq, ← pow_mul, mul_comm c.dT 2]
    apply Nat.pow_le_pow_right (by decide)
    have := dT_le_h_div c; omega
  omega

lemma width_ref_le (c : Scale) : width (Ref c) ≤ 3 * c.h := by
  unfold Ref Scale.Page Scale.Addr
  rw [width_prod, FlatsIndstepDeployApiV1.width_fin, FlatsIndstepDeployApiV1.width_fin]
  have h1 : Nat.clog 2 c.pageCount ≤ 2 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    refine (pageCount_le c).trans (Nat.pow_le_pow_right (by decide) ?_)
    have := dp_mul_lt_h c 10001 (by decide)
    omega
  have h2 : Nat.clog 2 (c.extFill + c.innerFill) ≤ c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have hle1 : c.extFill ≤ c.T ^ 2 := Nat.sub_le _ _
    have hle2 : c.innerFill ≤ c.T ^ 2 := Nat.div_le_self _ _
    have hsum : c.extFill + c.innerFill ≤ 2 * c.T ^ 2 := by omega
    refine hsum.trans ?_
    rw [c.T_eq, ← pow_mul, mul_comm c.dT 2, P09Aux.two_mul_pow2]
    apply Nat.pow_le_pow_right (by decide)
    have := dT_le_h_div c; have := ScaleAux.h_pos c; omega
  omega

end P09Aux

/-! ## 1. `Index` (`Press/Index.lean`) -/

section IndexSec

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Cable family by base and outgoing direction. -/
abbrev Arc := f.B × f.D

/-- Claimed width totals per arc. -/
abbrev Totals := Form c f.B f.D

/-- One offset per outgoing direction. -/
abbrev Locator := f.D → Span f.X (f.loadCap + 1)

/-- Extended header. -/
abbrev Front := Header f × f.Totals

end Format

/-- Static parameters of indexing; `p` where to put the offset file. -/
structure Index (f : Format c) where
  s : Stock f
  w : Weight
  p : Placement c f.B

namespace Index

lemma width_locator_le (f : Format c) : width f.Locator ≤ word c := by
  unfold Format.Locator Span word
  rw [FlatsIndstepDeployApiV1.width_pi, tally_eq, sum_const, card_univ, smul_eq_mul, FlatsIndstepDeployApiV1.width_fin, FlatsIndstepDeployApiV1.shield_eq,
    ← Nat.card_eq_fintype_card]
  have hclog : Nat.clog 2 (Nat.card f.X * (f.loadCap + 1) + 1) ≤ 2 * c.p := by
    apply ScaleAux.clog_le_of_le_pow
    have hX : Nat.card f.X ≤ 2 ^ c.dH := by
      rw [P09Aux.card_X_eq f]
      apply Nat.pow_le_pow_right (by decide)
      have h1 := f.high
      have h2 := hi_add_lo_add_block c
      omega
    have hL : f.loadCap + 1 ≤ 2 ^ (2003 * c.dp) := by
      have h1 := P09Aux.loadCap_le f
      rw [c.p_eq, ← pow_mul, mul_comm c.dp 2002] at h1
      have hdp := P09Aux.dp_ge_1000 c
      have h2 : 2 * 2 ^ (2002 * c.dp) ≤ 2 ^ (2003 * c.dp) := by
        rw [P09Aux.two_mul_pow2]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ (2002 * c.dp) := Nat.one_le_pow _ _ (by decide)
      omega
    have hprod : Nat.card f.X * (f.loadCap + 1) + 1 ≤ 2 ^ (1 + c.dH + 2003 * c.dp) := by
      have h1 : Nat.card f.X * (f.loadCap + 1) ≤ 2 ^ (c.dH + 2003 * c.dp) := by
        rw [pow_add]; exact Nat.mul_le_mul hX hL
      have hpos : 1 ≤ 2 ^ (c.dH + 2003 * c.dp) := Nat.one_le_pow _ _ (by decide)
      rw [show 1 + c.dH + 2003 * c.dp = (c.dH + 2003 * c.dp) + 1 by omega, pow_succ]
      omega
    refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
    have hdH := dH_le_p c
    have hdp := P09Aux.dp_le_dJ c
    have hEq := c.dH_eq
    have hp := p_ge_100 c
    omega
  have hD : Nat.card f.D ≤ c.p := f.dirs.trans (P09Aux.M_le_p c)
  have hp100 := p_ge_100 c
  calc Nat.card f.D * Nat.clog 2 (Nat.card f.X * (f.loadCap + 1) + 1)
      ≤ c.p * (2 * c.p) := Nat.mul_le_mul hD hclog
    _ = 2 * c.p ^ 2 := by ring
    _ ≤ c.p ^ 128 := mul_p_pow_le c (by omega) (by decide)

/-- Encode offsets. -/
def enc (f : Format c) : f.Locator ↪ Word c :=
  (file_encode (short_of_width _ _ (width_locator_le f))).some

/-- Decode offsets. -/
def dec (f : Format c) := Function.invFun (enc f)

lemma dec_enc (f : Format c) (l : f.Locator) : dec f (enc f l) = l :=
  Function.leftInverse_invFun (enc f).injective _

variable {f : Format c} (k : Index f)

/-- Cable width from metadata (clipped). -/
def len (m : Word c) (d : f.D) : Fin (f.loadCap + 1) :=
  ⟨min ((k.s.gate m).w (d, false)) f.loadCap, by omega⟩

/-- Widths by lane on arc (clipped). -/
def stripe (b : f.File) (e : f.Arc) (i : f.X) := k.len (b (e.1, i)) e.2

/-- Canonical offset file. -/
def offsets (b : f.File) : f.File :=
  fun z => enc f (fun d => spool (k.stripe b (z.1, d)) z.2)

/-- Canonical totals. -/
def totals (b : f.File) : f.Totals := fill c fun z d => (k.len (b z) d).val

lemma totals_eq (b : f.File) (v : f.B) (d : f.D) :
    (k.totals b v d).val = ∑ i, (k.len (b (v, i)) d).val := by
  refine fill_eq _ _ _ _ ?_
  have hle : ∑ i : f.X, (k.len (b (v, i)) d).val ≤ Nat.card f.X * f.loadCap := by
    calc ∑ i : f.X, (k.len (b (v, i)) d).val
        ≤ ∑ _i : f.X, f.loadCap := sum_le_sum fun i _ => Nat.le_of_lt_succ (k.len (b (v, i)) d).isLt
      _ = Nat.card f.X * f.loadCap := by simp [Nat.card_eq_fintype_card]
  refine hle.trans_lt ?_
  have hX : Nat.card f.X ≤ 2 ^ c.dH := by
    rw [P09Aux.card_X_eq f]
    exact Nat.pow_le_pow_right (by decide) (by have := f.high; have := hi_add_lo_add_block c; omega)
  have hL : f.loadCap ≤ 2 ^ (2002 * c.dp) := by
    have h1 := P09Aux.loadCap_le f
    rwa [c.p_eq, ← pow_mul, mul_comm c.dp 2002] at h1
  unfold rad
  rw [c.H_eq, ← pow_mul, mul_comm c.dH 8]
  calc Nat.card f.X * f.loadCap ≤ 2 ^ c.dH * 2 ^ (2002 * c.dp) := Nat.mul_le_mul hX hL
    _ = 2 ^ (c.dH + 2002 * c.dp) := (pow_add _ _ _).symm
    _ < 2 ^ (8 * c.dH) := by
        apply Nat.pow_lt_pow_right (by decide)
        have := c.dH_eq; have := ScaleAux.dJ_ge c; have := P09Aux.dp_ge_1000 c; omega

/-- Final exponent window. -/
def window (a : Header f) : Prop :=
  a.exponent.val.natAbs < aim c + target c

/-- Canonical indexing within window. -/
def fit (a : Header f) (b : f.File) (t : f.Totals) (z : f.File) : Prop :=
  window a ∧ z = k.offsets b ∧ t = k.totals b

/-- Tape for offset file. -/
def tape := k.p.tape k.s.o

/-- Indexed row stage. -/
abbrev stage : Stage c where
  Public := f.Front
  Local := f.File × f.File
  view u := (k.s.tape.get u, k.tape.get u)
  ok a b := k.s.Valid k.w (target c) a.1 b.1 ∧ k.fit a.1 b.1 a.2 b.2
  value a b := k.s.value a.1 b.1

/-- A valid indexed leaf. -/
structure Point where
  front : f.Front
  files : f.File × f.File
  ok : k.stage.ok front files

/-- Single lane's check and contribution to reported totals. -/
def check (i : f.X) (m l z y : Word c) : Mark f.D :=
  (z = enc f (fun d => spool.step i (dec f y d) (k.len l d)),
    fun d => (k.len m d).val)

/-- Lane mark on actual files. -/
def checks (b z : f.File) (v : f.B) (i : f.X) :=
  k.check i (b (v, i)) (b (v, spool.prev i)) (z (v, i)) (z (v, spool.prev i))

lemma spec (b z : f.File) (t : f.Totals) :
    (∀ v, Claims (k.checks b z v) (t v)) ↔ z = k.offsets b ∧ t = k.totals b := by
  rw [claims_iff _ (k.totals b) (k.totals_eq b)]
  refine and_congr_left' ?_
  rw [Prod.forall]
  simp only [checks, check]
  constructor
  · intro h
    funext ⟨v, i⟩
    have e (d) := spool.unique (k.stripe b (v, d)) (fun i => dec f (z (v, i)) d)
      (fun i => by rw [h v i, dec_enc]; rfl) (spool.prev i)
    rw [h v i]
    exact congrArg (enc f) (funext fun d => by rw [e]; exact spool.step_eq ..)
  · rintro rfl v i
    simp only [offsets, dec_enc]
    exact congrArg (enc f) (funext fun d => (spool.step_eq ..).symm)

/-- Lap on two chunks (row metadata and offsets). -/
def test (_ : Unit) (i : f.X) (box : Bool → Bits c.q) : Mark f.D :=
  k.check i (k.s.o.see (box false) i) (k.s.o.see (box false) (spool.prev i))
    (k.s.o.see (box true) i) (k.s.o.see (box true) (spool.prev i))

lemma test_read (a : Unit) (i : f.X) (label : Bool → c.Size) :
    Read (fun x => k.test a i (x ∘ label)) (fun _ => probe c) :=
  ((((k.s.o.read (label false) i).pair (k.s.o.read _ _)).pair
    ((k.s.o.read _ _).pair (k.s.o.read _ _))).map
      (fun p => k.check i p.1.1 p.1.2 p.2.1 p.2.2)).le fun _ => by
    unfold word probe
    rw [FlatsIndstepDeployApiV1.shield_eq, FlatsIndstepDeployApiV1.shield_eq]
    have hp := p_ge_100 c
    have h4 := mul_p_pow_le c (a := 128) (b := 256) (k := 4) (by omega) (by decide)
    omega

/-- Chunks for indexing jobs. -/
def src (v : f.B) (b : Bool) := if b then k.p.loc v else k.s.p.loc v

/-- Protocol: one job per base verifies canonical extension; public window filter. -/
abbrev draft (w : Validator c Unit Bool f.D) :
    Draft (k.s.stage k.w (target c)) k.stage where
  Seed := f.Totals
  Secret := f.File
  Index := f.B
  tape := k.tape
  need := w.Need k.test
  valid := k.fit
  info := Prod.mk
  hide := Prod.mk
  jobs a t := (window a, w.jobs (fun _ => ()) t k.src)

variable (w : Validator c Unit Bool f.D)

lemma window_gates : Gates (window (f := f)) (64 * c.h + 1) := by
  let B := aim c + target c
  let M := radius c
  have hBpos : 0 < B := by
    unfold B aim
    have := ScaleAux.r_pos c; have := ScaleAux.E_pos c; positivity
  have hBM : B ≤ M := by
    unfold B M aim target radius
    have h1 : c.E / c.r ^ shield 4000 ≤ c.E := Nat.div_le_self _ _
    have h2 : 64 * c.r + 1 ≤ c.H ^ 20 := by
      rw [c.r_eq, c.H_eq, ← pow_mul]
      have h65 : 64 * 2 ^ c.R + 1 ≤ 2 ^ (c.R + 7) := by
        have : 1 ≤ 2 ^ c.R := Nat.one_le_pow _ _ (by decide)
        rw [pow_add]; omega
      refine h65.trans (Nat.pow_le_pow_right (by decide) ?_)
      have := c.dH_eq; have := ScaleAux.dJ_ge c; have := P09Aux.R_le_dp c
      have := P09Aux.dp_ge_1000 c; omega
    calc 64 * c.r * c.E + c.E / c.r ^ shield 4000
        ≤ (64 * c.r + 1) * c.E := by nlinarith
      _ ≤ c.H ^ 20 * c.E := Nat.mul_le_mul_right c.E h2
      _ = c.E * c.H ^ 20 := mul_comm _ _
  have hlt2h : ∀ m ≤ 2 * M, m < 2 ^ (2 * c.h) := fun m hm => by
    have := P09Aux.radius_lt_two_pow_2h c
    dsimp only [M] at hm; omega
  let D0 := Deck.own (Header f)
  have hhe : Cost D0 (headerEquiv f) 0 := CostAux.own (Header f)
  have hexp : Cost D0 (fun a : Header f => a.exponent) 0 :=
    CostAux.snd (CostAux.snd hhe)
  have hu : Cost D0 (fun a : Header f => (Signed.equiv M a.exponent).val) 0 :=
    CostAux.fin_val (P09Aux.signed_equiv_cost hexp)
  have hu_lt : ∀ a : Header f, (Signed.equiv M a.exponent).val < 2 ^ (2 * c.h) := fun a =>
    hlt2h _ (Nat.le_of_lt_succ (Signed.equiv M a.exponent).isLt)
  have hlo := CostAux.ltN (2 * c.h)
    (fun _ => hlt2h (M - B) (by omega)) hu_lt (CostAux.const D0 (M - B)) hu
  have hhi := CostAux.ltN (2 * c.h)
    hu_lt (fun _ => hlt2h (M + B) (by omega)) hu (CostAux.const D0 (M + B))
  have hand := CostAux.map (CostAux.pair hlo hhi) GatesAux.andProp
  refine CostAux.congr (CostAux.le hand (by omega)) fun a => ?_
  apply propext
  have hval : a.exponent.val = ((Signed.equiv M a.exponent).val : ℤ) - (M : ℤ) := by
    have h1 := congrArg Signed.val ((Signed.equiv M).left_inv a.exponent)
    simpa [Signed.equiv] using h1.symm
  unfold window
  rw [hval]
  change (M - B < (Signed.equiv M a.exponent).val ∧ (Signed.equiv M a.exponent).val < M + B) ↔
    (((Signed.equiv M a.exponent).val : ℤ) - (M : ℤ)).natAbs < B
  omega

lemma report_small (f : Format c) : 2 * width (Unit × Report c f.D) ≤ c.h := by
  rw [width_prod, FlatsIndstepDeployApiV1.width_unit, zero_add]
  unfold Report rad
  rw [FlatsIndstepDeployApiV1.width_pi, tally_eq, sum_const, card_univ, smul_eq_mul, FlatsIndstepDeployApiV1.width_fin,
    ← Nat.card_eq_fintype_card, c.H_eq, ← pow_mul, Nat.clog_pow 2 _ (by decide)]
  have hD : Nat.card f.D ≤ c.M := f.dirs
  have hM : c.M ≤ c.dT := by
    have := P09Aux.M_le_dp c; have := ScaleAux.dJ_ge c; have := ScaleAux.dT_ge c; omega
  have hdH : c.dH ≤ c.dT := P09Aux.dH_le_dT c
  have h1 : 2 * (Nat.card f.D * (c.dH * 8)) ≤ 16 * c.dT ^ 2 := by nlinarith
  have h2 : 16 * c.dT ^ 2 ≤ c.h := by
    have hT2 : c.dT ≤ c.p ^ 4 := by
      have hS : c.S ≤ c.p := by
        have := ScaleAux.dp_ge c; rw [c.p_eq]
        exact (by omega : c.S ≤ c.dp).trans Nat.lt_two_pow_self.le
      rw [c.dT_eq]
      exact Nat.pow_le_pow_left hS 4
    have hh : c.h = c.p ^ 10000 := by rw [c.h_eq, FlatsIndstepDeployApiV1.shield_eq]
    have hp := p_ge_100 c
    calc 16 * c.dT ^ 2 ≤ 16 * (c.p ^ 4) ^ 2 := by gcongr
      _ = 16 * c.p ^ 8 := by rw [← pow_mul]
      _ ≤ c.p ^ 10000 := mul_p_pow_le c (by omega) (by decide)
      _ = c.h := hh.symm
  omega

lemma card_B_le_jobs (f : Format c) : Nat.card f.B ≤ c.E / c.H * c.p ^ 8 :=
  (P09Aux.card_B_le f).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))

lemma gates : Gates (k.draft w).plan (charge c - 1) := by
  change Gates (fun p : Header f × f.Totals =>
    ((p.1, p.2), window p.1, w.jobs (fun _ => ()) p.2 k.src)) _
  let D0 := Deck.own (Header f × f.Totals)
  have h1 : Cost D0 (fun p : Header f × f.Totals => (p.1, p.2)) 0 := CostAux.own _
  have h2 : Cost D0 (fun p : Header f × f.Totals => window p.1) (64 * c.h + 1) :=
    CostAux.le (CostAux.map (CostAux.fst h1) (window_gates (f := f))) (by omega)
  have harg : Cost D0
      (fun p : Header f × f.Totals => ((fun _ : f.B => ()), p.2, k.src)) 0 :=
    CostAux.pair (CostAux.const D0 _) (CostAux.pair (CostAux.snd h1) (CostAux.const D0 k.src))
  have h3 : Cost D0 (fun p : Header f × f.Totals => w.jobs (fun _ => ()) p.2 k.src)
      (toll c (shield 200000)) :=
    CostAux.le (CostAux.map harg (w.jobs_gates (I := f.B) (report_small f) (card_B_le_jobs f)))
      (by omega)
  have htot := CostAux.pair h1 (CostAux.pair h2 h3)
  refine CostAux.le htot ?_
  unfold charge
  rw [FlatsIndstepDeployApiV1.shield_eq, FlatsIndstepDeployApiV1.shield_eq, P09Aux.toll_pow2 c 200000, P09Aux.toll_pow2 c 1000000000]
  have hdp := P09Aux.dp_ge_1000 c
  have hh : 64 * c.h + 1 ≤ 2 ^ (10007 * c.dp) := by
    rw [ScaleAux.h_pow2 c]
    have hpos : 1 ≤ 2 ^ (10000 * c.dp) := Nat.one_le_pow _ _ (by decide)
    calc 64 * 2 ^ (10000 * c.dp) + 1 ≤ 128 * 2 ^ (10000 * c.dp) := by omega
      _ = 2 ^ (7 + 10000 * c.dp) := by rw [P09Aux.t128_mul_pow2]
      _ ≤ 2 ^ (10007 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
  set e0 := c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH
  have h1' : 64 * c.h + 1 ≤ 2 ^ (e0 + 200000 * c.dp) :=
    hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h2' : 2 * 2 ^ (e0 + 200000 * c.dp) + 1 ≤ 2 ^ (e0 + 1000000000 * c.dp) := by
    have hpos : 1 ≤ 2 ^ (e0 + 200000 * c.dp) := Nat.one_le_pow _ _ (by decide)
    calc 2 * 2 ^ (e0 + 200000 * c.dp) + 1 ≤ 4 * 2 ^ (e0 + 200000 * c.dp) := by omega
      _ = 2 ^ (2 + (e0 + 200000 * c.dp)) := by rw [P09Aux.four_mul_pow2]
      _ ≤ 2 ^ (e0 + 1000000000 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma advance {n} (hn : n < c.p) (start : k.p.start = floorAt c n) :
    Advance (k.s.stage k.w (target c)) k.stage n 1 := by
  have hD32 : Nat.card f.D ≤ c.p ^ shield 32 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]
    exact (f.dirs.trans (P09Aux.M_le_p c)).trans
      (by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 32))
  have hU400 : Nat.clog 2 (Nat.card Unit) ≤ c.p ^ shield 400 := by simp
  have hBool : Nat.card Bool ≤ c.maxInputs := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool, ScaleAux.maxInputs_pow2 c]
    have hdp := P09Aux.dp_ge_1000 c
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (128 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨w, hw⟩ := Validator.build k.test k.test_read
    (P09Aux.card_X_le_q_div_p300 f) hD32 hU400 hBool hn
  refine ⟨k.draft w, {
    width_le := ?_
    count := ?_
    before := ?_
    after := start ▸ k.p.after k.s.o
    dict := hw
    gates := by rw [one_mul]; exact k.gates _
    view := fun _ => rfl
    ok := fun _ _ _ _ => And.intro
    load := ?_
    test := ?_
    near := ?_
  }⟩
  · rw [one_mul]
    show width f.Totals ≤ charge c
    unfold Format.Totals Form Report rad charge
    rw [FlatsIndstepDeployApiV1.width_pi, tally_eq, sum_const, card_univ, smul_eq_mul, FlatsIndstepDeployApiV1.width_pi, tally_eq,
      sum_const, card_univ, smul_eq_mul, FlatsIndstepDeployApiV1.width_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, c.H_eq, ← pow_mul, Nat.clog_pow 2 _ (by decide),
      FlatsIndstepDeployApiV1.shield_eq]
    have h1 := P09Aux.card_B_le f
    have h2 : Nat.card f.D ≤ c.p := f.dirs.trans (P09Aux.M_le_p c)
    have h3 : c.dH * 8 ≤ c.p ^ 2 := by
      have hdH := dH_le_p c; have hp := p_ge_100 c; nlinarith
    have h4 : Nat.card f.B * (Nat.card f.D * (c.dH * 8)) ≤ c.E / c.H * c.p ^ 5 := by
      calc Nat.card f.B * (Nat.card f.D * (c.dH * 8))
          ≤ (c.E / c.H * c.p ^ 2) * (c.p * c.p ^ 2) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
        _ = c.E / c.H * c.p ^ 5 := by ring
    refine h4.trans ?_
    unfold toll
    rw [c.p_eq, ← pow_mul, mul_comm c.dp 5]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [one_mul]
    show Nat.card f.B ≤ charge c
    unfold charge
    rw [FlatsIndstepDeployApiV1.shield_eq]
    exact (P09Aux.card_B_le_toll f).trans (P09Aux.toll_mono c (by decide))
  · rw [show floorAt c (n + 1) = k.p.start + strip c by rw [start]; simp [floorAt, add_mul]]
    exact k.p.before k.s.o
  · intro a b t z p _ _
    change (∑ v, (w.job () (t v) (k.src v)).uses p) ≤ 1 * rent c
    rw [one_mul]
    simp only [Validator.uses, Fintype.sum_bool, src, ite_true, ite_false, Bool.false_eq_true,
      sum_add_distrib]
    refine (add_le_add (k.p.charge p) (k.s.p.charge p)).trans ?_
    rw [P09Aux.strip_pow2 c, P09Aux.rent_pow2 c, ← two_mul, ← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := P09Aux.dp_ge_1000 c; omega
  · intro a u t d x _ need
    change w.Need k.test d at need
    change audit d x u (window a, w.jobs (fun _ => ()) t k.src) =
      yes (k.fit a (k.s.tape.get u) t (k.tape.get u))
    rw [audit_eq, need.eval _ _ _ _ _ (k.checks (k.s.tape.get u) (k.tape.get u))
      (fun _ _ => rfl), spec, ← yes_and]
    rfl
  · intro a b x ok
    simp only [Draft.pay, draft, fit]
    by_cases h : window a
    · simp only [h, true_and, ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
      exact NearV3.refl _
    · simp only [h, false_and, ite_false, sum_const_zero]
      exact Stock.Valid.far ok _ (not_lt.mp h)

/-- Claimed arc width. -/
def claim (a : f.Front) (e : f.Arc) := (a.2 e.1 e.2).val

/-- Total claimed width. -/
def total (a : f.Front) := ∑ e, claim a e

namespace Point

variable {k : Index f} (x : k.Point)

/-- Indexed leaf's row. -/
def row : f.Row := k.s.row x.front.1 x.files.1

lemma W : x.row.web.W ≤ target c := x.ok.1.W

lemma window : window x.front.1 := x.ok.2.1

/-- Cable widths by lane. -/
def bits (e : f.Arc) := k.stripe x.files.1 e

lemma bits_eq (e : f.Arc) (i) : (x.bits e i).val = x.row.width ((e.1, i), e.2) :=
  min_eq_left ((x.row.web.load_one _ _).trans (x.ok.1.load _))

lemma bits_sum (e : f.Arc) : ∑ i, (x.bits e i).val = claim x.front e := by
  rw [claim, x.ok.2.2.2, totals_eq]; rfl

lemma offset (e : f.Arc) (i) :
    dec f (x.files.2 (e.1, i)) e.2 = spool (x.bits e) i := by
  rw [x.ok.2.2.1, offsets, dec_enc]
  rfl

lemma total_eq : total x.front = x.row.web.W := by
  rw [total, Fabric.W, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun v _ => by simp only [← x.bits_sum, x.bits_eq]; exact sum_comm

end Point

end Index

end IndexSec

/-! ## 2. `Ribbon` (`Press/Ribbon.lean`) -/

section RibbonSec

namespace Ribbon

/-- Recode bits as bounded number. -/
def codec (n : ℕ) : Bits n ≃ Fin (2 ^ n) :=
  Fintype.equivOfCardEq (by simp [Bits])

/-- Read number from first `n` bits. -/
def parse (n : ℕ) (f : ℕ → Bool) := (codec n (fun i => f i.val)).val

lemma parse_eq (n : ℕ) {f g} (h : ∀ i < n, f i = g i) : parse n f = parse n g :=
  congrArg (fun x => (codec n x).val) (funext fun i => h _ i.isLt)

variable {I : Type} [Fintype I] (w : I → ℕ)

/-- Bit vectors correspond to assignments. -/
def pack : ((Σ i, Fin (w i)) → Bool) ≃ ↥(page w) where
  toFun bits :=
    ⟨fun i => (codec _ (fun j => bits ⟨i, j⟩)).val, mem_page.mpr fun _ => Fin.isLt _⟩
  invFun p r := (codec _).symm ⟨p.1 r.1, mem_page.mp p.2 _⟩ r.2
  left_inv bits := by funext r; simp
  right_inv p := Subtype.ext (funext fun i => congrArg Fin.val
    ((codec _).apply_symm_apply ⟨p.1 i, mem_page.mp p.2 _⟩))

variable {c : Scale} (loc : I → ℕ → SiteBit c)

/-- Distinct scratch bit per payload bit. -/
def Injective : Prop :=
  ∀ i j, ∀ a < w i, ∀ b < w j, loc i a = loc j b → i = j ∧ a = b

/-- Tape of assignments using bit layout. -/
def tape (inj : Injective w loc) : Tape c ↥(page w) where
  I := Σ i, Fin (w i)
  project := pack w
  loc := {
    toFun r := loc r.1 r.2
    inj' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ e
      obtain ⟨rfl, h⟩ := inj i j _ a.isLt _ b.isLt e
      rw [Fin.ext h]
  }

variable (inj : Injective w loc)

lemma tape_fee : (tape w loc inj).fee = ∑ i, w i := by simp [tape, Tape.fee]

lemma tape_get (u) (i) : ((tape w loc inj).get u).val i =
    parse (w i) (fun a => u (loc i a).1 (loc i a).2) := rfl

end Ribbon

end RibbonSec

/-! ## 3. `Package` (`Press/Package.lean`) -/

section PackageSec

/-! Packing cable payload into scratch addresses: allocate a fresh chunk interval per arc by
cumulative sums, publicly (`addr_gates`), and realize cable assignment as independent tape
`payload`. -/

namespace Index

variable (c : Scale)

/-- Exclusive bound on chunks per arc. -/
def limit := c.p ^ 64

lemma limit_pos : 0 < limit c := pow_pos (ScaleAux.p_pos c) 64

lemma limit_pow2 : limit c = 2 ^ (64 * c.dp) := by
  unfold limit
  rw [c.p_eq, ← pow_mul, mul_comm]

/-- Chunk index or count on arc. -/
abbrev Part := Fin (limit c)

/-- Chunk by arc bit offset (wrapping). -/
def part (i : ℕ) : Part c := ⟨(i / c.q) % limit c, Nat.mod_lt _ (limit_pos c)⟩

/-- Bit within chunk. -/
def pin (i : ℕ) : Fin c.q := ⟨i % c.q, Nat.mod_lt _ (ScaleAux.q_pos c)⟩

/-- Scratch depth budget after reservation for tapes. -/
def room := c.innerFill - floorAt c c.p

/-- Placement in reserved depths, separate from all run tapes. -/
def slot (i : ℕ) : c.Inner :=
  (⟨i % c.pageCount, Nat.mod_lt _ (ScaleAux.pageCount_pos c)⟩,
   ⟨floorAt c c.p + ((i / c.pageCount) % room c), by
     have hlt := Nat.mod_lt (i / c.pageCount) (P09Aux.room_pos c)
     have hle : floorAt c c.p ≤ c.innerFill := by
       have := P09Aux.room_pos c; omega
     dsimp only [room] at hlt ⊢
     omega⟩)

lemma depth_slot (i : ℕ) : floorAt c c.p ≤ depth (slot c i) :=
  Nat.le_add_right ..

lemma slot_inj {i j} (hi : i < room c * c.pageCount) (hj : j < room c * c.pageCount)
    (e : slot c i = slot c j) : i = j := by
  have d : 0 < c.pageCount := ScaleAux.pageCount_pos c
  simp only [slot, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul d).mpr hi),
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul d).mpr hj),
    Prod.mk.injEq, Fin.mk.injEq, add_right_inj] at e
  rw [← Nat.mod_add_div i c.pageCount, e.1, e.2, Nat.mod_add_div]

variable {c : Scale} {f : Format c}

/-- Allocate floor(arc total/q)+1 chunks. -/
def chunks (a : f.Front) (e : f.Arc) : Part c :=
  ⟨(claim a e / c.q + 1) % limit c, Nat.mod_lt _ (limit_pos c)⟩

/-- Cable chunk location by public allocation. -/
def addr (a : f.Front) (e : f.Arc) (i : Part c) : c.Inner :=
  slot c ((spool (chunks a) e).val + i.val)

lemma chunks_gates : Gates (chunks (f := f)) (toll c (shield 100000)) := by
  let D0 := Deck.own f.Front
  have hper : ∀ e : f.Arc, Cost D0 (fun a : f.Front => chunks a e) (16 * (8 * c.dH)) := by
    intro e
    have hcl : Cost D0 (fun a : f.Front => claim a e) 0 :=
      CostAux.fin_val (CostAux.eval (CostAux.eval (CostAux.snd (CostAux.own f.Front)) e.1) e.2)
    have hdiv : Cost D0 (fun a : f.Front => claim a e / c.q) 0 := by
      have h1 := CostAux.map hcl (GatesAux.divTwo (c.dH - 20 * c.dp))
      exact CostAux.congr h1 (fun a => by rw [ScaleAux.q_pow2 c])
    have hlt1 : ∀ a : f.Front, claim a e / c.q < 2 ^ (8 * c.dH) := fun a => by
      have hrad : claim a e < rad c := (a.2 e.1 e.2).isLt
      unfold rad at hrad
      rw [c.H_eq, ← pow_mul, mul_comm c.dH 8] at hrad
      exact (Nat.div_le_self _ _).trans_lt hrad
    have hlt2 : ∀ _ : f.Front, (1 : ℕ) < 2 ^ (8 * c.dH) := fun _ => by
      have hpos : 1 ≤ 8 * c.dH := by
        have := c.dH_eq; have := ScaleAux.dJ_ge c; have := P09Aux.dp_ge_1000 c; omega
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
    have hadd : Cost D0 (fun a : f.Front => claim a e / c.q + 1) (16 * (8 * c.dH)) :=
      CostAux.le (CostAux.addN (8 * c.dH) hlt1 hlt2 hdiv (CostAux.const D0 1)) (by omega)
    have hmod : Cost D0 (fun a : f.Front => (claim a e / c.q + 1) % limit c) (16 * (8 * c.dH)) := by
      have h1 := CostAux.map hadd (GatesAux.modTwo (64 * c.dp))
      exact CostAux.congr (CostAux.le h1 (by omega)) (fun a => by rw [limit_pow2 c])
    exact CostAux.fin (fun a => Nat.mod_lt _ (limit_pos c)) hmod
  have hpi := CostAux.pi hper
  refine CostAux.le hpi ?_
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, FlatsIndstepDeployApiV1.shield_eq]
  have hArc := P09Aux.card_Arc_le f
  have hdH : 16 * (8 * c.dH) ≤ c.p ^ 2 := by
    have h1 := dH_le_p c
    have hp128 : 128 ≤ c.p := by
      have := P09Aux.dp_ge_1000 c; rw [c.p_eq]
      exact le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
    nlinarith
  calc Nat.card f.Arc * (16 * (8 * c.dH))
      ≤ (c.E / c.H * c.p ^ 3) * c.p ^ 2 := Nat.mul_le_mul hArc hdH
    _ = c.E / c.H * c.p ^ 5 := by ring
    _ ≤ toll c 100000 := by
        unfold toll
        rw [c.p_eq, ← pow_mul, mul_comm c.dp 5]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma slot_cost {σ : Type} [Finite σ] {D : Deck σ} {x : σ → ℕ} {k : ℕ}
    (hx : Cost D x k) (hxb : ∀ s, x s < 2 ^ (2 * c.h)) :
    Cost D (fun s => slot c (x s)) (k + 2 ^ 22 * c.h ^ 2) := by
  have hpc_lt : c.pageCount < 2 ^ (2 * c.h) := by
    refine (P09Aux.pageCount_le c).trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
    have := P09Aux.dp_mul_lt_h c 10001 (by decide)
    have := ScaleAux.h_pos c; omega
  have hrm_lt : room c < 2 ^ (2 * c.h) := by
    unfold room
    have h1 : c.innerFill < 2 ^ (2 * c.h) := by
      rw [P09Aux.innerFill_pow2 c]
      apply Nat.pow_lt_pow_right (by decide)
      have := P09Aux.dT_le_h_div c; have := ScaleAux.h_pos c; omega
    omega
  have hfl_lt : floorAt c c.p < 2 ^ (2 * c.h) := by
    rw [P09Aux.floorAt_p_pow2 c]
    apply Nat.pow_lt_pow_right (by decide)
    have := P09Aux.dT_le_h_div c; have := ScaleAux.h_pos c; omega
  have hsx : span x ≤ 2 * c.h := span_le_of_lt hxb
  have hspc : span (fun _ : σ => c.pageCount) ≤ 2 * c.h := span_le_of_lt (fun _ => hpc_lt)
  let qrF : σ → ℕ × ℕ := fun s => (x s / c.pageCount, x s % c.pageCount)
  have hqr := CostAux.qrNat hx (CostAux.const D c.pageCount)
  let D1 := deckAdd D qrF
  have hq : Cost D1 (fun s => (qrF s).1) 0 := CostAux.fst (CostAux.last D qrF)
  have hr : Cost D1 (fun s => (qrF s).2) 0 := CostAux.snd (CostAux.last D qrF)
  have hmod := CostAux.modNat hq (CostAux.const D1 (room c))
  have hsq : span (fun s => (qrF s).1) ≤ 2 * c.h :=
    span_le_of_lt (fun s => (Nat.div_le_self _ _).trans_lt (hxb s))
  have hsrm : span (fun _ : σ => room c) ≤ 2 * c.h := span_le_of_lt (fun _ => hrm_lt)
  have hadd := CostAux.addN (2 * c.h)
    (fun _ => hfl_lt)
    (fun s => (Nat.mod_lt _ (P09Aux.room_pos c)).trans hrm_lt)
    (CostAux.const D1 (floorAt c c.p)) hmod
  have hpair := CostAux.pair
    (CostAux.fin (fun s => Nat.mod_lt _ (ScaleAux.pageCount_pos c)) hr)
    (CostAux.fin (n := c.innerFill) (fun s => by
      have hlt := Nat.mod_lt ((qrF s).1) (P09Aux.room_pos c)
      have hle : floorAt c c.p ≤ c.innerFill := by have := P09Aux.room_pos c; omega
      omega) hadd)
  have htot := CostAux.bind hqr hpair
  refine CostAux.congr (CostAux.le htot ?_) (fun _ => rfl)
  rw [FlatsIndstepDeployApiV1.shield_eq]
  have hhpos : 1 ≤ c.h := ScaleAux.h_pos c
  have h1 : span x * (65536 * (1 + span x + span (fun _ : σ => c.pageCount))) ≤
      (2 * c.h) * (65536 * (1 + 2 * c.h + 2 * c.h)) := by gcongr
  have h2 : span (fun s => (qrF s).1) *
      (65536 * (1 + span (fun s => (qrF s).1) + span (fun _ : σ => room c))) ≤
      (2 * c.h) * (65536 * (1 + 2 * c.h + 2 * c.h)) := by gcongr
  nlinarith

lemma addr_gates : Gates (addr (f := f)) (toll c (shield 10000000)) := by
  have _ : Finite f.Front := bus_finite f.Front
  let D0 := Deck.own f.Front
  let hF : f.Front → f.Arc → Span f.Arc (limit c) := fun a => spool (chunks a)
  have hhF : Cost D0 hF
      (toll c (shield 100000) +
        2 ^ shield 120 * sortCost (Nat.card f.Arc) (width Unit + Nat.clog 2 (limit c))) :=
    CostAux.map (chunks_gates (f := f)) (spool.gates (I := f.Arc) (d := limit c))
  let D1 := deckAdd D0 hF
  have hbound_idx : ∀ (a : f.Front) (e : f.Arc) (i : Part c),
      (hF a e).val + i.val < 2 ^ (2 * c.h) := by
    intro a e i
    have h1 : (hF a e).val < Nat.card f.Arc * limit c + 1 := (hF a e).isLt
    have h2 : i.val < limit c := i.isLt
    have hArc : Nat.card f.Arc ≤ toll c 3 := P09Aux.card_Arc_le_toll f
    have hlim : limit c = 2 ^ (64 * c.dp) := limit_pow2 c
    set e0 := c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH
    have hprod : Nat.card f.Arc * limit c ≤ 2 ^ (e0 + 67 * c.dp) := by
      calc Nat.card f.Arc * limit c
          ≤ toll c 3 * 2 ^ (64 * c.dp) := by rw [← hlim]; exact Nat.mul_le_mul_right _ hArc
        _ = 2 ^ (e0 + 3 * c.dp + 64 * c.dp) := by rw [P09Aux.toll_pow2 c 3, ← pow_add]
        _ = 2 ^ (e0 + 67 * c.dp) := by congr 1; omega
    have hlt2h : 2 ^ (e0 + 67 * c.dp + 2) ≤ 2 ^ (2 * c.h) := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp only [e0]
      have := P09Aux.dT_le_h_div c; have := P09Aux.dp_mul_lt_h c 10070 (by decide)
      have := ScaleAux.dp_ge c
      have hh100 : 100 ≤ c.h := by
        have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
        have := P09Aux.dp_ge_1000 c; omega
      omega
    have hlim_le : limit c ≤ 2 ^ (e0 + 67 * c.dp) := by
      rw [hlim]; apply Nat.pow_le_pow_right (by decide); omega
    have hpow2 : 2 ^ (e0 + 67 * c.dp + 2) = 4 * 2 ^ (e0 + 67 * c.dp) := by
      rw [pow_add, mul_comm]; norm_num
    omega
  have hper : ∀ (e : f.Arc) (i : Part c),
      Cost D1 (fun a : f.Front => slot c ((hF a e).val + i.val))
        (16 * (2 * c.h) + 2 ^ 22 * c.h ^ 2) := by
    intro e i
    have hhe : Cost D1 (fun a : f.Front => (hF a e).val) 0 :=
      CostAux.fin_val (CostAux.eval (CostAux.last D0 hF) e)
    have hsum : Cost D1 (fun a : f.Front => (hF a e).val + i.val) (16 * (2 * c.h)) :=
      CostAux.le (CostAux.addN (2 * c.h)
        (fun a => lt_of_le_of_lt (Nat.le_add_right _ i.val) (hbound_idx a e i))
        (fun a => lt_of_le_of_lt (Nat.le_add_left _ _) (hbound_idx a e i))
        hhe (CostAux.const D1 i.val)) (by omega)
    exact slot_cost hsum (fun a => hbound_idx a e i)
  have hbody : Cost D1 (fun (a : f.Front) (e : f.Arc) (i : Part c) =>
      slot c ((hF a e).val + i.val))
      (∑ _e : f.Arc, ∑ _i : Part c, (16 * (2 * c.h) + 2 ^ 22 * c.h ^ 2)) :=
    CostAux.pi fun e => CostAux.pi fun i => hper e i
  have htot := CostAux.bind hhF hbody
  refine CostAux.le htot ?_
  rw [sum_const, card_univ, smul_eq_mul, sum_const, card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin]
  have h1 : toll c (shield 100000) ≤ toll c 1000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq]; exact P09Aux.toll_mono c (by decide)
  have h2 : 2 ^ shield 120 * sortCost (Nat.card f.Arc) (width Unit + Nat.clog 2 (limit c)) ≤
      toll c 1000000 := by
    rw [FlatsIndstepDeployApiV1.shield_eq, FlatsIndstepDeployApiV1.width_unit, zero_add, limit_pow2 c, Nat.clog_pow 2 _ (by decide)]
    apply P09Aux.sortCost_le_toll c (a := 3) (b := 2) (by decide) (by decide)
      (P09Aux.card_Arc_le_toll f) ?_ (by decide)
    have hdp := P09Aux.dp_ge_1000 c
    calc 64 * c.dp ≤ 2 ^ 6 * 2 ^ c.dp := by
          have : c.dp ≤ 2 ^ c.dp := Nat.lt_two_pow_self.le; omega
      _ = 2 ^ (6 + c.dp) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * c.dp) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : Nat.card f.Arc * (limit c * (16 * (2 * c.h) + 2 ^ 22 * c.h ^ 2)) ≤ toll c 1000000 := by
    have hdp := P09Aux.dp_ge_1000 c
    have hhpos := ScaleAux.h_pos c
    have hcost : 16 * (2 * c.h) + 2 ^ 22 * c.h ^ 2 ≤ 2 ^ (20001 * c.dp) := by
      have hle : 16 * (2 * c.h) + 2 ^ 22 * c.h ^ 2 ≤ 2 ^ 23 * c.h ^ 2 := by nlinarith
      refine hle.trans ?_
      rw [ScaleAux.h_pow2 c, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc Nat.card f.Arc * (limit c * (16 * (2 * c.h) + 2 ^ 22 * c.h ^ 2))
        ≤ toll c 3 * (2 ^ (64 * c.dp) * 2 ^ (20001 * c.dp)) := by
          rw [← limit_pow2 c]
          exact Nat.mul_le_mul (P09Aux.card_Arc_le_toll f) (Nat.mul_le_mul_left _ hcost)
      _ = toll c 3 * 2 ^ (20065 * c.dp) := by rw [← pow_add]; congr 2; omega
      _ ≤ toll c 1000000 := P09Aux.toll_mul_pow2_le c (by decide)
  have h10000 : toll c (shield 10000000) = toll c 10000000 := by rw [FlatsIndstepDeployApiV1.shield_eq]
  rw [h10000, P09Aux.toll_pow2 c 10000000]
  have h100 := P09Aux.toll_pow2 c 1000000
  have hdp := P09Aux.dp_ge_1000 c
  have h4 : 3 * toll c 1000000 ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 10000000 * c.dp) := by
    rw [h100]
    calc 3 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000 * c.dp)
        ≤ 2 ^ 2 * 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000 * c.dp) := by
          gcongr; decide
      _ = 2 ^ (2 + (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 1000000 * c.dp)) :=
          (pow_add _ _ _).symm
      _ ≤ 2 ^ (c.dT + (c.h + 10000 * c.dp - 4 * c.S) - c.dH + 10000000 * c.dp) :=
          Nat.pow_le_pow_right (by decide) (by omega)
  omega

namespace Point

variable {k : Index f} (x : k.Point)

lemma chunks_eq (e : f.Arc) :
    (chunks x.front e).val = claim x.front e / c.q + 1 := by
  apply Nat.mod_eq_of_lt
  rw [← x.bits_sum]
  have hsum : ∑ i : f.X, (x.bits e i).val ≤ Nat.card f.X * f.loadCap := by
    calc ∑ i : f.X, (x.bits e i).val
        ≤ ∑ _i : f.X, f.loadCap := sum_le_sum fun i _ => Nat.le_of_lt_succ (x.bits e i).isLt
      _ = Nat.card f.X * f.loadCap := by simp [Nat.card_eq_fintype_card]
  have hX : Nat.card f.X ≤ 2 ^ (20 * c.dp + lo c) := by
    rw [P09Aux.card_X_eq f]
    apply Nat.pow_le_pow_right (by decide)
    have := f.high; unfold hi at this; omega
  have hL : f.loadCap ≤ 2 ^ (2002 * c.dp) := by
    have h1 := P09Aux.loadCap_le f
    rwa [c.p_eq, ← pow_mul, mul_comm c.dp 2002] at h1
  have hq : c.q = 2 ^ (lo c + 2000 * c.dp) := by
    rw [ScaleAux.q_pow2 c, ← P09Aux.lo_add_block_eq' c]; unfold block; rw [FlatsIndstepDeployApiV1.shield_eq]
  have hdiv : (∑ i : f.X, (x.bits e i).val) / c.q ≤ 2 ^ (22 * c.dp) := by
    have hnum : ∑ i : f.X, (x.bits e i).val ≤ 2 ^ (lo c + 2022 * c.dp) := by
      calc ∑ i : f.X, (x.bits e i).val
          ≤ 2 ^ (20 * c.dp + lo c) * 2 ^ (2002 * c.dp) := hsum.trans (Nat.mul_le_mul hX hL)
        _ = 2 ^ (lo c + 2022 * c.dp) := by rw [← pow_add]; congr 1; omega
    calc (∑ i : f.X, (x.bits e i).val) / c.q
        ≤ 2 ^ (lo c + 2022 * c.dp) / 2 ^ (lo c + 2000 * c.dp) := by
          rw [hq]; exact Nat.div_le_div_right hnum
      _ = 2 ^ (22 * c.dp) := by
          rw [Nat.pow_div (by omega) (by decide)]; congr 1; omega
  rw [limit_pow2 c]
  have hdp := P09Aux.dp_ge_1000 c
  have hlt : 2 ^ (22 * c.dp) + 1 < 2 ^ (64 * c.dp) := by
    have h2 : 2 * 2 ^ (22 * c.dp) ≤ 2 ^ (64 * c.dp) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 2 ≤ 2 ^ (22 * c.dp) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  omega

lemma chunks_sum : (∑ e, (chunks x.front e).val) ≤ room c * c.pageCount := by
  calc
    _ ≤ total x.front / c.q + Fintype.card f.Arc := by
      simp only [x.chunks_eq, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, total]
      refine Nat.add_le_add_right ?_ _
      rw [Nat.le_div_iff_mul_le (ScaleAux.q_pos c), sum_mul]
      exact sum_le_sum fun _ _ => Nat.div_mul_le_self ..
    _ ≤ _ := by
      rw [x.total_eq, ← Nat.card_eq_fintype_card]
      have hdp := P09Aux.dp_ge_1000 c
      have hdpS := ScaleAux.dp_ge c
      have hdJ := ScaleAux.dJ_ge c
      have hdT := ScaleAux.dT_ge c
      have hdH := c.dH_eq
      have hdHT := P09Aux.dH_le_dT c
      have hdTh := P09Aux.dT_le_h_div c
      have hRdp := P09Aux.R_le_dp c
      have hR := ScaleAux.R_ge c
      have hR0 := ScaleAux.R0_ge c
      have hM := ScaleAux.M_ge c
      have hdS := ScaleAux.dS_ge c
      have hS := ScaleAux.S_ge c
      set eP := c.h + 10000 * c.dp - 4 * c.S
      set eE := c.dT + eP
      set qL := c.dH - 20 * c.dp
      have h1 : x.row.web.W / c.q ≤ 2 ^ (eE - qL - 2000 * c.R - 1) := by
        have hW : x.row.web.W ≤ target c := x.W
        unfold target at hW
        rw [ScaleAux.E_pow2 c, c.r_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, mul_comm c.R 4000,
          Nat.pow_div (by omega) (by decide)] at hW
        calc x.row.web.W / c.q
            ≤ 2 ^ (eE - 4000 * c.R) / 2 ^ qL := by
              rw [ScaleAux.q_pow2 c]; exact Nat.div_le_div_right hW
          _ = 2 ^ (eE - 4000 * c.R - qL) := by
              apply Nat.pow_div _ (by decide)
              dsimp only [eE, eP, qL]; omega
          _ ≤ 2 ^ (eE - qL - 2000 * c.R - 1) := by
              apply Nat.pow_le_pow_right (by decide)
              dsimp only [eE, eP, qL]; omega
      have h2 : Nat.card f.Arc ≤ 2 ^ (eE - qL - 2000 * c.R - 1) := by
        refine (P09Aux.card_Arc_le_toll f).trans ?_
        rw [P09Aux.toll_pow2 c 3]
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [eE, eP, qL]; omega
      have h3 : 2 ^ (eE - qL - 2000 * c.R) ≤ room c * c.pageCount := by
        unfold room
        calc 2 ^ (eE - qL - 2000 * c.R)
            = 2 ^ ((2 * c.dT - 2000 * c.R - 1) + (eP - qL - c.dT + 1)) := by
              congr 1; dsimp only [eE, eP, qL]; omega
          _ = 2 ^ (2 * c.dT - 2000 * c.R - 1) * 2 ^ (eP - qL - c.dT + 1) := pow_add _ _ _
          _ ≤ (c.innerFill - floorAt c c.p) * c.pageCount :=
              Nat.mul_le_mul (P09Aux.room_ge_pow2 c) (P09Aux.pageCount_ge c)
      have h4 : 2 * 2 ^ (eE - qL - 2000 * c.R - 1) = 2 ^ (eE - qL - 2000 * c.R) := by
        have hpos : 1 ≤ eE - qL - 2000 * c.R := by dsimp only [eE, eP, qL]; omega
        rw [mul_comm, ← pow_succ]
        congr 1; omega
      omega

lemma addr_inj {e e'} {i j : Part c}
    (hi : i < chunks x.front e) (hj : j < chunks x.front e')
    (h : addr x.front e i = addr x.front e' j) : e = e' ∧ i = j := by
  have small (e) (i : Part c) (hi : i < chunks x.front e) :
      (spool (chunks x.front) e).val + i.val < room c * c.pageCount :=
    ((Nat.add_lt_add_left hi _).trans_le (spool.fits _ e)).trans_le x.chunks_sum
  obtain ⟨he, eq⟩ := spool.inj (chunks x.front) hi hj
    (slot_inj c (small _ _ hi) (small _ _ hj) h)
  exact ⟨he, Fin.ext eq⟩

/-- Bit index within the arc. -/
def off (e : f.Arc) (i : f.X) (j : ℕ) :=
  (spool (x.bits e) i).val + j

lemma part_valid (e : f.Arc) (i : f.X) (j : ℕ)
    (h : j < x.row.width ((e.1, i), e.2)) :
    part c (x.off e i j) < chunks x.front e ∧
    (part c (x.off e i j)).val = x.off e i j / c.q := by
  have small : x.off e i j / c.q < (chunks x.front e).val := by
    rw [x.chunks_eq, Nat.lt_succ_iff, ← x.bits_sum]
    apply Nat.div_le_div_right
    rw [← x.bits_eq e] at h
    exact (Nat.add_le_add_left h.le _).trans (spool.fits _ _)
  have he := Nat.mod_eq_of_lt (small.trans (chunks x.front e).isLt)
  exact ⟨he.trans_lt small, he⟩

/-- Location of one payload bit. -/
def loc (z : Cable f.D f.B f.X) (j : ℕ) : SiteBit c :=
  let e := (z.1.1, z.2)
  let n := x.off e z.1.2 j
  (addr x.front e (part c n), pin c n)

lemma inj : Ribbon.Injective x.row.width x.loc := by
  rintro ⟨⟨v, i⟩, d⟩ ⟨⟨v', i'⟩, d'⟩ j hj j' hj' h
  simp only [loc, pin, Prod.mk.injEq, Fin.mk.injEq] at h
  have a := x.part_valid (v, d) i j hj
  have b := x.part_valid (v', d') i' j' hj'
  obtain ⟨he, p⟩ := x.addr_inj a.1 b.1 h.1
  cases he
  have n : x.off (v, d) i j = x.off (v, d) i' j' := by
    rw [← Nat.mod_add_div (x.off (v, d) i j) c.q, h.2, ← a.2, p, b.2, Nat.mod_add_div]
  rw [← x.bits_eq (v, d)] at hj hj'
  obtain ⟨rfl, rfl⟩ := spool.inj _ hj hj' n
  exact ⟨rfl, rfl⟩

/-- Cable tape for leaf. -/
def payload : Tape c ↥(x.row.input) := Ribbon.tape _ _ x.inj

lemma fee : x.payload.fee = x.row.web.W :=
  (Ribbon.tape_fee _ _ x.inj).trans (Fintype.sum_prod_type _)

lemma after {n} (h : n ≤ c.p) : x.payload.After (floorAt c n) :=
  fun _ => (Nat.mul_le_mul_right _ h).trans (depth_slot ..)

lemma get (u z) : (x.payload.get u).val z =
    Ribbon.parse (x.row.width z) (fun j => u (x.loc z j).1 (x.loc z j).2) := rfl

end Point

end Index

end PackageSec

/-! ## 4. `Bench` (`Press/Bench.lean`) -/

section BenchSec

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Incident arc side. -/
abbrev Side := Port f.D

/-- Line slot. -/
abbrev Jack := Vec f.n × f.J

/-- Input names for evaluation job. -/
abbrev Name := Unit ⊕ f.Side ⊕ f.Jack ⊕ (f.Side × Index.Part c)

end Format

namespace Index

variable (f : Format c)

/-- Data for key: shifts to source lane, exterior presences/shifts, chunk counts. -/
structure Panel where
  turn : f.Side → f.X
  ext : f.Jack → Option (Stripe c)
  want : f.Side → Part c

def panelEquiv (f : Format c) :
    Panel f ≃ (f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Part c) where
  toFun p := (p.turn, p.ext, p.want)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

instance : Bus (Panel f) := Bus.equiv (panelEquiv f)

instance : Finite (Bus.Pin (Panel f)) :=
  inferInstanceAs (Finite (Bus.Pin
    ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Part c))))

lemma card_name_le (f : Format c) : Fintype.card f.Name ≤ c.maxInputs := by
  unfold Format.Name Format.Side Format.Jack Port Part Scale.maxInputs
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, card_vec, FlatsIndstepDeployApiV1.shield_eq,
    ← Nat.card_eq_fintype_card (α := f.D), ← Nat.card_eq_fintype_card (α := f.J)]
  have hD : Nat.card f.D ≤ c.p := f.dirs.trans (P09Aux.M_le_p c)
  have hJ : Nat.card f.J ≤ c.p := f.slots.trans f.early
  have h2n : 2 ^ f.n ≤ c.p ^ 20 := by
    rw [c.p_eq, ← pow_mul, mul_comm c.dp 20]
    exact Nat.pow_le_pow_right (by decide) f.high
  have hp := p_ge_100 c
  have hp1 : 1 ≤ c.p ^ 65 := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
  have hp2 : c.p ≤ c.p ^ 65 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 65)
  have hp21 : c.p ^ 21 ≤ c.p ^ 65 := p_pow_le_p_pow c (by decide)
  have hA : Nat.card f.D * 2 ≤ 2 * c.p ^ 65 := by nlinarith
  have hB : 2 ^ f.n * Nat.card f.J ≤ c.p ^ 65 := by
    calc 2 ^ f.n * Nat.card f.J ≤ c.p ^ 20 * c.p := Nat.mul_le_mul h2n hJ
      _ = c.p ^ 21 := by ring
      _ ≤ c.p ^ 65 := hp21
  have hC : Nat.card f.D * 2 * limit c ≤ 2 * c.p ^ 65 := by
    unfold limit
    calc Nat.card f.D * 2 * c.p ^ 64 ≤ c.p * 2 * c.p ^ 64 := by gcongr
      _ = 2 * c.p ^ 65 := by ring
  have h6 : 6 * c.p ^ 65 ≤ c.p ^ 128 := mul_p_pow_le c (by omega) (by decide)
  omega

lemma width_panel_le (f : Format c) : width (Panel f) ≤ c.p ^ 23 := by
  change width ((f.Side → f.X) × (f.Jack → Option (Stripe c)) × (f.Side → Part c)) ≤ _
  rw [width_prod, width_prod, FlatsIndstepDeployApiV1.width_pi, FlatsIndstepDeployApiV1.width_pi, FlatsIndstepDeployApiV1.width_pi, tally_eq, tally_eq, tally_eq,
    sum_const, sum_const, sum_const, card_univ, card_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hSide : Fintype.card f.Side ≤ 2 * c.p := by
    unfold Format.Side Port
    rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card]
    have := f.dirs.trans (P09Aux.M_le_p c); omega
  have hJack : Fintype.card f.Jack ≤ c.p ^ 21 := by
    unfold Format.Jack
    rw [Fintype.card_prod, card_vec, ← Nat.card_eq_fintype_card]
    have h2n : 2 ^ f.n ≤ c.p ^ 20 := by
      rw [c.p_eq, ← pow_mul, mul_comm c.dp 20]
      exact Nat.pow_le_pow_right (by decide) f.high
    calc 2 ^ f.n * Nat.card f.J ≤ c.p ^ 20 * c.p := Nat.mul_le_mul h2n (f.slots.trans f.early)
      _ = c.p ^ 21 := by ring
  have hX : width f.X ≤ c.p := by
    change width (Vec f.n × Vec (lo c)) ≤ c.p
    rw [width_prod, Circuit.width_vec, Circuit.width_vec]
    have h1 := f.high; have h2 := hi_add_lo_add_block c; have h3 := dH_le_p c; omega
  have hOpt : width (Option (Stripe c)) ≤ c.p + 1 := by
    change width (Option (Vec (lo c))) ≤ c.p + 1
    rw [width_option, Circuit.width_vec]
    have h1 := hi_add_lo_add_block c; have h2 := dH_le_p c; omega
  have hPart : width (Part c) ≤ 64 * c.p := by
    unfold Part
    rw [FlatsIndstepDeployApiV1.width_fin, limit_pow2 c, Nat.clog_pow 2 _ (by decide)]
    have hdp : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
    omega
  have hp := p_ge_100 c
  have h1 : Fintype.card f.Side * width f.X ≤ 2 * c.p ^ 2 := by
    calc Fintype.card f.Side * width f.X ≤ (2 * c.p) * c.p := Nat.mul_le_mul hSide hX
      _ = 2 * c.p ^ 2 := by ring
  have h2 : Fintype.card f.Jack * width (Option (Stripe c)) ≤ 2 * c.p ^ 22 := by
    have hOpt2 : width (Option (Stripe c)) ≤ 2 * c.p := by omega
    calc Fintype.card f.Jack * width (Option (Stripe c))
        ≤ c.p ^ 21 * (2 * c.p) := Nat.mul_le_mul hJack hOpt2
      _ = 2 * c.p ^ 22 := by ring
  have h3 : Fintype.card f.Side * width (Part c) ≤ 128 * c.p ^ 2 := by
    calc Fintype.card f.Side * width (Part c) ≤ (2 * c.p) * (64 * c.p) := Nat.mul_le_mul hSide hPart
      _ = 128 * c.p ^ 2 := by ring
  have hp2 : c.p ^ 2 ≤ c.p ^ 22 := p_pow_le_p_pow c (by decide)
  have h132 : 132 * c.p ^ 22 ≤ c.p ^ 23 := by
    have hp200 : 132 ≤ c.p := by
      have hdp := P09Aux.dp_ge_1000 c; rw [c.p_eq]
      exact le_trans (by decide : 132 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
    exact mul_p_pow_le c hp200 (by decide)
  omega

variable {f : Format c}

/-- Row file input. -/
def main : f.Name := .inl ()

/-- Offset file input. -/
def index (p : f.Side) : f.Name := .inr (.inl p)

/-- Exterior input name. -/
def line (j : f.Jack) : f.Name := .inr (.inr (.inl j))

/-- Cable input name. -/
def plug (p : f.Side) (i : Part c) : f.Name := .inr (.inr (.inr (p, i)))

namespace Panel

variable (w : Panel f)

/-- Name active. -/
def on : f.Name → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (.inl j)) => (w.ext j).isSome
  | .inr (.inr (.inr (p, i))) => i < w.want p

/-- Port assignment to active names. -/
def ports : Ports c f.Name :=
  Ports.make {a | w.on a} ⟨main, mem_filter.mpr ⟨mem_univ _, trivial⟩⟩
    ((card_le_univ _).trans (card_name_le f))

lemma live (n) : n ∈ w.ports.live ↔ w.on n := mem_filter.trans (and_iff_right (mem_univ _))

/-- Present lines. -/
def wired : Finset f.Jack := {j | (w.ext j).isSome}

lemma sum (cost : f.Name → ℕ) :
    ∑ n ∈ w.ports.live, cost n =
      cost main + (∑ p, cost (index p)) + (∑ j ∈ w.wired, cost (line j)) +
        ∑ p, ∑ i ∈ Iio (w.want p), cost (plug p i) := by
  change ∑ n ∈ univ.filter (fun a => w.on a), cost n = _
  rw [sum_filter]
  have h (p) : Iio (w.want p) = univ.filter (fun i => i < w.want p) := by ext; simp
  simp only [wired, h, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, on,
    index, plug, line, main]
  simp only [univ_unique, PUnit.default_eq_unit, ↓reduceIte, sum_singleton]
  have hass : ∀ a b c d : ℕ, a + (b + (c + d)) = a + b + c + d := fun _ _ _ _ => by omega
  rw [hass]
  congr!
  · exact congrArg (@ite ℕ _) (Subsingleton.elim _ _)
  · exact congrArg (@ite ℕ _) (Subsingleton.elim _ _)

lemma arity : w.ports.size.val + 1 =
    1 + Fintype.card f.Side + w.wired.card + ∑ p, (w.want p).val := by
  rw [Ports.arity]
  simpa using w.sum (fun _ => 1)

end Panel

variable (k : Index f) (a : f.Front) (v : f.B)

/-- Source base and shift of an incident arc. -/
def origin (p : f.Side) :=
  if p.2 then a.1.graph.dart v p else (v, 0)

/-- Incident arc. -/
def arc (p : f.Side) : f.Arc := ((origin a v p).1, p.1)

/-- Exterior line assigned at slot. -/
def socket (j : f.Jack) := a.1.lines v j.1 j.2

/-- Build key data. -/
def panel : Panel f where
  turn p := (origin a v p).2
  ext j := (socket a v j).map Prod.snd
  want p := chunks a (arc a v p)

/-- Fallback exterior address. -/
def dummy (c : Scale) : c.Outer :=
  (⟨0, ScaleAux.pageCount_pos c⟩, ⟨0, ScaleAux.extFill_pos c⟩)

/-- Exterior chunk address. -/
def input (j : f.Jack) : c.Outer :=
  ((socket a v j).getD (dummy c, 0)).1

/-- Address by input name. -/
def sources : f.Name → Ref c :=
  concat (fun _ => inner (k.s.p.loc v)) <|
    concat (fun p => inner (k.p.loc (arc a v p).1)) <|
      concat (fun j => outer (input a v j))
        (fun r => inner (addr a (arc a v r.1) r.2))

/-- Evaluation job for a base. -/
def job (key : Panel f → c.TaskKey) (a : f.Front) (v : f.B) :=
  (panel a v).ports.job (key (panel a v)) (k.sources a v)

lemma input_ok (j) (o t) (h : socket a v j = some (o, t)) :
    j ∈ (panel a v).wired ∧ input a v j = o ∧ (panel a v).ext j = some t := by
  simp [input, panel, h, Panel.wired]

lemma wired (j) (h : j ∈ (panel a v).wired) :
    ∃ t, socket a v j = some (input a v j, t) := by
  cases e : socket a v j with
  | none => simp [panel, Panel.wired, e] at h
  | some u => exact ⟨u.2, by simp [input, e]⟩

lemma hits {A : Type} (s : Finset A) {n} (loc : A → c.Page × Fin n) (inj : Set.InjOn loc ↑s)
    (p : c.Page) : (∑ i ∈ s, if (loc i).1 = p then 1 else 0) ≤ n := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine le_trans (card_le_card_of_injOn (fun i => (loc i).2) (fun _ _ => mem_univ _) ?_) (by simp)
  intro i hi j hj e
  obtain ⟨hi, pi⟩ := mem_filter.mp hi
  obtain ⟨hj, pj⟩ := mem_filter.mp hj
  exact inj hi hj (Prod.ext (pi.trans pj.symm) e)

namespace Point

variable {k : Index f} (x : k.Point) (p : c.Page)

lemma arc_inj (s : f.Side) : Function.Injective (fun v => (arc x.front v s).1) := by
  by_cases h : s.2
  · simp only [arc, origin, h, ite_true]
    have left : Function.LeftInverse (fun v => (x.front.1.graph.dart v (rev s)).1)
        (fun v => (x.front.1.graph.dart v s).1) :=
      fun v => congrArg Prod.fst (x.ok.1.good.1 s (v, 0))
    exact left.injective
  · simp only [arc, origin, ite_eq_right h]; exact Function.injective_id (α := f.B)

/-- Charge exterior uses at most one exterior fill, by line thinness. -/
lemma hits_line :
    (∑ v, ∑ j ∈ (panel x.front v).wired, if (input x.front v j).1 = p then 1 else 0) ≤
      c.extFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, f.Jack) => input x.front i.1 i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  obtain ⟨_, hw⟩ := wired x.front v j (mem_sigma.mp h).2
  obtain ⟨_, hw'⟩ := wired x.front v' j' (mem_sigma.mp h').2
  change input x.front v j = input x.front v' j' at e
  rw [e] at hw
  cases show (v, j) = (v', j') from x.ok.1.thin.base hw hw'
  rfl

/-- Charge cable uses at most one inner fill per side, by allocation injectivity. -/
lemma hits_plug (s : f.Side) :
    (∑ v, ∑ i ∈ Iio ((panel x.front v).want s),
        if (addr x.front (arc x.front v s) i).1 = p then 1 else 0) ≤ c.innerFill := by
  rw [sum_sigma']
  apply hits _ (fun i : (Σ _ : f.B, Part c) => addr x.front (arc x.front i.1 s) i.2)
  rintro ⟨v, j⟩ h ⟨v', j'⟩ h' e
  have g : j < chunks x.front (arc x.front v s) := mem_Iio.mp (mem_sigma.mp h).2
  have g' : j' < chunks x.front (arc x.front v' s) := mem_Iio.mp (mem_sigma.mp h').2
  obtain ⟨he, rfl⟩ := x.addr_inj g g' e
  rw [x.arc_inj s (congrArg Prod.fst he)]

lemma uses (key) : (∑ v, (k.job key x.front v).uses p) ≤
    c.extFill + c.T ^ 2 / c.r ^ shield 1500 := by
  let b := ∑ _s : f.Side, c.innerFill
  have h : strip c + b + c.extFill + b ≤ c.extFill + c.T ^ 2 / c.r ^ shield 1500 := by
    have hside : strip c + b + b ≤ c.T ^ 2 / c.r ^ shield 1500 := by
      have hstrip : strip c ≤ c.innerFill := by
        rw [P09Aux.strip_pow2 c, P09Aux.innerFill_pow2 c]
        apply Nat.pow_le_pow_right (by decide)
        have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := ScaleAux.dp_ge c
        have := ScaleAux.S_ge c; have := ScaleAux.dS_ge c; omega
      have hb : b = Fintype.card f.Side * c.innerFill := by
        simp [b]
      have hcard : Fintype.card f.Side ≤ 2 * c.M := by
        unfold Format.Side Port
        rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card]
        have := f.dirs; omega
      have hsum : strip c + b + b ≤ (1 + 4 * c.M) * c.innerFill := by
        rw [hb]; nlinarith
      refine hsum.trans ?_
      rw [P09Aux.innerFill_pow2 c, c.T_eq, c.r_eq, FlatsIndstepDeployApiV1.shield_eq, ← pow_mul, ← pow_mul,
        mul_comm c.dT 2, mul_comm c.R 1500,
        Nat.pow_div (by
          have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := P09Aux.R_le_dp c; omega)
          (by decide)]
      have h14M : 1 + 4 * c.M ≤ 2 ^ (500 * c.R) := by
        have hM := ScaleAux.M_ge c; have hR0 := ScaleAux.R0_ge c; have hR := ScaleAux.R_ge c
        have h1 : 1 + 4 * c.M ≤ 500 * c.R := by omega
        exact h1.trans Nat.lt_two_pow_self.le
      calc (1 + 4 * c.M) * 2 ^ (2 * c.dT - 2000 * c.R)
          ≤ 2 ^ (500 * c.R) * 2 ^ (2 * c.dT - 2000 * c.R) := Nat.mul_le_mul_right _ h14M
        _ = 2 ^ (500 * c.R + (2 * c.dT - 2000 * c.R)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (2 * c.dT - 1500 * c.R) := by
            apply Nat.pow_le_pow_right (by decide)
            have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; have := P09Aux.R_le_dp c; omega
    omega
  apply le_trans _ h
  simp only [job, Ports.uses, Panel.sum, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (k.s.p.charge _) ?_) (x.hits_line _)) ?_
  · rw [sum_comm]
    exact sum_le_sum fun s _ => hits univ
      (fun v => k.p.loc (arc x.front v s).1)
      ((k.p.loc.injective.comp (x.arc_inj s)).injOn) p
  · rw [sum_comm]
    exact sum_le_sum fun s _ => x.hits_plug p s

end Point

end Index

end BenchSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
