import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.UpperFlatsHwAssembledV1
import Conjectures.Bsd.UpperFlatsEucInductionV1
import Conjectures.Bsd.UpperFlatsEucFrameApiV1
import Conjectures.Bsd.UpperFlatsEucMeshApiV1
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1
import Conjectures.Bsd.UpperSsFlatsBarrierV3.StampApi
import Conjectures.Bsd.FlatsIndstepDeployApiV1
import Conjectures.Bsd.FlatsIndstepSpeedPairV1
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1
import Conjectures.Bsd.FlatsIndstepDiagCloseV1
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P13LayerStepIterationResult

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3Aux

open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.PatchUpperFaithfulV2
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

private lemma shieldV2_eq (n : ℕ) : V2.shieldV2 n = n :=
  (Classical.choice (show Nonempty { x : ℕ // x = n } from ⟨⟨n, rfl⟩⟩)).property

private lemma shield_eq (n : ℕ) : shield n = n :=
  (Classical.choice (show Nonempty { x // x = n } from ⟨⟨n, rfl⟩⟩)).property

private lemma add64_le_two_pow : ∀ m : ℕ, 64 ≤ m → m + 64 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

private lemma gap_mul_le_two_pow {n : ℕ} (hn : 128 ≤ n) :
    scaleGap * n ≤ 2 ^ n := by
  have hg : scaleGap ≤ 2 ^ 64 := by
    rw [scaleGap, shield_eq]
    decide
  have hm : n ≤ 2 ^ (n - 64) := by
    have h1 := add64_le_two_pow (n - 64) (by omega)
    omega
  calc scaleGap * n
      ≤ 2 ^ 64 * 2 ^ (n - 64) := Nat.mul_le_mul hg hm
    _ = 2 ^ (64 + (n - 64)) := (pow_add 2 64 (n - 64)).symm
    _ = 2 ^ n := by congr 1; omega

private lemma contradiction_of_large_false {k : ℕ} (hk : 1 ≤ k)
    (h : Scale.Large k (fun _ => False)) : False := by
  have hgap_pos : 1 ≤ scaleGap := by rw [scaleGap, shield_eq]; decide
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp h
  let M : ℕ := max (max M₀ k) scaleGap
  have hM_M0 : M₀ ≤ M := (le_max_left M₀ k).trans (le_max_left _ _)
  have hM_k : k ≤ M := (le_max_right M₀ k).trans (le_max_left _ _)
  have hM_gap : scaleGap ≤ M := le_max_right _ _
  obtain ⟨R0₀, hR0₀⟩ := Filter.eventually_atTop.mp (hM₀ M hM_M0)
  let R0 : ℕ := max R0₀ (scaleGap * M)
  have hR0_0 : R0₀ ≤ R0 := le_max_left _ _
  have hR0_low : scaleGap * M ≤ R0 := le_max_right _ _
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hR0₀ R0 hR0_0)
  let R : ℕ := max R₀ (scaleGap * R0)
  have hR_0 : R₀ ≤ R := le_max_left _ _
  have hR_low : scaleGap * R0 ≤ R := le_max_right _ _
  obtain ⟨dS₀, hdS₀⟩ := Filter.eventually_atTop.mp (hR₀ R hR_0)
  let dS : ℕ := max (max dS₀ (scaleGap * R)) 128
  have hdS_0 : dS₀ ≤ dS := (le_max_left _ _).trans (le_max_left _ _)
  have hdS_low : scaleGap * R ≤ dS := (le_max_right _ _).trans (le_max_left _ _)
  have hdS_128 : 128 ≤ dS := le_max_right _ _
  let S : ℕ := 2 ^ dS
  have hS_low : scaleGap * dS ≤ S := gap_mul_le_two_pow hdS_128
  have hM_le_dS : M ≤ dS := by
    have h1 : M ≤ R0 := (Nat.le_mul_of_pos_left M hgap_pos).trans hR0_low
    have h2 : R0 ≤ R := (Nat.le_mul_of_pos_left R0 hgap_pos).trans hR_low
    have h3 : R ≤ dS := (Nat.le_mul_of_pos_left R hgap_pos).trans hdS_low
    omega
  have hS_gapM : scaleGap * M ≤ S := (Nat.mul_le_mul_left scaleGap hM_le_dS).trans hS_low
  let dp : ℕ := M * S
  have hdp_low : scaleGap * S ≤ dp := Nat.mul_le_mul_right S hM_gap
  let dJ : ℕ := S ^ 2
  have hdJ_low : scaleGap * dp ≤ dJ := by
    change scaleGap * (M * S) ≤ S ^ 2
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_right S hS_gapM
  let dH : ℕ := 10 * dJ
  let dT : ℕ := S ^ 4
  have hS_gap : scaleGap ≤ S :=
    (Nat.le_mul_of_pos_right scaleGap (by omega : 0 < dS)).trans hS_low
  have hdT_low : scaleGap * dJ ≤ dT := by
    change scaleGap * S ^ 2 ≤ S ^ 4
    have hS2 : scaleGap ≤ S ^ 2 :=
      hS_gap.trans (by rw [sq]; exact Nat.le_mul_of_pos_right S (by omega))
    calc scaleGap * S ^ 2 ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul_right _ hS2
      _ = S ^ 4 := by ring
  let p : ℕ := 2 ^ dp
  let hval : ℕ := p ^ shield 10000
  have hh_low : scaleGap * dT ≤ hval := by
    have hS_le_dp : S ≤ dp := Nat.le_mul_of_pos_left S (by omega : 0 < M)
    have hgap_le_dp : scaleGap ≤ dp :=
      (Nat.le_mul_of_pos_right scaleGap (by omega : 0 < S)).trans hdp_low
    have hgap_lt_p : scaleGap ≤ p := hgap_le_dp.trans Nat.lt_two_pow_self.le
    have hS_lt_p : S ≤ p := hS_le_dp.trans Nat.lt_two_pow_self.le
    have h5_le : 5 ≤ shield 10000 := by rw [shield_eq]; decide
    have hpow5 : p ^ 5 ≤ hval := Nat.pow_le_pow_right Nat.one_le_two_pow h5_le
    calc scaleGap * dT
        = scaleGap * S ^ 4 := rfl
      _ ≤ p * p ^ 4 := Nat.mul_le_mul hgap_lt_p (Nat.pow_le_pow_left hS_lt_p 4)
      _ = p ^ 5 := by ring
      _ ≤ hval := hpow5
  let c : Scale := {
    k := k, M := M, R0 := R0, R := R, dS := dS, S := S,
    dp := dp, dJ := dJ, dH := dH, dT := dT,
    r0 := 2 ^ R0, r := 2 ^ R, s := 2 ^ S, p := p,
    J := 2 ^ dJ, H := 2 ^ dH, T := 2 ^ dT, h := hval,
    P := 2 ^ hval * hval / (2 ^ S) ^ 4,
    E := 2 ^ dT * (2 ^ hval * hval / (2 ^ S) ^ 4),
    q := 2 ^ dH / p ^ 20,
    k_upper := hM_k, k_lower := hk, M_lower := hM_gap,
    R0_lower := hR0_low, R_lower := hR_low, dS_lower := hdS_low,
    S_eq := rfl, S_lower := hS_low, dp_eq := rfl, dp_lower := hdp_low,
    dJ_eq := rfl, dJ_lower := hdJ_low, dH_eq := rfl, dT_eq := rfl, dT_lower := hdT_low,
    r0_eq := rfl, r_eq := rfl, s_eq := rfl, p_eq := rfl,
    J_eq := rfl, H_eq := rfl, T_eq := rfl, h_eq := rfl, h_lower := hh_low,
    P_eq := rfl, E_eq := rfl, q_eq := rfl
  }
  exact hdS₀ dS hdS_0 c rfl rfl rfl rfl rfl

private lemma barrier_arith
    {k M R0 R dS S dT r s h P E n : ℕ}
    (_hk1 : 1 ≤ k) (hkM : k ≤ M)
    (hgapM : 1000 ≤ M) (hR0 : 1000 * M ≤ R0) (hR : 1000 * R0 ≤ R)
    (hdS : 1000 * R ≤ dS) (hS_low : 1000 * dS ≤ S)
    (hdT : dT = S ^ 4) (hr : r = 2 ^ R) (hs : s = 2 ^ S)
    (hh_low : 1000 * dT ≤ h) (hP : P = 2 ^ h * h / s ^ 4) (hE : E = 2 ^ dT * P)
    (hnE : n ≤ E) :
    0 < E ∧
    E * (2 * k * (E / r ^ 900) + 3 * (4 * k + 2)) + (E * s ^ 500 + k * n) ≤
      E * (E / r ^ 500) ∧
    E * (3 * (4 * k + 2)) + k * n ≤ r * E := by
  have hM_le_R : M ≤ R := by omega
  have hR_le_dS : R ≤ dS := by omega
  have hdS_le_S : dS ≤ S := by omega
  have hS_ge : 1000 ≤ S := by omega
  have hS_le_S4 : S ≤ S ^ 4 := by
    calc S = S * 1 := (mul_one S).symm
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left S (Nat.one_le_pow 3 S (by omega))
      _ = S ^ 4 := by ring
  have h900R_le_dT : 900 * R ≤ dT := by rw [hdT]; omega
  have h4S_le_h : 4 * S ≤ h := by omega
  have hP_pos : 1 ≤ P := by
    rw [hP, hs, ← pow_mul]
    have h1 : 2 ^ (S * 4) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ h ≤ 2 ^ h * h := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using h1.trans h2)
  have hE_pos : 0 < E := by
    rw [hE]
    exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hd_eq : E / r ^ 900 = 2 ^ (dT - 900 * R) * P := by
    rw [hE, hr, ← pow_mul]
    have hsplit : 2 ^ dT * P = 2 ^ (R * 900) * (2 ^ (dT - 900 * R) * P) := by
      rw [← mul_assoc, ← pow_add]
      congr 2; omega
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hs_eq : E / r ^ 500 = 2 ^ (dT - 500 * R) * P := by
    rw [hE, hr, ← pow_mul]
    have hsplit : 2 ^ dT * P = 2 ^ (R * 500) * (2 ^ (dT - 500 * R) * P) := by
      rw [← mul_assoc, ← pow_add]
      congr 2; omega
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hr_ge : 13 * k + 6 ≤ r := by
    rw [hr]
    have h1 : 13 * k + 6 ≤ R := by omega
    exact h1.trans Nat.lt_two_pow_self.le
  have hacc : E * (3 * (4 * k + 2)) + k * n ≤ r * E := by
    have hkn : k * n ≤ E * k := by rw [mul_comm]; exact Nat.mul_le_mul_right k hnE
    calc E * (3 * (4 * k + 2)) + k * n
        ≤ E * (3 * (4 * k + 2)) + E * k := Nat.add_le_add_left hkn _
      _ = E * (13 * k + 6) := by ring
      _ ≤ E * r := Nat.mul_le_mul_left E hr_ge
      _ = r * E := mul_comm _ _
  have hterm1 : 2 * (2 * k * (E / r ^ 900)) ≤ E / r ^ 500 := by
    rw [hd_eq, hs_eq]
    have h4k_le : 4 * k ≤ 2 ^ (400 * R) := by
      have h1 : 4 * k ≤ 400 * R := by omega
      exact h1.trans Nat.lt_two_pow_self.le
    have hpow : 2 ^ (400 * R) * 2 ^ (dT - 900 * R) = 2 ^ (dT - 500 * R) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * (2 * k * (2 ^ (dT - 900 * R) * P))
        = (4 * k) * (2 ^ (dT - 900 * R) * P) := by ring
      _ ≤ 2 ^ (400 * R) * (2 ^ (dT - 900 * R) * P) := Nat.mul_le_mul_right _ h4k_le
      _ = 2 ^ (dT - 500 * R) * P := by rw [← mul_assoc, hpow]
  have hterm2 : 2 * (13 * k + 6 + s ^ 500) ≤ E / r ^ 500 := by
    rw [hs_eq, hs, ← pow_mul]
    have hlin : 13 * k + 6 ≤ 2 ^ (S * 500) := by
      have h1 : 13 * k + 6 ≤ S * 500 := by omega
      exact h1.trans Nat.lt_two_pow_self.le
    have hS4_big : 1000 * S + 2 ≤ S ^ 4 := by
      have h1 : 1000 * S + 2 ≤ 1001 * S := by omega
      have h2 : 1001 ≤ S ^ 3 := by
        have hS2 : 1000 ≤ S ^ 2 := by nlinarith
        nlinarith
      calc 1000 * S + 2 ≤ 1001 * S := h1
        _ ≤ S ^ 3 * S := Nat.mul_le_mul_right S h2
        _ = S ^ 4 := by ring
    have hexp : S * 500 + 2 ≤ dT - 500 * R := by rw [hdT]; omega
    calc 2 * (13 * k + 6 + 2 ^ (S * 500))
        ≤ 2 * (2 ^ (S * 500) + 2 ^ (S * 500)) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_right hlin _)
      _ = 2 ^ (S * 500 + 2) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 2 ^ (dT - 500 * R) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ 2 ^ (dT - 500 * R) * P := Nat.le_mul_of_pos_right _ (by omega)
  have hsum : 2 * k * (E / r ^ 900) + (13 * k + 6) + s ^ 500 ≤ E / r ^ 500 := by omega
  have hsave : E * (2 * k * (E / r ^ 900) + 3 * (4 * k + 2)) + (E * s ^ 500 + k * n) ≤
      E * (E / r ^ 500) := by
    have hkn : k * n ≤ E * k := by rw [mul_comm]; exact Nat.mul_le_mul_right k hnE
    calc E * (2 * k * (E / r ^ 900) + 3 * (4 * k + 2)) + (E * s ^ 500 + k * n)
        ≤ E * (2 * k * (E / r ^ 900) + 3 * (4 * k + 2)) + (E * s ^ 500 + E * k) :=
          Nat.add_le_add_left (Nat.add_le_add_left hkn _) _
      _ = E * (2 * k * (E / r ^ 900) + (13 * k + 6) + s ^ 500) := by ring
      _ ≤ E * (E / r ^ 500) := Nat.mul_le_mul_left E hsum
  exact ⟨hE_pos, hsave, hacc⟩

private lemma scale_barrier : BarrierAPI := by
  refine ⟨fun k _ hflat => ?_⟩
  refine Filter.Eventually.of_forall fun M =>
    Filter.Eventually.of_forall fun R0 =>
    Filter.Eventually.of_forall fun R =>
    Filter.Eventually.of_forall fun dS => ?_
  intro c hck _ _ _ _ htrip
  subst hck
  rcases htrip with ⟨n, hnE, hEnd, A, hfinA, hcard, d, hnear, hbd, hpaid⟩
  have hgap : 1000 ≤ scaleGap := by rw [scaleGap, shield_eq]; decide
  have hM : 1000 ≤ c.M := hgap.trans c.M_lower
  have hR0 : 1000 * c.M ≤ c.R0 := (Nat.mul_le_mul_right c.M hgap).trans c.R0_lower
  have hR : 1000 * c.R0 ≤ c.R := (Nat.mul_le_mul_right c.R0 hgap).trans c.R_lower
  have hdS : 1000 * c.R ≤ c.dS := (Nat.mul_le_mul_right c.R hgap).trans c.dS_lower
  have hS : 1000 * c.dS ≤ c.S := (Nat.mul_le_mul_right c.dS hgap).trans c.S_lower
  have hh : 1000 * c.dT ≤ c.h := (Nat.mul_le_mul_right c.dT hgap).trans c.h_lower
  have hEeq : c.E = 2 ^ c.dT * c.P := by rw [c.E_eq, c.T_eq]
  obtain ⟨hEpos, hsave, hacc⟩ := barrier_arith
    c.k_lower c.k_upper hM hR0 hR hdS hS c.dT_eq c.r_eq c.s_eq hh c.P_eq hEeq hnE
  rw [shield_eq] at hEnd hbd
  have hpaid' : PaidV3 (railViewV3 c.k A) d
      (((2 * c.k * c.E : ℕ) : ℝ) - ((c.E / c.r ^ 500 : ℕ) : ℝ)) := by
    simpa [Scale.fullPrice, Scale.tripSave, shield_eq] using hpaid
  exact Conjectures.Bsd.UpperFlatsBarrierOfEucV1
    c.k n c.E (c.E / c.r ^ 900) (c.E * c.s ^ 500) (c.E / c.r ^ 500) (c.r * c.E)
    c.k_lower hEpos hnE hEnd hsave hacc hflat
    ⟨A, hfinA, hcard, d, hnear, hbd, hpaid'⟩

private lemma p443_indstep_of_press
    (hPress : Conjectures.Bsd.ShaFlatsIndstepV1.PressFeedbackProp) :
    ∀ k : ℕ, 2 ≤ k → EucFlatOAI k → EucFlatOAI (k + 1) := by
  have hLaws := Conjectures.Bsd.UpperFlatsHwAssembledV1
  have hFrame := Conjectures.Bsd.UpperFlatsEucFrameApiV1 hLaws
  have hMesh := Conjectures.Bsd.UpperFlatsEucMeshApiV1 hLaws
  have hStamp := Conjectures.Bsd.UpperSsFlatsBarrierV3.StampApi.stampApi hLaws
  have hDeploy := Conjectures.Bsd.FlatsIndstepDeployApiV1
  have hPair := Conjectures.Bsd.FlatsIndstepSpeedPairV1
  have hBox := Conjectures.Bsd.FlatsIndstepSpeedBoxV1 hPair hStamp hFrame
  have hSpeed := Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1 hBox
  have hDiag := Conjectures.Bsd.FlatsIndstepDiagCloseV1
  have hFb := hPress hLaws hMesh hStamp hDeploy
  have hBar := scale_barrier
  intro k hk hflat
  by_contra hfail
  have h1 := hFb.feedback k (by omega) hfail
  have h2 := hSpeed.speed k hk hfail
  have h3 := hDiag.diagonal k hk
  have h4 := hBar.barrier k hk hflat
  have hall : Scale.Large k (fun _ => False) := by
    unfold Scale.Large at h1 h2 h3 h4 ⊢
    refine (h1.and (h2.and (h3.and h4))).mono fun M hM => ?_
    refine (hM.1.and (hM.2.1.and (hM.2.2.1.and hM.2.2.2))).mono fun R0 hR0 => ?_
    refine (hR0.1.and (hR0.2.1.and (hR0.2.2.1.and hR0.2.2.2))).mono fun R hR => ?_
    refine (hR.1.and (hR.2.1.and (hR.2.2.1.and hR.2.2.2))).mono fun dS hdS => ?_
    intro c hck hcM hcR0 hcR hcdS
    exact hdS.2.2.2 c hck hcM hcR0 hcR hcdS
      (hdS.2.2.1 c hck hcM hcR0 hcR hcdS
        (hdS.1 c hck hcM hcR0 hcR hcdS)
        (hdS.2.1 c hck hcM hcR0 hcR hcdS))
  exact contradiction_of_large_false (by omega) hall

theorem build (hPress : Conjectures.Bsd.ShaFlatsIndstepV1.PressFeedbackProp) :
    Conjectures.Bsd.UpperSweetSpotV1.SweetFlatsBarrierV3 := by
  have hallFlat : ∀ k : ℕ, EucFlatOAI k :=
    Conjectures.Bsd.UpperFlatsEucInductionV1
      Conjectures.Bsd.UpperFlatsHwAssembledV1
      (p443_indstep_of_press hPress)
  intro k _ _
  refine Filter.Eventually.of_forall fun M =>
    Filter.Eventually.of_forall fun R0 =>
    Filter.Eventually.of_forall fun R =>
    Filter.Eventually.of_forall fun dS => ?_
  intro c hck _ _ _ _ htrip
  subst hck
  rcases htrip with ⟨n, hnE, hEnd, A, hfinA, hcard, d, hnear, hbd, hpaid⟩
  have hgap : 1000 ≤ V2.flatsGap := by rw [V2.flatsGap]; decide
  have hM : 1000 ≤ c.M := hgap.trans c.M_lower
  have hR0 : 1000 * c.M ≤ c.R0 := (Nat.mul_le_mul_right c.M hgap).trans c.R0_lower
  have hR : 1000 * c.R0 ≤ c.R := (Nat.mul_le_mul_right c.R0 hgap).trans c.R_lower
  have hdS : 1000 * c.R ≤ c.dS := (Nat.mul_le_mul_right c.R hgap).trans c.dS_lower
  have hS : 1000 * c.dS ≤ c.S := (Nat.mul_le_mul_right c.dS hgap).trans c.S_lower
  have hh : 1000 * c.dT ≤ c.h := (Nat.mul_le_mul_right c.dT hgap).trans c.h_lower
  have hEeq : c.E = 2 ^ c.dT * c.P := by rw [c.E_eq, c.T_eq]
  obtain ⟨hEpos, hsave, hacc⟩ := barrier_arith
    c.k_lower c.k_upper hM hR0 hR hdS hS c.dT_eq c.r_eq c.s_eq hh c.P_eq hEeq hnE
  rw [shieldV2_eq] at hEnd hbd
  have hpaid' : PaidV3 (railViewV3 c.k A) d
      (((2 * c.k * c.E : ℕ) : ℝ) - ((c.E / c.r ^ 500 : ℕ) : ℝ)) := by
    simpa [V2.fullPriceV2, V2.tripSaveV2, shieldV2_eq] using hpaid
  exact Conjectures.Bsd.UpperFlatsBarrierOfEucV1
    c.k n c.E (c.E / c.r ^ 900) (c.E * c.s ^ 500) (c.E / c.r ^ 500) (c.r * c.E)
    c.k_lower hEpos hnE hEnd hsave hacc (hallFlat c.k)
    ⟨A, hfinA, hcard, d, hnear, hbd, hpaid'⟩

end Conjectures.Bsd.UpperSsFlatsBarrierV3Aux

theorem Conjectures.Bsd.UpperSsFlatsBarrierV3 : (Conjectures.Bsd.UpperSweetSpotV1.SweetFlatsBarrierV3) :=
  Conjectures.Bsd.UpperSsFlatsBarrierV3Aux.build
    Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.pressFeedbackProp
