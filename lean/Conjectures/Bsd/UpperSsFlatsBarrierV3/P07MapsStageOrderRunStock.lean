import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M08ScaleCodeLoadTag
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P02TreeScanTableValidator
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P06DigitLineBlockSeedBusesFormat

/-!
Press P07: Low-level circuit maps (`tabulate`, `add_bit/vec/lane/full`),
expansion stages & drafts, order-to-task compilation, packed graph walks,
draft composition (`Run`), exterior line forwarding (`Send`), and active stock (`Stock`).

Source attribution: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Maps,Stage,Order,Path,Run,Send,Stock}.lean`.
-/

noncomputable section

open Finset

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open scoped Classical Circuit
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.FlatsIndstepDeployApiV1 hiding shield_eq width_fin width_prod width_fun width_bool

/-! ## Shared Scale & Toll Arithmetic Helpers -/

section TollHelpers

lemma toll_eq_p_pow (c : Scale) (g : ℕ) : toll c g = c.E / c.H * c.p ^ g := by
  unfold toll
  rw [c.p_eq, ← pow_mul, mul_comm g c.dp]

lemma H_dvd_T (c : Scale) : c.H ∣ c.T := by
  rw [c.H_eq, c.T_eq]
  apply pow_dvd_pow 2
  have := c.dH_eq; have := ScaleAux.dT_ge c; omega

lemma H_dvd_E (c : Scale) : c.H ∣ c.E := by
  rw [c.E_eq]; exact dvd_mul_of_dvd_left (H_dvd_T c) _

lemma J9_mul_J_eq_H (c : Scale) : c.J ^ 9 * c.J = c.H := by
  rw [c.J_eq, c.H_eq, c.dH_eq, ← pow_mul, ← pow_add]
  congr 1; ring

lemma E_div_H_mul_J (c : Scale) : c.E / c.H * c.J = c.taskCost := by
  unfold Scale.taskCost
  have hE := H_dvd_E c
  have hH : c.H = c.J ^ 9 * c.J := (J9_mul_J_eq_H c).symm
  have hJ : 0 < c.J := ScaleAux.J_pos c
  have h1 : c.E / (c.J ^ 9 * c.J) * c.J = c.E / c.J ^ 9 := by
    rw [← Nat.div_div_eq_div_mul]
    have hdiv : c.J ∣ c.E / c.J ^ 9 := by
      obtain ⟨q, hq⟩ := hE
      rw [hq, hH, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hJ 9)]
      exact dvd_mul_right _ _
    exact Nat.div_mul_cancel hdiv
  rw [hH]
  exact h1

lemma E_div_H_pos (c : Scale) : 0 < c.E / c.H :=
  Nat.div_pos (Nat.le_of_dvd (ScaleAux.E_pos c) (H_dvd_E c)) (ScaleAux.H_pos c)

lemma toll_pos (c : Scale) (g : ℕ) : 0 < toll c g := by
  rw [toll_eq_p_pow]; exact Nat.mul_pos (E_div_H_pos c) (pow_pos (ScaleAux.p_pos c) g)

lemma toll_mono (c : Scale) {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : toll c g₁ ≤ toll c g₂ := by
  rw [toll_eq_p_pow, toll_eq_p_pow]
  exact Nat.mul_le_mul_left _ (p_pow_le_p_pow c h)

lemma mul_toll_le (c : Scale) {k g₁ g₂ : ℕ} (hk : k ≤ c.p) (hg : g₁ + 1 ≤ g₂) :
    k * toll c g₁ ≤ toll c g₂ := by
  rw [toll_eq_p_pow, toll_eq_p_pow]
  calc k * (c.E / c.H * c.p ^ g₁) = c.E / c.H * (k * c.p ^ g₁) := by ring
    _ ≤ c.E / c.H * c.p ^ g₂ := Nat.mul_le_mul_left _ (mul_p_pow_le c hk hg)

lemma toll_le_taskCost (c : Scale) {g : ℕ} (hg : g ≤ 10 ^ 12) : toll c g ≤ c.taskCost := by
  rw [toll_eq_p_pow, ← E_div_H_mul_J]
  apply Nat.mul_le_mul_left
  rw [c.p_eq, c.J_eq, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hdJ := ScaleAux.dJ_ge c
  have h1 : c.dp * g ≤ c.dp * 10 ^ 12 := Nat.mul_le_mul_left _ hg
  have h2 : c.dp * 10 ^ 12 ≤ 10 ^ 18 * c.dp := by
    have : 10 ^ 12 ≤ 10 ^ 18 := by norm_num
    nlinarith
  omega

lemma M_le_p (c : Scale) : c.M ≤ c.p := by
  have hM := ScaleAux.M_ge c
  have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
  have h1 : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
  rw [c.dp_eq] at h1
  have : c.M ≤ c.M * c.S := Nat.le_mul_of_pos_right _ hSpos
  omega

lemma s_pow_400_le_p (c : Scale) : c.s ^ shield 400 ≤ c.p := by
  rw [c.s_eq, c.p_eq, c.dp_eq, shield_eq, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hM := ScaleAux.M_ge c
  nlinarith

lemma graphSize_le (c : Scale) : c.graphSize ≤ c.E / c.H * c.p := by
  unfold Scale.graphSize Scale.graphExp
  have hH := H_dvd_E c
  obtain ⟨q, hq⟩ := hH
  have hqeq : c.E / c.H = q := by rw [hq, Nat.mul_div_cancel_left _ (ScaleAux.H_pos c)]
  conv_lhs => rw [hq, mul_assoc, Nat.mul_div_cancel_left _ (ScaleAux.H_pos c)]
  rw [hqeq]
  exact Nat.mul_le_mul_left _ (s_pow_400_le_p c)

lemma two_pow_half_h_le_E_div_H (c : Scale) : 2 ^ (c.h / 2) ≤ c.E / c.H := by
  have hE := ScaleAux.E_pow2 c
  have hH := c.H_eq
  have hle : c.dH ≤ c.dT + (c.h + 10000 * c.dp - 4 * c.S) := by
    have := c.dH_eq; have := ScaleAux.dT_ge c; omega
  rw [hE, hH, Nat.pow_div hle (by decide)]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := c.dH_eq
  have h2 := ScaleAux.dT_ge c
  have h3 := ScaleAux.h_ge c
  have h4 := ScaleAux.dp_ge c
  have h5 := ScaleAux.S_ge c
  have h6 := ScaleAux.dJ_ge c
  omega

lemma h_eq_p_pow (c : Scale) : c.h = c.p ^ 10000 := by
  rw [c.h_eq, shield_eq]

lemma E_div_H_le_two_pow_2h (c : Scale) : c.E / c.H ≤ 2 ^ (2 * c.h) := by
  have h1 : c.E / c.H ≤ c.E := Nat.div_le_self _ _
  refine h1.trans ?_
  rw [ScaleAux.E_pow2 c]
  apply Nat.pow_le_pow_right (by decide)
  have h2 := ScaleAux.h_ge c
  have h3 := ScaleAux.dT_ge c
  have h4 := ScaleAux.dJ_ge c
  omega

lemma clog_E_div_H_le (c : Scale) : Nat.clog 2 (c.E / c.H) ≤ 2 * c.h :=
  ScaleAux.clog_le_of_le_pow (E_div_H_le_two_pow_2h c)

lemma two_h_le_p_pow (c : Scale) : 2 * c.h ≤ c.p ^ 10001 := by
  rw [h_eq_p_pow c]
  exact mul_p_pow_le c (by have := p_ge_100 c; omega) le_rfl

lemma width_X_le (c : Scale) (f : Format c) : width f.X ≤ c.dH := by
  change width (Vec f.n × Vec (lo c)) ≤ c.dH
  rw [width_prod, Circuit.width_vec, Circuit.width_vec]
  have hf := f.high
  have := hi_add_lo_add_block c
  omega

lemma width_Y_le (c : Scale) {f : Format c} (t : Turn f) : width t.Y ≤ c.dH := by
  change width (Vec t.h × Vec (lo c)) ≤ c.dH
  rw [width_prod, Circuit.width_vec, Circuit.width_vec]
  have hf := t.high.trans f.high
  have := hi_add_lo_add_block c
  omega

lemma width_Z_le (c : Scale) {f : Format c} (t : Turn f) : width t.Z ≤ 2 * c.p := by
  change width (t.Y × Vec t.k) ≤ 2 * c.p
  rw [width_prod, Circuit.width_vec]
  have h1 := width_Y_le c t
  have h2 := dH_le_p c
  have h3 := t.k_le.trans (t.small.trans (M_le_p c))
  omega

lemma card_index_le (c : Scale) {f : Format c} (t : Turn f) : Nat.card t.Index ≤ c.p ^ 3 := by
  change Nat.card (Fin (Mix.rounds f.n t.k (lo c))) ≤ c.p ^ 3
  rw [Nat.card_fin]
  unfold Mix.rounds
  have hp100 := p_ge_100 c
  have hdH := dH_le_p c
  have hnl : f.n + lo c + 1 ≤ 2 * c.p := by
    have := f.high; have := hi_add_lo_add_block c; omega
  have h2k : 2 ^ t.k ≤ c.p := t.pack.trans (t.small.trans (M_le_p c))
  have hmul : (f.n + lo c + 1) * 2 ^ t.k ≤ 2 * c.p * c.p := Nat.mul_le_mul hnl h2k
  have h2 : 2 * c.p ^ 2 ≤ c.p ^ 3 := mul_p_pow_le c (by omega) le_rfl
  calc (f.n + lo c + 1) * 2 ^ t.k ≤ 2 * c.p * c.p := hmul
    _ = 2 * c.p ^ 2 := by ring
    _ ≤ c.p ^ 3 := h2

lemma width_index_le (c : Scale) {f : Format c} (t : Turn f) : width t.Index ≤ c.p := by
  change width (Fin (Mix.rounds f.n t.k (lo c))) ≤ c.p
  rw [width_fin]
  have hcard : Mix.rounds f.n t.k (lo c) ≤ c.p ^ 3 := by
    simpa [Turn.Index, Nat.card_fin] using card_index_le c t
  have hpow : c.p ^ 3 = 2 ^ (3 * c.dp) := by rw [c.p_eq, ← pow_mul, mul_comm]
  have hclog : Nat.clog 2 (Mix.rounds f.n t.k (lo c)) ≤ 3 * c.dp :=
    ScaleAux.clog_le_of_le_pow (hpow ▸ hcard)
  have h3dp : 3 * c.dp ≤ c.p := by
    have hdp := ScaleAux.dp_ge c
    have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
    have h1 : 3 * c.dp < 2 ^ c.dp := by
      have h2 : 4 * c.dp ≤ 2 ^ c.dp := by
        have h4 : 4 ≤ c.dp := by omega
        have h3 : c.dp + 2 ≤ c.dp * 2 := by omega
        have ha : 4 * c.dp = 2 ^ 2 * c.dp := by ring
        rw [ha]
        have hb : c.dp ≤ 2 ^ (c.dp - 2) := by
          have hc : c.dp - 2 + 2 ≤ 2 ^ (c.dp - 2) := by
            have hk : 10 ≤ c.dp - 2 := by omega
            have hd : ∀ n, 10 ≤ n → n + 2 ≤ 2 ^ n := by
              intro n hn
              induction n with
              | zero => omega
              | succ m ih =>
                by_cases hm : 10 ≤ m
                · have := ih hm; rw [pow_succ]; omega
                · have : m = 9 := by omega
                  subst this; decide
            exact hd (c.dp - 2) hk
          omega
        calc 2 ^ 2 * c.dp ≤ 2 ^ 2 * 2 ^ (c.dp - 2) := Nat.mul_le_mul_left _ hb
          _ = 2 ^ (2 + (c.dp - 2)) := (pow_add 2 _ _).symm
          _ = 2 ^ c.dp := by congr 1; omega
      omega
    rw [c.p_eq]; omega
  omega

lemma card_B_le (c : Scale) (f : Format c) : Nat.card f.B ≤ c.E / c.H * c.p ^ 2 := by
  calc Nat.card f.B ≤ f.progress * c.graphSize := f.bases
    _ ≤ c.p * (c.E / c.H * c.p) := Nat.mul_le_mul f.early (graphSize_le c)
    _ = c.E / c.H * c.p ^ 2 := by ring

lemma width_outer_le (c : Scale) : width c.Outer ≤ 4 * c.h := by
  change width (c.Page × Fin c.extFill) ≤ 4 * c.h
  rw [width_prod, width_fin, width_fin]
  have hP : c.pageCount ≤ 2 ^ (2 * c.h) := by
    have h1 : c.pageCount ≤ c.E := by
      unfold Scale.pageCount
      rw [Nat.div_div_eq_div_mul]
      have hk := ScaleAux.k_le_s c
      have h2k : 2 * c.k ≤ c.q * c.T := by
        have hq : 2 * c.s ≤ c.q := by
          rw [ScaleAux.q_pow2 c, c.s_eq]
          have h1 : 2 * 2 ^ c.S = 2 ^ (c.S + 1) := by rw [pow_succ]; ring
          rw [h1]
          apply Nat.pow_le_pow_right (by decide)
          have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
          have := c.dH_eq; have := ScaleAux.dJ_ge c; have := ScaleAux.dp_ge c; omega
        have hT : 1 ≤ c.T := ScaleAux.T_pos c
        nlinarith
      calc 2 * c.k * (c.P / (c.q * c.T))
          ≤ (c.q * c.T) * (c.P / (c.q * c.T)) := Nat.mul_le_mul_right _ h2k
        _ ≤ c.P := Nat.mul_div_le _ _
        _ ≤ c.E := by rw [c.E_eq]; exact Nat.le_mul_of_pos_left _ (ScaleAux.T_pos c)
    exact h1.trans (by
      rw [ScaleAux.E_pow2 c]
      apply Nat.pow_le_pow_right (by decide)
      have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega)
  have hext : c.extFill ≤ 2 ^ (2 * c.h) := by
    unfold Scale.extFill
    have h1 : c.T ^ 2 - c.T ^ 2 / c.r ^ shield 1000 ≤ c.T ^ 2 := Nat.sub_le _ _
    have h2 : c.T ^ 2 = 2 ^ (2 * c.dT) := by rw [c.T_eq, ← pow_mul, mul_comm]
    have h3 : 2 * c.dT ≤ 2 * c.h := by have := ScaleAux.h_ge c; omega
    exact h1.trans (h2 ▸ Nat.pow_le_pow_right (by decide) h3)
  have hc1 := ScaleAux.clog_le_of_le_pow hP
  have hc2 := ScaleAux.clog_le_of_le_pow hext
  omega

lemma sortCost_toll_bound (c : Scale) {n w k g : ℕ}
    (hn : n ≤ c.E / c.H * c.p ^ k) (hw : w ≤ c.p ^ 40000)
    (hk : k + 1 ≤ 20000) (hg : 100000 + k ≤ g) :
    2 ^ shield 1000 * sortCost n w ≤ toll c g := by
  have hkg : 20 + k + 20004 + 40001 ≤ g := by omega
  have hp100 := p_ge_100 c
  have hEh : 1 ≤ c.E / c.H := E_div_H_pos c
  have hpk : 1 ≤ c.p ^ k := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
  have h1n : 1 + n ≤ 2 * (c.E / c.H * c.p ^ k) := by
    have : 1 ≤ c.E / c.H * c.p ^ k := Nat.mul_pos hEh hpk
    omega
  have hclog : Nat.clog 2 n ≤ 3 * c.h := by
    apply ScaleAux.clog_le_of_le_pow
    have h1 : c.E / c.H ≤ 2 ^ (2 * c.h) := E_div_H_le_two_pow_2h c
    have h2 : c.p ^ k ≤ 2 ^ c.h := by
      rw [c.p_eq, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hh := ScaleAux.h_ge c
      have hdT := ScaleAux.dT_ge c
      have hdJ := ScaleAux.dJ_ge c
      have hdpk : c.dp * k ≤ c.dp * 20000 := Nat.mul_le_mul_left _ (by omega)
      have h20k : c.dp * 20000 ≤ c.dJ := by
        have : 20000 * c.dp ≤ 10 ^ 18 * c.dp := Nat.mul_le_mul_right _ (by decide)
        omega
      omega
    calc n ≤ c.E / c.H * c.p ^ k := hn
      _ ≤ 2 ^ (2 * c.h) * 2 ^ c.h := Nat.mul_le_mul h1 h2
      _ = 2 ^ (3 * c.h) := by rw [← pow_add, show 2 * c.h + c.h = 3 * c.h by omega]
  have h1c : 1 + Nat.clog 2 n ≤ c.p ^ 10002 := by
    have hh : c.h = c.p ^ 10000 := h_eq_p_pow c
    have h4 : 4 * c.p ^ 10000 ≤ c.p ^ 10002 := mul_p_pow_le c (by omega) (by decide)
    have hpos : 1 ≤ c.h := ScaleAux.h_pos c
    omega
  have h1c2 : (1 + Nat.clog 2 n) ^ 2 ≤ c.p ^ 20004 :=
    (Nat.pow_le_pow_left h1c 2).trans (by rw [← pow_mul])
  have hW : 1 + Nat.clog 2 n + w ≤ c.p ^ 40001 := by
    have h1 : c.p ^ 10002 ≤ c.p ^ 40000 := p_pow_le_p_pow c (by decide)
    have h2 : 2 * c.p ^ 40000 ≤ c.p ^ 40001 := mul_p_pow_le c (by omega) le_rfl
    omega
  have hconst : 2 ^ shield 1000 * (2 ^ shield 64 * 2) ≤ c.p ^ 20 := by
    rw [c.p_eq, ← pow_mul]
    have h1 : 2 ^ shield 1000 * (2 ^ shield 64 * 2) = 2 ^ (shield 1000 + (shield 64 + 1)) := by
      rw [← pow_succ, ← pow_add]
    rw [h1]
    apply Nat.pow_le_pow_right (by decide)
    rw [shield_eq, shield_eq]
    have hdp := ScaleAux.dp_ge c
    have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
    have h1065 : 1000 + (64 + 1) ≤ 20 * 10 ^ 18 := by decide
    have h20 : 20 * 10 ^ 18 ≤ 20 * c.dp :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hSpos)).trans (Nat.mul_le_mul_left _ hdp)
    rw [mul_comm c.dp 20]
    exact h1065.trans h20
  unfold sortCost
  rw [toll_eq_p_pow]
  have hstep1 : 2 ^ shield 64 * (1 + n) ≤ (2 ^ shield 64 * 2) * (c.E / c.H * c.p ^ k) := by
    calc 2 ^ shield 64 * (1 + n) ≤ 2 ^ shield 64 * (2 * (c.E / c.H * c.p ^ k)) :=
          Nat.mul_le_mul_left _ h1n
      _ = (2 ^ shield 64 * 2) * (c.E / c.H * c.p ^ k) := (mul_assoc ..).symm
  have hstep2 : 2 ^ shield 1000 * (2 ^ shield 64 * (1 + n)) ≤ c.E / c.H * (c.p ^ 20 * c.p ^ k) := by
    calc 2 ^ shield 1000 * (2 ^ shield 64 * (1 + n))
        ≤ 2 ^ shield 1000 * ((2 ^ shield 64 * 2) * (c.E / c.H * c.p ^ k)) :=
          Nat.mul_le_mul_left _ hstep1
      _ = (2 ^ shield 1000 * (2 ^ shield 64 * 2)) * (c.E / c.H * c.p ^ k) := (mul_assoc ..).symm
      _ ≤ c.p ^ 20 * (c.E / c.H * c.p ^ k) := Nat.mul_le_mul_right _ hconst
      _ = c.E / c.H * (c.p ^ 20 * c.p ^ k) := mul_left_comm ..
  have hstep3 : 2 ^ shield 1000 * (2 ^ shield 64 * (1 + n) * (1 + Nat.clog 2 n) ^ 2 * (1 + Nat.clog 2 n + w)) ≤
      c.E / c.H * (c.p ^ (20 + k) * c.p ^ 20004 * c.p ^ 40001) := by
    calc 2 ^ shield 1000 * (2 ^ shield 64 * (1 + n) * (1 + Nat.clog 2 n) ^ 2 * (1 + Nat.clog 2 n + w))
        = (2 ^ shield 1000 * (2 ^ shield 64 * (1 + n))) * (1 + Nat.clog 2 n) ^ 2 * (1 + Nat.clog 2 n + w) := by
          rw [← mul_assoc, ← mul_assoc]
      _ ≤ (c.E / c.H * (c.p ^ 20 * c.p ^ k)) * c.p ^ 20004 * c.p ^ 40001 :=
          Nat.mul_le_mul (Nat.mul_le_mul hstep2 h1c2) hW
      _ = c.E / c.H * (c.p ^ (20 + k) * c.p ^ 20004 * c.p ^ 40001) := by
          rw [← pow_add, mul_assoc, mul_assoc, ← mul_assoc (c.p ^ (20 + k))]
  refine hstep3.trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.mul_le_mul_left _ (p_pow_le_p_pow c hkg)

end TollHelpers

/-! ## 1. Low-Level Circuit Maps (`Press/Maps.lean`) -/

section MapsSec

/-- Short-input arbitrary bulk lookup. -/
def tabulate {A B I : Type} [Bus A] (c : Scale) (f : A → B) (x : I → A)
    (_small : 2 * width A ≤ c.h) : I → B := fun i => f (x i)

namespace Circuit

/-- Charge sort cost covering table plus requests, via `batch`. -/
lemma tabulate_gates {A B I : Type}
    [Bus A] [Bus B] [Finite (Bus.Pin A)] [Finite (Bus.Pin B)] [Finite I]
    (c : Scale) (f : A → B) (small : 2 * width A ≤ c.h) :
    Gates (fun x : I → A => tabulate c f x small)
      (2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card I) (c.h + width B)) := by
  have _ : Finite A := bus_finite A
  have h1 : width A ≤ c.h / 2 := by omega
  have ha : Nat.card A + Nat.card I ≤ 2 ^ (c.h / 2) + Nat.card I :=
    Nat.add_le_add_right ((bus_card A).trans (Nat.pow_le_pow_right (by decide) h1)) _
  have hb : width A ≤ c.h := by omega
  have hpair : Cost (Deck.own (I → A)) (fun x : I → A => (f, x)) 0 :=
    CostAux.pair (CostAux.const (Deck.own (I → A)) f) (CostAux.own (I → A))
  have hbatch := CostAux.map hpair (GatesAux.batch_wire (ι := A) (κ := I) (α := B))
  refine CostAux.le hbatch ?_
  rw [zero_add]
  unfold sortCost
  have h80 : 2 ^ shield 80 ≤ 2 ^ shield 1000 :=
    Nat.pow_le_pow_right (by decide) (by rw [shield_eq, shield_eq]; decide)
  have hcl : Nat.clog 2 (Nat.card A + Nat.card I) ≤ Nat.clog 2 (2 ^ (c.h / 2) + Nat.card I) :=
    Nat.clog_mono_right 2 ha
  gcongr

lemma add_bit : Gates (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) 4096 := by
  let D0 := Deck.own (ZMod 2 × ZMod 2)
  have hp1 : Cost D0 (fun p : ZMod 2 × ZMod 2 => p.1) 0 := CostAux.fst (CostAux.own _)
  have hp2 : Cost D0 (fun p : ZMod 2 × ZMod 2 => p.2) 0 := CostAux.snd (CostAux.own _)
  have h01 : Cost D0 (fun p : ZMod 2 × ZMod 2 => p.1 = (0 : ZMod 2)) 2 := by
    have h := CostAux.map (CostAux.pair hp1 (CostAux.const D0 (0 : ZMod 2)))
      (GatesAux.eq_pin (α := ZMod 2))
    rw [width_bit] at h
    exact CostAux.le h (by omega)
  have h02 : Cost D0 (fun p : ZMod 2 × ZMod 2 => p.2 = (0 : ZMod 2)) 2 := by
    have h := CostAux.map (CostAux.pair hp2 (CostAux.const D0 (0 : ZMod 2)))
      (GatesAux.eq_pin (α := ZMod 2))
    rw [width_bit] at h
    exact CostAux.le h (by omega)
  have hinner := CostAux.itePin h02 (CostAux.const D0 (1 : ZMod 2)) (CostAux.const D0 (0 : ZMod 2))
  have houter := CostAux.itePin h01 hp2 hinner
  have heq : ∀ p : ZMod 2 × ZMod 2,
      (if p.1 = 0 then p.2 else if p.2 = 0 then (1 : ZMod 2) else 0) = p.1 + p.2 := by
    rintro ⟨a, b⟩; revert a b; decide
  refine CostAux.le (CostAux.congr houter heq) ?_
  rw [width_bit]; omega

private lemma cost_equiv_toFun {σ α β : Type} [Bus β] {D : Deck σ} {x : σ → α} {k : ℕ}
    (e : α ≃ β) (h : @Cost σ α (Bus.equiv e) D x k) :
    Cost D (fun s => e (x s)) k :=
  MakesAux.restrict h (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)

private lemma cost_equiv_symm {σ α β : Type} [Bus β] {D : Deck σ} {x : σ → β} {k : ℕ}
    (e : α ≃ β) (h : Cost D x k) :
    @Cost σ α (Bus.equiv e) D (fun s => e.symm (x s)) k := by
  let _ : Bus α := Bus.equiv e
  refine MakesAux.restrict h ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun s => (congrFun (congrArg Bus.send (e.apply_symm_apply (x s))) i).symm⟩

lemma add_vec {n : ℕ} :
    Gates (fun p : Vec n × Vec n => p.1 + p.2) (8192 * n) := by
  let D0 := Deck.own (Vec n × Vec n)
  have hpi : Cost D0 (fun (p : Vec n × Vec n) (i : Fin n) => p.1 i + p.2 i)
      (∑ _i : Fin n, 4096) :=
    CostAux.pi (D := D0) fun i => by
      have ha : Cost D0 (fun p : Vec n × Vec n => p.1 i) 0 :=
        CostAux.eval (CostAux.fst (CostAux.own _)) i
      have hb : Cost D0 (fun p : Vec n × Vec n => p.2 i) 0 :=
        CostAux.eval (CostAux.snd (CostAux.own _)) i
      exact CostAux.le (CostAux.map (CostAux.pair ha hb) add_bit) (by omega)
  refine CostAux.le (CostAux.congr hpi (fun _ => rfl)) ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  omega

lemma add_lane {n l : ℕ} :
    Gates (fun p : Lane n l × Lane n l => p.1 + p.2) (65536 * (n + l)) := by
  let D0 := Deck.own (Lane n l × Lane n l)
  have h1 := CostAux.map
    (CostAux.pair (CostAux.fst (CostAux.fst (CostAux.own (Lane n l × Lane n l))))
      (CostAux.fst (CostAux.snd (CostAux.own (Lane n l × Lane n l)))))
    (add_vec (n := n))
  have h2 := CostAux.map
    (CostAux.pair (CostAux.snd (CostAux.fst (CostAux.own (Lane n l × Lane n l))))
      (CostAux.snd (CostAux.snd (CostAux.own (Lane n l × Lane n l)))))
    (add_vec (n := l))
  exact CostAux.le (CostAux.congr (CostAux.pair h1 h2) (fun _ => rfl)) (by omega)

lemma add_full {n l k : ℕ} :
    Gates (fun p : (Lane n l × Vec k) × (Lane n l × Vec k) => p.1 + p.2)
      (2 ^ 20 * (n + l + k)) := by
  let S := (Lane n l × Vec k) × (Lane n l × Vec k)
  have h1 := CostAux.map
    (CostAux.pair (CostAux.fst (CostAux.fst (CostAux.own S)))
      (CostAux.fst (CostAux.snd (CostAux.own S))))
    (add_lane (n := n) (l := l))
  have h2 := CostAux.map
    (CostAux.pair (CostAux.snd (CostAux.fst (CostAux.own S)))
      (CostAux.snd (CostAux.snd (CostAux.own S))))
    (add_vec (n := k))
  exact CostAux.le (CostAux.congr (CostAux.pair h1 h2) (fun _ => rfl)) (by omega)

lemma option_map {A B : Type} (f : A → B) (x : Option A) :
    x.map f = if h : x.isSome then some (f (x.get h)) else none := by
  cases x <;> rfl

end Circuit

end MapsSec

/-! ## 2. Expansion Stages & Drafts (`Press/Stage.lean`) -/

section StageSec

variable (c : Scale)

/-- Budget for gates, seed bits and job count per slot. -/
def charge := toll c (shield 1000000000)

/-- Budget for job uses per page per slot. -/
def rent := c.T ^ 2 / c.p ^ 5

/-- Scratch depth boundary. -/
def floorAt (n : ℕ) := n * strip c

/-- One-step precision. -/
def aim := 64 * c.r * c.E

/-- Cumulative after n slots. -/
def quality (n : ℕ) := 32 * c.r * c.E - n

/-- Interface for terms at one point in the expansion. -/
structure Stage where
  Public : Type
  [bus : Bus Public]
  Local : Type
  view : c.Scratch → Local
  ok : Public → Local → Prop
  value : Public → Local → c.Exterior → ℚ

instance {c : Scale} (s : Stage c) : Bus s.Public := s.bus

variable {c : Scale}

/-- Product of gate test and verification job outputs. -/
def audit {I : Type} [Fintype I] (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch)
    (a : Prop × (I → c.Job)) : ℚ :=
  if a.1 then ∏ i, ((a.2 i).eval d x u : ℚ) else 0

/-- Rational indicator. -/
def yes (P : Prop) : ℚ := if P then 1 else 0

/-- Expansion protocol between stages. -/
structure Draft (s t : Stage c) where
  Seed : Type
  Secret : Type
  Index : Type
  [fin_seed : Fintype Seed]
  [fin_secret : Fintype Secret]
  [fin_index : Fintype Index]
  [bus : Bus Seed]
  [pins : Finite (Bus.Pin Seed)]
  [ready : Ready Seed]
  tape : Tape c Secret
  need : c.Dictionary → Prop
  valid : s.Public → s.Local → Seed → Secret → Prop
  info : s.Public → Seed → t.Public
  hide : s.Local → Secret → t.Local
  jobs : s.Public → Seed → Prop × (Index → c.Job)

instance {s t : Stage c} (v : Draft s t) : Fintype v.Seed := v.fin_seed
instance {s t : Stage c} (v : Draft s t) : Fintype v.Secret := v.fin_secret
instance {s t : Stage c} (v : Draft s t) : Fintype v.Index := v.fin_index
instance {s t : Stage c} (v : Draft s t) : Bus v.Seed := v.bus
instance {s t : Stage c} (v : Draft s t) : Finite (Bus.Pin v.Seed) := v.pins
instance {s t : Stage c} (v : Draft s t) : Ready v.Seed := v.ready

namespace Draft

variable {s t : Stage c} (v : Draft s t)

/-- Public part of protocol on which we charge gates. -/
def plan (p : s.Public × v.Seed) := (v.info p.1 p.2, v.jobs p.1 p.2)

/-- Contribution of candidate child. -/
def pay (a : s.Public) (b : s.Local) (x : c.Exterior) (i : v.Seed) (j : v.Secret) : ℚ :=
  if v.valid a b i j then t.value (v.info a i) (v.hide b j) x else 0

/-- Protocol soundness on `length` slots from `start`. -/
structure Sound (start length precision : ℕ) : Prop where
  width_le : width v.Seed ≤ length * charge c
  count : Nat.card v.Index ≤ length * charge c
  before : v.tape.Before (floorAt c (start + length))
  after : v.tape.After (floorAt c start)
  dict : Reserved start (start + length) v.need
  gates : Gates v.plan (length * charge c - 1)
  view (u) : t.view u = v.hide (s.view u) (v.tape.get u)
  ok (a b i j) : s.ok a b → v.valid a b i j → t.ok (v.info a i) (v.hide b j)
  load (a b i j p) : s.ok a b → v.valid a b i j →
    (∑ k, ((v.jobs a i).2 k).uses p) ≤ length * rent c
  test (a u i d x) : s.ok a (s.view u) → v.need d →
    audit d x u (v.jobs a i) = yes (v.valid a (s.view u) i (v.tape.get u))
  near (a b x) : s.ok a b →
    NearV3 precision (s.value a b x) (∑ i, ∑ j, v.pay a b x i j)

end Draft

/-- Single expansion step. -/
def Advance (s t : Stage c) (start length : ℕ) : Prop :=
  ∃ v : Draft s t, v.Sound start length (aim c)

/-- Cumulative protocol. -/
def Run (s t : Stage c) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : Draft s t, v.Sound 0 n (quality c n)

variable {I J A : Type}

/-- Joining two arrays. -/
def concat (x : I → A) (y : J → A) : I ⊕ J → A := Sum.elim x y

lemma concat_gates [Bus A] :
    Gates (fun p : (I → A) × (J → A) => concat p.1 p.2) 0 := by
  refine MakesAux.sub ?_
  rintro _ ⟨⟨i | j, k⟩, rfl⟩
  · exact ⟨Sum.inl ⟨i, k⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j, k⟩, rfl⟩

/-- Combine verifications. -/
def serialTest (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) :=
  (a.1 ∧ b.1, concat a.2 b.2)

lemma audit_serial [Fintype I] [Fintype J] (d : c.Dictionary) (x u)
    (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) :
    audit d x u (serialTest a b) = audit d x u a * audit d x u b := by
  by_cases h : a.1 <;> by_cases k : b.1 <;>
    simp [audit, serialTest, h, k, Fintype.prod_sum_type, concat]

lemma rent_serial [Fintype I] [Fintype J]
    (a : Prop × (I → c.Job)) (b : Prop × (J → c.Job)) (p : c.Page) :
    (∑ k, ((serialTest a b).2 k).uses p) =
      (∑ k, (a.2 k).uses p) + ∑ k, (b.2 k).uses p := by
  rw [Fintype.sum_sum_type]; rfl

end StageSec

/-! ## 3. Orders & Tasks (`Press/Order.lean`) -/

section OrderSec

/-- Exponent, public filter, jobs. -/
abbrev Order (c : Scale) (I : Type) :=
  Signed c.shellExp × Prop × (I → c.Job)

variable {c : Scale} {I : Type} [Fintype I]

/-- Contribution of one order and scratch. -/
def assess (d : c.Dictionary) (x : c.Exterior) (a : Order c I) (u : c.Scratch) :=
  2 ^ a.1.val * audit d x u a.2

namespace Order

variable (d : c.Dictionary) (x : c.Exterior) (a : Order c I)

/-- Enumerate jobs for roster. -/
def list : c.Roster (Nat.card I) :=
  ⟨fun i => a.2.2 ((Finite.equivFin I).symm i), a.1⟩

/-- Output after filter. -/
def output : Option (c.Roster (Nat.card I)) :=
  if a.2.1 then some a.list else none

lemma value : a.output.elim 0 (fun r => r.eval d x) = ∑ u, assess d x a u := by
  by_cases h : a.2.1
  · simp only [output, ite_eq_left h, Option.elim_some, Scale.Roster.eval, list,
      assess, audit, mul_sum]
    refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
    exact Fintype.prod_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)
  · simp [output, h, assess, audit]

/-- Planning budget before final encoding. -/
def budget (c : Scale) := toll c (shield 2000000000)

private lemma width_job_le (c : Scale) : width c.Job ≤ c.p ^ 20000 := by
  have htk : width c.TaskKey = c.keyBits := by
    change width (Fin c.keyBits → Bool) = c.keyBits
    rw [width_fun, width_bool, Nat.card_fin, mul_one]
  change width (c.Size × c.TaskKey × (c.Size → c.Page × c.Addr)) ≤ c.p ^ 20000
  rw [width_prod, width_prod, htk, width_fun, width_prod, width_fin, width_fin, width_fin,
    Nat.card_fin]
  have hp100 := p_ge_100 c
  have hsz : Nat.clog 2 c.maxInputs ≤ c.p ^ 200 := by
    rw [ScaleAux.maxInputs_pow2 c, Nat.clog_pow _ _ (by decide : 1 < 2)]
    have h1 : 128 * c.dp ≤ c.p ^ 2 := by
      have hdp : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
      have h2 : 128 * c.p ≤ c.p ^ 2 := by
        have hp200 : 128 ≤ c.p := by
          have := ScaleAux.dp_ge c
          have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
          omega
        nlinarith
      omega
    exact h1.trans (p_pow_le_p_pow c (by decide))
  have hkb : c.keyBits = c.p ^ 512 := by unfold Scale.keyBits; rw [shield_eq]
  have hmi : c.maxInputs = c.p ^ 128 := by unfold Scale.maxInputs; rw [shield_eq]
  have hpa : Nat.clog 2 c.pageCount + Nat.clog 2 (c.extFill + c.innerFill) ≤ 6 * c.h := by
    have hP : c.pageCount ≤ 2 ^ (2 * c.h) := by
      have h1 : c.pageCount ≤ c.E := by
        unfold Scale.pageCount
        rw [Nat.div_div_eq_div_mul]
        have hk := ScaleAux.k_le_s c
        have h2k : 2 * c.k ≤ c.q * c.T := by
          have hq : 2 * c.s ≤ c.q := by
            rw [ScaleAux.q_pow2 c, c.s_eq]
            have h1 : 2 * 2 ^ c.S = 2 ^ (c.S + 1) := by rw [pow_succ]; ring
            rw [h1]
            apply Nat.pow_le_pow_right (by decide)
            have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
            have := c.dH_eq; have := ScaleAux.dJ_ge c; have := ScaleAux.dp_ge c; omega
          have hT : 1 ≤ c.T := ScaleAux.T_pos c
          nlinarith
        calc 2 * c.k * (c.P / (c.q * c.T))
            ≤ (c.q * c.T) * (c.P / (c.q * c.T)) := Nat.mul_le_mul_right _ h2k
          _ ≤ c.P := Nat.mul_div_le _ _
          _ ≤ c.E := by rw [c.E_eq]; exact Nat.le_mul_of_pos_left _ (ScaleAux.T_pos c)
      exact h1.trans (by
        rw [ScaleAux.E_pow2 c]
        apply Nat.pow_le_pow_right (by decide)
        have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega)
    have ha : c.extFill + c.innerFill ≤ 2 ^ (4 * c.h) := by
      have h1 : c.extFill ≤ c.T ^ 2 := Nat.sub_le _ _
      have h2 : c.innerFill ≤ c.T ^ 2 := Nat.div_le_self _ _
      have h3 : 2 * c.T ^ 2 = 2 ^ (2 * c.dT + 1) := by
        rw [c.T_eq, ← pow_mul, mul_comm, pow_succ]; ring
      have h4 : 2 * c.dT + 1 ≤ 4 * c.h := by
        have := ScaleAux.h_ge c; have := ScaleAux.h_pos c; omega
      exact (Nat.add_le_add h1 h2).trans (by
        rw [show c.T ^ 2 + c.T ^ 2 = 2 * c.T ^ 2 by ring, h3]
        exact Nat.pow_le_pow_right (by decide) h4)
    have hc1 := ScaleAux.clog_le_of_le_pow hP
    have hc2 := ScaleAux.clog_le_of_le_pow ha
    omega
  rw [hmi] at hsz
  rw [hkb, hmi]
  have h1 : c.p ^ 200 ≤ c.p ^ 15000 := p_pow_le_p_pow c (by decide)
  have h2 : c.p ^ 512 ≤ c.p ^ 15000 := p_pow_le_p_pow c (by decide)
  have h3 : c.p ^ 128 * (6 * c.h) ≤ c.p ^ 15000 := by
    rw [h_eq_p_pow c]
    calc c.p ^ 128 * (6 * c.p ^ 10000) = 6 * c.p ^ 10128 := by rw [mul_left_comm, ← pow_add]
      _ ≤ c.p ^ 15000 := mul_p_pow_le c (by omega) (by decide)
  have h4 : c.p ^ 128 * (Nat.clog 2 c.pageCount + Nat.clog 2 (c.extFill + c.innerFill)) ≤ c.p ^ 15000 :=
    (Nat.mul_le_mul_left _ hpa).trans h3
  have h5 : 3 * c.p ^ 15000 ≤ c.p ^ 20000 := mul_p_pow_le c (by omega) (by decide)
  omega

private lemma width_roster_le (c : Scale) {n : ℕ} (hn : n ≤ budget c) :
    width (c.Roster n) ≤ toll c (shield 2000030000) := by
  change width ((Fin n → c.Job) × Signed c.shellExp) ≤ _
  rw [width_prod, width_fun, Nat.card_fin]
  have hjob := width_job_le c
  have hsh : width (Signed c.shellExp) ≤ 4 * c.h := by
    rw [SignedAux.width_eq]
    apply ScaleAux.clog_le_of_le_pow
    unfold Scale.shellExp
    have hE : c.E ≤ 2 ^ (2 * c.h) := by
      rw [ScaleAux.E_pow2 c]
      apply Nat.pow_le_pow_right (by decide)
      have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c; omega
    have hr3 : c.r ^ 3 ≤ 2 ^ c.h := by
      rw [c.r_eq, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
      have := ScaleAux.dp_ge c; have := ScaleAux.S_ge c; have := ScaleAux.dS_ge c; omega
    have h1 : 2 * (c.r ^ 3 * c.E) + 1 ≤ 2 ^ (3 * c.h + 2) := by
      have hp : 1 ≤ 2 ^ (3 * c.h) := Nat.one_le_pow _ _ (by decide)
      calc 2 * (c.r ^ 3 * c.E) + 1
          ≤ 2 * (2 ^ c.h * 2 ^ (2 * c.h)) + 1 := by gcongr
        _ = 2 * 2 ^ (3 * c.h) + 1 := by rw [← pow_add]; congr 2; ring
        _ ≤ 4 * 2 ^ (3 * c.h) := by omega
        _ = 2 ^ (3 * c.h + 2) := by rw [pow_add]; ring
    exact h1.trans (Nat.pow_le_pow_right (by decide) (show 3 * c.h + 2 ≤ 4 * c.h by
      have := ScaleAux.h_ge c; have := ScaleAux.dT_ge c; have := ScaleAux.dJ_ge c
      have := ScaleAux.dp_ge c; have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
      omega))
  unfold budget at hn
  rw [toll_eq_p_pow, shield_eq] at hn
  rw [toll_eq_p_pow, shield_eq]
  have hp100 := p_ge_100 c
  have hEh := E_div_H_pos c
  have h1 : n * width c.Job ≤ c.E / c.H * c.p ^ 2000020000 := by
    calc n * width c.Job ≤ (c.E / c.H * c.p ^ 2000000000) * c.p ^ 20000 := Nat.mul_le_mul hn hjob
      _ = c.E / c.H * c.p ^ 2000020000 := by rw [mul_assoc, ← pow_add]
  have h2 : 4 * c.h ≤ c.E / c.H * c.p ^ 2000020000 := by
    rw [h_eq_p_pow c]
    have ha : 4 * c.p ^ 10000 ≤ c.p ^ 2000020000 := mul_p_pow_le c (by omega) (by decide)
    exact ha.trans (Nat.le_mul_of_pos_left _ hEh)
  have h3 : 2 * (c.E / c.H * c.p ^ 2000020000) ≤ c.E / c.H * c.p ^ 2000030000 := by
    calc 2 * (c.E / c.H * c.p ^ 2000020000) = c.E / c.H * (2 * c.p ^ 2000020000) := mul_left_comm ..
      _ ≤ c.E / c.H * c.p ^ 2000030000 := Nat.mul_le_mul_left _ (mul_p_pow_le c (by omega) (by decide))
  omega

/-- Implement a sum over letters of a typed seed alphabet. -/
lemma tasks {A : Type} [Fintype A] [Bus A] [Finite (Bus.Pin A)] [Ready A]
    (order : A → Order c I)
    (short : width A ≤ budget c)
    (count : Nat.card I ≤ budget c)
    (gates : Gates order (budget c))
    (load : ∀ b x u p, assess d x (order b) u ≠ 0 →
      (∑ i, ((order b).2.2 i).uses p) ≤ c.quota) :
    ∃ t : c.Tasks, ∀ x, t.eval x = ∑ b, ∑ u, assess d x (order b) u := by
  let emit := fun z : Option A =>
    if h : z.isSome then (order (z.get h)).output else none
  have hbud_le : budget c ≤ c.taskCost := by
    unfold budget; rw [shield_eq]; exact toll_le_taskCost c (by decide)
  have hplan_gates : Gates (fun b : Bits (budget c) => emit (dec short b)) c.taskCost := by
    rcases isEmpty_or_nonempty A with hE | hNE
    · have heq : (fun b : Bits (budget c) => emit (dec short b)) = fun _ => none := by
        funext b
        cases h : dec short b with
        | none => rfl
        | some a => exact (hE.false a).elim
      rw [heq]
      exact CostAux.le (CostAux.const (Deck.own (Bits (budget c))) none) (Nat.zero_le _)
    · let a₀ := Classical.choice hNE
      have hmk : Gates (Order.list (c := c) (I := I)) 0 := by
        refine MakesAux.sub ?_
        rintro _ ⟨⟨i, j⟩ | k, rfl⟩
        · exact ⟨Sum.inr (Sum.inr ⟨(Finite.equivFin I).symm i, j⟩), rfl⟩
        · exact ⟨Sum.inl k, rfl⟩
      have hout_gates : Gates (Order.output (c := c) (I := I))
          (4 * width (Option (c.Roster (Nat.card I)))) := by
        let DO := Deck.own (Order c I)
        have hcond : Cost DO (fun a : Order c I => a.2.1) 0 :=
          CostAux.fst (CostAux.snd (CostAux.own _))
        have hsome : Cost DO (fun a : Order c I => some a.list) 0 :=
          CostAux.le (CostAux.map hmk GatesAux.someOpt) (by omega)
        exact CostAux.le (CostAux.congr (CostAux.itePin hcond hsome (CostAux.const DO none))
          (fun _ => rfl)) (by omega)
      have hemit_gates : Gates emit
          (4 * width A + budget c + 8 * width (Option (c.Roster (Nat.card I)))) := by
        let DA := Deck.own (Option A)
        have hisSome : Cost DA (fun z : Option A => z.isSome = true) 0 :=
          CostAux.le (CostAux.map (CostAux.map (CostAux.own _) GatesAux.isSome) GatesAux.true_eq) (by omega)
        have hgetD : Cost DA (fun z : Option A => z.getD a₀) (4 * width A) :=
          CostAux.le (CostAux.map (CostAux.pair (CostAux.own _) (CostAux.const DA a₀)) GatesAux.getD) (by omega)
        have hord : Cost DA (fun z : Option A => order (z.getD a₀)) (4 * width A + budget c) :=
          CostAux.map hgetD gates
        have hout : Cost DA (fun z : Option A => (order (z.getD a₀)).output)
            (4 * width A + budget c + 4 * width (Option (c.Roster (Nat.card I)))) :=
          CostAux.map hord hout_gates
        have hfull := CostAux.itePin hisSome hout (CostAux.const DA none)
        have hcongr : ∀ z : Option A,
            (if z.isSome = true then (order (z.getD a₀)).output else none) = emit z := by
          intro z
          cases z with
          | none => rfl
          | some a => rfl
        exact CostAux.le (CostAux.congr hfull hcongr) (by omega)
      have hdec : Cost (Deck.own (Bits (budget c))) (fun b : Bits (budget c) => dec short b)
          (2 ^ 24 * (1 + budget c)) :=
        GatesAux.dec_bound short
      refine CostAux.le (CostAux.map hdec hemit_gates) ?_
      rw [width_option]
      have hwr := width_roster_le c count
      have hp100 := p_ge_100 c
      have hb1 : 1 ≤ budget c := by unfold budget; exact toll_pos c _
      have hb_le : budget c ≤ toll c (shield 2000030000) := by
        unfold budget; apply toll_mono c; rw [shield_eq, shield_eq]; decide
      have htot : 2 ^ 24 * (1 + budget c) +
          (4 * width A + budget c + 8 * (width (c.Roster (Nat.card I)) + 1)) ≤
          toll c (shield 2000030001) := by
        have hstep : 2 ^ 24 * (1 + budget c) +
            (4 * width A + budget c + 8 * (width (c.Roster (Nat.card I)) + 1)) ≤
            (2 ^ 27) * toll c (shield 2000030000) := by
          omega
        have h227 : 2 ^ 27 ≤ c.p := by
          have h1 : 2 ^ 27 ≤ 2 ^ c.dp := by
            apply Nat.pow_le_pow_right (by decide)
            have := ScaleAux.dp_ge c
            have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
            omega
          rwa [← c.p_eq] at h1
        exact hstep.trans (mul_toll_le c h227 (by rw [shield_eq, shield_eq]))
      exact htot.trans (by rw [shield_eq]; exact toll_le_taskCost c (by decide))
  refine ⟨{
    dictionary := d
    n := Nat.card I
    small := count.trans hbud_le
    bits := budget c
    short := hbud_le
    plan := fun b => emit (dec short b)
    gates := hplan_gates
    uses := ?_
  }, ?_⟩
  · intro bits r x p eqn nz
    change emit (dec short bits) = _ at eqn
    cases h : dec short bits with
    | none => simp [h, emit] at eqn
    | some b =>
      have out : (order b).output = some r := by simpa [h, emit] using eqn
      have ne : (∑ u, assess d x (order b) u) ≠ 0 := by
        rw [← value, out]; exact nz
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
      have e : (order b).list = r := by
        unfold output at out
        split at out
        · exact Option.some.inj out
        · contradiction
      rw [← e]
      exact (Fintype.sum_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)).trans_le
        (load b x u p hu)
  · intro x
    exact (sum_dec short (fun z => (emit z).elim 0 (fun r => r.eval d x)) rfl).trans
      (sum_congr rfl (fun b _ => value d x (order b)))

end Order

namespace Tape

variable {A B : Type} [Fintype A] [Fintype B] (t : Tape c A) (s : Tape c B) {m : ℕ}

/-- Sum one evaluation fiber, with exponent normalization. -/
lemma account (ht : t.Before m) (hs : s.After m) (a : A) (f : c.Scratch → ℚ) (g : B → ℚ)
    (matchup : ∀ u, t.get u = a →
      f u = 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g (s.get u)) :
    (∑ u ∈ univ.filter (fun u => t.get u = a), f u) = ∑ b, g b := by
  rw [← sum_fiberwise _ s.get]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  let z := 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g b
  rw [sum_congr (g := fun _ => z) rfl]
  · have h := (t.join s ht hs).uniform (a, b) z
    simp only [get_join, Prod.mk.injEq, fee_join, ← sum_filter] at h
    rw [h]; dsimp only [z]
    rw [← mul_assoc, ← zpow_add₀ (by decide)]
    push_cast
    rw [show _ - (_ + _) + (_ + _ - _) = (0 : ℤ) from
      sub_add_sub_cancel _ _ _ |>.trans (sub_self _)]
    simp
  · intro u hu
    obtain ⟨_, e, h⟩ := mem_filter.mp hu
    rw [matchup _ e, h]

end Tape

end OrderSec

/-! ## 4. Packed Graph Walks (`Press/Path.lean`) -/

section PathSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Wiring in packed coordinates. -/
abbrev PackedGraph := Frame f.D f.B t.Z

/-- Pack wiring by mixer. -/
def packGraph (g : f.Graph) (i : t.Index) : t.PackedGraph :=
  g.pack (t.mix i).get

private lemma small_index_X : 2 * width (t.Index × f.X) ≤ c.h := by
  rw [width_prod]
  have h1 := width_index_le c t
  have h2 := (width_X_le c f).trans (dH_le_p c)
  have h3 := h_eq_p_pow c
  have hp100 := p_ge_100 c
  have h4 : 4 * c.p ≤ c.p ^ 10000 :=
    (show 4 * c.p ≤ c.p ^ 2 by nlinarith).trans (p_pow_le_p_pow c (by decide))
  omega

/-- Reexpress graph after packing by tabulating map of shifts. -/
lemma packGraph_gates :
    Gates (fun p : f.Graph × t.Index => t.packGraph p.1 p.2)
      (toll c (shield 200000)) := by
  let conv (a : t.Index × f.X) := (t.mix a.1).get.symm a.2
  let D0 := Deck.own (f.Graph × t.Index)
  have hreq : Cost D0
      (fun (p : f.Graph × t.Index) (bd : f.B × Port f.D) => (p.2, (p.1.dart bd.1 bd.2).2)) 0 := by
    have hpi := CostAux.pi' (D := D0)
      (fun (p : f.Graph × t.Index) (bd : f.B × Port f.D) => (p.2, (p.1.dart bd.1 bd.2).2))
      (fun _ => 0) fun bd => by
        have h1 : Cost D0 (fun p : f.Graph × t.Index => p.2) 0 := CostAux.snd (CostAux.own _)
        have h2 : Cost D0 (fun p : f.Graph × t.Index => (p.1.dart bd.1 bd.2).2) 0 :=
          CostAux.snd (CostAux.eval (CostAux.eval
            (Circuit.cost_equiv_toFun (Circuit.frameEquiv f.D f.B f.X) (CostAux.fst (CostAux.own _)))
            bd.1) bd.2)
        exact CostAux.pair h1 h2
    rwa [tally_zero] at hpi
  have htab := CostAux.map hreq (Circuit.tabulate_gates c conv (small_index_X t))
  let D1 := deckAdd D0 (fun p => tabulate c conv
    (fun bd : f.B × Port f.D => (p.2, (p.1.dart bd.1 bd.2).2)) (small_index_X t))
  have hout : Cost D1 (fun p : f.Graph × t.Index => t.packGraph p.1 p.2) 0 := by
    have hpi := CostAux.pi' (D := D1)
      (fun (p : f.Graph × t.Index) (b : f.B) =>
        fun d : Port f.D => ((p.1.dart b d).1,
          tabulate c conv (fun bd : f.B × Port f.D => (p.2, (p.1.dart bd.1 bd.2).2))
            (small_index_X t) (b, d)))
      (fun _ => 0) fun b => by
        have hpi2 := CostAux.pi' (D := D1)
          (fun (p : f.Graph × t.Index) (d : Port f.D) => ((p.1.dart b d).1,
            tabulate c conv (fun bd : f.B × Port f.D => (p.2, (p.1.dart bd.1 bd.2).2))
              (small_index_X t) (b, d)))
          (fun _ => 0) fun d => by
            have h1 : Cost D1 (fun p : f.Graph × t.Index => (p.1.dart b d).1) 0 :=
              CostAux.fst (CostAux.eval (CostAux.eval
                (Circuit.cost_equiv_toFun (Circuit.frameEquiv f.D f.B f.X)
                  (CostAux.fst (CostAux.weaken (CostAux.own _) _))) b) d)
            have h2 : Cost D1 (fun p : f.Graph × t.Index =>
                tabulate c conv (fun bd : f.B × Port f.D => (p.2, (p.1.dart bd.1 bd.2).2))
                  (small_index_X t) (b, d)) 0 :=
              CostAux.eval (CostAux.last D0 _) (b, d)
            exact CostAux.pair h1 h2
        rwa [tally_zero] at hpi2
    rw [tally_zero] at hpi
    exact Circuit.cost_equiv_symm (Circuit.frameEquiv f.D f.B t.Z) hpi
  refine CostAux.le (CostAux.bind htab hout) ?_
  rw [zero_add, add_zero]
  have hEh := E_div_H_pos c
  have hp100 := p_ge_100 c
  have hcard : 2 ^ (c.h / 2) + Nat.card (f.B × Port f.D) ≤ c.E / c.H * c.p ^ 4 := by
    have h1 : 2 ^ (c.h / 2) ≤ c.E / c.H := two_pow_half_h_le_E_div_H c
    have hB := card_B_le c f
    have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
      change Nat.card (f.D.ty × Bool) ≤ 2 * c.p
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      have := f.dirs.trans (M_le_p c); omega
    have hBD : Nat.card (f.B × Port f.D) ≤ c.E / c.H * c.p ^ 3 * 2 := by
      rw [Nat.card_prod]
      calc Nat.card f.B * Nat.card (Port f.D)
          ≤ (c.E / c.H * c.p ^ 2) * (2 * c.p) := Nat.mul_le_mul hB hD
        _ = c.E / c.H * c.p ^ 3 * 2 := by ring
    have h3 : c.E / c.H + c.E / c.H * c.p ^ 3 * 2 ≤ c.E / c.H * (3 * c.p ^ 3) := by
      have hp3 : 1 ≤ c.p ^ 3 := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
      nlinarith
    have h4 : 3 * c.p ^ 3 ≤ c.p ^ 4 := mul_p_pow_le c (by omega) le_rfl
    calc 2 ^ (c.h / 2) + Nat.card (f.B × Port f.D)
        ≤ c.E / c.H + c.E / c.H * c.p ^ 3 * 2 := Nat.add_le_add h1 hBD
      _ ≤ c.E / c.H * (3 * c.p ^ 3) := h3
      _ ≤ c.E / c.H * c.p ^ 4 := Nat.mul_le_mul_left _ h4
  have hw : c.h + width t.Z ≤ c.p ^ 40000 := by
    have h1 := h_eq_p_pow c
    have h2 := width_Z_le c t
    have h3 : 2 * c.p ≤ c.p ^ 10000 :=
      (show 2 * c.p ≤ c.p ^ 2 by nlinarith).trans (p_pow_le_p_pow c (by decide))
    have h4 : 2 * c.p ^ 10000 ≤ c.p ^ 40000 := mul_p_pow_le c (by omega) (by decide)
    omega
  rw [shield_eq 200000]
  exact sortCost_toll_bound c hcard hw (by decide) (by decide)

/-- Batch of walks with common path. -/
def walk (path : List (Port f.D)) (g : t.PackedGraph)
    (pts : f.B → f.B × t.Z) : f.B → f.B × t.Z :=
  fun b => g.walk path (pts b)

/-- Walk in parallel from many points: batch lookup darts at each step. -/
lemma walk_gates (path : List (Port f.D)) :
    Gates (fun p : t.PackedGraph × (f.B → f.B × t.Z) =>
      t.walk path p.1 p.2)
      (path.length * toll c (shield 200000)) := by
  induction path with
  | nil =>
    have h := CostAux.snd (CostAux.own (t.PackedGraph × (f.B → f.B × t.Z)))
    exact CostAux.le (CostAux.congr h (fun _ => rfl)) (Nat.zero_le _)
  | cons d path ih =>
    let S := t.PackedGraph × (f.B → f.B × t.Z)
    let step (p : S) : S :=
      let fetched := batch (fun b => p.1.dart b d) (fun b => (p.2 b).1)
      (p.1, fun b => ((fetched b).1, (fetched b).2 + (p.2 b).2))
    have hs : Gates step (toll c (shield 200000)) := by
      let D0 := Deck.own S
      have hdata : Cost D0 (fun (p : S) (b : f.B) => p.1.dart b d) 0 := by
        have hpi := CostAux.pi' (D := D0) (fun (p : S) (b : f.B) => p.1.dart b d) (fun _ => 0)
          (fun b => CostAux.eval (CostAux.eval
            (Circuit.cost_equiv_toFun (Circuit.frameEquiv f.D f.B t.Z) (CostAux.fst (CostAux.own S))) b) d)
        rwa [tally_zero] at hpi
      have haddr : Cost D0 (fun (p : S) (b : f.B) => (p.2 b).1) 0 := by
        have hpi := CostAux.pi' (D := D0) (fun (p : S) (b : f.B) => (p.2 b).1) (fun _ => 0)
          (fun b => CostAux.fst (CostAux.eval (CostAux.snd (CostAux.own S)) b))
        rwa [tally_zero] at hpi
      have hfetch := CostAux.map (CostAux.pair hdata haddr)
        (GatesAux.batch_wire (ι := f.B) (κ := f.B) (α := f.B × t.Z))
      let fetched : S → f.B → f.B × t.Z := fun p => batch (fun b => p.1.dart b d) (fun b => (p.2 b).1)
      let D1 := deckAdd D0 fetched
      have hupd : Cost D1 (fun p : S => (p.1, fun b => ((fetched p b).1, (fetched p b).2 + (p.2 b).2)))
          (∑ _b : f.B, 2 ^ 20 * (t.h + lo c + t.k)) := by
        have h1 : Cost D1 (fun p : S => p.1) 0 := CostAux.fst (CostAux.weaken (CostAux.own S) fetched)
        have h2 : Cost D1 (fun (p : S) (b : f.B) => ((fetched p b).1, (fetched p b).2 + (p.2 b).2))
            (∑ _b : f.B, 2 ^ 20 * (t.h + lo c + t.k)) :=
          CostAux.pi (D := D1) fun b => by
            have hf1 : Cost D1 (fun p : S => (fetched p b).1) 0 :=
              CostAux.fst (CostAux.eval (CostAux.last D0 fetched) b)
            have hf2 : Cost D1 (fun p : S => (fetched p b).2) 0 :=
              CostAux.snd (CostAux.eval (CostAux.last D0 fetched) b)
            have hp2 : Cost D1 (fun p : S => (p.2 b).2) 0 :=
              CostAux.snd (CostAux.eval (CostAux.snd (CostAux.weaken (CostAux.own S) fetched)) b)
            have hadd := CostAux.map (CostAux.pair hf2 hp2) (Circuit.add_full (n := t.h) (l := lo c) (k := t.k))
            exact CostAux.le (CostAux.pair hf1 hadd) (by omega)
        exact CostAux.le (CostAux.pair h1 h2) (by omega)
      refine CostAux.le (CostAux.bind hfetch hupd) ?_
      rw [zero_add]
      have hp100 := p_ge_100 c
      have hB := card_B_le c f
      have hcard : Nat.card f.B + Nat.card f.B ≤ c.E / c.H * c.p ^ 3 := by
        have h2 : 2 * c.p ^ 2 ≤ c.p ^ 3 := mul_p_pow_le c (by omega) le_rfl
        calc Nat.card f.B + Nat.card f.B ≤ c.E / c.H * c.p ^ 2 + c.E / c.H * c.p ^ 2 :=
              Nat.add_le_add hB hB
          _ = c.E / c.H * (2 * c.p ^ 2) := by ring
          _ ≤ c.E / c.H * c.p ^ 3 := Nat.mul_le_mul_left _ h2
      have hw : width f.B + width (f.B × t.Z) ≤ c.p ^ 40000 := by
        rw [width_prod]
        have hB1 : width f.B ≤ c.p * c.h ^ 2 := f.bus_size.trans (Nat.mul_le_mul_right _ f.early)
        have hB2 : width f.B ≤ c.p ^ 20001 := by
          rw [h_eq_p_pow c] at hB1
          calc width f.B ≤ c.p * (c.p ^ 10000) ^ 2 := hB1
            _ = c.p ^ 20001 := by rw [← pow_mul, ← pow_succ']
        have hZ := width_Z_le c t
        have hZ2 : 2 * c.p ≤ c.p ^ 20001 :=
          (show 2 * c.p ≤ c.p ^ 2 by nlinarith).trans (p_pow_le_p_pow c (by decide))
        have h3 : 3 * c.p ^ 20001 ≤ c.p ^ 40000 := mul_p_pow_le c (by omega) (by decide)
        omega
      have hsort : 2 ^ shield 80 * sortCost (Nat.card f.B + Nat.card f.B) (width f.B + width (f.B × t.Z)) ≤
          toll c 190000 := by
        have h80 : 2 ^ shield 80 ≤ 2 ^ shield 1000 :=
          Nat.pow_le_pow_right (by decide) (by rw [shield_eq, shield_eq]; decide)
        exact (Nat.mul_le_mul_right _ h80).trans
          (sortCost_toll_bound c hcard hw (by decide) (by decide))
      have hsum : (∑ _b : f.B, 2 ^ 20 * (t.h + lo c + t.k)) ≤ toll c 190000 := by
        rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, toll_eq_p_pow]
        have hhlk : t.h + lo c + t.k ≤ 2 * c.p := by
          have h1 := t.high.trans f.high
          have h2 := dH_le_p c
          have h3 := t.k_le.trans (t.small.trans (M_le_p c))
          have := hi_add_lo_add_block c; omega
        have h221 : 2 ^ 20 * (2 * c.p) ≤ c.p ^ 3 := by
          have h21 : 2 ^ 21 ≤ c.p := by
            rw [c.p_eq]; apply Nat.pow_le_pow_right (by decide)
            have := ScaleAux.dp_ge c
            have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
            omega
          calc 2 ^ 20 * (2 * c.p) = 2 ^ 21 * c.p := by ring
            _ ≤ c.p * c.p := Nat.mul_le_mul_right _ h21
            _ = c.p ^ 2 := by ring
            _ ≤ c.p ^ 3 := p_pow_le_p_pow c (by decide)
        calc Nat.card f.B * (2 ^ 20 * (t.h + lo c + t.k))
            ≤ (c.E / c.H * c.p ^ 2) * c.p ^ 3 := Nat.mul_le_mul hB ((Nat.mul_le_mul_left _ hhlk).trans h221)
          _ = c.E / c.H * c.p ^ 5 := by rw [mul_assoc, ← pow_add]
          _ ≤ c.E / c.H * c.p ^ 190000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
      have h2t : 2 * toll c 190000 ≤ toll c (shield 200000) := by
        rw [shield_eq]; exact mul_toll_le c (by omega) (by decide)
      omega
    rw [List.length_cons, add_mul, one_mul, add_comm]
    have hcomp := CostAux.map hs ih
    refine CostAux.congr hcomp ?_
    intro p; funext b
    simp only [walk, step, Frame.walk, Frame.send, batch, Function.comp_apply, add_comm]

/-- Stencil neighborhood locations per base. -/
def locations (g : t.PackedGraph) : f.B → t.stencil.H → f.B × t.Y :=
  t.stencil.loc g

lemma locations_gates : Gates t.locations (toll c (shield 210000)) := by
  let D0 := Deck.own t.PackedGraph
  have hpi : Cost D0 (fun (g : t.PackedGraph) (h : t.stencil.H) =>
      t.walk (t.stencil.path h) g (fun b => (b, 0)))
      (∑ h : t.stencil.H, (t.stencil.path h).length * toll c (shield 200000)) :=
    CostAux.pi (D := D0) fun h => by
      have hp : Cost D0 (fun g : t.PackedGraph => (g, fun b : f.B => (b, (0 : t.Z)))) 0 :=
        CostAux.pair (CostAux.own t.PackedGraph) (CostAux.const D0 _)
      exact CostAux.le (CostAux.map hp (t.walk_gates (t.stencil.path h))) (by omega)
  let w : t.PackedGraph → t.stencil.H → f.B → f.B × t.Z :=
    fun g h => t.walk (t.stencil.path h) g (fun b => (b, 0))
  let D1 := deckAdd D0 w
  have hout : Cost D1 (fun (g : t.PackedGraph) (b : f.B) (h : t.stencil.H) =>
      ((w g h b).1, (w g h b).2.1)) 0 := by
    have h1 := CostAux.pi' (D := D1)
      (fun (g : t.PackedGraph) (b : f.B) => fun h : t.stencil.H => ((w g h b).1, (w g h b).2.1))
      (fun _ => 0) fun b => by
        have h2 := CostAux.pi' (D := D1)
          (fun (g : t.PackedGraph) (h : t.stencil.H) => ((w g h b).1, (w g h b).2.1))
          (fun _ => 0) fun h => by
            have hev := CostAux.eval (CostAux.eval (CostAux.last D0 w) h) b
            exact CostAux.pair (CostAux.fst hev) (CostAux.fst (CostAux.snd hev))
        rwa [tally_zero] at h2
    rwa [tally_zero] at h1
  refine CostAux.le (CostAux.congr (CostAux.bind hpi hout) (fun g => rfl)) ?_
  rw [add_zero]
  have hsum : (∑ h : t.stencil.H, (t.stencil.path h).length * toll c (shield 200000)) ≤
      Nat.card t.stencil.H.ty * (t.τ * toll c (shield 200000)) := by
    calc _ ≤ ∑ _h : t.stencil.H, (t.τ * toll c (shield 200000)) :=
          sum_le_sum fun h _ => Nat.mul_le_mul_right _ (t.length h)
      _ = Nat.card t.stencil.H.ty * (t.τ * toll c (shield 200000)) := by
          rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hτ : t.τ ≤ c.p := t.small.trans (M_le_p c)
  have hcard : Nat.card t.stencil.H.ty ≤ c.p := t.paths.trans hτ
  have h1 : t.τ * toll c (shield 200000) ≤ toll c 200001 := by
    rw [shield_eq]; exact mul_toll_le c hτ le_rfl
  have h2 : Nat.card t.stencil.H.ty * toll c 200001 ≤ toll c (shield 210000) := by
    rw [shield_eq]; exact mul_toll_le c hcard (by decide)
  exact hsum.trans ((Nat.mul_le_mul_left _ h1).trans h2)

end Turn

end PathSec

/-! ## 5. Extension Chains (`Press/Run.lean`) -/

section RunSec

variable {c : Scale} {s t u : Stage c} {n l : ℕ}

namespace Draft

variable {v : Draft s t} {w : Draft t u}
  (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c))

/-- Compose protocols on consecutive slot ranges. -/
abbrev append (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c)) : Draft s u where
  Seed := v.Seed × w.Seed
  Secret := v.Secret × w.Secret
  Index := v.Index ⊕ w.Index
  tape := v.tape.join w.tape (by simpa using hv.before) hw.after
  need d := v.need d ∧ w.need d
  valid a b i j := v.valid a b i.1 j.1 ∧ w.valid (v.info a i.1) (v.hide b j.1) i.2 j.2
  info a i := w.info (v.info a i.1) i.2
  hide b j := w.hide (v.hide b j.1) j.2
  jobs a i := serialTest (v.jobs a i.1) (w.jobs (v.info a i.1) i.2)

lemma pay_next (a b x) (ok : s.ok a b) (i j) :
    NearV3 (aim c) (v.pay a b x i j)
      (∑ k, ∑ r, (append hv hw).pay a b x (i, k) (j, r)) := by
  by_cases h : v.valid a b i j
  · simpa [pay, append, h] using hw.near (v.info a i) (v.hide b j) x (hv.ok _ _ _ _ ok h)
  simp [pay, h, NearV3.refl]

variable (np : 0 < n) (lp : 0 < l) (fits : n + l ≤ c.p)

include np lp fits

/-- Summing new error over old public and private choices has limited precision cost. -/
lemma next_near (a b x) (ok : s.ok a b) :
    NearV3 (quality c (n + l)) (s.value a b x)
      (∑ i, ∑ j, (append hv hw).pay a b x i j) := by
  change NearV3 _ _ (∑ i : v.Seed × w.Seed, ∑ j : v.Secret × w.Secret,
    (append hv hw).pay a b x i j)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := v.Secret)]
  refine (hv.near _ _ x ok).trans (n := quality c n) ?_ ?_
  · refine NearV3.sum (m := quality c n + Nat.clog 2 (Nat.card v.Seed)) (fun i => ?_) le_rfl
    rw [sum_comm]
    refine NearV3.sum (pay_next hv hw a b x ok i) ?_
    have ha : Nat.clog 2 (Nat.card v.Seed) ≤ c.E := by
      have h1 : Nat.clog 2 (Nat.card v.Seed) ≤ width v.Seed :=
        ScaleAux.clog_le_of_le_pow (bus_card v.Seed)
      have h2 : n * charge c ≤ c.p * toll c (shield 1000000000) :=
        Nat.mul_le_mul (by omega) le_rfl
      have h3 : c.p * toll c (shield 1000000000) ≤ c.taskCost := by
        have hm : c.p * toll c (shield 1000000000) ≤ toll c 1000000001 := by
          rw [shield_eq]; exact mul_toll_le c le_rfl le_rfl
        exact hm.trans (toll_le_taskCost c (by decide))
      have h4 : c.taskCost ≤ c.E := Nat.div_le_self _ _
      exact (h1.trans hv.width_le).trans (h2.trans (h3.trans h4))
    have hb : Nat.clog 2 (Nat.card v.Secret) ≤ c.E := by
      have h1 : Nat.clog 2 (Nat.card v.Secret) ≤ v.tape.fee := by
        rw [v.tape.card, Nat.clog_pow _ _ (by decide : 1 < 2)]
      have h2 : v.tape.fee ≤ c.pageCount * floorAt c (0 + n) * c.q := v.tape.fee_le hv.before
      have h3 : c.pageCount * floorAt c (0 + n) * c.q ≤ c.E := by
        unfold floorAt strip Scale.pageCount
        rw [zero_add, Nat.div_div_eq_div_mul]
        have hP : 2 * c.k * (c.P / (c.q * c.T)) * c.q ≤ 2 * c.k * (c.P / c.T) := by
          have hd : c.P / (c.q * c.T) * c.q ≤ c.P / c.T := by
            rw [mul_comm c.q c.T, ← Nat.div_div_eq_div_mul]
            exact Nat.div_mul_le_self _ _
          calc 2 * c.k * (c.P / (c.q * c.T)) * c.q
              = 2 * c.k * (c.P / (c.q * c.T) * c.q) := by ring
            _ ≤ 2 * c.k * (c.P / c.T) := Nat.mul_le_mul_left _ hd
        have hkn : 2 * c.k * (n * (c.T ^ 2 / c.p ^ 13)) ≤ c.T ^ 2 := by
          have hk : 2 * c.k ≤ c.p := by
            have := ScaleAux.k_le_s c
            have hs : c.s ≤ c.p := by
              rw [c.s_eq, c.p_eq]; apply Nat.pow_le_pow_right (by decide)
              have := ScaleAux.dp_ge c; omega
            have h2s : 2 * c.s ≤ c.p := by
              rw [c.s_eq, c.p_eq]
              have h1 : 2 * 2 ^ c.S = 2 ^ (c.S + 1) := by rw [pow_succ]; ring
              rw [h1]; apply Nat.pow_le_pow_right (by decide)
              have := ScaleAux.dp_ge c
              have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
              omega
            omega
          have hn : n ≤ c.p := by omega
          have hpp : 2 * c.k * n ≤ c.p ^ 13 := by
            calc 2 * c.k * n ≤ c.p * c.p := Nat.mul_le_mul hk hn
              _ = c.p ^ 2 := by ring
              _ ≤ c.p ^ 13 := p_pow_le_p_pow c (by decide)
          calc 2 * c.k * (n * (c.T ^ 2 / c.p ^ 13))
              = (2 * c.k * n) * (c.T ^ 2 / c.p ^ 13) := by ring
            _ ≤ c.p ^ 13 * (c.T ^ 2 / c.p ^ 13) := Nat.mul_le_mul_right _ hpp
            _ ≤ c.T ^ 2 := Nat.mul_div_le _ _
        have hTdiv : c.P / c.T * c.T ≤ c.P := Nat.div_mul_le_self _ _
        calc 2 * c.k * (c.P / (c.q * c.T)) * (n * (c.T ^ 2 / c.p ^ 13)) * c.q
            = (2 * c.k * (c.P / (c.q * c.T)) * c.q) * (n * (c.T ^ 2 / c.p ^ 13)) := by ring
          _ ≤ (2 * c.k * (c.P / c.T)) * (n * (c.T ^ 2 / c.p ^ 13)) := Nat.mul_le_mul_right _ hP
          _ = (c.P / c.T) * (2 * c.k * (n * (c.T ^ 2 / c.p ^ 13))) := by ring
          _ ≤ (c.P / c.T) * c.T ^ 2 := Nat.mul_le_mul_left _ hkn
          _ = (c.P / c.T * c.T) * c.T := by ring
          _ ≤ c.P * c.T := Nat.mul_le_mul_right _ hTdiv
          _ = c.E := by rw [c.E_eq, mul_comm]
      exact h1.trans (h2.trans h3)
    have hc : 2 * c.E ≤ 32 * c.r * c.E := by
      have hr : 1 ≤ c.r := ScaleAux.r_pos c
      nlinarith
    unfold quality aim
    rw [show 64 * c.r * c.E = 2 * (32 * c.r * c.E) by ring]
    omega
  · have hnp : n < 32 * c.r * c.E := by
      have h1 : c.p ≤ c.E := by
        have hp : c.p ≤ c.P := by
          rw [c.p_eq, ScaleAux.P_pow2 c]
          apply Nat.pow_le_pow_right (by decide)
          have := ScaleAux.dp_ge c; have := ScaleAux.h_ge c; omega
        exact hp.trans (by rw [c.E_eq]; exact Nat.le_mul_of_pos_left _ (ScaleAux.T_pos c))
      have hr := ScaleAux.r_pos c
      have hE := ScaleAux.E_pos c
      nlinarith
    unfold quality; omega

lemma append_sound : (append hv hw).Sound 0 (n + l) (quality c (n + l)) where
  width_le := by
    change width (v.Seed × w.Seed) ≤ _
    rw [width_prod, add_mul]
    exact Nat.add_le_add hv.width_le hw.width_le
  count := by
    change Nat.card (v.Index ⊕ w.Index) ≤ _
    rw [Nat.card_sum, add_mul]
    exact Nat.add_le_add hv.count hw.count
  before := by
    rw [zero_add]
    exact v.tape.before_join w.tape (by simpa using hv.before) hw.after
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) hw.before
  after _ := by unfold floorAt; simp
  dict := by
    have d : Reserved 0 n v.need := by simpa using hv.dict
    rw [zero_add]; exact d.and hw.dict
  gates := by
    let S := s.Public × v.Seed × w.Seed
    let D0 := Deck.own S
    have ha : Cost D0 (fun p : S => v.plan (p.1, p.2.1)) (n * charge c - 1) := by
      have h1 : Cost D0 (fun p : S => (p.1, p.2.1)) 0 :=
        CostAux.pair (CostAux.fst (CostAux.own S)) (CostAux.fst (CostAux.snd (CostAux.own S)))
      exact CostAux.le (CostAux.map h1 hv.gates) (by omega)
    let fa : S → t.Public × (Prop × (v.Index → c.Job)) := fun p => v.plan (p.1, p.2.1)
    let D1 := deckAdd D0 fa
    have hb : Cost D1 (fun p : S => w.plan ((fa p).1, p.2.2)) (l * charge c - 1) := by
      have h1 : Cost D1 (fun p : S => ((fa p).1, p.2.2)) 0 :=
        CostAux.pair (CostAux.fst (CostAux.last D0 fa))
          (CostAux.snd (CostAux.snd (CostAux.weaken (CostAux.own S) fa)))
      exact CostAux.le (CostAux.map h1 hw.gates) (by omega)
    let fb : S → u.Public × (Prop × (w.Index → c.Job)) := fun p => w.plan ((fa p).1, p.2.2)
    let D2 := deckAdd D1 fb
    have hcomb : Cost D2 (fun p : S => ((fb p).1, serialTest (fa p).2 (fb p).2)) 1 := by
      have hu : Cost D2 (fun p : S => (fb p).1) 0 := CostAux.fst (CostAux.last D1 fb)
      have ha1 : Cost D2 (fun p : S => (fa p).2.1) 0 :=
        CostAux.fst (CostAux.snd (CostAux.weaken (CostAux.last D0 fa) fb))
      have hb1 : Cost D2 (fun p : S => (fb p).2.1) 0 :=
        CostAux.fst (CostAux.snd (CostAux.last D1 fb))
      have hand : Cost D2 (fun p : S => (fa p).2.1 ∧ (fb p).2.1) 1 :=
        CostAux.le (CostAux.map (CostAux.pair ha1 hb1) GatesAux.andProp) (by omega)
      have ha2 : Cost D2 (fun p : S => (fa p).2.2) 0 :=
        CostAux.snd (CostAux.snd (CostAux.weaken (CostAux.last D0 fa) fb))
      have hb2 : Cost D2 (fun p : S => (fb p).2.2) 0 :=
        CostAux.snd (CostAux.snd (CostAux.last D1 fb))
      have hcat : Cost D2 (fun p : S => concat (fa p).2.2 (fb p).2.2) 0 :=
        CostAux.le (CostAux.map (CostAux.pair ha2 hb2) concat_gates) (by omega)
      exact CostAux.le (CostAux.pair hu (CostAux.pair hand hcat)) (by omega)
    have htot := CostAux.bind ha (CostAux.bind hb hcomb)
    refine CostAux.le (CostAux.congr htot (fun _ => rfl)) ?_
    have hch : 0 < charge c := toll_pos c _
    have hn : 0 < n * charge c := Nat.mul_pos np hch
    have hl : 0 < l * charge c := Nat.mul_pos lp hch
    rw [add_mul]; omega
  view z := by rw [hw.view, hv.view]; rfl
  ok a b i j h e := hw.ok _ _ _ _ (hv.ok _ _ _ _ h e.1) e.2
  load a b i j p h e := by
    rw [show (append hv hw).jobs a i = serialTest (v.jobs a i.1) (w.jobs _ i.2) from rfl,
      rent_serial, add_mul]
    exact Nat.add_le_add (hv.load _ _ _ _ p h e.1)
      (hw.load _ _ _ _ p (hv.ok _ _ _ _ h e.1) e.2)
  test a z i d x h keys := by
    dsimp only [append]
    rw [audit_serial, hv.test a z i.1 d x h keys.1, Tape.get_join]
    by_cases e : v.valid a (s.view z) i.1 (v.tape.get z)
    · rw [← hv.view]
      have ok : t.ok (v.info a i.1) (t.view z) := by
        rw [hv.view]
        exact hv.ok _ _ _ _ h e
      rw [hw.test _ z i.2 d x ok keys.2]
      simp [yes, e]
    · simp [yes, e]
  near := next_near hv hw np lp fits

end Draft

lemma Advance.run (e : Advance s t 0 n) (np : 0 < n) : Run s t n := by
  obtain ⟨v, h⟩ := e
  exact ⟨np, v, { h with near := fun a b x ok => (h.near _ _ x ok).mono (by
    have : 64 * c.r * c.E = 2 * (32 * c.r * c.E) := by ring
    unfold aim quality; omega) }⟩

/-- Extend run by one expansion step. -/
lemma Run.trans (e : Run s t n) (h : Advance t u n l) (lp : 0 < l) (fits : n + l ≤ c.p) :
    Run s u (n + l) := by
  obtain ⟨np, v, hv⟩ := e
  obtain ⟨w, hw⟩ := h
  exact ⟨by omega, Draft.append hv hw, Draft.append_sound hv hw np lp fits⟩

end RunSec

/-! ## 6. Exterior Line Updates (`Press/Send.lean`) -/

section SendSec

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Pull, high lane and pack index for retrieving old lane. -/
abbrev RequestIndex := (t.Cells × t.g.C) × (Vec t.h × Vec t.k)

private lemma small_index_Z : 2 * width (t.Index × t.Z) ≤ c.h := by
  rw [width_prod]
  have h1 := width_index_le c t
  have h2 := width_Z_le c t
  have h3 := h_eq_p_pow c
  have hp100 := p_ge_100 c
  have h4 : 6 * c.p ≤ c.p ^ 10000 :=
    (show 6 * c.p ≤ c.p ^ 2 by nlinarith).trans (p_pow_le_p_pow c (by decide))
  omega

/-- Needed old lanes (sampling at low lane zero): tabulate mixer map. -/
def requests (p : t.Pat) (m : Bool) (i : t.Index) : t.RequestIndex → f.X :=
  let plan := p.plan m
  tabulate c (fun a : t.Index × t.Z => (t.mix a.1).get a.2) (fun z =>
    (i, (plan.pull z.1.1 z.1.2).2.1 + (z.2.1, 0), z.2.2)) (small_index_Z t)

private lemma width_plan_le (c : Scale) {f : Format c} (t : Turn f) :
    width (Plan t.g t.k f.D t.D f.B t.Y) ≤ c.E / c.H * c.p ^ 30000 := by
  have hp100 := p_ge_100 c
  have hB := card_B_le c f
  have hτ : t.τ ≤ c.p := t.small.trans (M_le_p c)
  have hCells : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := by
    change Nat.card (f.B × t.g.L.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.L.ty ≤ (c.E / c.H * c.p ^ 2) * c.p :=
          Nat.mul_le_mul hB (t.hosts.trans hτ)
      _ = c.E / c.H * c.p ^ 3 := by ring
  change width (Frame t.D t.Cells t.Y × (t.Cells → t.g.C.ty → t.Boxes × t.Y × t.g.S.ty) ×
    (t.Boxes → Routes t.g t.k f.D t.D)) ≤ _
  rw [width_prod, width_prod]
  have hY := (width_Y_le c t).trans (dH_le_p c)
  have hB_w : width f.B ≤ c.p ^ 20001 := by
    have h1 := f.bus_size.trans (Nat.mul_le_mul_right _ f.early)
    rw [h_eq_p_pow c] at h1
    calc width f.B ≤ c.p * (c.p ^ 10000) ^ 2 := h1
      _ = c.p ^ 20001 := by rw [← pow_mul, ← pow_succ']
  have hCells_w : width t.Cells ≤ c.p ^ 20002 := by
    change width (f.B × t.g.L.ty) ≤ _
    rw [width_prod, Circuit.width_alpha]
    have hL : Nat.clog 2 (Nat.card t.g.L.ty) ≤ c.p :=
      (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.hosts.trans hτ)
    have h1 : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
    have h2 : 2 * c.p ^ 20001 ≤ c.p ^ 20002 := mul_p_pow_le c (by omega) le_rfl
    omega
  have hBoxes_w : width t.Boxes ≤ c.p ^ 20002 := by
    change width (f.B × t.g.R.ty) ≤ _
    rw [width_prod, Circuit.width_alpha]
    have hR : Nat.clog 2 (Nat.card t.g.R.ty) ≤ c.p :=
      (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.copies.trans hτ)
    have h1 : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
    have h2 : 2 * c.p ^ 20001 ≤ c.p ^ 20002 := mul_p_pow_le c (by omega) le_rfl
    omega
  have hBoxes_c : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 3 := by
    change Nat.card (f.B × t.g.R.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.R.ty ≤ (c.E / c.H * c.p ^ 2) * c.p :=
          Nat.mul_le_mul hB (t.copies.trans hτ)
      _ = c.E / c.H * c.p ^ 3 := by ring
  have hFrame : width (Frame t.D t.Cells t.Y) ≤ c.E / c.H * c.p ^ 20010 := by
    change width (t.Cells → Port t.D → t.Cells × t.Y) ≤ _
    rw [width_fun, width_fun, width_prod]
    have hD' : Nat.card (Port t.D) ≤ 2 * c.p := by
      change Nat.card (t.D.ty × Bool) ≤ _
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      have := t.dirs.trans (M_le_p c); omega
    have h1 : width t.Cells + width t.Y ≤ c.p ^ 20003 := by
      have ha : c.p ≤ c.p ^ 20002 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20002)
      have hb : 2 * c.p ^ 20002 ≤ c.p ^ 20003 := mul_p_pow_le c (by omega) le_rfl
      omega
    calc Nat.card t.Cells * (Nat.card (Port t.D) * (width t.Cells + width t.Y))
        ≤ (c.E / c.H * c.p ^ 3) * ((2 * c.p) * c.p ^ 20003) :=
          Nat.mul_le_mul hCells (Nat.mul_le_mul hD' h1)
      _ = c.E / c.H * (2 * c.p ^ 20007) := by
          rw [show c.p ^ 20007 = c.p ^ 3 * c.p * c.p ^ 20003 by rw [← pow_succ, ← pow_add]]
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ ≤ c.E / c.H * c.p ^ 20010 := Nat.mul_le_mul_left _ (mul_p_pow_le c (by omega) (by decide))
  have hPull : width (t.Cells → t.g.C.ty → t.Boxes × t.Y × t.g.S.ty) ≤ c.E / c.H * c.p ^ 20010 := by
    rw [width_fun, width_fun, width_prod t.Boxes, width_prod t.Y, Circuit.width_alpha]
    have hS : Nat.clog 2 (Nat.card t.g.S.ty) ≤ c.p :=
      (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.sites.trans hτ)
    have h1 : width t.Boxes + (width t.Y + Nat.clog 2 (Nat.card t.g.S.ty)) ≤ c.p ^ 20003 := by
      have ha : c.p ≤ c.p ^ 20002 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20002)
      have hb : 3 * c.p ^ 20002 ≤ c.p ^ 20003 := mul_p_pow_le c (by omega) le_rfl
      omega
    calc Nat.card t.Cells * (Nat.card t.g.C.ty * (width t.Boxes + (width t.Y + Nat.clog 2 (Nat.card t.g.S.ty))))
        ≤ (c.E / c.H * c.p ^ 3) * (c.p * c.p ^ 20003) :=
          Nat.mul_le_mul hCells (Nat.mul_le_mul (t.seats.trans hτ) h1)
      _ = c.E / c.H * c.p ^ 20007 := by
          rw [show c.p ^ 20007 = c.p ^ 3 * (c.p * c.p ^ 20003) by rw [← pow_succ', ← pow_add]]
          simp only [mul_assoc]
      _ ≤ c.E / c.H * c.p ^ 20010 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hRoutes : width (t.Boxes → Routes t.g t.k f.D t.D) ≤ c.E / c.H * c.p ^ 20010 := by
    rw [width_fun]
    have hTr : width (Trace t.g t.D) ≤ c.p ^ 2 := by
      change width (Option t.D.ty × t.g.T.ty) ≤ _
      rw [width_prod, width_option, Circuit.width_alpha, Circuit.width_alpha]
      have hD : Nat.clog 2 (Nat.card t.D.ty) ≤ c.p :=
        (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.dirs.trans (M_le_p c))
      have hT : Nat.clog 2 (Nat.card t.g.T.ty) ≤ c.p :=
        (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.labels.trans hτ)
      nlinarith
    have hRw : width (Routes t.g t.k f.D t.D) ≤ c.p ^ 6 := by
      change width ((Vec t.k → Port f.D → Trace t.g t.D) × (t.g.A.ty → Trace t.g t.D)) ≤ _
      rw [width_prod, width_fun, width_fun, width_fun, card_vector]
      have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
        change Nat.card (f.D.ty × Bool) ≤ _
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
        have := f.dirs.trans (M_le_p c); omega
      have h1 : 2 ^ t.k * (Nat.card (Port f.D) * width (Trace t.g t.D)) ≤ 2 * c.p ^ 4 := by
        calc 2 ^ t.k * (Nat.card (Port f.D) * width (Trace t.g t.D))
            ≤ c.p * ((2 * c.p) * c.p ^ 2) := Nat.mul_le_mul (t.pack.trans hτ) (Nat.mul_le_mul hD hTr)
          _ = 2 * c.p ^ 4 := by ring
      have h2 : Nat.card t.g.A.ty * width (Trace t.g t.D) ≤ c.p ^ 3 := by
        calc Nat.card t.g.A.ty * width (Trace t.g t.D) ≤ c.p * c.p ^ 2 :=
              Nat.mul_le_mul (t.edges.trans hτ) hTr
          _ = c.p ^ 3 := by ring
      have hp34 : c.p ^ 3 ≤ c.p ^ 4 := p_pow_le_p_pow c (by decide)
      have h3 : 3 * c.p ^ 4 ≤ c.p ^ 6 := mul_p_pow_le c (by omega) (by decide)
      omega
    calc Nat.card t.Boxes * width (Routes t.g t.k f.D t.D)
        ≤ (c.E / c.H * c.p ^ 3) * c.p ^ 6 := Nat.mul_le_mul hBoxes_c hRw
      _ = c.E / c.H * c.p ^ 9 := by rw [mul_assoc, ← pow_add]
      _ ≤ c.E / c.H * c.p ^ 20010 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have h3 : 3 * (c.E / c.H * c.p ^ 20010) ≤ c.E / c.H * c.p ^ 30000 := by
    calc 3 * (c.E / c.H * c.p ^ 20010) = c.E / c.H * (3 * c.p ^ 20010) := mul_left_comm ..
      _ ≤ c.E / c.H * c.p ^ 30000 := Nat.mul_le_mul_left _ (mul_p_pow_le c (by omega) (by decide))
  omega

private lemma width_layout_le (c : Scale) {f : Format c} (t : Turn f) :
    width (Layout t.g t.k f.D) ≤ c.p ^ 6 := by
  have hp100 := p_ge_100 c
  have hτ : t.τ ≤ c.p := t.small.trans (M_le_p c)
  change width ((Vec t.k → Bool) × (Vec t.k → t.g.S.ty) × (Vec t.k → Port f.D → t.g.S.ty)) ≤ _
  rw [width_prod, width_prod, width_fun, width_fun, width_fun, width_fun,
    width_bool, Circuit.width_alpha, card_vector]
  have hS : Nat.clog 2 (Nat.card t.g.S.ty) ≤ c.p :=
    (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.sites.trans hτ)
  have hD : Nat.card (Port f.D) ≤ 2 * c.p := by
    change Nat.card (f.D.ty × Bool) ≤ _
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have := f.dirs.trans (M_le_p c); omega
  have h2k : 2 ^ t.k ≤ c.p := t.pack.trans hτ
  have h1 : 2 ^ t.k * 1 ≤ c.p ^ 3 := by
    have : c.p ≤ c.p ^ 3 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 3)
    omega
  have h2 : 2 ^ t.k * Nat.clog 2 (Nat.card t.g.S.ty) ≤ c.p ^ 3 := by
    calc _ ≤ c.p * c.p := Nat.mul_le_mul h2k hS
      _ = c.p ^ 2 := by ring
      _ ≤ c.p ^ 3 := p_pow_le_p_pow c (by decide)
  have h3 : 2 ^ t.k * (Nat.card (Port f.D) * Nat.clog 2 (Nat.card t.g.S.ty)) ≤ 2 * c.p ^ 3 := by
    calc _ ≤ c.p * ((2 * c.p) * c.p) := Nat.mul_le_mul h2k (Nat.mul_le_mul hD hS)
      _ = 2 * c.p ^ 3 := by ring
  have h4 : 4 * c.p ^ 3 ≤ c.p ^ 6 := mul_p_pow_le c (by omega) (by decide)
  omega

private lemma width_row_lines_le (c : Scale) (f : Format c) :
    width (Vec f.n → f.J → Line c.Outer (lo c)) ≤ c.p ^ 20000 := by
  have hp100 := p_ge_100 c
  rw [width_fun, width_fun, card_vector]
  have h2n : 2 ^ f.n ≤ c.p ^ 20 := by
    have h1 : f.n ≤ 20 * c.dp := f.high
    rw [c.p_eq, ← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by decide) h1
  have hJ : Nat.card f.J.ty ≤ c.p := f.slots.trans f.early
  have hLine : width (Line c.Outer (lo c)) ≤ c.p ^ 10002 := by
    change width (Option (c.Outer × Vec (lo c))) ≤ _
    rw [width_option, width_prod, Circuit.width_vec]
    have hO := width_outer_le c
    have hlo : lo c ≤ c.p := (by unfold lo; omega : lo c ≤ c.dH).trans (dH_le_p c)
    rw [h_eq_p_pow c] at hO
    have hp1 : c.p ≤ c.p ^ 10000 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000)
    have h6 : 6 * c.p ^ 10000 ≤ c.p ^ 10002 := mul_p_pow_le c (by omega) (by decide)
    omega
  calc 2 ^ f.n * (Nat.card f.J.ty * width (Line c.Outer (lo c)))
      ≤ c.p ^ 20 * (c.p * c.p ^ 10002) := Nat.mul_le_mul h2n (Nat.mul_le_mul hJ hLine)
    _ = c.p ^ 10023 := by rw [← pow_succ', ← pow_add]
    _ ≤ c.p ^ 20000 := p_pow_le_p_pow c (by decide)

lemma requests_gates :
    Gates (fun a : t.Pat × Bool × t.Index => t.requests a.1 a.2.1 a.2.2)
      (toll c (shield 200000)) := by
  let S := t.Pat × Bool × t.Index
  let D0 := Deck.own S
  have hplan : Cost D0 (fun a : S => a.1.plan a.2.1) (4 * width (Plan t.g t.k f.D t.D f.B t.Y)) := by
    have hm : Cost D0 (fun a : S => a.2.1 = true) 0 :=
      CostAux.map (CostAux.fst (CostAux.snd (CostAux.own S))) GatesAux.true_eq
    have hpat := Circuit.cost_equiv_toFun (Circuit.patternEquiv t.g t.k f.D t.D f.B t.Y)
      (CostAux.fst (CostAux.own S))
    have ht : Cost D0 (fun a : S => a.1.plan true) 0 :=
      CostAux.eval (CostAux.snd (CostAux.snd hpat)) true
    have hf : Cost D0 (fun a : S => a.1.plan false) 0 :=
      CostAux.eval (CostAux.snd (CostAux.snd hpat)) false
    exact CostAux.le (CostAux.congr (CostAux.itePin hm ht hf) (fun a => by cases a.2.1 <;> rfl))
      (by omega)
  let fPlan : S → Plan t.g t.k f.D t.D f.B t.Y := fun a => a.1.plan a.2.1
  let D1 := deckAdd D0 fPlan
  have hpi : Cost D1 (fun (a : S) (z : t.RequestIndex) =>
      (a.2.2, ((fPlan a).pull z.1.1 z.1.2).2.1 + (z.2.1, (0 : Vec (lo c))), z.2.2))
      (∑ _z : t.RequestIndex, 65536 * (t.h + lo c)) :=
    CostAux.pi (D := D1) fun z => by
      have hi : Cost D1 (fun a : S => a.2.2) 0 :=
        CostAux.snd (CostAux.snd (CostAux.weaken (CostAux.own S) fPlan))
      have hpl := Circuit.cost_equiv_toFun (Circuit.planEquiv t.g t.k f.D t.D f.B t.Y)
        (CostAux.last D0 fPlan)
      have hy : Cost D1 (fun a : S => ((fPlan a).pull z.1.1 z.1.2).2.1) 0 :=
        CostAux.fst (CostAux.snd (CostAux.eval (CostAux.eval
          (CostAux.fst (CostAux.snd hpl)) z.1.1) z.1.2))
      have hadd := CostAux.map (CostAux.pair hy (CostAux.const D1 (z.2.1, (0 : Vec (lo c)))))
        (Circuit.add_lane (n := t.h) (l := lo c))
      exact CostAux.le (CostAux.pair hi (CostAux.pair hadd (CostAux.const D1 z.2.2))) (by omega)
  have harg := CostAux.bind hplan hpi
  have htab := CostAux.map harg (Circuit.tabulate_gates c
    (fun a : t.Index × t.Z => (t.mix a.1).get a.2) (small_index_Z t))
  refine CostAux.le htab ?_
  have hp100 := p_ge_100 c
  have hB := card_B_le c f
  have hτ : t.τ ≤ c.p := t.small.trans (M_le_p c)
  have hCells : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := by
    change Nat.card (f.B × t.g.L.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.L.ty ≤ (c.E / c.H * c.p ^ 2) * c.p :=
          Nat.mul_le_mul hB (t.hosts.trans hτ)
      _ = c.E / c.H * c.p ^ 3 := by ring
  have hReqCard : Nat.card t.RequestIndex ≤ c.E / c.H * c.p ^ 25 := by
    change Nat.card ((t.Cells × t.g.C.ty) × (Vec t.h × Vec t.k)) ≤ _
    rw [Nat.card_prod (α := t.Cells × t.g.C.ty), Nat.card_prod (α := t.Cells),
      Nat.card_prod (α := Vec t.h), card_vector, card_vector]
    have h2h : 2 ^ t.h ≤ c.p ^ 20 := by
      have h1 : t.h ≤ 20 * c.dp := t.high.trans f.high
      rw [c.p_eq, ← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by decide) h1
    calc Nat.card t.Cells * Nat.card t.g.C.ty * (2 ^ t.h * 2 ^ t.k)
        ≤ (c.E / c.H * c.p ^ 3) * c.p * (c.p ^ 20 * c.p) :=
          Nat.mul_le_mul (Nat.mul_le_mul hCells (t.seats.trans hτ))
            (Nat.mul_le_mul h2h (t.pack.trans hτ))
      _ = c.E / c.H * c.p ^ 25 := by ring
  have hSortCard : 2 ^ (c.h / 2) + Nat.card t.RequestIndex ≤ c.E / c.H * c.p ^ 26 := by
    have h1 := two_pow_half_h_le_E_div_H c
    have hp25 : 1 ≤ c.p ^ 25 := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
    have h2 : 2 * c.p ^ 25 ≤ c.p ^ 26 := mul_p_pow_le c (by omega) le_rfl
    calc 2 ^ (c.h / 2) + Nat.card t.RequestIndex
        ≤ c.E / c.H + c.E / c.H * c.p ^ 25 := Nat.add_le_add h1 hReqCard
      _ ≤ c.E / c.H * (2 * c.p ^ 25) := by nlinarith
      _ ≤ c.E / c.H * c.p ^ 26 := Nat.mul_le_mul_left _ h2
  have hSortW : c.h + width f.X ≤ c.p ^ 40000 := by
    have h1 := h_eq_p_pow c
    have h2 := (width_X_le c f).trans (dH_le_p c)
    have h3 : c.p ≤ c.p ^ 10000 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000)
    have h4 : 2 * c.p ^ 10000 ≤ c.p ^ 40000 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hSort : 2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card t.RequestIndex) (c.h + width f.X) ≤
      toll c 190000 :=
    sortCost_toll_bound c hSortCard hSortW (by decide) (by decide)
  have hP1 : 4 * width (Plan t.g t.k f.D t.D f.B t.Y) ≤ toll c 190000 := by
    rw [toll_eq_p_pow]
    calc 4 * width (Plan t.g t.k f.D t.D f.B t.Y)
        ≤ 4 * (c.E / c.H * c.p ^ 30000) := Nat.mul_le_mul_left _ (width_plan_le c t)
      _ = c.E / c.H * (4 * c.p ^ 30000) := mul_left_comm ..
      _ ≤ c.E / c.H * c.p ^ 190000 := Nat.mul_le_mul_left _ (mul_p_pow_le c (by omega) (by decide))
  have hP2 : (∑ _z : t.RequestIndex, 65536 * (t.h + lo c)) ≤ toll c 190000 := by
    rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, toll_eq_p_pow]
    have hhl : 65536 * (t.h + lo c) ≤ c.p ^ 3 := by
      have h1 : t.h + lo c ≤ c.p :=
        (by have := t.high.trans f.high; have := hi_add_lo_add_block c; omega : t.h + lo c ≤ c.dH).trans (dH_le_p c)
      have h65 : 65536 ≤ c.p := by
        have := ScaleAux.dp_ge c; have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
        have hp : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
        omega
      calc 65536 * (t.h + lo c) ≤ c.p * c.p := Nat.mul_le_mul h65 h1
        _ = c.p ^ 2 := by ring
        _ ≤ c.p ^ 3 := p_pow_le_p_pow c (by decide)
    calc Nat.card t.RequestIndex * (65536 * (t.h + lo c))
        ≤ (c.E / c.H * c.p ^ 25) * c.p ^ 3 := Nat.mul_le_mul hReqCard hhl
      _ = c.E / c.H * c.p ^ 28 := by rw [mul_assoc, ← pow_add]
      _ ≤ c.E / c.H * c.p ^ 190000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have h3t : 3 * toll c 190000 ≤ toll c (shield 200000) := by
    rw [shield_eq]; exact mul_toll_le c (by omega) (by decide)
  dsimp only [Format.X] at hSort
  omega

/-- Public data gathered at pulls. -/
abbrev Parcel :=
  (t.Cells × t.g.C) →
    (Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D

/-- Gather old base lines and layout for each pull. -/
def parcel (s : f.Lines) (p : t.Pat) (m : Bool) : t.Parcel :=
  let plan := p.plan m
  batch (fun b : t.Boxes => (s b.1, p.layout b))
    (fun z => (plan.pull z.1 z.2).1)

lemma parcel_gates :
    Gates (fun a : f.Lines × t.Pat × Bool => t.parcel a.1 a.2.1 a.2.2)
      (toll c (shield 200000)) := by
  let S := f.Lines × t.Pat × Bool
  let D0 := Deck.own S
  have hplan : Cost D0 (fun a : S => a.2.1.plan a.2.2) (4 * width (Plan t.g t.k f.D t.D f.B t.Y)) := by
    have hm : Cost D0 (fun a : S => a.2.2 = true) 0 :=
      CostAux.map (CostAux.snd (CostAux.snd (CostAux.own S))) GatesAux.true_eq
    have hpat := Circuit.cost_equiv_toFun (Circuit.patternEquiv t.g t.k f.D t.D f.B t.Y)
      (CostAux.fst (CostAux.snd (CostAux.own S)))
    have ht : Cost D0 (fun a : S => a.2.1.plan true) 0 :=
      CostAux.eval (CostAux.snd (CostAux.snd hpat)) true
    have hf : Cost D0 (fun a : S => a.2.1.plan false) 0 :=
      CostAux.eval (CostAux.snd (CostAux.snd hpat)) false
    exact CostAux.le (CostAux.congr (CostAux.itePin hm ht hf) (fun a => by cases a.2.2 <;> rfl))
      (by omega)
  let fPlan : S → Plan t.g t.k f.D t.D f.B t.Y := fun a => a.2.1.plan a.2.2
  let D1 := deckAdd D0 fPlan
  have hdata : Cost D1 (fun (a : S) (b : t.Boxes) => (a.1 b.1, a.2.1.layout b)) 0 := by
    have hpi := CostAux.pi' (D := D1)
      (fun (a : S) (b : t.Boxes) => (a.1 b.1, a.2.1.layout b)) (fun _ => 0) fun b => by
        have h1 : Cost D1 (fun a : S => a.1 b.1) 0 :=
          CostAux.eval (CostAux.fst (CostAux.weaken (CostAux.own S) fPlan)) b.1
        have hpat1 := Circuit.cost_equiv_toFun (Circuit.patternEquiv t.g t.k f.D t.D f.B t.Y)
          (CostAux.fst (CostAux.snd (CostAux.weaken (CostAux.own S) fPlan)))
        have h2 : Cost D1 (fun a : S => a.2.1.layout b) 0 :=
          CostAux.eval (CostAux.fst hpat1) b
        exact CostAux.pair h1 h2
    rwa [tally_zero] at hpi
  have haddr : Cost D1 (fun (a : S) (z : t.Cells × t.g.C) => ((fPlan a).pull z.1 z.2).1) 0 := by
    have hpl := Circuit.cost_equiv_toFun (Circuit.planEquiv t.g t.k f.D t.D f.B t.Y)
      (CostAux.last D0 fPlan)
    have hpi := CostAux.pi' (D := D1)
      (fun (a : S) (z : t.Cells × t.g.C) => ((fPlan a).pull z.1 z.2).1) (fun _ => 0) fun z =>
        CostAux.fst (CostAux.eval (CostAux.eval (CostAux.fst (CostAux.snd hpl)) z.1) z.2)
    rwa [tally_zero] at hpi
  have hbatch := CostAux.map (CostAux.pair hdata haddr)
    (GatesAux.batch_wire (ι := t.Boxes) (κ := t.Cells × t.g.C)
      (α := (Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D))
  refine CostAux.le (CostAux.bind hplan hbatch) ?_
  rw [zero_add]
  have hp100 := p_ge_100 c
  have hB := card_B_le c f
  have hτ : t.τ ≤ c.p := t.small.trans (M_le_p c)
  have hBoxes : Nat.card t.Boxes ≤ c.E / c.H * c.p ^ 3 := by
    change Nat.card (f.B × t.g.R.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.R.ty ≤ (c.E / c.H * c.p ^ 2) * c.p :=
          Nat.mul_le_mul hB (t.copies.trans hτ)
      _ = c.E / c.H * c.p ^ 3 := by ring
  have hCellsC : Nat.card (t.Cells × t.g.C) ≤ c.E / c.H * c.p ^ 4 := by
    change Nat.card ((f.B × t.g.L.ty) × t.g.C.ty) ≤ _
    rw [Nat.card_prod, Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.L.ty * Nat.card t.g.C.ty
        ≤ (c.E / c.H * c.p ^ 2) * c.p * c.p :=
          Nat.mul_le_mul (Nat.mul_le_mul hB (t.hosts.trans hτ)) (t.seats.trans hτ)
      _ = c.E / c.H * c.p ^ 4 := by ring
  have hCard : Nat.card t.Boxes + Nat.card (t.Cells × t.g.C) ≤ c.E / c.H * c.p ^ 5 := by
    have h1 : c.p ^ 3 ≤ c.p ^ 4 := p_pow_le_p_pow c (by decide)
    have h2 : 2 * c.p ^ 4 ≤ c.p ^ 5 := mul_p_pow_le c (by omega) le_rfl
    calc Nat.card t.Boxes + Nat.card (t.Cells × t.g.C)
        ≤ c.E / c.H * c.p ^ 4 + c.E / c.H * c.p ^ 4 :=
          Nat.add_le_add (hBoxes.trans (Nat.mul_le_mul_left _ h1)) hCellsC
      _ = c.E / c.H * (2 * c.p ^ 4) := by ring
      _ ≤ c.E / c.H * c.p ^ 5 := Nat.mul_le_mul_left _ h2
  have hW : width t.Boxes + width ((Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D) ≤
      c.p ^ 40000 := by
    rw [width_prod (Vec f.n → f.J → Line c.Outer (lo c))]
    have hB_w : width f.B ≤ c.p ^ 20001 := by
      have h1 := f.bus_size.trans (Nat.mul_le_mul_right _ f.early)
      rw [h_eq_p_pow c] at h1
      calc width f.B ≤ c.p * (c.p ^ 10000) ^ 2 := h1
        _ = c.p ^ 20001 := by rw [← pow_mul, ← pow_succ']
    have hBox_w : width t.Boxes ≤ c.p ^ 20002 := by
      change width (f.B × t.g.R.ty) ≤ _
      rw [width_prod, Circuit.width_alpha]
      have hR : Nat.clog 2 (Nat.card t.g.R.ty) ≤ c.p :=
        (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.copies.trans hτ)
      have h1 : c.p ≤ c.p ^ 20001 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 20001)
      have h2 : 2 * c.p ^ 20001 ≤ c.p ^ 20002 := mul_p_pow_le c (by omega) le_rfl
      omega
    have hRL := width_row_lines_le c f
    have hLay := width_layout_le c t
    have ha : c.p ^ 20000 ≤ c.p ^ 20002 := p_pow_le_p_pow c (by decide)
    have hb : c.p ^ 6 ≤ c.p ^ 20002 := p_pow_le_p_pow c (by decide)
    have hc : 3 * c.p ^ 20002 ≤ c.p ^ 40000 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hSort : 2 ^ shield 80 * sortCost (Nat.card t.Boxes + Nat.card (t.Cells × t.g.C))
      (width t.Boxes + width ((Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D)) ≤
      toll c 190000 := by
    have h80 : 2 ^ shield 80 ≤ 2 ^ shield 1000 :=
      Nat.pow_le_pow_right (by decide) (by rw [shield_eq, shield_eq]; decide)
    exact (Nat.mul_le_mul_right _ h80).trans
      (sortCost_toll_bound c hCard hW (by decide) (by decide))
  have hP1 : 4 * width (Plan t.g t.k f.D t.D f.B t.Y) ≤ toll c 190000 := by
    rw [toll_eq_p_pow]
    calc 4 * width (Plan t.g t.k f.D t.D f.B t.Y)
        ≤ 4 * (c.E / c.H * c.p ^ 30000) := Nat.mul_le_mul_left _ (width_plan_le c t)
      _ = c.E / c.H * (4 * c.p ^ 30000) := mul_left_comm ..
      _ ≤ c.E / c.H * c.p ^ 190000 := Nat.mul_le_mul_left _ (mul_p_pow_le c (by omega) (by decide))
  have h2t : 2 * toll c 190000 ≤ toll c (shield 200000) := by
    rw [shield_eq]; exact mul_toll_le c (by omega) (by decide)
  omega

/-- New line routing type. -/
abbrev NewLines := Lines c.Outer t.Cells t.Slots t.h (lo c)

/-- Suffices for forwarding lines. -/
def send (s : f.Lines) (p : t.Pat) (m : Bool) (i : t.Index) : t.NewLines :=
  let request := t.requests p m i
  let found := t.parcel s p m
  let plan := p.plan m
  fun b x a =>
    let d := found (b, a.1)
    if d.2.active a.2.1 ∧ d.2.body a.2.1 = (plan.pull b a.1).2.2 then
      let z := request ((b, a.1), x, a.2.1)
      let line := d.1 z.1 a.2.2
      line.map fun v => (v.1, v.2 + z.2)
    else none

lemma send_eq (s p m i) : t.send s p m i = p.nextLines m (t.mix i) s := rfl

private lemma option_map_shift (c : Scale) :
    Gates (fun p : Line c.Outer (lo c) × Vec (lo c) => p.1.map fun v => (v.1, v.2 + p.2))
      (4 * width (c.Outer × Vec (lo c)) + 8192 * lo c + 4 * width (Line c.Outer (lo c))) := by
  let S := Line c.Outer (lo c) × Vec (lo c)
  let D0 := Deck.own S
  let defVal : c.Outer × Vec (lo c) :=
    ((⟨0, ScaleAux.pageCount_pos c⟩, ⟨0, ScaleAux.extFill_pos c⟩), 0)
  have hL : Cost D0 (fun p : S => p.1) 0 := CostAux.fst (CostAux.own S)
  have hS : Cost D0 (fun p : S => p.2) 0 := CostAux.snd (CostAux.own S)
  have hIsSome : Cost D0 (fun p : S => p.1.isSome = true) 0 :=
    CostAux.le (CostAux.map (CostAux.map hL GatesAux.isSome) GatesAux.true_eq) (by omega)
  have hVal : Cost D0 (fun p : S => p.1.getD defVal) (4 * width (c.Outer × Vec (lo c))) :=
    CostAux.le (CostAux.map (CostAux.pair hL (CostAux.const D0 defVal)) GatesAux.getD) (by omega)
  let fVal : S → c.Outer × Vec (lo c) := fun p => p.1.getD defVal
  let D1 := deckAdd D0 fVal
  have hShift : Cost D1 (fun p : S => some ((fVal p).1, (fVal p).2 + p.2)) (8192 * lo c) := by
    have hV1 : Cost D1 (fun p : S => (fVal p).1) 0 := CostAux.fst (CostAux.last D0 fVal)
    have hV2 : Cost D1 (fun p : S => (fVal p).2) 0 := CostAux.snd (CostAux.last D0 fVal)
    have hS1 : Cost D1 (fun p : S => p.2) 0 := CostAux.weaken hS fVal
    have hAdd := CostAux.map (CostAux.pair hV2 hS1) (Circuit.add_vec (n := lo c))
    exact CostAux.le (CostAux.map (CostAux.pair hV1 hAdd) GatesAux.someOpt) (by omega)
  have hBody : Cost D0 (fun p : S => some ((p.1.getD defVal).1, (p.1.getD defVal).2 + p.2))
      (4 * width (c.Outer × Vec (lo c)) + 8192 * lo c) :=
    CostAux.bind hVal hShift
  have hIte := CostAux.itePin hIsSome hBody (CostAux.const D0 none)
  have hEq : ∀ p : S,
      (if p.1.isSome = true then some ((p.1.getD defVal).1, (p.1.getD defVal).2 + p.2) else none) =
        p.1.map fun v => (v.1, v.2 + p.2) := by
    rintro ⟨_ | v, s⟩ <;> rfl
  exact CostAux.le (CostAux.congr hIte hEq) (by dsimp only [Line]; omega)

lemma send_gates :
    Gates (fun a : f.Lines × t.Pat × Bool × t.Index => t.send a.1 a.2.1 a.2.2.1 a.2.2.2)
      (toll c (shield 210000)) := by
  let S := f.Lines × t.Pat × Bool × t.Index
  let D0 := Deck.own S
  have hreq : Cost D0 (fun a : S => t.requests a.2.1 a.2.2.1 a.2.2.2) (toll c (shield 200000)) :=
    CostAux.le (CostAux.map (CostAux.snd (CostAux.own S)) t.requests_gates) (by omega)
  let fReq : S → t.RequestIndex → f.X := fun a => t.requests a.2.1 a.2.2.1 a.2.2.2
  let D1 := deckAdd D0 fReq
  have hpar : Cost D1 (fun a : S => t.parcel a.1 a.2.1 a.2.2.1) (toll c (shield 200000)) := by
    have hp : Cost D1 (fun a : S => (a.1, a.2.1, a.2.2.1)) 0 :=
      CostAux.pair (CostAux.fst (CostAux.weaken (CostAux.own S) fReq))
        (CostAux.pair (CostAux.fst (CostAux.snd (CostAux.weaken (CostAux.own S) fReq)))
          (CostAux.fst (CostAux.snd (CostAux.snd (CostAux.weaken (CostAux.own S) fReq)))))
    exact CostAux.le (CostAux.map hp t.parcel_gates) (by omega)
  let fPar : S → t.Parcel := fun a => t.parcel a.1 a.2.1 a.2.2.1
  let D2 := deckAdd D1 fPar
  have hplan : Cost D2 (fun a : S => a.2.1.plan a.2.2.1) (4 * width (Plan t.g t.k f.D t.D f.B t.Y)) := by
    have hS2 : Cost D2 (fun a : S => a) 0 := CostAux.weaken (CostAux.weaken (CostAux.own S) fReq) fPar
    have hm : Cost D2 (fun a : S => a.2.2.1 = true) 0 :=
      CostAux.map (CostAux.fst (CostAux.snd (CostAux.snd hS2))) GatesAux.true_eq
    have hpat := Circuit.cost_equiv_toFun (Circuit.patternEquiv t.g t.k f.D t.D f.B t.Y)
      (CostAux.fst (CostAux.snd hS2))
    have ht : Cost D2 (fun a : S => a.2.1.plan true) 0 :=
      CostAux.eval (CostAux.snd (CostAux.snd hpat)) true
    have hf : Cost D2 (fun a : S => a.2.1.plan false) 0 :=
      CostAux.eval (CostAux.snd (CostAux.snd hpat)) false
    exact CostAux.le (CostAux.congr (CostAux.itePin hm ht hf) (fun a => by cases a.2.2.1 <;> rfl))
      (by omega)
  let fPlan : S → Plan t.g t.k f.D t.D f.B t.Y := fun a => a.2.1.plan a.2.2.1
  let D3 := deckAdd D2 fPlan
  let cellK : ℕ := 2 * width t.g.S.ty + 1 +
    (64 * (1 + 2 ^ f.n) * (width (Line c.Outer (lo c)) + width (Vec f.n))) +
    8192 * lo c + 12 * width (Line c.Outer (lo c)) + 16
  have hcell : ∀ (b : t.Cells) (x : Vec t.h) (a : t.Slots),
      Cost D3 (fun s : S => t.send s.1 s.2.1 s.2.2.1 s.2.2.2 b x a) cellK := by
    intro b x a
    have hD : Cost D3 (fun s : S => fPar s (b, a.1)) 0 :=
      CostAux.eval (CostAux.weaken (CostAux.last D1 fPar) fPlan) (b, a.1)
    have hZ : Cost D3 (fun s : S => fReq s ((b, a.1), x, a.2.1)) 0 :=
      CostAux.eval (CostAux.weaken (CostAux.weaken (CostAux.last D0 fReq) fPar) fPlan)
        ((b, a.1), x, a.2.1)
    have hpl := Circuit.cost_equiv_toFun (Circuit.planEquiv t.g t.k f.D t.D f.B t.Y)
      (CostAux.last D2 fPlan)
    have hPullS : Cost D3 (fun s : S => ((fPlan s).pull b a.1).2.2) 0 :=
      CostAux.snd (CostAux.snd (CostAux.eval (CostAux.eval
        (CostAux.fst (CostAux.snd hpl)) b) a.1))
    have hLay := Circuit.cost_equiv_toFun (Circuit.layoutEquiv t.g t.k f.D) (CostAux.snd hD)
    have hAct : Cost D3 (fun s : S => (fPar s (b, a.1)).2.active a.2.1 = true) 0 :=
      CostAux.map (CostAux.eval (CostAux.fst hLay) a.2.1) GatesAux.true_eq
    have hBody : Cost D3 (fun s : S => (fPar s (b, a.1)).2.body a.2.1) 0 :=
      CostAux.eval (CostAux.fst (CostAux.snd hLay)) a.2.1
    have hEq : Cost D3 (fun s : S => (fPar s (b, a.1)).2.body a.2.1 = ((fPlan s).pull b a.1).2.2)
        (2 * width t.g.S.ty) :=
      CostAux.le (CostAux.map (CostAux.pair hBody hPullS) (GatesAux.eq_pin (α := t.g.S.ty))) (by omega)
    have hCond : Cost D3 (fun s : S =>
        (fPar s (b, a.1)).2.active a.2.1 = true ∧ (fPar s (b, a.1)).2.body a.2.1 = ((fPlan s).pull b a.1).2.2)
        (2 * width t.g.S.ty + 1) :=
      CostAux.le (CostAux.map (CostAux.pair hAct hEq) GatesAux.andProp) (by omega)
    have hTable : Cost D3 (fun (s : S) (v : Vec f.n) => (fPar s (b, a.1)).1 v a.2.2) 0 := by
      have hpi := CostAux.pi' (D := D3) (fun (s : S) (v : Vec f.n) => (fPar s (b, a.1)).1 v a.2.2)
        (fun _ => 0) fun v => CostAux.eval (CostAux.eval (CostAux.fst hD) v) a.2.2
      rwa [tally_zero] at hpi
    have hZ1 : Cost D3 (fun s : S => (fReq s ((b, a.1), x, a.2.1)).1) 0 := CostAux.fst hZ
    have hZ2 : Cost D3 (fun s : S => (fReq s ((b, a.1), x, a.2.1)).2) 0 := CostAux.snd hZ
    have hLine : Cost D3 (fun s : S => (fPar s (b, a.1)).1 (fReq s ((b, a.1), x, a.2.1)).1 a.2.2)
        (64 * (1 + 2 ^ f.n) * (width (Line c.Outer (lo c)) + width (Vec f.n))) := by
      have hr := CostAux.read hTable hZ1
      rw [card_vector] at hr
      exact CostAux.le hr (by omega)
    have hMap := CostAux.map (CostAux.pair hLine hZ2) (option_map_shift c)
    have hRes := CostAux.itePin hCond hMap (CostAux.const D3 none)
    refine CostAux.le (CostAux.congr hRes (fun _ => rfl)) ?_
    have hwo : width (c.Outer × Vec (lo c)) ≤ width (Line c.Outer (lo c)) := by
      change width (c.Outer × Vec (lo c)) ≤ width (Option (c.Outer × Vec (lo c)))
      rw [width_option]; omega
    dsimp only [cellK, Line] at hwo ⊢; omega
  have hpi : Cost D3 (fun s : S => t.send s.1 s.2.1 s.2.2.1 s.2.2.2)
      (∑ _b : t.Cells, ∑ _x : Vec t.h, ∑ _a : t.Slots, cellK) :=
    CostAux.pi (D := D3) fun b =>
      CostAux.pi (D := D3) fun x =>
        CostAux.pi (D := D3) fun a => hcell b x a
  have htot := CostAux.bind hreq (CostAux.bind hpar (CostAux.bind hplan hpi))
  refine CostAux.le htot ?_
  have hp100 := p_ge_100 c
  have hB := card_B_le c f
  have hτ : t.τ ≤ c.p := t.small.trans (M_le_p c)
  have hCells : Nat.card t.Cells ≤ c.E / c.H * c.p ^ 3 := by
    change Nat.card (f.B × t.g.L.ty) ≤ _
    rw [Nat.card_prod]
    calc Nat.card f.B * Nat.card t.g.L.ty ≤ (c.E / c.H * c.p ^ 2) * c.p :=
          Nat.mul_le_mul hB (t.hosts.trans hτ)
      _ = c.E / c.H * c.p ^ 3 := by ring
  have h2h : 2 ^ t.h ≤ c.p ^ 20 := by
    have h1 : t.h ≤ 20 * c.dp := t.high.trans f.high
    rw [c.p_eq, ← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by decide) h1
  have hSlots : Nat.card t.Slots ≤ c.p ^ 3 := by
    change Nat.card (t.g.C.ty × Vec t.k × f.J.ty) ≤ _
    rw [Nat.card_prod, Nat.card_prod, card_vector]
    calc Nat.card t.g.C.ty * (2 ^ t.k * Nat.card f.J.ty)
        ≤ c.p * (c.p * c.p) := Nat.mul_le_mul (t.seats.trans hτ)
          (Nat.mul_le_mul (t.pack.trans hτ) (f.slots.trans f.early))
      _ = c.p ^ 3 := by ring
  have hcellK : cellK ≤ c.p ^ 20000 := by
    dsimp only [cellK]
    have hS : width t.g.S.ty ≤ c.p := by
      rw [Circuit.width_alpha]
      exact (ScaleAux.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (t.sites.trans hτ)
    have h2n : 2 ^ f.n ≤ c.p ^ 20 := by
      have h1 : f.n ≤ 20 * c.dp := f.high
      rw [c.p_eq, ← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by decide) h1
    have hVn : width (Vec f.n) ≤ c.p := by
      rw [Circuit.width_vec]
      have h1 : f.n ≤ 20 * c.dp := f.high
      have h2 : 20 * c.dp ≤ c.dH := by have := c.dH_eq; have := ScaleAux.dJ_ge c; omega
      exact (h1.trans h2).trans (dH_le_p c)
    have hlo : lo c ≤ c.p := (by unfold lo; omega : lo c ≤ c.dH).trans (dH_le_p c)
    have hLine : width (Line c.Outer (lo c)) ≤ c.p ^ 10002 := by
      change width (Option (c.Outer × Vec (lo c))) ≤ _
      rw [width_option, width_prod, Circuit.width_vec]
      have hO := width_outer_le c
      rw [h_eq_p_pow c] at hO
      have hp1 : c.p ≤ c.p ^ 10000 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10000)
      have h6 : 6 * c.p ^ 10000 ≤ c.p ^ 10002 := mul_p_pow_le c (by omega) (by decide)
      omega
    have hterm : 64 * (1 + 2 ^ f.n) * (width (Line c.Outer (lo c)) + width (Vec f.n)) ≤ c.p ^ 10025 := by
      have h1 : width (Line c.Outer (lo c)) + width (Vec f.n) ≤ 2 * c.p ^ 10002 := by
        have hp1 : c.p ≤ c.p ^ 10002 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10002)
        omega
      have h2 : 1 + 2 ^ f.n ≤ 2 * c.p ^ 20 := by
        have hp20 : 1 ≤ c.p ^ 20 := Nat.one_le_pow _ _ (ScaleAux.p_pos c)
        omega
      have h256 : 256 ≤ c.p := by
        have := ScaleAux.dp_ge c
        have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
        have hp : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
        omega
      calc 64 * (1 + 2 ^ f.n) * (width (Line c.Outer (lo c)) + width (Vec f.n))
          ≤ 64 * (2 * c.p ^ 20) * (2 * c.p ^ 10002) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
        _ = 256 * (c.p ^ 20 * c.p ^ 10002) := by
            have h256eq : 64 * 2 * 2 = 256 := by decide
            calc 64 * (2 * c.p ^ 20) * (2 * c.p ^ 10002)
                = (64 * 2 * 2) * (c.p ^ 20 * c.p ^ 10002) := by
                    simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = 256 * (c.p ^ 20 * c.p ^ 10002) := by rw [h256eq]
        _ = 256 * c.p ^ 10022 := by rw [← pow_add]
        _ ≤ c.p ^ 10025 := mul_p_pow_le c h256 (by decide)
    have h8192 : 8192 * lo c ≤ c.p ^ 3 := by
      have h8 : 8192 ≤ c.p := by
        have := ScaleAux.dp_ge c; have hSpos : 1 ≤ c.S := by rw [c.S_eq]; exact Nat.one_le_pow _ _ (by decide)
        have hp : c.dp ≤ c.p := by rw [c.p_eq]; exact Nat.lt_two_pow_self.le
        omega
      calc 8192 * lo c ≤ c.p * c.p := Nat.mul_le_mul h8 hlo
        _ = c.p ^ 2 := by ring
        _ ≤ c.p ^ 3 := p_pow_le_p_pow c (by decide)
    have ha : c.p ≤ c.p ^ 10025 := by simpa using p_pow_le_p_pow c (by decide : 1 ≤ 10025)
    have hb : c.p ^ 3 ≤ c.p ^ 10025 := p_pow_le_p_pow c (by decide)
    have hc : c.p ^ 10002 ≤ c.p ^ 10025 := p_pow_le_p_pow c (by decide)
    have hd : 20 * c.p ^ 10025 ≤ c.p ^ 20000 := mul_p_pow_le c (by omega) (by decide)
    omega
  have hSum : (∑ _b : t.Cells, ∑ _x : Vec t.h, ∑ _a : t.Slots, cellK) ≤ toll c (shield 200000) := by
    simp only [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, card_vector]
    rw [toll_eq_p_pow, shield_eq]
    calc Nat.card t.Cells * (2 ^ t.h * (Nat.card t.Slots * cellK))
        ≤ (c.E / c.H * c.p ^ 3) * (c.p ^ 20 * (c.p ^ 3 * c.p ^ 20000)) :=
          Nat.mul_le_mul hCells (Nat.mul_le_mul h2h (Nat.mul_le_mul hSlots hcellK))
      _ = c.E / c.H * c.p ^ 20026 := by
          rw [mul_assoc, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ c.E / c.H * c.p ^ 200000 := Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide))
  have hP1 : 4 * width (Plan t.g t.k f.D t.D f.B t.Y) ≤ toll c (shield 200000) := by
    rw [toll_eq_p_pow, shield_eq]
    calc 4 * width (Plan t.g t.k f.D t.D f.B t.Y)
        ≤ 4 * (c.E / c.H * c.p ^ 30000) := Nat.mul_le_mul_left _ (width_plan_le c t)
      _ = c.E / c.H * (4 * c.p ^ 30000) := mul_left_comm ..
      _ ≤ c.E / c.H * c.p ^ 200000 := Nat.mul_le_mul_left _ (mul_p_pow_le c (by omega) (by decide))
  have h4t : 4 * toll c (shield 200000) ≤ toll c (shield 210000) := by
    rw [shield_eq, shield_eq]; exact mul_toll_le c (by omega) (by decide)
  omega

end Turn

end SendSec

/-! ## 7. Active Stock (`Press/Stock.lean`) -/

section StockSec

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Gate code. -/
abbrev Code := Bits f.codeBits

/-- Position type. -/
abbrev Pos := f.B × f.X

/-- Private metadata by position. -/
abbrev File := f.Pos → Word c

end Format

/-- Static memory and codec. -/
structure Stock (f : Format c) where
  p : Placement c f.B
  o : Offset c f.X
  short : Word c → f.Code
  decode : f.Code → Gate f.D f.J

/-- Exponent range during iteration. -/
def radius (c : Scale) := c.E * c.H ^ 20

variable (f : Format c)

/-- Public data (not including explicit width tables). -/
structure Header where
  graph : f.Graph
  lines : f.Lines
  exponent : Signed (radius c)

def headerEquiv : Header f ≃ f.Graph × f.Lines × Signed (radius c) where
  toFun h := (h.graph, h.lines, h.exponent)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv h := by cases h; rfl
  right_inv _ := rfl

instance : Bus (Header f) := Bus.equiv (headerEquiv f)

instance : Finite (Bus.Pin (Header f)) :=
  inferInstanceAs (Finite (Bus.Pin (f.Graph × f.Lines × Signed (radius c))))

variable {f : Format c}

namespace Stock

variable (s : Stock f)

/-- Tape for the file. -/
def tape := s.p.tape s.o

/-- Decode gate via short code. -/
def gate (w : Word c) := s.decode (s.short w)

/-- Decode row (wiring public, widths from private file). -/
def row (a : Header f) (b : f.File) : f.Row :=
  ⟨a.graph, s.gate ∘ b⟩

/-- Invariant during iteration. -/
structure Valid (weight : Weight) (limit : ℕ) (a : Header f) (b : f.File) : Prop where
  thin : a.lines.Thin
  good : (s.row a b).web.Good
  small : (s.row a b).Small
  load z : (s.row a b).web.load z ≤ f.loadCap
  safe : (s.row a b).web.potential weight ≤ limit

/-- Dyadically weighted row. -/
def value (a : Header f) (b : f.File) (x : c.Exterior) : ℚ :=
  2 ^ a.exponent.val * ((s.row a b).eval (a.lines.ext (air x)) : ℚ)

/-- Header-file stage with potential target. -/
abbrev stage (weight : Weight) (limit : ℕ) : Stage c where
  Public := Header f
  Local := f.File
  view := s.tape.get
  ok := s.Valid weight limit
  value := s.value

namespace Valid

variable {s : Stock f} {weight : Weight} {limit : ℕ} {a : Header f} {b : f.File}

lemma W (h : s.Valid weight limit a b) : (s.row a b).web.W ≤ limit := by
  exact_mod_cast ((s.row a b).web.potential_ge weight).trans h.safe

/-- Large absolute exponent: can discard using magnitude bound and integrality. -/
lemma far (h : s.Valid weight limit a b) (x : c.Exterior)
    (e : aim c + limit ≤ a.exponent.val.natAbs) :
    NearV3 (aim c) (s.value a b x) 0 := by
  refine NearV3.far _ (Coeff.mono ⟨⟨_, rfl⟩, ?_⟩ h.W) e
  exact_mod_cast (s.row a b).abs_eval_le h.small _

end Valid

end Stock

/-- Any metadata with a small type can occupy one word. -/
lemma file_encode {A : Type} [Finite A] (h : Nat.clog 2 (Nat.card A) ≤ word c) :
    Nonempty (A ↪ Word c) := by
  let _ := Fintype.ofFinite A
  exact Function.Embedding.nonempty_of_card_le (by
    change Fintype.card A ≤ Fintype.card (Bits (word c))
    rw [card_bits_eq, ← Nat.card_eq_fintype_card]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h)

/-- Word allocation in this format. -/
def spacing (f : Format c) : Offset c f.X := offset (by
  change Nat.card (Vec f.n × Vec (lo c)) ≤ c.q / word c
  rw [Nat.card_prod, card_vector, card_vector, ← pow_add]
  unfold word
  rw [shield_eq, ScaleAux.q_pow2 c, c.p_eq, ← pow_mul, mul_comm c.dp 128]
  have hle : 128 * c.dp ≤ c.dH - 20 * c.dp := by
    have := c.dH_eq; have := ScaleAux.dJ_ge c; omega
  rw [Nat.pow_div hle (by decide)]
  apply Nat.pow_le_pow_right (by decide)
  have hf := f.high
  have h1 : f.n + lo c ≤ c.dH - block c := by
    have := hi_add_lo_add_block c; omega
  have hbl : 148 * c.dp ≤ block c := by
    unfold block
    rw [shield_eq]
    omega
  omega)

lemma place {B : Type} [Finite B] (n) (room : n < c.p)
    (small : Nat.card B ≤ c.E / c.H * c.p ^ 4) :
    ∃ p : Placement c B, p.start = floorAt c n := by
  refine placement _ ?_ ?_
  · unfold floorAt strip Scale.innerFill
    rw [shield_eq]
    have h1 : n * (c.T ^ 2 / c.p ^ 13) + c.T ^ 2 / c.p ^ 13 = (n + 1) * (c.T ^ 2 / c.p ^ 13) := by ring
    rw [h1]
    have hn1 : n + 1 ≤ c.p := room
    have hrp : c.r ^ 2000 * c.p ≤ c.p ^ 13 := by
      have hr : c.r ^ 2000 ≤ c.p := by
        rw [c.r_eq, c.p_eq, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have := ScaleAux.dS_ge c; have := ScaleAux.S_ge c; have := ScaleAux.dp_ge c
        have := ScaleAux.R_ge c; have := ScaleAux.R0_ge c; have := ScaleAux.M_ge c; omega
      calc c.r ^ 2000 * c.p ≤ c.p * c.p := Nat.mul_le_mul_right _ hr
        _ = c.p ^ 2 := by ring
        _ ≤ c.p ^ 13 := p_pow_le_p_pow c (by decide)
    have hdiv : (n + 1) * (c.T ^ 2 / c.p ^ 13) ≤ c.T ^ 2 / c.r ^ 2000 := by
      calc (n + 1) * (c.T ^ 2 / c.p ^ 13)
          ≤ c.p * (c.T ^ 2 / (c.r ^ 2000 * c.p)) :=
            Nat.mul_le_mul hn1 (Nat.div_le_div_left hrp (Nat.mul_pos (pow_pos (ScaleAux.r_pos c) 2000) (ScaleAux.p_pos c)))
        _ = c.p * (c.T ^ 2 / c.r ^ 2000 / c.p) := by rw [Nat.div_div_eq_div_mul]
        _ ≤ c.T ^ 2 / c.r ^ 2000 := Nat.mul_div_le _ _
    exact hdiv
  · refine small.trans ?_
    unfold Scale.pageCount strip
    rw [Nat.div_div_eq_div_mul]
    have hq : c.q * c.p ^ 20 = c.H := by
      rw [ScaleAux.q_pow2 c, c.p_eq, c.H_eq, ← pow_mul, mul_comm c.dp 20, ← pow_add]
      congr 1; have := c.dH_eq; have := ScaleAux.dJ_ge c; omega
    have hT2 : c.p ^ 13 ∣ c.T ^ 2 := by
      rw [c.p_eq, c.T_eq, ← pow_mul, ← pow_mul]
      apply pow_dvd_pow 2
      have := ScaleAux.dJ_ge c; have := ScaleAux.dT_ge c; omega
    have hEh : c.E / c.H = c.P / (c.q * c.T) * (c.T ^ 2 / c.p ^ 20) := by
      have h1 : c.E = c.T * c.P := c.E_eq
      have h2 : c.q * c.T ∣ c.P := ScaleAux.q_mul_T_dvd_P c
      obtain ⟨m, hm⟩ := h2
      have hPdiv : c.P / (c.q * c.T) = m := by
        rw [hm, Nat.mul_div_cancel_left _ (Nat.mul_pos (ScaleAux.q_pos c) (ScaleAux.T_pos c))]
      have hp20 : c.p ^ 20 ∣ c.T ^ 2 := by
        rw [c.p_eq, c.T_eq, ← pow_mul, ← pow_mul]
        apply pow_dvd_pow 2; have := ScaleAux.dJ_ge c; have := ScaleAux.dT_ge c; omega
      obtain ⟨t2, ht2⟩ := hp20
      have hTdiv : c.T ^ 2 / c.p ^ 20 = t2 := by
        rw [ht2, Nat.mul_div_cancel_left _ (pow_pos (ScaleAux.p_pos c) 20)]
      rw [hPdiv, hTdiv, h1, hm]
      have hEeq : c.T * (c.q * c.T * m) = c.H * (m * t2) := by
        calc c.T * (c.q * c.T * m) = c.q * c.T ^ 2 * m := by ring
          _ = c.q * (c.p ^ 20 * t2) * m := by rw [ht2]
          _ = (c.q * c.p ^ 20) * (m * t2) := by ring
          _ = c.H * (m * t2) := by rw [hq]
      rw [hEeq, Nat.mul_div_cancel_left _ (ScaleAux.H_pos c)]
    rw [hEh]
    have hdivp : c.T ^ 2 / c.p ^ 20 * c.p ^ 4 ≤ c.T ^ 2 / c.p ^ 13 := by
      have hp13 : c.p ^ 20 = c.p ^ 13 * c.p ^ 7 := by rw [← pow_add]
      rw [hp13, ← Nat.div_div_eq_div_mul]
      have hp47 : c.p ^ 4 ≤ c.p ^ 7 := p_pow_le_p_pow c (by decide)
      calc c.T ^ 2 / c.p ^ 13 / c.p ^ 7 * c.p ^ 4
          ≤ c.T ^ 2 / c.p ^ 13 / c.p ^ 7 * c.p ^ 7 := Nat.mul_le_mul_left _ hp47
        _ ≤ c.T ^ 2 / c.p ^ 13 := Nat.div_mul_le_self _ _
    have hk : 1 ≤ 2 * c.k := by have := c.k_lower; omega
    calc c.P / (c.q * c.T) * (c.T ^ 2 / c.p ^ 20) * c.p ^ 4
        = c.P / (c.q * c.T) * (c.T ^ 2 / c.p ^ 20 * c.p ^ 4) := by ring
      _ ≤ c.P / (c.q * c.T) * (c.T ^ 2 / c.p ^ 13) := Nat.mul_le_mul_left _ hdivp
      _ ≤ 2 * c.k * (c.P / (c.q * c.T)) * (c.T ^ 2 / c.p ^ 13) := by
          have : c.P / (c.q * c.T) ≤ 2 * c.k * (c.P / (c.q * c.T)) := Nat.le_mul_of_pos_left _ hk
          exact Nat.mul_le_mul_right _ this

/-- Install a given gate description type as long as it fits the code budget. -/
lemma Stock.create (f : Format c) (n : ℕ) (room : n < c.p) {A : Type} [Finite A]
    (read : A → Gate f.D f.J) (small : Nat.clog 2 (Nat.card A) ≤ f.codeBits) :
    ∃ (s : Stock f) (write : A ↪ Word c),
      s.p.start = floorAt c n ∧ ∀ a, s.gate (write a) = read a := by
  let _ := Fintype.ofFinite A
  have hB : Nat.card f.B ≤ c.E / c.H * c.p ^ 4 :=
    (card_B_le c f).trans (Nat.mul_le_mul_left _ (p_pow_le_p_pow c (by decide)))
  obtain ⟨p, hp⟩ := place (B := f.B) n room hB
  obtain ⟨k⟩ : Nonempty (A ↪ f.Code) := Function.Embedding.nonempty_of_card_le (by
    change Fintype.card A ≤ Fintype.card (Bits f.codeBits)
    rw [card_bits_eq, ← Nat.card_eq_fintype_card]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp small)
  have hcb : Nat.clog 2 (Nat.card f.Code) ≤ word c := by
    change Nat.clog 2 (Nat.card (Bits f.codeBits)) ≤ word c
    rw [natCard_bits_eq, Nat.clog_pow _ _ (by decide : 1 < 2)]
    unfold Format.codeBits word
    rw [shield_eq]
    calc f.progress * c.p ^ 20 ≤ c.p * c.p ^ 20 := Nat.mul_le_mul_right _ f.early
      _ = c.p ^ 21 := by rw [← pow_succ']
      _ ≤ c.p ^ 128 := p_pow_le_p_pow c (by decide)
  obtain ⟨w⟩ := file_encode (A := f.Code) (c := c) hcb
  let d := Function.extend k read (fun _ => ⟨fun _ => 0, fun _ _ => 0⟩)
  refine ⟨⟨p, spacing f, Function.invFun w, d⟩, k.trans w, hp, fun a => ?_⟩
  change d (Function.invFun w (w (k a))) = _
  rw [Function.leftInverse_invFun w.injective]
  exact k.injective.extend_apply ..

lemma prod_yes {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, yes (P i) = yes (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [yes, h]
  rw [show yes (∀ i, P i) = 0 from ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma cast_bitSign (P : Prop) : (bitSign P : ℚ) = yes P := by
  by_cases h : P <;> simp [bitSign, yes, h]

end StockSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
