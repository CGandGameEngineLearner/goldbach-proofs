import Conjectures.Goldbach.Ogp06LocalLaw.Major.Both
import Conjectures.Goldbach.Ogp06LocalLaw.Minor.Minus
import Conjectures.Goldbach.Ogp06LocalLaw.Minor.Plus
import Conjectures.Goldbach.Ogp03IntervalOne.TwoPlus

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99.
Sources include Ogp03IntervalOne.SingleMinus and SinglePlus.
Here the short column is an arbitrary bounded sequence.
-/

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section
open ASingle
namespace OGP.Gain

lemma typeII_single_dyadic_box_bound {ε A0 A_pos C_beta : ℝ} {H X h M N k : ℕ} (Z : Column)
    (_hε0 : 0 < ε) (hH : 100 ≤ H) (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ X)
    (_hApos : 0 < A_pos) (_hCb : 0 ≤ C_beta)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ M)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (H : ℝ)⌋₊ + 1))
    (β F_J σ F_q : ℕ → ℂ)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < X)
    (hF : Extract P F_J σ F_q)
    (hMaj : ∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖OGP.Gain.majSum Q h M N Z j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin : ∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      let α : ℕ → ℂ := coeff h Z
      (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (H : ℝ)
    let α : ℕ → ℂ := coeff h Z
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n - h)‖ ≤
      6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
      8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
      (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
  intro L α
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1 := fun m _ => coeff_bd h Z m
  by_cases hMN_big : (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ)
  · -- On large boxes, split the energy between the two arc bounds.
    set K_j : ℕ := ⌊2 * L⌋₊ + 1
    set E_bd : ℝ := 2 * (X : ℝ) * L ^ (-A_pos)
    have hEbd_nn : 0 ≤ E_bd := by dsimp [E_bd]; positivity
    have hmaj_eq : ∀ (Q : GoldbachQuasiRh.PrimePoolData k) (j : ℤ),
        ChowlaMinor.majSumGen Q h M N α β j A0 L = OGP.Gain.majSum Q h M N Z j A0 L β := by
      intro Q j; rfl
    have henergy : ∀ Q, SubPool Q P → ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
        ‖ChowlaMinor.ramareEnergy Q h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j := by
      intro Q hQ j hj
      have hsplit : ChowlaMinor.ramareEnergy Q h M N α β j =
          OGP.Gain.majSum Q h M N Z j A0 L β + ChowlaMinor.minorSum Q h M N α β j A0 L := by
        unfold ChowlaMinor.minorSum; rw [hmaj_eq Q j, add_comm, sub_add_cancel]
      rw [hsplit]
      have h1 := hMaj Q hQ hMN_big j hj
      have h2 := hMin Q hQ hMN_big j hj
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMN
      have h2' : ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMN_R (by positivity)) (by positivity))
      calc ‖OGP.Gain.majSum Q h M N Z j A0 L β + ChowlaMinor.minorSum Q h M N α β j A0 L‖
          ≤ ‖OGP.Gain.majSum Q h M N Z j A0 L β‖ + ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ :=
            norm_add_le _ _
        _ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) + (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) := by
            exact add_le_add h1 h2'
        _ = E_bd * (2 : ℝ) ^ j := by dsimp [E_bd]; ring
    have hram := ASingle.ramare_cs_energy_bound P hX hh hhX hM hN hMN (Cβ := L ^ C_beta)
      (pMin := Real.exp (L ^ (ε / 8))) (E_bd := E_bd) (by positivity) hpMin4 hEbd_nn
      hV_eq hV
      (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1.le, (hpool_hi i p hp).2.2⟩)
      ha_lt α β F_J σ F_q hα_bd hβ_bd hmn_lt hF henergy
    have hsqrt_le : Real.sqrt ((X : ℝ) * E_bd) ≤ 2 * (X : ℝ) * L ^ (-A_pos / 2) := by
      have heq : (X : ℝ) * E_bd = 2 * ((X : ℝ) * L ^ (-A_pos / 2)) ^ 2 := by
        dsimp [E_bd]
        have hsq : (L ^ (-A_pos / 2)) ^ 2 = L ^ (-A_pos) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq]; ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt 2 * ((X : ℝ) * L ^ (-A_pos / 2))
          ≤ 2 * ((X : ℝ) * L ^ (-A_pos / 2)) := mul_le_mul_of_nonneg_right hs2 (by positivity)
        _ = 2 * (X : ℝ) * L ^ (-A_pos / 2) := by ring
    have hterm1 :
        3 * ((K_j + 2 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) ≤
        6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) := by
      have hKj : K_j + 2 = ⌊2 * L⌋₊ + 3 := rfl
      rw [hKj]
      have h1 : 3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) ≤
          3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (2 * (X : ℝ) * L ^ (-A_pos / 2)) := by
        gcongr
      exact h1.trans_eq (by ring)
    have hterm2 :
        8 * (k : ℝ) * L ^ C_beta * ((M * N : ℕ) : ℝ) / Real.exp (L ^ (ε / 8)) ≤
        8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) := by
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMN
      gcongr
    have hnn3 : 0 ≤ (X : ℝ) * L ^ (C_beta - A_pos - 5) := by positivity
    exact (hram.trans (add_le_add hterm1 hterm2)).trans (le_add_of_nonneg_right hnn3)
  · -- On small boxes, counting all pairs suffices.
    push Not at hMN_big
    have htri :
        ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n - h)‖ ≤
        ((M * N : ℕ) : ℝ) * L ^ C_beta := by
      calc ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n - h)‖
          ≤ ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ‖α m * β n * F_J (m * n - h)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _m ∈ Ioc M (2 * M), ∑ _n ∈ Ioc N (2 * N), L ^ C_beta := by
            refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_mul]
            have h1 := hα_bd m hm; have h2 := hβ_bd n hn; have h3 := hF.bd (m * n - h)
            have h12 : ‖α m‖ * ‖β n‖ ≤ L ^ C_beta := by
              calc ‖α m‖ * ‖β n‖ ≤ 1 * L ^ C_beta := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                _ = L ^ C_beta := one_mul _
            calc ‖α m‖ * ‖β n‖ * ‖F_J (m * n - h)‖ ≤ L ^ C_beta * 1 :=
                  mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
              _ = L ^ C_beta := mul_one _
        _ = ((M * N : ℕ) : ℝ) * L ^ C_beta := by
            simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_mul]
            have h1 : 2 * M - M = M := by omega
            have h2 : 2 * N - N = N := by omega
            rw [h1, h2]; ring
    have hsmall : ((M * N : ℕ) : ℝ) * L ^ C_beta ≤ (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
      have hrew : (X : ℝ) / L ^ (A_pos + 5) * L ^ C_beta = (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le, mul_assoc, ← Real.rpow_add hLpos]
        congr 2; ring
      calc ((M * N : ℕ) : ℝ) * L ^ C_beta
          ≤ ((X : ℝ) / L ^ (A_pos + 5)) * L ^ C_beta :=
            mul_le_mul_of_nonneg_right hMN_big.le (by positivity)
        _ = (X : ℝ) * L ^ (C_beta - A_pos - 5) := hrew
    have hnn1 : 0 ≤ 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) := by positivity
    have hnn2 : 0 ≤ 8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) := by positivity
    exact le_add_of_nonneg_of_le (add_nonneg hnn1 hnn2) (htri.trans hsmall)

end OGP.Gain
end

end

section
open ASingle
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section
open ADouble
namespace OGP.Gain.Plus

lemma typeII_single_dyadic_box_bound {ε A0 A_pos C_beta : ℝ} {H X h M N k : ℕ} (Z : Column)
    (_hε0 : 0 < ε) (hH : 100 ≤ H) (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ X)
    (_hApos : 0 < A_pos) (_hCb : 0 ≤ C_beta)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hV_eq : ∀ i, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / p)
    (hV : ∀ i, (1 / 4 : ℝ) ≤ P.V i ∧ P.V i ≤ 3)
    (hpool_hi : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ≤ M)
    (hpMin4 : 4 ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (ha_lt : ∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * Real.log (H : ℝ)⌋₊ + 1))
    (β F_J σ F_q : ℕ → ℂ)
    (hβ_bd : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta)
    (hmn_lt : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), β n ≠ 0 → m * n < X)
    (hF : Extract P F_J σ F_q)
    (hMaj : ∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖OGP.Gain.Plus.majSum Q h M N Z j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos))
    (hMin : ∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      let α : ℕ → ℂ := coeff h Z
      (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
      ∀ j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ),
        ‖ADouble.Min.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) :
    let L : ℝ := Real.log (H : ℝ)
    let α : ℕ → ℂ := coeff h Z
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n + h)‖ ≤
      6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) +
      8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) +
      (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
  intro L α
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ 1 := fun m _ => coeff_bd h Z m
  by_cases hMN_big : (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ)
  · -- On large boxes, split the energy between the two arc bounds.
    set K_j : ℕ := ⌊2 * L⌋₊ + 1
    set E_bd : ℝ := 2 * (X : ℝ) * L ^ (-A_pos)
    have hEbd_nn : 0 ≤ E_bd := by dsimp [E_bd]; positivity
    have hmaj_eq : ∀ (Q : GoldbachQuasiRh.PrimePoolData k) (j : ℤ),
        ADouble.Min.majSumGen Q h M N α β j A0 L = OGP.Gain.Plus.majSum Q h M N Z j A0 L β := by
      intro Q j; rfl
    have henergy : ∀ Q, SubPool Q P → ∀ j ∈ Icc (-1 : ℤ) (K_j : ℤ),
        ‖ADouble.Min.ramareEnergy Q h M N α β j‖ ≤ E_bd * (2 : ℝ) ^ j := by
      intro Q hQ j hj
      have hsplit : ADouble.Min.ramareEnergy Q h M N α β j =
          OGP.Gain.Plus.majSum Q h M N Z j A0 L β + ADouble.Min.minorSum Q h M N α β j A0 L := by
        unfold ADouble.Min.minorSum; rw [hmaj_eq Q j, add_comm, sub_add_cancel]
      rw [hsplit]
      have h1 := hMaj Q hQ hMN_big j hj
      have h2 := hMin Q hQ hMN_big j hj
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMN
      have h2' : ‖ADouble.Min.minorSum Q h M N α β j A0 L‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMN_R (by positivity)) (by positivity))
      calc ‖OGP.Gain.Plus.majSum Q h M N Z j A0 L β + ADouble.Min.minorSum Q h M N α β j A0 L‖
          ≤ ‖OGP.Gain.Plus.majSum Q h M N Z j A0 L β‖ + ‖ADouble.Min.minorSum Q h M N α β j A0 L‖ :=
            norm_add_le _ _
        _ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) + (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos) := by
            exact add_le_add h1 h2'
        _ = E_bd * (2 : ℝ) ^ j := by dsimp [E_bd]; ring
    have hram := ADouble.ramare_cs_energy_bound P hX hh hhX hM hN hMN (Cβ := L ^ C_beta)
      (pMin := Real.exp (L ^ (ε / 8))) (E_bd := E_bd) (by positivity) hpMin4 hEbd_nn
      hV_eq hV
      (fun i p hp => ⟨(hpool_hi i p hp).1, (hpool_hi i p hp).2.1.le, (hpool_hi i p hp).2.2⟩)
      ha_lt α β F_J σ F_q hα_bd hβ_bd hmn_lt hF henergy
    have hsqrt_le : Real.sqrt ((X : ℝ) * E_bd) ≤ 2 * (X : ℝ) * L ^ (-A_pos / 2) := by
      have heq : (X : ℝ) * E_bd = 2 * ((X : ℝ) * L ^ (-A_pos / 2)) ^ 2 := by
        dsimp [E_bd]
        have hsq : (L ^ (-A_pos / 2)) ^ 2 = L ^ (-A_pos) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        rw [mul_pow, hsq]; ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt 2 * ((X : ℝ) * L ^ (-A_pos / 2))
          ≤ 2 * ((X : ℝ) * L ^ (-A_pos / 2)) := mul_le_mul_of_nonneg_right hs2 (by positivity)
        _ = 2 * (X : ℝ) * L ^ (-A_pos / 2) := by ring
    have hterm1 :
        3 * ((K_j + 2 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) ≤
        6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) := by
      have hKj : K_j + 2 = ⌊2 * L⌋₊ + 3 := rfl
      rw [hKj]
      have h1 : 3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * Real.sqrt ((X : ℝ) * E_bd) ≤
          3 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (2 * (X : ℝ) * L ^ (-A_pos / 2)) := by
        gcongr
      exact h1.trans_eq (by ring)
    have hterm2 :
        8 * (k : ℝ) * L ^ C_beta * ((M * N : ℕ) : ℝ) / Real.exp (L ^ (ε / 8)) ≤
        8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) := by
      have hMN_R : ((M * N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMN
      gcongr
    have hnn3 : 0 ≤ (X : ℝ) * L ^ (C_beta - A_pos - 5) := by positivity
    exact (hram.trans (add_le_add hterm1 hterm2)).trans (le_add_of_nonneg_right hnn3)
  · -- On small boxes, counting all pairs suffices.
    push Not at hMN_big
    have htri :
        ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n + h)‖ ≤
        ((M * N : ℕ) : ℝ) * L ^ C_beta := by
      calc ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), α m * β n * F_J (m * n + h)‖
          ≤ ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ‖α m * β n * F_J (m * n + h)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _m ∈ Ioc M (2 * M), ∑ _n ∈ Ioc N (2 * N), L ^ C_beta := by
            refine sum_le_sum fun m hm => sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_mul]
            have h1 := hα_bd m hm; have h2 := hβ_bd n hn; have h3 := hF.bd (m * n + h)
            have h12 : ‖α m‖ * ‖β n‖ ≤ L ^ C_beta := by
              calc ‖α m‖ * ‖β n‖ ≤ 1 * L ^ C_beta := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                _ = L ^ C_beta := one_mul _
            calc ‖α m‖ * ‖β n‖ * ‖F_J (m * n + h)‖ ≤ L ^ C_beta * 1 :=
                  mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
              _ = L ^ C_beta := mul_one _
        _ = ((M * N : ℕ) : ℝ) * L ^ C_beta := by
            simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_mul]
            have h1 : 2 * M - M = M := by omega
            have h2 : 2 * N - N = N := by omega
            rw [h1, h2]; ring
    have hsmall : ((M * N : ℕ) : ℝ) * L ^ C_beta ≤ (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
      have hrew : (X : ℝ) / L ^ (A_pos + 5) * L ^ C_beta = (X : ℝ) * L ^ (C_beta - A_pos - 5) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le, mul_assoc, ← Real.rpow_add hLpos]
        congr 2; ring
      calc ((M * N : ℕ) : ℝ) * L ^ C_beta
          ≤ ((X : ℝ) / L ^ (A_pos + 5)) * L ^ C_beta :=
            mul_le_mul_of_nonneg_right hMN_big.le (by positivity)
        _ = (X : ℝ) * L ^ (C_beta - A_pos - 5) := hrew
    have hnn1 : 0 ≤ 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (X : ℝ) * L ^ (-A_pos / 2) := by positivity
    have hnn2 : 0 ≤ 8 * (k : ℝ) * L ^ C_beta * (X : ℝ) / Real.exp (L ^ (ε / 8)) := by positivity
    exact le_add_of_nonneg_of_le (add_nonneg hnn1 hnn2) (htri.trans hsmall)

end OGP.Gain.Plus
end

end
end

section
/-!
A dyadic box with one short side, and the cost per choice of the hit pattern.
-/
open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace OGP.Gain

def moved (s : Bool) (r h : ℕ) := if s then r+h else r-h

def marked (η : ℝ) (H k : ℕ) (F : ℕ → ℂ) (v : ℕ) :=
  if Typical η H k v then F v else 0

structure Size (η : ℝ) (H h M N : ℕ) : Prop where
  dvd : h ∣ H
  pos : 1 ≤ h
  log : (h:ℝ) ≤ Real.log H
  small : h ≤ M
  ordered : M ≤ N
  min : 16 ≤ (M:ℝ)
  two : 2 ≤ (M:ℝ)^(1/50:ℝ)
  grid : Real.exp (20 * Real.log (H:ℝ) ^ (1 - η/8)) ≤ (M:ℝ) ^ ((1/50:ℝ)/1000)
  room : Real.exp (2 * Real.log (H:ℝ) ^ (1/2 - η/8)) ≤ M
  large : (H:ℝ)^(1/50:ℝ) ≤ N
  bound : 4*M*N < H

def Rough (η : ℝ) (H M : ℕ) (Z : Column) : Prop :=
  ∀ m ∈ Ioc M (2*M), Z.value m ≠ 0 →
    ∀ p ∈ m.primeFactors, ⌊Real.exp (Real.log (H:ℝ) ^ (1/2-η/16))⌋₊ < p

def MaskBound (A : Family) (η E : ℝ) (s : Bool) (k H : ℕ) : Prop :=
  ∀ (h M N : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
    Size η H h M N → A H h M Z → Rough η H M Z →
    (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
    ∀ J ∈ (range (poolB η H)).powersetCard (3*k),
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      coeff h Z m * β n * masked η H F J (ASingle.TI.skipSet J) (moved s (m*n) h)‖ ≤
      (H:ℝ)/(Real.log H)^(E+1)

lemma logs : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma mask_cost {η E : ℝ} (he : 0 < η) (hE : 0 < E) (k : ℕ) :
    let P := 2*(E+6)
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (H : ℝ) * L ^ (-P / 2) +
      8 * (k : ℝ) * L ^ (0:ℝ) * (H : ℝ) / Real.exp (L ^ (η / 8)) +
      (H : ℝ) * L ^ ((0:ℝ) - P - 5) ≤ (H:ℝ)/L^(E+1) := by
  intro P
  obtain ⟨L₀, _, ht⟩ := exp_rpow_beats_poly (C := 8 * (k:ℝ)) (α := E+2)
    (c := 1) (β := η/8) (by positivity) zero_lt_one (by positivity)
  filter_upwards [logs.eventually_ge_atTop 4,logs.eventually_ge_atTop (30*24^k),
    logs.eventually_ge_atTop L₀] with H h4 hk h₀ L
  change 4 ≤ L at h4
  change 30*(24:ℝ)^k ≤ L at hk
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hh := Nat.cast_nonneg (α := ℝ) H
  let B := (H:ℝ)/L^(E+2)
  have hfirst : 6 * ((⌊2 * L⌋₊ + 3 : ℕ) : ℝ) * (24 : ℝ) ^ k * (H : ℝ) * L ^ (-P / 2) ≤ B := by
    have hf : ((⌊2*L⌋₊+3:ℕ):ℝ) ≤ 5*L := by push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ 2*L),h4]
    calc
      _ ≤ 6 * (5*L) * (24:ℝ)^k * H * L^(-P/2) := by gcongr
      _ = 30*24^k * L * H * L^(-P/2) := by ring
      _ ≤ L * L * H * L^(-P/2) := by gcongr
      _ = (H:ℝ)*L^(2+ -P/2) := by rw [Real.rpow_add hp,Real.rpow_two]; ring
      _ ≤ (H:ℝ)*L^(-(E+2)) := by gcongr; unfold P; linarith
      _ = B := by rw [Real.rpow_neg hp.le]; rfl
  have hsecond : 8*(k:ℝ)*L^(0:ℝ)*H / Real.exp (L^(η/8)) ≤ B := by
    have hh' := ht L h₀
    rw [one_mul] at hh'
    rw [Real.rpow_zero,mul_one]
    unfold B
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh' hh]
  have hthird : (H:ℝ) * L^((0:ℝ)-P-5) ≤ B := by
    unfold B
    rw [div_eq_mul_inv,← Real.rpow_neg hp.le]
    gcongr
    unfold P
    linarith
  refine (add_le_add (add_le_add hfirst hsecond) hthird).trans ?_
  calc
    _ = 3*B := by ring
    _ ≤ L*B := mul_le_mul_of_nonneg_right (by linarith) (by unfold B; positivity)
    _ = _ := by
      unfold B
      rw [show E+2 = (E+1)+1 by ring,Real.rpow_add_one hp.ne']
      field_simp

end OGP.Gain
end
end

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99,
Ogp03IntervalOne.TwoPlus, Anon03Single.AsCombine and AsInnerSplit.
We retain the full complex weight, allowing a subpower short side.
-/

open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace OGP.Gain

open private Ogp.Fwd.pool_mass_two Ogp.Fwd.pool_sizes_two from Conjectures.Goldbach.Ogp03IntervalOne.TwoPlus


set_option maxHeartbeats 500000 in
theorem per_minus {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, MaskBound A η E false k H := by
  let R := 2*(E+6)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := CU.short_minor_arc
    he he1 (zero_lt_one.trans_le hR) zero_le_one (le_refl 0)
  obtain ⟨H₂,_,hmaj⟩ := major_arc_short hcol he he1 hA0 (le_refl 0) hR hk 1 zero_lt_one
  refine ⟨k,hk,?_⟩
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp logs
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < η/8)).comp logs
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂,
    eventually_ge_atTop 100, Ogp.Fwd.pool_mass_two he he1,
    logs.eventually_ge_atTop 1, hlim.eventually_ge_atTop (200+(k:ℝ)),
    hpow.eventually_ge_atTop 3, mask_cost he hE k]
    with H hH₁ hH₂ hH hm hL hlarge hLη hcost
  intro h M N Z β F σ hz ha hr hb hc hF J hJ
  let L := Real.log (H:ℝ)
  have hl : 1 ≤ L := hL
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have hHp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hXL : Real.exp (L/100) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith : L/100 ≤ L)).trans_eq (Real.exp_log hHp)
  have hX : (H:ℝ)*Real.exp (-(L^(3/5:ℝ))) ≤ H :=
    mul_le_of_le_one_right hHp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨P, lam, J_ram, _, _, hVeq, hV, hpool, hlo, hsep, hcard, hlam, hex⟩ :=
    ASingle.build_pool_data_of_3k he he1 (by omega) hz.dvd hk J hJ hm
  obtain ⟨_, hprod⟩ := Ogp.Fwd.pool_sizes_two he hl hlarge hXL P
    (fun i p hp => (hpool i p hp).2.2)
  have hp2 (i) (p) (hp : p ∈ P.pool i) : p^2 ≤ M := by
    have hh : (p:ℝ)^2 ≤ M := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg p) (hpool i p hp).2.2 2).trans ?_
      rw [← Real.exp_nat_mul,Nat.cast_ofNat]
      exact hz.room
    exact_mod_cast hh
  have h4 : 4 ≤ Real.exp (L ^ (η/8)) := by
    change 3 ≤ L ^ (η/8) at hLη
    linarith only [hLη, Real.add_one_le_exp (L ^ (η/8))]
  have hh := hz.pos
  have hhX := Nat.le_of_dvd (show 0 < H by omega) hz.dvd
  have hM := hh.trans hz.small
  have hN := hM.trans hz.ordered
  have ht := hz.bound
  rw [mul_assoc] at ht
  have hMN : M*N ≤ H := by omega
  have hhMN := hz.small.trans (Nat.le_mul_of_pos_right M hN)
  have hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^(0:ℝ) := by simpa using hb
  have hmn : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), β n ≠ 0 → m*n < H := by
    intro m hm n hn _
    refine (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans_lt ?_
    convert ht using 1
    ring
  refine le_trans ?_ hcost
  refine typeII_single_dyadic_box_bound (A0 := A0) (X := H) (k := k)
    (ε := η) (A_pos := R) (C_beta := (0:ℝ)) Z he hH (by omega) hh hhX hM hN hMN
    (zero_lt_one.trans_le hR) (le_refl _) P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1,(hpool i p hp).2.1,hp2 i p hp⟩) h4 hprod β _
    σ _ hβ hmn (hex F σ hF _ disjoint_sdiff) ?_ ?_
  · intro Q hQ _ hbig j _
    exact hmaj H H h M N Z Q β j hH₂ hz.dvd hh hhX le_rfl hX hM hN hMN
      hbig hhMN ha hr hz.large (by simpa using hz.log) hQ.val (fun i => (hQ.bd i).1)
      (fun i p hp => hpool i p (hQ.sub i hp)) hβ hc
  · intro Q hQ _ α hbig j _
    have hml : (M:ℝ)^(1/50:ℝ) ≤ M :=
      Real.rpow_le_self_of_one_le (by linarith [hz.min]) (by norm_num)
    have hb' : (h:ℝ) ≤ 2*(M:ℝ) := by linarith [show (h:ℝ) ≤ M from Nat.cast_le.mpr hz.small]
    refine hmin H H h M N M Q lam α β j hH₁ hh hhX le_rfl hX hM hN hbig (by omega)
      hz.min hz.two hz.grid hb' hml (hml.trans (Nat.cast_le.mpr hz.ordered))
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) (fun m _ => coeff_bd h Z m) ?_ hβ hc
    intro m hm hne
    have hcop : m.Coprime h := by
      by_contra hu
      simp [α,coeff,hu] at hne
    exact ⟨hcop,hr m hm (by intro hu; exact hne (by simp [α,coeff,hu]))⟩

set_option maxHeartbeats 500000 in
theorem per_plus {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, MaskBound A η E true k H := by
  let R := 2*(E+6)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := ADouble.short_minor_arc
    he he1 (zero_lt_one.trans_le hR) zero_le_one (le_refl 0)
  obtain ⟨H₂,_,hmaj⟩ := Plus.major_arc_short hcol he he1 hA0 (le_refl 0) hR hk 1 zero_lt_one
  refine ⟨k,hk,?_⟩
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp logs
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < η/8)).comp logs
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂,
    eventually_ge_atTop 100, Ogp.Fwd.pool_mass_two he he1,
    logs.eventually_ge_atTop 1, hlim.eventually_ge_atTop (200+(k:ℝ)),
    hpow.eventually_ge_atTop 3, mask_cost he hE k]
    with H hH₁ hH₂ hH hm hL hlarge hLη hcost
  intro h M N Z β F σ hz ha hr hb hc hF J hJ
  let L := Real.log (H:ℝ)
  have hl : 1 ≤ L := hL
  have hl0 : 0 < L := zero_lt_one.trans_le hl
  have hHp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hXL : Real.exp (L/100) ≤ (H:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith : L/100 ≤ L)).trans_eq (Real.exp_log hHp)
  have hX : (H:ℝ)*Real.exp (-(L^(3/5:ℝ))) ≤ H :=
    mul_le_of_le_one_right hHp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨P, lam, J_ram, _, _, hVeq, hV, hpool, hlo, hsep, hcard, hlam, hex⟩ :=
    ASingle.build_pool_data_of_3k he he1 (by omega) hz.dvd hk J hJ hm
  obtain ⟨_, hprod⟩ := Ogp.Fwd.pool_sizes_two he hl hlarge hXL P
    (fun i p hp => (hpool i p hp).2.2)
  have hp2 (i) (p) (hp : p ∈ P.pool i) : p^2 ≤ M := by
    have hh : (p:ℝ)^2 ≤ M := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg p) (hpool i p hp).2.2 2).trans ?_
      rw [← Real.exp_nat_mul,Nat.cast_ofNat]
      exact hz.room
    exact_mod_cast hh
  have h4 : 4 ≤ Real.exp (L ^ (η/8)) := by
    change 3 ≤ L ^ (η/8) at hLη
    linarith only [hLη, Real.add_one_le_exp (L ^ (η/8))]
  have hh := hz.pos
  have hhX := Nat.le_of_dvd (show 0 < H by omega) hz.dvd
  have hM := hh.trans hz.small
  have hN := hM.trans hz.ordered
  have ht := hz.bound
  rw [mul_assoc] at ht
  have hMN : M*N ≤ H := by omega
  have hhMN := hz.small.trans (Nat.le_mul_of_pos_right M hN)
  have hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^(0:ℝ) := by simpa using hb
  have hmn : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), β n ≠ 0 → m*n < H := by
    intro m hm n hn _
    refine (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans_lt ?_
    convert ht using 1
    ring
  refine le_trans ?_ hcost
  refine Plus.typeII_single_dyadic_box_bound (A0 := A0) (X := H) (k := k)
    (ε := η) (A_pos := R) (C_beta := (0:ℝ)) Z he hH (by omega) hh hhX hM hN hMN
    (zero_lt_one.trans_le hR) (le_refl _) P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1,(hpool i p hp).2.1,hp2 i p hp⟩) h4 hprod β _
    σ _ hβ hmn (hex F σ hF _ disjoint_sdiff) ?_ ?_
  · intro Q hQ _ hbig j _
    exact hmaj H H h M N Z Q β j hH₂ hz.dvd hh hhX le_rfl hX hM hN hMN
      hbig hhMN ha hr hz.large (by simpa using hz.log) hQ.val (fun i => (hQ.bd i).1)
      (fun i p hp => hpool i p (hQ.sub i hp)) hβ hc
  · intro Q hQ _ α hbig j _
    have hml : (M:ℝ)^(1/50:ℝ) ≤ M :=
      Real.rpow_le_self_of_one_le (by linarith [hz.min]) (by norm_num)
    have hb' : (h:ℝ) ≤ 2*(M:ℝ) := by linarith [show (h:ℝ) ≤ M from Nat.cast_le.mpr hz.small]
    refine hmin H H h M N M Q lam α β j hH₁ hh hhX le_rfl hX hM hN hbig (by omega)
      hz.min hz.two hz.grid hb' hml (hml.trans (Nat.cast_le.mpr hz.ordered))
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) (fun m _ => coeff_bd h Z m) ?_ hβ hc
    intro m hm hne
    have hcop : m.Coprime h := by
      by_contra hu
      simp [α,coeff,hu] at hne
    exact ⟨hcop,hr m hm (by intro hu; exact hne (by simp [α,coeff,hu]))⟩

end OGP.Gain
end
end

section
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99,
Ogp03IntervalOne.TwoPlus, Anon03Single.AsCombine and AsInnerSplit.
We retain the full complex weight, allowing a subpower short side.
-/

open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace OGP.Gain

open ASingle.TI (skipSet)


/-- Even the full powerset of pool indices has size at most log H. -/
private lemma count_patterns {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) {H : ℕ}
    (hL : 1 ≤ Real.log H) (k : ℕ) :
    (((range (poolB ε H)).powersetCard (3*k)).card : ℝ) ≤ Real.log H := by
  have hs : (range (poolB ε H)).powersetCard (3*k) ⊆ (range (poolB ε H)).powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hc := card_le_card hs
  rw [card_powerset, card_range] at hc
  have hlog := Real.log_nonneg hL
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : 0 ≤ (1/2 - ε/4 : ℝ) := by linarith
  have hfloor : (poolB ε H : ℝ) ≤ (1/2 - ε/4) * Real.log (Real.log H) / Real.log 2 :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ (2:ℝ) ^ poolB ε H := by exact_mod_cast hc
    _ ≤ Real.log H := by
      apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hL)).mp
      rw [Real.log_pow]
      exact ((le_div_iff₀ htwo).mp hfloor).trans (mul_le_of_le_one_left hlog (by linarith))

private lemma sum_masked {ε : ℝ} {H k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℂ) (v : ℕ) :
    marked ε H k F v =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        masked ε H F J (skipSet J) v := by
  have ht : (if Typical ε H k v then (1 : ℝ) else 0) =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        if ChowlaCore.phiJ (hitH ε H) J v then (1 : ℝ) else 0 :=
    by
      rw [← ChowlaCore.typ_eq_sum_phiJ (poolB ε H) (3*k) (by omega) (hitH ε H) v]
      simp only [Typical, ChowlaCore.hitSet]
      congr 1
  have hphi (J : Finset ℕ) : ChowlaCore.phiJ (hitH ε H) J v ↔
      (∀ j ∈ J, hitH ε H j v) ∧ (∀ j ∈ skipSet J, ¬ hitH ε H j v) := by
    simp only [skipSet, Finset.mem_sdiff, Finset.mem_range, Finset.lt_sup_iff, id_eq, and_imp,
      ChowlaCore.phiJ]
  calc
    _ = ((if Typical ε H k v then (1 : ℝ) else 0):ℝ) * F v := by
      unfold marked
      split <;> simp
    _ = _ := by
      rw [ht, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun J _ => ?_
      by_cases hp : ChowlaCore.phiJ (hitH ε H) J v
      · rw [masked, ite_eq_left hp, ite_eq_left ((hphi J).mp hp), Complex.ofReal_one, one_mul]
      · rw [masked, ite_eq_right hp, ite_eq_right (mt (hphi J).mpr hp), Complex.ofReal_zero, zero_mul]


theorem boxes {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop,
      ∀ (h M N : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
      Size η H h M N → A H h M Z → Rough η H M Z →
      (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
      (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        coeff h Z m * β n * marked η H k F (moved s (m*n) h)‖ ≤
        (H:ℝ)/(Real.log H)^E := by
  obtain ⟨k,hk,h⟩ : ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, MaskBound A η E s k H := by
    cases s
    · exact per_minus hcol he he1 hE
    · exact per_plus hcol he he1 hE
  refine ⟨k,hk,?_⟩
  filter_upwards [h,logs.eventually_ge_atTop 1] with H hbox hlog
  intro h M N Z β F σ hz ha hr hb hc hF
  have hl : 1 ≤ Real.log H := hlog
  have hp := zero_lt_one.trans_le hl
  simp_rw [sum_masked hk, mul_sum]
  conv_lhs =>
    enter [1, 2, m]
    rw [sum_comm]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (hbox h M N Z β F σ hz ha hr hb hc hF)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count_patterns he he1 hl k) (by positivity)).trans ?_
  rw [Real.rpow_add_one hp.ne']
  exact le_of_eq (by field_simp)

end OGP.Gain
end
end

section
/-!
Truncate a product at an arbitrary threshold. Quantize the endpoints of the
short sums. Each resulting row class can be imposed on the long weight for
free. The discrepancy has fewer than d entries per row.
-/
noncomputable section
open Finset Filter ASingle
open scoped Classical
namespace OGP.Gain

lemma marked_bd {η : ℝ} {H : ℕ} {F σ : ℕ → ℂ} (hF : Good η H F σ)
    (k v : ℕ) : ‖marked η H k F v‖ ≤ 1 := by
  unfold marked
  split
  · exact hF.bd v
  · simp

def clip (Z : Column) (u : ℕ) : Column :=
  ⟨fun m => if m ≤ u then Z.value m else 0, fun m => by
    split
    · exact Z.bound _
    · simp⟩

lemma short_discrepancy {M d u : ℕ} (hd : 0 < d) (f : ℕ → ℂ)
    (hf : ∀ m ∈ Ioc M (2*M), ‖f m‖ ≤ 1) :
    ‖(∑ m ∈ Ioc M (2*M), if m ≤ u then f m else 0) -
      (∑ m ∈ Ioc M (2*M), if m ≤ u/d*d then f m else 0)‖ ≤ (d:ℝ) := by
  have hlo := Nat.div_mul_le_self u d
  have hhi : u-u/d*d ≤ d := by
    rw [← Nat.mod_eq_sub_div_mul]
    exact (Nat.mod_lt u hd).le
  rw [← sum_sub_distrib]
  let s := Ioc M (2*M)
  have ht : ∀ m : ℕ, (if m ≤ u then f m else 0) - (if m ≤ u/d*d then f m else 0) =
      if m ∈ Ioc (u/d*d) u then f m else 0 := by
    intro m
    simp only [mem_Ioc]
    split_ifs <;> simp
    all_goals omega
  simp_rw [ht,← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  have hc : (s.filter (· ∈ Ioc (u/d*d) u)).card ≤ d :=
    (card_le_card (show s.filter (· ∈ Ioc (u/d*d) u) ⊆ Ioc (u/d*d) u from
      fun _ hm => (mem_filter.mp hm).2)).trans (by rwa [Nat.card_Ioc])
  refine (sum_le_card_nsmul _ _ 1 (fun m hm => hf m (mem_filter.mp hm).1)).trans ?_
  simpa [nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).mpr hc

set_option maxHeartbeats 500000 in
lemma stair {M N K Y : ℕ} {D : ℝ} (hK : 0 < K) (hKM : K ≤ M)
    (f : ℕ → ℕ → ℂ) (hf : ∀ m ∈ Ioc M (2*M), ∀ n ∈ Ioc N (2*N), ‖f m n‖ ≤ 1)
    (hbox : ∀ (u : ℕ) (p : ℕ → ℕ) (j : ℕ),
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), if p n = j then
        (if m ≤ u then f m n else 0) else 0‖ ≤ D) :
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), if m*n ≤ Y then f m n else 0‖ ≤
      ((2*K+1:ℕ):ℝ) * D + 2*M*N/K := by
  let d := M/K+1
  have hd : 0 < d := Nat.succ_pos _
  have hmd : M < K*d := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self _)
  let u := fun n => min (2*M) (Y/n)
  let i := fun n => u n / d
  have hi (n : ℕ) : i n ∈ range (2*K+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_lt
    unfold i
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [mul_assoc]
    exact (min_le_left _ _).trans_lt (by omega)
  let g := fun m n => if m ≤ i n*d then f m n else 0
  have hg : ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g m n‖ ≤ ((2*K+1:ℕ):ℝ)*D := by
    have he (m n : ℕ) : g m n = ∑ j ∈ range (2*K+1), if i n = j then
        (if m ≤ j*d then f m n else 0) else 0 := by
      rw [sum_eq_single (i n) (fun j _ hj => ite_eq_right (Ne.symm hj)) (fun h => (h (hi n)).elim)]
      simp [g]
    simp_rw [he]
    conv_lhs =>
      enter [1, 2, m]
      rw [sum_comm]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D (fun j _ =>
      hbox (j*d) i j)).trans ?_)
    rw [card_range, nsmul_eq_mul]
  rw [sum_comm] at hg
  rw [sum_comm]
  refine le_trans (norm_le_norm_add_norm_sub _ _) (add_le_add hg ?_)
  rw [norm_sub_rev,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he (n) (hn : n ∈ Ioc N (2*N)) :
      ‖(∑ m ∈ Ioc M (2*M), if m*n ≤ Y then f m n else 0) -
        (∑ m ∈ Ioc M (2*M), g m n)‖ ≤ (d:ℝ) := by
    have hn0 : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
    have ht : (∑ m ∈ Ioc M (2*M), if m*n ≤ Y then f m n else 0) =
        ∑ m ∈ Ioc M (2*M), if m ≤ u n then f m n else 0 := by
      refine sum_congr rfl fun m hm => ?_
      simp only [u,le_min_iff,(mem_Ioc.mp hm).2,true_and,Nat.le_div_iff_mul_le hn0]
    rw [ht]
    exact short_discrepancy hd (u := u n) (fun m => f m n) (fun m hm => hf m hm n hn)
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ioc,show 2*N-N = N by omega]
  have hkd : d*K ≤ 2*M := by
    unfold d
    rw [add_mul,one_mul]
    exact (add_le_add (Nat.div_mul_le_self M K) hKM).trans_eq (two_mul _).symm
  rw [le_div_iff₀ (by positivity)]
  have hk : (d:ℝ)*K ≤ 2*M := by exact_mod_cast hkd
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) N)]

end OGP.Gain
end
end

section
/-!
Short side truncation and dyadic Type II with a moving product cutoff.
-/
noncomputable section
open Finset Filter ASingle ChowlaPoolTypeI
open scoped Classical
namespace OGP.Gain

lemma unit_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

lemma stair_cost {E L X M N : ℝ} (he : 0 < E) (hl : 5 ≤ L)
    (hx : 0 ≤ X) (ht : M*N ≤ X) :
    let K := ⌈L^(E+1)⌉₊
    ((2*K+1:ℕ):ℝ) * (X/L^(2*E+3)) + 2*M*N/K ≤ X/L^E := by
  intro K
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hq : 0 < L^(E+1) := by positivity
  have hk : L^(E+1) ≤ K := Nat.le_ceil _
  have hk2 : ((2*K+1:ℕ):ℝ) ≤ L^(E+2) := by
    have hb : (K:ℝ) < L^(E+1)+1 := Nat.ceil_lt_add_one hq.le
    have h3 : 1 ≤ L^(E+1) := Real.one_le_rpow h1 (by linarith)
    push_cast
    rw [show E+2=E+1+1 by ring,Real.rpow_add_one hp.ne']
    nlinarith only [h3,hb,mul_le_mul_of_nonneg_left hl hq.le]
  calc
    _ ≤ L^(E+2)*(X/L^(2*E+3)) + (2*X)/L^(E+1) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hk2 (by positivity)) ?_
      rw [mul_assoc]
      exact div_le_div₀ (by positivity) (by gcongr) hq hk
    _ = 3*(X/L^(E+1)) := by
      rw [show 2*E+3=E+2+(E+1) by ring,Real.rpow_add hp (E+2)]
      field_simp
      ring
    _ ≤ L*(X/L^(E+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [Real.rpow_add_one hp.ne']; field_simp

def Corner (A : Family) (s : Bool) (η E : ℝ) (k H : ℕ) : Prop :=
  ∀ (h M N Y : ℕ) (Z : Column) (β F σ : ℕ → ℂ),
    Size η H h M N → (∀ u : ℕ, A H h M (clip Z u)) → Rough η H M Z →
    (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ 1) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) → Good η H F σ →
    ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
      if m*n ≤ Y then coeff h Z m * β n * marked η H k F (moved s (m*n) h) else 0‖ ≤
      (H:ℝ)/(Real.log H)^E

theorem corners {A : Family} (hcol : Saves A) {η E : ℝ}
    (he : 0 < η) (he1 : η < 1) (hE : 0 < E) (s : Bool) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, Corner A s η E k H := by
  obtain ⟨k,hk,hbox⟩ := boxes hcol he he1 (show 0 < 2*E+3 by positivity) s
  obtain ⟨L₀,_,ht⟩ := exp_rpow_beats_poly (C := 1) (α := E+1)
    (c := 20) (β := 1-η/8) zero_le_one (by norm_num) (by linarith)
  refine ⟨k,hk,?_⟩
  filter_upwards [hbox,logs.eventually_ge_atTop 5,logs.eventually_ge_atTop L₀]
    with H hb h5 h₀
  intro h M N Y Z β F σ hz ha hr hβ hc hF
  let L := Real.log H
  have hl : 5 ≤ L := h5
  have hp : 0 < L := by linarith
  let K := ⌈L^(E+1)⌉₊
  have hk0 : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKM : K ≤ M := by
    apply Nat.ceil_le.mpr
    have he' := ht L h₀
    rw [one_mul] at he'
    exact (he'.trans hz.grid).trans (Real.rpow_le_self_of_one_le (by linarith [hz.min])
      (by norm_num))
  have hbnd := hz.bound
  rw [mul_assoc] at hbnd
  have hxm : (M:ℝ)*N ≤ H := by exact_mod_cast (show M*N ≤ H by omega)
  let f (m n : ℕ) := coeff h Z m * β n * marked η H k F (moved s (m*n) h)
  refine (stair (Y := Y) (D := H/L^(2*E+3)) hk0 hKM f ?_ ?_).trans
    (stair_cost hE hl (Nat.cast_nonneg _) hxm)
  · intro m _ n hn
    exact unit_mul (unit_mul
      (coeff_bd h Z m) (hβ n hn)) (marked_bd hF k _)
  intro u p j
  let b := fun n => if p n = j then β n else 0
  have hr' : Rough η H M (clip Z u) := by
    intro m hm hne
    exact hr m hm (by intro hz; simp [clip,hz] at hne)
  have hb' (n) (hn : n ∈ Ioc N (2*N)) : ‖b n‖ ≤ 1 := by
    unfold b
    split
    · exact hβ n hn
    · simp
  have hc' (n) (hn : n ∈ Ioc N (2*N)) (hne : b n ≠ 0) : n.Coprime h :=
    hc n hn (by intro hz; simp [b,hz] at hne)
  refine le_of_eq_of_le ?_ (hb h M N (clip Z u) b F σ hz (ha u) hr' hb' hc' hF)
  congr 1
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases hp : p n = j <;> by_cases hu : m ≤ u <;> simp [f,b,hp,coeff,clip,hu]

end OGP.Gain
end
end
