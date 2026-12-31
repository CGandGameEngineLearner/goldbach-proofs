import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.LowPowers
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1Split
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from BfiS1Case1Nz in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

set_option maxHeartbeats 2400000 in
/-- Single positive-difference nonzero shell bound for Case 1 (reused for BOTH positive and negative
`u₂ h₁ - u₁ h₂` differences via `star_contDiff_and_iteratedDeriv`), reducing directly to `case1_kuz_shell_bound`! -/
theorem motion_case1_in2_nonzero_pos_bound {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_nz X₀ : ℝ), 0 < C_nz ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (a : ℤ), a ≠ 0 → (a.natAbs : ℝ) ≤ (X:ℝ)^((1001:ℝ)/1000) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((11 : ℝ) / 25) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε) →
        ∀ (g d₀ g₁ v_a v_f a_odd U₀ k_j : ℕ) (s_a s_j : ℤ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₁ → Odd g₁ → (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ a_odd → a_odd ≤ a.natAbs → (2 : ℕ) ^ v_a * a_odd = a.natAbs →
          |s_a| = 1 → |s_j| = 1 →
          1 ≤ U₀ → (R₁ : ℝ) / (2 * (g : ℝ) * (g₁ : ℝ)) ≤ (U₀ : ℝ) →
          (U₀ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) →
        ∀ (C_s F' B Kw : ℝ),
          (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) ≤ C_s →
          C_s ≤ 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
          1 ≤ F' → (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          ((2 : ℝ) ^ k_j) ≤ 8 * (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) → 0 ≤ Kw →
        ∀ (Pairs : Finset (ℕ × ℕ)),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧
            Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2) →
        ∀ (w_p : (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, ‖w_p p‖ ≤ 1) →
        ∀ (W₁ W₂ : ℝ → ℂ),
          ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ‖∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then
              ∑ p ∈ Pairs,
                if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                  letI : NeZero c := ⟨hcop.2⟩
                  w_p p *
                  (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                  dispPhiTightS ((f : ℝ) / F') *
                  (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                        W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                        kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                          ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                              ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod c)) *
                            (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                      else 0
                else 0
            else 0‖ ≤
          C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
            (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2)) := by
  obtain ⟨C_c1, X₀_c1, hCc1_pos, hX₀_c1, hC1⟩ := motion_case1_kuz_shell_bound hε hε_le
  obtain ⟨C_sep2, hCsep2_pos, hSep2⟩ := exists_mellinSepInvS32_fourier_bound_N 2
  let X₀ : ℝ := max X₀_c1 (max (Real.exp 2000) ((10000:ℝ)))
  refine ⟨1024 * C_c1, X₀, by positivity, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro X hX a ha ha_bound M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ g₁ v_a v_f a_odd U₀ k_j s_a s_j
    hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R
    haodd1 haodd_le hva_eq hsa hsj hU1 hU_lo hU_hi
    C_s F' B Kw hCs_lo hCs_hi hF' hvF hB1 hB_hi hMj_hi hKw
    Pairs hPairs w_p hwp W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
  have hX_c1 : X₀_c1 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_a : (10000:ℝ) ≤ (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hCs_pos : 0 < C_s := lt_of_lt_of_le (by positivity) hCs_lo
  have hF'_pos : 0 < F' := by linarith only [hF']
  have hBpos : 0 < B := by linarith only [hB1]
  have hU_pos : (0 : ℝ) < (U₀ : ℝ) := by positivity
  set M_j : ℝ := (2 : ℝ) ^ k_j
  set y_j : ℝ := (s_j : ℝ) * (4 * M_j * (K₁ : ℝ) / C_s)
  set K_n := (Finset.range (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) + 2)).filter
    (fun k : ℕ => (2 : ℝ) ^ k ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ))
  -- Step 1: Move `f` from slot 2 to slot 1 via `kloostermanSum_mul_unit_right` (using `f.Coprime c`),
  -- then expand `if f.Coprime c` via `moebius_coprime_indicator`, reindex `f = d_f * f₁` and `c = d_f * c'`,
  -- group `(h₁, h₂)` via `sum_h1_h2_eq_sum_dyad_bilDiffCoeff`, and apply `mellinSep_j_c_identity`!
  set D_f_set := (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun d_f => Odd d_f ∧ g₁.Coprime d_f)
  have hC_arg_ge1 : ∀ d_f ∈ D_f_set, (1 : ℝ) ≤ C_s / (d_f : ℝ) := by
    intro d_f hdf
    have hdf1 : 1 ≤ d_f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdf).1).1
    have hdf_F : (d_f : ℝ) ≤ 2 * F' :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hdf).1).2 : (d_f : ℝ) ≤ (⌊2 * F'⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    rw [one_le_div (by positivity : (0 : ℝ) < (d_f : ℝ))]
    have hDR32 : (32 : ℝ) ≤ ((D₁ * R₁ : ℕ) : ℝ) := by
      have h1 : (32 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) := by
        refine rpow_le_of_log_le (by norm_num) (by positivity) ?_
        rw [Real.log_rpow hXpos]
        have h32 : Real.log 32 ≤ 4 := by
          have : (32 : ℝ) ≤ Real.exp 4 := by
            have := Real.exp_one_gt_d9
            have h2 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 4
            rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
          rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) this
        nlinarith only [h32, hlX_2000, hε, hε_le]
      exact h1.trans hDR_lo
    have hF_le : F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hvF
    have h1 : (d_f : ℝ) ≤ 8 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) :=
      hdf_F.trans ((mul_le_mul_of_nonneg_left hF_le (by norm_num)).trans_eq (by ring))
    have h2 : 8 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) ≤ (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hDR_R : (32 : ℝ) ≤ (D₁ : ℝ) * (R₁ : ℝ) := by push_cast at hDR32; exact hDR32
      have hfac : 0 ≤ (K₁ : ℝ) * (g : ℝ) * (d₀ : ℝ) := by positivity
      nlinarith only [hDR_R, hfac]
    exact h1.trans (h2.trans hCs_lo)
  have hdecomp :
      (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then
            ∑ p ∈ Pairs,
              if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                letI : NeZero c := ⟨hcop.2⟩
                w_p p *
                (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                dispPhiTightS ((f : ℝ) / F') *
                (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                      W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                      kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                        ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                            ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod c)) *
                          (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                    else 0
              else 0
          else 0) =
      ∑ d_f ∈ D_f_set, ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) *
        ∑ k_n ∈ K_n,
          (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
            ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              (∑ p ∈ Pairs.filter (fun p => (p.1 * p.2).Coprime d_f),
                (w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
                ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                  (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) (C_s / (d_f : ℝ)) (-ξ)
                    (d_f * f₁ * j) (2 ^ (v_a + v_f) * n)) := by
    -- Inner rewrite: move `f` into slot 1, apply `kloostermanSum_neg` if `s_j = -1`, then expand `if f.Coprime c`!
    have hstep1 :
        (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then
              ∑ p ∈ Pairs,
                if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                  letI : NeZero c := ⟨hcop.2⟩
                  w_p p *
                  (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                  dispPhiTightS ((f : ℝ) / F') *
                  (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                        W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                        kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                          ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                              ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod c)) *
                            (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                      else 0
                else 0
            else 0) =
        ∑ d_f ∈ D_f_set, ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) *
          ∑ c' ∈ Finset.Icc 1 ⌊3 * (C_s / (d_f : ℝ))⌋₊,
            ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              ∑ p ∈ Pairs.filter (fun p => (p.1 * p.2).Coprime d_f),
                if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
                  letI : NeZero (d_f * c') := ⟨hcop.2⟩
                  w_p p *
                  (((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
                  dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                  (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                      bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                      kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                        ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                          (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c'))))
                else 0 := by
      -- First rewrite the Kloosterman sum inside `if f.Coprime c`, then swap `d_f` from `moebius_coprime_indicator`!
      have hkl_rew : ∀ (c f : ℕ), f.Coprime c →
          (∑ p ∈ Pairs,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              w_p p *
              (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                    W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod c)) *
                        (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0) =
          ∑ p ∈ Pairs,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              w_p p *
              (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  kloostermanSum c ((f * j : ℕ) : ZMod c)
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c) *
                      (((s_j * s_a : ℤ) : ZMod c) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod c)))
            else 0 := by
        intro c f hfc
        refine Finset.sum_congr rfl fun p hp => ?_
        by_cases hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0
        · rw [dite_eq_left hcop, dite_eq_left hcop]
          have : NeZero c := ⟨hcop.2⟩
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hpr := hPairs p hp
          have hbil := sum_h1_h2_eq_sum_dyad_bilDiffCoeff hU1 haodd1 hB1 hpr.2.1 hpr.2.2.2.1 hW₁_supp hW₂_supp
            (fun n => kloostermanSum c ((f * j : ℕ) : ZMod c)
              ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c) *
                (((s_j * s_a : ℤ) : ZMod c) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod c))))
          rw [← hbil]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases hlt : a_odd * p.2 * h₂ < a_odd * p.1 * h₁
          · rw [ite_eq_left hlt, ite_eq_left hlt]; congr 1
            set n₀ : ℕ := a_odd * p.1 * h₁ - a_odd * p.2 * h₂
            have hB_eq :
                (((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) * (n₀ : ℤ) : ℤ) : ZMod c) *
                  (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c)) =
                (f : ZMod c) *
                  ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c) *
                    ((s_a : ZMod c) * ((2 ^ (v_a + v_f) * n₀ : ℕ) : ZMod c))) := by
              push_cast; ring
            rw [hB_eq, kloostermanSum_mul_unit_right hfc]
            rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hsj with hs1 | hsm1
            · subst hs1; simp only [one_mul, Int.cast_natCast, Nat.cast_mul]
            · subst hsm1
              have h1 : (f : ZMod c) * ((-(1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) = -((f * j : ℕ) : ZMod c) := by
                push_cast; ring
              rw [h1, kloostermanSum_neg]
              congr 1; push_cast; ring
          · rw [ite_eq_right hlt, ite_eq_right hlt]
        · rw [dite_eq_right hcop, dite_eq_right hcop]
      have hterm_eq :
          (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then
              ∑ p ∈ Pairs,
                if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                  letI : NeZero c := ⟨hcop.2⟩
                  w_p p *
                  (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                  dispPhiTightS ((f : ℝ) / F') *
                  (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                        W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                        kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                          ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                              ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod c)) *
                            (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                      else 0
                else 0
            else 0) =
          ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            (∑ d_f ∈ f.divisors, if d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) *
            (∑ p ∈ Pairs,
              if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                letI : NeZero c := ⟨hcop.2⟩
                w_p p *
                (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                dispPhiTightS ((f : ℝ) / F') *
                (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    kloostermanSum c ((f * j : ℕ) : ZMod c)
                      ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c) *
                        (((s_j * s_a : ℤ) : ZMod c) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod c)))
              else 0) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f hf => ?_
        have hf1 : 1 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
        rw [← moebius_coprime_indicator hf1]
        by_cases hfc : f.Coprime c
        · rw [ite_eq_left hfc, ite_eq_left hfc, one_mul, hkl_rew c f hfc]
        · rw [ite_eq_right hfc, ite_eq_right hfc, zero_mul]
      rw [hterm_eq]
      -- Swap `d_f` to the outside, filter `d_f ∈ D_f_set`, and reindex `c = d_f * c'`, `f = d_f * f₁`!
      let G (c f : ℕ) : ℂ :=
        ∑ p ∈ Pairs,
          if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
            letI : NeZero c := ⟨hcop.2⟩
            w_p p *
            (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') *
            (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
              dyadPart k_j (j : ℝ) *
              ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                kloostermanSum c ((f * j : ℕ) : ZMod c)
                  ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c) *
                    (((s_j * s_a : ℤ) : ZMod c) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod c)))
          else 0
      change (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          (∑ d_f ∈ f.divisors, if d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) * G c f) = _
      have hsub_df : ∀ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          (∑ d_f ∈ f.divisors, if d_f ∣ · then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) =
          (fun c => ∑ d_f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if d_f ∣ f ∧ d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) := by
        intro f hf; funext c
        have hfI := Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1
        have hfOdd := (Finset.mem_filter.mp hf).2
        have hsub : f.divisors ⊆ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd := fun d hd => by
          obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hd
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hfI.1,
            (Nat.le_of_dvd hfI.1 hdvd).trans hfI.2⟩, hfOdd.of_dvd_nat hdvd⟩
        rw [← Finset.sum_subset hsub (fun d hd hnot => ite_eq_right fun h => hnot (Nat.mem_divisors.mpr ⟨h.1, by omega⟩))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd : d ∣ f := (Nat.mem_divisors.mp hd).1
        by_cases hdc : d ∣ c
        · rw [ite_eq_left hdc, ite_eq_left ⟨hdvd, hdc⟩]
        · rw [ite_eq_right hdc, ite_eq_right fun h => hdc h.2]
      have hsw1 :
          (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            (∑ d_f ∈ f.divisors, if d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) * G c f) =
          ∑ d_f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) *
            ∑ c ∈ (Finset.Icc 1 ⌊3 * C_s⌋₊).filter (d_f ∣ ·),
              ∑ f ∈ ((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).filter (d_f ∣ ·), G c f := by
        have h1 : (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            (∑ d_f ∈ f.divisors, if d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) else 0) * G c f) =
            ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              ∑ d_f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
                if d_f ∣ f ∧ d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) * G c f else 0 := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f hf => ?_
          rw [congrFun (hsub_df f hf) c, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d_f _ => by split_ifs <;> simp
        rw [h1]
        have hswA : ∀ c, (∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ d_f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if d_f ∣ f ∧ d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) * G c f else 0) =
            ∑ d_f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              if d_f ∣ f ∧ d_f ∣ c then ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) * G c f else 0 :=
          fun _ => Finset.sum_comm
        simp_rw [hswA]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d_f _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hdc : d_f ∣ c
        · rw [ite_eq_left hdc, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hdf : d_f ∣ f
          · rw [ite_eq_left ⟨hdf, hdc⟩, ite_eq_left hdf]
          · rw [ite_eq_right (fun h => hdf h.1), ite_eq_right hdf]
        · rw [ite_eq_right hdc]
          exact Finset.sum_eq_zero fun f _ => ite_eq_right fun h => hdc h.2
      rw [hsw1]
      -- Drop `¬ g₁.Coprime d_f` (where `G c f = 0` for every `d_f ∣ c`), then reindex `c = d_f * c'`, `f = d_f * f₁`!
      have hDf_sub : D_f_set ⊆ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd := fun d hd => by
        obtain ⟨hI, ho, _⟩ := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨hI, ho⟩
      rw [← Finset.sum_subset hDf_sub]
      · refine Finset.sum_congr rfl fun d_f hdf => ?_
        congr 1
        have hdf1 : 1 ≤ d_f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdf).1).1
        have hdf_odd : Odd d_f := (Finset.mem_filter.mp hdf).2.1
        have hdf_pos : (0 : ℝ) < (d_f : ℝ) := by positivity
        -- Reindex `c = d_f * c'` (`c' ∈ Icc 1 ⌊3 * (C_s / d_f)⌋₊`)!
        have hc_bij :
            (∑ c ∈ (Finset.Icc 1 ⌊3 * C_s⌋₊).filter (d_f ∣ ·),
              ∑ f ∈ ((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).filter (d_f ∣ ·), G c f) =
            ∑ c' ∈ Finset.Icc 1 ⌊3 * (C_s / (d_f : ℝ))⌋₊,
              ∑ f ∈ ((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).filter (d_f ∣ ·), G (d_f * c') f := by
          symm
          refine Finset.sum_bij (fun c' _ => d_f * c') ?_ ?_ ?_ (fun _ _ => rfl)
          · intro c' hc'
            obtain ⟨hc'1, hc'2⟩ := Finset.mem_Icc.mp hc'
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdf1 hc'1, ?_⟩, dvd_mul_right d_f c'⟩
            have h1 : (c' : ℝ) ≤ 3 * (C_s / (d_f : ℝ)) :=
              (by exact_mod_cast hc'2 : (c' : ℝ) ≤ (⌊3 * (C_s / (d_f : ℝ))⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            refine Nat.le_floor ?_; push_cast
            calc (d_f : ℝ) * (c' : ℝ) ≤ (d_f : ℝ) * (3 * (C_s / (d_f : ℝ))) := mul_le_mul_of_nonneg_left h1 hdf_pos.le
              _ = 3 * C_s := by field_simp [hdf_pos.ne']
          · intro c₁ _ c₂ _ h; exact mul_left_cancel₀ (by omega : d_f ≠ 0) h
          · intro c hc
            obtain ⟨hcI, hdvd⟩ := Finset.mem_filter.mp hc
            obtain ⟨c', rfl⟩ := hdvd
            have hc'1 : 1 ≤ c' := by
              by_contra h; push Not at h
              have hc'0 : c' = 0 := by omega
              rw [hc'0, mul_zero] at hcI; simp at hcI
            refine ⟨c', Finset.mem_Icc.mpr ⟨hc'1, ?_⟩, rfl⟩
            have h1 : ((d_f * c' : ℕ) : ℝ) ≤ 3 * C_s :=
              (by exact_mod_cast (Finset.mem_Icc.mp hcI).2 : ((d_f * c' : ℕ) : ℝ) ≤ (⌊3 * C_s⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            refine Nat.le_floor ?_
            push_cast at h1; rw [← mul_div_assoc, le_div_iff₀ hdf_pos]; linarith only [h1]
        rw [hc_bij]
        refine Finset.sum_congr rfl fun c' hc' => ?_
        -- Reindex `f = d_f * f₁` (`f₁ ∈ (Icc 1 ⌊2 * F'⌋₊).filter Odd`, extra terms have `dispPhiTightS = 0`)!
        have hf_bij :
            (∑ f ∈ ((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).filter (d_f ∣ ·), G (d_f * c') f) =
            ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, G (d_f * c') (d_f * f₁) := by
          have hsub_f1 : ((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).filter (fun f₁ => d_f * f₁ ≤ ⌊2 * F'⌋₊) ⊆
              (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd := Finset.filter_subset _ _
          rw [← Finset.sum_subset hsub_f1]
          · symm
            refine Finset.sum_bij (fun f₁ _ => d_f * f₁) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro f₁ hf₁
              obtain ⟨hf₁m, hle⟩ := Finset.mem_filter.mp hf₁
              obtain ⟨hf₁I, hf₁o⟩ := Finset.mem_filter.mp hf₁m
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdf1 (Finset.mem_Icc.mp hf₁I).1, hle⟩,
                hdf_odd.mul hf₁o⟩, dvd_mul_right d_f f₁⟩
            · intro f₁ _ f₂ _ h; exact mul_left_cancel₀ (by omega : d_f ≠ 0) h
            · intro f hf
              obtain ⟨hfm, hdvd⟩ := Finset.mem_filter.mp hf
              obtain ⟨hfI, hfo⟩ := Finset.mem_filter.mp hfm
              obtain ⟨f₁, rfl⟩ := hdvd
              have hf₁_pos : 1 ≤ f₁ := by
                by_contra h; push Not at h
                have hf₁0 : f₁ = 0 := by omega
                rw [hf₁0, mul_zero] at hfI; simp at hfI
              refine ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf₁_pos,
                (Nat.le_mul_of_pos_left f₁ hdf1).trans (Finset.mem_Icc.mp hfI).2⟩, hfo.of_dvd_nat (dvd_mul_left f₁ d_f)⟩,
                (Finset.mem_Icc.mp hfI).2⟩, rfl⟩
          · intro f₁ hf₁ hnot
            have hgt : ⌊2 * F'⌋₊ < d_f * f₁ := by
              by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hf₁, hle⟩)
            have h2F : 2 * F' < ((d_f * f₁ : ℕ) : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
            have hdisp0 : dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') = 0 := by
              rw [dispPhiTightS_apply, dispPhiTight_eq_zero_of_not_mem (fun hm => by
                have := (div_le_iff₀ hF'_pos).mp hm.2; linarith only [this, h2F]), Complex.ofReal_zero]
            dsimp only [G]
            refine Finset.sum_eq_zero fun p _ => ?_
            split_ifs
            · rw [hdisp0, mul_zero, zero_mul, zero_mul]
            · rfl
        rw [hf_bij]
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        -- Filter `Pairs` by `(p.1 * p.2).Coprime d_f` (implied by `(g₁ * p.1 * p.2).Coprime (d_f * c')`)!
        dsimp only [G]
        rw [← Finset.sum_subset (Finset.filter_subset (fun p => (p.1 * p.2).Coprime d_f) Pairs)]
        intro p hp hnot
        have hnc : ¬ ((g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0) := fun hc => by
          apply hnot; refine Finset.mem_filter.mpr ⟨hp, ?_⟩
          have h1 := hc.1.coprime_dvd_right (dvd_mul_right d_f c')
          exact h1.coprime_dvd_left ⟨g₁, by ring⟩
        exact dite_eq_right hnc
      · intro d_f hdf hnot
        have hnc_g1 : ¬ g₁.Coprime d_f := fun hc =>
          hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hdf).1, (Finset.mem_filter.mp hdf).2, hc⟩)
        have hzero : ∀ c ∈ (Finset.Icc 1 ⌊3 * C_s⌋₊).filter (d_f ∣ ·), ∀ f, G c f = 0 := fun c hc f => by
          have hdc : d_f ∣ c := (Finset.mem_filter.mp hc).2
          dsimp only [G]
          refine Finset.sum_eq_zero fun p _ => dite_eq_right fun hcop =>
            hnc_g1 ((hcop.1.coprime_dvd_right hdc).coprime_dvd_left ⟨p.1 * p.2, by ring⟩)
        rw [Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun f _ => hzero c hc f, mul_zero]
    rw [hstep1]
    refine Finset.sum_congr rfl fun d_f hdf => ?_
    congr 1
    have hdf1 : 1 ≤ d_f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdf).1).1
    have hdf_pos : (0 : ℝ) < (d_f : ℝ) := by positivity
    set C_arg : ℝ := C_s / (d_f : ℝ)
    set Pairs_df := Pairs.filter (fun p => (p.1 * p.2).Coprime d_f)
    -- Apply `mellinSep_j_c_identity` to every `(c', f₁, p, j, k_n, n)` term and pull `∫ ξ` outside all finite sums!
    have hpull_kn :
        (∑ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            ∑ p ∈ Pairs_df,
              if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
                letI : NeZero (d_f * c') := ⟨hcop.2⟩
                w_p p *
                (((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                      ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                        (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c'))))
              else 0) =
        ∑ k_n ∈ K_n,
          ∑ p ∈ Pairs_df,
            ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  ∑ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
                    if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
                      letI : NeZero (d_f * c') := ⟨hcop.2⟩
                      (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
                        ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                          ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                          dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                          (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                          bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                          (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                            kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                              ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                                (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                            (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
                    else 0 := by
      have hterm_mellin : ∀ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊, ∀ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∀ p ∈ Pairs_df,
            (if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
              letI : NeZero (d_f * c') := ⟨hcop.2⟩
              w_p p *
              (((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c'))))
            else 0) =
            ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
              if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
                letI : NeZero (d_f * c') := ⟨hcop.2⟩
                (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
                  ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                    ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                    dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                    (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                      kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                        ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                          (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                      (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
              else 0 := by
        intro c' hc' f₁ _ p hp
        have hc'1 : 1 ≤ c' := (Finset.mem_Icc.mp hc').1
        have hpr := hPairs p (Finset.mem_filter.mp hp).1
        by_cases hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0
        · rw [dite_eq_left hcop]
          simp_rw [dite_eq_left hcop]
          have : NeZero (d_f * c') := ⟨hcop.2⟩
          rw [Finset.mul_sum]
          -- Swap `k_n` outside `j`!
          have hsw_j :
              (∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
                w_p p *
                (((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
                (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                    bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                    kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                      ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                        (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))))) =
              ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                w_p p * dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                  ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                    (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) *
                ((((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                  dyadPart k_j (j : ℝ)) := by
            have h1 : ∀ j : ℕ,
                w_p p * (((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
                  dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') * (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
                  (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                      bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                      kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                        ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                          (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c'))))) =
                ∑ k_n ∈ K_n, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
                  w_p p * dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                  (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) *
                  bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) *
                  ((((C_s / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) * dispPhiS (((d_f * c' : ℕ) : ℝ) / C_s)) *
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ)) *
                    dyadPart k_j (j : ℝ)) := fun j => by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k_n _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by ring
            simp_rw [h1]; exact Finset.sum_comm
          rw [hsw_j]
          refine Finset.sum_congr rfl fun k_n _ => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun n _ => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hm := mellinSep_j_c_identity (A_scale := (K₁ : ℝ)) (C_s := C_s) (k_j := k_j) (j := j)
            (c := d_f * c') (ε_j := (s_j : ℝ)) hCs_pos hj1 (Nat.mul_pos hdf1 hc'1)
          rw [hm, mul_left_comm _ (4 : ℂ), mul_assoc (4 : ℂ)]
          congr 1
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          have hrat : ((d_f * c' : ℕ) : ℝ) / C_s = (c' : ℝ) / C_arg := by
            unfold C_arg; push_cast; field_simp [hdf_pos.ne', hCs_pos.ne']
          have hsr1 : Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hg1_1 (hU1.trans hpr.1)) (hU1.trans hpr.2.2.1))).ne'
          have hsr2 : Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hdfc_ne : ((d_f * c' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hdf1 hc'1).ne'
          have hK_eq : (((K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) : ℝ) : ℂ) =
              (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
                ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) /
                ((((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) : ℝ) : ℂ) := by
            have hR : (K₁ : ℝ) / ((d_f * c' : ℕ) : ℝ) =
                ((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2)) *
                  (Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2)) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ)) := by
              field_simp [hsr1, hsr2, hdfc_ne]
            exact_mod_cast hR
          dsimp only [y_j, M_j]; rw [hrat, neg_neg, hK_eq]; simp only [Complex.ofReal_mul]; ring
        · rw [dite_eq_right hcop]
          exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => dite_eq_right hcop).symm
      -- Swap `c', f₁, p` inside `(k_n, p, f₁, j, n, c')`!
      have hrew := Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl fun f₁ hf₁ =>
        Finset.sum_congr rfl fun p hp => hterm_mellin c' hc' f₁ hf₁ p hp
      rw [hrew]
      let T (k_n : ℕ) (p : ℕ × ℕ) (f₁ j n c' : ℕ) : ℂ :=
        if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
          letI : NeZero (d_f * c') := ⟨hcop.2⟩
          (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
            ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                  ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                    (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
        else 0
      change (∑ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊, ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∑ p ∈ Pairs_df, ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          T k_n p f₁ j n c') =
        ∑ k_n ∈ K_n, ∑ p ∈ Pairs_df, ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
            ∑ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊, T k_n p f₁ j n c'
      have s1 : ∀ c' f₁, (∑ p ∈ Pairs_df, ∑ k_n ∈ K_n, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n c') =
          ∑ k_n ∈ K_n, ∑ p ∈ Pairs_df, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n c' :=
        fun _ _ => Finset.sum_comm
      simp_rw [s1]
      have s2 : ∀ c', (∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ k_n ∈ K_n, ∑ p ∈ Pairs_df,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n c') =
          ∑ k_n ∈ K_n, ∑ p ∈ Pairs_df, ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊, T k_n p f₁ j n c' := fun c' => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_n _ => Finset.sum_comm
      simp_rw [s2]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k_n _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hpull_kn]
    refine Finset.sum_congr rfl fun k_n _ => ?_
    -- Pull `(4 : ℂ) * (K₁ * √(g₁ (4 U₀)²))` and `∫ ξ` outside `(p, f₁, j, n, c')` using `integral_finset_sum_E`!
    have hint_term : ∀ p ∈ Pairs_df, ∀ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∀ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
        ∀ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          Integrable (fun ξ : ℝ =>
            if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
              letI : NeZero (d_f * c') := ⟨hcop.2⟩
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
            else 0) := by
      intro p _ f₁ _ j _ n _ c' _
      by_cases hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0
      · simp_rw [dite_eq_left hcop]
        have : NeZero (d_f * c') := ⟨hcop.2⟩
        let constA : ℂ :=
          (w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
          dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') * dyadPartInv k_j (j : ℝ) *
          bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
          (dispPhiS ((c' : ℝ) / C_arg) *
            kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
              ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
            (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ)))
        have hcont : Continuous (fun ξ : ℝ =>
            𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                  ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                    (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))) := by
          have hcF : Continuous (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ) := by
            have heq : (fun ξ : ℝ => 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ) = (𝓕 (mellinSepInvS32 y_j) : 𝓢(ℝ, ℂ)) :=
              funext fun ξ => (SchwartzMap.fourier_coe (mellinSepInvS32 y_j)).symm ▸ rfl
            rw [heq]; exact (𝓕 (mellinSepInvS32 y_j)).continuous
          have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log 4)) := by unfold crossCuspExp; fun_prop
          have hc2 : Continuous (fun ξ : ℝ => crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) := by unfold crossCuspExp; fun_prop
          have hc3 : Continuous (fun ξ : ℝ => crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg))) := by unfold crossCuspExp; fun_prop
          exact (hcF.mul hc1).mul ((((continuous_const.mul (continuous_const.mul hc2)).mul continuous_const).mul
            (((continuous_const.mul hc3).mul continuous_const).div_const _)))
        refine (integrable_inv_one_add_sq.const_mul (2 * C_sep2 * ‖constA‖)).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun ξ => ?_)
        have heq_norm :
            ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
              ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                  ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                    (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))‖ =
            ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ‖ * ‖constA‖ := by
          have hmul :
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ)))) =
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * constA *
                (crossCuspExp (ξ * Real.log 4) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)) *
                  crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg))) := by
            dsimp only [constA]; ring
          have hcr : ‖crossCuspExp (ξ * Real.log 4) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j)) *
              crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg))‖ = 1 := by
            rw [norm_mul, norm_mul, crossCuspExp_norm, crossCuspExp_norm, crossCuspExp_norm, mul_one, mul_one]
          rw [hmul, norm_mul, norm_mul, hcr, mul_one]
        rw [heq_norm]
        have hsq : 1 + ξ ^ 2 ≤ 2 * (1 + |ξ|) ^ 2 := by
          have : 0 ≤ |ξ| := abs_nonneg ξ
          have h2 : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
          nlinarith only [this, h2]
        have hinv : (1 + |ξ|) ^ 2 ≥ (1 + ξ ^ 2) / 2 := by linarith only [hsq]
        have h1 : ‖𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ‖ ≤ 2 * C_sep2 * (1 + ξ ^ 2)⁻¹ := by
          calc _ ≤ C_sep2 / (1 + |ξ|) ^ 2 := hSep2 y_j ξ
            _ ≤ C_sep2 / ((1 + ξ ^ 2) / 2) := div_le_div_of_nonneg_left hCsep2_pos.le (by positivity) hinv
            _ = 2 * C_sep2 * (1 + ξ ^ 2)⁻¹ := by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg constA)).trans_eq (by ring)
      · simp_rw [dite_eq_right hcop]; exact integrable_zero _ _ _
    have hpull_c : ∀ p ∈ Pairs_df, ∀ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∀ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
        (∑ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
            letI : NeZero (d_f * c') := ⟨hcop.2⟩
            (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
              ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
          else 0) =
        (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
          ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n)) := by
      intro p hp f₁ hf₁ j hj n hn
      have h1 : ∀ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
          (if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
            letI : NeZero (d_f * c') := ⟨hcop.2⟩
            (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
              ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
          else 0) =
          (4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
            ∫ ξ : ℝ, (if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
              letI : NeZero (d_f * c') := ⟨hcop.2⟩
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
            else 0) := fun c' _ => by
        by_cases hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0
        · simp_rw [dite_eq_left hcop]
        · simp_rw [dite_eq_right hcop, integral_zero, mul_zero]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
        ← integral_finset_sum_E _ fun c' hc' => hint_term p hp f₁ hf₁ j hj n hn c' hc']
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; unfold geomDisp; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      by_cases hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0
      · rw [dite_eq_left hcop, dite_eq_left hcop]; simp only [Complex.ofReal_mul]
      · rw [dite_eq_right hcop, dite_eq_right hcop, mul_zero, mul_zero]
    have hint_pfn : ∀ p ∈ Pairs_df, ∀ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∀ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∀ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
        Integrable (fun ξ : ℝ =>
          𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n))) := by
      intro p hp f₁ hf₁ j hj n hn
      have heq : (fun ξ : ℝ =>
          𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n))) =
          fun ξ => ∑ c' ∈ Finset.Icc 1 ⌊3 * C_arg⌋₊,
            if hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0 then
              letI : NeZero (d_f * c') := ⟨hcop.2⟩
              𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
                ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
                dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
                (dispPhiS ((c' : ℝ) / C_arg) * crossCuspExp (-(-ξ) * Real.log ((c' : ℝ) / C_arg)) *
                  kloostermanSum (d_f * c') (((d_f * f₁ * j : ℕ) : ZMod (d_f * c')))
                    ((↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod (d_f * c')) *
                      (((s_j * s_a : ℤ) : ZMod (d_f * c')) * ((2 ^ (v_a + v_f) * n : ℕ) : ZMod (d_f * c')))) /
                  (((d_f * c' : ℕ) : ℝ) * Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ))))
            else 0 := by
        funext ξ; unfold geomDisp; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => ?_
        by_cases hcop : (g₁ * p.1 * p.2).Coprime (d_f * c') ∧ d_f * c' ≠ 0
        · rw [dite_eq_left hcop, dite_eq_left hcop]; simp only [Complex.ofReal_mul]
        · rw [dite_eq_right hcop, dite_eq_right hcop, mul_zero, mul_zero]
      rw [heq]; exact integrable_finset_sum_E _ fun c' hc' => hint_term p hp f₁ hf₁ j hj n hn c' hc'
    have hstep2 := Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun f₁ hf₁ =>
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun n hn => hpull_c p hp f₁ hf₁ j hj n hn
    rw [hstep2]
    simp_rw [← Finset.mul_sum]
    congr 1
    have hswap_in : ∀ p ∈ Pairs_df,
        (∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n))) =
        ∫ ξ : ℝ, ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n)) := by
      intro p hp
      rw [integral_finset_sum_E _ fun f₁ hf₁ =>
        integrable_finset_sum_E _ fun j hj =>
          integrable_finset_sum_E _ fun n hn => hint_pfn p hp f₁ hf₁ j hj n hn]
      refine Finset.sum_congr rfl fun f₁ hf₁ => ?_
      rw [integral_finset_sum_E _ fun j hj =>
        integrable_finset_sum_E _ fun n hn => hint_pfn p hp f₁ hf₁ j hj n hn]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (integral_finset_sum_E _ fun n hn => hint_pfn p hp f₁ hf₁ j hj n hn).symm
    rw [Finset.sum_congr rfl hswap_in, ← integral_finset_sum_E _ fun p hp =>
      integrable_finset_sum_E _ fun f₁ hf₁ =>
        integrable_finset_sum_E _ fun j hj =>
          integrable_finset_sum_E _ fun n hn => hint_pfn p hp f₁ hf₁ j hj n hn]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h1 : ∀ p,
        (∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
          𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n))) =
        𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
          ((w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
            ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊, ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) C_arg (-ξ) (d_f * f₁ * j) (2 ^ (v_a + v_f) * n)) := fun p => by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
  -- Apply `case1_kuz_shell_bound` to every `(d_f, k_n)` shell and sum!
  rw [hdecomp]
  have hKn_card : (K_n.card : ℝ) ≤ 16 * Real.log (X : ℝ) := by
    have hU_le : (U₀ : ℝ) ≤ 4 * (X : ℝ) := by
      have hR_le : (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
        have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
        have h2 := h1.trans (hDR_hi.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
        push_cast at h2; exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans h2
      exact hU_hi.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hg1_1)).trans (by linarith only [hR_le]))
    have ha_leX : (a_odd : ℝ) ≤ (X : ℝ) ^ (2:ℕ) := by
      refine (Nat.cast_le.mpr haodd_le).trans (ha_bound.trans ?_)
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have harg_le : ((16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (7 : ℕ) := by
      have hDR_le : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
        have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
        have h2 := h1.trans (hDR_hi.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
        push_cast at h2; exact h2
      have hR_le : (R₁ : ℝ) ≤ 2 * (X : ℝ) :=
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_le
      have hXeps : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
      have hB3 : B ≤ 64 * (X : ℝ) ^ (3 : ℕ) := by
        have h1 : B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
          refine hB_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hM₁)) (by norm_num)) (by positivity))
            |>.trans_eq (by ring)
        have h2 : (D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ) ≤ 4 * (X : ℝ) ^ (2 : ℕ) := by
          calc _ ≤ (2 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul hDR_le hR_le (by positivity) (by positivity)
            _ = 4 * (X : ℝ) ^ (2 : ℕ) := by ring
        calc B ≤ 16 * (4 * (X : ℝ) ^ (2 : ℕ)) * (X : ℝ) :=
              h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hXeps (by positivity) (by positivity))
          _ = 64 * (X : ℝ) ^ (3 : ℕ) := by ring
      have hfl : (⌊2 * B⌋₊ : ℝ) ≤ 128 * (X : ℝ) ^ (3 : ℕ) := (Nat.floor_le (by positivity)).trans (by linarith only [hB3])
      have hXbig := hX_a
      push_cast
      calc (16 : ℝ) * (a_odd : ℝ) * (⌊2 * B⌋₊ : ℝ) * (U₀ : ℝ) + 1
          ≤ 16 * (X : ℝ)^2 * (128 * (X : ℝ) ^ (3 : ℕ)) * (4 * (X : ℝ)) + 1 := by gcongr
        _ = 8192 * (X : ℝ) ^ (6 : ℕ) + 1 := by ring
        _ ≤ 10000 * (X : ℝ) ^ (6 : ℕ) := by
            have : (1 : ℝ) ≤ (X : ℝ) ^ (6 : ℕ) := one_le_pow₀ hX1; linarith only [this]
        _ ≤ (X : ℝ) * (X : ℝ) ^ (6 : ℕ) := mul_le_mul_of_nonneg_right hXbig (by positivity)
        _ = (X : ℝ) ^ (7 : ℕ) := by ring
    have hlog_bd : (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) : ℝ) ≤ 12 * Real.log (X : ℝ) := by
      have hp : (2 : ℝ) ^ Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) ≤ (X : ℝ) ^ (7 : ℕ) :=
        ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
          (2 : ℝ) ^ Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) ≤ ((16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1 : ℕ) : ℝ))).trans harg_le
      have hlg := Real.log_le_log (by positivity) hp
      rw [Real.log_pow, Real.log_pow] at hlg; push_cast at hlg
      have hln2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [hlg, hln2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1))]
    have hc1 : K_n.card ≤ Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) + 2 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hcR : (K_n.card : ℝ) ≤ (Nat.log 2 (16 * a_odd * ⌊2 * B⌋₊ * U₀ + 1) : ℝ) + 2 := by exact_mod_cast hc1
    linarith only [hcR, hlog_bd, hlX_2000]
  have hsum_df_inv : (∑ d_f ∈ D_f_set, (1 / (d_f : ℝ))) ≤ 4 * Real.log (X : ℝ) := by
    have hfl_ge1 : 1 ≤ ⌊2 * F'⌋₊ := Nat.le_floor (by push_cast; linarith only [hF'])
    have hsub : D_f_set ⊆ Finset.Icc 1 ⌊2 * F'⌋₊ := Finset.filter_subset _ _
    have h1 : (∑ d_f ∈ D_f_set, (1 / (d_f : ℝ))) ≤ 1 + Real.log (⌊2 * F'⌋₊ : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_Icc_le_one_add_log hfl_ge1)
    have h2F_le : (⌊2 * F'⌋₊ : ℝ) ≤ 8 * (X : ℝ) := by
      have hF_le : F' ≤ 4 * (K₁ : ℝ) :=
        ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hvF).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01))
      have hK_leX : (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hK.trans ((Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi))
      exact (Nat.floor_le (by positivity)).trans (by linarith only [hF_le, hK_leX])
    have hlg : Real.log (⌊2 * F'⌋₊ : ℝ) ≤ Real.log 8 + Real.log (X : ℝ) := by
      have := Real.log_le_log (by exact_mod_cast hfl_ge1) h2F_le
      rwa [Real.log_mul (by norm_num) hXpos.ne'] at this
    have hlog8 : Real.log 8 ≤ 3 := by
      have : (8 : ℝ) ≤ Real.exp 3 := by
        have := Real.exp_one_gt_d9
        have h2 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 3
        rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
      rw [← Real.log_exp 3]; exact Real.log_le_log (by norm_num) this
    linarith only [h1, hlg, hlog8, hlX_2000]
  have hper_df_kn : ∀ d_f ∈ D_f_set, ∀ k_n ∈ K_n,
      ‖(4 : ℂ) * (((K₁ : ℝ) * Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
          (∑ p ∈ Pairs.filter (fun p => (p.1 * p.2).Coprime d_f),
            (w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)) *
            ∑ f₁ ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_n⌋₊,
              dispPhiTightS (((d_f * f₁ : ℕ) : ℝ) / F') *
              (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
              bilDiffCoeff dyadBumpC W₁ W₂ B ((2 : ℝ) ^ k_n) 0 0 a_odd p.1 p.2 n *
              geomDisp (g₁ * p.1 * p.2) d_f (s_j * s_a) (C_s / (d_f : ℝ)) (-ξ)
                (d_f * f₁ * j) (2 ^ (v_a + v_f) * n))‖ ≤
      4 * C_c1 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
        (X : ℝ) ^ (-(ε / 2)) * (1 / (d_f : ℝ)) := by
    intro d_f hdf k_n hkn
    have hdf1 : 1 ≤ d_f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdf).1).1
    have hdf_odd : Odd d_f := (Finset.mem_filter.mp hdf).2.1
    have hcop_gd : g₁.Coprime d_f := (Finset.mem_filter.mp hdf).2.2
    have hdf_F : (d_f : ℝ) ≤ 2 * F' :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hdf).1).2 : (d_f : ℝ) ≤ (⌊2 * F'⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hN0_hi : (2 : ℝ) ^ k_n ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ) := (Finset.mem_filter.mp hkn).2
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hwp_sc : ∀ p ∈ Pairs.filter (fun p => (p.1 * p.2).Coprime d_f),
        ‖w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hpr := hPairs p hpP
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hrat_le1 : Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        refine Real.sqrt_le_sqrt ?_; push_cast
        have h1 : (p.1 : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hpr.2.1
        have h2 : (p.2 : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hpr.2.2.2.1
        calc (g₁ : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) = (g₁ : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) := by ring
          _ ≤ (g₁ : ℝ) * ((4 * (U₀ : ℝ)) * (4 * (U₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
          _ = (g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2 := by ring
      exact (mul_le_mul (hwp p hpP) hrat_le1 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have hbd := hC1 X hX_c1 a ha ha_bound M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
      hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
      g d₀ g₁ d_f v_a v_f a_odd U₀ k_j
      hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R hdf1 hdf_odd hcop_gd
      haodd1 haodd_le hva_eq hU1 hU_lo hU_hi
      C_s F' B ((2 : ℝ) ^ k_n) y_j Kw
      hCs_lo hCs_hi hF' hdf_F hvF hB1 hB_hi hMj_hi (one_le_pow₀ (by norm_num)) hN0_hi hKw
      (Pairs.filter (fun p => (p.1 * p.2).Coprime d_f))
      (fun p hp => by
        have hpr := hPairs p (Finset.mem_filter.mp hp).1
        exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1,
          hpr.2.2.2.2.2.2, (Finset.mem_filter.mp hp).2⟩)
      (fun _ => s_j * s_a) (fun _ _ => by rw [abs_mul, hsj, hsa, mul_one])
      (fun p => w_p p * ((Real.sqrt ((g₁ * p.1 * p.2 : ℕ) : ℝ) / Real.sqrt ((g₁ : ℝ) * (4 * (U₀ : ℝ)) ^ 2) : ℝ) : ℂ))
      hwp_sc W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
    dsimp only at hbd
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  calc ‖∑ d_f ∈ D_f_set, ((ArithmeticFunction.moebius d_f : ℤ) : ℂ) * ∑ k_n ∈ K_n, _‖
      ≤ ∑ d_f ∈ D_f_set, ∑ k_n ∈ K_n,
          4 * C_c1 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2)) * (1 / (d_f : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_f hdf => ?_)
        rw [norm_mul]
        have hμ : ‖((ArithmeticFunction.moebius d_f : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have : |(ArithmeticFunction.moebius d_f : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
          exact_mod_cast this
        refine (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans ?_
        rw [one_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k_n hkn => hper_df_kn d_f hdf k_n hkn)
    _ = (K_n.card : ℝ) * (∑ d_f ∈ D_f_set, (1 / (d_f : ℝ))) *
          (4 * C_c1 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2))) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d_f _ => by ring
    _ ≤ (16 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
          (4 * C_c1 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
            (X : ℝ) ^ (-(ε / 2))) := by
        gcongr
    _ ≤ (1024 * C_c1) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
          (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2)) := by
        have hfac : 0 ≤ C_c1 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
            (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2)) := by positivity
        nlinarith only [hfac]

end
end Bfi47
