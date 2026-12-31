import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2Prep
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from BfiDispS3 in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Complete proof of `stage1S3Bfi - stage1M3Bfi` bound (`≤ (1/16) * (M₁ K₁² / D₁) * X^(-ε/40)`)
for normalized `‖β k‖ ≤ 1`, `|γr r| ≤ 1`, valid all the way up to `K₂ ≤ 16 * X^(1/2)`! -/
theorem moving_stage1S3Bfi_sub_M3_bound {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (X₀ : ℝ), Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (a : ℤ) (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β -
              stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
              (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
  obtain ⟨C_p, hC_p, hPois⟩ := exists_uniform_poisson_Icc_modEq_error_bfi
  let η : ℝ := ε / 2000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  let Cconst : ℝ := 16 * 80 * 256 * C_p * Cdiv ^ 4 * (4 : ℝ) ^ (4 * η)
  have hCconst_pos : 0 < Cconst := by positivity
  let X₀ : ℝ := max (Real.exp 2000) (max (Cconst ^ (⌈40 / ε⌉₊ + 1)) 2)
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX a M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ _hM _hM₂ hK₁ hK hK₂ hK_hi hMK_lo
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
    β γr hβ1 hγr Dset Rset
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hX_C : Cconst ^ (⌈40 / ε⌉₊ + 1) ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  -- Rewrite `stage1S3Bfi - stage1M3Bfi` term-by-term over `(d, r₁, r₂, k₁, k₂)`.
  have hdiff_eq : stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β -
      stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
      ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                     ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
               (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ((Nat.totient (d * r₁ * r₂) : ℂ) /
                  ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ)))) := by
    unfold stage1S3Bfi stage1M3Bfi
    have hM3_push : ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) *
            (((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hM3_push]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem := Finset.mem_filter.mp hd
    have hda : d.Coprime a.natAbs := hd_mem.2.2
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1.trans' hD₁
    refine Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have hr₁_pos : 1 ≤ r₁ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).1
    have hr₂_pos : 1 ≤ r₂ := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).1
    have hpref : (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
        ((((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ)))) =
        (((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ))) *
        ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ((Nat.totient (d * r₁ * r₂) : ℂ) / ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ)))) := by
      have htot := totient_mul_mul_gcd_eq d r₁ r₂
      have htotC : (Nat.totient (d * r₁ * r₂) : ℂ) * (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ) =
          (Nat.gcd r₁ r₂ : ℂ) * (Nat.totient (d * r₁) : ℂ) * (Nat.totient (d * r₂) : ℂ) := by exact_mod_cast htot
      have hpd : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
      have hpdr1 : (Nat.totient (d * r₁) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (by omega) hr₁_pos)).ne'
      have hpdr2 : (Nat.totient (d * r₂) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (by omega) hr₂_pos)).ne'
      have hpdg : (Nat.totient (d * Nat.gcd r₁ r₂) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left r₂ hr₁_pos))).ne'
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hr1C : (r₁ : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₁ ≠ 0)
      have hr2C : (r₂ : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₂ ≠ 0)
      push_cast; field_simp [hpd, hpdr1, hpdr2, hpdg, hdC, hr1C, hr2C]
      linear_combination (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * (γr r₁ : ℂ) * (γr r₂ : ℂ) * htotC.symm
    have hS3_filt : (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) =
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                   ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk1 : k₁.Coprime (d * r₁)
      · rw [ite_eq_left hk1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime (d * r₂) ∧ k₁ % d = k₂ % d
        · rw [ite_eq_left hk2]
        · rw [ite_eq_right hk2]
          suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
              if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                 ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨hm1, _, hm2, hmr2⟩ => hk2 ?_
          have hkd2 : k₂.Coprime d := (coprime_of_dvd_sub_int hda hm2).1
          have hmd : m.Coprime d := (coprime_of_dvd_sub_int hda hm1).2
          have hkr2 : k₂.Coprime r₂ := hmr2.coprime_dvd_left (dvd_mul_left k₂ m)
          have hmod_eq : k₁ % d = k₂ % d := by
            have hmZ : ((m * k₁ : ℕ) : ℤ) ≡ ((m * k₂ : ℕ) : ℤ) [ZMOD d] :=
              (dvd_sub_iff_modEqZ.mp hm1).trans (dvd_sub_iff_modEqZ.mp hm2).symm
            exact Nat.ModEq.cancel_left_of_coprime hmd.symm (Int.natCast_modEq_iff.mp hmZ)
          exact ⟨hkd2.mul_right hkr2, hmod_eq⟩
      · rw [ite_eq_right hk1]
        refine Finset.sum_eq_zero fun k₂ _ => ?_
        suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
            if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
               ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨hm1, hmr1, _, _⟩ => hk1 ?_
        exact (coprime_of_dvd_sub_int hda hm1).1.mul_right (hmr1.coprime_dvd_left (dvd_mul_left k₁ m))
    have hM3_filt : (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
          if k₁ % d = k₂ % d then β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) := by
      refine Finset.sum_congr rfl fun k₁ _ => by rw [← Finset.sum_filter, Finset.filter_filter]
    rw [hS3_filt, hM3_filt, ← mul_assoc ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0), hpref,
      mul_assoc _ ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * _), ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  rw [hdiff_eq]
  have hD_le_K : D₂ ≤ K₁ := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 10) := Real.one_le_rpow hX1 (by positivity)
    exact_mod_cast hD_hi.trans (div_le_self hK₁_pos.le h1)
  have hR₂_le_2X : (R₂ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    have hD2_1 : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast (hD₁.trans hD)
    push_cast at h1; nlinarith only [h1, hD2_1, Nat.cast_nonneg (α := ℝ) R₂]
  have hterm_bd : ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
          ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
            β k₁ * starRingEnd ℂ (β k₂) *
              ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                     ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
               (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ((Nat.totient (d * r₁ * r₂) : ℂ) /
                  ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
      80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 := by
    have hbound_d : ∀ d ∈ Dset,
        ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
                 (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  ((Nat.totient (d * r₁ * r₂) : ℂ) /
                    ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
        40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) := by
      intro d hd
      have hd_mem := Finset.mem_filter.mp hd
      have hd_icc := Finset.mem_Icc.mp hd_mem.1
      have hd1 : 1 ≤ d := hD₁.trans hd_icc.1
      have hda : d.Coprime a.natAbs := hd_mem.2.2
      have hd_le_K : d ≤ K₁ := hd_icc.2.trans hD_le_K
      have hcard_k2 : ∀ k₁ : ℕ,
          (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤ 4 * (K₁ : ℝ) / (d : ℝ) := by
        intro k₁
        have hsub : (Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d) ⊆
            (Finset.Icc 1 (2 * K₁)).filter (fun k : ℕ => (d : ℤ) ∣ (((k * 1 : ℕ) : ℤ) - (k₁ : ℤ))) := by
          intro k hk
          obtain ⟨hkI, hkm⟩ := Finset.mem_filter.mp hk
          have hkI' := Finset.mem_Icc.mp hkI
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [mul_one, dvd_sub_iff_modEqZ, Int.natCast_modEq_iff]
          exact hkm.symm
        have hc := card_Icc_mul_dvd_sub_le (a := (k₁ : ℤ)) (k := 1) (R := 2 * K₁) hd1 (Nat.coprime_one_left d)
        have hle : ((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card ≤ 2 * K₁ / d + 1 :=
          (Finset.card_le_card hsub).trans hc
        have hdiv : ((2 * K₁ / d : ℕ) : ℝ) ≤ (2 * (K₁ : ℝ)) / (d : ℝ) := by
          have := Nat.cast_div_le (α := ℝ) (m := 2 * K₁) (n := d); push_cast at this; exact this
        have h1d : (1 : ℝ) ≤ (K₁ : ℝ) / (d : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hd_le_K)
        have hcast : (((Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d)).card : ℝ) ≤
            ((2 * K₁ / d : ℕ) : ℝ) + 1 := by exact_mod_cast hle
        have hnn : (0 : ℝ) ≤ (K₁ : ℝ) / (d : ℝ) := by positivity
        linarith only [hcast, hdiv, h1d, hnn,
          show (2 * (K₁ : ℝ)) / (d : ℝ) + (K₁ : ℝ) / (d : ℝ) = 3 * ((K₁ : ℝ) / (d : ℝ)) by ring,
          show 4 * (K₁ : ℝ) / (d : ℝ) = 4 * ((K₁ : ℝ) / (d : ℝ)) by ring]
      have hcard_k1 : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
        have hle : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
        exact_mod_cast hle
      have hR_card : (Rset.card : ℝ) ≤ 2 * (R₁ : ℝ) := by
        have hle : Rset.card ≤ 2 * R₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hle
      have hr_each : ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
          ‖((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)) *
            ((Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
                 (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  ((Nat.totient (d * r₁ * r₂) : ℂ) /
                    ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
          10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by
        intro r₁ hr₁ r₂ hr₂
        have hr₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1
        have hr₁_pos : 1 ≤ r₁ := hR₁.trans hr₁_icc.1
        have hr₂_pos : 1 ≤ r₂ := hR₁.trans hr₂_icc.1
        have hr₁_hi : (r₁ : ℝ) ≤ 2 * (X : ℝ) := (by exact_mod_cast hr₁_icc.2 : (r₁ : ℝ) ≤ (R₂ : ℝ)).trans hR₂_le_2X
        have hr₂_hi : (r₂ : ℝ) ≤ 2 * (X : ℝ) := (by exact_mod_cast hr₂_icc.2 : (r₂ : ℝ) ≤ (R₂ : ℝ)).trans hR₂_le_2X
        have hτ1 : (r₁.divisors.card : ℝ) ≤ Cdiv * (4 * (X : ℝ)) ^ η :=
          (hDiv r₁ hr₁_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith only [hr₁_hi, hXpos]) hη.le) hCdiv_pos.le)
        have hτ2 : (r₂.divisors.card : ℝ) ≤ Cdiv * (4 * (X : ℝ)) ^ η :=
          (hDiv r₂ hr₂_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith only [hr₂_hi, hXpos]) hη.le) hCdiv_pos.le)
        have hτ12 : ((r₁ * r₂).divisors.card : ℝ) ≤ (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_mul_le r₁ r₂
        have hγ_le : ‖((γr r₁ * γr r₂ : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hφ1 : ‖(Nat.totient d : ℂ) / (Nat.totient (d * r₁) : ℂ)‖ ≤
            (Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ) := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
          exact (totient_ratio_le_divisors_div_bfi hd1 hr₁_pos).trans
            (div_le_div₀ (by positivity) hτ1 hR₁_pos (by exact_mod_cast hr₁_icc.1))
        have hφ2 : ‖(Nat.totient d : ℂ) / (Nat.totient (d * r₂) : ℂ)‖ ≤
            (Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ) := by
          rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
          exact (totient_ratio_le_divisors_div_bfi hd1 hr₂_pos).trans
            (div_le_div₀ (by positivity) hτ2 hR₁_pos (by exact_mod_cast hr₂_icc.1))
        have hsum_k : ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
              β k₁ * starRingEnd ℂ (β k₂) *
                ((∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if ((d : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₁) r₁ ∧
                       ((d : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) ∧ Nat.Coprime (m * k₂) r₂ then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) -
                 (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  ((Nat.totient (d * r₁ * r₂) : ℂ) /
                    ((d : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) * (Nat.totient d : ℂ))))‖ ≤
            8 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2) := by
          have hτ12_bd : ((r₁ * r₂).divisors.card : ℝ) ≤ (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2 := by
            calc _ ≤ (r₁.divisors.card : ℝ) * (r₂.divisors.card : ℝ) := hτ12
              _ ≤ (Cdiv * (4 * (X : ℝ)) ^ η) * (Cdiv * (4 * (X : ℝ)) ^ η) :=
                  mul_le_mul hτ1 hτ2 (by positivity) (by positivity)
              _ = _ := by ring
          calc _ ≤ ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d),
                  (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
                obtain ⟨hk₁I, hk₁c⟩ := Finset.mem_filter.mp hk₁
                obtain ⟨hk₂I, hk₂c, hmod_k⟩ := Finset.mem_filter.mp hk₂
                rw [norm_mul, norm_mul, RCLike.norm_conj]
                have hβ12 : ‖β k₁‖ * ‖β k₂‖ ≤ 1 :=
                  (mul_le_mul (hβ1 k₁ hk₁I) (hβ1 k₂ hk₂I) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                have hin := (stage1S3Bfi_inner_m_bound hC_p hPois hM₁ hd1 hr₁_pos hr₂_pos hda hk₁c hk₂c hmod_k).trans
                  (mul_le_mul_of_nonneg_left hτ12_bd hC_p.le)
                exact (mul_le_mul hβ12 hin (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ ≤ ∑ _k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                (4 * (K₁ : ℝ) / (D₁ : ℝ)) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2) := by
                refine Finset.sum_le_sum fun k₁ _ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hsub : (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂) ∧ k₁ % d = k % d) ⊆
                    (Finset.Icc K₁ K₂).filter (fun k => k₁ % d = k % d) := fun k hk =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.2⟩
                exact ((by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hcard_k2 k₁)).trans
                  (div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hd_icc.1))
            _ ≤ (2 * (K₁ : ℝ)) * ((4 * (K₁ : ℝ) / (D₁ : ℝ)) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ _).trans hcard_k1) (by positivity)
            _ = _ := by ring
        rw [norm_mul, norm_mul, norm_mul]
        have hpow4 : ((4 * (X : ℝ)) ^ η) ^ 4 = (4 * (X : ℝ)) ^ (4 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
        calc _ ≤ 1 * ((Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ)) *
              ((Cdiv * (4 * (X : ℝ)) ^ η) / (R₁ : ℝ)) *
              (8 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) * (C_p * (Cdiv * (4 * (X : ℝ)) ^ η) ^ 2)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hγ_le hφ1 (norm_nonneg _) zero_le_one)
                hφ2 (norm_nonneg _) (by positivity)) hsum_k (norm_nonneg _) (by positivity)
          _ = 8 * C_p * Cdiv ^ 4 * ((4 * (X : ℝ)) ^ η) ^ 4 * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by ring
          _ = 8 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by rw [hpow4]
          _ ≤ 10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have hnn : 0 ≤ C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 := by positivity
              linarith only [hnn]
      calc _ ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => hr_each r₁ hr₁ r₂ hr₂)
        _ = (Rset.card : ℝ) * (Rset.card : ℝ) *
              (10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * (R₁ : ℝ)) * (2 * (R₁ : ℝ)) *
              (10 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / ((R₁ : ℝ) ^ 2 * (D₁ : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hR_card hR_card (by positivity) (by positivity)) (by positivity)
        _ = 40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ) := by
            field_simp [hR₁_pos.ne', hD₁_pos.ne']; ring
    have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have hle : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hle
    calc _ ≤ ∑ _d ∈ Dset, (40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hbound_d)
      _ = (Dset.card : ℝ) * (40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D₁ : ℝ)) * (40 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hD_card (by positivity)
      _ = 80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2 := by
          field_simp [hD₁_pos.ne']; ring
  -- Key ratio `D₁ / M₁ ≤ 256 * X^(-3ε/40)` (works all the way up to `K₁ ≤ 16 X^(1/2)`!):
  have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
  have hM1_lo : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by
    rw [div_le_iff₀ hK₁_pos]; exact_mod_cast hMK_lo
  have hDM_ratio : (D₁ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
    have hD1_hi : (D₁ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) :=
      (by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi
    calc (D₁ : ℝ) / (M₁ : ℝ)
        ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / ((X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ)) :=
          div_le_div₀ (by positivity) hD1_hi (by positivity) hM1_lo
      _ = (K₁ : ℝ) ^ 2 / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40)) := by
          field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
      _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
          rw [← Real.rpow_add hXpos, show ε / 10 + (1 - ε / 40) = 1 + 3 * ε / 40 by ring]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₁_pos.le hK1_hi 2) (by positivity)
      _ = 256 * (X : ℝ) / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]; norm_num
      _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
          rw [mul_div_assoc]; congr 1
          rw [show -(3 * ε / 40) = 1 - (1 + 3 * ε / 40) by ring, Real.rpow_sub hXpos, Real.rpow_one]
  have hC_le_rpow : Cconst ≤ (X : ℝ) ^ (ε / 40) := by
    have hN : (40 : ℝ) / ε ≤ (⌈40 / ε⌉₊ + 1 : ℕ) := by push_cast; linarith [Nat.le_ceil (40 / ε)]
    have hexp_ge : 1 ≤ (ε / 40) * ((⌈40 / ε⌉₊ + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ ε / 40)
      have h1 : (ε / 40) * (40 / ε) = 1 := by field_simp [hε.ne']
      linarith only [this, h1]
    have hpow : Cconst ^ (⌈40 / ε⌉₊ + 1) ≤ ((X : ℝ) ^ (ε / 40)) ^ (⌈40 / ε⌉₊ + 1) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 40)) (⌈40 / ε⌉₊ + 1), ← Real.rpow_mul hXpos.le]
      exact hX_C.trans (by
        calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (X : ℝ) ^ ((ε / 40) * ((⌈40 / ε⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_ge)
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (by positivity) hpow
  have h_final_prod : 16 * 80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * ((D₁ : ℝ) / (M₁ : ℝ)) *
      (X : ℝ) ^ (ε / 40) ≤ 1 := by
    rw [Real.mul_rpow (by norm_num) hXpos.le]
    calc 16 * 80 * C_p * Cdiv ^ 4 * ((4 : ℝ) ^ (4 * η) * (X : ℝ) ^ (4 * η)) *
          ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 40)
        ≤ 16 * 80 * C_p * Cdiv ^ 4 * ((4 : ℝ) ^ (4 * η) * (X : ℝ) ^ (4 * η)) *
          (256 * (X : ℝ) ^ (-(3 * ε / 40))) * (X : ℝ) ^ (ε / 40) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDM_ratio (by positivity)) (by positivity)
      _ = Cconst * ((X : ℝ) ^ (4 * η) * (X : ℝ) ^ (-(3 * ε / 40)) * (X : ℝ) ^ (ε / 40)) := by
          dsimp only [Cconst]; ring
      _ ≤ (X : ℝ) ^ (ε / 40) * ((X : ℝ) ^ (4 * η) * (X : ℝ) ^ (-(3 * ε / 40)) * (X : ℝ) ^ (ε / 40)) :=
          mul_le_mul_of_nonneg_right hC_le_rpow (by positivity)
      _ = (X : ℝ) ^ (ε / 40 + 4 * η + (-(3 * ε / 40)) + ε / 40) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ (X : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η]; linarith only [hε])
      _ = 1 := Real.rpow_zero _
  refine hterm_bd.trans ?_
  have hpos_rhs : (0 : ℝ) < (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
    positivity
  rw [← div_le_one hpos_rhs]
  have hrew : (80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * (K₁ : ℝ) ^ 2) /
      ((1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40))) =
      16 * 80 * C_p * Cdiv ^ 4 * (4 * (X : ℝ)) ^ (4 * η) * ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 40) := by
    rw [Real.rpow_neg hXpos.le]
    field_simp [hM₁_pos.ne', hK₁_pos.ne', hD₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
  rw [hrew]
  exact h_final_prod

end
end Bfi47
