import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispS2Prep
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from BfiDispS2Prep and BfiDispS2Core in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

private theorem continuous_finset_sum_s2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_s2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_s2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_s2 s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem s2_motion_j0 {d g u₁ u₂ H t : ℕ} {a : ℤ} {u_e : ℕ}
    (ha : t.Coprime a.natAbs) (hd : 1 ≤ d) (hg : 1 ≤ g) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (hu_cop : u₁.Coprime u₂) (ht_dvd : t ∣ d * g * u₁ * u₂) (hu_e_cop : u_e.Coprime (d * g * u₁ * u₂)) :
    let L := d * g * u₁ * u₂
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    (∑ h ∈ Hset, ∑ h' ∈ Hset,
      if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then ((t : ℝ) / (L : ℝ)) else 0) ≤
      ((1:ℕ) : ℝ) * (4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) / (u₁ : ℝ)) := by

  have ha' : IsCoprime (t:ℤ) a := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact ha
  have hc := s2_j0_per_t_bound (a:=1) (H:=H) one_ne_zero hd hg hu₁ hu₂ hu_cop ht_dvd hu_e_cop
  have he (y : ℤ) : (t:ℤ) ∣ a * (u_e:ℤ) * y ↔ (t:ℤ) ∣ (u_e:ℤ)*y := by
    rw [mul_assoc,ha'.dvd_mul_left_iff]
  simpa only [he,one_mul,Int.natAbs_one] using hc

set_option maxHeartbeats 1200000 in
/-- Core bound for a fixed `(d, e)` pair in `stage1S2Bfi - stage1M3Bfi`:
separates `r₁` from `h` via `mellinSepS_eq_fourier_inv`, applies smooth Cauchy–Schwarz in `k₁`,
and closes via `smooth_incomplete_kloosterman_bound` + `s2_j0_per_t_bound`! -/
theorem motion_bulk {a : ℤ} {X M₁ K₁ K₂ D₁ D₂ R₁ R₂ d e H : ℕ}
    {η Cdiv C₂ C_sep : ℝ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hη : 0 < η) (hCdiv_pos : 0 < Cdiv)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ η)
    (hC₂_pos : 0 < C₂) (hC₂ : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C₂ / (1 + |ξ|) ^ 2)
    (hCsep_pos : 0 < C_sep) (hCsep : ∀ y ξ : ℝ, ‖𝓕 (mellinSepS y : ℝ → ℂ) ξ‖ ≤ C_sep / (1 + ξ ^ 2))
    (hM₁ : 1 ≤ M₁) (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁)
    (hD₁ : 1 ≤ D₁) (hd_lo : D₁ ≤ d) (hd_hi : d ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁)
    (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂) (hR₂ : R₂ ≤ 2 * R₁) (hR₂X : (R₂ : ℝ) ≤ 2 * (X : ℝ))
    (hDR_X : ((D₂ * R₂ ^ 2 : ℕ) : ℝ) ≤ 8 * (X : ℝ) ^ (2 : ℕ))
    (he1 : 1 ≤ e) (he_d : e.Coprime d) (hH : 1 ≤ H)
    {Dset Rset : Finset ℕ} (hRsub : Rset ⊆ Finset.Icc R₁ R₂)
    (hda : d.Coprime a.natAbs)
    (hra : ∀ r ∈ Rset, r.Coprime a.natAbs)
    {β : ℕ → ℂ} {γr : ℕ → ℝ} {B_A : ℝ} (hBA_nn : 0 ≤ B_A)
    (hβA : ∀ k₁ ∈ Finset.Icc K₁ K₂, ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ ≤ B_A)
    (hγr : ∀ r, |γr r| ≤ 1) :
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
        ∑ r₁ ∈ Rset.filter (fun r => r.Coprime e),
          ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ h ∈ Hset,
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
              s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)‖ ≤
      Real.pi * C_sep * ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) *
        Real.sqrt (
          ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1:ℕ) : ℝ) * Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η *
            (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) +
          128 * C₂ * Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) *
            (R₁ : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
  intro Hset
  have hd1 : 1 ≤ d := hD₁.trans hd_lo
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  -- Define Mellin-separated integrand `J(ξ)` for fixed `(d, e)`!
  let R_e := Rset.filter (fun r => r.Coprime e)
  let G_xi : ℝ → ℕ → ℂ := fun ξ k₁ =>
    ∑ r₁ ∈ R_e, ∑ h ∈ Hset,
      (((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
        𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
      s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)
  let J_xi : ℝ → ℂ := fun ξ =>
    ∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) * G_xi ξ k₁
  -- 1. Express the LHS as `(M₁ / (d * R₁ * e)) * ∫ ξ, J_xi ξ` using `mellinSepS_eq_fourier_inv`!
  have hJ_int : Integrable J_xi := by
    have hcont : Continuous J_xi := by
      refine continuous_finset_sum_s2 _ fun k₁ _ => continuous_const.mul ?_
      refine continuous_finset_sum_s2 _ fun r₁ _ => continuous_finset_sum_s2 _ fun h _ => ?_
      have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ)))) := by
        unfold crossCuspExp; fun_prop
      have hc2 : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) := by
        have heq : (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) =
            (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ))) : 𝓢(ℝ, ℂ)) := by
          funext ξ; exact (SchwartzMap.fourier_coe (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).symm ▸ rfl
        rw [heq]; exact (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).continuous
      exact ((continuous_const.mul hc1).mul hc2).mul continuous_const
    have hdom : Integrable (fun ξ : ℝ => (((Finset.Icc K₁ K₂).card : ℝ) * B_A *
        (R_e.card : ℝ) * (Hset.card : ℝ) * C_sep) * (1 + ξ ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    calc ‖J_xi ξ‖
        ≤ ∑ k₁ ∈ Finset.Icc K₁ K₂, B_A * ((R_e.card : ℝ) * ((Hset.card : ℝ) * (C_sep / (1 + ξ ^ 2)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
          rw [norm_mul]
          refine mul_le_mul (hβA k₁ hk₁) ?_ (norm_nonneg _) hBA_nn
          calc ‖G_xi ξ k₁‖
              ≤ ∑ r₁ ∈ R_e, ∑ _h ∈ Hset, (C_sep / (1 + ξ ^ 2)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
                have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
                have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le hR₁_pos hr₁_ge
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (div_nonneg hR₁_pos.le hr₁_pos.le), crossCuspExp_norm, mul_one]
                have h1 : |γr r₁| * ((R₁ : ℝ) / (r₁ : ℝ)) ≤ 1 :=
                  (mul_le_mul (hγr r₁) ((div_le_one hr₁_pos).mpr hr₁_ge) (div_nonneg hR₁_pos.le hr₁_pos.le) zero_le_one).trans_eq (one_mul 1)
                exact (mul_le_mul ((mul_le_mul h1 (hCsep _ ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
                  (norm_s2InvPhaseBfi_le_one _ _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
            _ = (R_e.card : ℝ) * ((Hset.card : ℝ) * (C_sep / (1 + ξ ^ 2))) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (((Finset.Icc K₁ K₂).card : ℝ) * B_A * (R_e.card : ℝ) * (Hset.card : ℝ) * C_sep) * (1 + ξ ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
  have hLHS_int :
      (∑ k₁ ∈ Finset.Icc K₁ K₂, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
        ∑ r₁ ∈ R_e,
          ((γr r₁ : ℂ) * ((((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ h ∈ Hset,
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ)) *
              s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) =
      ((((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ) : ℂ) * ∫ ξ : ℝ, J_xi ξ := by
    have hterm_int : ∀ k₁ ∈ Finset.Icc K₁ K₂, ∀ r₁ ∈ R_e, ∀ h ∈ Hset,
        Integrable (fun ξ : ℝ =>
          (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
              𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h))) := by
      intro k₁ hk₁ r₁ hr₁ h _
      have hc1 : Continuous (fun ξ : ℝ => crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ)))) := by
        unfold crossCuspExp; fun_prop
      have hc2 : Continuous (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) := by
        have heq : (fun ξ : ℝ => 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) =
            (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ))) : 𝓢(ℝ, ℂ)) := by
          funext ξ; exact (SchwartzMap.fourier_coe (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).symm ▸ rfl
        rw [heq]; exact (𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)))).continuous
      have hcont : Continuous (fun ξ : ℝ =>
          (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
              𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h))) :=
        continuous_const.mul (((continuous_const.mul hc1).mul hc2).mul continuous_const)
      refine (integrable_inv_one_add_sq.const_mul (B_A * C_sep)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
      have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le hR₁_pos hr₁_ge
      rw [norm_mul]
      have hinner : ‖(((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
            𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)‖ ≤ C_sep / (1 + ξ ^ 2) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg hR₁_pos.le hr₁_pos.le), crossCuspExp_norm, mul_one]
        have h1 : |γr r₁| * ((R₁ : ℝ) / (r₁ : ℝ)) ≤ 1 :=
          (mul_le_mul (hγr r₁) ((div_le_one hr₁_pos).mpr hr₁_ge) (div_nonneg hR₁_pos.le hr₁_pos.le) zero_le_one).trans_eq (one_mul 1)
        have h2 := (mul_le_mul h1 (hCsep ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) ξ)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul h2 (norm_s2InvPhaseBfi_le_one _ _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (mul_le_mul (hβA k₁ hk₁) hinner (norm_nonneg _) hBA_nn).trans_eq (by rw [div_eq_mul_inv]; ring)
    have hint_J : (∫ ξ : ℝ, J_xi ξ) = ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ r₁ ∈ R_e, ∑ h ∈ Hset,
        ∫ ξ : ℝ, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
          ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
            𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
          s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) := by
      have hJ_rew : J_xi = fun ξ => ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ r₁ ∈ R_e, ∑ h ∈ Hset,
          (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
            ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
              𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
            s2InvPhaseBfi (d * r₁) (e * k₁) (a * h)) := by
        funext ξ; dsimp only [J_xi, G_xi]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
      rw [hJ_rew, integral_finset_sum_s2 _ fun k₁ hk₁ => integrable_finset_sum_s2 _ fun r₁ hr₁ =>
        integrable_finset_sum_s2 _ fun h hh => hterm_int k₁ hk₁ r₁ hr₁ h hh]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [integral_finset_sum_s2 _ fun r₁ hr₁ => integrable_finset_sum_s2 _ fun h hh => hterm_int k₁ hk₁ r₁ hr₁ h hh]
      refine Finset.sum_congr rfl fun r₁ hr₁ =>
        integral_finset_sum_s2 _ fun h hh => hterm_int k₁ hk₁ r₁ hr₁ h hh
    rw [hint_J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    have hr₁_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)
    have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (hR₁.trans hr₁_I.1)
    have hrat_mem : (r₁ : ℝ) / (R₁ : ℝ) ∈ Set.Icc (1 : ℝ) 16 := by
      refine ⟨(one_le_div hR₁_pos).mpr (by exact_mod_cast hr₁_I.1), (div_le_iff₀ hR₁_pos).mpr ?_⟩
      have : (r₁ : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast (hr₁_I.2.trans hR₂)
      linarith only [this, hR₁_pos]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hpull : (∫ ξ : ℝ, (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) *
          ((((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
            𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ) *
          s2InvPhaseBfi (d * r₁) (e * k₁) (a * h))) =
        (β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁) * ((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) *
          s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) *
          ∫ ξ : ℝ, 𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ *
            crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [hpull, ← mellinSepS_eq_fourier_inv _ hrat_mem]
    have harg_eq : ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) / ((r₁ : ℝ) / (R₁ : ℝ)) =
        (h : ℝ) * (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) := by
      push_cast; field_simp [hd_pos.ne', hR₁_pos.ne', hr₁_pos.ne', he_pos.ne']
    have hfac_eq : (((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ) : ℝ) : ℂ) * (((R₁ : ℝ) / (r₁ : ℝ) : ℝ) : ℂ) =
        (((M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) : ℝ) : ℂ) := by
      have hR : ((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) * ((R₁ : ℝ) / (r₁ : ℝ)) =
          (M₁ : ℝ) / ((d * r₁ * e : ℕ) : ℝ) := by
        push_cast; field_simp [hd_pos.ne', hR₁_pos.ne', hr₁_pos.ne', he_pos.ne']
      exact_mod_cast hR
    have hpull_real : (((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ)) = (γr r₁ : ℂ) * (((R₁ : ℝ) / (r₁ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [harg_eq, ← hfac_eq, hpull_real]; ring
  -- 2. Pointwise Cauchy–Schwarz + smooth incomplete Kloosterman Weil bound at each `ξ : ℝ`!
  set B_sq : ℝ :=
    ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1:ℕ) : ℝ) * Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η *
      (16 * (1 + Real.log (2 * (X : ℝ)))) * (K₁ : ℝ) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) +
    128 * C₂ * Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) *
      (R₁ : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)
  have hJ_pt : ∀ ξ : ℝ, ‖J_xi ξ‖ ≤ (C_sep / (1 + ξ ^ 2)) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq := by
    intro ξ
    have hcs1 : ‖J_xi ξ‖ ^ 2 ≤ (2 * (K₁ : ℝ) * B_A ^ 2) *
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 := by
      have htri : ‖J_xi ξ‖ ≤ ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ * ‖G_xi ξ k₁‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc K₁ K₂)
        (fun k₁ => ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖) (fun k₁ => ‖G_xi ξ k₁‖)
      have hL2A : ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖β k₁ * s2CoeffA d e Rset γr K₁ K₂ β k₁‖ ^ 2 ≤ 2 * (K₁ : ℝ) * B_A ^ 2 := by
        calc _ ≤ ∑ _k₁ ∈ Finset.Icc K₁ K₂, B_A ^ 2 :=
              Finset.sum_le_sum fun k₁ hk₁ => pow_le_pow_left₀ (norm_nonneg _) (hβA k₁ hk₁) 2
          _ = ((Finset.Icc K₁ K₂).card : ℝ) * B_A ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (K₁ : ℝ)) * B_A ^ 2 := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show (Finset.Icc K₁ K₂).card ≤ 2 * K₁ by rw [Nat.card_Icc]; omega)) (sq_nonneg _)
      have hG_sm : ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖G_xi ξ k₁‖ ^ 2 ≤
          ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 := by
        have hsub : Finset.Icc K₁ K₂ ⊆ Finset.Icc 1 (3 * K₁) := fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 : ∑ k₁ ∈ Finset.Icc K₁ K₂, ‖G_xi ξ k₁‖ ^ 2 =
            ∑ k₁ ∈ Finset.Icc K₁ K₂, dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hk₁
          have hmem : (k₁ : ℝ) / (K₁ : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
            ⟨(le_div_iff₀ hK₁_pos).mpr (by simpa using (Nat.cast_le (α := ℝ)).mpr h1'),
             (div_le_iff₀ hK₁_pos).mpr (by exact_mod_cast (h2'.trans hK₂))⟩
          rw [dispPhi_eq_one hmem, one_mul]
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (hcs.trans (mul_le_mul hL2A hG_sm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
    -- Expand `∑_{k₁} dispPhi(k₁ / K₁) * ‖G_xi ξ k₁‖²` and apply `smooth_incomplete_kloosterman_bound`!
    have hG_sq : ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 ≤
        (C_sep / (1 + ξ ^ 2)) ^ 2 * B_sq := by
      let c_rh : ℕ → ℤ → ℂ := fun r₁ h =>
        ((γr r₁ * ((R₁ : ℝ) / (r₁ : ℝ)) : ℝ) : ℂ) * crossCuspExp (ξ * Real.log ((r₁ : ℝ) / (R₁ : ℝ))) *
          𝓕 (mellinSepS ((h : ℝ) * (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) : ℝ → ℂ) ξ
      have hc_bd : ∀ r₁ ∈ R_e, ∀ h ∈ Hset, ‖c_rh r₁ h‖ ≤ C_sep / (1 + ξ ^ 2) := by
        intro r₁ hr₁ h _
        have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)).1
        have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := lt_of_lt_of_le hR₁_pos hr₁_ge
        dsimp only [c_rh]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg hR₁_pos.le hr₁_pos.le), crossCuspExp_norm, mul_one]
        have h1 : |γr r₁| * ((R₁ : ℝ) / (r₁ : ℝ)) ≤ 1 :=
          (mul_le_mul (hγr r₁) ((div_le_one hr₁_pos).mpr hr₁_ge) (div_nonneg hR₁_pos.le hr₁_pos.le) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h1 (hCsep _ ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hexpC : (((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 : ℝ) : ℂ)) =
          ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset,
            (c_rh r₁ h * starRingEnd ℂ (c_rh r₁' h')) *
              ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
                (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h'))) := by
        push_cast
        have hstep : ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), (dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) : ℂ) * ((‖G_xi ξ k₁‖ : ℂ) ^ 2) =
            ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset,
              (c_rh r₁ h * starRingEnd ℂ (c_rh r₁' h')) *
                (dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
                  (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          have hnorm : ((‖G_xi ξ k₁‖ : ℂ) ^ 2) = G_xi ξ k₁ * starRingEnd ℂ (G_xi ξ k₁) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          rw [hnorm, ← dispPhiS_apply]
          have hG_eq : G_xi ξ k₁ = ∑ r₁ ∈ R_e, ∑ h ∈ Hset, c_rh r₁ h * s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) := rfl
          rw [hG_eq]; simp only [map_sum, map_mul]
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.mul_sum (s := R_e), Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h' _ => by ring
        rw [hstep]
        have hsw5 : ∀ (F : ℕ → ℕ → ℤ → ℤ → ℕ → ℂ),
            (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset, F r₁ r₁' h h' k₁) =
            ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), F r₁ r₁' h h' k₁ := by
          intro F
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
        rw [hsw5]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₁' _ =>
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => (Finset.mul_sum _ _ _).symm
      have hreal_norm : ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 =
          ‖(((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) * ‖G_xi ξ k₁‖ ^ 2 : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))]
      rw [hreal_norm, hexpC]
      -- Apply triangle inequality + `smooth_incomplete_kloosterman_bound` for each `(r₁, r₁', h, h')`!
      have hpair_bd : ∀ r₁ ∈ R_e, ∀ r₁' ∈ R_e,
          (∑ h ∈ Hset, ∑ h' ∈ Hset,
            ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))‖) ≤
          ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1:ℕ) : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
            (4 * ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) +
          32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
        intro r₁ hr₁ r₁' hr₁'
        have hr₁_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁).1)
        have hr₁'_I := Finset.mem_Icc.mp (hRsub (Finset.mem_filter.mp hr₁').1)
        have hr₁_pos : 1 ≤ r₁ := hR₁.trans hr₁_I.1
        have hr₁'_pos : 1 ≤ r₁' := hR₁.trans hr₁'_I.1
        have he₁ : e.Coprime (d * r₁) := he_d.mul_right (Finset.mem_filter.mp hr₁).2.symm
        have he₂ : e.Coprime (d * r₁') := he_d.mul_right (Finset.mem_filter.mp hr₁').2.symm
        set g := Nat.gcd r₁ r₁'
        set u₁ := r₁ / g
        set u₂ := r₁' / g
        set L := d * g * u₁ * u₂
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left r₁' hr₁_pos
        have hu₁_pos : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hr₁_pos (Nat.gcd_dvd_left r₁ r₁')) hg_pos
        have hu₂_pos : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hr₁'_pos (Nat.gcd_dvd_right r₁ r₁')) hg_pos
        have hu_cop : u₁.Coprime u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
        have hL_pos : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hg_pos) hu₁_pos) hu₂_pos
        have : NeZero L := ⟨by omega⟩
        have heL : e.Coprime L := by
          have h1 : e.Coprime u₂ := (he₂.coprime_dvd_right (dvd_mul_left r₁' d)).coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₁'))
          have h2 : d * g * u₁ = d * r₁ := by rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')]
          dsimp only [L]; rw [h2]; exact he₁.mul_right h1
        set u_e : ℕ := (↑(ZMod.unitOfCoprime e heL)⁻¹ : ZMod L).val
        have hu_e_cop : u_e.Coprime L := by
          rw [← ZMod.isUnit_iff_coprime]; dsimp only [u_e]; rw [ZMod.natCast_zmod_val]; exact Units.isUnit _
        have hL_le_DR2 : L ≤ D₂ * R₂ ^ 2 := by
          have h1 : g * u₁ = r₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')
          have h2 : u₂ ≤ r₁' := Nat.div_le_self r₁' g
          calc L = d * (g * u₁) * u₂ := by dsimp only [L]; ring
            _ = d * r₁ * u₂ := by rw [h1]
            _ ≤ D₂ * R₂ * R₂ := Nat.mul_le_mul (Nat.mul_le_mul hd_hi hr₁_I.2) (h2.trans hr₁'_I.2)
            _ = D₂ * R₂ ^ 2 := by ring
        have hL_le_8X2 : (L : ℝ) ≤ 8 * (X : ℝ) ^ (2 : ℕ) :=
          (by exact_mod_cast hL_le_DR2 : (L : ℝ) ≤ ((D₂ * R₂ ^ 2 : ℕ) : ℝ)).trans hDR_X
        have hτL : (L.divisors.card : ℝ) ≤ Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η :=
          (hDiv L hL_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg L) hL_le_8X2 hη.le) hCdiv_pos.le)
        have hL_le_8DR : (L : ℝ) ≤ 8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
          have h1 : L ≤ (2 * D₁) * (2 * R₁) ^ 2 := hL_le_DR2.trans (Nat.mul_le_mul hD₂ (Nat.pow_le_pow_left hR₂ 2))
          have h1R : (L : ℝ) ≤ ((2 * D₁ : ℕ) : ℝ) * ((2 * R₁ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
          push_cast at h1R; linarith only [h1R, show (2 * (D₁ : ℝ)) * (2 * (R₁ : ℝ)) ^ 2 = 8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) by ring]
        have hsqrtL : Real.sqrt (L : ℝ) ≤ 4 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
          calc Real.sqrt (L : ℝ) ≤ Real.sqrt (8 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := Real.sqrt_le_sqrt hL_le_8DR
            _ = Real.sqrt 8 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
            _ ≤ 4 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
                have h8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
                gcongr
        have hper_hh : ∀ h ∈ Hset, ∀ h' ∈ Hset,
            ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))‖ ≤
            ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
              (∑ t ∈ L.divisors, if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) +
            8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
          intro h _ h' _
          set N : ℤ := a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))
          have hrew : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))) =
              ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) * s2InvPhaseBfi L k₁ N :=
            Finset.sum_congr rfl fun k₁ _ => by rw [s2InvPhaseBfi_mul_conj_eq_mod_L hd1 hr₁_pos hr₁'_pos he₁ he₂]
          rw [hrew]
          refine (smooth_incomplete_kloosterman_bound hC₂_pos hC₂ hK₁ hL_pos N).trans (add_le_add ?_ ?_)
          · calc ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖kloostermanSum L 0 (N : ZMod L)‖
                ≤ ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
                    (∑ t ∈ L.divisors, if ((t : ℤ) ∣ N) then (t : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_left (norm_kloostermanSum_zero_le_sum_divisors L N) (by positivity)
              _ = ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                    (∑ t ∈ L.divisors, if ((t : ℤ) ∣ N) then (t : ℝ) / (L : ℝ) else 0) := by
                  rw [show ((K₁ : ℝ) / (L : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ =
                    (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ)) * (1 / (L : ℝ)) by ring, mul_assoc, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          · have hsqτ : (L.divisors.card : ℝ) ^ 2 ≤ Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) := by
              calc (L.divisors.card : ℝ) ^ 2 ≤ (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg _) hτL 2
                _ = Cdiv ^ 2 * ((8 * (X : ℝ) ^ (2 : ℕ)) ^ η) ^ 2 := mul_pow _ _ 2
                _ = Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η) := by
                    rw [← Real.rpow_natCast ((8 * (X : ℝ) ^ (2 : ℕ)) ^ η) 2, ← Real.rpow_mul (by positivity)]
                    congr 2; push_cast; ring
            calc 2 * C₂ * (L.divisors.card : ℝ) ^ 2 * Real.sqrt (L : ℝ)
                ≤ 2 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * (4 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsqτ (by positivity)) hsqrtL (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by ring
        have hHcard : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
          have hsub : Hset ⊆ (Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
              (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ)) := by
            intro h hh
            obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hh
            obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
            by_cases hpos : 0 < h
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          have hc : Hset.card ≤ 2 * H := by
            calc Hset.card ≤ ((Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
                  (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ))).card := Finset.card_le_card hsub
              _ ≤ ((Finset.Icc 1 H).image _).card + ((Finset.Icc 1 H).image _).card := Finset.card_union_le _ _
              _ ≤ (Finset.Icc 1 H).card + (Finset.Icc 1 H).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
              _ = 2 * H := by rw [Nat.card_Icc, Nat.add_sub_cancel]; omega
          exact_mod_cast hc
        -- Sum `hper_hh` over `h, h' ∈ Hset`, swap `t ∈ L.divisors` outside, and apply `s2_j0_per_t_bound`!
        have hsum_j0 : (∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ t ∈ L.divisors,
              if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) ≤
            (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * ((1:ℕ) : ℝ) *
              (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) := by
          have hsw : (∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ t ∈ L.divisors,
              if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) =
              ∑ t ∈ L.divisors, ∑ h ∈ Hset, ∑ h' ∈ Hset,
                if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0 := by
            simp_rw [Finset.sum_comm (s := Hset) (t := L.divisors)]
          rw [hsw]
          have hL_eq : (1 : ℝ) / (L : ℝ) ≤ ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) / (D₁ : ℝ) := by
            have hL_mul : (L : ℝ) * (g : ℝ) = (d : ℝ) * ((r₁ : ℝ) * (r₁' : ℝ)) := by
              have : L * g = d * (r₁ * r₁') := by
                dsimp only [L]
                calc d * g * u₁ * u₂ * g = d * ((g * u₁) * (g * u₂)) := by ring
                  _ = d * (r₁ * r₁') := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁'),
                        Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₁')]
              exact_mod_cast this
            have h1 : (1 : ℝ) / (L : ℝ) = ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) / (d : ℝ) := by
              field_simp [(show (L : ℝ) ≠ 0 by positivity), (show (r₁ : ℝ) ≠ 0 by positivity),
                (show (r₁' : ℝ) ≠ 0 by positivity), hd_pos.ne']
              linarith only [hL_mul]
            rw [h1]; exact div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hd_lo)
          have hu1_eq : (1 : ℝ) / (u₁ : ℝ) ≤ ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * (R₂ : ℝ) := by
            have hgu1 : (g : ℝ) * (u₁ : ℝ) = (r₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')
            have h1 : (1 : ℝ) / (u₁ : ℝ) = ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * (r₁' : ℝ) := by
              field_simp [(show (u₁ : ℝ) ≠ 0 by positivity), (show (r₁ : ℝ) ≠ 0 by positivity), (show (r₁' : ℝ) ≠ 0 by positivity)]
              linarith only [hgu1]
            rw [h1]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr₁'_I.2) (by positivity)
          have hbrack : 4 * (H : ℝ) ^ 2 / (L : ℝ) + 2 * (H : ℝ) / (u₁ : ℝ) ≤
              4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) := by
            have hA : 4 * (H : ℝ) ^ 2 / (L : ℝ) ≤ 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hL_eq (by positivity : (0 : ℝ) ≤ 4 * (H : ℝ) ^ 2)
              linarith only [h1, show 4 * (H : ℝ) ^ 2 * (1 / (L : ℝ)) = 4 * (H : ℝ) ^ 2 / (L : ℝ) by ring,
                show 4 * (H : ℝ) ^ 2 * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) / (D₁ : ℝ)) =
                  4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ)) by ring]
            have hB : 2 * (H : ℝ) / (u₁ : ℝ) ≤ 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hu1_eq (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))
              have hnn : 0 ≤ ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) := by positivity
              linarith only [h1, hnn, show 2 * (H : ℝ) * (1 / (u₁ : ℝ)) = 2 * (H : ℝ) / (u₁ : ℝ) by ring,
                show 2 * (H : ℝ) * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * (R₂ : ℝ)) =
                  2 * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ))) by ring,
                show 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) =
                  4 * (((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ))) by ring]
            linarith only [hA, hB, show 4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)) =
              4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ)) +
              4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((R₂ : ℝ) * (H : ℝ)) by ring]
          have hcopL : L.Coprime a.natAbs := by
            have ha₁ := hra _ (Finset.mem_filter.mp hr₁).1
            have ha₂ := hra _ (Finset.mem_filter.mp hr₁').1
            have hg : g.Coprime a.natAbs := ha₁.coprime_dvd_left (Nat.gcd_dvd_left ..)
            have hu : u₁.Coprime a.natAbs := ha₁.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))
            have hv : u₂.Coprime a.natAbs := ha₂.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..))
            exact ((hda.mul_left hg).mul_left hu).mul_left hv
          calc _ ≤ ∑ _t ∈ L.divisors, ((1:ℕ) : ℝ) * (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) :=
                Finset.sum_le_sum fun t ht => (s2_motion_j0 (hcopL.coprime_dvd_left (Nat.dvd_of_mem_divisors ht)) hd1 hg_pos hu₁_pos hu₂_pos hu_cop
                  (Nat.mem_divisors.mp ht).1 hu_e_cop).trans (mul_le_mul_of_nonneg_left hbrack (Nat.cast_nonneg _))
            _ = (L.divisors.card : ℝ) * (((1:ℕ) : ℝ) * (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (((1:ℕ) : ℝ) * (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) :=
                mul_le_mul_of_nonneg_right hτL (by positivity)
            _ = _ := by ring
        calc ∑ h ∈ Hset, ∑ h' ∈ Hset, _
            ≤ ∑ h ∈ Hset, ∑ h' ∈ Hset,
                (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                  (∑ t ∈ L.divisors, if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) +
                8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' => hper_hh h hh h' hh'
          _ = ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                (∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ t ∈ L.divisors,
                  if ((t : ℤ) ∣ a * (u_e : ℤ) * (h * (u₂ : ℤ) - h' * (u₁ : ℤ))) then (t : ℝ) / (L : ℝ) else 0) +
              (Hset.card : ℝ) * (Hset.card : ℝ) *
                (8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (K₁ : ℝ) *
                ((Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * ((1:ℕ) : ℝ) *
                  (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) +
              (2 * (H : ℝ)) * (2 * (H : ℝ)) *
                (8 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
              exact add_le_add (mul_le_mul_of_nonneg_left hsum_j0 (by positivity))
                (mul_le_mul_of_nonneg_right (mul_le_mul hHcard hHcard (Nat.cast_nonneg _) (by positivity)) (by positivity))
          _ = ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1:ℕ) : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
                (4 * ((g : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) +
              32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) * (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) := by ring
      -- Sum `hpair_bd` over `r₁, r₁' ∈ R_e`!
      have hRe_sub : R_e ⊆ Finset.Icc R₁ R₂ := (Finset.filter_subset _ _).trans hRsub
      have hRe_card : (R_e.card : ℝ) ≤ 2 * (R₁ : ℝ) := by
        have : R_e.card ≤ 2 * R₁ := (Finset.card_le_card hRe_sub).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast this
      have hsum_gcd : ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) ≤
          4 * (1 + Real.log (2 * (X : ℝ))) :=
        (sum_gcd_div_mul_le hR₁ hR hR₂ R_e hRe_sub).trans
          (by have := Real.log_le_log (by exact_mod_cast (hR₁.trans hR)) hR₂X; linarith only [this])
      calc ‖∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset, _‖
          ≤ (C_sep / (1 + ξ ^ 2)) ^ 2 * ∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ∑ h ∈ Hset, ∑ h' ∈ Hset,
              ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
                (s2InvPhaseBfi (d * r₁) (e * k₁) (a * h) * starRingEnd ℂ (s2InvPhaseBfi (d * r₁') (e * k₁) (a * h')))‖ := by
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁' hr₁' => ?_)
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h' hh' => ?_)
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul (hc_bd r₁ hr₁ h hh) (hc_bd r₁' hr₁' h' hh') (norm_nonneg _) (by positivity)).trans_eq (sq _).symm)
              (norm_nonneg _)
        _ ≤ (C_sep / (1 + ξ ^ 2)) ^ 2 * B_sq := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' => hpair_bd r₁ hr₁ r₁' hr₁').trans ?_
            simp_rw [Finset.sum_add_distrib]
            refine add_le_add ?_ ?_
            · have hpull : (∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e,
                  ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1:ℕ) : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
                    (4 * ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ))) * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ)))) =
                  (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1:ℕ) : ℝ) * (Cdiv * (8 * (X : ℝ) ^ (2 : ℕ)) ^ η) * (K₁ : ℝ) *
                    4 * ((H : ℝ) ^ 2 / (D₁ : ℝ) + (R₂ : ℝ) * (H : ℝ))) *
                  (∑ r₁ ∈ R_e, ∑ r₁' ∈ R_e, ((Nat.gcd r₁ r₁' : ℝ) / ((r₁ : ℝ) * (r₁' : ℝ)))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁' _ => by ring
              rw [hpull]
              exact (mul_le_mul_of_nonneg_left hsum_gcd (by positivity)).trans_eq (by ring)
            · simp only [Finset.sum_const, nsmul_eq_mul]
              calc (R_e.card : ℝ) * ((R_e.card : ℝ) * (32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) *
                      (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2)))
                  ≤ (2 * (R₁ : ℝ)) * ((2 * (R₁ : ℝ)) * (32 * C₂ * (Cdiv ^ 2 * (8 * (X : ℝ) ^ (2 : ℕ)) ^ (2 * η)) *
                      (H : ℝ) ^ 2 * Real.sqrt ((D₁ : ℝ) * (R₁ : ℝ) ^ 2))) :=
                    mul_le_mul hRe_card (mul_le_mul_of_nonneg_right hRe_card (by positivity)) (by positivity) (by positivity)
                _ = _ := by ring
    have hsq_all : ‖J_xi ξ‖ ^ 2 ≤ ((C_sep / (1 + ξ ^ 2)) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) ^ 2 := by
      have hBsq_nn : 0 ≤ B_sq := by
        have : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX1])
        dsimp only [B_sq]; positivity
      calc ‖J_xi ξ‖ ^ 2 ≤ (2 * (K₁ : ℝ) * B_A ^ 2) * ((C_sep / (1 + ξ ^ 2)) ^ 2 * B_sq) :=
            hcs1.trans (mul_le_mul_of_nonneg_left hG_sq (by positivity))
        _ = ((C_sep / (1 + ξ ^ 2)) * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hBsq_nn]; ring
    exact le_of_sq_le_sq hsq_all (by positivity)
  -- 3. Integrate `hJ_pt` over `ξ ∈ ℝ` using `integral_inv_one_add_sq = π`!
  rw [hLHS_int, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpref_le : (M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ) ≤ (M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ)) := by
    push_cast
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg M₁) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_lo) hR₁_pos.le) he_pos.le)
  have hint_le : ‖∫ ξ : ℝ, J_xi ξ‖ ≤ Real.pi * C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq := by
    calc ‖∫ ξ : ℝ, J_xi ξ‖ ≤ ∫ ξ : ℝ, ‖J_xi ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : ℝ, (C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) * (1 + ξ ^ 2)⁻¹ :=
          integral_mono hJ_int.norm (integrable_inv_one_add_sq.const_mul _) fun ξ =>
            (hJ_pt ξ).trans_eq (by rw [div_eq_mul_inv]; ring)
      _ = (C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ = Real.pi * C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq := by
          rw [integral_univ_inv_one_add_sq]; ring
  calc ((M₁ : ℝ) / ((d * R₁ * e : ℕ) : ℝ)) * ‖∫ ξ : ℝ, J_xi ξ‖
      ≤ ((M₁ : ℝ) / ((D₁ : ℝ) * (R₁ : ℝ) * (e : ℝ))) *
          (Real.pi * C_sep * (Real.sqrt (2 * (K₁ : ℝ)) * B_A) * Real.sqrt B_sq) :=
        mul_le_mul hpref_le hint_le (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end Bfi47
