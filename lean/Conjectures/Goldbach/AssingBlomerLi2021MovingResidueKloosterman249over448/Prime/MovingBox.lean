import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingDelta
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingMain
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingS3
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingSpec
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Poisson
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.RoughDiagonal
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.UniformS2
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Bfi1986WellFactorable4over7AndShiftedConvolution in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped FourierTransform SchwartzMap BigOperators Classical

noncomputable section

private theorem stage1S1GoodParBfi_scale {a : ℤ} {M₁ C₀ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ}
    {γr : ℕ → ℝ} {β : ℕ → ℂ} {P_k1 : ℕ → Prop} {c : ℝ} :
    stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) P_k1 =
      ((c ^ 2 : ℝ) : ℂ) * stage1S1GoodParBfi a M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 := by
  unfold stage1S1GoodParBfi
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [← mul_assoc, mul_comm ((c ^ 2 : ℝ) : ℂ) _, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs
  · simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]; ring
  · rw [mul_zero]

private theorem stage1M1GoodParBfi_scale {M₁ C₀ K₁ K₂ : ℕ} {Dset Rset : Finset ℕ}
    {γr : ℕ → ℝ} {β : ℕ → ℂ} {P_k1 : ℕ → Prop} {c : ℝ} :
    stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ (fun k => (c : ℂ) * β k) P_k1 =
      ((c ^ 2 : ℝ) : ℂ) * stage1M1GoodParBfi M₁ C₀ Dset Rset γr K₁ K₂ β P_k1 := by
  unfold stage1M1GoodParBfi
  rw [mul_left_comm ((c ^ 2 : ℝ) : ℂ) ((M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
  dsimp only
  rw [mul_left_comm ((c ^ 2 : ℝ) : ℂ)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs
  · simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_pow]; ring
  · rw [mul_zero]

set_option maxHeartbeats 2400000 in
/-- Complete unconditional `P₀`-rough separated 2-fold box bound (`BoxMotion`)
for ANY `A_box ≥ 1`, with `B_P = 4 * A_box + 20001` and `B_L = 4 * A_box + 450`! -/
theorem moving_box {ε A_box : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 1 ≤ A_box) :
    let B_P : ℝ := 4 * A_box + 20001
    let B_L : ℝ := 4 * A_box + 450
    BoxMotion (fun X k => IsRough ⌊(Real.log (X : ℝ)) ^ B_P⌋₊ k) ε A_box B_L := by
  intro B_P B_L
  let η : ℝ := ε / 1000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  -- Collect all component thresholds `X₀`:
  obtain ⟨X_d2, _, hDelta2⟩ := moving_delta2_box_bound_bfi ε A_box B_L hε hε_le hA (by dsimp only [B_L]; linarith only [hA])
  obtain ⟨X_mt, _, hMainDiff⟩ := moving_main_term_diff_bound_bfi ε (2 * A_box + 202) B_L hε hε_le
    (by linarith only [hA]) (by dsimp only [B_L]; linarith only [hA])
  obtain ⟨X_s3, _, hS3⟩ := moving_stage1S3Bfi_sub_M3_bound hε hε_le
  obtain ⟨X_s2, _, hS2⟩ := uniform_S2 hε hε_le
  obtain ⟨X_rd, _, hRoughDiag⟩ := moving_rough_diag hε hε_le hA
  obtain ⟨X_tr, _, hS1Trunc⟩ := moving_trunc_error hε hε_le
  obtain ⟨X_c1, _, hCase⟩ := moving_per_g hε hε_le
  let X_all : ℝ := max X_d2 (max X_mt (max X_s3 (max X_s2 (max X_rd (max X_tr (max X_c1 (Real.exp 2000)))))))
  have hev : ∀ᶠ x : ℝ in atTop,
      X_all ≤ x ∧
      Cdiv ^ 4 * (1 + Real.log x) * (Real.log x) ^ (2 * A_box + 200) ≤ (1 / 64 : ℝ) * x ^ (3 * ε / 500) ∧
      ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ (1 / 32 : ℝ) * (Real.log x) ^ 2 ∧
      2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x := by
    have h0 : ∀ᶠ x : ℝ in atTop, X_all ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop,
        Cdiv ^ 4 * (1 + Real.log x) * (Real.log x) ^ (2 * A_box + 200) ≤ (1 / 64 : ℝ) * x ^ (3 * ε / 500) := by
      let K1 : ℝ := 2 * Cdiv ^ 4
      have hK1 : 0 < K1 := by dsimp only [K1]; positivity
      have ho := (isLittleO_log_rpow_rpow_atTop (2 * A_box + 201) (show (0 : ℝ) < 3 * ε / 500 by positivity)).bound
        (show 0 < (1 / 64 : ℝ) / K1 by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlogx : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
      have hlog_pos : 0 < Real.log x := by linarith only [hlogx]
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
      have hsplit : (Real.log x) * (Real.log x) ^ (2 * A_box + 200) = (Real.log x) ^ (2 * A_box + 201) := by
        nth_rw 1 [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add hlog_pos]; congr 1; ring
      calc Cdiv ^ 4 * (1 + Real.log x) * (Real.log x) ^ (2 * A_box + 200)
          ≤ Cdiv ^ 4 * (2 * Real.log x) * (Real.log x) ^ (2 * A_box + 200) := by gcongr; linarith only [hlogx]
        _ = K1 * ((Real.log x) * (Real.log x) ^ (2 * A_box + 200)) := by dsimp only [K1]; ring
        _ = K1 * (Real.log x) ^ (2 * A_box + 201) := by rw [hsplit]
        _ ≤ K1 * ((1 / 64 : ℝ) / K1 * x ^ (3 * ε / 500)) := mul_le_mul_of_nonneg_left hx hK1.le
        _ = (1 / 64 : ℝ) * x ^ (3 * ε / 500) := by field_simp [hK1.ne']
    have h2 : ∀ᶠ x : ℝ in atTop, ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ (1 / 32 : ℝ) * (Real.log x) ^ 2 := by
      have ht : Tendsto (fun x : ℝ => (Real.log x) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
      filter_upwards [ht.eventually_ge_atTop (32 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖)] with x hx
      linarith only [hx]
    have h3 : ∀ᶠ x : ℝ in atTop, 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x := by
      filter_upwards [eventually_ge_atTop (Real.exp 2000)] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx
      have hx1 : 1 ≤ x := by linarith only [Real.add_one_le_exp (2000 : ℝ), hx]
      have h2_le : (2 : ℝ) ≤ x ^ ((3 : ℝ) / 7) := by
        have h1' : (Real.exp 2000) ^ ((3 : ℝ) / 7) ≤ x ^ ((3 : ℝ) / 7) := Real.rpow_le_rpow (Real.exp_pos 2000).le hx (by norm_num)
        rw [← Real.exp_mul] at h1'
        have h2e : (2 : ℝ) ≤ Real.exp (2000 * ((3 : ℝ) / 7)) := by
          linarith only [Real.add_one_le_exp (2000 * ((3 : ℝ) / 7))]
        exact h2e.trans h1'
      calc 2 * x ^ ((4 : ℝ) / 7 - ε) ≤ x ^ ((3 : ℝ) / 7) * x ^ ((4 : ℝ) / 7) :=
            mul_le_mul h2_le (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity) (by positivity)
        _ = x := by rw [← Real.rpow_add hxpos, show (3 : ℝ) / 7 + 4 / 7 = 1 by norm_num, Real.rpow_one]
    filter_upwards [h0, h1, h2, h3] with x h0 h1 h2 h3 using ⟨h0, h1, h2, h3⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 2000), le_max_right _ _, ?_⟩
  intro X hX a ha hab M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo' hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi' hDR_lo hDR_hi'
    α β γd γr _hα_supp hα_tau _hβ_supp hβ_tau hβ_rough hβ₀ hβ_sw hγd hγr
  obtain ⟨hX_all, hPow_dom, hF0_dom, h2X47_le⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hX_d2 : X_d2 ≤ (X : ℝ) := (le_max_left _ _).trans hX_all
  have hX_mt : X_mt ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hX_all
  have hX_s3 : X_s3 ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX_all
  have hX_s2 : X_s2 ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX_all
  have hX_rd : X_rd ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hX_all
  have hX_tr : X_tr ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hX_all
  have hX_c1 : X_c1 ≤ (X : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hX_all
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]

  have hMK_lo : (X:ℝ)^(1-ε/40) ≤ ((M₁*K₁:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans hMK_lo'
  have hDR_hi : ((D₂*R₂:ℕ):ℝ) ≤ 2 * (X:ℝ)^((4:ℝ)/7-ε) :=
    hDR_hi'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by norm_num))
  have hR_hi : (R₂:ℝ) ≤ 16 * (X:ℝ)^((4:ℝ)/7-ε+ε/10) / (K₁:ℝ) := by
    refine hR_hi'.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by norm_num)
  have hlogX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_2000]
  have hK₂X : K₂ ≤ X := (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi
  have hM₂X : M₂ ≤ X := (Nat.le_mul_of_pos_right M₂ (by omega : 0 < K₂)).trans hMK_hi
  have hR₂X : R₂ ≤ X := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ (X : ℝ) := hDR_hi.trans h2X47_le
    have h2 : D₂ * R₂ ≤ X := by exact_mod_cast h1
    exact (Nat.le_mul_of_pos_left R₂ (by omega : 0 < D₂)).trans h2
  set Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
  set Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
  set Gset := (Finset.Icc 1 R₂).filter (fun g => Odd g ∧ Nat.Coprime g a.natAbs)
  set P₀ : ℕ := ⌊(Real.log (X : ℝ)) ^ B_P⌋₊
  have hP₀_ge : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) ≤ (P₀ : ℝ) := by
    have hsplit : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
      have h1 : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
        dsimp only [B_P]; rw [← Real.rpow_add hlogX_pos]; congr 1; ring
      rwa [Real.rpow_one] at h1
    have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (4 * A_box + 20000) :=
      Real.one_le_rpow (by linarith only [hlogX_2000]) (by linarith only [hA])
    have hlt := Nat.lt_floor_add_one ((Real.log (X : ℝ)) ^ B_P)
    dsimp only [P₀]
    nlinarith only [hsplit, hge1, hlt, hlogX_2000]
  have hP₀3 : 3 ≤ P₀ := by
    have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (4 * A_box + 20000) :=
      Real.one_le_rpow (by linarith only [hlogX_2000]) (by linarith only [hA])
    have hge2 : (4 : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P := by
      have hsplit : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
        have h1 : (Real.log (X : ℝ)) ^ B_P = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A_box + 20000) := by
          dsimp only [B_P]; rw [← Real.rpow_add hlogX_pos]; congr 1; ring
        rwa [Real.rpow_one] at h1
      nlinarith only [hsplit, hge1, hlogX_2000]
    exact (by norm_num : 3 ≤ 4).trans (Nat.le_floor hge2)
  -- Split `boxCenteredErrZ = delta1TermZ + delta2TermZ`!
  have hsplit_d12 :
      (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β) =
      (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β) +
      (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    have hd1 : 1 ≤ d := hD₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hr1 : 1 ≤ r := hR₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    rw [boxCenteredErrZ_eq_delta1_add_delta2 hd1 hr1, mul_add]
  -- Bound `Δ_2` directly via `delta2_box_bound_bfi`!
  have hD2_bd : ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
    have hrew : (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β) =
        ∑ d ∈ Dset, ∑ r ∈ Rset, (γd d : ℂ) * (γr r : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β := by
      simp only [Complex.ofReal_mul]
    rw [hrew]
    exact hDelta2 a X M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hX_d2 hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi α β γd γr hα_tau hβ_tau hβ_sw hγd hγr
  -- Normalize `β` by `C_β := Cdiv^2 * X^(2*η)` for the power-saving components (`S3`, `S2`, `S1Good - M1Good`)!
  let C_β : ℝ := Cdiv ^ 2 * (X : ℝ) ^ (2 * η)
  have hCβ_pos : 0 < C_β := by dsimp only [C_β]; positivity
  let β_norm (k : ℕ) : ℂ := ((C_β⁻¹ : ℝ) : ℂ) * β k
  have hβ_eq : β = fun k => (C_β : ℂ) * β_norm k := by
    ext k; dsimp only [β_norm]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hCβ_pos.ne', Complex.ofReal_one, one_mul]
  have hβ_norm1 : ∀ k ∈ Finset.Icc K₁ K₂, ‖β_norm k‖ ≤ 1 := fun k hk => by
    have hk1 : 1 ≤ k := hK₁.trans (Finset.mem_Icc.mp hk).1
    have hkX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans hK₂X
    have hτ : (k.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ η :=
      (hDiv k hk1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hkX hη.le) hCdiv_pos.le)
    have hβk : ‖β k‖ ≤ C_β := by
      calc ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2 := hβ_tau k hk
        _ ≤ (Cdiv * (X : ℝ) ^ η) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 2
        _ = Cdiv ^ 2 * ((X : ℝ) ^ η) ^ 2 := mul_pow _ _ 2
        _ = C_β := by
            dsimp only [C_β]; rw [← Real.rpow_natCast ((X : ℝ) ^ η) 2, ← Real.rpow_mul hXpos.le]; ring_nf
    dsimp only [β_norm]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCβ_pos)]
    exact (inv_mul_le_one₀ hCβ_pos).mpr hβk
  have hCβ_sq : C_β ^ 2 = Cdiv ^ 4 * (X : ℝ) ^ (ε / 250) := by
    dsimp only [C_β, η]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ (2 * (ε / 1000))) 2, ← Real.rpow_mul hXpos.le]
    congr 2; push_cast; ring
  have hCβ_save_100 : C_β ^ 2 * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100))) ≤
      (1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    rw [hCβ_sq]
    have hexp : (X : ℝ) ^ (ε / 250) * (X : ℝ) ^ (-(ε / 100)) = ((X : ℝ) ^ (3 * ε / 500))⁻¹ := by
      rw [← Real.rpow_add hXpos, show ε / 250 + -(ε / 100) = -(3 * ε / 500) by ring, Real.rpow_neg hXpos.le]
    calc Cdiv ^ 4 * (X : ℝ) ^ (ε / 250) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))
        = (Cdiv ^ 4 * (1 + Real.log (X : ℝ))) * ((X : ℝ) ^ (ε / 250) * (X : ℝ) ^ (-(ε / 100))) := by ring
      _ = (Cdiv ^ 4 * (1 + Real.log (X : ℝ))) / (X : ℝ) ^ (3 * ε / 500) := by rw [hexp, ← div_eq_mul_inv]
      _ ≤ (1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact hPow_dom
  have hCβ_save_40 : C_β ^ 2 * (X : ℝ) ^ (-(ε / 40)) ≤ (1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have h1 : (X : ℝ) ^ (-(ε / 40)) ≤ (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by
      have hl1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_2000]
      have hx_le : (X : ℝ) ^ (-(ε / 40)) ≤ (X : ℝ) ^ (-(ε / 100)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      nlinarith only [hl1, hx_le, Real.rpow_pos_of_pos hXpos (-(ε / 100))]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg C_β)).trans hCβ_save_100
  -- Component 1: `‖stage1S1Bfi - stage1M1Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hS1_M1_bd : ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hRD := hRoughDiag X P₀ hX_rd hP₀3 hP₀_ge a hab M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
      hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo' hMK_hi hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi'
      β γr hβ_tau hβ_rough hβ₀ hγr
    have hGood_par : stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β =
        ((C_β ^ 2 : ℝ) : ℂ) *
          (stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
           stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd) := by
      rw [stage1S1Good_eq_GoodPar_of_rough hP₀3 hK₁ Dset Rset γr β hβ_rough,
        stage1M1Good_eq_GoodPar_of_rough hP₀3 hK₁ Dset Rset γr β hβ_rough,
        hβ_eq, stage1S1GoodParBfi_scale, stage1M1GoodParBfi_scale, ← mul_sub]
    have hTrunc := hS1Trunc X hX_tr a M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
      hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo hMK_hi hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi'
      β_norm γr Odd 2 hβ_norm1 hγr
    have hPerG : ∀ g ∈ Gset,
        let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
        let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
        ‖movingTrunc a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
          (1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ) := by
      exact hCase X hX_c1 a ha hab M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂
        hK_lo hK_hi hMK_lo' hMK_hi hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi' hDR_lo hDR_hi' β_norm γr hβ_norm1 hγr
    have hSumG :
        ‖∑ g ∈ Gset,
          let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
          let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
          movingTrunc a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
        (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by
      have hinvG : (∑ g ∈ Gset, (1 / (g : ℝ))) ≤ 1 + Real.log (X : ℝ) := by
        have hsub : Gset ⊆ Finset.Icc 1 R₂ := Finset.filter_subset _ _
        have h1 : (∑ g ∈ Gset, (1 / (g : ℝ))) ≤ ∑ g ∈ Finset.Icc 1 R₂, (1 / (g : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have h2 := sum_inv_Icc_le_one_add_log (hR₁.trans hR)
        have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (hR₁.trans hR)) (by exact_mod_cast hR₂X)
        linarith only [h1, h2, hlogR]
      calc _ ≤ ∑ g ∈ Gset, ((1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100)) / (g : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hPerG)
        _ = ((1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100))) * ∑ g ∈ Gset, (1 / (g : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
        _ ≤ ((1 / 128 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 100))) * (1 + Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvG (by positivity)
        _ ≤ _ := by
            have hnn : 0 ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by positivity
            linarith only [hnn]
    have hGood_norm_bd :
        ‖stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
         stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
        (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100))) := by
      have hX40_100 : (X : ℝ) ^ (-(ε / 40)) ≤ (1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)) := by
        have hl1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_2000]
        have hx_le : (X : ℝ) ^ (-(ε / 40)) ≤ (X : ℝ) ^ (-(ε / 100)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
        nlinarith only [hl1, hx_le, Real.rpow_pos_of_pos hXpos (-(ε / 100))]
      have htri : ‖stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
            stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd‖ ≤
          ‖(stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
            stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd) -
            ∑ g ∈ Gset,
              let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
              let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
              movingTrunc a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ +
          ‖∑ g ∈ Gset,
            let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
            let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
            movingTrunc a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd‖ := by
        set A_t := stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
            stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd
        set B_t := ∑ g ∈ Gset,
            let L_g : ℝ := (D₁ : ℝ) * (R₁ : ℝ) ^ 2 / (g : ℝ)
            let H_g : ℕ := ⌊(8 * L_g / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
            movingTrunc a M₁ 2 g H_g Dset Rset γr K₁ K₂ β_norm Odd
        calc ‖A_t‖ = ‖(A_t - B_t) + B_t‖ := by congr 1; ring
          _ ≤ ‖A_t - B_t‖ + ‖B_t‖ := norm_add_le _ _
      have hnn : 0 ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100))) := by positivity
      have hT1 : (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) ≤
          (1 / 64 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX40_100 (by positivity)) (by norm_num)
      linarith only [htri, hTrunc, hSumG, hT1, hnn]
    have hGood_bd :
        ‖stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β‖ ≤
        (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
      rw [hGood_par, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C_β)]
      calc C_β ^ 2 * ‖stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd -
              stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β_norm Odd‖
          ≤ C_β ^ 2 * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))) :=
            mul_le_mul_of_nonneg_left hGood_norm_bd (sq_nonneg C_β)
        _ = (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_β ^ 2 * ((1 + Real.log (X : ℝ)) * (X : ℝ) ^ (-(ε / 100)))) := by ring
        _ ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
            mul_le_mul_of_nonneg_left hCβ_save_100 (by positivity)
        _ = _ := by ring
    have hsplit_g : stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β =
        ((stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
         (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)) +
        (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β) := by ring
    dsimp only at hRD
    calc ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β‖
        = ‖((stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
            (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)) +
          (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)‖ :=
          congrArg norm hsplit_g
      _ ≤ ‖(stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
            (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)‖ +
          ‖stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β‖ :=
          norm_add_le _ _
      _ ≤ (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) +
          (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
          exact add_le_add hRD hGood_bd
      _ = (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by ring
  -- Component 2: `2 * ‖stage1S2Bfi - stage1M3Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hS2_M3_bd : 2 * ‖stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hsc : stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
        ((C_β ^ 2 : ℝ) : ℂ) * (stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm) := by
      rw [hβ_eq, stage1S2Bfi_scale, stage1M3Bfi_scale, ← mul_sub]
    have hb := hS2 X hX_s2 a M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo hMK_hi
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_hi β_norm γr hβ_norm1 hγr
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C_β)]
    calc 2 * (C_β ^ 2 * ‖stage1S2Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm‖)
        ≤ 2 * (C_β ^ 2 * ((1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg C_β)) (by norm_num)
      _ = (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_β ^ 2 * (X : ℝ) ^ (-(ε / 40))) := by ring
      _ ≤ (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_left hCβ_save_40 (by positivity)
      _ = (1 / 512 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) := by ring
      _ ≤ (1 / 32 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  -- Component 3: `‖stage1S3Bfi - stage1M3Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hS3_M3_bd : ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hsc : stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β =
        ((C_β ^ 2 : ℝ) : ℂ) * (stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm) := by
      rw [hβ_eq, stage1S3Bfi_scale, stage1M3Bfi_scale, ← mul_sub]
    have hb := hS3 X hX_s3 a M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_hi hMK_lo
      hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi β_norm γr hβ_norm1 hγr
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg C_β)]
    calc C_β ^ 2 * ‖stage1S3Bfi a M₁ Dset Rset γr K₁ K₂ β_norm - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β_norm‖
        ≤ C_β ^ 2 * ((1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40))) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg C_β)
      _ = (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (C_β ^ 2 * (X : ℝ) ^ (-(ε / 40))) := by ring
      _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((1 / 64 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_left hCβ_save_40 (by positivity)
      _ = (1 / 1024 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) := by ring
      _ ≤ (1 / 32 : ℝ) * ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  -- Component 4: `‖stage1M1Bfi - stage1M3Bfi‖ ≤ (1 / 32) * (M₁ K₁² / D₁) / (log X)^(2 A_box + 200)`!
  have hM1_M3_bd : ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M3Bfi M₁ Dset Rset γr K₁ K₂ β‖ ≤
      (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    rw [stage1M1Bfi_sub_stage1M3Bfi_eq, norm_mul, norm_mul, Complex.norm_natCast]
    have hmt := hMainDiff a X K₁ K₂ D₁ D₂ R₁ R₂ hX_mt hK₁ hK hK₂ hK₂X hD₁ hD hD₂ hR₁ hR hR₂ hR₂X hD_hi β γr hβ_tau hβ_sw hγr
    have hsplit_log : (Real.log (X : ℝ)) ^ (2 * A_box + 202) =
        (Real.log (X : ℝ)) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos,
        show (2 * A_box + 202 : ℝ) = ((2 : ℕ) : ℝ) + (2 * A_box + 200) by push_cast; ring]
    calc (M₁ : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖mainTermDiffSumBfi Dset Rset γr K₁ K₂ β‖
        ≤ (M₁ : ℝ) * ((1 / 32 : ℝ) * (Real.log (X : ℝ)) ^ 2) *
            (((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 202)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF0_dom (Nat.cast_nonneg _)) hmt (norm_nonneg _) (by positivity)
      _ = (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
          rw [hsplit_log]; field_simp [hlogX_pos.ne', (show (D₁ : ℝ) ≠ 0 by positivity),
            (Real.rpow_pos_of_pos hlogX_pos (2 * A_box + 200)).ne']
  -- Combine all 4 components into `stage1EnergyBfi` and take Cauchy–Schwarz for `Δ_1`!
  have hEn_bd : stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β ≤
      (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) := by
    have hcomp := stage1EnergyBfi_le_components a M₁ Dset Rset γr K₁ K₂ β
    set Q_en : ℝ := (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)
    have hQ : (1 / 32 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) = (1 / 32 : ℝ) * Q_en := by
      dsimp only [Q_en]; ring
    have hQ8 : (1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200) = (1 / 8 : ℝ) * Q_en := by
      dsimp only [Q_en]; ring
    rw [hQ] at hS1_M1_bd hS2_M3_bd hS3_M3_bd hM1_M3_bd
    rw [hQ8]
    linarith only [hcomp, hS1_M1_bd, hS2_M3_bd, hS3_M3_bd, hM1_M3_bd]
  have hD1_bd : ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ≤
      (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
    have hsq := norm_sum_delta1_sq_le_stage1Energy_bfi (a := a) (K₁ := K₁) (K₂ := K₂)
      hM₁ hM hM₂ Dset Rset α β γd γr hα_tau hγd
    have hDcard : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
      have : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hlog2M : 1 + Real.log (2 * (M₁ : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      have h2M_le : 2 * (M₁ : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 (hM.trans hM₂X)
      have hlg := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (M₁ : ℝ)) h2M_le
      rw [Real.log_mul (by norm_num) hXpos.ne'] at hlg
      linarith only [hlg, Real.log_two_lt_d9, hlogX_2000]
    have hMK_X : (M₁ : ℝ) * (K₁ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul hM hK).trans hMK_hi
    have hlog_pow : (Real.log (X : ℝ)) ^ (2 * A_box + 200) =
        (Real.log (X : ℝ)) ^ (16 : ℕ) * (Real.log (X : ℝ)) ^ (184 : ℕ) * ((Real.log (X : ℝ)) ^ A_box) ^ 2 := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 16, ← Real.rpow_natCast (Real.log (X : ℝ)) 184,
        ← Real.rpow_natCast ((Real.log (X : ℝ)) ^ A_box) 2, ← Real.rpow_mul hlogX_pos.le,
        ← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos,
        show (2 * A_box + 200 : ℝ) = ((16 : ℕ) : ℝ) + ((184 : ℕ) : ℝ) + A_box * ((2 : ℕ) : ℝ) by push_cast; ring]
    have h2_16 : (1 / 2 : ℝ) * (2 : ℝ) ^ 16 / (Real.log (X : ℝ)) ^ (184 : ℕ) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (2000 : ℝ) ^ (184 : ℕ) ≤ (Real.log (X : ℝ)) ^ (184 : ℕ) := pow_le_pow_left₀ (by norm_num) hlogX_2000 184
      have h2 : (2000 : ℝ) ^ (2 : ℕ) ≤ (2000 : ℝ) ^ (184 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      nlinarith only [h1, h2]
    have hsq_le : ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box)) ^ 2 := by
      have hlogM_nn : 0 ≤ 1 + Real.log (2 * (M₁ : ℝ)) := by
        have : (1 : ℝ) ≤ 2 * (M₁ : ℝ) := by
          have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
          linarith only [this]
        linarith only [Real.log_nonneg this]
      calc ‖∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β‖ ^ 2
          ≤ (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) *
              stage1EnergyBfi a M₁ Dset Rset γr K₁ K₂ β := hsq
        _ ≤ (2 * (D₁ : ℝ)) * (2 * (M₁ : ℝ) * (2 * Real.log (X : ℝ)) ^ 16) *
              ((1 / 8 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A_box + 200)) := by
            have h1 : (Dset.card : ℝ) * (2 * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) ^ 16) ≤
                (2 * (D₁ : ℝ)) * (2 * (M₁ : ℝ) * (2 * Real.log (X : ℝ)) ^ 16) :=
              mul_le_mul hDcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogM_nn hlog2M 16) (by positivity))
                (by positivity) (by positivity)
            exact mul_le_mul h1 hEn_bd
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))
              (by positivity)
        _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ 16 / (Real.log (X : ℝ)) ^ (184 : ℕ)) *
              (((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 / ((Real.log (X : ℝ)) ^ A_box) ^ 2) := by
            rw [mul_pow, hlog_pow]
            field_simp [(show (D₁ : ℝ) ≠ 0 by positivity), hlogX_pos.ne',
              (Real.rpow_pos_of_pos hlogX_pos A_box).ne']; ring
        _ ≤ (1 / 16 : ℝ) * ((X : ℝ) ^ 2 / ((Real.log (X : ℝ)) ^ A_box) ^ 2) := by
            exact mul_le_mul h2_16
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMK_X 2) (sq_nonneg _))
              (by positivity) (by norm_num)
        _ = ((1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box)) ^ 2 := by ring
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))
  -- Final triangle inequality: `1/4 + 1/4 ≤ 1`!
  have hrew_fin : (∑ d ∈ Dset, ∑ r ∈ Rset, (γd d : ℂ) * (γr r : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β) =
      ∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β := by
    simp only [Complex.ofReal_mul]
  rw [hrew_fin, hsplit_d12]
  have htri := norm_add_le
    (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta1TermZ a d r M₁ M₂ K₁ K₂ α β)
    (∑ d ∈ Dset, ∑ r ∈ Rset, ((γd d * γr r : ℝ) : ℂ) * delta2TermZ a d r M₁ M₂ K₁ K₂ α β)
  have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A_box := by positivity
  linarith only [htri, hD1_bd, hD2_bd, hnn]

end
end Bfi47
