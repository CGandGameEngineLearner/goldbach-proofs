import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2d

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip card_X

/-!
Window lower bound Case B2, Part 5:
`intra_edge_kernel_le`, `cross_edge_kernel_le`, and `site_block_proj_W_lower`.
-/

namespace FerroHelix

section LowerB2e

private lemma b2e_sqrt2_inv_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma b2e_su2_adj (α β γ : ℝ) : (su2 α β γ)ᴴ = su2 (-α) (-β) γ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, su2, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_neg, Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] <;> ring_nf

private lemma b2e_polyF_conj (x : ℝ) (ω : ℂ) (α β γ : ℝ) :
    polyF x ω (-α) (-β) γ = star (polyF x ω α β γ) := by
  have hmat_adj : (hMat x ω α β γ)ᴴ = hMat x ω (-α) (-β) γ := by
    unfold hMat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      b2e_su2_adj, Matrix.mul_assoc]
  have hp : ∀ a' b' c', polyF x ω a' b' c' = hMat x ω a' b' c' 0 0 := fun a' b' c' => by
    rw [← rotMat_quad_eq_polyF]
    unfold hMat
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
  rw [hp, hp, ← hmat_adj, Matrix.conjTranspose_apply]

private lemma b2e_sKet_inv {g : Matrix (Fin 2) (Fin 2) ℂ} (hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (c1 c2 : Fin 2) : ∑ a1 : Fin 2, ∑ a2 : Fin 2, g a1 c1 * g a2 c2 * sKet a1 a2 = sKet c1 c2 := by
  fin_cases c1 <;> fin_cases c2 <;>
    simp only [Fin.sum_univ_two, sKet, mul_zero, add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · ring
  · rw [show g 0 0 * g 1 1 * -(Real.sqrt 2 : ℂ)⁻¹ + g 1 0 * g 0 1 * (Real.sqrt 2 : ℂ)⁻¹ =
        -(Real.sqrt 2 : ℂ)⁻¹ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) by ring, hdet_g, mul_one]
  · rw [show g 0 1 * g 1 0 * -(Real.sqrt 2 : ℂ)⁻¹ + g 1 1 * g 0 0 * (Real.sqrt 2 : ℂ)⁻¹ =
        (Real.sqrt 2 : ℂ)⁻¹ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) by ring, hdet_g, mul_one]
  · ring

lemma b2e_g_det_s {g : Matrix (Fin 2) (Fin 2) ℂ} (hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (a1 a2 c1 c2 : Fin 2) :
    (1 / 2 : ℂ) * (g a1 c1 * g a2 c2 - g a1 c2 * g a2 c1) = sKet a1 a2 * star (sKet c1 c2) := by
  have hsq2 := b2e_sqrt2_inv_sq
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp only [sKet, star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal, star_zero,
      mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, Fin.isValue, Fin.zero_eta, Fin.mk_one, hsq2]
  all_goals
    (try rw [show g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 by linear_combination hdet_g])
    try rw [show g 1 1 * g 0 0 = 1 + g 0 1 * g 1 0 by linear_combination hdet_g]
    ring

private lemma b2e_sKet_proj (a1 a2 b1 b2 : Fin 2) :
    (1 / 2 : ℂ) * ((if a1 = b1 ∧ a2 = b2 then 1 else 0) - (if a1 = b2 ∧ a2 = b1 then 1 else 0)) =
    sKet a1 a2 * star (sKet b1 b2) := by
  have hsq2 := b2e_sqrt2_inv_sq
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp only [sKet, star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal, star_zero,
      mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, Fin.isValue, and_self, and_false, false_and,
      ite_true, ite_false, sub_self, sub_zero, zero_sub, mul_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq, hsq2] <;> ring

private lemma b2e_intra_schur {U' : Type*} [Fintype U'] [DecidableEq U']
    {x : ℝ} (hx0 : 0 ≤ x) (hx1' : x ≤ 1) (ω : U' → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {k K M : ℕ} (hkK : k ≤ K) (hUM : Fintype.card U' ≤ M)
    {α β γ δct : ℝ} (hv : vNorm α β ≤ 1 / 2) (hδct : 0 < δct)
    (hschur : 4 * (K : ℝ) * (M : ℝ) * vNorm α β ^ 2 ≤ δct ^ 2)
    (ξ0 ξ1 ξ2 : Finset U' → ℂ)
    (hsupp0 : ∀ S : Finset U', S.card ≠ k → ξ0 S = 0)
    (hsupp1 : ∀ S : Finset U', S.card ≠ k - 1 → ξ1 S = 0)
    (hsupp2 : ∀ S : Finset U', S.card ≠ k - 2 → ξ2 S = 0)
    (hz1_0 : k = 0 → ∀ S, ξ1 S = 0)
    (hz2_lt : k < 2 → ∀ S, ξ2 S = 0) :
    let H := actSiteAll (fun u : U' => hMat x (ω u) α β γ)
    let pa' := ∏ u : U', ‖polyF x (ω u) α β γ‖
    let P1 := (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ K
    ‖cinnerB (ξ0 + ξ1 + ξ2) (H (ξ0 + ξ1 + ξ2))‖ ≤
      pa' * P1 * ((1 + δct + δct ^ 2) * ((∑ S, ‖ξ0 S‖ ^ 2) + ∑ S, ‖ξ2 S‖ ^ 2) +
        (1 + 2 * δct) * ∑ S, ‖ξ1 S‖ ^ 2) := by
  intro H pa' P1
  set N0s : ℝ := ∑ S, ‖ξ0 S‖ ^ 2
  set N1s : ℝ := ∑ S, ‖ξ1 S‖ ^ 2
  set N2s : ℝ := ∑ S, ‖ξ2 S‖ ^ 2
  have hpa'_nn : 0 ≤ pa' := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hP1_ge : ∀ j ≤ K, (1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2) ^ j ≤ P1 := fun j hj => by
    have hcard : (Fintype.card U' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hUM
    have hbase : 1 ≤ 1 + 4 * (M : ℝ) * vNorm α β ^ 2 := by
      nlinarith only [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) M]
    exact (pow_le_pow_left₀ (by nlinarith only [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) (Fintype.card U')])
      (by nlinarith only [hcard, sq_nonneg (vNorm α β)]) j).trans (pow_le_pow_right₀ hbase hj)
  have hP1_nn : 0 ≤ P1 := pow_nonneg (by nlinarith only [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) M]) _
  have hH_add : ∀ (a b : Finset U' → ℂ), H (a + b) = H a + H b := fun a b => funext fun A => by
    change ∑ B : Finset U', (∏ u : U', hMat x (ω u) α β γ (indB A u) (indB B u)) * (a B + b B) =
      (∑ B : Finset U', (∏ u : U', hMat x (ω u) α β γ (indB A u) (indB B u)) * a B) +
      (∑ B : Finset U', (∏ u : U', hMat x (ω u) α β γ (indB A u) (indB B u)) * b B)
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hci_addL : ∀ (a b c : Finset U' → ℂ), cinnerB (a + b) c = cinnerB a c + cinnerB b c := fun a b c => by
    unfold cinnerB; simp_rw [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  have hci_addR : ∀ (a b c : Finset U' → ℂ), cinnerB a (b + c) = cinnerB a b + cinnerB a c := fun a b c => by
    unfold cinnerB; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hdiag : ∀ {j : ℕ} (hj : j ≤ K) (u : Finset U' → ℂ), (∀ S, S.card ≠ j → u S = 0) →
      ‖cinnerB u (H u)‖ ≤ pa' * P1 * ∑ S, ‖u S‖ ^ 2 := fun hj u hu =>
    (schur_diag_le hx0 hx1' ω hω u hu (γ := γ) hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP1_ge _ hj) hpa'_nn)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h1_le_δ : 2 * vNorm α β * Real.sqrt ((K : ℝ) * (M : ℝ)) ≤ δct := by
    have hsq : (2 * vNorm α β * Real.sqrt ((K : ℝ) * (M : ℝ))) ^ 2 =
        4 * (K : ℝ) * (M : ℝ) * vNorm α β ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]; ring
    nlinarith only [hschur, hsq, hδct, vNorm_nonneg α β, Real.sqrt_nonneg ((K : ℝ) * (M : ℝ))]
  have hsu2_adj : (su2 α β γ)ᴴ = su2 (-α) (-β) γ := b2e_su2_adj α β γ
  have hmat_adj : ∀ a : U', (hMat x (ω a) α β γ)ᴴ = hMat x (ω a) (-α) (-β) γ := fun a => by
    unfold hMat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hsu2_adj, Matrix.mul_assoc]
  have hpa_adj : ∏ u : U', ‖polyF x (ω u) (-α) (-β) γ‖ = pa' :=
    Finset.prod_congr rfl fun u _ => by rw [b2e_polyF_conj, norm_star]
  have hv_adj : vNorm (-α) (-β) = vNorm α β := by unfold vNorm; simp [Real.sin_neg, Real.cos_neg]
  have hci_sym : ∀ (a b : Finset U' → ℂ), ‖cinnerB a b‖ = ‖cinnerB b a‖ := fun a b => by
    have : cinnerB a b = star (cinnerB b a) := by
      unfold cinnerB; rw [star_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]
    rw [this, norm_star]
  have hcoef1 : ∀ {j : ℕ} (hjK : j ≤ K),
      2 * vNorm α β * Real.sqrt ((j : ℝ) * (Fintype.card U' : ℝ)) *
        (1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2) ^ j ≤ P1 * δct := fun {j} hjK => by
    have hsr : Real.sqrt ((j : ℝ) * (Fintype.card U' : ℝ)) ≤ Real.sqrt ((K : ℝ) * (M : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hjK) (by exact_mod_cast hUM)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h1 : 2 * vNorm α β * Real.sqrt ((j : ℝ) * (Fintype.card U' : ℝ)) ≤ δct :=
      (mul_le_mul_of_nonneg_left hsr (mul_nonneg (by norm_num) (vNorm_nonneg α β))).trans h1_le_δ
    exact (mul_le_mul h1 (hP1_ge _ hjK)
      (pow_nonneg (by nlinarith only [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) (Fintype.card U')]) _)
      hδct.le).trans_eq (mul_comm _ _)
  have hcoef2 : ∀ {j : ℕ} (hjK : j ≤ K),
      4 * (j : ℝ) * (Fintype.card U' : ℝ) * vNorm α β ^ 2 *
        (1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2) ^ j ≤ P1 * δct ^ 2 := fun {j} hjK => by
    have hjm : (j : ℝ) * (Fintype.card U' : ℝ) ≤ (K : ℝ) * (M : ℝ) :=
      mul_le_mul (by exact_mod_cast hjK) (by exact_mod_cast hUM) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : 4 * (j : ℝ) * (Fintype.card U' : ℝ) * vNorm α β ^ 2 ≤ δct ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjm (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg (vNorm α β))
      linarith only [hm, hschur]
    exact (mul_le_mul h1 (hP1_ge _ hjK)
      (pow_nonneg (by nlinarith only [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) (Fintype.card U')]) _)
      (sq_nonneg δct)).trans_eq (mul_comm _ _)
  have hoff1 : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (u w : Finset U' → ℂ),
      (∀ S, S.card ≠ j → u S = 0) → (∀ S, S.card ≠ j - 1 → w S = 0) →
      ‖cinnerB w (H u)‖ ≤ pa' * P1 * δct * Real.sqrt (∑ S, ‖u S‖ ^ 2) * Real.sqrt (∑ S, ‖w S‖ ^ 2) :=
    fun hj1 hjK u w hu hw => by
      refine (schur_offdiag1_le hx0 hx1' ω hω hj1 u w hu hw (γ := γ) hv).trans ?_
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef1 hjK) hpa'_nn)
        (mul_nonneg (Real.sqrt_nonneg (∑ S, ‖u S‖ ^ 2)) (Real.sqrt_nonneg (∑ S, ‖w S‖ ^ 2)))
      linarith only [hm]
  have hoff1' : ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (u w : Finset U' → ℂ),
      (∀ S, S.card ≠ j → u S = 0) → (∀ S, S.card ≠ j - 1 → w S = 0) →
      ‖cinnerB u (H w)‖ ≤ pa' * P1 * δct * Real.sqrt (∑ S, ‖u S‖ ^ 2) * Real.sqrt (∑ S, ‖w S‖ ^ 2) :=
    fun hj1 hjK u w hu hw => by
      have heq : ‖cinnerB u (H w)‖ = ‖cinnerB w (actSiteAll (fun a : U' => hMat x (ω a) (-α) (-β) γ) u)‖ := by
        dsimp [H]; rw [actSiteAll_conjTranspose_mul, hci_sym]
        exact congrArg (fun M => ‖cinnerB w (actSiteAll M u)‖) (funext fun a => hmat_adj a)
      rw [heq]
      refine (schur_offdiag1_le hx0 hx1' ω hω hj1 u w hu hw (γ := γ) (by rwa [hv_adj])).trans ?_
      rw [hpa_adj, hv_adj]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef1 hjK) hpa'_nn)
        (mul_nonneg (Real.sqrt_nonneg (∑ S, ‖u S‖ ^ 2)) (Real.sqrt_nonneg (∑ S, ‖w S‖ ^ 2)))
      linarith only [hm]
  have hoff2 : ∀ {j : ℕ} (hj2 : 2 ≤ j) (hjK : j ≤ K) (u w : Finset U' → ℂ),
      (∀ S, S.card ≠ j → u S = 0) → (∀ S, S.card ≠ j - 2 → w S = 0) →
      ‖cinnerB w (H u)‖ ≤ pa' * P1 * δct ^ 2 * Real.sqrt (∑ S, ‖u S‖ ^ 2) * Real.sqrt (∑ S, ‖w S‖ ^ 2) :=
    fun hj2 hjK u w hu hw => by
      refine (schur_offdiag2_le hx0 hx1' ω hω hj2 u w hu hw (γ := γ) hv).trans ?_
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef2 hjK) hpa'_nn)
        (mul_nonneg (Real.sqrt_nonneg (∑ S, ‖u S‖ ^ 2)) (Real.sqrt_nonneg (∑ S, ‖w S‖ ^ 2)))
      linarith only [hm]
  have hoff2' : ∀ {j : ℕ} (hj2 : 2 ≤ j) (hjK : j ≤ K) (u w : Finset U' → ℂ),
      (∀ S, S.card ≠ j → u S = 0) → (∀ S, S.card ≠ j - 2 → w S = 0) →
      ‖cinnerB u (H w)‖ ≤ pa' * P1 * δct ^ 2 * Real.sqrt (∑ S, ‖u S‖ ^ 2) * Real.sqrt (∑ S, ‖w S‖ ^ 2) :=
    fun hj2 hjK u w hu hw => by
      have heq : ‖cinnerB u (H w)‖ = ‖cinnerB w (actSiteAll (fun a : U' => hMat x (ω a) (-α) (-β) γ) u)‖ := by
        dsimp [H]; rw [actSiteAll_conjTranspose_mul, hci_sym]
        exact congrArg (fun M => ‖cinnerB w (actSiteAll M u)‖) (funext fun a => hmat_adj a)
      rw [heq]
      refine (schur_offdiag2_le hx0 hx1' ω hω hj2 u w hu hw (γ := γ) (by rwa [hv_adj])).trans ?_
      rw [hpa_adj, hv_adj]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef2 hjK) hpa'_nn)
        (mul_nonneg (Real.sqrt_nonneg (∑ S, ‖u S‖ ^ 2)) (Real.sqrt_nonneg (∑ S, ‖w S‖ ^ 2)))
      linarith only [hm]
  have hz_sL : ∀ (a b : Finset U' → ℂ), (∀ S, a S = 0) → ‖cinnerB a (H b)‖ = 0 := fun a b ha => by
    unfold cinnerB; simp [ha]
  have hz_sR : ∀ (a b : Finset U' → ℂ), (∀ S, b S = 0) → ‖cinnerB a (H b)‖ = 0 := fun a b hb => by
    unfold cinnerB; simp [H, actSiteAll, hb]
  have h00 := hdiag hkK ξ0 hsupp0
  have h11 : ‖cinnerB ξ1 (H ξ1)‖ ≤ pa' * P1 * N1s := hdiag (by omega) ξ1 hsupp1
  have h22 : ‖cinnerB ξ2 (H ξ2)‖ ≤ pa' * P1 * N2s := hdiag (by omega) ξ2 hsupp2
  have hN0_nn : 0 ≤ N0s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN1_nn : 0 ≤ N1s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN2_nn : 0 ≤ N2s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ham_r : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → 2 * Real.sqrt a * Real.sqrt b ≤ a + b := fun a b ha hb => by
    have hs := sq_nonneg (Real.sqrt a - Real.sqrt b)
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb] at hs; linarith only [hs]
  have h01 : ‖cinnerB ξ0 (H ξ1)‖ + ‖cinnerB ξ1 (H ξ0)‖ ≤ pa' * P1 * δct * (N0s + N1s) := by
    by_cases hk1 : 1 ≤ k
    · have a1 := hoff1 hk1 hkK ξ0 ξ1 hsupp0 hsupp1
      have a2 := hoff1' hk1 hkK ξ0 ξ1 hsupp0 hsupp1
      have hm := mul_le_mul_of_nonneg_left (ham_r N0s N1s hN0_nn hN1_nn)
        (mul_nonneg (mul_nonneg hpa'_nn hP1_nn) hδct.le)
      linarith only [a1, a2, hm]
    · rw [hz_sR _ _ (hz1_0 (by omega)), hz_sL _ _ (hz1_0 (by omega)), add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hpa'_nn hP1_nn) hδct.le) (add_nonneg hN0_nn hN1_nn)
  have h12 : ‖cinnerB ξ1 (H ξ2)‖ + ‖cinnerB ξ2 (H ξ1)‖ ≤ pa' * P1 * δct * (N1s + N2s) := by
    by_cases hk2 : 2 ≤ k
    · have a1 := hoff1 (j := k - 1) (by omega) (by omega) ξ1 ξ2 hsupp1 (fun S hS => hsupp2 S (by omega))
      have a2 := hoff1' (j := k - 1) (by omega) (by omega) ξ1 ξ2 hsupp1 (fun S hS => hsupp2 S (by omega))
      have hm := mul_le_mul_of_nonneg_left (ham_r N1s N2s hN1_nn hN2_nn)
        (mul_nonneg (mul_nonneg hpa'_nn hP1_nn) hδct.le)
      linarith only [a1, a2, hm]
    · rw [hz_sR _ _ (hz2_lt (by omega)), hz_sL _ _ (hz2_lt (by omega)), add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hpa'_nn hP1_nn) hδct.le) (add_nonneg hN1_nn hN2_nn)
  have h02 : ‖cinnerB ξ0 (H ξ2)‖ + ‖cinnerB ξ2 (H ξ0)‖ ≤ pa' * P1 * δct ^ 2 * (N0s + N2s) := by
    by_cases hk2 : 2 ≤ k
    · have a1 := hoff2 hk2 hkK ξ0 ξ2 hsupp0 hsupp2
      have a2 := hoff2' hk2 hkK ξ0 ξ2 hsupp0 hsupp2
      have hm := mul_le_mul_of_nonneg_left (ham_r N0s N2s hN0_nn hN2_nn)
        (mul_nonneg (mul_nonneg hpa'_nn hP1_nn) (sq_nonneg δct))
      linarith only [a1, a2, hm]
    · rw [hz_sR _ _ (hz2_lt (by omega)), hz_sL _ _ (hz2_lt (by omega)), add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hpa'_nn hP1_nn) (sq_nonneg δct)) (add_nonneg hN0_nn hN2_nn)
  rw [hH_add, hH_add, hci_addL, hci_addL, hci_addR, hci_addR, hci_addR, hci_addR, hci_addR, hci_addR]
  have ht1 := norm_add_le (cinnerB ξ0 (H ξ0) + cinnerB ξ0 (H ξ1) + cinnerB ξ0 (H ξ2) +
    (cinnerB ξ1 (H ξ0) + cinnerB ξ1 (H ξ1) + cinnerB ξ1 (H ξ2)))
    (cinnerB ξ2 (H ξ0) + cinnerB ξ2 (H ξ1) + cinnerB ξ2 (H ξ2))
  have ht2 := norm_add_le (cinnerB ξ0 (H ξ0) + cinnerB ξ0 (H ξ1) + cinnerB ξ0 (H ξ2))
    (cinnerB ξ1 (H ξ0) + cinnerB ξ1 (H ξ1) + cinnerB ξ1 (H ξ2))
  have ht3 : ∀ a b c : ℂ, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c =>
    (norm_add_le _ _).trans (by linarith only [norm_add_le a b])
  have heq_s : (cinnerB ξ0 (H ξ0) + cinnerB ξ0 (H ξ1) + cinnerB ξ0 (H ξ2) +
      (cinnerB ξ1 (H ξ0) + cinnerB ξ1 (H ξ1) + cinnerB ξ1 (H ξ2)) +
      (cinnerB ξ2 (H ξ0) + cinnerB ξ2 (H ξ1) + cinnerB ξ2 (H ξ2))) =
    cinnerB ξ0 (H ξ0) + (cinnerB ξ0 (H ξ1) + cinnerB ξ0 (H ξ2)) +
      (cinnerB ξ1 (H ξ0) + (cinnerB ξ1 (H ξ1) + cinnerB ξ1 (H ξ2))) +
      (cinnerB ξ2 (H ξ0) + (cinnerB ξ2 (H ξ1) + cinnerB ξ2 (H ξ2))) := by ring
  have hnorm9 : ‖cinnerB ξ0 (H ξ0) + (cinnerB ξ0 (H ξ1) + cinnerB ξ0 (H ξ2)) +
      (cinnerB ξ1 (H ξ0) + (cinnerB ξ1 (H ξ1) + cinnerB ξ1 (H ξ2))) +
      (cinnerB ξ2 (H ξ0) + (cinnerB ξ2 (H ξ1) + cinnerB ξ2 (H ξ2)))‖ ≤
    ‖cinnerB ξ0 (H ξ0)‖ + ‖cinnerB ξ0 (H ξ1)‖ + ‖cinnerB ξ0 (H ξ2)‖ +
      ‖cinnerB ξ1 (H ξ0)‖ + ‖cinnerB ξ1 (H ξ1)‖ + ‖cinnerB ξ1 (H ξ2)‖ +
      ‖cinnerB ξ2 (H ξ0)‖ + ‖cinnerB ξ2 (H ξ1)‖ + ‖cinnerB ξ2 (H ξ2)‖ := by
    rw [← heq_s]
    linarith only [ht1, ht2, ht3 (cinnerB ξ0 (H ξ0)) (cinnerB ξ0 (H ξ1)) (cinnerB ξ0 (H ξ2)),
      ht3 (cinnerB ξ1 (H ξ0)) (cinnerB ξ1 (H ξ1)) (cinnerB ξ1 (H ξ2)),
      ht3 (cinnerB ξ2 (H ξ0)) (cinnerB ξ2 (H ξ1)) (cinnerB ξ2 (H ξ2))]
  exact (congrArg norm heq_s).trans_le (hnorm9.trans (by linarith only [h00, h11, h22, h01, h12, h02]))

private lemma b2e_intra_norms {U : Type*} [Fintype U] [DecidableEq U]
    (u1 u2 : U) (h12 : u1 ≠ u2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ω : U → ℂ) (φ : Finset U → ℝ)
    {δct gapv : ℝ} (hδct : 0 < δct) (hgap0 : 0 ≤ gapv)
    (htw_sq : ‖ω u1 - ω u2‖ ^ 2 = 2 * gapv)
    (hqst : ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 - qVec x (ω u1) (ω u2) 0 1)‖ ^ 2 ≤ 1 ∧
            ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 + qVec x (ω u1) (ω u2) 0 1)‖ ^ 2 ≤ 2 * x ^ 2 * gapv) :
    let U' := {u : U // u ≠ u1 ∧ u ≠ u2}
    let mkSet : Finset U' → Fin 2 → Fin 2 → Finset U := fun S r1 r2 =>
      (if r1 = 1 then {u1} else ∅) ∪ (if r2 = 1 then {u2} else ∅) ∪ S.image Subtype.val
    let ξ0 : Finset U' → ℂ := fun S => star (qVec x (ω u1) (ω u2) 0 0) * (φ (mkSet S 0 0) : ℂ)
    let ξ2 : Finset U' → ℂ := fun S => star (qVec x (ω u1) (ω u2) 1 1) * (φ (mkSet S 1 1) : ℂ)
    let ξ1s : Finset U' → ℂ := fun S =>
      star ((Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 - qVec x (ω u1) (ω u2) 0 1)) *
        ((Real.sqrt 2 : ℂ)⁻¹ * ((φ (mkSet S 1 0) : ℂ) - (φ (mkSet S 0 1) : ℂ)))
    let ξ1t : Finset U' → ℂ := fun S =>
      star ((Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 + qVec x (ω u1) (ω u2) 0 1)) *
        ((Real.sqrt 2 : ℂ)⁻¹ * ((φ (mkSet S 1 0) : ℂ) + (φ (mkSet S 0 1) : ℂ)))
    let mB : ℝ := ∑ S : Finset U, φ S ^ 2
    let eIntE : ℝ := ∑ S : Finset U, (φ (S.image (Equiv.swap u1 u2)) - φ S) ^ 2
    let occSum : ℝ := (∑ S ∈ Finset.univ.filter (fun S : Finset U => u1 ∈ S), φ S ^ 2) +
                      (∑ S ∈ Finset.univ.filter (fun S : Finset U => u2 ∈ S), φ S ^ 2)
    let t : ℝ := x * (1 - x) * gapv
    ((∑ S, ‖ξ0 S‖ ^ 2) + ∑ S, ‖ξ2 S‖ ^ 2 ≤ t * mB) ∧
    (∑ S, ‖(ξ1s + ξ1t) S‖ ^ 2 ≤ (1 + δct) * (eIntE / 4) + (1 + δct⁻¹) * (2 * t * occSum)) := by
  intro U' mkSet ξ0 ξ2 ξ1s ξ1t mB eIntE occSum t
  let emb : Finset U' → Finset U := fun S => S.image Subtype.val
  have hx1' : x ≤ 1 := by linarith only [hx1]
  have ht_nn : 0 ≤ t := mul_nonneg (mul_nonneg hx0 (by linarith only [hx1])) hgap0
  let eU : (Finset U' × Fin 2 × Fin 2) ≃ Finset U :=
    { toFun := fun ⟨S, r1, r2⟩ => mkSet S r1 r2
      invFun := fun A => (Finset.univ.filter fun u : U' => u.1 ∈ A, indB A u1, indB A u2)
      left_inv := fun ⟨S, r1, r2⟩ => by
        have hS : Finset.univ.filter (fun u : U' => u.1 ∈ mkSet S r1 r2) = S := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSet,
            Finset.mem_union, Finset.mem_image]
          fin_cases r1 <;> fin_cases r2 <;> simp [u.2.1, u.2.2]
        have hr1 : indB (mkSet S r1 r2) u1 = r1 := by
          unfold indB; simp only [mkSet, Finset.mem_union, Finset.mem_image]
          have hn : ¬ ∃ u : U', u ∈ S ∧ u.1 = u1 := fun ⟨u, _, he⟩ => u.2.1 he
          fin_cases r1 <;> fin_cases r2 <;> simp [h12, hn]
        have hr2 : indB (mkSet S r1 r2) u2 = r2 := by
          unfold indB; simp only [mkSet, Finset.mem_union, Finset.mem_image]
          have hn : ¬ ∃ u : U', u ∈ S ∧ u.1 = u2 := fun ⟨u, _, he⟩ => u.2.2 he
          fin_cases r1 <;> fin_cases r2 <;> simp [h12.symm, hn]
        exact Prod.ext hS (Prod.ext hr1 hr2)
      right_inv := fun A => by
        ext u; simp only [mkSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hu1 : u = u1
        · subst hu1; unfold indB; by_cases h1 : u ∈ A <;> by_cases h2 : u2 ∈ A <;> simp [h1, h2, h12]
        · by_cases hu2 : u = u2
          · subst hu2; unfold indB; by_cases h1 : u1 ∈ A <;> by_cases h2 : u ∈ A <;> simp [h1, h2, h12.symm]
          · unfold indB; by_cases h1 : u1 ∈ A <;> by_cases h2 : u2 ∈ A <;> simp [h1, h2, hu1, hu2] }
  set N0s : ℝ := ∑ S : Finset U', ‖ξ0 S‖ ^ 2
  set N2s : ℝ := ∑ S : Finset U', ‖ξ2 S‖ ^ 2
  set Nss : ℝ := ∑ S : Finset U', ‖ξ1s S‖ ^ 2
  set Nts : ℝ := ∑ S : Finset U', ‖ξ1t S‖ ^ 2
  have hN02 : N0s + N2s ≤ t * mB := by
    have hq0 := qVec_norm_sq_00 hx0 hx1' (ω u1) (ω u2)
    have hq1 := qVec_norm_sq_11 hx0 hx1' (ω u1) (ω u2)
    rw [htw_sq] at hq0 hq1
    have h0eq : N0s = t * ∑ S : Finset U', φ (mkSet S 0 0) ^ 2 := by
      dsimp [N0s, ξ0]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hq0]; dsimp [t]; ring
    have h2eq : N2s = t * ∑ S : Finset U', φ (mkSet S 1 1) ^ 2 := by
      dsimp [N2s, ξ2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hq1]; dsimp [t]; ring
    have hm_split : mB = ∑ S : Finset U', (φ (mkSet S 0 0) ^ 2 + φ (mkSet S 1 0) ^ 2 +
        φ (mkSet S 0 1) ^ 2 + φ (mkSet S 1 1) ^ 2) := by
      dsimp [mB]; rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, eU, Equiv.coe_fn_mk]; ring
    rw [h0eq, h2eq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ht_nn
    rw [← Finset.sum_add_distrib, hm_split]
    exact Finset.sum_le_sum fun S _ => by linarith only [sq_nonneg (φ (mkSet S 1 0)), sq_nonneg (φ (mkSet S 0 1))]
  have hNss : Nss ≤ eIntE / 4 := by
    have he_eq : eIntE / 4 = (1 / 2 : ℝ) * ∑ S : Finset U', (φ (mkSet S 1 0) - φ (mkSet S 0 1)) ^ 2 := by
      have him_eq : ∀ (S : Finset U') (r1 r2 : Fin 2),
          (mkSet S r1 r2).image (Equiv.swap u1 u2) = mkSet S r2 r1 := fun S r1 r2 => by
        ext u
        have hmem : ∀ x : U, x ∈ mkSet S r1 r2 ↔ Equiv.swap u1 u2 x ∈ mkSet S r2 r1 := fun x => by
          by_cases hx1 : x = u1
          · subst hx1; rw [Equiv.swap_apply_left]; fin_cases r1 <;> fin_cases r2 <;> simp [mkSet, h12, h12.symm]
          · by_cases hx2 : x = u2
            · subst hx2; rw [Equiv.swap_apply_right]; fin_cases r1 <;> fin_cases r2 <;> simp [mkSet, h12, h12.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; fin_cases r1 <;> fin_cases r2 <;> simp [mkSet, hx1, hx2]
        simp only [Finset.mem_image]
        exact ⟨fun ⟨x, hx, he⟩ => by rw [← he]; exact (hmem x).mp hx,
               fun hu => ⟨Equiv.swap u1 u2 u,
                 (hmem (Equiv.swap u1 u2 u)).mpr (by rw [Equiv.swap_apply_self]; exact hu),
                 Equiv.swap_apply_self _ _ _⟩⟩
      dsimp [eIntE]; rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
      have hterm : ∀ S : Finset U', ∑ r : Fin 2 × Fin 2, (φ ((mkSet S r.1 r.2).image (Equiv.swap u1 u2)) - φ (mkSet S r.1 r.2)) ^ 2 =
          2 * (φ (mkSet S 1 0) - φ (mkSet S 0 1)) ^ 2 := fun S => by
        rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, him_eq, sub_self, zero_pow (by decide : 2 ≠ 0)]; ring
      rw [show (∑ S : Finset U', ∑ r : Fin 2 × Fin 2, (φ ((eU (S, r)).image (Equiv.swap u1 u2)) - φ (eU (S, r))) ^ 2) =
          2 * ∑ S : Finset U', (φ (mkSet S 1 0) - φ (mkSet S 0 1)) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => hterm S]; ring
    have hpair_sq : ∀ (a b : ℝ), ‖(Real.sqrt 2 : ℂ)⁻¹ * ((a : ℂ) - (b : ℂ))‖ ^ 2 = (1 / 2 : ℝ) * (a - b) ^ 2 := fun a b => by
      rw [show ((a : ℂ) - (b : ℂ)) = ((a - b : ℝ) : ℂ) by push_cast; rfl,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
      norm_num
    rw [he_eq]; dsimp [Nss, ξ1s]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S _ => ?_
    rw [norm_mul, Complex.norm_conj, mul_pow, hpair_sq, mul_comm]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) hqst.1
  have hNts : Nts ≤ 2 * t * occSum := by
    have hocc_ge : ∑ S : Finset U', (φ (mkSet S 1 0) ^ 2 + φ (mkSet S 0 1) ^ 2) ≤ occSum := by
      have h1_eq : ∑ A ∈ Finset.univ.filter (fun A : Finset U => u1 ∈ A), φ A ^ 2 =
          ∑ S : Finset U', (φ (mkSet S 1 0) ^ 2 + φ (mkSet S 1 1) ^ 2) := by
        rw [Finset.sum_filter, ← Equiv.sum_comp eU, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Fintype.sum_prod_type]
        have hn1 : u1 ∉ S.image Subtype.val := fun h => by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2.1 hw
        simp only [Fin.sum_univ_two, eU, Equiv.coe_fn_mk, mkSet,
          show (0 : Fin 2) ≠ 1 by decide, ite_true, ite_false, Finset.empty_union, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false,
          h12, hn1, true_or, or_true]; ring
      have h2_eq : ∑ A ∈ Finset.univ.filter (fun A : Finset U => u2 ∈ A), φ A ^ 2 =
          ∑ S : Finset U', (φ (mkSet S 0 1) ^ 2 + φ (mkSet S 1 1) ^ 2) := by
        rw [Finset.sum_filter, ← Equiv.sum_comp eU, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Fintype.sum_prod_type]
        have hn2 : u2 ∉ S.image Subtype.val := fun h => by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2.2 hw
        simp only [Fin.sum_univ_two, eU, Equiv.coe_fn_mk, mkSet,
          show (0 : Fin 2) ≠ 1 by decide, ite_true, ite_false, Finset.empty_union, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false,
          h12.symm, hn2, true_or, or_true]; ring
      dsimp [occSum]; rw [h1_eq, h2_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun S _ => by linarith only [sq_nonneg (φ (mkSet S 1 1))]
    have hqt_le : ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 + qVec x (ω u1) (ω u2) 0 1)‖ ^ 2 ≤ 2 * t := by
      refine hqst.2.trans ?_; dsimp [t]
      have hx2 : 2 * x ^ 2 ≤ 2 * (x * (1 - x)) := by nlinarith only [hx0, hx1]
      exact (show 2 * x ^ 2 * gapv ≤ 2 * (x * (1 - x)) * gapv from mul_le_mul_of_nonneg_right hx2 hgap0).trans_eq (by ring)
    have hpair_add_sq : ∀ (a b : ℝ), ‖(Real.sqrt 2 : ℂ)⁻¹ * ((a : ℂ) + (b : ℂ))‖ ^ 2 = (1 / 2 : ℝ) * (a + b) ^ 2 := fun a b => by
      rw [show ((a : ℂ) + (b : ℂ)) = ((a + b : ℝ) : ℂ) by push_cast; rfl,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
      norm_num
    calc Nts = ∑ S : Finset U', ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 + qVec x (ω u1) (ω u2) 0 1)‖ ^ 2 *
              ((1 / 2 : ℝ) * (φ (mkSet S 1 0) + φ (mkSet S 0 1)) ^ 2) := by
            dsimp [Nts, ξ1t]; refine Finset.sum_congr rfl fun S _ => ?_
            rw [norm_mul, Complex.norm_conj, mul_pow, hpair_add_sq]
      _ ≤ (2 * t) * ∑ S : Finset U', (φ (mkSet S 1 0) ^ 2 + φ (mkSet S 0 1) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S _ => ?_
            have ha : (1 / 2 : ℝ) * (φ (mkSet S 1 0) + φ (mkSet S 0 1)) ^ 2 ≤
                φ (mkSet S 1 0) ^ 2 + φ (mkSet S 0 1) ^ 2 := by
              nlinarith only [sq_nonneg (φ (mkSet S 1 0) - φ (mkSet S 0 1))]
            exact mul_le_mul hqt_le ha (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) ht_nn)
      _ ≤ 2 * t * occSum := mul_le_mul_of_nonneg_left hocc_ge (mul_nonneg (by norm_num) ht_nn)
  have hN1s : ∑ S, ‖(ξ1s + ξ1t) S‖ ^ 2 ≤ (1 + δct) * (eIntE / 4) + (1 + δct⁻¹) * (2 * t * occSum) := by
    have hpt : ∀ S : Finset U', ‖ξ1s S + ξ1t S‖ ^ 2 ≤ (1 + δct) * ‖ξ1s S‖ ^ 2 + (1 + δct⁻¹) * ‖ξ1t S‖ ^ 2 := fun S => by
      have h1 : ‖ξ1s S + ξ1t S‖ ≤ ‖ξ1s S‖ + ‖ξ1t S‖ := norm_add_le _ _
      have h2 : ‖ξ1s S + ξ1t S‖ ^ 2 ≤ (‖ξ1s S‖ + ‖ξ1t S‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have ham : 2 * ‖ξ1s S‖ * ‖ξ1t S‖ ≤ δct * ‖ξ1s S‖ ^ 2 + δct⁻¹ * ‖ξ1t S‖ ^ 2 := by
        have hs := sq_nonneg (Real.sqrt δct * ‖ξ1s S‖ - (Real.sqrt δct)⁻¹ * ‖ξ1t S‖)
        have hst : Real.sqrt δct * (Real.sqrt δct)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδct).ne'
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hδct.le, inv_pow, Real.sq_sqrt hδct.le] at hs
        have hmid : 2 * (Real.sqrt δct * ‖ξ1s S‖) * ((Real.sqrt δct)⁻¹ * ‖ξ1t S‖) = 2 * (‖ξ1s S‖ * ‖ξ1t S‖) := by
          calc _ = 2 * (Real.sqrt δct * (Real.sqrt δct)⁻¹) * (‖ξ1s S‖ * ‖ξ1t S‖) := by ring
            _ = _ := by rw [hst, mul_one]
        linarith only [hs, hmid]
      linarith only [h2, ham, show (‖ξ1s S‖ + ‖ξ1t S‖) ^ 2 = ‖ξ1s S‖ ^ 2 + 2 * ‖ξ1s S‖ * ‖ξ1t S‖ + ‖ξ1t S‖ ^ 2 by ring]
    calc ∑ S, ‖(ξ1s + ξ1t) S‖ ^ 2 ≤ ∑ S, ((1 + δct) * ‖ξ1s S‖ ^ 2 + (1 + δct⁻¹) * ‖ξ1t S‖ ^ 2) :=
            Finset.sum_le_sum fun S _ => hpt S
      _ = (1 + δct) * Nss + (1 + δct⁻¹) * Nts := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 + δct) * (eIntE / 4) + (1 + δct⁻¹) * (2 * t * occSum) := by
            have h1 := mul_le_mul_of_nonneg_left hNss (by linarith only [hδct] : (0 : ℝ) ≤ 1 + δct)
            have h2 := mul_le_mul_of_nonneg_left hNts (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) (inv_nonneg.mpr hδct.le))
            linarith only [h1, h2]
  exact ⟨hN02, hN1s⟩

/-- Bound on the single-block singlet energy term `⟨ξ, H_{U'} ξ⟩` for an intra-block edge `u1 ≠ u2`. -/
lemma intra_edge_kernel_le {U : Type*} [Fintype U] [DecidableEq U]
    (u1 u2 : U) (h12 : u1 ≠ u2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ω : U → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {k K : ℕ} (hkK : k ≤ K)
    (φ : Finset U → ℝ) (hsupp : ∀ S, S.card ≠ k → φ S = 0)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2)
    {δct gapv sin2v : ℝ} (hδct : 0 < δct) (hδct1 : δct ≤ 1 / 4)
    (hgap0 : 0 ≤ gapv) (hgap_half : gapv ≤ 1 / 2)
    (hschur : 4 * (K : ℝ) * (Fintype.card U : ℝ) * vNorm α β ^ 2 ≤ δct ^ 2)
    (htw_sq : ‖ω u1 - ω u2‖ ^ 2 = 2 * gapv)
    (hqst : ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 - qVec x (ω u1) (ω u2) 0 1)‖ ^ 2 ≤ 1 ∧
            ‖(Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 + qVec x (ω u1) (ω u2) 0 1)‖ ^ 2 ≤ 2 * x ^ 2 * gapv) :
    let U' := {u : U // u ≠ u1 ∧ u ≠ u2}
    let ψ : Finset U → ℂ := actSiteAll (fun u => rotMat x (ω u)) (fun S => (φ S : ℂ))
    let mB : ℝ := ∑ S : Finset U, φ S ^ 2
    let eIntE : ℝ := ∑ S : Finset U, (φ (S.image (Equiv.swap u1 u2)) - φ S) ^ 2
    let occSum : ℝ := (∑ S ∈ Finset.univ.filter (fun S : Finset U => u1 ∈ S), φ S ^ 2) +
                      (∑ S ∈ Finset.univ.filter (fun S : Finset U => u2 ∈ S), φ S ^ 2)
    let _ := sin2v
    ‖(1 / 2 : ℂ) * (cinnerB ψ (actAllB (su2 α β γ) ψ) -
        cinnerB ψ (actAllB (su2 α β γ) (swapStateB u1 u2 ψ)))‖ ≤
      (∏ u : U', ‖polyF x (ω u.1) α β γ‖) *
        (1 + 4 * (Fintype.card U : ℝ) * vNorm α β ^ 2) ^ K *
        ((1 + 4 * δct) * (eIntE / 4) + (1 + 2 * δct) * (x * (1 - x) * gapv * mB) +
          10 * δct⁻¹ * (x * (1 - x) * gapv * occSum)) := by
  intro U' ψ mB eIntE occSum _
  have hx1' : x ≤ 1 := by linarith
  have hfac := singlet_pair_factor u1 u2 h12 hx0 hx1' ω hω (fun S => (φ S : ℂ)) α β γ
  rw [hfac]
  let emb : Finset U' → Finset U := fun S => S.image Subtype.val
  let mkSet : Finset U' → Fin 2 → Fin 2 → Finset U := fun S r1 r2 =>
    (if r1 = 1 then {u1} else ∅) ∪ (if r2 = 1 then {u2} else ∅) ∪ emb S
  let ξ0 : Finset U' → ℂ := fun S => star (qVec x (ω u1) (ω u2) 0 0) * (φ (mkSet S 0 0) : ℂ)
  let ξ2 : Finset U' → ℂ := fun S => star (qVec x (ω u1) (ω u2) 1 1) * (φ (mkSet S 1 1) : ℂ)
  let ξ1s : Finset U' → ℂ := fun S =>
    star ((Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 - qVec x (ω u1) (ω u2) 0 1)) *
      ((Real.sqrt 2 : ℂ)⁻¹ * ((φ (mkSet S 1 0) : ℂ) - (φ (mkSet S 0 1) : ℂ)))
  let ξ1t : Finset U' → ℂ := fun S =>
    star ((Real.sqrt 2 : ℂ)⁻¹ * (qVec x (ω u1) (ω u2) 1 0 + qVec x (ω u1) (ω u2) 0 1)) *
      ((Real.sqrt 2 : ℂ)⁻¹ * ((φ (mkSet S 1 0) : ℂ) + (φ (mkSet S 0 1) : ℂ)))
  let ξ1 : Finset U' → ℂ := ξ1s + ξ1t
  have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := b2e_sqrt2_inv_sq
  have hξ_decomp : (fun S : Finset U' => ∑ r1 : Fin 2, ∑ r2 : Fin 2,
      star (qVec x (ω u1) (ω u2) r1 r2) * (φ (mkSet S r1 r2) : ℂ)) = ξ0 + ξ1 + ξ2 := by
    funext S; simp only [Pi.add_apply, ξ0, ξ1, ξ1s, ξ1t, ξ2, Fin.sum_univ_two, star_mul',
      star_sub, star_add, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    linear_combination (-(starRingEnd ℂ (qVec x (ω u1) (ω u2) 1 0) * (φ (mkSet S 1 0) : ℂ) +
      starRingEnd ℂ (qVec x (ω u1) (ω u2) 0 1) * (φ (mkSet S 0 1) : ℂ))) * (2 * hsq2)
  change ‖cinnerB (fun S : Finset U' => ∑ r1 : Fin 2, ∑ r2 : Fin 2,
      star (qVec x (ω u1) (ω u2) r1 r2) * (φ (mkSet S r1 r2) : ℂ))
    (actSiteAll (fun u : U' => hMat x (ω u.1) α β γ) _)‖ ≤ _
  rw [hξ_decomp]
  set H : (Finset U' → ℂ) → (Finset U' → ℂ) := actSiteAll (fun u : U' => hMat x (ω u.1) α β γ)
  set pa' : ℝ := ∏ u : U', ‖polyF x (ω u.1) α β γ‖
  set P1 : ℝ := (1 + 4 * (Fintype.card U : ℝ) * vNorm α β ^ 2) ^ K
  set t : ℝ := x * (1 - x) * gapv
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith
  have hpa'_nn : 0 ≤ pa' := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hP1_ge : ∀ j ≤ K, (1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2) ^ j ≤ P1 := fun j hj => by
    have hcard : (Fintype.card U' : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_subtype_le _
    exact (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (vNorm α β)] :
      1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2 ≤ 1 + 4 * (Fintype.card U : ℝ) * vNorm α β ^ 2) j).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) (Fintype.card U)]) hj)
  have hcard_mk : ∀ (S : Finset U') (r1 r2 : Fin 2),
      (mkSet S r1 r2).card = S.card + r1.val + r2.val := fun S r1 r2 => by
    have hne_emb : ∀ u ∈ ({u1, u2} : Finset U), u ∉ emb S := fun u hu he => by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h <;> [exact w.2.1 h; exact w.2.2 h]
    have hce : (emb S).card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    fin_cases r1 <;> fin_cases r2 <;>
      simp only [mkSet, Fin.zero_eta, Fin.mk_one, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide,
        ite_true, ite_false, Fin.val_zero, Fin.val_one, Finset.empty_union, Finset.union_empty, add_zero]
    · exact hce
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr (hne_emb u2 (by simp))),
        Finset.card_singleton, hce]; omega
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr (hne_emb u1 (by simp))),
        Finset.card_singleton, hce]; omega
    · have hd1 : Disjoint ({u1} : Finset U) {u2} := Finset.disjoint_singleton.mpr h12
      have hd2 : Disjoint ({u1} ∪ {u2} : Finset U) (emb S) := Finset.disjoint_left.mpr fun u hu he => by
        simp only [Finset.mem_union, Finset.mem_singleton] at hu
        exact hne_emb u (by simp [hu]) he
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, Finset.card_singleton, hce]; omega
  have hsupp0 : ∀ S : Finset U', S.card ≠ k → ξ0 S = 0 := fun S hS => by
    dsimp [ξ0]; rw [hsupp _ (by rw [hcard_mk]; omega)]; simp
  have hsupp1s : ∀ S : Finset U', S.card ≠ k - 1 → ξ1s S = 0 := fun S hS => by
    dsimp [ξ1s]
    by_cases hk0 : k = 0
    · rw [hsupp (mkSet S 1 0) (by rw [hcard_mk]; omega), hsupp (mkSet S 0 1) (by rw [hcard_mk]; omega)]; simp
    · rw [hsupp (mkSet S 1 0) (by rw [hcard_mk]; omega), hsupp (mkSet S 0 1) (by rw [hcard_mk]; omega)]; simp
  have hsupp1t : ∀ S : Finset U', S.card ≠ k - 1 → ξ1t S = 0 := fun S hS => by
    dsimp [ξ1t]
    by_cases hk0 : k = 0
    · rw [hsupp (mkSet S 1 0) (by rw [hcard_mk]; omega), hsupp (mkSet S 0 1) (by rw [hcard_mk]; omega)]; simp
    · rw [hsupp (mkSet S 1 0) (by rw [hcard_mk]; omega), hsupp (mkSet S 0 1) (by rw [hcard_mk]; omega)]; simp
  have hsupp1 : ∀ S : Finset U', S.card ≠ k - 1 → ξ1 S = 0 := fun S hS => by
    dsimp [ξ1]; rw [hsupp1s S hS, hsupp1t S hS, add_zero]
  have hsupp2 : ∀ S : Finset U', S.card ≠ k - 2 → ξ2 S = 0 := fun S hS => by
    dsimp [ξ2]
    by_cases hk2 : k < 2
    · rw [hsupp (mkSet S 1 1) (by rw [hcard_mk]; omega)]; simp
    · rw [hsupp (mkSet S 1 1) (by rw [hcard_mk]; omega)]; simp
  obtain ⟨hN02, hN1s⟩ := b2e_intra_norms u1 u2 h12 hx0 hx1 ω φ hδct hgap0 htw_sq hqst
  set N0s : ℝ := ∑ S : Finset U', ‖ξ0 S‖ ^ 2
  set N2s : ℝ := ∑ S : Finset U', ‖ξ2 S‖ ^ 2
  set N1s : ℝ := ∑ S : Finset U', ‖ξ1 S‖ ^ 2
  -- Expand `cinnerB (ξ0 + ξ1 + ξ2) (H (ξ0 + ξ1 + ξ2))` into 9 terms and apply Schur bounds!
  have hd_nn : ‖cinnerB (ξ0 + ξ1 + ξ2) (H (ξ0 + ξ1 + ξ2))‖ ≤
      pa' * P1 * ((1 + δct + δct ^ 2) * (N0s + N2s) + (1 + 2 * δct) * N1s) :=
    b2e_intra_schur hx0 hx1' (fun u : U' => ω u.1) (fun u => hω u.1) hkK (Fintype.card_subtype_le _)
      hv hδct hschur ξ0 ξ1 ξ2 hsupp0 hsupp1 hsupp2
      (fun hk0 S => by
        dsimp [ξ1, ξ1s, ξ1t]
        rw [hsupp (mkSet S 1 0) (by rw [hcard_mk]; omega), hsupp (mkSet S 0 1) (by rw [hcard_mk]; omega)]; simp)
      (fun hk2 S => by
        dsimp [ξ2]; rw [hsupp (mkSet S 1 1) (by rw [hcard_mk]; omega)]; simp)
  have h1c : (1 + δct + δct ^ 2) ≤ 1 + 2 * δct := by nlinarith only [hδct, hδct1]
  have h2c : (1 + 2 * δct) * (1 + δct) ≤ 1 + 4 * δct := by nlinarith only [hδct, hδct1]
  have h3c : (1 + 2 * δct) * (1 + δct⁻¹) * 2 ≤ 10 * δct⁻¹ := by
    have hmul : (1 + 2 * δct) * (δct + 1) * 2 ≤ 10 := by nlinarith only [hδct, hδct1]
    have h := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hδct.le)
    have hL : (1 + 2 * δct) * (δct + 1) * 2 * δct⁻¹ = (1 + 2 * δct) * (1 + δct⁻¹) * 2 := by
      field_simp [hδct.ne']
    linarith only [h, hL]
  have hP1_nn : 0 ≤ P1 := pow_nonneg (by nlinarith only [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) (Fintype.card U)]) _
  refine hd_nn.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hpa'_nn hP1_nn))
  have hN02_nn : 0 ≤ N0s + N2s := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hstep1 : (1 + δct + δct ^ 2) * (N0s + N2s) ≤ (1 + 2 * δct) * (t * mB) :=
    (mul_le_mul_of_nonneg_right h1c hN02_nn).trans (mul_le_mul_of_nonneg_left hN02 (by linarith only [hδct]))
  have hstep2 : (1 + 2 * δct) * N1s ≤ (1 + 4 * δct) * (eIntE / 4) + 10 * δct⁻¹ * (t * occSum) := by
    have h1 := mul_le_mul_of_nonneg_left hN1s (by linarith only [hδct] : (0 : ℝ) ≤ 1 + 2 * δct)
    have he_nn : 0 ≤ eIntE / 4 := div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have hocc_nn : 0 ≤ occSum := add_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Finset.sum_nonneg fun S _ => sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h2c he_nn
    have h3 := mul_le_mul_of_nonneg_right h3c (mul_nonneg ht_nn hocc_nn)
    linarith only [h1, h2, h3]
  linarith only [hstep1, hstep2]

private lemma b2e_cross_blk_bd {U : Type*} [Fintype U] [DecidableEq U]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1' : x ≤ 1)
    {K M : ℕ} {α β γ δct : ℝ} (hv : vNorm α β ≤ 1 / 2) (hδct : 0 < δct)
    (h1_le_δ : 2 * vNorm α β * Real.sqrt ((K : ℝ) * (M : ℝ)) ≤ δct)
    (u0 : U) (ω : U → ℂ) (hω : ∀ u, ‖ω u‖ = 1)
    {k : ℕ} (hkK : k ≤ K) (hUM : Fintype.card U ≤ M) (φ : Finset U → ℝ) (hsupp : ∀ S, S.card ≠ k → φ S = 0) :
    let U' := {u : U // u ≠ u0}
    let ξ : Fin 2 → Finset U' → ℂ := fun r S =>
      (φ (if r = 1 then insert u0 (S.image Subtype.val) else S.image Subtype.val) : ℂ)
    let mB : ℝ := ∑ S : Finset U, φ S ^ 2
    let occ : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset U => u0 ∈ S), φ S ^ 2
    let D : ℝ := (∏ u : U', ‖polyF x (ω u.1) α β γ‖) * (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ K
    let F : Fin 2 → Fin 2 → ℂ := fun r s => cinnerB (ξ r) (actSiteAll (fun u : U' => hMat x (ω u.1) α β γ) (ξ s))
    0 ≤ occ ∧ occ ≤ mB ∧
    ‖F 0 0‖ ≤ D * (mB - occ) ∧ ‖F 1 1‖ ≤ D * occ ∧
    ‖F 1 0‖ ≤ D * δct * Real.sqrt (mB - occ) * Real.sqrt occ ∧
    ‖F 0 1‖ ≤ D * δct * Real.sqrt (mB - occ) * Real.sqrt occ := by
  intro U' ξ mB occ D F
  have hsu2_adj : (su2 α β γ)ᴴ = su2 (-α) (-β) γ := b2e_su2_adj α β γ
  have hv_adj : vNorm (-α) (-β) = vNorm α β := by unfold vNorm; simp [Real.sin_neg, Real.cos_neg]
  let eB : (Finset U' × Fin 2) ≃ Finset U :=
    { toFun := fun ⟨S, r⟩ => if r = 1 then insert u0 (S.image Subtype.val) else S.image Subtype.val
      invFun := fun A => (Finset.univ.filter fun u : U' => u.1 ∈ A, indB A u0)
      left_inv := fun ⟨S, r⟩ => by
        have hn : u0 ∉ S.image Subtype.val := fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
        have hS : Finset.univ.filter (fun u : U' => u.1 ∈ (if r = 1 then insert u0 (S.image Subtype.val) else S.image Subtype.val)) = S := by
          ext u; fin_cases r <;> simp [u.2]
        have hr : indB (if r = 1 then insert u0 (S.image Subtype.val) else S.image Subtype.val) u0 = r := by
          unfold indB; fin_cases r <;> simp [hn]
        exact Prod.ext hS hr
      right_inv := fun A => by
        ext u; by_cases hu : u = u0
        · subst hu; unfold indB; by_cases h : u ∈ A <;> simp [h]
        · unfold indB; by_cases h : u0 ∈ A <;> simp [h, hu] }
  have hcard_i : ∀ (S : Finset U') (r : Fin 2), (eB (S, r)).card = S.card + r.val := fun S r => by
    have hn : u0 ∉ S.image Subtype.val := fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
    have hce : (S.image Subtype.val).card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    fin_cases r <;> simp [eB, hce, hn]
  have hsupp0 : ∀ S : Finset U', S.card ≠ k → ξ 0 S = 0 := fun S hS => by
    dsimp [ξ]; rw [hsupp _ (by simpa [eB] using (hcard_i S 0).trans_ne (by simpa using hS))]; simp
  have hsupp1 : ∀ S : Finset U', S.card ≠ k - 1 → ξ 1 S = 0 := fun S hS => by
    dsimp [ξ]
    have hne : (insert u0 (S.image Subtype.val)).card ≠ k := by
      have hci : (insert u0 (S.image Subtype.val)).card = S.card + 1 := by
        simpa [eB] using hcard_i S 1
      by_cases hk0 : k = 0 <;> omega
    rw [hsupp _ hne]; simp
  have hoc_eq : occ = ∑ S : Finset U', φ (eB (S, 1)) ^ 2 := by
    dsimp [occ]; rw [Finset.sum_filter, ← Equiv.sum_comp eB, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hn : u0 ∉ S.image Subtype.val := fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h; exact w.2 hw
    simp [eB, hn]
  have hn0 : ∑ S : Finset U', ‖ξ 0 S‖ ^ 2 = mB - occ := by
    have hm_sp : mB = (∑ S : Finset U', φ (eB (S, 0)) ^ 2) + ∑ S : Finset U', φ (eB (S, 1)) ^ 2 := by
      dsimp [mB]; rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two]; exact Finset.sum_add_distrib
    have h0e : ∑ S : Finset U', ‖ξ 0 S‖ ^ 2 = ∑ S : Finset U', φ (eB (S, 0)) ^ 2 :=
      Finset.sum_congr rfl fun S _ => by dsimp [ξ, eB]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith
  have hn1 : ∑ S : Finset U', ‖ξ 1 S‖ ^ 2 = occ := by
    rw [hoc_eq]; exact Finset.sum_congr rfl fun S _ => by dsimp [ξ, eB]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hocc_nn : 0 ≤ occ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hocc_le : occ ≤ mB := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hP1_ge : ∀ j ≤ K, (1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2) ^ j ≤
      (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ K := fun j hj => by
    have hc : (Fintype.card U' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Fintype.card_subtype_le _).trans hUM
    exact (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (vNorm α β)] :
      1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2 ≤ 1 + 4 * (M : ℝ) * vNorm α β ^ 2) j).trans
      (pow_le_pow_right₀ (by nlinarith [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) M]) hj)
  have hpa_nn : 0 ≤ ∏ u : U', ‖polyF x (ω u.1) α β γ‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hF00 : ‖F 0 0‖ ≤ D * (mB - occ) := by
    have h := schur_diag_le hx0 hx1' (fun u : U' => ω u.1) (fun u => hω u.1) (ξ 0) hsupp0 (γ := γ) hv
    rw [hn0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP1_ge k hkK) hpa_nn) (by linarith))
  have hF11 : ‖F 1 1‖ ≤ D * occ := by
    have h := schur_diag_le hx0 hx1' (fun u : U' => ω u.1) (fun u => hω u.1) (ξ 1) hsupp1 (γ := γ) hv
    rw [hn1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP1_ge (k - 1) (by omega)) hpa_nn) hocc_nn)
  have hoff_aux : ∀ (a' b' c' : ℝ), vNorm a' b' = vNorm α β →
      (∏ u : U', ‖polyF x (ω u.1) a' b' c'‖) = ∏ u : U', ‖polyF x (ω u.1) α β γ‖ →
      ‖cinnerB (ξ 1) (actSiteAll (fun u : U' => hMat x (ω u.1) a' b' c') (ξ 0))‖ ≤
        D * δct * Real.sqrt (mB - occ) * Real.sqrt occ := fun a' b' c' hve hpe => by
    by_cases hk1 : 1 ≤ k
    · have h := schur_offdiag1_le hx0 hx1' (fun u : U' => ω u.1) (fun u => hω u.1) hk1 (ξ 0) (ξ 1) hsupp0 hsupp1
        (γ := c') (by rwa [hve])
      rw [hn0, hn1, hve, hpe] at h
      have hc : 2 * vNorm α β * Real.sqrt ((k : ℝ) * (Fintype.card U' : ℝ)) *
          (1 + 4 * (Fintype.card U' : ℝ) * vNorm α β ^ 2) ^ k ≤
          (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ K * δct := by
        have hsr : Real.sqrt ((k : ℝ) * (Fintype.card U' : ℝ)) ≤ Real.sqrt ((K : ℝ) * (M : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hkK)
            (by exact_mod_cast (Fintype.card_subtype_le _).trans hUM) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        have h1 : 2 * vNorm α β * Real.sqrt ((k : ℝ) * (Fintype.card U' : ℝ)) ≤ δct :=
          (mul_le_mul_of_nonneg_left hsr (mul_nonneg (by norm_num) (vNorm_nonneg α β))).trans h1_le_δ
        exact (mul_le_mul h1 (hP1_ge k hkK)
          (pow_nonneg (by nlinarith [sq_nonneg (vNorm α β), Nat.cast_nonneg (α := ℝ) (Fintype.card U')]) _)
          hδct.le).trans_eq (mul_comm _ _)
      refine h.trans ?_
      have hnn := mul_nonneg (Real.sqrt_nonneg (mB - occ)) (Real.sqrt_nonneg occ)
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hpa_nn) hnn
      dsimp [D]; linarith only [hm]
    · have hz1 : ∀ S : Finset U', ξ 1 S = 0 := fun S => by
        dsimp [ξ]; rw [hsupp _ (by
          have hci : (insert u0 (S.image Subtype.val)).card = S.card + 1 := by
            simpa [eB] using hcard_i S 1
          omega)]; simp
      unfold cinnerB; simp [hz1]; positivity
  have hF10 := hoff_aux α β γ rfl rfl
  have hF01 : ‖F 0 1‖ ≤ D * δct * Real.sqrt (mB - occ) * Real.sqrt occ := by
    have hmat_adj : ∀ u : U', (hMat x (ω u.1) α β γ)ᴴ = hMat x (ω u.1) (-α) (-β) γ := fun u => by
      unfold hMat; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hsu2_adj, Matrix.mul_assoc]
    have hpe : (∏ u : U', ‖polyF x (ω u.1) (-α) (-β) γ‖) = ∏ u : U', ‖polyF x (ω u.1) α β γ‖ :=
      Finset.prod_congr rfl fun u _ => by rw [b2e_polyF_conj, norm_star]
    have heq : ‖F 0 1‖ = ‖cinnerB (ξ 1) (actSiteAll (fun u : U' => hMat x (ω u.1) (-α) (-β) γ) (ξ 0))‖ := by
      dsimp [F]; rw [actSiteAll_conjTranspose_mul]
      have hsym : ∀ (a b : Finset U' → ℂ), ‖cinnerB a b‖ = ‖cinnerB b a‖ := fun a b => by
        have : cinnerB a b = star (cinnerB b a) := by
          unfold cinnerB; rw [star_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]
        rw [this, norm_star]
      rw [hsym]; exact congrArg (fun M => ‖cinnerB (ξ 1) (actSiteAll M (ξ 0))‖) (funext fun u => hmat_adj u)
    rw [heq]; exact hoff_aux (-α) (-β) γ hv_adj hpe
  exact ⟨hocc_nn, hocc_le, hF00, hF11, hF10, hF01⟩

private lemma b2e_cross_tri {q : Fin 2 → Fin 2 → ℂ} {F1 F2 : Fin 2 → Fin 2 → ℂ}
    {q0 q1 A1 B1 A2 B2 D1 D2 δct : ℝ}
    (hq0_nn : 0 ≤ q0) (hq1_nn : 0 ≤ q1) (hA1_nn : 0 ≤ A1) (hB1_nn : 0 ≤ B1)
    (hA2_nn : 0 ≤ A2) (hB2_nn : 0 ≤ B2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hδct : 0 ≤ δct)
    (hq00 : ‖q 0 0‖ = q0) (hq11 : ‖q 1 1‖ = q0) (hq10 : ‖q 1 0‖ = q1) (hq01 : ‖q 0 1‖ = q1)
    (h1_00 : ‖F1 0 0‖ ≤ D1 * (A1 * A1)) (h1_11 : ‖F1 1 1‖ ≤ D1 * (B1 * B1))
    (h1_10 : ‖F1 1 0‖ ≤ D1 * δct * A1 * B1) (h1_01 : ‖F1 0 1‖ ≤ D1 * δct * A1 * B1)
    (h2_00 : ‖F2 0 0‖ ≤ D2 * (A2 * A2)) (h2_11 : ‖F2 1 1‖ ≤ D2 * (B2 * B2))
    (h2_10 : ‖F2 1 0‖ ≤ D2 * δct * A2 * B2) (h2_01 : ‖F2 0 1‖ ≤ D2 * δct * A2 * B2) :
    let v0 := q0 * A1 * A2
    let v1 := q1 * B1 * A2
    let v2 := q1 * A1 * B2
    let v3 := q0 * B1 * B2
    ‖∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      q r1 r2 * star (q s1 s2) * F1 r1 s1 * F2 r2 s2‖ ≤
      D1 * D2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 +
        2 * δct * (v0 * v1 + v0 * v2 + v1 * v3 + v2 * v3) +
        2 * δct ^ 2 * (v0 * v3 + v1 * v2)) := by
  intro v0 v1 v2 v3
  have h1_le : ∀ r s : Fin 2, ‖F1 r s‖ ≤ D1 * (if r = 0 then A1 else B1) * (if s = 0 then A1 else B1) * (if r = s then 1 else δct) := by
    intro r s; fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    · linarith only [h1_00]
    · linarith only [h1_01]
    · linarith only [h1_10]
    · linarith only [h1_11]
  have h2_le : ∀ r s : Fin 2, ‖F2 r s‖ ≤ D2 * (if r = 0 then A2 else B2) * (if s = 0 then A2 else B2) * (if r = s then 1 else δct) := by
    intro r s; fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    · linarith only [h2_00]
    · linarith only [h2_01]
    · linarith only [h2_10]
    · linarith only [h2_11]
  have hq_eq : ∀ r1 r2 : Fin 2, ‖q r1 r2‖ = if r1 = r2 then q0 else q1 := by
    intro r1 r2; fin_cases r1 <;> fin_cases r2 <;> simp [hq00, hq11, hq10, hq01]
  have hpt : ∀ r1 r2 s1 s2 : Fin 2,
      ‖q r1 r2 * star (q s1 s2) * F1 r1 s1 * F2 r2 s2‖ ≤
      D1 * D2 * (((if r1 = r2 then q0 else q1) * (if r1 = 0 then A1 else B1) * (if r2 = 0 then A2 else B2)) *
        ((if s1 = s2 then q0 else q1) * (if s1 = 0 then A1 else B1) * (if s2 = 0 then A2 else B2)) *
        (if r1 = s1 then 1 else δct) * (if r2 = s2 then 1 else δct)) := fun r1 r2 s1 s2 => by
    rw [norm_mul, norm_mul, norm_mul, norm_star, mul_assoc (‖q r1 r2‖ * ‖q s1 s2‖), hq_eq, hq_eq]
    have hq_nn : ∀ a b : Fin 2, 0 ≤ (if a = b then q0 else q1) := fun a b => by split_ifs <;> assumption
    have h1_nn : ∀ a : Fin 2, 0 ≤ (if a = 0 then A1 else B1) := fun a => by split_ifs <;> assumption
    have h2_nn : ∀ a : Fin 2, 0 ≤ (if a = 0 then A2 else B2) := fun a => by split_ifs <;> assumption
    have hd_nn : ∀ a b : Fin 2, 0 ≤ (if a = b then (1 : ℝ) else δct) := fun a b => by
      split_ifs <;> [exact zero_le_one; exact hδct]
    have hm := mul_le_mul (h1_le r1 s1) (h2_le r2 s2) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hD1 (h1_nn r1)) (h1_nn s1)) (hd_nn r1 s1))
    exact (mul_le_mul_of_nonneg_left hm (mul_nonneg (hq_nn r1 r2) (hq_nn s1 s2))).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r1 _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun r2 _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s1 _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s2 _ => hpt r1 r2 s1 s2)))).trans_eq ?_)
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; dsimp [v0, v1, v2, v3]; ring

/-- Bound on the cross-block singlet energy term for two distinct blocks `(U1, u1)` and `(U2, u2)`. -/
lemma cross_edge_kernel_le {U1 U2 : Type*} [Fintype U1] [DecidableEq U1]
    [Fintype U2] [DecidableEq U2]
    (u1 : U1) (u2 : U2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (ω1 : U1 → ℂ) (hω1 : ∀ u, ‖ω1 u‖ = 1)
    (ω2 : U2 → ℂ) (hω2 : ∀ u, ‖ω2 u‖ = 1)
    {k1 k2 K M : ℕ} (hk1K : k1 ≤ K) (hk2K : k2 ≤ K)
    (hU1M : Fintype.card U1 ≤ M) (hU2M : Fintype.card U2 ≤ M)
    (φ1 : Finset U1 → ℝ) (hsupp1 : ∀ S, S.card ≠ k1 → φ1 S = 0)
    (φ2 : Finset U2 → ℝ) (hsupp2 : ∀ S, S.card ≠ k2 → φ2 S = 0)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2)
    {δct gapv : ℝ} (hδct : 0 < δct) (hδct1 : δct ≤ 1 / 4)
    (hgap0 : 0 ≤ gapv) (hgap_half : gapv ≤ 1 / 2)
    (hschur : 4 * (K : ℝ) * (M : ℝ) * vNorm α β ^ 2 ≤ δct ^ 2)
    (htw_sq : ‖ω1 u1 - ω2 u2‖ ^ 2 = 2 * gapv) :
    let U1' := {u : U1 // u ≠ u1}
    let U2' := {u : U2 // u ≠ u2}
    let ψ1 : Finset U1 → ℂ := actSiteAll (fun u => rotMat x (ω1 u)) (fun S => (φ1 S : ℂ))
    let ψ2 : Finset U2 → ℂ := actSiteAll (fun u => rotMat x (ω2 u)) (fun S => (φ2 S : ℂ))
    let mB1 : ℝ := ∑ S : Finset U1, φ1 S ^ 2
    let mB2 : ℝ := ∑ S : Finset U2, φ2 S ^ 2
    let occ1 : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset U1 => u1 ∈ S), φ1 S ^ 2
    let occ2 : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset U2 => u2 ∈ S), φ2 S ^ 2
    let g := su2 α β γ
    let ξ1 : Fin 2 → Finset U1' → ℂ := fun r S =>
      (φ1 (if r = 1 then insert u1 (S.image Subtype.val) else S.image Subtype.val) : ℂ)
    let ξ2 : Fin 2 → Finset U2' → ℂ := fun r S =>
      (φ2 (if r = 1 then insert u2 (S.image Subtype.val) else S.image Subtype.val) : ℂ)
    let F1 : Fin 2 → Fin 2 → ℂ := fun r s => cinnerB (ξ1 r) (actSiteAll (fun u : U1' => hMat x (ω1 u.1) α β γ) (ξ1 s))
    let F2 : Fin 2 → Fin 2 → ℂ := fun r s => cinnerB (ξ2 r) (actSiteAll (fun u : U2' => hMat x (ω2 u.1) α β γ) (ξ2 s))
    ‖∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      qVec x (ω1 u1) (ω2 u2) r1 r2 * star (qVec x (ω1 u1) (ω2 u2) s1 s2) * F1 r1 s1 * F2 r2 s2‖ ≤
    (∏ u : U1', ‖polyF x (ω1 u.1) α β γ‖) * (∏ u : U2', ‖polyF x (ω2 u.1) α β γ‖) *
      (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ (2 * K) *
      ((1 + 3 * δct) * (x * (1 - x) * gapv * mB1 * mB2 + (1 / 2 : ℝ) * (occ1 * mB2 + occ2 * mB1))) := by
  intro U1' U2' _ψ1 _ψ2 mB1 mB2 occ1 occ2 _g ξ1 ξ2 F1 F2
  have hx1' : x ≤ 1 := by linarith
  have h1_le_δ : 2 * vNorm α β * Real.sqrt ((K : ℝ) * (M : ℝ)) ≤ δct := by
    have hsq : (2 * vNorm α β * Real.sqrt ((K : ℝ) * (M : ℝ))) ^ 2 =
        4 * (K : ℝ) * (M : ℝ) * vNorm α β ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [hschur, hsq, hδct, vNorm_nonneg α β, Real.sqrt_nonneg ((K : ℝ) * (M : ℝ))]
  obtain ⟨ho1, ho1m, h1_00, h1_11, h1_10, h1_01⟩ :=
    b2e_cross_blk_bd hx0 hx1' hv hδct h1_le_δ u1 ω1 hω1 hk1K hU1M φ1 hsupp1
  obtain ⟨ho2, ho2m, h2_00, h2_11, h2_10, h2_01⟩ :=
    b2e_cross_blk_bd hx0 hx1' hv hδct h1_le_δ u2 ω2 hω2 hk2K hU2M φ2 hsupp2
  set D1 : ℝ := (∏ u : U1', ‖polyF x (ω1 u.1) α β γ‖) * (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ K
  set D2 : ℝ := (∏ u : U2', ‖polyF x (ω2 u.1) α β γ‖) * (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ K
  set t : ℝ := x * (1 - x) * gapv
  have ht_nn : 0 ≤ t := mul_nonneg (mul_nonneg hx0 (by linarith only [hx1])) hgap0
  have ht_le4 : t ≤ 1 / 4 := by
    have hxx : x * (1 - x) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x - 1 / 2)]
    exact (mul_le_mul hxx hgap_half hgap0 (by norm_num)).trans (by norm_num)
  have hq00 : ‖qVec x (ω1 u1) (ω2 u2) 0 0‖ = Real.sqrt t := by
    have h := qVec_norm_sq_00 hx0 hx1' (ω1 u1) (ω2 u2); rw [htw_sq] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h]; congr 1; dsimp [t]; ring
  have hq11 : ‖qVec x (ω1 u1) (ω2 u2) 1 1‖ = Real.sqrt t := by
    have h := qVec_norm_sq_11 hx0 hx1' (ω1 u1) (ω2 u2); rw [htw_sq] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h]; congr 1; dsimp [t]; ring
  have hq10 : ‖qVec x (ω1 u1) (ω2 u2) 1 0‖ = Real.sqrt (1 / 2 - t) := by
    have h := qVec_norm_sq_10 hx0 hx1' (hω1 u1) (hω2 u2); rw [htw_sq] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h]; congr 1; dsimp [t]; ring
  have hq01 : ‖qVec x (ω1 u1) (ω2 u2) 0 1‖ = Real.sqrt (1 / 2 - t) := by
    have h := qVec_norm_sq_01 hx0 hx1' (hω1 u1) (hω2 u2); rw [htw_sq] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h]; congr 1; dsimp [t]; ring
  set A1 : ℝ := Real.sqrt (mB1 - occ1); set B1 : ℝ := Real.sqrt occ1
  set A2 : ℝ := Real.sqrt (mB2 - occ2); set B2 : ℝ := Real.sqrt occ2
  set q0 : ℝ := Real.sqrt t; set q1 : ℝ := Real.sqrt (1 / 2 - t)
  set v0 : ℝ := q0 * A1 * A2; set v1 : ℝ := q1 * B1 * A2
  set v2 : ℝ := q1 * A1 * B2; set v3 : ℝ := q0 * B1 * B2
  have hv0 : 0 ≤ v0 := by positivity
  have hv1 : 0 ≤ v1 := by positivity
  have hv2 : 0 ≤ v2 := by positivity
  have hv3 : 0 ≤ v3 := by positivity
  have hD1 : 0 ≤ D1 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  have hD_eq : D1 * D2 = (∏ u : U1', ‖polyF x (ω1 u.1) α β γ‖) *
      (∏ u : U2', ‖polyF x (ω2 u.1) α β γ‖) * (1 + 4 * (M : ℝ) * vNorm α β ^ 2) ^ (2 * K) := by
    dsimp [D1, D2]; rw [two_mul, pow_add]; ring
  have htri : ‖∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
      qVec x (ω1 u1) (ω2 u2) r1 r2 * star (qVec x (ω1 u1) (ω2 u2) s1 s2) * F1 r1 s1 * F2 r2 s2‖ ≤
      D1 * D2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 +
        2 * δct * (v0 * v1 + v0 * v2 + v1 * v3 + v2 * v3) +
        2 * δct ^ 2 * (v0 * v3 + v1 * v2)) := by
    have h1_00' : ‖F1 0 0‖ ≤ D1 * (A1 * A1) := by
      have hs : A1 * A1 = mB1 - occ1 := Real.mul_self_sqrt (by linarith only [ho1m])
      rw [hs]; exact h1_00
    have h1_11' : ‖F1 1 1‖ ≤ D1 * (B1 * B1) := by
      have hs : B1 * B1 = occ1 := Real.mul_self_sqrt ho1
      rw [hs]; exact h1_11
    have h2_00' : ‖F2 0 0‖ ≤ D2 * (A2 * A2) := by
      have hs : A2 * A2 = mB2 - occ2 := Real.mul_self_sqrt (by linarith only [ho2m])
      rw [hs]; exact h2_00
    have h2_11' : ‖F2 1 1‖ ≤ D2 * (B2 * B2) := by
      have hs : B2 * B2 = occ2 := Real.mul_self_sqrt ho2
      rw [hs]; exact h2_11
    exact b2e_cross_tri (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hD1 hD2 hδct.le
      hq00 hq11 hq10 hq01 h1_00' h1_11' h1_10 h1_01 h2_00' h2_11' h2_10 h2_01
  rw [← hD_eq]; refine htri.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD1 hD2))
  have hdiag : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 ≤
      t * mB1 * mB2 + (1 / 2 : ℝ) * (occ1 * mB2 + occ2 * mB1) := by
    have hv0s : v0 ^ 2 = t * (mB1 - occ1) * (mB2 - occ2) := by
      dsimp [v0, q0, A1, A2]
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_nn, Real.sq_sqrt (by linarith only [ho1m]), Real.sq_sqrt (by linarith only [ho2m])]
    have hv1s : v1 ^ 2 = (1 / 2 - t) * occ1 * (mB2 - occ2) := by
      dsimp [v1, q1, B1, A2]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [ht_le4]), Real.sq_sqrt ho1, Real.sq_sqrt (by linarith only [ho2m])]
    have hv2s : v2 ^ 2 = (1 / 2 - t) * (mB1 - occ1) * occ2 := by
      dsimp [v2, q1, A1, B2]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [ht_le4]), Real.sq_sqrt (by linarith only [ho1m]), Real.sq_sqrt ho2]
    have hv3s : v3 ^ 2 = t * occ1 * occ2 := by
      dsimp [v3, q0, B1, B2]; rw [mul_pow, mul_pow, Real.sq_sqrt ht_nn, Real.sq_sqrt ho1, Real.sq_sqrt ho2]
    rw [hv0s, hv1s, hv2s, hv3s]
    have hdiff_id : t * mB1 * mB2 + (1 / 2 : ℝ) * (occ1 * mB2 + occ2 * mB1) -
        (t * (mB1 - occ1) * (mB2 - occ2) + (1 / 2 - t) * occ1 * (mB2 - occ2) +
          (1 / 2 - t) * (mB1 - occ1) * occ2 + t * occ1 * occ2) =
        2 * t * (occ1 * (mB2 - occ2) + (mB1 - occ1) * occ2) + occ1 * occ2 := by ring
    have hnn1 : 0 ≤ 2 * t * (occ1 * (mB2 - occ2) + (mB1 - occ1) * occ2) :=
      mul_nonneg (mul_nonneg (by norm_num) ht_nn)
        (add_nonneg (mul_nonneg ho1 (by linarith only [ho2m])) (mul_nonneg (by linarith only [ho1m]) ho2))
    linarith only [hdiff_id, hnn1, mul_nonneg ho1 ho2]
  have hcross : 2 * δct * (v0 * v1 + v0 * v2 + v1 * v3 + v2 * v3) +
      2 * δct ^ 2 * (v0 * v3 + v1 * v2) ≤ 3 * δct * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
    have hδsq : δct ^ 2 ≤ δct := by nlinarith only [hδct, hδct1]
    have h1 : 2 * (v0 * v1 + v0 * v2 + v1 * v3 + v2 * v3 + v0 * v3 + v1 * v2) ≤
        3 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
      nlinarith only [sq_nonneg (v0 - v1), sq_nonneg (v0 - v2), sq_nonneg (v1 - v3),
        sq_nonneg (v2 - v3), sq_nonneg (v0 - v3), sq_nonneg (v1 - v2)]
    have h2 : 0 ≤ v0 * v3 + v1 * v2 := add_nonneg (mul_nonneg hv0 hv3) (mul_nonneg hv1 hv2)
    nlinarith only [h1, h2, hδsq, hδct]
  have hdiag_nn : 0 ≤ v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by
    linarith only [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
  nlinarith only [hdiag, hcross, hδct, hdiag_nn]


end LowerB2e

end FerroHelix
