import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.TwistVar

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section TwistBounds

lemma twist_var_bound_perp (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (A n : E l → Fin 3 → ℝ)
    (hn : ∀ e, ∑ a : Fin 3, n e a ^ 2 = 1)
    (hperp : ∀ e, ∑ a : Fin 3, A e a * n e a = 0)
    {β : ℝ} (hβ : 0 < β) :
    ∑ e : E l, ((∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) -
      (1 / 8 : ℝ) * (∑ a : Fin 3, A e a ^ 2) * (1 + Real.sqrt (2 * q_site l τ e.1 (n e))) -
      (1 / 12 : ℝ) * (Real.sqrt (∑ a : Fin 3, A e a ^ 2)) ^ 3) ≤
    relEntGibbs hτ.hermitian (H_R_herm l) β / β := by
  have hrel := relEnt_ge_twist_energy l hτ A hβ
  have hdiv : qExpR τ (H_R l) - qExpR τ (H_twist l A) ≤
      relEntGibbs hτ.hermitian (H_R_herm l) β / β := (le_div_iff₀ hβ).mpr (by linarith)
  have hsum_diff : qExpR τ (H_R l) - qExpR τ (H_twist l A) =
      ∑ e : E l, (-qExpR τ (twistedBond l e (A e) - h_bond l e.1 (tip e))) := by
    unfold H_R H_twist qExpR
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show h_bond l e.1 (tip e) - twistedBond l e (A e) =
        -(twistedBond l e (A e) - h_bond l e.1 (tip e)) by simp,
      Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [hsum_diff] at hdiv
  refine (Finset.sum_le_sum fun e _ => ?_).trans hdiv
  set r : ℝ := Real.sqrt (∑ a : Fin 3, A e a ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ∑ a : Fin 3, A e a ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  by_cases hr0 : r = 0
  · have hA0 : A e = 0 := by
      funext a
      have hsq0 : ∑ c : Fin 3, A e c ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      have ha2 : A e a ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun c : Fin 3 => A e c ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ a)
        nlinarith [sq_nonneg (A e a)]
      exact sq_eq_zero_iff.mp ha2
    have hrot0 : rotU l e.1 (A e) = 1 := by
      rw [hA0]; unfold rotU rot2
      have hz : Real.sqrt (∑ a : Fin 3, (0 : Fin 3 → ℝ) a ^ 2) = 0 := by simp
      simp only [hz, ↓reduceIte]
      exact siteOp_one l e.1
    have htw0 : twistedBond l e (A e) = h_bond l e.1 (tip e) := by
      unfold twistedBond h_bond; rw [hrot0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    rw [htw0, sub_self, show qExpR τ (0 : Mat l) = 0 by simp [qExpR], neg_zero, ← hr_sq, hr0, hA0]
    simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hne : e.1 ≠ tip e := site_ne_tip e
    have htw := twistedBond_sub_h_bond_eq l e (A e) hr0
    dsimp only at htw
    change twistedBond l e (A e) - h_bond l e.1 (tip e) =
      (((1 - Real.cos r) / 4 : ℝ) : ℂ) •
        (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) -
      ((Real.sin r / r : ℝ) : ℂ) • ∑ a : Fin 3, (A e a : ℂ) • J_bond l e.1 (tip e) a at htw
    let u : Fin 3 → ℝ := fun a => A e a / r
    have hu1 : ∑ a : Fin 3, u a ^ 2 = 1 := by
      have : ∑ a : Fin 3, u a ^ 2 = (∑ a : Fin 3, A e a ^ 2) / r ^ 2 := by
        simp only [u, div_pow, ← Finset.sum_div]
      rw [this, ← hr_sq, div_self (pow_ne_zero 2 hr0)]
    have hun : ∑ a : Fin 3, u a * n e a = 0 := by
      have : ∑ a : Fin 3, u a * n e a = (∑ a : Fin 3, A e a * n e a) / r := by
        simp only [u, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [this, hperp e, zero_div]
    rcases onb_frame_sum_outer (hn e) hu1 hun with ⟨hw1, hwn, hframe⟩
    let w : Fin 3 → ℝ := fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n e i * u j
    have hquad_id : ∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e)) =
        sigmaDot l e.1 (n e) * sigmaDot l (tip e) (n e) +
        sigmaDot l e.1 w * sigmaDot l (tip e) w := by
      have hAu : ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e)) =
          sigmaDot l e.1 u * sigmaDot l (tip e) u := by
        have h1 : ∀ z : X l, sigmaDot l z (A e) = (r : ℂ) • sigmaDot l z u := fun z => by
          unfold sigmaDot
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_smul]; refine congrArg (· • sigma l z a) ?_
          dsimp only [u]; rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hr0]
        rw [h1 e.1, h1 (tip e), Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
        have hsc : ((r ^ 2 : ℝ)⁻¹ : ℂ) * (r : ℂ) * (r : ℂ) = 1 := by
          push_cast
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
          field_simp [hrc]
        rw [hsc, one_smul]
      rw [hAu]
      have hexp : ∀ v : Fin 3 → ℝ, sigmaDot l e.1 v * sigmaDot l (tip e) v =
          ∑ a : Fin 3, ∑ b : Fin 3, ((v a * v b : ℝ) : ℂ) • (sigma l e.1 a * sigma l (tip e) b) := fun v => by
        unfold sigmaDot
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
      rw [hexp u, hexp (n e), hexp w]
      ext η ζ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hdiag : ∑ a : Fin 3, (sigma l e.1 a * sigma l (tip e) a) η ζ =
          ∑ a : Fin 3, ∑ b : Fin 3, ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) *
            (sigma l e.1 a * sigma l (tip e) b) η ζ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hdiag, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfb := congr_arg Complex.ofReal (hframe a b)
      dsimp only [w] at hfb ⊢
      by_cases hab : a = b
      · rw [if_pos hab] at hfb ⊢
        push_cast at hfb ⊢
        linear_combination -(sigma l e.1 a * sigma l (tip e) b) η ζ * hfb
      · rw [if_neg hab] at hfb ⊢
        push_cast at hfb ⊢
        linear_combination -(sigma l e.1 a * sigma l (tip e) b) η ζ * hfb
    have hq_nn : qExpR τ (sigmaDot l e.1 (n e) * sigmaDot l (tip e) (n e)) ≤ 1 := by
      refine ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans ?_
      have h1 := sigmaDot_opNorm_le l e.1 (n e); rw [hn e, Real.sqrt_one] at h1
      have h2 := sigmaDot_opNorm_le l (tip e) (n e); rw [hn e, Real.sqrt_one] at h2
      exact (opNorm_mul_le _ _).trans (by nlinarith [opNorm_nonneg (sigmaDot l (tip e) (n e))])
    have hq_ww : qExpR τ (sigmaDot l e.1 w * sigmaDot l (tip e) w) ≤
        Real.sqrt (2 * q_site l τ e.1 (n e)) :=
      (le_abs_self _).trans (perp_sigmaDot_two_site_bound l hτ hne (hn e) hw1 hwn)
    have hJ_val : qExpR τ (∑ a : Fin 3, (A e a : ℂ) • J_bond l e.1 (tip e) a) =
        ∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a) := by
      unfold qExpR
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hJ_abs : |∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)| ≤ (1 / 2 : ℝ) * r := by
      rw [← hJ_val]
      exact (abs_qExpR_le_opNorm hτ _).trans (opNorm_sum_J_bond_le l hne (A e))
    have hcos_nn : 0 ≤ (1 - Real.cos r) / 4 := by linarith [Real.cos_le_one r]
    have hcos_le : (1 - Real.cos r) / 4 ≤ (1 / 8 : ℝ) * r ^ 2 := by
      linarith [trig_one_sub_cos_le hr_nn]
    have hsin_diff : 0 ≤ 1 - Real.sin r / r ∧ 1 - Real.sin r / r ≤ r ^ 2 / 6 := by
      have hs1 := Real.sin_le hr_nn
      have hs2 := trig_sub_sin_le hr_nn
      constructor
      · rw [sub_nonneg, div_le_one hr_pos]; exact hs1
      · rw [show 1 - Real.sin r / r = (r - Real.sin r) / r by field_simp [hr0]]
        rw [div_le_iff₀ hr_pos]
        linarith
    have hlin_bd : (Real.sin r / r) * (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) ≥
        (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) - (1 / 12 : ℝ) * r ^ 3 := by
      have h1 : |(1 - Real.sin r / r) * (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a))| ≤
          (1 / 12 : ℝ) * r ^ 3 := by
        rw [abs_mul, abs_of_nonneg hsin_diff.1]
        calc (1 - Real.sin r / r) * |∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)|
            ≤ (r ^ 2 / 6) * ((1 / 2 : ℝ) * r) :=
              mul_le_mul hsin_diff.2 hJ_abs (abs_nonneg _) (by positivity)
          _ = (1 / 12 : ℝ) * r ^ 3 := by ring
      have h2 := (le_abs_self _).trans h1
      linarith
    have hq_exp : -qExpR τ (twistedBond l e (A e) - h_bond l e.1 (tip e)) =
        (Real.sin r / r) * (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) -
        ((1 - Real.cos r) / 4) * (qExpR τ (sigmaDot l e.1 (n e) * sigmaDot l (tip e) (n e)) +
          qExpR τ (sigmaDot l e.1 w * sigmaDot l (tip e) w)) := by
      rw [htw, hquad_id, ← hJ_val]
      unfold qExpR
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      ring
    rw [hq_exp, ← hr_sq]
    have hq_sum_le : qExpR τ (sigmaDot l e.1 (n e) * sigmaDot l (tip e) (n e)) +
        qExpR τ (sigmaDot l e.1 w * sigmaDot l (tip e) w) ≤
        1 + Real.sqrt (2 * q_site l τ e.1 (n e)) := by linarith
    have hq_prod : ((1 - Real.cos r) / 4) *
        (qExpR τ (sigmaDot l e.1 (n e) * sigmaDot l (tip e) (n e)) +
          qExpR τ (sigmaDot l e.1 w * sigmaDot l (tip e) w)) ≤
        (1 / 8 : ℝ) * r ^ 2 * (1 + Real.sqrt (2 * q_site l τ e.1 (n e))) := by
      calc ((1 - Real.cos r) / 4) *
            (qExpR τ (sigmaDot l e.1 (n e) * sigmaDot l (tip e) (n e)) +
              qExpR τ (sigmaDot l e.1 w * sigmaDot l (tip e) w))
          ≤ ((1 - Real.cos r) / 4) * (1 + Real.sqrt (2 * q_site l τ e.1 (n e))) :=
            mul_le_mul_of_nonneg_left hq_sum_le hcos_nn
        _ ≤ ((1 / 8 : ℝ) * r ^ 2) * (1 + Real.sqrt (2 * q_site l τ e.1 (n e))) :=
            mul_le_mul_of_nonneg_right hcos_le (by positivity)
    linarith

lemma twist_var_bound_uncond (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (A : E l → Fin 3 → ℝ) {β : ℝ} (hβ : 0 < β) :
    ∑ e : E l, ((∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) -
      (1 / 2 : ℝ) * (∑ a : Fin 3, A e a ^ 2) -
      (1 / 12 : ℝ) * (Real.sqrt (∑ a : Fin 3, A e a ^ 2)) ^ 3) ≤
    relEntGibbs hτ.hermitian (H_R_herm l) β / β := by
  have hrel := relEnt_ge_twist_energy l hτ A hβ
  have hdiv : qExpR τ (H_R l) - qExpR τ (H_twist l A) ≤
      relEntGibbs hτ.hermitian (H_R_herm l) β / β := (le_div_iff₀ hβ).mpr (by linarith)
  have hsum_diff : qExpR τ (H_R l) - qExpR τ (H_twist l A) =
      ∑ e : E l, (-qExpR τ (twistedBond l e (A e) - h_bond l e.1 (tip e))) := by
    unfold H_R H_twist qExpR
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show h_bond l e.1 (tip e) - twistedBond l e (A e) =
        -(twistedBond l e (A e) - h_bond l e.1 (tip e)) by simp,
      Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [hsum_diff] at hdiv
  refine (Finset.sum_le_sum fun e _ => ?_).trans hdiv
  set r : ℝ := Real.sqrt (∑ a : Fin 3, A e a ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ∑ a : Fin 3, A e a ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  by_cases hr0 : r = 0
  · have hA0 : A e = 0 := by
      funext a
      have hsq0 : ∑ c : Fin 3, A e c ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
      have ha2 : A e a ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun c : Fin 3 => A e c ^ 2) (fun c _ => sq_nonneg _) (Finset.mem_univ a)
        nlinarith [sq_nonneg (A e a)]
      exact sq_eq_zero_iff.mp ha2
    have hrot0 : rotU l e.1 (A e) = 1 := by
      rw [hA0]; unfold rotU rot2
      have hz : Real.sqrt (∑ a : Fin 3, (0 : Fin 3 → ℝ) a ^ 2) = 0 := by simp
      simp only [hz, ↓reduceIte]
      exact siteOp_one l e.1
    have htw0 : twistedBond l e (A e) = h_bond l e.1 (tip e) := by
      unfold twistedBond h_bond; rw [hrot0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    rw [htw0, sub_self, show qExpR τ (0 : Mat l) = 0 by simp [qExpR], neg_zero, ← hr_sq, hr0, hA0]
    simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hne : e.1 ≠ tip e := site_ne_tip e
    have htw := twistedBond_sub_h_bond_eq l e (A e) hr0
    dsimp only at htw
    change twistedBond l e (A e) - h_bond l e.1 (tip e) =
      (((1 - Real.cos r) / 4 : ℝ) : ℂ) •
        (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) -
      ((Real.sin r / r : ℝ) : ℂ) • ∑ a : Fin 3, (A e a : ℂ) • J_bond l e.1 (tip e) a at htw
    have hop_quad : opNorm (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) ≤ 4 := by
      have h1 : opNorm (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a) ≤ 3 := by
        have hs := opNorm_sum_le (Finset.univ : Finset (Fin 3)) (fun a => sigma l e.1 a * sigma l (tip e) a)
        refine hs.trans ?_
        have hterm : ∀ a : Fin 3, opNorm (sigma l e.1 a * sigma l (tip e) a) ≤ 1 := fun a => by
          have ha : ∀ z : X l, opNorm (sigma l z a) ≤ 1 := fun z => by
            have hsd : sigma l z a = sigmaDot l z (fun c => if c = a then 1 else 0) := by
              unfold sigmaDot
              rw [Finset.sum_eq_single a]
              · simp
              · intro c _ hca; simp [hca]
              · intro h; exact absurd (Finset.mem_univ a) h
            rw [hsd]
            refine (sigmaDot_opNorm_le l z _).trans ?_
            have hsum1 : ∑ c : Fin 3, (if c = a then (1 : ℝ) else 0) ^ 2 = 1 := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro c _ hca; simp [hca]
              · intro h; exact absurd (Finset.mem_univ a) h
            rw [hsum1, Real.sqrt_one]
          exact (opNorm_mul_le _ _).trans (by nlinarith [ha e.1, ha (tip e), opNorm_nonneg (sigma l (tip e) a)])
        calc ∑ a : Fin 3, opNorm (sigma l e.1 a * sigma l (tip e) a)
            ≤ ∑ _a : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun a _ => hterm a
          _ = 3 := by simp
      have h2 : opNorm (((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) ≤ 1 := by
        rw [opNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hs1 := sigmaDot_opNorm_le l e.1 (A e)
        have hs2 := sigmaDot_opNorm_le l (tip e) (A e)
        have hm := (opNorm_mul_le _ _).trans (mul_le_mul hs1 hs2 (opNorm_nonneg _) hr_nn)
        calc (r ^ 2)⁻¹ * opNorm (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))
            ≤ (r ^ 2)⁻¹ * (r * r) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = 1 := by rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 hr0)]
      have hsub := opNorm_sub_le (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a)
        (((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e)))
      linarith
    have hq_quad : qExpR τ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) ≤ 4 :=
      ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans hop_quad
    have hJ_val : qExpR τ (∑ a : Fin 3, (A e a : ℂ) • J_bond l e.1 (tip e) a) =
        ∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a) := by
      unfold qExpR
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hJ_abs : |∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)| ≤ (1 / 2 : ℝ) * r := by
      rw [← hJ_val]
      exact (abs_qExpR_le_opNorm hτ _).trans (opNorm_sum_J_bond_le l hne (A e))
    have hcos_nn : 0 ≤ (1 - Real.cos r) / 4 := by linarith [Real.cos_le_one r]
    have hcos_le : (1 - Real.cos r) / 4 ≤ (1 / 8 : ℝ) * r ^ 2 := by
      linarith [trig_one_sub_cos_le hr_nn]
    have hsin_diff : 0 ≤ 1 - Real.sin r / r ∧ 1 - Real.sin r / r ≤ r ^ 2 / 6 := by
      have hs1 := Real.sin_le hr_nn
      have hs2 := trig_sub_sin_le hr_nn
      constructor
      · rw [sub_nonneg, div_le_one hr_pos]; exact hs1
      · rw [show 1 - Real.sin r / r = (r - Real.sin r) / r by field_simp [hr0]]
        rw [div_le_iff₀ hr_pos]
        linarith
    have hlin_bd : (Real.sin r / r) * (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) ≥
        (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) - (1 / 12 : ℝ) * r ^ 3 := by
      have h1 : |(1 - Real.sin r / r) * (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a))| ≤
          (1 / 12 : ℝ) * r ^ 3 := by
        rw [abs_mul, abs_of_nonneg hsin_diff.1]
        calc (1 - Real.sin r / r) * |∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)|
            ≤ (r ^ 2 / 6) * ((1 / 2 : ℝ) * r) :=
              mul_le_mul hsin_diff.2 hJ_abs (abs_nonneg _) (by positivity)
          _ = (1 / 12 : ℝ) * r ^ 3 := by ring
      have h2 := (le_abs_self _).trans h1
      linarith
    have hq_exp : -qExpR τ (twistedBond l e (A e) - h_bond l e.1 (tip e)) =
        (Real.sin r / r) * (∑ a : Fin 3, A e a * qExpR τ (J_bond l e.1 (tip e) a)) -
        ((1 - Real.cos r) / 4) * qExpR τ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) := by
      rw [htw, ← hJ_val]
      unfold qExpR
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    rw [hq_exp, ← hr_sq]
    have hq_prod : ((1 - Real.cos r) / 4) * qExpR τ (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 (A e) * sigmaDot l (tip e) (A e))) ≤ (1 / 2 : ℝ) * r ^ 2 := by
      calc ((1 - Real.cos r) / 4) * qExpR τ _
          ≤ ((1 - Real.cos r) / 4) * 4 := mul_le_mul_of_nonneg_left hq_quad hcos_nn
        _ ≤ ((1 / 8 : ℝ) * r ^ 2) * 4 := mul_le_mul_of_nonneg_right hcos_le (by norm_num)
        _ = (1 / 2 : ℝ) * r ^ 2 := by ring
    linarith

lemma current_l2_bound (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) {β : ℝ} (hβ : 0 < β) :
    ∑ e : E l, ∑ a : Fin 3, qExpR τ (J_bond l e.1 (tip e) a) ^ 2 ≤
      4 * (relEntGibbs hτ.hermitian (H_R_herm l) β / β) := by
  let j : E l → Fin 3 → ℝ := fun e a => qExpR τ (J_bond l e.1 (tip e) a)
  let A : E l → Fin 3 → ℝ := fun e a => (1 / 2 : ℝ) * j e a
  have htw := twist_var_bound_uncond l hτ A hβ
  have hterm : ∀ e : E l,
      (1 / 4 : ℝ) * (∑ a : Fin 3, j e a ^ 2) ≤
      (∑ a : Fin 3, A e a * j e a) -
      (1 / 2 : ℝ) * (∑ a : Fin 3, A e a ^ 2) -
      (1 / 12 : ℝ) * (Real.sqrt (∑ a : Fin 3, A e a ^ 2)) ^ 3 := fun e => by
    set s : ℝ := Real.sqrt (∑ a : Fin 3, j e a ^ 2)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = ∑ a : Fin 3, j e a ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hs_le : s ≤ 1 / 2 := by
      by_cases hs0 : s = 0
      · linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        have hval : qExpR τ (∑ a : Fin 3, (j e a : ℂ) • J_bond l e.1 (tip e) a) = s ^ 2 := by
          unfold qExpR
          rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hs_sq]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, sq]; rfl
        have hbd := ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans
          (opNorm_sum_J_bond_le l (site_ne_tip e) (j e))
        rw [hval] at hbd
        nlinarith
    have hAJ : ∑ a : Fin 3, A e a * j e a = (1 / 2 : ℝ) * s ^ 2 := by
      rw [hs_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [A]; ring
    have hA2 : ∑ a : Fin 3, A e a ^ 2 = (1 / 4 : ℝ) * s ^ 2 := by
      rw [hs_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [A]; ring
    have hAsqrt : Real.sqrt (∑ a : Fin 3, A e a ^ 2) = (1 / 2 : ℝ) * s := by
      rw [hA2, show (1 / 4 : ℝ) * s ^ 2 = ((1 / 2 : ℝ) * s) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    rw [hAsqrt, hAJ, hA2, ← hs_sq]
    nlinarith [sq_nonneg s]
  have hsum := (Finset.sum_le_sum fun e _ => hterm e).trans htw
  rw [← Finset.mul_sum] at hsum
  linarith

lemma grad_sigma_cross_current_bound (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {x y : X l} (hxy : x ≠ y) {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) (a : Fin 3) :
    |(qExpR τ (sigma l y a) - qExpR τ (sigma l x a)) +
      4 * ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c * n b * qExpR τ (J_bond l x y c)| ≤
      Real.sqrt (2 * q_site l τ x n) + Real.sqrt (2 * q_site l τ y n) := by
  have hcomm : ∀ b c : Fin 3, sigma l x b * sigma l y c = sigma l y c * sigma l x b := fun b c =>
    siteOp_comm_ne l hxy _ _
  have hid : (sigma l y a - sigma l x a) +
      ((4 : ℝ) : ℂ) • ∑ b : Fin 3, ∑ c : Fin 3, ((leviCivita a b c * n b : ℝ) : ℂ) • J_bond l x y c =
      (1 - sigmaDot l x n) * sigma l y a - sigma l x a * (1 - sigmaDot l y n) := by
    have h4J : ((4 : ℝ) : ℂ) • ∑ b : Fin 3, ∑ c : Fin 3,
          ((leviCivita a b c * n b : ℝ) : ℂ) • J_bond l x y c =
        sigma l x a * sigmaDot l y n - sigmaDot l x n * sigma l y a := by
      ext η ζ
      unfold J_bond spinOp sigmaDot
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.sub_apply]
      conv_rhs => rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
      have hL : ((4 : ℝ) : ℂ) * ∑ b : Fin 3, (∑ c : Fin 3, ((leviCivita a b c * n b : ℝ) : ℂ) •
            ∑ p : Fin 3, ∑ q : Fin 3, (leviCivita c p q : ℂ) •
              (((1 / 2 : ℝ) : ℂ) • sigma l x p * ((1 / 2 : ℝ) : ℂ) • sigma l y q)) η ζ =
          ∑ b : Fin 3, ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            (leviCivita a b c : ℂ) * (leviCivita c p q : ℂ) * (n b : ℂ) *
              (sigma l x p * sigma l y q) η ζ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      have hR1 : ∑ q : Fin 3, (sigma l x a * ((n q : ℂ) • sigma l y q)) η ζ =
          ∑ q : Fin 3, (n q : ℂ) * (sigma l x a * sigma l y q) η ζ := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      have hR2 : ∑ p : Fin 3, (((n p : ℂ) • sigma l x p) * sigma l y a) η ζ =
          ∑ p : Fin 3, (n p : ℂ) * (sigma l x p * sigma l y a) η ζ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [hL, hR1, hR2]
      fin_cases a <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
    rw [h4J, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hq_lhs : qExpR τ ((1 - sigmaDot l x n) * sigma l y a - sigma l x a * (1 - sigmaDot l y n)) =
      (qExpR τ (sigma l y a) - qExpR τ (sigma l x a)) +
      4 * ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c * n b * qExpR τ (J_bond l x y c) := by
    rw [← hid]
    unfold qExpR
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [← hq_lhs]
  have hnorm_half : ∀ (z : X l) (M : Mat l) (hM : opNorm M ≤ 1),
      ‖qExp τ ((1 - sigmaDot l z n) * M)‖ ≤ Real.sqrt (2 * q_site l τ z n) ∧
      ‖qExp τ (M * (1 - sigmaDot l z n))‖ ≤ Real.sqrt (2 * q_site l τ z n) := fun z M hM => by
    set Pm : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l z n)
    have hPm_herm : Pm.IsHermitian := by
      unfold Matrix.IsHermitian Pm
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        (sigmaDot_herm l z n).eq]; simp
    have hPm_sq : Pm * Pm = Pm := by
      unfold Pm
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
    have hqPm : qExpR τ Pm = q_site l τ z n / 2 := by
      unfold Pm q_site qExpR
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
    have h2Pm : (1 - sigmaDot l z n) = (2 : ℂ) • Pm := by
      unfold Pm; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have h2sqrt : 2 * Real.sqrt (q_site l τ z n / 2) = Real.sqrt (2 * q_site l τ z n) := by
      have hqnn := q_site_nonneg l hτ z hn
      rw [Real.sqrt_div hqnn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [h2pos.ne']
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    constructor
    · rw [h2Pm, Matrix.smul_mul]
      unfold qExp
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_ofNat]
      have hcs := qExp_cauchy_schwarz_sqrt hτ.psd Pm M
      rw [hPm_herm.eq, hPm_sq, hqPm] at hcs
      have hM2 : qExpR τ (Mᴴ * M) ≤ 1 :=
        ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans
          ((opNorm_mul_le _ _).trans (by rw [opNorm_conjTranspose]; nlinarith only [hM, opNorm_nonneg M]))
      have hle : ‖qExp τ (Pm * M)‖ ≤ Real.sqrt (q_site l τ z n / 2) :=
        hcs.trans (by have := Real.sqrt_le_one.mpr hM2; nlinarith only [this, Real.sqrt_nonneg (q_site l τ z n / 2)])
      rw [← h2sqrt]; exact mul_le_mul_of_nonneg_left hle (by norm_num)
    · rw [h2Pm, Matrix.mul_smul]
      unfold qExp
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_ofNat]
      have hcs := qExp_cauchy_schwarz_sqrt hτ.psd M Pm
      rw [hPm_herm.eq, hPm_sq, hqPm] at hcs
      have hM2 : qExpR τ (M * Mᴴ) ≤ 1 :=
        ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans
          ((opNorm_mul_le _ _).trans (by rw [opNorm_conjTranspose]; nlinarith only [hM, opNorm_nonneg M]))
      have hle : ‖qExp τ (M * Pm)‖ ≤ Real.sqrt (q_site l τ z n / 2) :=
        hcs.trans (by have := Real.sqrt_le_one.mpr hM2; nlinarith only [this, Real.sqrt_nonneg (q_site l τ z n / 2)])
      rw [← h2sqrt]; exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hsig_op : ∀ z : X l, opNorm (sigma l z a) ≤ 1 := fun z => by
    have hsd : sigma l z a = sigmaDot l z (fun c => if c = a then 1 else 0) := by
      unfold sigmaDot
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsd]
    refine (sigmaDot_opNorm_le l z _).trans ?_
    have hsum1 : ∑ c : Fin 3, (if c = a then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hsum1, Real.sqrt_one]
  have hb1 := (hnorm_half x (sigma l y a) (hsig_op y)).1
  have hb2 := (hnorm_half y (sigma l x a) (hsig_op x)).2
  have hsplit : qExpR τ ((1 - sigmaDot l x n) * sigma l y a - sigma l x a * (1 - sigmaDot l y n)) =
      (qExp τ ((1 - sigmaDot l x n) * sigma l y a) - qExp τ (sigma l x a * (1 - sigmaDot l y n))).re := by
    unfold qExpR qExp
    rw [Matrix.mul_sub, Matrix.trace_sub]
  rw [hsplit]
  calc |(qExp τ ((1 - sigmaDot l x n) * sigma l y a) - qExp τ (sigma l x a * (1 - sigmaDot l y n))).re|
      ≤ ‖qExp τ ((1 - sigmaDot l x n) * sigma l y a) - qExp τ (sigma l x a * (1 - sigmaDot l y n))‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖qExp τ ((1 - sigmaDot l x n) * sigma l y a)‖ +
        ‖qExp τ (sigma l x a * (1 - sigmaDot l y n))‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (2 * q_site l τ x n) + Real.sqrt (2 * q_site l τ y n) := by linarith

lemma q_site_transport (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {x y : X l} (hxy : x ≠ y) {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    q_site l τ y n ≤ 2 * q_site l τ x n + 8 * qExpR τ (h_bond l x y) := by
  have hexu : ∃ u : Fin 3 → ℝ, (∑ a : Fin 3, u a ^ 2 = 1) ∧ (∑ a : Fin 3, u a * n a = 0) := by
    by_cases h0 : n 0 ^ 2 + n 1 ^ 2 = 0
    · refine ⟨fun a => if a = 0 then 1 else 0, by simp [Fin.sum_univ_three], ?_⟩
      simp [Fin.sum_univ_three]
      nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    · set s : ℝ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
      have hs_sq : s ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨fun a => match a with | 0 => -n 1 / s | 1 => n 0 / s | 2 => 0, ?_, ?_⟩
      · simp only [Fin.sum_univ_three, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        field_simp [hs_pos.ne']
        linarith
      · simp only [Fin.sum_univ_three, zero_mul, add_zero]
        field_simp [hs_pos.ne']
        ring
  rcases hexu with ⟨u, hu1, hun⟩
  rcases onb_frame_sum_outer hn hu1 hun with ⟨hw1, hwn, hframe⟩
  let w : Fin 3 → ℝ := fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * u j
  set P : Mat l := P_swap l x y
  set Pxp : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 + sigmaDot l x n)
  set Pxm : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l x n)
  set Pyp : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 + sigmaDot l y n)
  set Pym : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l y n)
  have hcomm_xy : ∀ v1 v2 : Fin 3 → ℝ, sigmaDot l x v1 * sigmaDot l y v2 = sigmaDot l y v2 * sigmaDot l x v1 :=
    fun v1 v2 => by rw [sigmaDot_eq_siteOp, sigmaDot_eq_siteOp]; exact siteOp_comm_ne l hxy _ _
  have hP_herm : Pᴴ = P := (P_swap_herm l x y).eq
  have hP_sq : P * P = 1 := P_swap_sq l x y
  have hP_sd : ∀ v : Fin 3 → ℝ, P * sigmaDot l x v = sigmaDot l y v * P := fun v => by
    unfold P sigmaDot
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg ((v a : ℂ) • ·) ?_
    rw [P_swap, sigma, sigma, P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_left]
  have hP_sd_y : ∀ v : Fin 3 → ℝ, P * sigmaDot l y v = sigmaDot l x v * P := fun v => by
    have h := congr_arg (fun M => P * M * P) (hP_sd v)
    rw [show P * (P * sigmaDot l x v) * P = (P * P) * sigmaDot l x v * P by simp only [mul_assoc],
      show P * (sigmaDot l y v * P) * P = P * sigmaDot l y v * (P * P) by simp only [mul_assoc],
      hP_sq, Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm
  have hPxp_herm : Pxpᴴ = Pxp := by
    unfold Pxp; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      (sigmaDot_herm l x n).eq]; simp
  have hPxm_herm : Pxmᴴ = Pxm := by
    unfold Pxm; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (sigmaDot_herm l x n).eq]; simp
  have hPyp_herm : Pypᴴ = Pyp := by
    unfold Pyp; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      (sigmaDot_herm l y n).eq]; simp
  have hPym_herm : Pymᴴ = Pym := by
    unfold Pym; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (sigmaDot_herm l y n).eq]; simp
  have hP_Pxp : P * Pxp = Pyp * P := by
    unfold Pxp Pyp
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, hP_sd]
  have hP_Pxm : P * Pxm = Pym * P := by
    unfold Pxm Pym
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, hP_sd]
  have hP_Pym : P * Pym = Pxm * P := by
    unfold Pym Pxm
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, hP_sd_y]
  have hcomm_proj : Pxp * Pym = Pym * Pxp ∧ Pxm * Pym = Pym * Pxm ∧ Pxp * Pyp = Pyp * Pxp := by
    refine ⟨?_, ?_, ?_⟩
    · unfold Pxp Pym
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      refine congrArg ((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • ·) ?_
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [hcomm_xy n n]
      ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    · unfold Pxm Pym
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      refine congrArg ((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • ·) ?_
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [hcomm_xy n n]
      ext η ζ; simp only [Matrix.sub_apply]; ring
    · unfold Pxp Pyp
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      refine congrArg ((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • ·) ?_
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [hcomm_xy n n]
      ext η ζ; simp only [Matrix.add_apply]; ring
  have hidemp : Pxp * Pxp = Pxp ∧ Pxm * Pxm = Pxm ∧ Pyp * Pyp = Pyp ∧ Pym * Pym = Pym := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Pxp; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
    · unfold Pxm; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
    · unfold Pyp; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
    · unfold Pym; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hwu_mul : ∀ z : X l, sigmaDot l z n * sigmaDot l z u = Complex.I • sigmaDot l z w := fun z => by
    rw [sigmaDot_mul]
    have hnu0 : ∑ c : Fin 3, n c * u c = 0 := by
      rw [← hun]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hnu0, Complex.ofReal_zero, zero_smul, zero_add]
  have hwn_rel : ∀ z : X l,
      sigmaDot l z w * (1 + sigmaDot l z n) = Complex.I • (sigmaDot l z u * (1 + sigmaDot l z n)) ∧
      sigmaDot l z w * (1 - sigmaDot l z n) = (-Complex.I) • (sigmaDot l z u * (1 - sigmaDot l z n)) := fun z => by
    have hanti : sigmaDot l z n * sigmaDot l z u = -(sigmaDot l z u * sigmaDot l z n) := by
      rw [sigmaDot_mul, sigmaDot_mul, hun]
      have hnu0 : ∑ c : Fin 3, n c * u c = 0 := by
        rw [← hun]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hnu0, Complex.ofReal_zero, zero_smul, zero_add, zero_add]
      have hcr : sigmaDot l z (fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * u j) =
          -(sigmaDot l z (fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * u i * n j)) := by
        ext η ζ; unfold sigmaDot
        rw [Matrix.neg_apply, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        have hc : (∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * u j) =
            -(∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * u i * n j) := by
          fin_cases c <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
        dsimp only
        rw [hc, Complex.ofReal_neg]; ring
      rw [hcr, smul_neg]
    have hw_eq : sigmaDot l z w = Complex.I • (sigmaDot l z u * sigmaDot l z n) := by
      have h := congr_arg ((-Complex.I) • ·) (hwu_mul z)
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, hanti, smul_neg, neg_smul, neg_neg] at h
      exact h.symm
    have hnsq : sigmaDot l z n * sigmaDot l z n = 1 := by rw [sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
    constructor
    · rw [hw_eq, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, hnsq]
      rw [show sigmaDot l z n + 1 = 1 + sigmaDot l z n from by ext η ζ; simp only [Matrix.add_apply]; ring]
    · rw [hw_eq, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hnsq]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      ring
  have hP_sum : P = ((1 / 2 : ℝ) : ℂ) • (1 + sigmaDot l x n * sigmaDot l y n +
      sigmaDot l x u * sigmaDot l y u + sigmaDot l x w * sigmaDot l y w) := by
    unfold P
    rw [P_swap_eq_heisenberg l hxy]
    refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) ?_
    have hsd_sum : ∑ a : Fin 3, sigma l x a * sigma l y a =
        sigmaDot l x n * sigmaDot l y n + sigmaDot l x u * sigmaDot l y u +
        sigmaDot l x w * sigmaDot l y w := by
      have hexp : ∀ v : Fin 3 → ℝ, sigmaDot l x v * sigmaDot l y v =
          ∑ a : Fin 3, ∑ b : Fin 3, ((v a * v b : ℝ) : ℂ) • (sigma l x a * sigma l y b) := fun v => by
        unfold sigmaDot
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
      rw [hexp n, hexp u, hexp w]
      ext η ζ
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hdiag : ∑ a : Fin 3, (sigma l x a * sigma l y a) η ζ =
          ∑ a : Fin 3, ∑ b : Fin 3, ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) *
            (sigma l x a * sigma l y b) η ζ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hfb := congr_arg Complex.ofReal (hframe a b)
      dsimp only [w] at hfb ⊢
      by_cases hab : a = b
      · rw [if_pos hab] at hfb ⊢
        push_cast at hfb ⊢
        linear_combination -(sigma l x a * sigma l y b) η ζ * hfb
      · rw [if_neg hab] at hfb ⊢
        push_cast at hfb ⊢
        linear_combination -(sigma l x a * sigma l y b) η ζ * hfb
    rw [hsd_sum]
    ext η ζ; simp only [Matrix.add_apply]; ring
  have hP_pp : P * (Pxp * Pyp) = Pxp * Pyp := by
    have hperp0 : (sigmaDot l x u * sigmaDot l y u + sigmaDot l x w * sigmaDot l y w) *
        ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) = 0 := by
      have hstep : ∀ v : Fin 3 → ℝ, (sigmaDot l x v * sigmaDot l y v) *
          ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) =
          (sigmaDot l x v * (1 + sigmaDot l x n)) * (sigmaDot l y v * (1 + sigmaDot l y n)) := fun v => by
        have hc : sigmaDot l y v * (1 + sigmaDot l x n) = (1 + sigmaDot l x n) * sigmaDot l y v := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcomm_xy]
        calc (sigmaDot l x v * sigmaDot l y v) * ((1 + sigmaDot l x n) * (1 + sigmaDot l y n))
            = sigmaDot l x v * (sigmaDot l y v * (1 + sigmaDot l x n)) * (1 + sigmaDot l y n) := by
                simp only [mul_assoc]
          _ = sigmaDot l x v * ((1 + sigmaDot l x n) * sigmaDot l y v) * (1 + sigmaDot l y n) := by rw [hc]
          _ = (sigmaDot l x v * (1 + sigmaDot l x n)) * (sigmaDot l y v * (1 + sigmaDot l y n)) := by
                simp only [mul_assoc]
      rw [Matrix.add_mul, hstep u, hstep w, (hwn_rel x).1, (hwn_rel y).1,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
      ext η ζ; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
    have hdiag : (1 + sigmaDot l x n * sigmaDot l y n) *
        ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) =
        (2 : ℂ) • ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) := by
      have h1x : sigmaDot l x n * (1 + sigmaDot l x n) = 1 + sigmaDot l x n := by
        rw [Matrix.mul_add, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul, add_comm]
      have h1y : sigmaDot l y n * (1 + sigmaDot l y n) = 1 + sigmaDot l y n := by
        rw [Matrix.mul_add, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul, add_comm]
      have hc : sigmaDot l y n * (1 + sigmaDot l x n) = (1 + sigmaDot l x n) * sigmaDot l y n := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hcomm_xy]
      rw [Matrix.add_mul, Matrix.one_mul]
      have hprod : (sigmaDot l x n * sigmaDot l y n) * ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) =
          (1 + sigmaDot l x n) * (1 + sigmaDot l y n) := by
        calc (sigmaDot l x n * sigmaDot l y n) * ((1 + sigmaDot l x n) * (1 + sigmaDot l y n))
            = sigmaDot l x n * (sigmaDot l y n * (1 + sigmaDot l x n)) * (1 + sigmaDot l y n) := by
                simp only [mul_assoc]
          _ = (sigmaDot l x n * (1 + sigmaDot l x n)) * (sigmaDot l y n * (1 + sigmaDot l y n)) := by
                rw [hc]; simp only [mul_assoc]
          _ = (1 + sigmaDot l x n) * (1 + sigmaDot l y n) := by rw [h1x, h1y]
      rw [hprod]
      ext η ζ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hP_sum]
    have hsplit : Pxp * Pyp = ((1 / 4 : ℝ) : ℂ) • ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) := by
      unfold Pxp Pyp; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsplit, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hadd : (1 + sigmaDot l x n * sigmaDot l y n + sigmaDot l x u * sigmaDot l y u +
        sigmaDot l x w * sigmaDot l y w) * ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) =
        (2 : ℂ) • ((1 + sigmaDot l x n) * (1 + sigmaDot l y n)) := by
      have hrw : (1 + sigmaDot l x n * sigmaDot l y n + sigmaDot l x u * sigmaDot l y u +
          sigmaDot l x w * sigmaDot l y w) =
          (1 + sigmaDot l x n * sigmaDot l y n) +
          (sigmaDot l x u * sigmaDot l y u + sigmaDot l x w * sigmaDot l y w) := by
        ext η ζ; simp only [Matrix.add_apply]; ring
      rw [hrw, Matrix.add_mul, hdiag, hperp0, add_zero]
    rw [hadd, smul_smul]
    ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hP_mm : P * (Pxm * Pym) = Pxm * Pym := by
    have hperp0 : (sigmaDot l x u * sigmaDot l y u + sigmaDot l x w * sigmaDot l y w) *
        ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) = 0 := by
      have hstep : ∀ v : Fin 3 → ℝ, (sigmaDot l x v * sigmaDot l y v) *
          ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) =
          (sigmaDot l x v * (1 - sigmaDot l x n)) * (sigmaDot l y v * (1 - sigmaDot l y n)) := fun v => by
        have hc : sigmaDot l y v * (1 - sigmaDot l x n) = (1 - sigmaDot l x n) * sigmaDot l y v := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm_xy]
        calc (sigmaDot l x v * sigmaDot l y v) * ((1 - sigmaDot l x n) * (1 - sigmaDot l y n))
            = sigmaDot l x v * (sigmaDot l y v * (1 - sigmaDot l x n)) * (1 - sigmaDot l y n) := by
                simp only [mul_assoc]
          _ = sigmaDot l x v * ((1 - sigmaDot l x n) * sigmaDot l y v) * (1 - sigmaDot l y n) := by rw [hc]
          _ = (sigmaDot l x v * (1 - sigmaDot l x n)) * (sigmaDot l y v * (1 - sigmaDot l y n)) := by
                simp only [mul_assoc]
      rw [Matrix.add_mul, hstep u, hstep w, (hwn_rel x).2, (hwn_rel y).2,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I]
      ext η ζ; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
    have hdiag : (1 + sigmaDot l x n * sigmaDot l y n) *
        ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) =
        (2 : ℂ) • ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) := by
      have h1x : sigmaDot l x n * (1 - sigmaDot l x n) = -(1 - sigmaDot l x n) := by
        rw [Matrix.mul_sub, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
        ext η ζ; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
      have h1y : sigmaDot l y n * (1 - sigmaDot l y n) = -(1 - sigmaDot l y n) := by
        rw [Matrix.mul_sub, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
        ext η ζ; simp only [Matrix.sub_apply, Matrix.neg_apply]; ring
      have hc : sigmaDot l y n * (1 - sigmaDot l x n) = (1 - sigmaDot l x n) * sigmaDot l y n := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm_xy]
      rw [Matrix.add_mul, Matrix.one_mul]
      have hprod : (sigmaDot l x n * sigmaDot l y n) * ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) =
          (1 - sigmaDot l x n) * (1 - sigmaDot l y n) := by
        calc (sigmaDot l x n * sigmaDot l y n) * ((1 - sigmaDot l x n) * (1 - sigmaDot l y n))
            = sigmaDot l x n * (sigmaDot l y n * (1 - sigmaDot l x n)) * (1 - sigmaDot l y n) := by
                simp only [mul_assoc]
          _ = (sigmaDot l x n * (1 - sigmaDot l x n)) * (sigmaDot l y n * (1 - sigmaDot l y n)) := by
                rw [hc]; simp only [mul_assoc]
          _ = (-(1 - sigmaDot l x n)) * (-(1 - sigmaDot l y n)) := by rw [h1x, h1y]
          _ = (1 - sigmaDot l x n) * (1 - sigmaDot l y n) := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [hprod]
      ext η ζ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hP_sum]
    have hsplit : Pxm * Pym = ((1 / 4 : ℝ) : ℂ) • ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) := by
      unfold Pxm Pym; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsplit, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hadd : (1 + sigmaDot l x n * sigmaDot l y n + sigmaDot l x u * sigmaDot l y u +
        sigmaDot l x w * sigmaDot l y w) * ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) =
        (2 : ℂ) • ((1 - sigmaDot l x n) * (1 - sigmaDot l y n)) := by
      have hrw : (1 + sigmaDot l x n * sigmaDot l y n + sigmaDot l x u * sigmaDot l y u +
          sigmaDot l x w * sigmaDot l y w) =
          (1 + sigmaDot l x n * sigmaDot l y n) +
          (sigmaDot l x u * sigmaDot l y u + sigmaDot l x w * sigmaDot l y w) := by
        ext η ζ; simp only [Matrix.add_apply]; ring
      rw [hrw, Matrix.add_mul, hdiag, hperp0, add_zero]
    rw [hadd, smul_smul]
    ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  set Eop : Mat l := Pxp * Pym
  set Fop : Mat l := Pxm * Pym
  set Aop : Mat l := (1 - (2 : ℂ) • P) * Eop
  have hE_herm : Eopᴴ = Eop := by
    unfold Eop; rw [Matrix.conjTranspose_mul, hPym_herm, hPxp_herm, hcomm_proj.1.symm]
  have hE_sq : Eop * Eop = Eop := by
    unfold Eop
    calc Pxp * Pym * (Pxp * Pym)
        = Pxp * (Pym * Pxp) * Pym := by simp only [mul_assoc]
      _ = Pxp * (Pxp * Pym) * Pym := by rw [← hcomm_proj.1]
      _ = (Pxp * Pxp) * (Pym * Pym) := by simp only [mul_assoc]
      _ = Pxp * Pym := by rw [hidemp.1, hidemp.2.2.2]
  have hF_herm : Fopᴴ = Fop := by
    unfold Fop; rw [Matrix.conjTranspose_mul, hPym_herm, hPxm_herm, hcomm_proj.2.1.symm]
  have hF_sq : Fop * Fop = Fop := by
    unfold Fop
    calc Pxm * Pym * (Pxm * Pym)
        = Pxm * (Pym * Pxm) * Pym := by simp only [mul_assoc]
      _ = Pxm * (Pxm * Pym) * Pym := by rw [← hcomm_proj.2.1]
      _ = (Pxm * Pxm) * (Pym * Pym) := by simp only [mul_assoc]
      _ = Pxm * Pym := by rw [hidemp.2.1, hidemp.2.2.2]
  have hPEP : P * Eop * P = Pxm * Pyp := by
    calc P * (Pxp * Pym) * P
        = (P * Pxp) * (Pym * P) := by simp only [mul_assoc]
      _ = (Pyp * P) * (Pym * P) := by rw [hP_Pxp]
      _ = Pyp * (P * Pym) * P := by simp only [mul_assoc]
      _ = Pyp * (Pxm * P) * P := by rw [hP_Pym]
      _ = Pyp * Pxm * (P * P) := by simp only [mul_assoc]
      _ = Pyp * Pxm := by rw [hP_sq, Matrix.mul_one]
      _ = Pxm * Pyp := by
          unfold Pyp Pxm
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
          refine congrArg ((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • ·) ?_
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          rw [hcomm_xy n n]
          ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hpart1 : Pxp * Pyp + Eop + P * Eop * P + Fop = 1 := by
    rw [hPEP]
    have hx1 : Pxp + Pxm = 1 := by
      unfold Pxp Pxm; ext η ζ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    have hy1 : Pyp + Pym = 1 := by
      unfold Pyp Pym; ext η ζ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    have hmul : (Pxp + Pxm) * (Pyp + Pym) = 1 := by rw [hx1, hy1, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add] at hmul
    rw [← hmul]
    unfold Eop Fop
    ext η ζ; simp only [Matrix.add_apply]; ring
  have h1subP : 1 - P = Eop + P * Eop * P - P * Eop - Eop * P := by
    have hP1 : P = P * (Pxp * Pyp + Eop + P * Eop * P + Fop) := by rw [hpart1, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, hP_pp, hP_mm,
      show P * (P * Eop * P) = (P * P) * Eop * P by simp only [mul_assoc], hP_sq, Matrix.one_mul] at hP1
    have hsub : 1 - P = (Pxp * Pyp + Eop + P * Eop * P + Fop) -
        (Pxp * Pyp + P * Eop + Eop * P + Fop) := congrArg₂ HSub.hSub hpart1.symm hP1
    rw [hsub]
    ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hAAh : Aop * Aopᴴ = Eop - (2 : ℂ) • (P * Eop) - (2 : ℂ) • (Eop * P) + (4 : ℂ) • (P * Eop * P) := by
    have hAh : Aopᴴ = Eop * (1 - (2 : ℂ) • P) := by
      unfold Aop
      rw [Matrix.conjTranspose_mul, hE_herm, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, hP_herm]; simp
    rw [hAh]
    unfold Aop
    calc (1 - (2 : ℂ) • P) * Eop * (Eop * (1 - (2 : ℂ) • P))
        = (1 - (2 : ℂ) • P) * (Eop * Eop) * (1 - (2 : ℂ) • P) := by simp only [mul_assoc]
      _ = (1 - (2 : ℂ) • P) * Eop * (1 - (2 : ℂ) • P) := by rw [hE_sq]
      _ = Eop - (2 : ℂ) • (P * Eop) - (2 : ℂ) • (Eop * P) + (4 : ℂ) • (P * Eop * P) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
            Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
            smul_sub, smul_smul]
          ext η ζ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSOS : ((2 : ℝ) : ℂ) • (1 - sigmaDot l x n) + ((8 : ℝ) : ℂ) • h_bond l x y -
      (1 - sigmaDot l y n) = ((2 : ℝ) : ℂ) • (Aop * Aopᴴ) + ((2 : ℝ) : ℂ) • (Fop * Fopᴴ) := by
    have hxm : 1 - sigmaDot l x n = (2 : ℂ) • (P * Eop * P + Fop) := by
      rw [hPEP]
      have hy1 : Pyp + Pym = 1 := by
        unfold Pyp Pym; ext η ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        push_cast; ring
      have h1 : Pxm * Pyp + Fop = Pxm := by
        unfold Fop; rw [← Matrix.mul_add, hy1, Matrix.mul_one]
      rw [h1]; unfold Pxm; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hym : 1 - sigmaDot l y n = (2 : ℂ) • (Eop + Fop) := by
      have hx1 : Pxp + Pxm = 1 := by
        unfold Pxp Pxm; ext η ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        push_cast; ring
      have h1 : Eop + Fop = Pym := by
        unfold Eop Fop; rw [← Matrix.add_mul, hx1, Matrix.one_mul]
      rw [h1]; unfold Pym; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have h8h : ((8 : ℝ) : ℂ) • h_bond l x y = (4 : ℂ) • (1 - P) := by
      unfold h_bond P; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hxm, hym, h8h, h1subP, hAAh, hF_herm, hF_sq]
    ext η ζ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hpsd : (((2 : ℝ) : ℂ) • (1 - sigmaDot l x n) + ((8 : ℝ) : ℂ) • h_bond l x y -
      (1 - sigmaDot l y n)).PosSemidef := by
    rw [hSOS]
    have hA : (Aop * Aopᴴ).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self Aopᴴ
      rwa [Matrix.conjTranspose_conjTranspose] at this
    have hF : (Fop * Fopᴴ).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self Fopᴴ
      rwa [Matrix.conjTranspose_conjTranspose] at this
    exact (hA.smul (ofReal_nonneg_complex (by norm_num : (0 : ℝ) ≤ 2))).add
      (hF.smul (ofReal_nonneg_complex (by norm_num : (0 : ℝ) ≤ 2)))
  have hnn := qExpR_nonneg_of_posSemidef hτ.psd hpsd
  unfold q_site qExpR at hnn ⊢
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hnn
  linarith

end TwistBounds

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
