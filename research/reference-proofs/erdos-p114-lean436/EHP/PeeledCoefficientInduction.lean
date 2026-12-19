module

public import EHP.PeeledTranslationBound

@[expose] public section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates

private theorem labeled_centered_coeff {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) : (labeledPolynomial ξ).coeff (m-1)=0 := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred (univ : Finset (Fin m)) ξ (by simpa using hm)
  simpa only [labeledPolynomial,card_univ,Fintype.card_fin,hc,neg_zero] using h

private theorem labeled_leading_coeff {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).coeff m=1 := by
  simpa only [←coeff_natDegree,labeledPolynomial_degree] using (labeledPolynomial_monic ξ).leadingCoeff

private theorem normalized_maximum_radius {m : ℕ} (hm : 2≤m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) (i : Fin m) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    ‖ξ i‖≤A := by
  have hC : 0<2*equalPairConstant := by linarith only [equalPairConstant_gt]
  have hh := (centered_root_sharp_radius hm ξ hc i).trans hU
  exact (mul_le_mul_iff_right₀ hC).mp ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hA.le)).mp hh)

theorem certify_peeled_quadratic (g : Array ℕ) (h₀ : 1≤peelCap g 0) (h₂ : 1≤peelCap g 2) :
    PeeledCoefficientBounds 2 g := by
  intro ξ A hA hc hU j hj
  have hr (i : Fin 2) := normalized_maximum_radius (by decide : 2≤2) ξ hc i A hA hU
  interval_cases j
  · simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
      (show (1:ℝ)≤(peelCap g 0:ℝ) by exact_mod_cast h₀)
  · rw [labeled_centered_coeff (by decide : 0<2) ξ hc,norm_zero]
    exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
  · have hm := labeled_coefficient_mean (by decide : 0<2) ξ 2 le_rfl
    have hs : (∑ i, ‖ξ i‖)/(2:ℝ)≤A := by
      rw [Fin.sum_univ_two]
      linarith only [hr 0,hr 1]
    norm_num only [Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_ofNat] at hm
    apply (hm.trans (pow_le_pow_left₀ (by positivity) hs 2)).trans
    exact le_mul_of_one_le_left (pow_pos hA _).le (by exact_mod_cast h₂)

private theorem interval_from_cover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ)
    (cs : List PeelInterval) (hc : peelCover m j prev curr lo cs=true)
    (r : ℝ) (hr₀ : 0≤r) (hr₁ : r≤1) (hlo : (lo:ℝ)<r ∨ lo=0) :
    ∃ l : ℚ, ∃ c : PeelInterval, c.valid m j prev curr l ∧ (l:ℝ)≤r ∧ r≤(c.upper:ℝ) := by
  induction cs generalizing lo with
  | nil =>
    simp only [peelCover,decide_eq_true_eq] at hc
    rcases hlo with hl|hl
    · have ha : (1:ℝ)≤(lo:ℝ) := by exact_mod_cast hc
      linarith
    · subst lo; norm_num at hc
  | cons c cs ih =>
    simp only [peelCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases ht : r≤(c.upper:ℝ)
    · refine ⟨lo,c,hc.1,?_,ht⟩
      rcases hlo with hh|rfl
      · exact hh.le
      · simpa using hr₀
    · exact ih c.upper hc.2 (Or.inl (lt_of_not_ge ht))

/-- The induction over the degree controls the translated polynomial.
The inner induction over the coefficient index supplies Newton's identity
with bounds already proved on every interval. -/
theorem certify_peeled_row (m : ℕ) (hm : 2≤m) (prev curr : Array ℕ)
    (hprev : PeeledCoefficientBounds m prev) (h₀ : 1≤peelCap curr 0)
    (proofs : ℕ → PeelCoefficientProof)
    (hcert : ∀ j, 2≤j → j≤m+1 → (proofs j).valid m j prev curr) :
    PeeledCoefficientBounds (m+1) curr := by
  intro ξ A hA hc hU
  have hr := peeled_total_radius ξ A hA hc hU
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (Fin (m+1))) (fun i => ‖ξ i‖)
    (by exact univ_nonempty)
  let r := ‖ξ i‖/A
  have hr₀ : 0≤r := div_nonneg (norm_nonneg _) hA.le
  have hr₁ : r≤1 := (div_le_one hA).mpr (normalized_maximum_radius (by omega) ξ hc i A hA hU)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hz : j=0
    · subst j
      simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
        (show (1:ℝ)≤(peelCap curr 0:ℝ) by exact_mod_cast h₀)
    by_cases ho : j=1
    · subst j
      rw [labeled_centered_coeff (by omega) ξ hc,norm_zero]
      exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
    have hj₂ : 2≤j := by omega
    have hproof := hcert j hj₂ hj
    cases he : proofs j with
    | mean =>
      rw [he] at hproof
      exact (peeled_mean_bound (by omega) ξ A hA hr j hj).trans
        (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr hproof) (pow_pos hA _).le)
    | intervals cs =>
      rw [he] at hproof
      obtain ⟨lo,c,hval,hl,hu⟩ := interval_from_cover m j prev curr 0 cs hproof r hr₀ hr₁ (Or.inr rfl)
      have hx₀ : (lo:ℝ)*A≤‖ξ i‖ := (le_div_iff₀ hA).mp hl
      have hx₁ : ‖ξ i‖≤(c.upper:ℝ)*A := (div_le_iff₀ hA).mp hu
      have hhi : 0≤c.upper := Rat.cast_nonneg.mp (hr₀.trans hu)
      cases c with
      | newton h =>
        have hn := peeled_newton_bound ξ A hA curr h hhi hc
          (fun k => (hmax k (mem_univ _)).trans hx₁) hr j hj₂ hj
          (fun q hq => ih q hq (by omega))
        exact hn.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hval.2.2) (pow_pos hA _).le)
      | translated h b s =>
        obtain ⟨_,_,hb,hb₁,hs,hnum,hcap⟩ := hval
        have ht := peeled_translation_bound (by omega) ξ hc i A hA hU prev hprev
          lo h b s hx₀ hx₁ hhi hb hb₁ hs hnum j hj
        exact ht.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hcap) (pow_pos hA _).le)

end EHP
