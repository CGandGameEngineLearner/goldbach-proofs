import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv (sphereDiv ambDiv)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
  (β_ea δ_ea c_ea c_ea' delta_ea_spec delta_ea_pos c_ea_pos c_ea'_pos
   beta_ea_contDiffOn eaChart eaChartInv eaModel z0 U0 z0_norm U0_orth_z0
   frameIso frameIso_apply_z0 frameIso_apply_U0 adjoint_U_apply_z adjoint_U_apply_U
   orth_decomp_amb eaChart_norm eaModel_contDiffOn eaModel_hasFDerivAt fderiv_eaChart_eq
   eaChart_contDiff_bounds eaChartInv_eaChart eaChart_eaChartInv eaChartInv_contDiff_bounds)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
  (iteratedFDeriv_const_zero_of_pos)
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
  (contDiffOn_integral_finiteMeasure)

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps

abbrev Amb (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Amb d
abbrev Ed (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Ed d
noncomputable abbrev S (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.S d

/-! ## Section 0: Generic Iterated Derivative Helpers -/

lemma rpow_neg_le_mul_of_le {s t K : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : 1 ≤ K) (hst : t ≤ K * s) {r m : ℕ} (hr : r ≤ m) :
    s ^ (-(r : ℝ)) ≤ K ^ m * t ^ (-(r : ℝ)) := by
  rw [Real.rpow_neg hs.le, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_natCast,
    ← inv_pow, ← inv_pow]
  have hinv : s⁻¹ ≤ K * t⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hs]
    have : 1 ≤ K * s * t⁻¹ := by rw [← div_eq_mul_inv, one_le_div ht]; exact hst
    linarith
  calc (s⁻¹) ^ r ≤ (K * t⁻¹) ^ r := pow_le_pow_left₀ (by positivity) hinv r
    _ = K ^ r * (t⁻¹) ^ r := mul_pow K t⁻¹ r
    _ ≤ K ^ m * (t⁻¹) ^ r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hr) (by positivity)

lemma norm_iteratedFDeriv_iteratedFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j : ℕ) (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (i + j) f x‖ := by
  induction i generalizing j with
  | zero => rw [norm_iteratedFDeriv_zero, Nat.zero_add]
  | succ i ih =>
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    have hstep : fderiv ℝ (iteratedFDeriv ℝ j f) =
        ⇑(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F) ∘
          iteratedFDeriv ℝ (j + 1) f := by
      ext y v; rw [iteratedFDeriv_succ_eq_comp_left]; simp
    rw [hstep, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (j + 1),
      show i + (j + 1) = i + 1 + j by omega]

lemma contDiffOn_iteratedFDeriv_of_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} {m : ℕ} (j : ℕ)
    (hf : ContDiffOn ℝ ((j + m : ℕ) : ℕ∞) f s) :
    ContDiffOn ℝ ((m : ℕ) : ℕ∞) (iteratedFDeriv ℝ j f) s := by
  induction j generalizing m with
  | zero =>
    rw [show iteratedFDeriv ℝ 0 f = ⇑(continuousMultilinearCurryFin0 ℝ E F).symm ∘ f by ext x v; simp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
      (by simpa [Nat.zero_add] using hf)
  | succ j ih =>
    have hprev : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ j f) s :=
      ih (m := m + 1) (by rw [show j + (m + 1) = j + 1 + m by omega]; exact hf)
    have hfd : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ (iteratedFDeriv ℝ j f)) s :=
      (hprev.fderivWithin hs.uniqueDiffOn (by norm_cast)).congr
        fun x hx => (fderivWithin_of_isOpen hs hx).symm
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hfd

lemma iteratedFDeriv_comp_clm_of_open {G E F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} {N : ℕ∞ω} (hf : ContDiffOn ℝ N f s)
    (L : G →L[ℝ] E) {x : G} (hx : L x ∈ s) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    iteratedFDeriv ℝ k (f ∘ L) x = (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
  have hpre : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen k hpre hx, ← iteratedFDerivWithin_of_isOpen k hs hx]
  exact L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hpre.uniqueDiffOn hx hk

lemma norm_iteratedFDeriv_comp_clm_le_of_open {G E F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} {N : ℕ∞ω} (hf : ContDiffOn ℝ N f s)
    (L : G →L[ℝ] E) {C_L : ℝ} (hL : ‖L‖ ≤ C_L) {x : G} (hx : L x ∈ s) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ * C_L ^ k := by
  rw [iteratedFDeriv_comp_clm_of_open hs hf L hx hk]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _ : Fin k, ‖L‖ ≤ C_L ^ k := by
    simpa [Finset.prod_const] using pow_le_pow_left₀ (norm_nonneg L) hL k
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

lemma iteratedFDeriv_comp_add_clm_of_open {G E F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} {N : ℕ∞ω} (hf : ContDiffOn ℝ N f s)
    (c : E) (L : G →L[ℝ] E) {x : G} (hx : c + L x ∈ s) {k : ℕ} (hk : (k : ℕ∞ω) ≤ N) :
    iteratedFDeriv ℝ k (fun y => f (c + L y)) x =
      (iteratedFDeriv ℝ k f (c + L x)).compContinuousLinearMap (fun _ => L) := by
  let g : E → F := fun z => f (c + z)
  have ht : IsOpen ((fun z => c + z) ⁻¹' s) := hs.preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ N g ((fun z => c + z) ⁻¹' s) :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun _ h => h
  change iteratedFDeriv ℝ k (g ∘ L) x = _
  rw [iteratedFDeriv_comp_clm_of_open ht hg L (x := x) hx hk, iteratedFDeriv_comp_add_left k c (L x)]

lemma norm_iteratedFDerivWithin_bilin_rescaled {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F} {s : Set D} {x : D} {m : ℕ}
    {t Mf Mg : ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (ht : 0 < t) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffOn ℝ ((m : ℕ) : ℕ∞) f s) (hg : ContDiffOn ℝ ((m : ℕ) : ℕ∞) g s)
    (hfb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ Mf * t ^ (-(i : ℝ)))
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ Mg * t ^ (-(i : ℝ)))
    {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖ ≤
      (‖B‖ * (2 ^ m : ℝ) * Mf * Mg) * t ^ (-(j : ℝ)) := by
  have h0 := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs.uniqueDiffOn hx (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hs hx] at h0
  refine h0.trans ?_
  have hsum : ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ * ‖iteratedFDerivWithin ℝ (j - i) g s x‖ ≤
      (2 ^ m : ℝ) * Mf * Mg * t ^ (-(j : ℝ)) := by
    calc _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (Mf * t ^ (-(i : ℝ))) * (Mg * t ^ (-((j - i : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun i hi => by
              have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (j - i) hs hx]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i (by omega)) (Nat.cast_nonneg _))
                (hgb (j - i) (by omega)) (norm_nonneg _) (by positivity)
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Mf * Mg * t ^ (-(j : ℝ))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hp : t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)) = t ^ (-(j : ℝ)) := by
              rw [← Real.rpow_add ht]; congr 1; rw [Nat.cast_sub hi']; ring
            calc _ = (j.choose i : ℝ) * (Mf * Mg * (t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)))) := by ring
              _ = _ := by rw [hp]
      _ = (2 ^ j : ℝ) * (Mf * Mg * t ^ (-(j : ℝ))) := by
            rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 ^ j : ℝ) by exact_mod_cast Nat.sum_range_choose j]
      _ ≤ (2 ^ m : ℝ) * Mf * Mg * t ^ (-(j : ℝ)) :=
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
              (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg B)).trans_eq (by ring)

lemma norm_iteratedFDerivWithin_comp_clm_rescaled {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : D → F →L[ℝ] G} {g : D → E →L[ℝ] F} {s : Set D} {x : D} {m : ℕ}
    {t Mf Mg : ℝ} (hs : IsOpen s) (hx : x ∈ s) (ht : 0 < t) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffOn ℝ ((m : ℕ) : ℕ∞) f s) (hg : ContDiffOn ℝ ((m : ℕ) : ℕ∞) g s)
    (hfb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ Mf * t ^ (-(i : ℝ)))
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ Mg * t ^ (-(i : ℝ))) {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => (f y).comp (g y)) x‖ ≤ ((2 ^ m : ℝ) * Mf * Mg) * t ^ (-(j : ℝ)) := by
  have h1 := norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.compL ℝ E F G)
    hs hx ht hMf hMg hf hg hfb hgb hj
  have hcn := ContinuousLinearMap.norm_compL_le ℝ E F G
  exact h1.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [show 0 ≤ (2 ^ m : ℝ) * Mf * Mg by positivity]) (by positivity))

lemma norm_iteratedFDerivWithin_clm_apply_rescaled {D F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : D → F →L[ℝ] G} {g : D → F} {s : Set D} {x : D} {m : ℕ}
    {t Mf Mg : ℝ} (hs : IsOpen s) (hx : x ∈ s) (ht : 0 < t) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffOn ℝ ((m : ℕ) : ℕ∞) f s) (hg : ContDiffOn ℝ ((m : ℕ) : ℕ∞) g s)
    (hfb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ Mf * t ^ (-(i : ℝ)))
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ Mg * t ^ (-(i : ℝ))) {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => (f y) (g y)) x‖ ≤ ((2 ^ m : ℝ) * Mf * Mg) * t ^ (-(j : ℝ)) := by
  have h1 := norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
    hs hx ht hMf hMg hf hg hfb hgb hj
  have hid : ‖ContinuousLinearMap.id ℝ (F →L[ℝ] G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact h1.trans (by nlinarith [show 0 ≤ (2 ^ m : ℝ) * Mf * Mg * t ^ (-(j : ℝ)) by positivity])

lemma norm_iteratedFDerivWithin_inner_rescaled {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : D → E} {s : Set D} {x : D} {m : ℕ}
    {t Mf Mg : ℝ} (hs : IsOpen s) (hx : x ∈ s) (ht : 0 < t) (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf : ContDiffOn ℝ ((m : ℕ) : ℕ∞) f s) (hg : ContDiffOn ℝ ((m : ℕ) : ℕ∞) g s)
    (hfb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ Mf * t ^ (-(i : ℝ)))
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ Mg * t ^ (-(i : ℝ))) {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => ⟪f y, g y⟫_ℝ) x‖ ≤ ((2 ^ m : ℝ) * Mf * Mg) * t ^ (-(j : ℝ)) := by
  have h1 := norm_iteratedFDerivWithin_bilin_rescaled (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
    hs hx ht hMf hMg hf hg hfb hgb hj
  have hin : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
        rw [one_mul]; simpa [Real.norm_eq_abs] using abs_real_inner_le_norm u w
  exact h1.trans (by nlinarith [show 0 ≤ (2 ^ m : ℝ) * Mf * Mg * t ^ (-(j : ℝ)) by positivity])

lemma norm_iteratedFDeriv_mixed_le_joint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s₁ s₂ : Set E} (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂)
    {f : E × E → F} {m : ℕ} (hf : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) f (s₁ ×ˢ s₂))
    {a b : E} (ha : a ∈ s₁) (hb : b ∈ s₂) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun b' => f (a, b')) s₂ ∧
    ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun b' => f (a', b')) b) s₁ ∧
    ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun b' => f (a', b')) b) a‖ ≤
      ‖iteratedFDeriv ℝ (i + j) f (a, b)‖ := by
  let inl : E →L[ℝ] E × E := ContinuousLinearMap.inl ℝ E E
  let inr : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have hinl_n : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inl, Prod.norm_def]
  have hinr_n : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inr, Prod.norm_def]
  have hs_prod : IsOpen (s₁ ×ˢ s₂) := hs₁.prod hs₂
  let Φ : ContinuousMultilinearMap ℝ (fun _ : Fin j => E × E) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin j => inr)
  have hΦ_n : ‖Φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
    rw [one_mul]; refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le M _).trans ?_
    exact (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (norm_nonneg _) hinr_n j) (norm_nonneg M)).trans_eq (mul_one _)
  have hderiv_b_eq : ∀ a' ∈ s₁, iteratedFDeriv ℝ j (fun b' => f (a', b')) b = Φ (iteratedFDeriv ℝ j f (a', b)) := fun a' ha' => by
    simpa [inr, Φ] using iteratedFDeriv_comp_add_clm_of_open hs_prod hf (a', (0 : E)) inr (x := b)
      (by simp [inr, ha', hb]) (by exact_mod_cast (show j ≤ 2 * m by omega))
  have hcd_j : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (iteratedFDeriv ℝ j f) (s₁ ×ˢ s₂) :=
    contDiffOn_iteratedFDeriv_of_isOpen hs_prod j (hf.of_le (by exact_mod_cast (show j + m ≤ 2 * m by omega)))
  have hcd_a : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun b' => f (a', b')) b) s₁ :=
    (Φ.contDiff.comp_contDiffOn (hcd_j.comp (contDiffOn_id.prodMk contDiffOn_const) fun a' ha' => ⟨ha', hb⟩)).congr hderiv_b_eq
  refine ⟨(hf.of_le (by exact_mod_cast (show m ≤ 2 * m by omega))).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hb' => ⟨ha, hb'⟩), hcd_a, ?_⟩
  have hev_b : (fun a' => iteratedFDeriv ℝ j (fun b' => f (a', b')) b) =ᶠ[𝓝 a]
      (fun a' => Φ (iteratedFDeriv ℝ j f (a', b))) := Filter.eventually_of_mem (hs₁.mem_nhds ha) hderiv_b_eq
  rw [(hev_b.iteratedFDeriv ℝ i).eq_of_nhds]
  have hcd_ca : ContDiffAt ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j f (a', b)) a :=
    (hcd_j.comp (contDiffOn_id.prodMk contDiffOn_const) fun a' ha' => ⟨ha', hb⟩).contDiffAt (hs₁.mem_nhds ha)
  change ‖iteratedFDeriv ℝ i (⇑Φ ∘ fun a' => iteratedFDeriv ℝ j f (a', b)) a‖ ≤ _
  rw [Φ.iteratedFDeriv_comp_left hcd_ca (i := i) (by exact_mod_cast hi)]
  refine (Φ.norm_compContinuousMultilinearMap_le _).trans ?_
  calc ‖Φ‖ * ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j f (a', b)) a‖
      ≤ 1 * ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j f (a', b)) a‖ := mul_le_mul_of_nonneg_right hΦ_n (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j f ((0, b) + inl a')) a‖ := by simp [inl]
    _ ≤ ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ j f) (a, b)‖ := by
        rw [iteratedFDeriv_comp_add_clm_of_open hs_prod hcd_j (0, b) inl (x := a) (by simp [inl, ha, hb]) (by exact_mod_cast hi)]
        simp only [inl, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          ((mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (norm_nonneg _) hinl_n i) (norm_nonneg _)).trans_eq (mul_one _))
    _ = ‖iteratedFDeriv ℝ (i + j) f (a, b)‖ := norm_iteratedFDeriv_iteratedFDeriv i j f (a, b)

lemma contDiffOn_integral_Ioc_of_joint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {W : Set (E × ℝ)} (hW : IsOpen W)
    {m : ℕ} {g : E → ℝ → F}
    (hsub : s ×ˢ Set.Icc (0 : ℝ) 1 ⊆ W)
    (hg : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun q : E × ℝ => g q.1 q.2) W)
    {x0 : E} (hx0 : x0 ∈ s) :
    ∃ r > 0, Metric.ball x0 r ⊆ s ∧
      ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun x => ∫ τ in Set.Ioc (0 : ℝ) 1, g x τ) (Metric.ball x0 r) ∧
      ∀ x ∈ Metric.ball x0 r, ∀ k ≤ m,
        iteratedFDeriv ℝ k (fun y => ∫ τ in Set.Ioc (0 : ℝ) 1, g y τ) x =
          ∫ τ in Set.Ioc (0 : ℝ) 1, iteratedFDeriv ℝ k (fun y => g y τ) x := by
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp hs x0 hx0
  set r : ℝ := r0 / 2
  have hr_pos : 0 < r := by positivity
  have hcb_s : Metric.closedBall x0 r ⊆ s := fun x hx => hr0 (Metric.closedBall_subset_ball (by dsimp only [r]; linarith) hx)
  have hball_s : Metric.ball x0 r ⊆ s := Metric.ball_subset_closedBall.trans hcb_s
  set K : Set (E × ℝ) := Metric.closedBall x0 r ×ˢ Set.Icc (0 : ℝ) 1
  have hK_W : K ⊆ W := (Set.prod_mono hcb_s Subset.rfl).trans hsub
  let inl1 : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hcont_k : ∀ k ≤ m, ContinuousOn (fun q : E × ℝ => iteratedFDeriv ℝ k (fun y => g y q.2) q.1) K := fun k hk => by
    let Ψ := ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin k => inl1)
    have h1 : ContinuousOn (fun q : E × ℝ => Ψ (iteratedFDeriv ℝ k (fun p : E × ℝ => g p.1 p.2) q)) W :=
      Ψ.continuous.comp_continuousOn
        ((hg.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast hk) hW.uniqueDiffOn).congr
          fun q hq => (iteratedFDerivWithin_of_isOpen k hW hq).symm)
    exact (h1.mono hK_W).congr fun q hq => by
      simpa [inl1, Ψ] using iteratedFDeriv_comp_add_clm_of_open hW hg ((0 : E), q.2) inl1 (x := q.1)
        (by simpa [inl1] using hK_W hq) (by exact_mod_cast hk)
  have hex_M : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ q ∈ K, k ≤ m → ‖iteratedFDeriv ℝ k (fun y => g y q.2) q.1‖ ≤ Mk := fun k => by
    by_cases hk : k ≤ m
    · obtain ⟨q0, _, hq0⟩ := ((isCompact_closedBall x0 r).prod isCompact_Icc).exists_isMaxOn
        ⟨(x0, 0), ⟨Metric.mem_closedBall_self hr_pos.le, ⟨le_rfl, zero_le_one⟩⟩⟩ (hcont_k k hk).norm
      exact ⟨‖iteratedFDeriv ℝ k (fun y => g y q0.2) q0.1‖, norm_nonneg _, fun q hq _ => hq0 hq⟩
    · exact ⟨0, le_rfl, fun _ _ h => absurd h hk⟩
  choose M hM_nn hM using hex_M
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let g' : E → ℝ → F := fun x τ => if τ ∈ Set.Ioc (0 : ℝ) 1 then g x τ else 0
  have hcd' : ∀ τ : ℝ, ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun x => g' x τ) (Metric.ball x0 r) := fun τ => by
    dsimp only [g']; split_ifs with hτ
    · exact hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx => hsub ⟨hball_s hx, hτ.1.le, hτ.2⟩
    · exact contDiffOn_const
  have hmeas' : ∀ x ∈ Metric.ball x0 r, ∀ k ≤ m,
      AEStronglyMeasurable (fun τ => iteratedFDeriv ℝ k (fun y => g' y τ) x) μ := fun x hx k hk => by
    have hcont_τ : ContinuousOn (fun τ : ℝ => iteratedFDeriv ℝ k (fun y => g y τ) x) (Set.Ioc 0 1) :=
      (hcont_k k hk).comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨Metric.ball_subset_closedBall hx, hτ.1.le, hτ.2⟩
    exact (hcont_τ.aestronglyMeasurable measurableSet_Ioc).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; congr 1; ext y; simp only [g', hτ, ite_true])
  have hbd' : ∀ τ : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun y => g' y τ) x‖ ≤ M k := fun τ x hx k hk => by
    dsimp only [g']; split_ifs with hτ
    · exact hM k (x, τ) ⟨Metric.ball_subset_closedBall hx, hτ.1.le, hτ.2⟩ hk
    · cases k with
      | zero => simp [hM_nn 0]
      | succ k' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; exact hM_nn _
  have hint := contDiffOn_integral_finiteMeasure (μ := μ) Metric.isOpen_ball hcd' hmeas' hbd'
  have heq_int : ∀ x, (∫ τ in Set.Ioc (0 : ℝ) 1, g x τ) = ∫ τ, g' x τ ∂μ := fun x =>
    setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by simp only [g', hτ, ite_true]
  refine ⟨r, hr_pos, hball_s, hint.1.congr fun x _ => heq_int x, fun x hx k hk => ?_⟩
  simp_rw [heq_int]; rw [hint.2 x hx k hk]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by congr 1; ext y; simp only [g', hτ, ite_true]

/-! ## Section 1: Tangential Symmetric Tensors, symTanDiff, and tanLinErrKernel -/

noncomputable def tensorTrace {d : ℕ} (L : Amb d →L[ℝ] Amb d) : ℝ :=
  ∑ i : Fin (d + 1), ⟪L (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ

lemma tensorTrace_zero {d : ℕ} : tensorTrace (0 : Amb d →L[ℝ] Amb d) = 0 := by simp [tensorTrace]

lemma tensorTrace_add {d : ℕ} (L₁ L₂ : Amb d →L[ℝ] Amb d) :
    tensorTrace (L₁ + L₂) = tensorTrace L₁ + tensorTrace L₂ := by
  simp [tensorTrace, inner_add_left, Finset.sum_add_distrib]

lemma tensorTrace_smul {d : ℕ} (c : ℝ) (L : Amb d →L[ℝ] Amb d) :
    tensorTrace (c • L) = c * tensorTrace L := by
  simp [tensorTrace, real_inner_smul_left, Finset.mul_sum]

lemma tensorTrace_sub {d : ℕ} (L₁ L₂ : Amb d →L[ℝ] Amb d) :
    tensorTrace (L₁ - L₂) = tensorTrace L₁ - tensorTrace L₂ := by
  simp [tensorTrace, inner_sub_left, Finset.sum_sub_distrib]

lemma tensorTrace_linear {d : ℕ} :
    (∀ L₁ L₂ : Amb d →L[ℝ] Amb d, tensorTrace (L₁ + L₂) = tensorTrace L₁ + tensorTrace L₂) ∧
    (∀ (c : ℝ) (L : Amb d →L[ℝ] Amb d), tensorTrace (c • L) = c * tensorTrace L) ∧
    (∀ L₁ L₂ : Amb d →L[ℝ] Amb d, tensorTrace (L₁ - L₂) = tensorTrace L₁ - tensorTrace L₂) :=
  ⟨tensorTrace_add, tensorTrace_smul, tensorTrace_sub⟩

lemma tensorTrace_adjoint {d : ℕ} (L : Amb d →L[ℝ] Amb d) :
    tensorTrace (ContinuousLinearMap.adjoint L) = tensorTrace L :=
  Finset.sum_congr rfl fun i _ => by rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

lemma tensorTrace_le_norm {d : ℕ} (L : Amb d →L[ℝ] Amb d) :
    |tensorTrace L| ≤ ((d + 1 : ℕ) : ℝ) * ‖L‖ := by
  calc |tensorTrace L|
      ≤ ∑ i : Fin (d + 1), |⟪L (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (d + 1), ‖L‖ := Finset.sum_le_sum fun i _ => by
        have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : Amb d)‖ = 1 := by simp
        exact (abs_real_inner_le_norm _ _).trans (by rw [h1, mul_one]; exact (L.le_opNorm _).trans (by rw [h1, mul_one]))
    _ = ((d + 1 : ℕ) : ℝ) * ‖L‖ := by simp [Finset.sum_const]

lemma tensorTrace_eq_sum_frame {d : ℕ} {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) (L : Amb d →L[ℝ] Amb d) :
    tensorTrace L = ⟪L z, z⟫_ℝ + ∑ i : Fin d, ⟪L (U (EuclideanSpace.single i 1)), U (EuclideanSpace.single i 1)⟫_ℝ := by
  let J := frameIso d z hz U hUz
  have htrace_conj : tensorTrace (J.symm.toContinuousLinearMap.comp (L.comp J.toContinuousLinearMap)) = tensorTrace L := by
    let e := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
    have htr : ∀ A : Amb d →L[ℝ] Amb d, tensorTrace A = LinearMap.trace ℝ (Amb d) A.toLinearMap := fun A => by
      rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace, tensorTrace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, show e i = EuclideanSpace.single i (1 : ℝ) by ext k; simp [e],
        EuclideanSpace.inner_single_right]; simp [e]
    rw [htr, htr, show (J.symm.toContinuousLinearMap.comp (L.comp J.toContinuousLinearMap)).toLinearMap =
        (J.symm.toLinearMap.comp L.toLinearMap) * J.toLinearMap from rfl,
      LinearMap.trace_mul_comm, show J.toLinearMap * (J.symm.toLinearMap.comp L.toLinearMap) = L.toLinearMap by ext x; simp]
  rw [← htrace_conj]; unfold tensorTrace; rw [Fin.sum_univ_castSucc]
  have hlast : ⟪(J.symm.toContinuousLinearMap.comp (L.comp J.toContinuousLinearMap))
      (EuclideanSpace.single (Fin.last d) 1), EuclideanSpace.single (Fin.last d) 1⟫_ℝ = ⟪L z, z⟫_ℝ := by
    change ⟪J.symm (L (J (z0 d))), z0 d⟫_ℝ = ⟪L z, z⟫_ℝ
    rw [← J.inner_map_map, J.apply_symm_apply, frameIso_apply_z0 d z hz U hUz]
  have hcast : ∀ i : Fin d,
      ⟪(J.symm.toContinuousLinearMap.comp (L.comp J.toContinuousLinearMap))
        (EuclideanSpace.single i.castSucc 1), EuclideanSpace.single i.castSucc 1⟫_ℝ =
      ⟪L (U (EuclideanSpace.single i 1)), U (EuclideanSpace.single i 1)⟫_ℝ := fun i => by
    have hU0 : (EuclideanSpace.single i.castSucc (1 : ℝ) : Amb d) = U0 d (EuclideanSpace.single i 1) := by
      ext k; refine Fin.lastCases ?_ ?_ k
      · simp [U0, Fin.castSucc_ne_last]
      · intro j; simp [U0, Fin.castSucc_inj, Pi.single_apply]
    change ⟪J.symm (L (J (EuclideanSpace.single i.castSucc 1))), EuclideanSpace.single i.castSucc 1⟫_ℝ = _
    rw [← J.inner_map_map, J.apply_symm_apply, hU0, frameIso_apply_U0 d z hz U hUz]
  rw [hlast]; simp_rw [hcast]; ring

noncomputable def tanId {d : ℕ} (R : ℝ) (x : Amb d) : Amb d →L[ℝ] Amb d :=
  ContinuousLinearMap.id ℝ (Amb d) - (R ^ (-2 : ℤ) • innerSL ℝ x).smulRight x

def IsSymmTan {d : ℕ} (_R : ℝ) (x : Amb d) (L : Amb d →L[ℝ] Amb d) : Prop :=
  (∀ u v : Amb d, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ) ∧ L x = 0

lemma isSymmTan_zero {d : ℕ} (R : ℝ) (x : Amb d) : IsSymmTan R x 0 := ⟨fun _ _ => by simp, by simp⟩

lemma isSymmTan_add {d : ℕ} {R : ℝ} {x : Amb d} {L₁ L₂ : Amb d →L[ℝ] Amb d}
    (h1 : IsSymmTan R x L₁) (h2 : IsSymmTan R x L₂) : IsSymmTan R x (L₁ + L₂) :=
  ⟨fun u v => by simp [inner_add_left, inner_add_right, h1.1 u v, h2.1 u v], by simp [h1.2, h2.2]⟩

lemma isSymmTan_sub {d : ℕ} {R : ℝ} {x : Amb d} {L₁ L₂ : Amb d →L[ℝ] Amb d}
    (h1 : IsSymmTan R x L₁) (h2 : IsSymmTan R x L₂) : IsSymmTan R x (L₁ - L₂) :=
  ⟨fun u v => by simp [inner_sub_left, inner_sub_right, h1.1 u v, h2.1 u v], by simp [h1.2, h2.2]⟩

lemma isSymmTan_smul {d : ℕ} {R : ℝ} {x : Amb d} {L : Amb d →L[ℝ] Amb d}
    (c : ℝ) (h : IsSymmTan R x L) : IsSymmTan R x (c • L) :=
  ⟨fun u v => by simp [real_inner_smul_left, real_inner_smul_right, h.1 u v], by simp [h.2]⟩

lemma isSymmTan_scale_x {d : ℕ} {R₁ R₂ c : ℝ} {x : Amb d} {L : Amb d →L[ℝ] Amb d}
    (hc : c ≠ 0) : IsSymmTan R₁ (c • x) L ↔ IsSymmTan R₂ x L := by
  constructor <;> rintro ⟨hs, ht⟩ <;> refine ⟨hs, ?_⟩
  · rw [map_smul] at ht; exact (smul_eq_zero.mp ht).resolve_left hc
  · rw [map_smul, ht, smul_zero]

private lemma zpow_neg_two (R : ℝ) : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by
  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

lemma tanId_apply {d : ℕ} (R : ℝ) (x u : Amb d) :
    tanId R x u = u - (R ^ (-2 : ℤ) * ⟪x, u⟫_ℝ) • x := by simp [tanId]

lemma tanId_scale {d : ℕ} {R : ℝ} (hR : R ≠ 0) (x : Amb d) :
    tanId R x = tanId 1 (R⁻¹ • x) := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [tanId_apply, zpow_neg_two, one_pow, inv_one, one_mul, real_inner_smul_left, smul_smul]
  congr 2; field_simp [hR]

lemma tanId_isSymmTan {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R) :
    IsSymmTan R x (tanId R x) := by
  refine ⟨fun u v => ?_, ?_⟩
  · simp only [tanId_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u x]; ring
  · simp only [tanId_apply, real_inner_self_eq_norm_sq, hx, zpow_neg_two]
    rw [inv_mul_cancel₀ (sq_pos_of_pos hR).ne', one_smul, sub_self]

lemma tanId_comp_tanId {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R) :
    (tanId R x).comp (tanId R x) = tanId R x := by
  refine ContinuousLinearMap.ext fun u => ?_
  change tanId R x (tanId R x u) = tanId R x u
  conv_lhs => rw [tanId_apply R x u]
  rw [map_sub, map_smul, (tanId_isSymmTan hx hR).2, smul_zero, sub_zero]

lemma tanId_comp_of_isSymmTan {d : ℕ} {R : ℝ} {x : Amb d} {L : Amb d →L[ℝ] Amb d}
    (hL : IsSymmTan R x L) : (tanId R x).comp (L.comp (tanId R x)) = L := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, tanId_apply, map_sub, map_smul, hL.2, smul_zero, sub_zero]
  rw [show ⟪x, L u⟫_ℝ = 0 by rw [← hL.1, hL.2, inner_zero_left], mul_zero, zero_smul, sub_zero]

lemma tanId_apply_norm_le {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R) (u : Amb d) :
    ‖tanId R x u‖ ≤ ‖u‖ := by
  have hsq : ‖tanId R x u‖ ^ 2 = ‖u‖ ^ 2 - (R ^ 2)⁻¹ * ⟪x, u⟫_ℝ ^ 2 := by
    rw [tanId_apply, zpow_neg_two, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hx, real_inner_comm u x]
    field_simp [(sq_pos_of_pos hR).ne']; ring
  nlinarith [norm_nonneg (tanId R x u), norm_nonneg u, show 0 ≤ (R ^ 2)⁻¹ * ⟪x, u⟫_ℝ ^ 2 by positivity]

lemma tanId_opNorm_le_one {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R) :
    ‖tanId R x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [one_mul]; exact tanId_apply_norm_le hx hR u

lemma tensorTrace_tanId {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R) :
    tensorTrace (tanId R x) = (d : ℝ) := by
  unfold tensorTrace
  have hterm : ∀ i : Fin (d + 1), ⟪tanId R x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ =
      1 - (R ^ 2)⁻¹ * (x i) ^ 2 := fun i => by
    rw [tanId_apply, zpow_neg_two, inner_sub_left, real_inner_smul_left]
    simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]; simp [sq]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Part1aSphereArea.norm_sq_amb, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ (sq_pos_of_pos hR).ne']
  push_cast; ring

lemma tanId_quad_form {d : ℕ} {R : ℝ} {x y : Amb d} (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hR : 0 < R) :
    ⟪tanId R x (x - y), x - y⟫_ℝ = ‖x - y‖ ^ 2 * (1 - ‖x - y‖ ^ 2 / (4 * R ^ 2)) := by
  have hinn : ⟪x, x - y⟫_ℝ = ‖x - y‖ ^ 2 / 2 := by
    have h1 : ‖x - y‖ ^ 2 = 2 * R ^ 2 - 2 * ⟪x, y⟫_ℝ := by rw [norm_sub_sq_real, hx, hy]; ring
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]; linarith
  rw [tanId_apply, zpow_neg_two, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hinn]
  field_simp [(sq_pos_of_pos hR).ne']; ring

private lemma outer_isBoundedBilinear (d : ℕ) :
    IsBoundedBilinearMap ℝ (fun p : Amb d × Amb d => (innerSL ℝ p.1).smulRight p.2) :=
  ⟨fun _ _ _ => ContinuousLinearMap.ext fun _ => by
      simp only [ContinuousLinearMap.smulRight_apply, add_apply, innerSL_apply_apply, inner_add_left, add_smul],
   fun _ _ _ => ContinuousLinearMap.ext fun _ => by
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_smul],
   fun _ _ _ => ContinuousLinearMap.ext fun _ => by
      simp only [ContinuousLinearMap.smulRight_apply, add_apply, innerSL_apply_apply, smul_add],
   fun _ _ _ => ContinuousLinearMap.ext fun _ => by
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_comm],
   ⟨1, zero_lt_one, fun x y => by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
      calc |⟪x, u⟫_ℝ| * ‖y‖ ≤ (‖x‖ * ‖u‖) * ‖y‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x u) (norm_nonneg y)
        _ = ‖x‖ * ‖y‖ * ‖u‖ := by ring⟩⟩

lemma tanId_contDiff {d : ℕ} (R : ℝ) : ContDiff ℝ ∞ (tanId (d := d) R) := by
  have heq : tanId (d := d) R = fun x => ContinuousLinearMap.id ℝ (Amb d) - R ^ (-2 : ℤ) • (innerSL ℝ x).smulRight x := by
    ext x u; simp [tanId_apply, smul_smul]
  rw [heq]
  exact contDiff_const.sub (((outer_isBoundedBilinear d).contDiff.comp (contDiff_id.prodMk contDiff_id)).const_smul _)

lemma tanId_iteratedFDeriv_bound_mul {d : ℕ} (K : ℝ) (hK : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} {x : Amb d}, 0 < R → ‖x‖ ≤ K * R → ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (tanId (d := d) R) x‖ ≤ C * R ^ (-(j : ℝ)) := by
  have hbdd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall (0 : Amb d) K,
      ‖iteratedFDeriv ℝ j (tanId (d := d) 1) y‖ ≤ M := fun j => by
    obtain ⟨y0, _, hy0⟩ := (isCompact_closedBall (0 : Amb d) K).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hK⟩ (((tanId_contDiff (d := d) 1).continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    exact ⟨‖iteratedFDeriv ℝ j (tanId (d := d) 1) y0‖, norm_nonneg _, fun y hy => hy0 hy⟩
  choose M hM_nn hM using hbdd
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), M j,
    by linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (k + 1)) => hM_nn j)], fun {R x} hR hx j hj => ?_⟩
  have hsc : tanId (d := d) R = fun y => tanId (d := d) 1 (R⁻¹ • y) := funext (tanId_scale hR.ne')
  rw [hsc, congr_fun (iteratedFDeriv_comp_const_smul (i := j) R⁻¹ ((tanId_contDiff (d := d) 1).of_le (by simp))) x,
    norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hR) j)]
  have hmem : R⁻¹ • x ∈ Metric.closedBall (0 : Amb d) K := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_eq_div, div_le_iff₀ hR]; exact hx
  have hMj : M j ≤ 1 + ∑ i ∈ Finset.range (k + 1), M i := by
    have := Finset.single_le_sum (fun i _ => hM_nn i) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (k + 1))
    linarith
  rw [show (R⁻¹) ^ j = R ^ (-(j : ℝ)) by rw [Real.rpow_neg hR.le, Real.rpow_natCast, inv_pow]]
  exact (mul_le_mul_of_nonneg_left ((hM j _ hmem).trans hMj) (by positivity)).trans_eq (mul_comm _ _)

lemma tanId_iteratedFDeriv_bound {d : ℕ} (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} {x : Amb d}, 0 < R → ‖x‖ ≤ 2 * R → ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (tanId (d := d) R) x‖ ≤ C * R ^ (-(j : ℝ)) :=
  tanId_iteratedFDeriv_bound_mul 2 (by norm_num) k

noncomputable def symTanDiff {d : ℕ} (R : ℝ) (v : Amb d → Amb d) (x : Amb d) : Amb d →L[ℝ] Amb d :=
  (1 / 2 : ℝ) •
    ((tanId R x).comp ((fderiv ℝ v x).comp (tanId R x)) +
     (tanId R x).comp ((ContinuousLinearMap.adjoint (fderiv ℝ v x)).comp (tanId R x)))

lemma symTanDiff_isSymmTan {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R)
    (v : Amb d → Amb d) : IsSymmTan R x (symTanDiff R v x) := by
  have hP := tanId_isSymmTan hx hR
  refine ⟨fun u w => ?_, ?_⟩
  · simp only [symTanDiff, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
    congr 1; rw [hP.1 _ w, hP.1 _ w, ← hP.1 u _, ← hP.1 u _,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]; ring
  · simp only [symTanDiff, smul_apply, add_apply, ContinuousLinearMap.comp_apply, hP.2, map_zero, add_zero, smul_zero]

lemma symTanDiff_quad_form {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R)
    (v : Amb d → Amb d) (u : Amb d) :
    ⟪symTanDiff R v x u, u⟫_ℝ = ⟪fderiv ℝ v x (tanId R x u), tanId R x u⟫_ℝ := by
  have hP := (tanId_isSymmTan hx hR).1
  simp only [symTanDiff, smul_apply, add_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left, inner_add_left]
  rw [hP _ u, hP _ u, ContinuousLinearMap.adjoint_inner_left, real_inner_comm (tanId R x u)]; ring

private lemma tensorTrace_tanId_comp {d : ℕ} {R : ℝ} {x : Amb d} (hx : ‖x‖ = R) (hR : 0 < R)
    (L : Amb d →L[ℝ] Amb d) :
    tensorTrace ((tanId R x).comp (L.comp (tanId R x))) = tensorTrace L - R ^ (-2 : ℤ) * ⟪L x, x⟫_ℝ := by
  have hP := (tanId_isSymmTan hx hR).1
  unfold tensorTrace
  have hterm : ∀ i : Fin (d + 1),
      ⟪((tanId R x).comp (L.comp (tanId R x))) (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ =
      ⟪L (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ -
      R ^ (-2 : ℤ) * (x i * ⟪L (EuclideanSpace.single i 1), x⟫_ℝ) -
      R ^ (-2 : ℤ) * (x i * ⟪L x, EuclideanSpace.single i 1⟫_ℝ) +
      (R ^ (-2 : ℤ) * R ^ (-2 : ℤ)) * ((x i) ^ 2 * ⟪L x, x⟫_ℝ) := fun i => by
    change ⟪tanId R x (L (tanId R x (EuclideanSpace.single i 1))), EuclideanSpace.single i 1⟫_ℝ = _
    rw [hP, tanId_apply, EuclideanSpace.inner_single_right]
    simp only [one_mul, starRingEnd_apply, star_trivial, map_sub, map_smul, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hx_exp : x = ∑ i : Fin (d + 1), (x i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hsum1 : ∑ i : Fin (d + 1), x i * ⟪L (EuclideanSpace.single i 1), x⟫_ℝ = ⟪L x, x⟫_ℝ := by
    calc ∑ i : Fin (d + 1), x i * ⟪L (EuclideanSpace.single i 1), x⟫_ℝ
        = ∑ i : Fin (d + 1), ⟪L ((x i) • EuclideanSpace.single i 1), x⟫_ℝ :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_left]
      _ = ⟪L (∑ i : Fin (d + 1), (x i) • EuclideanSpace.single i 1), x⟫_ℝ := by rw [map_sum, sum_inner]
      _ = ⟪L x, x⟫_ℝ := by rw [← hx_exp]
  have hsum2 : ∑ i : Fin (d + 1), x i * ⟪L x, EuclideanSpace.single i 1⟫_ℝ = ⟪L x, x⟫_ℝ := by
    calc ∑ i : Fin (d + 1), x i * ⟪L x, EuclideanSpace.single i 1⟫_ℝ
        = ∑ i : Fin (d + 1), ⟪L x, (x i) • EuclideanSpace.single i 1⟫_ℝ :=
          Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
      _ = ⟪L x, ∑ i : Fin (d + 1), (x i) • EuclideanSpace.single i 1⟫_ℝ := by rw [inner_sum]
      _ = ⟪L x, x⟫_ℝ := by rw [← hx_exp]
  have hsum3 : ∑ i : Fin (d + 1), (x i) ^ 2 * ⟪L x, x⟫_ℝ = R ^ 2 * ⟪L x, x⟫_ℝ := by
    rw [← Finset.sum_mul, ← Part1aSphereArea.norm_sq_amb, hx]
  rw [hsum1, hsum2, hsum3, zpow_neg_two]; field_simp [(sq_pos_of_pos hR).ne']; ring

lemma tensorTrace_symTanDiff_eq_sphereDiv {d : ℕ} {R : ℝ} {x : Amb d}
    (hx : ‖x‖ = R) (hR : 0 < R) {v : Amb d → Amb d} (hv : DifferentiableAt ℝ v x) :
    tensorTrace (symTanDiff R v x) = sphereDiv R v x := by
  rw [symTanDiff, tensorTrace_smul, tensorTrace_add,
    tensorTrace_tanId_comp hx hR (fderiv ℝ v x),
    tensorTrace_tanId_comp hx hR (ContinuousLinearMap.adjoint (fderiv ℝ v x)),
    tensorTrace_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hamb : tensorTrace (fderiv ℝ v x) = ambDiv v x :=
    Finset.sum_congr rfl fun i _ => by
      have hproj := ((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).hasFDerivAt).comp x hv.hasFDerivAt
      change ⟪fderiv ℝ v x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ =
        fderiv ℝ (⇑(EuclideanSpace.proj i : Amb d →L[ℝ] ℝ) ∘ v) x (EuclideanSpace.single i 1)
      rw [hproj.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.inner_single_right]; simp
  rw [hamb, sphereDiv, real_inner_comm x (fderiv ℝ v x x)]; ring

theorem symTanDiff_contDiff_and_bounds {d : ℕ} (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R T B : ℝ} {x0 : Amb d} {v : Amb d → Amb d},
        0 < R → ‖x0‖ = R → 1 ≤ T → T ≤ 3 * R → 0 ≤ B →
        ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) v →
        (∀ j ≤ m + 1, ∀ y : Amb d, ‖iteratedFDeriv ℝ j v y‖ ≤ B * T ^ (1 - (j : ℝ))) →
        (∀ y : Amb d, T < ‖y - x0‖ → v y = 0) →
        ContDiff ℝ ((m : ℕ) : ℕ∞) (symTanDiff R v) ∧
        (∀ y : Amb d, T < ‖y - x0‖ → symTanDiff R v y = 0) ∧
        (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (symTanDiff R v) y‖ ≤ C * B * T ^ (-(j : ℝ))) := by
  obtain ⟨C_tan, hC_tan, htan_all⟩ := tanId_iteratedFDeriv_bound_mul (d := d) 4 (by norm_num) m
  set C0 : ℝ := C_tan * (3 : ℝ) ^ m
  set C : ℝ := (2 ^ m : ℝ) * C0 * ((2 ^ m : ℝ) * C0)
  refine ⟨C, by positivity, fun {R T B x0 v} hR hx0 hT1 hT3R hB hv_cd hv_bd hv_supp => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hfd_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ v) := hv_cd.fderiv_right (m := ((m : ℕ) : ℕ∞)) (by norm_cast)
  have hadj_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun y => ContinuousLinearMap.adjoint (fderiv ℝ v y)) :=
    (ContinuousLinearMap.adjoint : (Amb d →L[ℝ] Amb d) ≃ₗᵢ[ℝ] (Amb d →L[ℝ] Amb d)).toLinearIsometry.toContinuousLinearMap.contDiff.comp hfd_cd
  have htan_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (tanId (d := d) R) := (tanId_contDiff R).of_le (by exact_mod_cast le_top)
  have hcomp_cd : ∀ {f g : Amb d → (Amb d →L[ℝ] Amb d)},
      ContDiff ℝ ((m : ℕ) : ℕ∞) f → ContDiff ℝ ((m : ℕ) : ℕ∞) g →
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun y => (f y).comp (g y)) := fun hf hg =>
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb d) (Amb d)).isBoundedBilinearMap.contDiff.of_le
      (by exact_mod_cast le_top)).comp (hf.prodMk hg)
  have hsym_cd : ContDiff ℝ ((m : ℕ) : ℕ∞) (symTanDiff R v) :=
    ((hcomp_cd htan_cd (hcomp_cd hfd_cd htan_cd)).add
      (hcomp_cd htan_cd (hcomp_cd hadj_cd htan_cd))).const_smul (1 / 2 : ℝ)
  have hsym_out : ∀ y : Amb d, T < ‖y - x0‖ → symTanDiff R v y = 0 := fun y hy => by
    have hev : v =ᶠ[𝓝 y] fun _ => (0 : Amb d) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy) fun z hz => hv_supp z hz
    ext u; simp [symTanDiff, hev.fderiv_eq, fderiv_const_apply]
  refine ⟨hsym_cd, hsym_out, fun j hj y => ?_⟩
  by_cases hy : T < ‖y - x0‖
  · have hev : symTanDiff R v =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hy) fun z hz => hsym_out z hz
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  · push Not at hy
    have hy_norm : ‖y‖ ≤ 4 * R := by
      have := norm_add_le (y - x0) x0; rw [sub_add_cancel] at this; linarith
    have htan_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (tanId (d := d) R) y‖ ≤ C0 * T ^ (-(i : ℝ)) := fun i hi =>
      ((htan_all hR hy_norm i hi).trans
        (mul_le_mul_of_nonneg_left (rpow_neg_le_mul_of_le hR hT_pos (by norm_num) hT3R hi) hC_tan.le)).trans_eq (by dsimp only [C0]; ring)
    have hfd_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fderiv ℝ v) y‖ ≤ B * T ^ (-(i : ℝ)) := fun i hi => by
      rw [show ‖iteratedFDeriv ℝ i (fderiv ℝ v) y‖ = ‖iteratedFDeriv ℝ (i + 1) v y‖ by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]]
      have h1 := hv_bd (i + 1) (by omega) y
      rwa [show (1 : ℝ) - ((i + 1 : ℕ) : ℝ) = -(i : ℝ) by push_cast; ring] at h1
    have hadj_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun z => ContinuousLinearMap.adjoint (fderiv ℝ v z)) y‖ ≤ B * T ^ (-(i : ℝ)) :=
      fun i hi => by
        change ‖iteratedFDeriv ℝ i (⇑(ContinuousLinearMap.adjoint : (Amb d →L[ℝ] Amb d) ≃ₗᵢ[ℝ] _) ∘ fderiv ℝ v) y‖ ≤ _
        rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]; exact hfd_bd i hi
    have hcomp_bd : ∀ {f : Amb d → (Amb d →L[ℝ] Amb d)},
        ContDiff ℝ ((m : ℕ) : ℕ∞) f → (∀ i ≤ m, ‖iteratedFDeriv ℝ i f y‖ ≤ B * T ^ (-(i : ℝ))) →
        ‖iteratedFDeriv ℝ j (fun z => (tanId R z).comp ((f z).comp (tanId R z))) y‖ ≤ C * B * T ^ (-(j : ℝ)) := fun hf hfb =>
      (norm_iteratedFDerivWithin_comp_clm_rescaled isOpen_univ (mem_univ y) hT_pos (by positivity) (by positivity)
        htan_cd.contDiffOn (hcomp_cd hf htan_cd).contDiffOn htan_bd
        (fun i hi => norm_iteratedFDerivWithin_comp_clm_rescaled isOpen_univ (mem_univ y) hT_pos hB (by positivity)
          hf.contDiffOn htan_cd.contDiffOn hfb htan_bd hi) hj).trans_eq (by dsimp only [C]; ring)
    have hcd1 := hcomp_cd htan_cd (hcomp_cd hfd_cd htan_cd)
    have hcd2 := hcomp_cd htan_cd (hcomp_cd hadj_cd htan_cd)
    have hsc : iteratedFDeriv ℝ j (symTanDiff R v) y =
        (1 / 2 : ℝ) • (iteratedFDeriv ℝ j (fun z => (tanId R z).comp ((fderiv ℝ v z).comp (tanId R z))) y +
          iteratedFDeriv ℝ j (fun z => (tanId R z).comp ((ContinuousLinearMap.adjoint (fderiv ℝ v z)).comp (tanId R z))) y) := by
      have hadd := congr_fun (iteratedFDeriv_add (hcd1.of_le (by exact_mod_cast hj)) (hcd2.of_le (by exact_mod_cast hj))) y
      have hsm := iteratedFDeriv_const_smul_apply' (i := j) (a := (1 / 2 : ℝ)) (x := y)
        (f := fun z => (tanId R z).comp ((fderiv ℝ v z).comp (tanId R z)) +
          (tanId R z).comp ((ContinuousLinearMap.adjoint (fderiv ℝ v z)).comp (tanId R z)))
        ((hcd1.add hcd2).contDiffAt.of_le (by exact_mod_cast hj))
      change iteratedFDeriv ℝ j (fun z => (1 / 2 : ℝ) • ((tanId R z).comp ((fderiv ℝ v z).comp (tanId R z)) +
        (tanId R z).comp ((ContinuousLinearMap.adjoint (fderiv ℝ v z)).comp (tanId R z)))) y = _
      rw [hsm]; exact congr_arg ((1 / 2 : ℝ) • ·) hadd
    rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_add_le (iteratedFDeriv ℝ j (fun z => (tanId R z).comp ((fderiv ℝ v z).comp (tanId R z))) y)
      (iteratedFDeriv ℝ j (fun z => (tanId R z).comp ((ContinuousLinearMap.adjoint (fderiv ℝ v z)).comp (tanId R z))) y),
      hcomp_bd hfd_cd hfd_bd, hcomp_bd hadj_cd hadj_bd]

/-! ### Taylor Linearization Error Kernel tanLinErrKernel -/

noncomputable def tanLinErrKernel {d : ℕ} (R : ℝ) (v : Amb d → Amb d) (a b : Amb d) : ℝ :=
  let h : Amb d := a - b
  let nSph : Amb d := (‖h‖ ^ 2 / (2 * R ^ 2)) • a
  let pSph : Amb d := h - nSph
  (- ∫ τ in (0 : ℝ)..1, (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ)
    + ⟪fderiv ℝ v a nSph, pSph⟫_ℝ + ⟪fderiv ℝ v a h, nSph⟫_ℝ

private lemma inner_sub_taylor2 {d : ℕ} {U : Set (Amb d)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {v : Amb d → Amb d} (hv : ContDiffOn ℝ 2 v U)
    {a b : Amb d} (haU : a ∈ U) (hbU : b ∈ U) :
    let h : Amb d := a - b
    ⟪v a - v b, h⟫_ℝ = ⟪fderiv ℝ v a h, h⟫_ℝ -
      ∫ τ in (0 : ℝ)..1, (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ := by
  intro h
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, a - τ • h ∈ U := fun τ hτ => by
    rw [show a - τ • h = (1 - τ) • a + τ • b by dsimp only [h]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact hU_conv haU hbU (by linarith [hτ.2]) hτ.1 (by ring)
  let Φ : ℝ → ℝ := fun s => ⟪v (a - s • h) - (1 - s) • fderiv ℝ v (a - s • h) h, h⟫_ℝ
  let Φ' : ℝ → ℝ := fun τ => (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ
  have hphi_deriv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Φ (Φ' τ) τ := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
    have hv_cd : ContDiffAt ℝ 2 v (a - τ • h) := hv.contDiffAt (hU_open.mem_nhds (hseg τ hτ))
    have hline : HasDerivAt (fun s : ℝ => a - s • h) (-h) τ := by
      simpa using ((hasDerivAt_id τ).smul_const h).const_sub a
    have h1 : HasDerivAt (fun s : ℝ => v (a - s • h)) (fderiv ℝ v (a - τ • h) (-h)) τ :=
      (hv_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hline
    have hfd_h : HasDerivAt (fun s : ℝ => fderiv ℝ v (a - s • h) h)
        ((fderiv ℝ (fderiv ℝ v) (a - τ • h) (-h)) h) τ :=
      (ContinuousLinearMap.apply ℝ (Amb d) h).hasFDerivAt.comp_hasDerivAt τ
        (((hv_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hline)
    have h2 := (by simpa using (hasDerivAt_id τ).const_sub 1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ).smul hfd_h
    have hsub : HasDerivAt (fun s : ℝ => v (a - s • h) - (1 - s) • fderiv ℝ v (a - s • h) h)
        ((1 - τ) • iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h]) τ :=
      (h1.sub h2).congr_deriv (by
        rw [map_neg, map_neg, neg_apply, neg_one_smul, smul_neg, iteratedFDeriv_two_apply]; simp)
    have hinn : HasDerivAt (fun s : ℝ => ⟪h, v (a - s • h) - (1 - s) • fderiv ℝ v (a - s • h) h⟫_ℝ) (Φ' τ) τ :=
      ((innerSL ℝ h).hasFDerivAt.comp_hasDerivAt τ hsub).congr_deriv (by
        dsimp only [Φ']; rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm])
    exact hinn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => real_inner_comm _ _)
  have hint_cont : ContinuousOn Φ' (Set.Icc 0 1) := by
    have h2cont : ContinuousOn (iteratedFDeriv ℝ 2 v) U :=
      (hv.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hU_open.uniqueDiffOn).congr
        fun y hy => (iteratedFDerivWithin_of_isOpen 2 hU_open hy).symm
    have hcomp_c : ContinuousOn (fun τ : ℝ => iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h]) (Set.Icc 0 1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Amb d) (Amb d) ![h, h]).continuous.comp_continuousOn
        (h2cont.comp (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn hseg)
    exact (continuous_const.sub continuous_id).continuousOn.mul (hcomp_c.inner continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hphi_deriv (hint_cont.intervalIntegrable_of_Icc (by norm_num))
  have hΦ1 : Φ 1 = ⟪v b, h⟫_ℝ := by
    dsimp only [Φ]; rw [one_smul, sub_self, zero_smul, sub_zero, show a - h = b by dsimp only [h]; abel]
  have hΦ0 : Φ 0 = ⟪v a, h⟫_ℝ - ⟪fderiv ℝ v a h, h⟫_ℝ := by
    dsimp only [Φ]; rw [zero_smul, sub_zero, sub_zero, one_smul, inner_sub_left]
  rw [hΦ1, hΦ0] at hftc
  rw [inner_sub_left]; linarith

lemma tanLinErrKernel_eq_on_sphere_of_contDiffOn {d : ℕ} {R : ℝ} {U : Set (Amb d)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {v : Amb d → Amb d} (hv : ContDiffOn ℝ 2 v U)
    {a b : Amb d} (haU : a ∈ U) (hbU : b ∈ U)
    (ha : ‖a‖ = R) (hb : ‖b‖ = R) (hR : 0 < R) :
    ⟪v a - v b, a - b⟫_ℝ - ⟪symTanDiff R v a (a - b), a - b⟫_ℝ = tanLinErrKernel R v a b := by
  set h : Amb d := a - b
  set nSph : Amb d := (‖h‖ ^ 2 / (2 * R ^ 2)) • a
  set pSph : Amb d := h - nSph
  have htan_eq : tanId R a h = pSph := by
    have hinn : ⟪a, h⟫_ℝ = ‖h‖ ^ 2 / 2 := by
      have h1 : ‖a - b‖ ^ 2 = 2 * R ^ 2 - 2 * ⟪a, b⟫_ℝ := by rw [norm_sub_sq_real, ha, hb]; ring
      dsimp only [h]; rw [inner_sub_right, real_inner_self_eq_norm_sq, ha]; linarith
    rw [tanId_apply, zpow_neg_two, hinn]
    change h - ((R ^ 2)⁻¹ * (‖h‖ ^ 2 / 2)) • a = h - (‖h‖ ^ 2 / (2 * R ^ 2)) • a
    rw [show (R ^ 2)⁻¹ * (‖h‖ ^ 2 / 2) = ‖h‖ ^ 2 / (2 * R ^ 2) by ring]
  have hsym := symTanDiff_quad_form ha hR v h; rw [htan_eq] at hsym
  have hvab := inner_sub_taylor2 hU_open hU_conv hv haU hbU
  have hsplit : ⟪fderiv ℝ v a h, h⟫_ℝ - ⟪fderiv ℝ v a pSph, pSph⟫_ℝ =
      ⟪fderiv ℝ v a nSph, pSph⟫_ℝ + ⟪fderiv ℝ v a h, nSph⟫_ℝ := by
    have hh : h = pSph + nSph := by dsimp only [pSph]; abel
    conv_lhs => rw [hh, map_add, inner_add_left, inner_add_right, inner_add_right]
    conv_rhs => rw [hh, map_add, inner_add_left]
    ring
  dsimp only [tanLinErrKernel]; rw [hvab, hsym]; linarith

lemma tanLinErrKernel_eq_on_sphere {d : ℕ} {R : ℝ} {v : Amb d → Amb d}
    {a b : Amb d} (ha : ‖a‖ = R) (hb : ‖b‖ = R) (hR : 0 < R) (hv : ContDiff ℝ 2 v) :
    ⟪v a - v b, a - b⟫_ℝ - ⟪symTanDiff R v a (a - b), a - b⟫_ℝ = tanLinErrKernel R v a b :=
  tanLinErrKernel_eq_on_sphere_of_contDiffOn isOpen_univ convex_univ hv.contDiffOn (mem_univ a) (mem_univ b) ha hb hR

lemma tanLinErrKernel_pointwise_unrestricted_le {d : ℕ} {R T B : ℝ} {U : Set (Amb d)}
    (hU_conv : Convex ℝ U) {v : Amb d → Amb d}
    (hR : 0 < R) (hT1 : 1 ≤ T) (hT3R : T ≤ 3 * R) (hB : 0 ≤ B)
    {a b : Amb d} (haU : a ∈ U) (hbU : b ∈ U) (ha : ‖a‖ ≤ 2 * R)
    (hv1 : ‖iteratedFDeriv ℝ 1 v a‖ ≤ B) (hv2 : ∀ y ∈ U, ‖iteratedFDeriv ℝ 2 v y‖ ≤ B * T⁻¹) :
    |tanLinErrKernel R v a b| ≤ 7 * B * T⁻¹ * ‖a - b‖ ^ 3 * (1 + ‖a - b‖ / R) := by
  have hT_pos : 0 < T := by linarith
  set h : Amb d := a - b
  set nSph : Amb d := (‖h‖ ^ 2 / (2 * R ^ 2)) • a
  set pSph : Amb d := h - nSph
  have hRinv : R⁻¹ ≤ 3 * T⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hR]
    have : 1 ≤ 3 * R * T⁻¹ := by rw [← div_eq_mul_inv, one_le_div hT_pos]; exact hT3R
    linarith
  have hfd_a : ‖fderiv ℝ v a‖ ≤ B := by rwa [← norm_iteratedFDeriv_one]
  have hn_le : ‖nSph‖ ≤ ‖h‖ ^ 2 * R⁻¹ := by
    dsimp only [nSph]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖h‖ ^ 2 / (2 * R ^ 2) * ‖a‖ ≤ ‖h‖ ^ 2 / (2 * R ^ 2) * (2 * R) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = ‖h‖ ^ 2 * R⁻¹ := by field_simp [hR.ne']
  have hp_le : ‖pSph‖ ≤ ‖h‖ * (1 + ‖h‖ / R) := by
    have h1 := norm_sub_le h nSph
    calc ‖pSph‖ ≤ ‖h‖ + ‖h‖ ^ 2 * R⁻¹ := by linarith
      _ = ‖h‖ * (1 + ‖h‖ / R) := by rw [div_eq_mul_inv]; ring
  have ht1 : |∫ τ in (0 : ℝ)..1, (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ| ≤
      B * T⁻¹ * ‖h‖ ^ 3 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun τ => (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ)
      (C := B * T⁻¹ * ‖h‖ ^ 3) fun τ hτ => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
        have hmem : a - τ • h ∈ U := by
          rw [show a - τ • h = (1 - τ) • a + τ • b by dsimp only [h]; rw [sub_smul, one_smul, smul_sub]; abel]
          exact hU_conv haU hbU (by linarith [hτ.2]) hτ.1.le (by ring)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        have hinn : |⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ| ≤ B * T⁻¹ * ‖h‖ ^ 3 := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hml := (iteratedFDeriv ℝ 2 v (a - τ • h)).le_opNorm ![h, h]
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hml
          calc ‖iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h]‖ * ‖h‖
              ≤ (B * T⁻¹ * (‖h‖ * ‖h‖)) * ‖h‖ :=
                mul_le_mul_of_nonneg_right (hml.trans (mul_le_mul_of_nonneg_right (hv2 _ hmem) (by positivity))) (norm_nonneg h)
            _ = B * T⁻¹ * ‖h‖ ^ 3 := by ring
        exact (mul_le_mul (by linarith [hτ.1]) hinn (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa [Real.norm_eq_abs] using hbd
  have ht2 : |⟪fderiv ℝ v a nSph, pSph⟫_ℝ| ≤ 3 * B * T⁻¹ * ‖h‖ ^ 3 * (1 + ‖h‖ / R) := by
    calc |⟪fderiv ℝ v a nSph, pSph⟫_ℝ| ≤ ‖fderiv ℝ v a‖ * ‖nSph‖ * ‖pSph‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((fderiv ℝ v a).le_opNorm _) (norm_nonneg _))
      _ ≤ B * (‖h‖ ^ 2 * R⁻¹) * (‖h‖ * (1 + ‖h‖ / R)) := by gcongr
      _ ≤ B * (‖h‖ ^ 2 * (3 * T⁻¹)) * (‖h‖ * (1 + ‖h‖ / R)) := by gcongr
      _ = 3 * B * T⁻¹ * ‖h‖ ^ 3 * (1 + ‖h‖ / R) := by ring
  have ht3 : |⟪fderiv ℝ v a h, nSph⟫_ℝ| ≤ 3 * B * T⁻¹ * ‖h‖ ^ 3 := by
    calc |⟪fderiv ℝ v a h, nSph⟫_ℝ| ≤ ‖fderiv ℝ v a‖ * ‖h‖ * ‖nSph‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((fderiv ℝ v a).le_opNorm _) (norm_nonneg _))
      _ ≤ B * ‖h‖ * (‖h‖ ^ 2 * R⁻¹) := by gcongr
      _ ≤ B * ‖h‖ * (‖h‖ ^ 2 * (3 * T⁻¹)) := by gcongr
      _ = 3 * B * T⁻¹ * ‖h‖ ^ 3 := by ring
  have h1le : 1 ≤ 1 + ‖h‖ / R := le_add_of_nonneg_right (by positivity)
  have hsum : B * T⁻¹ * ‖h‖ ^ 3 + 3 * B * T⁻¹ * ‖h‖ ^ 3 * (1 + ‖h‖ / R) + 3 * B * T⁻¹ * ‖h‖ ^ 3 ≤
      7 * B * T⁻¹ * ‖h‖ ^ 3 * (1 + ‖h‖ / R) := by
    have hnn : 0 ≤ B * T⁻¹ * ‖h‖ ^ 3 := by positivity
    nlinarith
  dsimp only [tanLinErrKernel]
  set I1 : ℝ := ∫ τ in (0 : ℝ)..1, (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (a - τ • h) ![h, h], h⟫_ℝ
  set I2 : ℝ := ⟪fderiv ℝ v a nSph, pSph⟫_ℝ
  set I3 : ℝ := ⟪fderiv ℝ v a h, nSph⟫_ℝ
  have htri : |-I1 + I2 + I3| ≤ |I1| + |I2| + |I3| := by
    have h1 := abs_add_le (-I1 + I2) I3
    have h2 := abs_add_le (-I1) I2
    rw [abs_neg] at h2; linarith
  linarith

lemma tanLinErrKernel_pointwise_le {d : ℕ} {R T B : ℝ} {v : Amb d → Amb d}
    (hR : 0 < R) (hT1 : 1 ≤ T) (hT3R : T ≤ 3 * R) (hB : 0 ≤ B)
    {a b : Amb d} (ha : ‖a‖ ≤ 2 * R) (hab : ‖a - b‖ ≤ 48 * R)
    (hv1 : ‖iteratedFDeriv ℝ 1 v a‖ ≤ B) (hv2 : ∀ y : Amb d, ‖iteratedFDeriv ℝ 2 v y‖ ≤ B * T⁻¹) :
    |tanLinErrKernel R v a b| ≤ 343 * B * T⁻¹ * ‖a - b‖ ^ 3 := by
  have hT_pos : 0 < T := by linarith
  have h1 := tanLinErrKernel_pointwise_unrestricted_le convex_univ hR hT1 hT3R hB (mem_univ a) (mem_univ b)
    ha hv1 (fun y _ => hv2 y)
  have hrat : 1 + ‖a - b‖ / R ≤ 49 := by
    have : ‖a - b‖ / R ≤ 48 := (div_le_iff₀ hR).mpr hab
    linarith
  have hnn : 0 ≤ 7 * B * T⁻¹ * ‖a - b‖ ^ 3 := by positivity
  calc |tanLinErrKernel R v a b| ≤ 7 * B * T⁻¹ * ‖a - b‖ ^ 3 * (1 + ‖a - b‖ / R) := h1
    _ ≤ 7 * B * T⁻¹ * ‖a - b‖ ^ 3 * 49 := mul_le_mul_of_nonneg_left hrat hnn
    _ = 343 * B * T⁻¹ * ‖a - b‖ ^ 3 := by ring

private lemma norm_iteratedFDeriv_sub_prod_le {d : ℕ} {t : ℝ} (ht : 0 < t)
    {a b : Amb d} (hab : ‖a - b‖ ≤ 4 * t) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun p : Amb d × Amb d => p.1 - p.2) (a, b)‖ ≤ (4 * t) * t ^ (-(r : ℝ)) := by
  let L : Amb d × Amb d →L[ℝ] Amb d := ContinuousLinearMap.fst ℝ (Amb d) (Amb d) - ContinuousLinearMap.snd ℝ (Amb d) (Amb d)
  change ‖iteratedFDeriv ℝ r L (a, b)‖ ≤ _
  cases r with
  | zero => simpa [L, norm_iteratedFDeriv_zero] using hab
  | succ r' => cases r' with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv, show (-(1 : ℕ) : ℝ) = -1 by simp, Real.rpow_neg_one,
        show 4 * t * t⁻¹ = 4 by field_simp [ht.ne']]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => by
        change ‖p.1 - p.2‖ ≤ 4 * ‖p‖; linarith [norm_sub_le p.1 p.2, norm_fst_le p, norm_snd_le p, norm_nonneg p]
    | succ r'' =>
      have h0 : iteratedFDeriv ℝ (r'' + 2) L (a, b) = 0 := by
        rw [show r'' + 2 = (r'' + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv, iteratedFDeriv_const_zero_of_pos (by omega)]
        exact LinearIsometryEquiv.map_zero _
      rw [h0, norm_zero]; positivity

private lemma norm_iteratedFDeriv_fst_prod_le {d : ℕ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (htR : t ≤ 12 * R) {a b : Amb d} (ha : ‖a‖ ≤ 2 * R) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun p : Amb d × Amb d => p.1) (a, b)‖ ≤ (12 * R) * t ^ (-(r : ℝ)) := by
  let L : Amb d × Amb d →L[ℝ] Amb d := ContinuousLinearMap.fst ℝ (Amb d) (Amb d)
  change ‖iteratedFDeriv ℝ r L (a, b)‖ ≤ _
  cases r with
  | zero => rw [norm_iteratedFDeriv_zero]; simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]; change ‖a‖ ≤ 12 * R; linarith
  | succ r' => cases r' with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv, show (-(1 : ℕ) : ℝ) = -1 by simp, Real.rpow_neg_one]
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact norm_fst_le p
      have h1 : 1 ≤ 12 * R * t⁻¹ := by rw [← div_eq_mul_inv, one_le_div ht]; exact htR
      linarith
    | succ r'' =>
      have h0 : iteratedFDeriv ℝ (r'' + 2) L (a, b) = 0 := by
        rw [show r'' + 2 = (r'' + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv, iteratedFDeriv_const_zero_of_pos (by omega)]
        exact LinearIsometryEquiv.map_zero _
      rw [h0, norm_zero]; positivity

private noncomputable def tanLinErrF1 {d : ℕ} (v : Amb d → Amb d) (p : Amb d × Amb d) : ℝ :=
  - ∫ τ in (0 : ℝ)..1, (1 - τ) * ⟪iteratedFDeriv ℝ 2 v (p.1 - τ • (p.1 - p.2)) ![p.1 - p.2, p.1 - p.2], p.1 - p.2⟫_ℝ

private noncomputable def tanLinErrF23 {d : ℕ} (R : ℝ) (v : Amb d → Amb d) (p : Amb d × Amb d) : ℝ :=
  let h : Amb d := p.1 - p.2
  let nSph : Amb d := (‖h‖ ^ 2 / (2 * R ^ 2)) • p.1
  ⟪fderiv ℝ v p.1 nSph, h - nSph⟫_ℝ + ⟪fderiv ℝ v p.1 h, nSph⟫_ℝ

private lemma tanLinErrKernel_f1_bounds {d : ℕ} (m : ℕ) {T t B : ℝ} {U : Set (Amb d)}
    {v : Amb d → Amb d} {a b : Amb d}
    (hT1 : 1 ≤ T) (ht : 0 < t) (ht4T : t ≤ 4 * T) (hB : 0 ≤ B)
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hcbU : Metric.closedBall a (4 * t) ⊆ U)
    (hab : ‖a - b‖ ≤ 4 * t) (hv_cd : ContDiffOn ℝ ((2 * m + 2 : ℕ) : ℕ∞) v U)
    (hv_bd : ∀ r ≤ 2 * m + 2, ∀ y ∈ Metric.closedBall a (4 * t),
      ‖iteratedFDeriv ℝ r v y‖ ≤ B * T ^ (1 - (r : ℝ))) :
    ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (tanLinErrF1 v) (U ×ˢ U) ∧
      ∀ k ≤ 2 * m, ‖iteratedFDeriv ℝ k (tanLinErrF1 v) (a, b)‖ ≤
        ((2 ^ (2 * m) : ℝ) ^ 3 * (4 ^ (2 * m) : ℝ) * 64) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) := by
  have hT_pos : 0 < T := by linarith
  have h2m_inf : (((2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hTinv : ∀ r ≤ 2 * m, T ^ (-(r : ℝ)) ≤ (4 ^ (2 * m) : ℝ) * t ^ (-(r : ℝ)) := fun r hr =>
    rpow_neg_le_mul_of_le hT_pos ht (by norm_num) ht4T hr
  let hfn : Amb d × Amb d → Amb d := fun p => p.1 - p.2
  let Lτ : ℝ → (Amb d × Amb d →L[ℝ] Amb d) := fun τ =>
    (1 - τ) • ContinuousLinearMap.fst ℝ (Amb d) (Amb d) + τ • ContinuousLinearMap.snd ℝ (Amb d) (Amb d)
  let gτ : Amb d × Amb d → ℝ → ℝ := fun p τ =>
    (1 - τ) * ⟪((fderiv ℝ (fderiv ℝ v) (Lτ τ p)) (hfn p)) (hfn p), hfn p⟫_ℝ
  have hf1_eq : tanLinErrF1 v = fun p => - ∫ τ in Set.Ioc (0 : ℝ) 1, gτ p τ := funext fun p => by
    dsimp only [tanLinErrF1]; congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
    dsimp only [gτ, hfn]
    rw [show Lτ τ p = p.1 - τ • (p.1 - p.2) by change (1 - τ) • p.1 + τ • p.2 = _; rw [sub_smul, one_smul, smul_sub]; abel,
      iteratedFDeriv_two_apply]; rfl
  have hU2_open : IsOpen (U ×ˢ U) := hU_open.prod hU_open
  have hfd1 : ContDiffOn ℝ ((2 * m + 1 : ℕ) : ℕ∞) (fderiv ℝ v) U :=
    (hv_cd.fderivWithin hU_open.uniqueDiffOn (m := ((2 * m + 1 : ℕ) : ℕ∞)) (by norm_cast)).congr
      fun y hy => (fderivWithin_of_isOpen hU_open hy).symm
  have hd2_v_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fderiv ℝ (fderiv ℝ v)) U :=
    (hfd1.fderivWithin hU_open.uniqueDiffOn (m := ((2 * m : ℕ) : ℕ∞)) (by norm_cast)).congr
      fun y hy => (fderivWithin_of_isOpen hU_open hy).symm
  have hhfn_cd : ContDiff ℝ ∞ hfn := contDiff_fst.sub contDiff_snd
  have hh_on : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) hfn (U ×ˢ U) := (hhfn_cd.of_le h2m_inf).contDiffOn
  have hLτ_maps : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (Lτ τ) (U ×ˢ U) U := fun τ hτ p hp => by
    change (1 - τ) • p.1 + τ • p.2 ∈ U; exact hU_conv hp.1 hp.2 (by linarith [hτ.2]) hτ.1 (by ring)
  let Φ_L : (Amb d × Amb d) × ℝ → Amb d := fun q => Lτ q.2 q.1
  have hΦ_cd : ContDiff ℝ ∞ Φ_L :=
    ((contDiff_const.sub contDiff_snd).smul (contDiff_fst.comp contDiff_fst)).add (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  have hgτ_joint : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun q : (Amb d × Amb d) × ℝ => gτ q.1 q.2) (Φ_L ⁻¹' U) := by
    have hd2_W : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun q : (Amb d × Amb d) × ℝ => fderiv ℝ (fderiv ℝ v) (Φ_L q)) (Φ_L ⁻¹' U) :=
      hd2_v_cd.comp (hΦ_cd.of_le h2m_inf).contDiffOn fun _ h => h
    have hh_W : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun q : (Amb d × Amb d) × ℝ => hfn q.1) (Φ_L ⁻¹' U) :=
      ((hhfn_cd.comp contDiff_fst).of_le h2m_inf).contDiffOn
    exact (contDiffOn_const.sub contDiffOn_snd).mul (((hd2_W.clm_apply hh_W).clm_apply hh_W).inner ℝ hh_W)
  have hf1_loc : ∀ p0 ∈ U ×ˢ U, ContDiffAt ℝ ((2 * m : ℕ) : ℕ∞) (tanLinErrF1 v) p0 ∧
      ∀ k ≤ 2 * m, iteratedFDeriv ℝ k (tanLinErrF1 v) p0 = - ∫ τ in Set.Ioc (0 : ℝ) 1, iteratedFDeriv ℝ k (fun q => gτ q τ) p0 := fun p0 hp0 => by
    obtain ⟨r, hr, _, hcd_b, hder_b⟩ := contDiffOn_integral_Ioc_of_joint hU2_open (hU_open.preimage hΦ_cd.continuous)
      (fun ⟨p, τ⟩ ⟨hp, hτ⟩ => hLτ_maps τ hτ hp) hgτ_joint hp0
    rw [hf1_eq]
    refine ⟨hcd_b.neg.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)), fun k hk => ?_⟩
    change iteratedFDeriv ℝ k (-(fun q => ∫ τ in Set.Ioc (0 : ℝ) 1, gτ q τ)) p0 = _
    rw [iteratedFDeriv_neg_apply, hder_b p0 (Metric.mem_ball_self hr) k hk]
  refine ⟨fun p0 hp0 => (hf1_loc p0 hp0).1.contDiffWithinAt, fun k hk => ?_⟩
  have haU : a ∈ U := hcbU (Metric.mem_closedBall_self (by positivity))
  have hbU : b ∈ U := hcbU (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hab)
  rw [(hf1_loc (a, b) ⟨haU, hbU⟩).2 k hk, norm_neg]
  refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioc])
    (C := ((2 ^ (2 * m) : ℝ) ^ 3 * (4 ^ (2 * m) : ℝ) * 64) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ))) fun τ hτ => ?_).trans
    (by simp [Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
  have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hLτ_n : ‖Lτ τ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; change ‖(1 - τ) • p.1 + τ • p.2‖ ≤ ‖p‖
    have h1 := norm_add_le ((1 - τ) • p.1) (τ • p.2)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ01.2]), abs_of_nonneg hτ01.1] at h1
    have hfst : (1 - τ) * ‖p.1‖ ≤ (1 - τ) * ‖p‖ := mul_le_mul_of_nonneg_left (norm_fst_le p) (by linarith [hτ01.2])
    have hsnd : τ * ‖p.2‖ ≤ τ * ‖p‖ := mul_le_mul_of_nonneg_left (norm_snd_le p) hτ01.1
    linarith
  have hmem_cb : Lτ τ (a, b) ∈ Metric.closedBall a (4 * t) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show Lτ τ (a, b) - a = (-τ) • (a - b) by change (1 - τ) • a + τ • b - a = _; rw [sub_smul, one_smul, neg_smul, smul_sub]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ01.1]
    exact (mul_le_mul hτ01.2 hab (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h0_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun q => fderiv ℝ (fderiv ℝ v) (Lτ τ q)) (U ×ˢ U) :=
    hd2_v_cd.comp (Lτ τ).contDiff.contDiffOn (hLτ_maps τ hτ01)
  have h0_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r (fun q => fderiv ℝ (fderiv ℝ v) (Lτ τ q)) (a, b)‖ ≤
      ((4 ^ (2 * m) : ℝ) * B * T⁻¹) * t ^ (-(r : ℝ)) := fun r hr => by
    have hcomp := norm_iteratedFDeriv_comp_clm_le_of_open hU_open hd2_v_cd (Lτ τ) hLτ_n (x := (a, b)) (hcbU hmem_cb) (by exact_mod_cast hr)
    rw [one_pow, mul_one, show ‖iteratedFDeriv ℝ r (fderiv ℝ (fderiv ℝ v)) (Lτ τ (a, b))‖ = ‖iteratedFDeriv ℝ (r + 2) v (Lτ τ (a, b))‖ by
      rw [show r + 2 = (r + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]] at hcomp
    have hvb := hv_bd (r + 2) (by omega) (Lτ τ (a, b)) hmem_cb
    rw [show T ^ (1 - ((r + 2 : ℕ) : ℝ)) = T⁻¹ * T ^ (-(r : ℝ)) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hT_pos]; congr 1; push_cast; ring] at hvb
    exact (hcomp.trans hvb).trans (by
      rw [show B * (T⁻¹ * T ^ (-(r : ℝ))) = (B * T⁻¹) * T ^ (-(r : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left (hTinv r hr) (by positivity)).trans_eq (by ring))
  have hh_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r hfn (a, b)‖ ≤ (4 * t) * t ^ (-(r : ℝ)) := fun r _ => norm_iteratedFDeriv_sub_prod_le ht hab r
  have h1_cd := h0_cd.clm_apply hh_on; have h2_cd := h1_cd.clm_apply hh_on; have h3_cd := h2_cd.inner ℝ hh_on
  have h3_bd := norm_iteratedFDerivWithin_inner_rescaled hU2_open ⟨haU, hbU⟩ ht (by positivity) (by positivity) h2_cd hh_on
    (fun r hr => norm_iteratedFDerivWithin_clm_apply_rescaled hU2_open ⟨haU, hbU⟩ ht (by positivity) (by positivity) h1_cd hh_on
      (fun s hs => norm_iteratedFDerivWithin_clm_apply_rescaled hU2_open ⟨haU, hbU⟩ ht (by positivity) (by positivity) h0_cd hh_on h0_bd hh_bd hs) hh_bd hr) hh_bd hk
  have hsm := iteratedFDeriv_const_smul_apply' (i := k) (a := 1 - τ) (x := (a, b))
    (f := fun q => ⟪((fderiv ℝ (fderiv ℝ v) (Lτ τ q)) (hfn q)) (hfn q), hfn q⟫_ℝ)
    ((h3_cd.contDiffAt (hU2_open.mem_nhds ⟨haU, hbU⟩)).of_le (by exact_mod_cast hk))
  change ‖iteratedFDeriv ℝ k (fun q => (1 - τ) • ⟪((fderiv ℝ (fderiv ℝ v) (Lτ τ q)) (hfn q)) (hfn q), hfn q⟫_ℝ) (a, b)‖ ≤ _
  rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
  exact (mul_le_mul (by linarith [hτ.1]) h3_bd (norm_nonneg _) zero_le_one).trans_eq (by rw [div_eq_mul_inv]; ring)

private lemma tanLinErrKernel_f23_bounds {d : ℕ} (m : ℕ) {R T t B : ℝ} {U : Set (Amb d)}
    {v : Amb d → Amb d} {a b : Amb d}
    (hR : 0 < R) (hT1 : 1 ≤ T) (hT3R : T ≤ 3 * R) (ht : 0 < t) (ht4T : t ≤ 4 * T) (hB : 0 ≤ B)
    (hU_open : IsOpen U) (hcbU : Metric.closedBall a (4 * t) ⊆ U)
    (ha : ‖a‖ ≤ 2 * R) (hab : ‖a - b‖ ≤ 4 * t) (hv_cd : ContDiffOn ℝ ((2 * m + 2 : ℕ) : ℕ∞) v U)
    (hv_bd : ∀ r ≤ 2 * m + 2, ∀ y ∈ Metric.closedBall a (4 * t),
      ‖iteratedFDeriv ℝ r v y‖ ≤ B * T ^ (1 - (r : ℝ))) :
    ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (tanLinErrF23 R v) (U ×ˢ U) ∧
      ∀ k ≤ 2 * m, ‖iteratedFDeriv ℝ k (tanLinErrF23 R v) (a, b)‖ ≤
        (2 * (2 ^ (2 * m) : ℝ) * ((2 ^ (2 * m) : ℝ) * (4 ^ (2 * m) : ℝ) * (288 * (2 ^ (2 * m) : ℝ) * (2 ^ (2 * m) : ℝ))) *
          (4 + 4 * (288 * (2 ^ (2 * m) : ℝ) * (2 ^ (2 * m) : ℝ)))) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) := by
  set M2m : ℝ := (2 ^ (2 * m) : ℝ)
  set C_nSph : ℝ := 288 * M2m * M2m
  set C_pSph : ℝ := 4 + 4 * C_nSph
  have hT_pos : 0 < T := by linarith
  have htR : t ≤ 12 * R := by linarith
  have h2m_inf : (((2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hRinv : R⁻¹ ≤ 3 * T⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hR]; have : 1 ≤ 3 * R * T⁻¹ := by rw [← div_eq_mul_inv, one_le_div hT_pos]; exact hT3R
    linarith
  have hTinv : ∀ r ≤ 2 * m, T ^ (-(r : ℝ)) ≤ (4 ^ (2 * m) : ℝ) * t ^ (-(r : ℝ)) := fun r hr =>
    rpow_neg_le_mul_of_le hT_pos ht (by norm_num) ht4T hr
  let hfn : Amb d × Amb d → Amb d := fun p => p.1 - p.2
  let nSphFn : Amb d × Amb d → Amb d := fun p => (‖hfn p‖ ^ 2 / (2 * R ^ 2)) • p.1
  let pSphFn : Amb d × Amb d → Amb d := fun p => hfn p - nSphFn p
  have hU2_open : IsOpen (U ×ˢ U) := hU_open.prod hU_open
  have hfd_v_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fderiv ℝ v) U :=
    ((hv_cd.fderivWithin hU_open.uniqueDiffOn (m := ((2 * m + 1 : ℕ) : ℕ∞)) (by norm_cast)).congr
      fun y hy => (fderivWithin_of_isOpen hU_open hy).symm).of_le (by exact_mod_cast (show 2 * m ≤ 2 * m + 1 by omega))
  have hhfn_cd : ContDiff ℝ ∞ hfn := contDiff_fst.sub contDiff_snd
  have hnSph_cd : ContDiff ℝ ∞ nSphFn := (((contDiff_norm_sq ℝ).comp hhfn_cd).div_const (2 * R ^ 2)).smul contDiff_fst
  have hh_on : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) hfn (U ×ˢ U) := (hhfn_cd.of_le h2m_inf).contDiffOn
  have hn_on : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) nSphFn (U ×ˢ U) := (hnSph_cd.of_le h2m_inf).contDiffOn
  have hp_on : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) pSphFn (U ×ˢ U) := hh_on.sub hn_on
  have hfd_fst_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun p : Amb d × Amb d => fderiv ℝ v p.1) (U ×ˢ U) :=
    hfd_v_cd.comp contDiffOn_fst fun _ hp => hp.1
  have hf2_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun p => ⟪fderiv ℝ v p.1 (nSphFn p), pSphFn p⟫_ℝ) (U ×ˢ U) :=
    (hfd_fst_cd.clm_apply hn_on).inner ℝ hp_on
  have hf3_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun p => ⟪fderiv ℝ v p.1 (hfn p), nSphFn p⟫_ℝ) (U ×ˢ U) :=
    (hfd_fst_cd.clm_apply hh_on).inner ℝ hn_on
  refine ⟨hf2_cd.add hf3_cd, fun k hk => ?_⟩
  have haU : a ∈ U := hcbU (Metric.mem_closedBall_self (by positivity))
  have hbU : b ∈ U := hcbU (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hab)
  have hh_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r hfn (a, b)‖ ≤ (4 * t) * t ^ (-(r : ℝ)) := fun r _ => norm_iteratedFDeriv_sub_prod_le ht hab r
  have hnsq_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r (fun p => ‖hfn p‖ ^ 2) (a, b)‖ ≤ (M2m * (4 * t) * (4 * t)) * t ^ (-(r : ℝ)) := fun r hr => by
    rw [show (fun p => ‖hfn p‖ ^ 2) = fun p => ⟪hfn p, hfn p⟫_ℝ from funext fun p => (real_inner_self_eq_norm_sq _).symm]
    exact norm_iteratedFDerivWithin_inner_rescaled isOpen_univ (mem_univ (a, b)) ht (by positivity) (by positivity)
      (hhfn_cd.of_le h2m_inf).contDiffOn (hhfn_cd.of_le h2m_inf).contDiffOn hh_bd hh_bd hr
  have hnSph_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r nSphFn (a, b)‖ ≤ (C_nSph * (t / T) * t) * t ^ (-(r : ℝ)) := fun r hr => by
    have hsm0 := iteratedFDeriv_const_smul_apply' (i := r) (a := (2 * R ^ 2)⁻¹) (x := (a, b))
      (f := fun p : Amb d × Amb d => ‖hfn p‖ ^ 2 • p.1)
      ((((contDiff_norm_sq ℝ).comp hhfn_cd).smul contDiff_fst).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [show nSphFn = fun p => (2 * R ^ 2)⁻¹ • (‖hfn p‖ ^ 2 • p.1) by ext p; simp [nSphFn, div_eq_inv_mul, smul_smul],
      hsm0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    have hsm := norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d))
      isOpen_univ (mem_univ (a, b)) ht (by positivity) (by positivity)
      (((contDiff_norm_sq ℝ).comp hhfn_cd).of_le h2m_inf).contDiffOn (contDiff_fst.of_le h2m_inf).contDiffOn
      hnsq_bd (fun l _ => norm_iteratedFDeriv_fst_prod_le hR ht htR ha l) hr
    have hlsm : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Amb d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by rw [one_mul]; simp [norm_smul]
    have hprod_le : ‖iteratedFDeriv ℝ r (fun p : Amb d × Amb d => ‖hfn p‖ ^ 2 • p.1) (a, b)‖ ≤
        (M2m * (M2m * (4 * t) * (4 * t)) * (12 * R)) * t ^ (-(r : ℝ)) :=
      hsm.trans (mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ M2m * (M2m * (4 * t) * (4 * t)) * (12 * R) by positivity]) (by positivity))
    calc (2 * R ^ 2)⁻¹ * ‖iteratedFDeriv ℝ r (fun p : Amb d × Amb d => ‖hfn p‖ ^ 2 • p.1) (a, b)‖
        ≤ (2 * R ^ 2)⁻¹ * ((M2m * (M2m * (4 * t) * (4 * t)) * (12 * R)) * t ^ (-(r : ℝ))) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (96 * M2m * M2m * R⁻¹ * t ^ 2) * t ^ (-(r : ℝ)) := by field_simp [hR.ne']; ring
      _ ≤ (96 * M2m * M2m * (3 * T⁻¹) * t ^ 2) * t ^ (-(r : ℝ)) := by gcongr
      _ = (C_nSph * (t / T) * t) * t ^ (-(r : ℝ)) := by dsimp only [C_nSph]; rw [div_eq_mul_inv]; ring
  have hpSph_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r pSphFn (a, b)‖ ≤ (C_pSph * t) * t ^ (-(r : ℝ)) := fun r hr => by
    change ‖iteratedFDeriv ℝ r (hfn - nSphFn) (a, b)‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hhfn_cd.contDiffAt.of_le (by exact_mod_cast le_top)) (hnSph_cd.contDiffAt.of_le (by exact_mod_cast le_top))]
    have htT : t / T ≤ 4 := by rw [div_le_iff₀ hT_pos]; exact ht4T
    have h2 : C_nSph * (t / T) * t ≤ 4 * C_nSph * t := by nlinarith [show 0 ≤ C_nSph * t by positivity]
    calc ‖iteratedFDeriv ℝ r hfn (a, b) - iteratedFDeriv ℝ r nSphFn (a, b)‖
        ≤ (4 * t) * t ^ (-(r : ℝ)) + (C_nSph * (t / T) * t) * t ^ (-(r : ℝ)) := by
          linarith [norm_sub_le (iteratedFDeriv ℝ r hfn (a, b)) (iteratedFDeriv ℝ r nSphFn (a, b)), hh_bd r hr, hnSph_bd r hr]
      _ ≤ (4 * t) * t ^ (-(r : ℝ)) + (4 * C_nSph * t) * t ^ (-(r : ℝ)) := by gcongr
      _ = (C_pSph * t) * t ^ (-(r : ℝ)) := by dsimp only [C_pSph]; ring
  have hfd_fst_bd : ∀ r ≤ 2 * m, ‖iteratedFDeriv ℝ r (fun p : Amb d × Amb d => fderiv ℝ v p.1) (a, b)‖ ≤ ((4 ^ (2 * m) : ℝ) * B) * t ^ (-(r : ℝ)) := fun r hr => by
    have h1 := norm_iteratedFDeriv_comp_clm_le_of_open hU_open hfd_v_cd (ContinuousLinearMap.fst ℝ (Amb d) (Amb d))
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact norm_fst_le p) (x := (a, b)) haU (by exact_mod_cast hr)
    rw [one_pow, mul_one] at h1
    change ‖iteratedFDeriv ℝ r (fun p : Amb d × Amb d => fderiv ℝ v p.1) (a, b)‖ ≤ ‖iteratedFDeriv ℝ r (fderiv ℝ v) a‖ at h1
    rw [show ‖iteratedFDeriv ℝ r (fderiv ℝ v) a‖ = ‖iteratedFDeriv ℝ (r + 1) v a‖ by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]] at h1
    have hvb := hv_bd (r + 1) (by omega) a (Metric.mem_closedBall_self (by positivity))
    rw [show (1 : ℝ) - ((r + 1 : ℕ) : ℝ) = -(r : ℝ) by push_cast; ring] at hvb
    exact (h1.trans hvb).trans ((mul_le_mul_of_nonneg_left (hTinv r hr) hB).trans_eq (by ring))
  have hf2_bd := (norm_iteratedFDerivWithin_inner_rescaled hU2_open ⟨haU, hbU⟩ ht (by positivity) (by positivity)
    (hfd_fst_cd.clm_apply hn_on) hp_on (fun r hr => norm_iteratedFDerivWithin_clm_apply_rescaled hU2_open ⟨haU, hbU⟩ ht
      (by positivity) (by positivity) hfd_fst_cd hn_on hfd_fst_bd hnSph_bd hr) hpSph_bd hk).trans_eq (by ring :
      M2m * (M2m * ((4 ^ (2 * m) : ℝ) * B) * (C_nSph * (t / T) * t)) * (C_pSph * t) * t ^ (-(k : ℝ)) =
      (M2m * (M2m * (4 ^ (2 * m) : ℝ) * C_nSph) * C_pSph) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)))
  have hf3_bd : ‖iteratedFDeriv ℝ k (fun p => ⟪fderiv ℝ v p.1 (hfn p), nSphFn p⟫_ℝ) (a, b)‖ ≤
      (M2m * (M2m * (4 ^ (2 * m) : ℝ) * C_nSph) * C_pSph) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) := by
    have h1 := norm_iteratedFDerivWithin_inner_rescaled hU2_open ⟨haU, hbU⟩ ht (by positivity) (by positivity)
      (hfd_fst_cd.clm_apply hh_on) hn_on (fun r hr => norm_iteratedFDerivWithin_clm_apply_rescaled hU2_open ⟨haU, hbU⟩ ht
        (by positivity) (by positivity) hfd_fst_cd hh_on hfd_fst_bd hh_bd hr) hnSph_bd hk
    have h4le : (4 : ℝ) ≤ C_pSph := by dsimp only [C_pSph]; linarith [show 0 ≤ 4 * C_nSph by positivity]
    exact h1.trans (by
      rw [show M2m * (M2m * ((4 ^ (2 * m) : ℝ) * B) * (4 * t)) * (C_nSph * (t / T) * t) * t ^ (-(k : ℝ)) =
        (M2m * (M2m * (4 ^ (2 * m) : ℝ) * C_nSph) * 4) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) by ring]; gcongr)
  change ‖iteratedFDeriv ℝ k ((fun p => ⟪fderiv ℝ v p.1 (nSphFn p), pSphFn p⟫_ℝ) +
    fun p => ⟪fderiv ℝ v p.1 (hfn p), nSphFn p⟫_ℝ) (a, b)‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf2_cd.contDiffAt (hU2_open.mem_nhds ⟨haU, hbU⟩)).of_le (by exact_mod_cast hk))
    ((hf3_cd.contDiffAt (hU2_open.mem_nhds ⟨haU, hbU⟩)).of_le (by exact_mod_cast hk))]
  have htri := norm_add_le (iteratedFDeriv ℝ k (fun p => ⟪fderiv ℝ v p.1 (nSphFn p), pSphFn p⟫_ℝ) (a, b))
    (iteratedFDeriv ℝ k (fun p => ⟪fderiv ℝ v p.1 (hfn p), nSphFn p⟫_ℝ) (a, b))
  linarith

theorem tanLinErrKernel_mixed_deriv_bounds_on {d : ℕ} (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R T t B : ℝ} {U : Set (Amb d)} {v : Amb d → Amb d} {a b : Amb d},
        0 < R → 1 ≤ T → T ≤ 3 * R → 0 < t → t ≤ 4 * T → 0 ≤ B →
        IsOpen U → Convex ℝ U → Metric.closedBall a (4 * t) ⊆ U →
        ‖a‖ ≤ 2 * R → ‖a - b‖ ≤ 4 * t →
        ContDiffOn ℝ ((2 * m + 2 : ℕ) : ℕ∞) v U →
        (∀ r ≤ 2 * m + 2, ∀ y ∈ Metric.closedBall a (4 * t),
          ‖iteratedFDeriv ℝ r v y‖ ≤ B * T ^ (1 - (r : ℝ))) →
        ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun p : Amb d × Amb d => tanLinErrKernel R v p.1 p.2) (U ×ˢ U) ∧
        (∀ a' ∈ U, ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun b' => tanLinErrKernel R v a' b') U) ∧
        (∀ b' ∈ U, ∀ j ≤ m,
          ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => tanLinErrKernel R v a' y) b') U) ∧
        (∀ i ≤ m, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun b' => tanLinErrKernel R v a' b') b) a‖ ≤
            C * B * (t / T) * t ^ (2 - (i : ℝ) - (j : ℝ))) := by
  set M2m : ℝ := (2 ^ (2 * m) : ℝ)
  set C_nSph : ℝ := 288 * M2m * M2m
  set C1 : ℝ := M2m ^ 3 * (4 ^ (2 * m) : ℝ) * 64
  set C23 : ℝ := 2 * M2m * (M2m * (4 ^ (2 * m) : ℝ) * C_nSph) * (4 + 4 * C_nSph)
  set C : ℝ := C1 + C23
  refine ⟨C, by positivity, fun {R T t B U v a b} hR hT1 hT3R ht ht4T hB hU_open hU_conv hcbU ha hab hv_cd hv_bd => ?_⟩
  obtain ⟨hf1_cd, hf1_bd⟩ := tanLinErrKernel_f1_bounds m hT1 ht ht4T hB hU_open hU_conv hcbU hab hv_cd hv_bd
  obtain ⟨hf23_cd, hf23_bd⟩ := tanLinErrKernel_f23_bounds m hR hT1 hT3R ht ht4T hB hU_open hcbU ha hab hv_cd hv_bd
  have hker_eq : (fun p : Amb d × Amb d => tanLinErrKernel R v p.1 p.2) = tanLinErrF1 v + tanLinErrF23 R v :=
    funext fun p => by dsimp only [tanLinErrKernel, tanLinErrF1, tanLinErrF23, Pi.add_apply]; exact add_assoc _ _ _
  have hker_cd : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (fun p : Amb d × Amb d => tanLinErrKernel R v p.1 p.2) (U ×ˢ U) := by
    rw [hker_eq]; exact hf1_cd.add hf23_cd
  have haU : a ∈ U := hcbU (Metric.mem_closedBall_self (by positivity))
  have hbU : b ∈ U := hcbU (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hab)
  refine ⟨hker_cd,
    fun a' ha' => (norm_iteratedFDeriv_mixed_le_joint hU_open hU_open hker_cd ha' hbU (i := 0) (j := 0) (Nat.zero_le m) (Nat.zero_le m)).1,
    fun b' hb' j hj => (norm_iteratedFDeriv_mixed_le_joint hU_open hU_open hker_cd haU hb' (i := 0) (j := j) (Nat.zero_le m) hj).2.1,
    fun i hi j hj => ?_⟩
  refine (norm_iteratedFDeriv_mixed_le_joint hU_open hU_open hker_cd haU hbU hi hj).2.2.trans ?_
  set k : ℕ := i + j; have hk : k ≤ 2 * m := by omega
  have hf1_at : ContDiffAt ℝ k (tanLinErrF1 v) (a, b) :=
    (hf1_cd.contDiffAt ((hU_open.prod hU_open).mem_nhds ⟨haU, hbU⟩)).of_le (by exact_mod_cast hk)
  have hf23_at : ContDiffAt ℝ k (tanLinErrF23 R v) (a, b) :=
    (hf23_cd.contDiffAt ((hU_open.prod hU_open).mem_nhds ⟨haU, hbU⟩)).of_le (by exact_mod_cast hk)
  rw [hker_eq, iteratedFDeriv_add_apply hf1_at hf23_at,
    show C * B * (t / T) * t ^ (2 - (i : ℝ) - (j : ℝ)) = (C1 + C23) * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) by
      have h1 : t ^ (2 - (i : ℝ) - (j : ℝ)) = t ^ (2 : ℝ) * t ^ (-(k : ℝ)) := by rw [← Real.rpow_add ht]; congr 1; dsimp only [k]; push_cast; ring
      rw [h1, Real.rpow_two]; dsimp only [C]; ring]
  have htri : ‖iteratedFDeriv ℝ k (tanLinErrF1 v) (a, b) + iteratedFDeriv ℝ k (tanLinErrF23 R v) (a, b)‖ ≤
      ‖iteratedFDeriv ℝ k (tanLinErrF1 v) (a, b)‖ + ‖iteratedFDeriv ℝ k (tanLinErrF23 R v) (a, b)‖ := norm_add_le _ _
  have h1 : ‖iteratedFDeriv ℝ k (tanLinErrF1 v) (a, b)‖ ≤ C1 * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) := hf1_bd k hk
  have h2 : ‖iteratedFDeriv ℝ k (tanLinErrF23 R v) (a, b)‖ ≤ C23 * B * (t / T) * t ^ 2 * t ^ (-(k : ℝ)) := hf23_bd k hk
  exact htri.trans ((add_le_add h1 h2).trans_eq (by ring))

theorem tanLinErrKernel_mixed_deriv_bounds {d : ℕ} (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R T t B : ℝ} {v : Amb d → Amb d} {a b : Amb d},
        0 < R → 1 ≤ T → T ≤ 3 * R → 0 < t → t ≤ 4 * T → 0 ≤ B →
        ‖a‖ ≤ 2 * R → ‖a - b‖ ≤ 4 * t →
        ContDiff ℝ ((2 * m + 2 : ℕ) : ℕ∞) v →
        (∀ r ≤ 2 * m + 2, ∀ y : Amb d, ‖iteratedFDeriv ℝ r v y‖ ≤ B * T ^ (1 - (r : ℝ))) →
        ContDiff ℝ ((2 * m : ℕ) : ℕ∞) (fun p : Amb d × Amb d => tanLinErrKernel R v p.1 p.2) ∧
        (∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => tanLinErrKernel R v a' b')) ∧
        (∀ b' : Amb d, ∀ j ≤ m,
          ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => tanLinErrKernel R v a' y) b')) ∧
        (∀ i ≤ m, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun b' => tanLinErrKernel R v a' b') b) a‖ ≤
            C * B * (t / T) * t ^ (2 - (i : ℝ) - (j : ℝ))) := by
  obtain ⟨C, hC, hloc⟩ := tanLinErrKernel_mixed_deriv_bounds_on (d := d) m
  refine ⟨C, hC, fun {R T t B v a b} hR hT1 hT3R ht ht4T hB ha hab hv_cd hv_bd => ?_⟩
  have h := hloc hR hT1 hT3R ht ht4T hB isOpen_univ convex_univ (Set.subset_univ _) ha hab hv_cd.contDiffOn (fun r hr y _ => hv_bd r hr y)
  have h1 := h.1; rw [Set.univ_prod_univ] at h1
  exact ⟨contDiffOn_univ.mp h1, fun a' => contDiffOn_univ.mp (h.2.1 a' (mem_univ a')),
    fun b' j hj => contDiffOn_univ.mp (h.2.2.1 b' (mem_univ b') j hj), h.2.2.2⟩

/-! ## Section 2a: Equal-Area Deformation Vector Field eaDeformVec -/

noncomputable def eaDeformVec (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R : ℝ)
    (M : Amb d →L[ℝ] Amb d) (x : Amb d) : Amb d :=
  let u := eaChartInv d z U R x
  let M_ed : Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap (M (U u))
  fderiv ℝ (eaChart d z U R) u M_ed

lemma eaChartInv_norm_lt_of_adj_lt {d : ℕ} (hd : 2 ≤ d) (z : Amb d)
    (U : Ed d →ₗᵢ[ℝ] Amb d) {R : ℝ} (hR : 0 < R) {x : Amb d}
    (hw_lt : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap x‖ < c_ea' d * R) :
    ‖eaChartInv d z U R x‖ < c_ea d * R := by
  have h := delta_ea_spec d hd
  set w : Ed d := ContinuousLinearMap.adjoint U.toContinuousLinearMap x
  by_cases hw0 : w = 0
  · rw [show eaChartInv d z U R x = 0 by simp [eaChartInv, show ContinuousLinearMap.adjoint U.toContinuousLinearMap x = 0 from hw0], norm_zero]
    exact mul_pos (c_ea_pos d hd) hR
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hc_pos : 0 < c_ea d * R := mul_pos (c_ea_pos d hd) hR
    let f : ℝ → ℝ := fun t => t * β_ea d (t ^ 2 / R ^ 2)
    have hmaps : Set.MapsTo (fun t : ℝ => t ^ 2 / R ^ 2) (Set.Icc 0 (c_ea d * R)) (Set.Ioo (-δ_ea d) (δ_ea d)) := fun t ht => by
      have hc2 : (c_ea d) ^ 2 = δ_ea d / 4 := by simp only [c_ea, div_pow, Real.sq_sqrt h.δ_pos.le]; ring
      have hdiv : t ^ 2 / R ^ 2 ≤ δ_ea d / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR)]
        calc t ^ 2 ≤ (c_ea d * R) ^ 2 := by nlinarith [ht.1, ht.2]
          _ = δ_ea d / 4 * R ^ 2 := by rw [mul_pow, hc2]
      exact ⟨by linarith [h.δ_pos, show 0 ≤ t ^ 2 / R ^ 2 by positivity], by linarith [h.δ_pos]⟩
    have hf_cont : ContinuousOn f (Set.Icc 0 (c_ea d * R)) :=
      continuousOn_id.mul ((beta_ea_contDiffOn d hd).continuousOn.comp ((continuousOn_id.pow 2).div_const (R ^ 2)) hmaps)
    have hfR : c_ea' d * R ≤ f (c_ea d * R) := by
      have hβ := h.β_ge ((c_ea d * R) ^ 2 / R ^ 2) (hmaps ⟨hc_pos.le, le_rfl⟩)
      dsimp only [f]; unfold c_ea'; nlinarith
    obtain ⟨t, ht_Icc, hft⟩ := intermediate_value_Icc hc_pos.le hf_cont
      (show ‖w‖ ∈ Set.Icc (f 0) (f (c_ea d * R)) from ⟨by simp [f], by linarith⟩)
    have ht_lt : t < c_ea d * R := lt_of_le_of_ne ht_Icc.2 fun heq => by subst heq; linarith
    set u : Ed d := (t / ‖w‖) • w
    have hu_norm : ‖u‖ = t := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht_Icc.1 hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
    have hadj_y : ContinuousLinearMap.adjoint (U0 d).toContinuousLinearMap (eaChart d (z0 d) (U0 d) R u) = w := by
      dsimp only [eaChart]
      rw [map_add, map_smul, map_smul, adjoint_U_apply_z _ _ (U0_orth_z0 d), smul_zero, zero_add, adjoint_U_apply_U, hu_norm]
      dsimp only [u]
      rw [smul_smul, show β_ea d (t ^ 2 / R ^ 2) * (t / ‖w‖) = f t / ‖w‖ by dsimp only [f]; ring, hft, div_self hw_pos.ne', one_smul]
    rw [show eaChartInv d z U R x = eaChartInv d (z0 d) (U0 d) R (eaChart d (z0 d) (U0 d) R u) by dsimp only [eaChartInv]; rw [hadj_y],
      eaChartInv_eaChart d hd _ (U0_orth_z0 d) hR (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm]; exact ht_Icc.2), hu_norm]
    exact ht_lt

lemma eaChartInv_norm_lt_of_close {d : ℕ} (hd : 2 ≤ d) {z : Amb d}
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R : ℝ} (hR : 0 < R)
    {x : Amb d} (hx : ‖x - R • z‖ < c_ea' d * R) : ‖eaChartInv d z U R x‖ < c_ea d * R := by
  refine eaChartInv_norm_lt_of_adj_lt hd z U hR ?_
  rw [show ContinuousLinearMap.adjoint U.toContinuousLinearMap x = ContinuousLinearMap.adjoint U.toContinuousLinearMap (x - R • z) by
    rw [map_sub, map_smul, adjoint_U_apply_z z U hUz, smul_zero, sub_zero]]
  have hadj : ‖ContinuousLinearMap.adjoint U.toContinuousLinearMap‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact U.norm_toContinuousLinearMap_le
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hadj (norm_nonneg _))).trans_lt (by simpa using hx)

lemma eaChart_scale {d : ℕ} (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) {R : ℝ} (hR : 0 < R) (u : Ed d) :
    eaChart d z U R u = R • eaChart d z U 1 (R⁻¹ • u) := by
  have hnorm : ‖R⁻¹ • u‖ ^ 2 / 1 ^ 2 = ‖u‖ ^ 2 / R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow, inv_pow, one_pow, div_one, div_eq_inv_mul]
  dsimp only [eaChart]; rw [hnorm, one_mul, map_smul, smul_add, smul_smul, smul_smul, smul_smul]; congr 2; field_simp [hR.ne']

lemma eaChartInv_scale {d : ℕ} (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) {R : ℝ} (hR : 0 < R) (x : Amb d) :
    eaChartInv d z U R x = R • eaChartInv d z U 1 (R⁻¹ • x) := by
  dsimp only [eaChartInv]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), mul_pow, inv_pow, one_pow, div_one, div_eq_inv_mul, smul_smul, smul_smul]
  congr 1; field_simp [hR.ne']

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps
