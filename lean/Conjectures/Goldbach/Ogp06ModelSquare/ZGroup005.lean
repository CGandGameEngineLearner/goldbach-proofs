import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup004

-- Region
noncomputable section
/-!
SPDX-License-Identifier: Apache-2.0
The cusp volume bound uses the integral for the half-strip from the Goldbach-Proofs
contributors' QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel.
-/

namespace DM
open Grid Finset DRMeasure DeltaRankin MeasureTheory
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical ENNReal NNReal
lemma cusp_vol {a : ℝ} (ha : 0 < a) :
    (volume : Measure UpperHalfPlane) ({z : ℍ | a < z.im} ∩ ModularGroup.fdo) ≤ ENNReal.ofReal (1/a) := by
  let X := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let Y := Set.Ioi a
  let T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (X ×ˢ Y)
  have hContain : (UpperHalfPlane.coe '' ({z : ℍ | a < z.im} ∩ ModularGroup.fdo)) ⊆ T := by
    rintro ζ ⟨z, hz, rfl⟩
    change ((z : ℂ).re, (z : ℂ).im) ∈ X ×ˢ Y
    exact ⟨by simpa [X, neg_div] using abs_le.mp hz.2.2.le, hz.1⟩
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine (lintegral_mono_set hContain).trans ?_
  have hTrans :
      (∫⁻ z : ℂ in T, ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)) =
      ∫⁻ p : ℝ × ℝ in X ×ˢ Y, upperHalfPlaneDensity p.2 := by
    exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      (Complex.measurableEquivRealProd.measurableEmbedding) (fun p => upperHalfPlaneDensity p.2) _
  rw [hTrans, Measure.volume_eq_prod]
  have hMeas : Measurable (fun p : ℝ × ℝ => upperHalfPlaneDensity p.2) := by
    unfold upperHalfPlaneDensity
    fun_prop
  rw [setLIntegral_prod _ hMeas.aemeasurable]
  change (∫⁻ _ : ℝ in X, ∫⁻ y : ℝ in Set.Ioi a, upperHalfPlaneDensity y) ≤ ENNReal.ofReal (1/a)
  rw [upper_half_plane_density_integral ha, setLIntegral_const]
  unfold X
  rw [Real.volume_Icc]
  norm_num

def rect (A B : ℝ) : Finset Ix :=
  Icc (1:ℤ) ⌊A⌋ ×ˢ Icc (-⌊B⌋:ℤ) ⌊B⌋

lemma rect_card {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ≤ 2*B) :
    ((rect A B).card : ℝ) ≤ 4*A*B := by
  have ha := Int.floor_nonneg.mpr hA
  have hb := Int.floor_nonneg.mpr hB
  suffices e : ((rect A B).card : ℝ) = (⌊A⌋:ℝ)*(2*⌊B⌋+1) by
    rw [e]
    by_cases t : ⌊A⌋ = 0
    · rw [t, Int.cast_zero, zero_mul]; positivity
    have hi : (1:ℝ) ≤ ⌊A⌋ := by exact_mod_cast (show 1 ≤ ⌊A⌋ by omega)
    have h₁ := Int.floor_le A
    have h₂ := Int.floor_le B
    have h₃ : 2*(⌊B⌋:ℝ)+1 ≤ 4*B := by linarith
    rw [show 4*A*B = A*(4*B) by ring]
    exact mul_le_mul h₁ h₃ (by have h0 : (0:ℝ) ≤ ⌊B⌋ := (by exact_mod_cast hb); linarith) hA
  have e : ((rect A B).card : ℤ) = ⌊A⌋ * (2*⌊B⌋+1) := by
    simp only [rect,card_product,Int.card_Icc,Nat.cast_mul]
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    ring
  exact_mod_cast e


def region (R : ℝ) (z : ℍ) :=
  insert (0,1) (rect ((2 / Real.sqrt z.im)*R) ((4*Real.sqrt z.im)*R))

variable {P : View} {n : ℕ} {z : ℍ} {T C R : ℝ}

lemma region_size (hr : 1 ≤ R) (hz : z ∈ ModularGroup.fdo) :
    ((region R z).card:ℝ) ≤ 33*R^2 := by
  have hy := min_height hz
  have he := Real.sq_sqrt z.im_pos.le
  have h0 := Real.sqrt_pos.mpr z.im_pos
  have h : 2 / Real.sqrt z.im ≤ 2 * (4 * Real.sqrt z.im) := by
    rw [div_le_iff₀ h0]
    nlinarith
  unfold region
  refine (show ((insert (0,1) (rect ((2/Real.sqrt z.im)*R) ((4*Real.sqrt z.im)*R))).card:ℝ)
    ≤ ((rect ((2/Real.sqrt z.im)*R) ((4*Real.sqrt z.im)*R)).card:ℝ) + 1 by
      exact_mod_cast card_insert_le _ _).trans ?_
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ R by linarith)
  rw [mul_assoc] at hm
  refine (add_le_add_left (rect_card (by positivity) (by positivity) hm) _).trans ?_
  rw [show 4 * (2 / Real.sqrt z.im * R) * (4 * Real.sqrt z.im * R) = 32 * R^2 by field_simp; norm_num]
  nlinarith

lemma row_subset (hr : 0 < R) (hz : z ∈ ModularGroup.fdo) (ht : 2 ≤ T)
    (r : CosetIdx) (hn : seed n P T R (r.out⁻¹ • z) ≠ 0) : row r ∈ region R z := by
  have h : radial T (arrow z (point R (row r))) ≠ 0 := by
    intro he
    have hab := (angle_arrow hr (matrix r) z).2
    change ‖arrow z (point R (row r))‖^2 = cut R / (matrix r • z).im at hab
    rw [act] at hab
    rw [radial,hab] at he
    exact hn (by rw [seed,he,mul_zero,zero_smul])
  obtain ⟨h1,h2⟩ := arrow_box hz ((radial_ne ht h).2.trans (by norm_num))
  simp only [point,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h1 h2
  rcases rpos r with e | e
  · refine mem_insert_of_mem ?_
    rw [rect,mem_product,mem_Icc,mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.le_floor,Int.cast_neg]
    exact ⟨⟨e,(le_abs_self _).trans h1⟩,(neg_le_abs _).trans h2,(le_abs_self _).trans h2⟩
  · exact mem_insert.mpr (.inl (Prod.ext e.1 e.2))

end DM
end

-- Unfold
noncomputable section
namespace DM
open Grid Finset DRMeasure DeltaRankin MeasureTheory Filter
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane Classical ENNReal

lemma fdo_vol : volume ModularGroup.fdo ≤ 2 :=
  (measure_mono ModularGroup.fdo_subset_fd).trans volume_modular_fundamental_domain_le_two

lemma fdo_fin : volume ModularGroup.fdo < ⊤ := fdo_vol.trans_lt (by norm_num)

lemma row_inj : Function.Injective row :=
  fun _ _ e => (gamma0_cusp_row_bijective 1 1).1 (Subtype.ext e)

variable {P : View} {z : ℍ} {n : ℕ} {C R T : ℝ} (h : Frame n C P)
include h

lemma Frame.positive : 0 < C := zero_lt_one.trans_le (h.pat UpperHalfPlane.I).one

lemma Frame.sweep_le (z : ℍ) : ‖sweep n P z‖ ≤ n * C := by
  unfold sweep
  exact (norm_sum_le ..).trans ((sum_le_sum (fun i _ => (h.pat _).bd 1 (norm_one.le))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul]))

lemma Frame.seed_le (ht : 2 ≤ T) (hr : 0 < R) (z : ℍ) :
    ‖seed n P T R z‖ ≤ cut R * (n*C) := by
  have a := cut_pos hr
  rw [seed,norm_smul,Real.norm_of_nonneg (mul_nonneg a.le (tent_pos _ _))]
  exact mul_le_mul (mul_le_of_le_one_right a.le (tent_bd (by linarith) _))
    (h.sweep_le z) (norm_nonneg _) a.le

lemma Frame.sum_le (ht : 2 ≤ T) (hr : 1 ≤ R) (hz : z ∈ ModularGroup.fdo) :
    Summable (fun r : CosetIdx => ‖seed n P T R (r.out⁻¹ • z)‖) ∧
    (∑' r : CosetIdx, ‖seed n P T R (r.out⁻¹ • z)‖) ≤ 33 * (n*C) := by
  have hf := (region R z).finite_toSet.preimage row_inj.injOn
  let A := hf.toFinset
  have ha (r : CosetIdx) : r ∈ A ↔ row r ∈ region R z := hf.mem_toFinset
  have hR := zero_lt_one.trans_le hr
  have a (r : CosetIdx) (hn : r ∉ A) : ‖seed n P T R (r.out⁻¹ • z)‖ = 0 :=
    norm_eq_zero.mpr (not_not.mp fun h => hn ((ha _).mpr (row_subset hR hz ht r h)))
  refine ⟨summable_of_ne_finset_zero a,?_⟩
  rw [tsum_eq_sum a]
  have hc : A.card ≤ (region R z).card :=
    card_le_card_of_injOn row (fun r hr => (ha r).mp hr) row_inj.injOn
  have hp := h.positive
  have he := (Nat.cast_le (α := ℝ)).mpr hc
  refine (Finset.sum_le_sum fun r _ => h.seed_le ht hR _).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (he.trans (region_size hr hz))
    (mul_nonneg (cut_pos hR).le (by positivity : 0 ≤ (n:ℝ) * C))).trans_eq ?_
  unfold cut
  field_simp

lemma Frame.fold_le (ht : 2 ≤ T) (hr : 1 ≤ R) (hz : z ∈ ModularGroup.fdo) :
    ‖folded (seed n P T R) z‖ ≤ 33 * (n*C) :=
  (norm_tsum_le_tsum_norm (h.sum_le ht hr hz).1).trans (h.sum_le ht hr hz).2

lemma Frame.fold_int (ht : 2 ≤ T) (hr : 1 ≤ R) :
    IntegrableOn (folded (seed n P T R)) ModularGroup.fdo := by
  have hm : Measurable (folded (seed n P T R)) :=
    Measurable.tsum fun r => (h.seed_cont T R).measurable.comp (measurable_const_smul r.out⁻¹)
  refine (integrableOn_const (C := 33 * (n*C)) fdo_fin.ne).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz using h.fold_le ht hr hz

lemma Frame.unfold (ht : 2 ≤ T) (hr : 1 ≤ R) :
    IntegrableOn (seed n P T R) unitHorocycleStrip ∧
      (∫ z in ModularGroup.fdo, folded (seed n P T R) z) =
        ∫ z in unitHorocycleStrip, seed n P T R z := by
  refine unfold_cosets (h.seed_cont _ _).stronglyMeasurable (h.seed_period T R) ?_
  refine lt_of_le_of_lt (b := ∫⁻ _ in ModularGroup.fdo, ENNReal.ofReal (33 * (n*C)))
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (h.sum_le ht hr hz).1]
    exact ENNReal.ofReal_le_ofReal (h.sum_le ht hr hz).2
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fdo_fin

end DM
end
