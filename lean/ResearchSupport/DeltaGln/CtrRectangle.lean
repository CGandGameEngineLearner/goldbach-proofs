import ResearchSupport.DeltaGln.CtrCutoff

/-!
Contours for a sharp Dirichlet sum.
The rectangle argument adapts the Cauchy identity from constantterm/gln
ForMathlib/NumberTheory/Perron/Shift.lean (9924a353, Apache 2.0).
The left-edge estimate is applied to the difference before taking norms.
-/
set_option autoImplicit false
set_option linter.style.longLine false
namespace GoldbachGL.Perron
open Complex MeasureTheory Set intervalIntegral
noncomputable section

lemma inv_add_abs_cont : Continuous fun t : ℝ => (1 + |t|)⁻¹ := by
  have hc : Continuous (fun t : ℝ => 1 + |t|) := continuous_const.add continuous_id.abs
  have hn : ∀ t : ℝ, 1 + |t| ≠ 0 := fun t => by positivity
  exact hc.inv₀ hn

lemma integral_inv_add_abs {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (-T)..T, (1 + |t|)⁻¹) = 2 * Real.log (1 + T) := by
  have hh : (∫ t in (0 : ℝ)..T, (1 + |t|)⁻¹) = Real.log (1 + T) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => (1 + t)⁻¹) (fun t ht => by
      rw [uIcc_of_le hT] at ht
      rw [abs_of_nonneg ht.1])]
    rw [integral_comp_add_left (fun t : ℝ => t⁻¹), add_zero,
      integral_inv_of_pos one_pos (by positivity), div_one]
  have he := integral_comp_neg (a := 0) (b := T) (fun t : ℝ => (1 + |t|)⁻¹)
  simp only [abs_neg, neg_zero, hh] at he
  rw [← integral_add_adjacent_intervals (inv_add_abs_cont.intervalIntegrable (-T) 0)
      (inv_add_abs_cont.intervalIntegrable 0 T), hh, ← he, two_mul]

lemma norm_product {x u t B : ℝ} (hx : 0 < x) (hu : 1 / 2 ≤ u) {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖cutoff x (u + t * I) * z‖ ≤ 3 * B * (x + 1) ^ u * (1 + |t|)⁻¹ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hz
  have ht := norm_cutoff hx (s := u + t * I) (by simpa using hu)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero,
    add_im, mul_im, mul_one, zero_add] at ht
  rw [norm_mul]
  exact (mul_le_mul ht hz (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma rect_mem {a σ T t u : ℝ} (hu : u ∈ Icc a σ) (ht : t ∈ Icc (-T) T) :
    (u + t * I : ℂ) ∈ Icc a σ ×ℂ Icc (-T) T := by
  simpa [mem_reProdIm] using And.intro hu ht

lemma right_interval_le {G : ℂ → ℂ} {a σ T B x : ℝ} (ha : 1 / 2 ≤ a)
    (haσ : a ≤ σ) (hσ : σ ≤ 2) (hT : 1 ≤ T) (hx : 0 < x)
    (hG : DifferentiableOn ℂ G (Icc a σ ×ℂ Icc (-T) T))
    (hB : ∀ s ∈ Icc a σ ×ℂ Icc (-T) T, ‖G s‖ ≤ B) :
    ‖∫ t in (-T)..T, cutoff x (σ + t * I) * G (σ + t * I)‖ ≤
      6 * B * (x + 1) ^ a * Real.log (1 + T) + 12 * B * (x + 1) ^ σ / T := by
  have hTT : -T ≤ T := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (a : ℂ) (by simp [mem_reProdIm, haσ]; linarith))
  let f : ℂ → ℂ := fun s => cutoff x s * G s
  have key := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨σ, T⟩ (by
    simp only [uIcc_of_le haσ, uIcc_of_le hTT]
    exact (cutoff_diffOn hx (fun s hs => by linarith [hs.1.1])).mul hG)
  simp only at key
  have hh : ∀ t : ℝ, |t| = T → ‖∫ u in a..σ, f (u + t * I)‖ ≤ 6 * B * (x + 1) ^ σ / T := by
    intro t ht
    have := norm_integral_le_of_norm_le_const (a := a) (b := σ) (C := 3 * B * (x + 1) ^ σ / T)
      (f := fun u : ℝ => f (u + t * I)) (fun u hu => by
        rw [uIoc_of_le haσ] at hu
        refine (norm_product hx (ha.trans hu.1.le) (hB _ (rect_mem ⟨hu.1.le, hu.2⟩ (abs_le.1 ht.le)))).trans ?_
        rw [div_eq_mul_inv, ht]
        have hx1 : 1 ≤ x + 1 := by linarith
        have hT0 : 0 < T := by linarith
        have ht1 : T ≤ 1 + T := by linarith
        gcongr
        exact hu.2)
    refine this.trans ?_
    have : |σ - a| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc
      _ ≤ 3 * B * (x + 1) ^ σ / T * 2 := by gcongr
      _ = _ := by ring
  have hl : ‖∫ t in (-T)..T, f (a + t * I)‖ ≤ 6 * B * (x + 1) ^ a * Real.log (1 + T) := by
    have hi : Continuous fun t : ℝ => 3 * B * (x + 1) ^ a * (1 + |t|)⁻¹ :=
      continuous_const.mul inv_add_abs_cont
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun t : ℝ => 3 * B * (x + 1) ^ a * (1 + |t|)⁻¹) hTT
      (.of_forall fun t ht => norm_product hx ha (hB _ (rect_mem ⟨le_rfl, haσ⟩ ⟨ht.1.le, ht.2⟩)))
      (hi.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_add_abs (by linarith)]
    exact le_of_eq (by ring)
  have h1 := hh (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  have h2 := hh T (abs_of_nonneg (by linarith))
  have e : I • ∫ t in (-T)..T, f (σ + t * I) = I • (∫ t in (-T)..T, f (a + t * I)) +
      (∫ u in a..σ, f (u + T * I)) - ∫ u in a..σ, f (u + (-T : ℝ) * I) := by
    linear_combination key
  have e' := congrArg norm e
  rw [norm_smul, norm_I, one_mul] at e'
  change ‖∫ t in (-T)..T, f (σ + t * I)‖ ≤ _
  rw [e']
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_I, one_mul]
  calc
    _ ≤ 6 * B * (x + 1) ^ a * Real.log (1 + T) +
        6 * B * (x + 1) ^ σ / T + 6 * B * (x + 1) ^ σ / T := by gcongr
    _ = _ := by ring

end
end GoldbachGL.Perron
