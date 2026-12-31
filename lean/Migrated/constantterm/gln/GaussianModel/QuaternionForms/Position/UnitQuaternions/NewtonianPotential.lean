-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Position.UnitQuaternions.MultipoleExpansion
import GaussianModel.QuaternionForms.Position.UnitQuaternions.ClosedSubgroups

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Spin
open GaussianFoundations.Lie.S3 (I J)
open scoped ENNReal
variable {H : Subgroup S3} [IsClosed (H : Set S3)] {a b : ℍ} {r : ℝ}

theorem newton_bot (a b : ℍ) : newton ⊥ a b = (‖a - b‖ₑ ^ 2)⁻¹ := by simp [newton]

theorem newton_finite [Fintype H] (a b : ℍ) : newton H a b = (Fintype.card H : ℝ≥0∞)⁻¹ * ∑ h : H, (‖a - b * h.1.1‖ₑ ^ 2)⁻¹ := by
  simp [newton, haarOn_finite]

theorem newton_top (a b : ℍ) : newton ⊤ a b = min (‖a‖ₑ ^ 2)⁻¹ (‖b‖ₑ ^ 2)⁻¹ := by
  wlog l : ‖b‖ ≤ ‖a‖ generalizing a b; · rw [newton_comm, min_comm, this _ _ (le_of_not_ge l)]
  obtain rfl | n := eq_or_ne a 0; · simp
  obtain ⟨c, rfl⟩ : ∃ c, b = a * c := ⟨a⁻¹ * b, by simp [n]⟩
  obtain ⟨q, e⟩ := exists_polar c
  have := newton_one_eq (H := ⊤) (q := q) (F := fun _ => .ofReal 1) continuous_const
    (fun r l => newton_of_hasSum l (by simpa +contextual [spinCoeff_top] using hasSum_ite_eq 0 (1 : ℝ))) (norm_nonneg c) (by simpa [n] using l)
  rw [min_eq_left (by rw [enorm_sq, enorm_sq]; gcongr)]
  rw [← e] at this; simpa [this] using newton_mul_left ⊤ 1 c a n

theorem newton_top_one (l : |r| ≤ 1) (q : S3) : newton ⊤ 1 (r • q.1) = 1 := by
  rw [newton_top, enorm_sq (r • _)]; simpa [norm_smul]

theorem Spin.newton_circle_real {s t : ℝ} (z : 0 ≤ t) (l : t ≤ s) : newton circle (s • 1) (t • 1) = (.ofReal (s ^ 2 - t ^ 2))⁻¹ := by
  obtain rfl | p := (z.trans l).eq_or_lt; · simp [l.antisymm z]
  obtain ⟨r, rfl⟩ : ∃ r, t = s * r := ⟨t / s, by field_simp⟩
  have : newton circle 1 (r • 1) = _ := newton_one_eq (q := 1) (F := fun r => (.ofReal (1 - r ^ 2))⁻¹) (ENNReal.continuous_ofReal.comp (by fun_prop)).inv
    (fun r l => (newton_circle_one l).trans (ENNReal.ofReal_inv_of_pos (by simpa))) (by simpa [p] using z) (by simpa [p] using l)
  rw [mul_smul, newton_smul _ _ _ p.ne', this, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.mul_inv (by simp) (by simp),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

theorem newton_circle (a b : ℍ) : newton circle a b = ‖hopf a - hopf b‖ₑ⁻¹ := by
  obtain ⟨ρ, θ, z, -, e, x, y⟩ := exists_angle (star a * b).re (star a * b).imI
  have d : ‖hopf a - hopf b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 - 4 * ρ ^ 2 := by simp only [e, norm_sq]; simp [hopf]; ring
  have l : ‖hopf a - hopf b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by simpa using norm_sub_le (hopf a) (hopf b)
  have p := norm_nonneg (hopf a - hopf b)
  rw [← ofReal_norm]
  generalize ‖hopf a - hopf b‖ = D at *
  obtain ⟨s, t, t0, st, hs, ht⟩ : ∃ s t : ℝ, 0 ≤ t ∧ t ≤ s ∧ s ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2 + D) / 2 ∧ t ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2 - D) / 2 :=
    ⟨√_, √_, Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain rfl : ρ = s * t := (sq_eq_sq₀ z (mul_nonneg (t0.trans st) t0)).1 (by rw [mul_pow, hs, ht]; linarith)
  rw [show D = s ^ 2 - t ^ 2 by linarith, ← newton_circle_real t0 st, ← newton_mul_mem_right (H := circle) ⟨.exp θ, rfl⟩ (s • 1)]
  refine lintegral_congr_ae ((ae_haarOn circle).mono fun h m => ?_)
  have u := GaussianFoundations.Lie.S3.sum_sq h
  simp only [enorm_sq]; congr 2
  simp only [norm_sq] at hs ht ⊢
  simp [mem_circle.1 m] at x y u ⊢
  linear_combination -hs - ht - 2 * h.1.re * x + 2 * h.1.imI * y + (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 - t ^ 2) * u -
    t ^ 2 * (h.1.re ^ 2 + h.1.imI ^ 2) * θ.cos_sq_add_sin_sq

theorem newton_pin (a b : ℍ) : newton pin a b = 2⁻¹ * (‖hopf a - hopf b‖ₑ⁻¹ + ‖hopf a + hopf b‖ₑ⁻¹) := by
  rw [← sub_neg_eq_add (hopf a), ← hopf_mul_J, ← newton_circle, ← newton_circle]
  simp [newton, haarOn_pin, (measurableEmbedding_mulLeft J).lintegral_map, mul_add, mul_assoc]

theorem newton_eq_top_iff (ne : H ≠ ⊤) : newton H a b = ⊤ ↔ ∃ h ∈ H, a = b * h.1 := by
  refine ⟨fun e => by by_contra! h; exact (newton_lt_top h).ne e, ?_⟩
  rintro ⟨h, m, rfl⟩
  rw [newton_mul_mem_left m]
  obtain f | ⟨g, rfl⟩ | ⟨g, rfl⟩ | e := classification H
  · have := Fintype.ofFinite H
    rw [newton_finite, ENNReal.sum_eq_top.2 ⟨1, by simp⟩]; simp
  · simp [newton_conjBy, newton_circle]
  · simp [newton_conjBy, newton_pin]
  · contradiction

@[fun_prop] theorem continuous_newton {X : Type*} [TopologicalSpace X] {a b : X → ℍ} (ca : Continuous a) (cb : Continuous b) :
    Continuous fun x => newton H (a x) (b x) := by
  obtain f | ⟨g, rfl⟩ | ⟨g, rfl⟩ | rfl := classification H
  · have := Fintype.ofFinite H
    simp only [newton_finite]; exact (ENNReal.continuous_const_mul (a := (Fintype.card H : ℝ≥0∞)⁻¹) (by simp)).comp (continuous_finsetSum (f := fun h : H => fun x => (‖a x - b x * h.1.1‖ₑ ^ 2)⁻¹) .univ fun h _ => (ENNReal.continuous_pow 2).fun_inv.comp (ca.sub (cb.mul_const h.1.1)).eNorm)
  · simp only [newton_conjBy, newton_circle]; exact ((continuous_hopf.comp (ca.mul_const g.1)).sub (continuous_hopf.comp (cb.mul_const g.1))).eNorm.fun_inv
  · simp only [newton_conjBy, newton_pin]; have u := continuous_hopf.comp (ca.mul_const g.1); have v := continuous_hopf.comp (cb.mul_const g.1); exact (ENNReal.continuous_const_mul (a := 2⁻¹) (by simp)).comp ((u.sub v).eNorm.fun_inv.add (u.add v).eNorm.fun_inv)
  · simp only [newton_top]; exact ((ENNReal.continuous_pow 2).fun_inv.comp ca.eNorm).min ((ENNReal.continuous_pow 2).fun_inv.comp cb.eNorm)

theorem continuous_newton_smul (a b : ℍ) : Continuous fun s : ℝ => newton H a (s • b) := continuous_newton continuous_const (continuous_id.smul continuous_const)

end QuaternionForms
