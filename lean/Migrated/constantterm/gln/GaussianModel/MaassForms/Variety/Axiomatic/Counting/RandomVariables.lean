-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Slopes.ConvexAnalysis

namespace Maass.Varieties.Printed.Counting
open MeasureTheory Filter Topology Set Real

class IsMult (μ : Measure ℝ) : Prop extends IsFiniteMeasure μ where
  one_le : ∀ᵐ x ∂μ, 1 ≤ x
  integrable : Integrable (fun x => x) μ

variable (μ ν : Measure ℝ) [IsMult μ] [IsMult ν] {φ : ℝ → ℝ} {x : ℝ}

theorem ae_one_le : ∀ᵐ x ∂μ, 1 ≤ x := IsMult.one_le

instance : IsMult 0 := { one_le := by simp, integrable := by simp }
instance : IsMult (μ + ν) := { one_le := by simp [ae_add_measure_iff, ae_one_le], integrable := IsMult.integrable.add_measure IsMult.integrable }

instance (c : ℝ) : IsMult (ENNReal.ofReal c • μ) :=
  have := μ.smul_finite (c := .ofReal c) (by simp)
  { one_le := Measure.ae_smul_measure (ae_one_le _) _, integrable := IsMult.integrable.smul_measure (by simp) }

instance {α : Type*} (s : Finset α) (μ : α → Measure ℝ) [∀ a, IsMult (μ a)] : IsMult (∑ a ∈ s, μ a) :=
  Finset.sum_induction _ IsMult (fun _ _ _ _ => inferInstance) inferInstance fun _ _ => inferInstance

@[fun_prop] theorem integrable_min (Λ : ℝ) : Integrable (fun x => min x Λ) μ := IsMult.integrable.inf (integrable_const Λ)

theorem integral_min_of_le_one {Λ : ℝ} (l : Λ ≤ 1) : ∫ x, min x Λ ∂μ = μ.real univ * Λ := by
  rw [integral_congr_ae ((ae_one_le μ).mono fun x h => min_eq_right (l.trans h))]; simp

theorem ext_of_min (h : ∀ Λ, 1 ≤ Λ → ∫ x, min x Λ ∂μ = ∫ x, min x Λ ∂ν) : μ = ν := by
  have m : μ.real univ = ν.real univ := by simpa [integral_min_of_le_one] using h 1 le_rfl
  have e (Λ : ℝ) : ∫ x, min x Λ ∂μ = ∫ x, min x Λ ∂ν := (le_total 1 Λ).elim (h Λ) fun l => by simp [integral_min_of_le_one, l, m]
  have t (μ : Measure ℝ) [IsMult μ] : Tendsto (fun Λ => ∫ x, min x Λ ∂μ) atTop (𝓝 (∫ x, x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => x) (.of_forall fun _ => by fun_prop)
      ((eventually_ge_atTop 1).mono fun Λ l => (ae_one_le μ).mono fun x h => by rw [norm_eq_abs]; grind) IsMult.integrable
      (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun _ h => (min_eq_left h).symm))
  have i := tendsto_nhds_unique ((t μ).congr e) (t ν)
  refine GaussianFoundations.HarderNarasimhanLattice.measure_ext_of_integral_posPart_add IsMult.integrable IsMult.integrable fun w => ?_
  simp only [show ∀ x, max (x + w) 0 = x - min x (-w) by grind]
  rw [integral_sub IsMult.integrable (integrable_min ..), integral_sub IsMult.integrable (integrable_min ..), i, e]

structure Gain (φ : ℝ → ℝ) : Prop where
  mono : MonotoneOn φ (Ici 1)
  concave : ConcaveOn ℝ (Ici 1) φ

theorem gain_log : Gain log := have s : Ici (1 : ℝ) ⊆ Ioi 0 := Ici_subset_Ioi.2 one_pos
  ⟨strictMonoOn_log.monotoneOn.mono s, strictConcaveOn_log_Ioi.concaveOn.subset s (convex_Ici _)⟩

theorem gain_rpow {c p : ℝ} (c0 : 0 ≤ c) (p0 : 0 ≤ p) : Gain fun x => -(c / x) ^ p := by
  refine ⟨fun x (h : 1 ≤ x) y (k : 1 ≤ y) l => by gcongr, convex_Ici _, fun x (h : 1 ≤ x) y (k : 1 ≤ y) a b a0 b0 s => ?_⟩
  have e {x : ℝ} (h : 1 ≤ x) : (c / x) ^ p = c ^ p * exp (-p * log x) := by
    rw [div_rpow c0 (by linarith), rpow_def_of_pos (x := x) (by linarith), div_eq_mul_inv, ← exp_neg]; ring_nf
  have u := gain_log.2.2 h k a0 b0 s
  have v := convexOn_exp.2 (mem_univ (-p * log x)) (mem_univ (-p * log y)) a0 b0 s
  simp only [smul_eq_mul] at u v ⊢
  have w := (exp_le_exp.2 (show -p * log (a * x + b * y) ≤ _ by linear_combination p * u)).trans v
  rw [e h, e k, e (x := a * x + b * y) (by nlinarith)]
  linear_combination c ^ p * w

theorem Gain.integrable (g : Gain φ) : Integrable φ μ := by
  have m : Monotone fun x => φ (max x 1) := fun x y l => g.1 (by simp) (by simp) (by gcongr)
  have s : φ 1 ≤ φ 2 := g.1 (by simp) (by simp) (by simp)
  refine integrable_of_le_of_le (g₁ := fun _ => φ 1) (g₂ := fun x => φ 2 + (φ 2 - φ 1) * x)
    (m.measurable.aestronglyMeasurable.congr ((ae_one_le μ).mono fun x h => by simp [h])) ((ae_one_le μ).mono fun x h => g.1 (by simp) h h)
    ((ae_one_le μ).mono fun x h => ?_) (integrable_const _) ((integrable_const _).add (IsMult.integrable.const_mul _))
  obtain l | l := le_or_gt x 2
  · nlinarith [g.1 h (by simp) l]
  · have := g.2.slope_anti_adjacent (x := 1) (by simp) h one_lt_two l
    rw [div_le_iff₀ (by linarith)] at this
    linarith

@[fun_prop] theorem integrable_log : Integrable log μ := gain_log.integrable μ

theorem integrable_rpow {c p : ℝ} (c0 : 0 ≤ c) (p0 : 0 ≤ p) : Integrable (fun x => (c / x) ^ p) μ := by
  simpa using ((gain_rpow c0 p0).integrable μ).fun_neg

@[fun_prop] theorem integrable_div (c : ℝ) : Integrable (fun x => c / x) μ := by
  simpa [div_eq_mul_inv] using (integrable_rpow μ zero_le_one zero_le_one).const_mul c

end Maass.Varieties.Printed.Counting
