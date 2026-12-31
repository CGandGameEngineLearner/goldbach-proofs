-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Maass.Descent.Counting
open MeasureTheory Set Real Filter Topology intervalIntegral

structure Profile (h : ℝ → ℝ) : Prop where
  mono {u v} : 0 ≤ u → u ≤ v → h u ≤ h v
  nonneg {u} : 0 ≤ u → 0 ≤ h u
  le_self {u} : 0 ≤ u → h u ≤ u
  bounded : ∃ B, ∀ u, 0 ≤ u → h u ≤ B

def area (h : ℝ → ℝ) : ℝ := ∫ x in 0..1, h x⁻¹

variable {h f g : ℝ → ℝ} {a b m y z ε : ℝ}

theorem Profile.integrable (p : Profile h) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (fun x => h x⁻¹) volume a b := by
  obtain ⟨B, l⟩ := p.bounded
  have o : Monotone fun u => h (max u 0) := fun u v l => p.mono (by simp) (by gcongr)
  have s : ∀ᵐ x ∂volume.restrict (uIoc a b), 0 ≤ x⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_uIoc fun x hx => inv_nonneg.2 ((le_min ha hb).trans hx.1.le)
  exact (intervalIntegrable_const (c := B)).mono_fun' ((o.measurable.comp measurable_inv).aestronglyMeasurable.congr
    (s.mono fun x hx => by simp only [Function.comp, max_eq_left hx])) (s.mono fun x hx => (abs_of_nonneg (p.nonneg hx)).trans_le (l _ hx))

theorem profile_min (l : 0 ≤ m) : Profile (min m) :=
  ⟨fun _ l => by gcongr, le_min l, fun _ => min_le_right .., m, fun _ _ => min_le_left ..⟩

theorem area_min (l : 1 ≤ m) : area (min m) = 1 + log m := by
  have p : 0 < m := by linarith
  have q : 0 < m⁻¹ := by positivity
  rw [area, ← integral_add_adjacent_intervals ((profile_min p.le).integrable le_rfl q.le) ((profile_min p.le).integrable q.le zero_le_one)]
  congr 1
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => m) (.of_forall fun x hx => ?_)]
    · simp [p.ne']
    rw [uIoc_of_le q.le] at hx; exact min_eq_left (le_inv_of_le_inv₀ hx.1 hx.2)
  · rw [integral_congr (g := fun x => x⁻¹) fun x hx => ?_, integral_inv_of_pos q one_pos]
    · simp
    rw [uIcc_of_le (inv_le_one_of_one_le₀ l)] at hx; exact min_eq_right (inv_le_of_inv_le₀ p hx.1)

theorem area_congr (e : ∀ u, 0 ≤ u → f u = g u) : area f = area g :=
  integral_congr fun x hx => e _ (by simp_all)

namespace Profile
variable (p : Profile h)
include p

end Maass.Descent.Counting.Profile
