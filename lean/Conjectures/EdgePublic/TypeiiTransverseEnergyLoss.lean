import Mathlib

theorem Conjectures.EdgePublic.TypeiiTransverseEnergyLoss : (by
  classical
  exact (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : Submodule ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (M α η : ℝ),
  0 ≤ M → 0 < α → 0 ≤ η → η ≤ 1 →
  (∀ x y, |B x y| ≤ M * ‖x‖ * ‖y‖) →
  (∀ x ∈ T, α * ‖x‖ ^ 2 ≤ B x x) →
  ∀ (h v : E) (D : ℝ), v ∈ T → ‖h - v‖ ≤ η * ‖h‖ →
    |D - B h h / 2| ≤ η * ‖h‖ ^ 2 →
    (α * (1 - η) ^ 2 / 2 - M * η * (2 + η) / 2 - η) * ‖h‖ ^ 2 ≤ D)) := by
  classical
  intro E _ _ T B M α η hm ha he he' hb ht h v D hv hh hd
  have hn := norm_nonneg h
  have hl : (1-η)*‖h‖ ≤ ‖v‖ := by linarith [norm_sub_norm_le h v]
  have hu : ‖v‖ ≤ (1+η)*‖h‖ := by
    have := norm_sub_norm_le v h
    rw [norm_sub_rev] at this
    linarith
  have h' : ‖v-h‖ ≤ η*‖h‖ := by rwa [norm_sub_rev]
  have g : α * ((1-η)*‖h‖)^2 ≤ B v v :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr he') hn) hl 2) ha.le) (ht _ hv)
  have e1 : B (v-h) v ≤ M*(η*‖h‖)*((1+η)*‖h‖) := by
    refine (le_abs_self _).trans ((hb _ _).trans ?_)
    gcongr
  have e2 : B h (v-h) ≤ M*‖h‖*(η*‖h‖) := by
    refine (le_abs_self _).trans ((hb _ _).trans ?_)
    gcongr
  rw [map_sub, LinearMap.sub_apply] at e1
  rw [map_sub] at e2
  linarith only [g, e1, e2, (abs_le.mp hd).1]