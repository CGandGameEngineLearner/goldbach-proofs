import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Chart

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory Finset

variable {n : ℕ} {R : ℝ}

lemma chart_log (a : S 2) (hR : 0 < R) {p q : ℂ} (hp : p ≠ q) :
    Real.log (dist (chart a R p) (chart a R q)) =
      Real.log ‖p - q‖ - Real.log (b R p) - Real.log (b R q) - Real.log R := by
  have hd := dist_pos.mpr ((chart_injective a hR).ne hp)
  have h := congrArg Real.log (chart_dist a hR p q)
  rw [Real.log_mul hd.ne' hR.ne',
    Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))
      (mul_pos (b_pos R p) (b_pos R q)).ne',
    Real.log_mul (b_pos R p).ne' (b_pos R q).ne'] at h
  linarith

def score (R : ℝ) (x : Fin n → ℂ) : ℝ :=
  (∑ i, ∑ j, Real.log ‖x i - x j‖) -
    2 * ((n : ℝ) - 1) * ∑ i, Real.log (b R (x i))

def maximal (R : ℝ) (x : Fin n → ℂ) : Prop :=
  Function.Injective x ∧ ∀ y : Fin n → ℂ, Function.Injective y → score R y ≤ score R x

lemma chart_energy (a : S 2) (hR : 0 < R) {x : Fin n → ℂ} (hx : Function.Injective x) :
    CapScale.energy 0 (chart a R ∘ x) = -score R x + (n : ℝ) * (n - 1 : ℝ) * Real.log R := by
  let w (i : Fin n) := Real.log (b R (x i))
  have hp (i j : Fin n) : CapScale.pair 0 (chart a R ∘ x) i j =
      -Real.log ‖x i - x j‖ + w i + w j + Real.log R -
      (if j = i then 2 * w i + Real.log R else 0) := by
    by_cases h : i = j
    · subst j
      simp only [CapScale.pair, ite_true, sub_self, norm_zero, Real.log_zero]
      ring
    simp only [CapScale.pair, h, Ne.symm h, ite_false, CapScale.K, lt_irrefl, ite_true,
      Function.comp_apply, chart_log a hR (hx.ne h), w]
    ring
  unfold CapScale.energy score
  simp only [hp, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, sum_ite_eq',
    mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, w]
  ring

lemma chart_maximal (a : S 2) (hR : 0 < R) {x : Fin n → ℂ}
    (ho : CapScale.Opt 0 (chart a R ∘ x)) : maximal R x := by
  have hx : Function.Injective x := Function.Injective.of_comp (ho.1 le_rfl)
  refine ⟨hx, fun y hy => ?_⟩
  have h := ho.2 (chart a R ∘ y) (fun _ => (chart_injective a hR).comp hy)
  rw [chart_energy a hR hx, chart_energy a hR hy] at h
  linarith

lemma chart_coords {x : Fin n → S 2} {a : S 2} (hR : 0 < R)
    (ha : ∀ i, (x i).val ≠ -a.val) :
    chart a R ∘ (coord a R ∘ x) = x := funext fun i => chart_coord a hR (ha i)

lemma coord_maximal {x : Fin n → S 2} (ho : CapScale.Opt 0 x)
    {a : S 2} (hR : 0 < R) (ha : ∀ i, (x i).val ≠ -a.val) :
    maximal R (coord a R ∘ x) :=
  chart_maximal a hR (by rwa [chart_coords hR ha])

end GSQ
