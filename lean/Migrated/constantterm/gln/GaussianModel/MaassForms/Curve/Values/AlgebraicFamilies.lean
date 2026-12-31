-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Curve.Values.GeneralPointSets

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

variable [IsRich Ω] (v : C.Var) {l : Filter P} {A : P → Ω.Sub ι} {R : Set Site} {r h : ℝ}

theorem exists_limit [l.NeBot] (le : l ≤ far G P) (h : ∀ ε > 0, ∃ V, v.field V ∧ ∀ᶠ y in l, dist (val v y V) (A y) ≤ ε) :
    ∃ B, v.field B ∧ Tendsto (fun y => dist (val v y B) (A y)) l (𝓝 0) := by
  choose V m near using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨B, t, d⟩ := exists_tendsto_of_dist_le_add (X := V) z fun i j => le_of_tendsto ((tendsto_dist v (m i) (m j)).mono_left le) <|
    ((near i).and (near j)).mono fun _ h => (dist_triangle_right ..).trans (add_le_add h.1 h.2)
  have b := v.field.closed.of_tendsto t (.of_forall m)
  refine ⟨B, b, Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨n, k⟩ := (z.eventually_lt_const (half_pos p)).exists
  filter_upwards [near n] with y h
  grw [Real.dist_0_eq_abs, abs_dist, dist_triangle_left _ _ (val v y (V n)), (val v y).dist_le (m n) b, d n]; linarith

end Maass.Values
