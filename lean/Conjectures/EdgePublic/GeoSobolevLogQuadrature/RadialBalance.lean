import Conjectures.EdgePublic.GeoSobolevLogQuadrature.RadialTrace

noncomputable section
namespace GSQ
open MeasureTheory Filter Topology Finset
open scoped ContDiff
variable {n : ℕ} {T R : ℝ}

def adjust (R T : ℝ) (p : ℂ) := lap (window T) p / (2 * rho R p)

lemma lap_compact {ψ : ℂ → ℝ} (hs : HasCompactSupport ψ) : HasCompactSupport (lap ψ) :=
  ((hs.fderiv_apply ℝ 1).fderiv_apply ℝ 1).add
    ((hs.fderiv_apply ℝ Complex.I).fderiv_apply ℝ Complex.I)

lemma window_decay (ht : 0 < T) : Tendsto (window T) (cocompact ℂ) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  refine mem_cocompact.mpr ⟨tsupport (window T),window_support ht,?_⟩
  intro z hz
  exact (image_eq_zero_of_notMem_tsupport hz).symm

lemma adjust_mean (R : ℝ) (ht : 0 < T) : (∫ p : ℂ, adjust R T p * rho R p) = 0 := by
  have he (p : ℂ) : adjust R T p * rho R p = lap (window T) p / 2 := by
    have hp := rho_pos R p
    unfold adjust
    field_simp
  simp only [he, integral_div, green_zero ((smooth_window T).of_le (by simp)) (window_decay ht)
    (lap_compact (window_support ht)), zero_div]

lemma adjust_drift (hr : 0 < R) (ht : 0 < T) (x : Fin n → ℂ) :
    (∑ i, traceV R T (x i)) - 2 * (∑ i, drift R (fieldV R T) (x i)) =
      nu x R (adjust R T) := by
  rw [nu, adjust_mean R ht, sub_zero, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => curvature hr ht (x i)

lemma stress_ok (hR : 0 < R) (ht : 0 < T) : PairOK R (stress (fieldV R T)) := by
  have hf := field_support R ht
  have hz : Tendsto (fun z => ‖fieldV R T z‖) (cocompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine mem_cocompact.mpr ⟨tsupport _,hf,?_⟩
    intro z hz
    change 0 = ‖fieldV R T z‖
    rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
  obtain ⟨B,hB⟩ := Green.bound_of_decay (smooth_field R T).continuous.norm hz
  have hi := motion_ok hR (smooth_field R T).continuous (B := B) (fun z => by simpa using hB z)
  rw [stress_motion]
  exact hi.add hi.swap

theorem radial_balance (hR : 0 < R) (hn : (n:ℝ) = R^2) {x : Fin n → ℂ}
    (hx : maximal R x) (ht : 0 < T) {J : ℂ → ℂ → ℝ} (hj : PairOK R J) :
    4*Real.pi*nu x R (window T) =
      pairVal x R J +
        (pairVal x R (fun p q => stress (fieldV R T) p q - J p q) + ∑ i, traceV R T (x i)) -
        nu x R (adjust R T) := by
  rw [window_balance hR hn hx ht, ← adjust_drift hR ht]
  have he := pair_add x ((stress_ok hR ht).sub hj) hj
  simp only [sub_add_cancel] at he
  rw [he]
  ring

end GSQ
