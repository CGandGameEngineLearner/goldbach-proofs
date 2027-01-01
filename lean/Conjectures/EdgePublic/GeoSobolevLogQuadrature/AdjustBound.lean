import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Adjust
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecPlanar

noncomputable section
namespace GSQ
open MeasureTheory Filter Metric Topology Set
variable {n : ℕ} {T R : ℝ}

lemma adj_zero (R : ℝ) (ht : 0 < T) {p : ℂ} (h : 3*T ≤ ‖p‖) : adjust R T p = 0 := by
  have he : window T =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [(continuous_norm.continuousAt (x := p)).eventually (lt_mem_nhds (show 2*T < ‖p‖ by linarith))]
      with z hz
    exact bump_eq_zero ((le_div_iff₀ (sq_pos_of_pos ht)).mpr (by
      change 2*T < ‖z‖ at hz
      nlinarith))
  rw [adjust, Green.lap_congr he]
  simp [lap]

lemma adj_lap_out (R : ℝ) (ht : 0 < T) {p : ℂ} (hp : p ∉ ball 0 (4*T)) :
    lap (adjust R T) p = 0 := by
  rw [mem_ball_zero_iff, not_lt] at hp
  have he : adjust R T =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [(continuous_norm.continuousAt (x := p)).eventually (lt_mem_nhds (show 3*T < ‖p‖ by linarith))]
      with z hz
    exact adj_zero R ht (le_of_lt hz)
  rw [Green.lap_congr he]
  simp [lap]

lemma adjust_green {x : Fin n → ℂ} (hR : 0 < R) (hn : (n:ℝ) = R^2)
    (c : ℝ) (ht : 0 < T) :
    (∫ p in ball (0:ℂ) (4*T), pot x R c p * lap (adjust R T) p) =
       2 * Real.pi * nu x R (adjust R T) := by
  have hc := Green.support_of_ball (c := 0) (D := 3*T) (f := adjust R T)
    (fun _ h => adj_zero R ht (not_lt.mp (mt mem_ball_zero_iff.mpr h)))
  have hz : Tendsto (adjust R T) (cocompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine mem_cocompact.mpr ⟨tsupport _,hc,?_⟩
    intro z h
    exact (image_eq_zero_of_notMem_tsupport h).symm
  rw [← green_pot x hR hn c (adj_diff R ht) hz (lap_compact hc)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p h => by rw [adj_lap_out R ht h, mul_zero])

lemma local_sq_pair {F G : ℂ → ℝ} {r C M : ℝ} (hr : 0 ≤ r)
    (hF : LocalSq F 0 r C) (hM : 0 ≤ M) (hG : ∀ p ∈ ball (0:ℂ) r, |G p| ≤ M) :
    |∫ p in ball (0:ℂ) r, F p * G p| ≤ M * ((Real.pi + C)*r^2) := by
  have hc : IntegrableOn (fun _ : ℂ => (1:ℝ)) (ball 0 r) :=
    integrableOn_const measure_ball_lt_top.ne
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hc.add hF.1).const_mul M) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    change ‖F p * G p‖ ≤ M * (1 + F p^2)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul (hG p hp) (by nlinarith [sq_nonneg (|F p| - 1), sq_abs (F p)])
      (abs_nonneg _) hM
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hc hF.1, setIntegral_const,
      complex_ball 0 hr, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [hF.2]) hM


theorem adjust_bound (C : ℝ) (hC : 0 < C) :
    ∃ E : ℝ, 0 < E ∧ ∀ {n : ℕ} {x : Fin n → ℂ} {R K D : ℝ},
    PlanarData x R K D C → 2 ≤ K → ∀ T : ℝ, 1 ≤ T → T ≤ R/8 →
      |nu x R (adjust R T)| ≤ E / T^2 := by
  obtain ⟨B, hb, hh⟩ := adj_bound
  refine ⟨16*B*(Real.pi + C)/(2*Real.pi), by positivity, ?_⟩
  intro n x R K D hx hk T ht hT
  have hp := zero_lt_one.trans_le ht
  have hs := hx.hsq 0 (4*T) (by linarith) (by
    rw [norm_zero]
    nlinarith [hx.hR])
  have h := local_sq_pair (by positivity) hs (by positivity) (hh R T hp hT)
  rw [adjust_green hx.hR hx.hn2 _ hp, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*Real.pi)).mp
  apply h.trans_eq
  have hpi := Real.pi_pos
  field_simp
  norm_num

end GSQ
