import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairRay
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenGrad

noncomputable section
namespace GSQ
open MeasureTheory Finset Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {R : ℝ} {v : ℂ → ℂ} {ψ : ℂ → ℝ}

def Lifted (R : ℝ) (ψ : ℂ → ℝ) (v : ℂ → ℂ) : Prop :=
  ∀ p u, fderiv ℝ ψ p u = ⟪u, v p⟫ * rho R p

lemma stress_motion (v : ℂ → ℂ) :
    stress v = fun p q => motion v p q + motion v q p := by
  funext p q
  simp only [stress, motion, ray, inner_sub_right]
  rw [norm_sub_rev q p, show ⟪q-p,v q⟫ = -⟪p-q,v q⟫ by rw [← neg_sub p q,inner_neg_left]]
  ring

lemma motion_rows (hR : 0 < R) (v : ℂ → ℂ) (p : ℂ) :
    rowInt R (motion v) p = R^2 * drift R v p := ray_integral hR p (v p)

lemma motion_cols (hψ : ContDiff ℝ 1 ψ) (hψ' : HasCompactSupport ψ)
    (h : Lifted R ψ v) (q : ℂ) :
    rowInt R (fun p q => motion v q p) q = -(2*Real.pi)*ψ q := by
  rw [rowInt, ← green_grad hψ hψ' q]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change motion v p q * rho R p = fderiv ℝ ψ p (p-q) / ‖p-q‖^2
  rw [motion, ray, h, div_mul_eq_mul_div]

lemma stress_sum (hR : 0 < R) {x : Fin n → ℂ} (hx : maximal R x) (v : ℂ → ℂ) :
    (∑ i, ∑ j, motion v (x i) (x j)) = ((n:ℝ)-1) * ∑ i, drift R v (x i) := by
  have hs := stationary hR hx v
  rw [stress_motion] at hs
  simp only [sum_add_distrib] at hs
  have he : (∑ i, ∑ j, motion v (x j) (x i)) = ∑ i, ∑ j, motion v (x i) (x j) :=
    sum_comm
  rw [he] at hs
  linarith

theorem balance (hR : 0 < R) (hn : (n:ℝ) = R^2) {x : Fin n → ℂ} (hx : maximal R x)
    (hψ : ContDiff ℝ 1 ψ) (hψ' : HasCompactSupport ψ)
    (h : Lifted R ψ v) (hc : Continuous v) (hv : HasCompactSupport v) :
    4*Real.pi*nu x R ψ = pairVal x R (stress v) + 2 * ∑ i, drift R v (x i) := by
  have hz : Filter.Tendsto (fun z => ‖v z‖) (Filter.cocompact ℂ) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.mem_cocompact.mpr ⟨tsupport v,hv,?_⟩
    intro z hz
    change 0 = ‖v z‖
    rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
  obtain ⟨B,hB⟩ := Green.bound_of_decay hc.norm hz
  have hi := motion_ok hR hc (B := B) (fun z => by simpa using hB z)
  rw [stress_motion, pair_add x hi hi.swap, ← pair_swap x hi, pair_expand x hi,
    pair_swap_integral hi, stress_sum hR hx]
  simp only [motion_rows hR, motion_cols hψ hψ' h, ← mul_sum, mul_assoc, integral_const_mul, nu]
  rw [hn]
  ring

end GSQ
