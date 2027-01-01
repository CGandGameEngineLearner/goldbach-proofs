import Conjectures.EdgePublic.GeoSobolevLogQuadrature.WindowCriterion

noncomputable section
namespace GSQ
open Metric Filter Topology

def patched (R T W : ℝ) (p q : ℂ) : ℝ :=
  let ζ := window 1 (p-q)
  ζ * traceV R T p + (1-ζ)*residual R T W p q

lemma patched_diag (R T W : ℝ) (p : ℂ) : patched R T W p p = traceV R T p := by
  have hz : window 1 0 = 1 := bump_eq_one (by simp)
  simp [patched,hz]

lemma patched_eq {p q : ℂ} (R T W : ℝ) (h : 2 ≤ ‖p-q‖) :
    residual R T W p q = patched R T W p q := by
  have hz : window 1 (p-q) = 0 := bump_eq_zero (by nlinarith)
  simp [patched,hz]

lemma patched_out {p q : ℂ} (R W : ℝ) {T : ℝ} (ht : 0 < T)
    (hp : p ∉ ball 0 (128*T)) (hq : q ∉ ball 0 (128*T)) :
    residual R T W p q = patched R T W p q := by
  have aux (z : ℂ) (hz : z ∉ ball 0 (128*T)) :
      fieldV R T z = 0 ∧ traceV R T z = 0 := by
    have h1 := rad_large ht (p := z) (by
      rw [mem_ball_zero_iff,not_lt] at hz ⊢
      linarith)
    have he : profile R T =ᶠ[nhds (rad T z)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h1] with s hs
      simp [profile,bump_deriv_zero hs]
    simp [fieldV, traceV, he.eq_of_nhds, he.deriv_eq]
  obtain ⟨hv,hv'⟩ := aux p hp
  have h1 := rad_large ht (p:=p) (by
    rw [mem_ball_zero_iff,not_lt] at hp ⊢
    linarith)
  have he : profile R T =ᶠ[nhds (rad T p)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h1] with s hs
    simp [profile,bump_deriv_zero hs]
  simp [patched,residual,stress,twist,spinV,hv,hv',(aux q hq).1,he.deriv_eq]

def PatchedEstimate : Prop :=
  ∃ M U : ℝ, 0 < M ∧ 1 ≤ U ∧ ∀ R L : ℝ, U ≤ L → L^16 ≤ R/8 →
    let T := L^16
    let W := L^4
    let H := patched R T W
    PairOK R H ∧ GreenPairData H 0 (128*T) ∧
    (∀ p q, p ≠ q → ‖p-q‖ < 2 → |residual R T W p q - H p q| ≤ M/L/T^2) ∧
    (∀ p q, |lapPair H p q| ≤ (M/L/T^2) * (1 + ‖p-q‖)^(-(3:ℝ)))

theorem remainder_of_patched {K : ℝ} (hK : 17 ≤ K) (hs : ShearEstimate K)
    (he : PatchedEstimate) : RemainderEstimate K := by
  intro D C hD hC
  obtain ⟨M,U,hM,hU,h⟩ := he
  obtain ⟨_,V,_,_,hv⟩ := hs D C hD hC
  have hp := pairConvCost_pos
  refine ⟨36*D^2*128^2*M + M*(pairConvCost*C*128^2/(2*Real.pi)^2), max U V,
    by positivity, le_max_of_le_left hU,?_⟩
  intro n x R hx L hL hr
  have h0 := zero_lt_one.trans_le (hU.trans ((le_max_left U V).trans hL))
  obtain ⟨h1,h2,h3,h4⟩ := h R L ((le_max_left U V).trans hL) hr
  have ht : 1 ≤ L^16 := one_le_pow₀ (hU.trans ((le_max_left U V).trans hL))
  have hok : PairOK R (residual R (L^16) (L^4)) :=
    (stress_ok hx.hR (pow_pos h0 16)).sub (hv x R hx L ((le_max_right U V).trans hL) hr).1
  have hh := hx.recover hD.le (B:=128) (A:=M/L) (E:=M/L) (by norm_num) (by linarith)
    ht hr (by positivity) (by positivity) hok h1
    (fun _ _ => patched_eq _ _ _) (fun _ _ => patched_out _ _ (pow_pos h0 16)) h3 h2 h4
  simp only [residual_diag,patched_diag,zero_sub,Finset.sum_neg_distrib,sub_neg_eq_add] at hh
  exact hh.trans_eq (by ring)

theorem solve_window {K : ℝ} (hK : 17 ≤ K) (hs : ShearEstimate K)
    (he : PatchedEstimate) : PlanarWindow K :=
  window_of_estimates (by linarith) hs (remainder_of_patched hK hs he)

end GSQ
