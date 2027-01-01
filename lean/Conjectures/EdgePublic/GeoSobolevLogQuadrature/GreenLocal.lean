import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenScale

noncomputable section
namespace GSQ
open Set Filter Topology
open scoped ENat

namespace Green

lemma lap_shift_at {f : ℂ → ℝ} (c : ℂ) (t : ℝ) (hf : ContDiffAt ℝ 2 f c) :
    lap (fun z : ℂ => f (c + t • z)) 0 = t^2 * lap f c := by
  have h0 : c + t • (0:ℂ) = c := by simp
  have ha : ContDiffAt ℝ 2 f (c+t • (0:ℂ)) := h0.symm ▸ hf
  have he (u : ℂ) :
      fderiv ℝ (fun z => fderiv ℝ (fun x => f (c + t • x)) z u) 0 u =
      t^2 * fderiv ℝ (fun z => fderiv ℝ f z u) c u := by
    have h1 : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z u) (c+t • (0:ℂ)) :=
      (ha.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hm : ContDiffAt ℝ 1 (fun z : ℂ => c + t • z) 0 := by fun_prop
    have hs : (fun z => fderiv ℝ (fun x => f (c + t • x)) z u) =ᶠ[𝓝 (0:ℂ)]
        fun z => t * fderiv ℝ f (c + t • z) u := by
      filter_upwards [hm.continuousAt.eventually (ha.eventually (by norm_num))] with z hz
      exact d_shift c t u z (hz.differentiableAt (by norm_num))
    have h2 : ContDiffAt ℝ 1 (fun z : ℂ => fderiv ℝ f (c+t • z) u) 0 := h1.fun_comp (f := fun z : ℂ => c + t • z) (g := fun z => fderiv ℝ f z u) 0 hm
    rw [hs.fderiv_eq,fderiv_const_mul (h2.differentiableAt (by norm_num)),smul_apply,smul_eq_mul,
      d_shift (f := fun z => fderiv ℝ f z u) c t u 0 (h1.differentiableAt (by norm_num)),h0]
    ring
  rw [lap,lap,he 1,he Complex.I,mul_add]

lemma lapPair_shift_at {H : ℂ → ℂ → ℝ} {p q : ℂ} (hh : ContDiffAt ℝ 4 (Function.uncurry H) (p,q))
    (t : ℝ) :
    lapPair (fun x y => H (p + t • x) (q + t • y)) 0 0 = t ^ 4 * lapPair H p q := by
  have hy : ContDiffAt ℝ 2 (Function.uncurry (lapY H)) (p,q) :=
    param_lap (F := H) (m := 2) (hh.of_le (by norm_num))
  have hc : ContDiffAt ℝ 2 (fun x => lapY H x q) p :=
    hy.comp (f := fun z => (z,q)) p (by fun_prop)
  have hm : ContDiffAt ℝ 2 (fun z : ℂ => p + t • z) 0 := by fun_prop
  have h0 : p + t • (0:ℂ) = p := by simp
  have hm' : Tendsto (fun z : ℂ => (p + t • z, q)) (𝓝 0) (𝓝 (p,q)) := by
    have hu := hm.continuousAt.tendsto
    change Tendsto (fun z : ℂ => p + t • z) (𝓝 0) (𝓝 (p+t • (0:ℂ))) at hu
    rw [h0] at hu
    exact hu.prodMk_nhds tendsto_const_nhds
  have he : (fun x => lapY (fun a b => H (p + t • a) (q + t • b)) x 0) =ᶠ[𝓝 (0:ℂ)]
      fun x => t^2 * lapY H (p + t • x) q := by
    filter_upwards [hm'.eventually (hh.eventually (by norm_num))] with x hx
    refine lap_shift_at (f := H (p + t • x)) q t ?_
    exact (hx.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp
      (f := fun y => (p+t • x,y)) q (by fun_prop)
  have hc' : ContDiffAt ℝ 2 (fun x => lapY H x q) (p+t • (0:ℂ)) := by rw [h0]; exact hc
  have hd : ContDiffAt ℝ 2 (fun z => lapY H (p+t • z) q) 0 := hc'.fun_comp (f := fun z : ℂ => p + t • z) (g := fun x => lapY H x q) 0 hm
  rw [lapPair,lap_congr he,lap_mul _ _ hd,lap_shift_at p t hc,lapPair]
  ring

lemma smooth_of_local_rescale {H F : ℂ → ℂ → ℝ} (p q : ℂ) {t : ℝ} (ht : t ≠ 0) (A : ℝ)
    (hf : ContDiffAt ℝ 4 (Function.uncurry F) (0,0))
    (he : ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * F z.1 z.2) :
    ContDiffAt ℝ 4 (Function.uncurry H) (p,q) := by
  let g := fun z : ℂ × ℂ => (t⁻¹ • (z.1 - p),t⁻¹ • (z.2 - q))
  have hg : ContDiffAt ℝ 4 g (p,q) := by unfold g; fun_prop
  have h0 : g (p,q) = (0,0) := by simp [g]
  have hf' : ContDiffAt ℝ 4 (Function.uncurry F) (g (p,q)) := by rw [h0]; exact hf
  refine ((contDiffAt_const (c := A)).mul (hf'.comp (p,q) hg)).congr_of_eventuallyEq ?_
  have htend : Tendsto g (𝓝 (p,q)) (𝓝 (0,0)) := h0 ▸ hg.continuousAt.tendsto
  filter_upwards [htend.eventually he] with z hz
  dsimp only [g] at hz
  rw [smul_inv_smul₀ ht,smul_inv_smul₀ ht,add_sub_cancel,add_sub_cancel] at hz
  exact hz

end Green

theorem lapPair_local_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : IsCompact S) (F : (ℂ × ℂ) × E → ℝ)
    (hf : ∀ u ∈ S, ContDiffAt ℝ 4 F ((0,0),u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, ∀ (H : ℂ → ℂ → ℝ) (p q : ℂ) (t A : ℝ),
      (∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * F (z,u)) →
      t^4 * |lapPair H p q| ≤ C * |A| := by
  let J (u : E) := lapPair (fun x y => F ((x,y),u)) 0 0
  have hJ : ContinuousOn J S :=
    fun u hu => (Green.lapPair_param_cont (hf u hu)).continuousWithinAt
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hJ
  refine ⟨max 1 B,by positivity,?_⟩
  intro u hu H p q t A he
  by_cases ht : t = 0
  · rw [ht, zero_pow (by norm_num : 4 ≠ 0), zero_mul]
    positivity
  have hfu : ContDiffAt ℝ 4 (Function.uncurry (fun x y => F ((x,y),u))) (0,0) :=
    (hf u hu).comp (f := fun z => (z,u)) (0,0) (by fun_prop)
  have hh := Green.smooth_of_local_rescale (H := H) p q ht A hfu he
  have heq : t^4 * lapPair H p q = A * J u := by
    rw [← Green.lapPair_shift_at hh t]
    exact (Green.lapPair_congr (H := fun x y => H (p + t • x) (q + t • y))
      (K := fun x y => A * F ((x,y),u)) he).trans (Green.lapPair_mul A hfu)
  rw [← abs_of_nonneg (show 0 ≤ t^4 by positivity),← abs_mul,heq,abs_mul,mul_comm |A|]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs (J u)).ge.trans ((hB u hu).trans (le_max_right _ _))) (abs_nonneg _)

open Metric

theorem GreenPairData.of_first {H : ℂ → ℂ → ℝ} {c : ℂ} {D : ℝ}
    (hh : ContDiff ℝ 4 (Function.uncurry H))
    (hr : ∀ p, Tendsto (H p) (cocompact ℂ) (𝓝 0))
    (hrc : ∀ p q, q ∉ ball c D → lapY H p q = 0)
    (hx : ∀ p, p ∉ ball c D → ∀ᶠ x in 𝓝 p, ∀ y, H x y = 0) :
    GreenPairData H c D := by
  have he (p q : ℂ) (hp : p ∉ ball c D) : (fun x => lapY H x q) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hx p hp] with x h
    rw [lapY, show H x = fun _ => 0 from funext h]
    simp [lap]
  refine of_smooth hh hr hrc ?_ ?_ ?_
  · intro q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_closedBall c D).compl_mem_cocompact] with p hp
    exact (he p q fun h => hp (ball_subset_closedBall h)).eq_of_nhds.symm
  · intro p q hp
    rw [lapPair, Green.lap_congr (he p q hp)]
    simp [lap]
  · have hcomp := (isCompact_closedBall c D).prod (isCompact_closedBall c D)
    obtain ⟨B,hB⟩ := hcomp.exists_bound_of_continuousOn (Green.lapY_smooth hh).continuous.continuousOn
    refine ⟨max B 0,fun p q => ?_⟩
    by_cases hp : p ∈ ball c D
    · by_cases hq : q ∈ ball c D
      · exact (hB (p,q) ⟨ball_subset_closedBall hp,ball_subset_closedBall hq⟩).trans (le_max_left _ _)
      rw [hrc p q hq,norm_zero]
      exact le_max_right _ _
    rw [show lapY H p q = 0 from (he p q hp).eq_of_nhds,norm_zero]
    exact le_max_right _ _

end GSQ
