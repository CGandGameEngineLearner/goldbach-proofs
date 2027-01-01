import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenSmooth
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenAffine

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Metric
open scoped ENat

namespace Green

lemma lapPair_congr {H K : ℂ → ℂ → ℝ} {p q : ℂ}
    (he : ∀ᶠ z : ℂ × ℂ in 𝓝 (p,q), H z.1 z.2 = K z.1 z.2) :
    lapPair H p q = lapPair K p q := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp he
  apply lap_congr
  filter_upwards [hs] with x hx
  change lap (H x) q = lap (K x) q
  apply lap_congr
  filter_upwards [ht] with y hy
  exact hst (show (x,y) ∈ s ×ˢ t from ⟨hx,hy⟩)

lemma lapPair_mul {F : ℂ → ℂ → ℝ} (A : ℝ) {p q : ℂ}
    (hf : ContDiffAt ℝ 4 (Function.uncurry F) (p,q)) :
    lapPair (fun x y => A * F x y) p q = A * lapPair F p q := by
  have hg : ContDiffAt ℝ 2 (Function.uncurry (lapY F)) (p,q) :=
    param_lap (F := F) (m := 2) (hf.of_le (by norm_num))
  have hcol : ContDiffAt ℝ 2 (fun x => lapY F x q) p :=
    hg.comp (f := fun x => (x,q)) p (by fun_prop)
  refine Eq.trans ?_ (lap_mul A p hcol)
  apply lap_congr
  have hv := (show Tendsto (fun x => (x,q)) (𝓝 p) (𝓝 (p,q)) from
    (continuous_id.prodMk continuous_const).continuousAt).eventually (hf.eventually (by norm_num))
  filter_upwards [hv] with x hx
  refine lap_mul A q ?_
  exact (hx.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp
    (f := fun z => (x,z)) q (by fun_prop)

lemma lapPair_shift {H : ℂ → ℂ → ℝ} (hh : ContDiff ℝ 4 (Function.uncurry H))
    (p q : ℂ) (t : ℝ) :
    lapPair (fun x y => H (p + t • x) (q + t • y)) 0 0 =
      t ^ 4 * lapPair H p q := by
  have hr (x : ℂ) : ContDiff ℝ 2 (H x) :=
    (hh.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp (f := fun z => (x,z)) (by fun_prop)
  have hc : ContDiff ℝ 2 (fun x => lapY H x q) :=
    (lapY_smooth hh).comp (f := fun z => (z,q)) (by fun_prop)
  have he : (fun x => lapY (fun a b => H (p + t • a) (q + t • b)) x 0) =
      fun x => t^2 * lapY H (p + t • x) q := by
    funext x
    simpa only [lapY,smul_zero,add_zero] using (lap_shift q t 0 (hr (p+t • x)))
  have hcs : ContDiff ℝ 2 (fun x => lapY H (p + t • x) q) :=
    hc.comp (f := fun z : ℂ => p + t • z) (by fun_prop)
  rw [lapPair,he,lap_mul _ _ hcs.contDiffAt,
    lap_shift (f := fun x => lapY H x q) p t 0 hc,smul_zero,add_zero,lapPair]
  ring

end Green

theorem lapPair_rescale {H F : ℂ → ℂ → ℝ} (p q : ℂ) (t A : ℝ)
    (hh : ContDiff ℝ 4 (Function.uncurry H))
    (hf : ContDiffAt ℝ 4 (Function.uncurry F) (0,0))
    (he : ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * F z.1 z.2) :
    t^4 * lapPair H p q = A * lapPair F 0 0 := by
  rw [← Green.lapPair_shift hh p q t, ← Green.lapPair_mul A hf]
  exact Green.lapPair_congr he

theorem lapPair_compact_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hs : IsCompact S) (F : (ℂ × ℂ) × E → ℝ)
    (hf : ∀ u ∈ S, ContDiffAt ℝ 4 F ((0,0),u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, ∀ H : ℂ → ℂ → ℝ, ContDiff ℝ 4 (Function.uncurry H) →
      ∀ (p q : ℂ) (t A : ℝ),
      (∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * F (z,u)) →
      t^4 * |lapPair H p q| ≤ C * |A| := by
  let J (u : E) := lapPair (fun x y => F ((x,y),u)) 0 0
  have hJ : ContinuousOn J S :=
    fun u hu => (Green.lapPair_param_cont (hf u hu)).continuousWithinAt
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hJ
  refine ⟨max 1 B,by positivity,?_⟩
  intro u hu H hh p q t A he
  have hfu : ContDiffAt ℝ 4 (Function.uncurry (fun x y => F ((x,y),u))) (0,0) :=
    (hf u hu).comp (f := fun z => (z,u)) (0,0) (by fun_prop)
  have heq := congrArg abs (lapPair_rescale p q t A hh hfu he)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ t ^ 4 by positivity)] at heq
  rw [heq,mul_comm |A|]
  exact mul_le_mul_of_nonneg_right
    ((Real.norm_eq_abs (J u)).ge.trans ((hB u hu).trans (le_max_right _ _))) (abs_nonneg _)

end GSQ
