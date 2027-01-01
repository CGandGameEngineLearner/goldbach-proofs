import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenPair

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Metric
open scoped ENat

namespace Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : WithTop ℕ∞} {F : E → ℂ → ℝ}

lemma param_deriv (v : ℂ) {z : E × ℂ}
    (hf : ContDiffAt ℝ (m+1) (Function.uncurry F) z) :
    ContDiffAt ℝ m (fun w : E × ℂ => fderiv ℝ (F w.1) w.2 v) z := by
  have hc : ContDiffAt ℝ (m+1)
      (Function.uncurry fun w : E × ℂ => F w.1) (z,z.2) :=
    hf.comp (f := fun t : (E × ℂ) × ℂ => (t.1.1,t.2)) (z,z.2) (by fun_prop)
  exact (hc.fderiv (g := Prod.snd) contDiffAt_snd le_rfl).clm_apply contDiffAt_const

lemma param_lap {z : E × ℂ}
    (hf : ContDiffAt ℝ (m+1+1) (Function.uncurry F) z) :
    ContDiffAt ℝ m (fun w : E × ℂ => lap (F w.1) w.2) z := by
  have hd (v : ℂ) : ContDiffAt ℝ m (fun w : E × ℂ =>
      fderiv ℝ (fun q => fderiv ℝ (F w.1) q v) w.2 v) z :=
    param_deriv (F := fun a q => fderiv ℝ (F a) q v) v (param_deriv v hf)
  exact (hd 1).add (hd Complex.I)

lemma lapY_smooth {H : ℂ → ℂ → ℝ} (hh : ContDiff ℝ 4 (Function.uncurry H)) :
    ContDiff ℝ 2 (Function.uncurry (lapY H)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact param_lap (F := H) (m := 2) (hh.contDiffAt.of_le (by norm_num))

lemma lapPair_param_cont {F : (ℂ × ℂ) × E → ℝ} {p q : ℂ} {u : E}
    (hf : ContDiffAt ℝ 4 F ((p,q),u)) :
    ContinuousAt (fun a : E => lapPair (fun x y => F ((x,y),a)) p q) u := by
  let f : (E × ℂ) → ℂ → ℝ := fun z y => F ((z.2,y),z.1)
  have hf1 : ContDiffAt ℝ (2+1+1) (Function.uncurry f) ((u,p),q) := by
    exact (hf.of_le (by norm_num : (2+1+1 : WithTop ℕ∞) ≤ 4)).comp
      (f := fun z : (E × ℂ) × ℂ => ((z.1.2,z.2),z.1.1)) _ (by fun_prop)
  have hf2 := param_lap (m := 2) (F := f) hf1
  let g : E → ℂ → ℝ := fun a x => lap (f (a,x)) q
  have hg : ContDiffAt ℝ (0+1+1) (Function.uncurry g) (u,p) :=
    (hf2.of_le (by norm_num : (0+1+1 : WithTop ℕ∞) ≤ 2)).comp
      (f := fun z : E × ℂ => (z,q)) _ (by fun_prop)
  have hc := (param_lap (m := 0) (F := g) hg).continuousAt
  exact hc.comp (f := fun a => (a,p)) (x := u) (by fun_prop)

end Green

theorem GreenPairData.of_smooth {H : ℂ → ℂ → ℝ} {c : ℂ} {D : ℝ}
    (hh : ContDiff ℝ 4 (Function.uncurry H))
    (hr : ∀ p, Tendsto (H p) (cocompact ℂ) (𝓝 0))
    (hrc : ∀ p q, q ∉ ball c D → lapY H p q = 0)
    (hc : ∀ q, Tendsto (fun p => lapY H p q) (cocompact ℂ) (𝓝 0))
    (hcc : ∀ p q, p ∉ ball c D → lapPair H p q = 0)
    (hb : ∃ B : ℝ, ∀ p q, ‖lapY H p q‖ ≤ B) :
    GreenPairData H c D := by
  have hy := Green.lapY_smooth hh
  refine ⟨?_,hr,hrc,?_,hc,hcc,hy.continuous.measurable,hb⟩
  · intro p
    exact (hh.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp
      (f := fun q => (p,q)) (by fun_prop)
  · intro q
    exact hy.comp (f := fun p => (p,q)) (by fun_prop)

end GSQ
