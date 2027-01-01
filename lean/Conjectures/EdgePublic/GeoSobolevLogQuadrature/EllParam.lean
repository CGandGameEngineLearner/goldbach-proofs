import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSmoothCore
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllPair

noncomputable section
namespace GSQ
open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {η h u : E → ℂ} {w a : E → ℝ} {f : E → ℂ → ℝ}

lemma ellFirst_diff {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E → Y} {x : E}
    (hF : ContDiffAt ℝ ∞ F x) (v : V) :
    ContDiffAt ℝ ∞ (fun z : E × V => F z.1) (x,v) :=
  hF.comp (x,v) (f := Prod.fst) contDiffAt_fst

lemma ellCoef_on (hU : IsOpen U) (he : ContDiffOn ℝ ∞ η U) (hh : ContDiffOn ℝ ∞ h U)
    (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) (ha : ContDiffOn ℝ ∞ a U)
    (he1 : ∀ x ∈ U, ‖η x‖ < 1) (hh0 : ∀ x ∈ U, h x ≠ 0)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z))
    {H : E → EllVar → ℝ}
    (hH : ∀ x ∈ U, ∀ z ∈ ellBox, ContDiffAt ℝ ∞ H.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellCoef (η x) (h x) (u x) (w x) (a x) (f x) (H x)) U := by
  let G : E → EllVar → ℝ := fun x z =>
    ellProfile (η x) (h x) (u x) (w x) (a x) (f x) z * H x z
  have hG : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ ellBox) := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have hx' := hU.mem_nhds hx
    have hc := ellProfile_diff
      (ellFirst_diff (he.contDiffAt hx') z) (ellFirst_diff (hh.contDiffAt hx') z)
      (ellFirst_diff (hu.contDiffAt hx') z) (ellFirst_diff (hw.contDiffAt hx') z)
      (ellFirst_diff (ha.contDiffAt hx') z) contDiffAt_snd
      (he1 x hx) (hh0 x hx) (ellFamily_fst (hf x hx) z)
    exact (hc.mul (hH x hx z hz)).contDiffWithinAt
  exact hG.parametric_integral hU ellBox_compact (Subset.refl _) ellMass_ne_top

lemma ellJMean_on (hU : IsOpen U) (he : ContDiffOn ℝ ∞ η U) (hh : ContDiffOn ℝ ∞ h U)
    (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) (ha : ContDiffOn ℝ ∞ a U)
    (he1 : ∀ x ∈ U, ‖η x‖ < 1) (hh0 : ∀ x ∈ U, h x ≠ 0)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellJMean (η x) (h x) (u x) (w x) (a x) (f x)) U := by
  refine ellCoef_on hU he hh hu hw ha he1 hh0 hf
    (H := fun x => ellJ (η x) (h x) (a x)) ?_
  intro x hx z _
  have hx' := hU.mem_nhds hx
  exact ellJ_diff (ellFirst_diff (he.contDiffAt hx') z)
    (ellFirst_diff (hh.contDiffAt hx') z) (ellFirst_diff (ha.contDiffAt hx') z)
    contDiffAt_snd (he1 x hx) (hh0 x hx)

lemma ellDMean_on (hU : IsOpen U) (he : ContDiffOn ℝ ∞ η U) (hh : ContDiffOn ℝ ∞ h U)
    (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) (ha : ContDiffOn ℝ ∞ a U)
    (he1 : ∀ x ∈ U, ‖η x‖ < 1) (hh0 : ∀ x ∈ U, h x ≠ 0)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellDMean (η x) (h x) (u x) (w x) (a x) (f x)) U := by
  refine ellCoef_on hU he hh hu hw ha he1 hh0 hf
    (H := fun x => ellD (η x) (h x) (a x)) ?_
  intro x hx z hz
  have hx' := hU.mem_nhds hx
  exact ellD_diff (ellFirst_diff (he.contDiffAt hx') z)
    (ellFirst_diff (hh.contDiffAt hx') z) (ellFirst_diff (ha.contDiffAt hx') z)
    contDiffAt_snd (he1 x hx) (hh0 x hx) (ellBox_ne hz)

lemma ellMain_on (hU : IsOpen U) (he : ContDiffOn ℝ ∞ η U) (hu : ContDiffOn ℝ ∞ u U)
    (hw : ContDiffOn ℝ ∞ w U) (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellMain (η x) (u x) (w x) (f x)) U := by
  let G : E → ℂ → ℝ := fun x z => ellEval (η x) (u x) (w x) (f x) z * ellG z
  have hG : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ ellBall) := by
    rintro ⟨x,z⟩ ⟨hx,_⟩
    have hx' := hU.mem_nhds hx
    have hc := ellEval_diff (ellFirst_diff (he.contDiffAt hx') z)
      (ellFirst_diff (hu.contDiffAt hx') z) (ellFirst_diff (hw.contDiffAt hx') z)
      contDiffAt_snd (ellFamily_fst (hf x hx) z)
    exact (hc.mul (ellG_smooth.contDiffAt.comp (x,z) (f := Prod.snd) contDiffAt_snd)).contDiffWithinAt
  exact hG.parametric_integral hU ellBall_compact (Subset.refl _)
    (μ := volume) ellBall_compact.measure_ne_top

end GSQ
