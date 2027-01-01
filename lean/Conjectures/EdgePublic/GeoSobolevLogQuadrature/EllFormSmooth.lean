import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllExpand

noncomputable section
namespace GSQ
open scoped ContDiff

lemma ellForm_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ξ h u : E → ℂ} {w a s χ : E → ℝ} {f : E → ℂ → ℝ}
    {c₀ c₁ c₂ c₃ c₄ c₅ : E → ℝ}
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U) (hξ : ContDiffOn ℝ ∞ ξ U)
    (hh : ContDiffOn ℝ ∞ h U) (hu : ContDiffOn ℝ ∞ u U)
    (hw : ContDiffOn ℝ ∞ w U) (ha : ContDiffOn ℝ ∞ a U) (hχ : ContDiffOn ℝ ∞ χ U)
    (he1 : ∀ x ∈ U, ‖(s x:ℂ)*ξ x‖ < 1) (hh0 : ∀ x ∈ U, h x ≠ 0)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z))
    (h0 : ContDiffOn ℝ ∞ c₀ U) (h1 : ContDiffOn ℝ ∞ c₁ U)
    (h2 : ContDiffOn ℝ ∞ c₂ U) (h3 : ContDiffOn ℝ ∞ c₃ U)
    (h4 : ContDiffOn ℝ ∞ c₄ U) (h5 : ContDiffOn ℝ ∞ c₅ U) :
    ContDiffOn ℝ ∞ (fun x => ellForm (s x) (ξ x) (h x) (u x) (w x) (a x) (f x) (χ x)
      (c₀ x) (c₁ x) (c₂ x) (c₃ x) (c₄ x) (c₅ x)) U := by
  have he : ContDiffOn ℝ ∞ (fun x => (s x : ℂ) * ξ x) U := by
    intro x hx
    have ht := hU.mem_nhds hx
    exact ((ellReal_diff (hs.contDiffAt ht)).mul (hξ.contDiffAt ht)).contDiffWithinAt
  have hJ := ellJMean_on hU he hh hu hw ha he1 hh0 hf
  have hD := ellDMean_on hU he hh hu hw ha he1 hh0 hf
  have hM := ellMain_on hU he hu hw hf
  have hR := ellRise_on hU he hu hw hf
  have hS : ContDiffOn ℝ ∞ (fun x => spin (ξ x) (h x)) U := by
    intro x hx
    have ht := hU.mem_nhds hx
    exact (spin_diff (hξ.contDiffAt ht) (hh.contDiffAt ht) (hh0 x hx)).contDiffWithinAt
  have hQ : ContDiffOn ℝ ∞ (fun x => spinRem (s x) (ξ x) (h x)) U := by
    intro x hx
    have ht := hU.mem_nhds hx
    exact (spinRem_diff (hs.contDiffAt ht) (hξ.contDiffAt ht) (hh.contDiffAt ht)
      (he1 x hx) (hh0 x hx)).contDiffWithinAt
  have hF : ContDiffOn ℝ ∞ (fun x => f x (u x)) U := by
    intro x hx
    have hv := contDiffAt_id.prodMk (hu.contDiffAt (hU.mem_nhds hx))
    exact ((hf x hx (u x)).comp x (f := fun z => (z,u z)) hv).contDiffWithinAt
  have r0 := h0.mul ((hM.sub (ha.mul hJ)).mul hQ)
  have r1 := h1.mul (hR.mul hS)
  have r2 := h2.mul (hJ.mul hS)
  have r3 := h3.mul (((contDiffOn_const (c := 1)).sub hχ).mul
    ((hF.mul (contDiffOn_const (c := ellMassG))).mul hS))
  exact ((((r0.add r1).add r2).add r3).add (h4.mul hJ)).add (h5.mul hD)

end GSQ
