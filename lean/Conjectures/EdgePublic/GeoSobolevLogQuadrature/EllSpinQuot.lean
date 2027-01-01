import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinDeriv

noncomputable section
namespace GSQ
open Set MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set (ℝ × E)} {f : ℝ × E → ℝ}

def ellQuot (g : ℝ × E → ℝ) (x : ℝ × E) : ℝ :=
  ∫ l in Icc (0:ℝ) 1, fderiv ℝ g (l*x.1,x.2) (1,0)

def ellStar (U : Set (ℝ × E)) : Prop :=
  ∀ x ∈ U, ∀ l ∈ Icc (0:ℝ) 1, (l*x.1,x.2) ∈ U

lemma ellQuot_on (hU : IsOpen U) (hs : ellStar U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (ellQuot f) U := by
  let g := fun (x : ℝ × E) (l : ℝ) => fderiv ℝ f (l*x.1,x.2) (1,0)
  have hg : ContDiffOn ℝ ∞ g.uncurry (U ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨x,l⟩ ⟨hx,hl⟩
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have h1 : ContDiffAt ℝ ∞ (fun z : (ℝ × E) × ℝ => (z.2*z.1.1,z.1.2)) (x,l) :=
      by fun_prop
    have h2 := (hd.contDiffAt (hU.mem_nhds (hs x hx l hl))).comp (x,l) h1
    exact (h2.clm_apply (contDiffAt_const (c := ((1:ℝ),(0:E))))).contDiffWithinAt
  exact hg.parametric_integral hU isCompact_Icc (Subset.refl _)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma ellQuot_mul (hU : IsOpen U) (hs : ellStar U) (hf : ContDiffOn ℝ ∞ f U)
    {x : ℝ × E} (hx : x ∈ U) :
    f x - f (0,x.2) = x.1 * ellQuot f x := by
  let g := fun l : ℝ => fderiv ℝ f (l*x.1,x.2) (1,0)
  have hd (l : ℝ) (hl : l ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (t*x.1,x.2)) (x.1 * g l) l := by
    rw [uIcc_of_le zero_le_one] at hl
    have hf' := (hf.contDiffAt (hU.mem_nhds (hs x hx l hl))).differentiableAt (by simp)
    have he : HasDerivAt (fun t : ℝ => (t*x.1,x.2)) (x.1 • ((1:ℝ),(0:E))) l := by
      simpa using ((hasDerivAt_id' l).mul_const x.1).prodMk (hasDerivAt_const l x.2)
    have h := hf'.hasFDerivAt.comp_hasDerivAt l he
    rw [map_smul,smul_eq_mul] at h
    exact h
  have hcont : ContinuousOn (fun l => x.1 * g l) (Icc (0:ℝ) 1) := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have h2 := h1.continuousOn.comp (f := fun t : ℝ => (t*x.1,x.2))
      (s := Icc (0:ℝ) 1) (by fun_prop) (hs x hx)
    exact continuousOn_const.mul (h2.clm_apply continuousOn_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul,one_mul,zero_mul] at hi
  exact hi.symm

lemma ellQuot_zero (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {y : E} (hy : (0,y) ∈ U) :
    HasDerivAt (fun s => f (s,y)) (ellQuot f (0,y)) 0 := by
  have h := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have he : HasDerivAt (fun t : ℝ => (t,y)) (1,(0:E)) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 y)
  have hh := h.hasFDerivAt.comp_hasDerivAt 0 he
  simp [ellQuot,Real.volume_real_Icc]
  exact hh

end GSQ
