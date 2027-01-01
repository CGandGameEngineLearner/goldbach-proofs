import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllParam

noncomputable section
namespace GSQ
open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {η u : E → ℂ} {w : E → ℝ} {f : E → ℂ → ℝ}

def ellRise (η u : ℂ) (w : ℝ) (f : ℂ → ℝ) : ℝ :=
  ellMean (fun r => ellMain η u r f) 0 w

lemma ellMean_on (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    {F : E → ℝ → ℝ} (hF : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ F.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellMean (F x) 0 (w x)) U := by
  let G : E → ℝ → ℝ := fun x l => deriv (F x) (0 + l * w x)
  have hG : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨x,l⟩ ⟨hx,_⟩
    let g : E × ℝ → ℝ := fun t => 0 + t.2 * w t.1
    have hg : ContDiffAt ℝ ∞ g (x,l) :=
      contDiffAt_const.add (contDiffAt_snd.mul (ellFirst_diff (hw.contDiffAt (hU.mem_nhds hx)) l))
    have hc : ContDiffAt ℝ ∞ (fun t : E × ℝ => F t.1).uncurry ((x,l),g (x,l)) := by
      have hp : ContDiffAt ℝ ∞ (fun t : (E × ℝ) × ℝ => (t.1.1,t.2)) ((x,l),g (x,l)) := by
        fun_prop
      exact (hF x hx (g (x,l))).comp ((x,l),g (x,l)) (f := fun t : (E × ℝ) × ℝ => (t.1.1,t.2)) hp
    have hd := hc.fderiv hg (by simp)
    exact (hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).contDiffWithinAt
  exact hG.parametric_integral hU isCompact_Icc (Subset.refl _)
    (μ := volume) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma ellRise_on (hU : IsOpen U) (he : ContDiffOn ℝ ∞ η U)
    (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellRise (η x) (u x) (w x) (f x)) U := by
  refine ellMean_on hU hw (F := fun x r => ellMain (η x) (u x) r (f x)) ?_
  have hprod : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fun x : E × ℝ => η x.1) (U ×ˢ univ) :=
    he.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have h2 : ContDiffOn ℝ ∞ (fun x : E × ℝ => u x.1) (U ×ˢ univ) :=
    hu.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hh := ellMain_on hprod h1 h2 contDiff_snd.contDiffOn
    (f := fun t => f t.1) (fun t ht => ellFamily_fst (hf t.1 ht.1) t.2)
  intro x hx r
  exact hh.contDiffAt (hprod.mem_nhds (show (x,r) ∈ U ×ˢ univ from ⟨hx, trivial⟩))

lemma ellMain_zero (η u : ℂ) (f : ℂ → ℝ) :
    ellMain η u 0 f = f u * ellMassG := by
  simp only [ellMain, ellEval, Complex.ofReal_zero, zero_mul, add_zero, integral_const_mul, ellMassG]

lemma ellMain_expand (η u : ℂ) (w : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ellMain η u w f = f u * ellMassG + w * ellRise η u w f := by
  have hs : ContDiff ℝ ∞ (fun r => ellMain η u r f) := by
    apply contDiffOn_univ.mp
    refine ellMain_on isOpen_univ (η := fun _ => η) (u := fun _ => u) (w := id)
      contDiffOn_const contDiffOn_const contDiffOn_id (f := fun _ => f) ?_
    exact fun _ _ _ => (hf.comp contDiff_snd).contDiffAt
  have hh := ellMean_mul hs 0 w
  simp only [zero_add, ellMain_zero] at hh
  exact (sub_eq_iff_eq_add'.mp hh)

end GSQ
