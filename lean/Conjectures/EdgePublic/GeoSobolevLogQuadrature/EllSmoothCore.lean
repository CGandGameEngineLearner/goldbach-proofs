import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSmoothFrame

noncomputable section
namespace GSQ
open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {η h u v : E → ℂ} {w a : E → ℝ} {Z : E → EllVar}

lemma ellSlope_diff (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => ellSlope (a z) (v z)) x := by
  have h := ellSlope_smooth.contDiffAt.comp x (ha.prodMk hv)
  simp only [Function.comp_def] at h
  exact h

lemma ellFactor_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (ha : ContDiffAt ℝ ∞ a x) (hz : ContDiffAt ℝ ∞ Z x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellFactor (η z) (h z) (a z) (Z z)) x := by
  have hb := (ellB_diff he hh he1).norm ℝ (ellB_ne he1 hh0)
  have hv : ContDiffAt ℝ ∞ (fun z => (Z z).1) x := contDiffAt_fst.comp x hz
  have hd := ellSlope_diff (ellShift_diff he hh ha he1 hh0) hv
  exact (contDiffAt_const.mul hb).mul hd

lemma ellJ_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (ha : ContDiffAt ℝ ∞ a x) (hz : ContDiffAt ℝ ∞ Z x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellJ (η z) (h z) (a z) (Z z)) x := by
  have hv : ContDiffAt ℝ ∞ (fun z => (Z z).1) x := contDiffAt_fst.comp x hz
  exact (ellFactor_diff he hh ha hz he1 hh0).mul (ellRe_diff hv)

lemma ellD_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (ha : ContDiffAt ℝ ∞ a x) (hz : ContDiffAt ℝ ∞ Z x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) (hz0 : (Z x).2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellD (η z) (h z) (a z) (Z z)) x := by
  have hv : ContDiffAt ℝ ∞ (fun z => (Z z).2.1) x := by fun_prop
  have hm : ContDiffAt ℝ ∞ (fun z => (Z z).2.2) x := by fun_prop
  have h1 := ellJ_diff he hh ha hz he1 hh0
  have h2 := ellDirLog_diff he hh hv he1 hh0 hz0
  have h3 := ellFactor_diff he hh ha hz he1 hh0
  exact (h1.mul h2).sub (h3.mul (hm.mul (ellRe_diff hv)))

lemma ellEval_diff (he : ContDiffAt ℝ ∞ η x) (hu : ContDiffAt ℝ ∞ u x)
    (hw : ContDiffAt ℝ ∞ w x) (hv : ContDiffAt ℝ ∞ v x)
    {f : E → ℂ → ℝ} (hf : ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffAt ℝ ∞ (fun z => ellEval (η z) (u z) (w z) (f z) (v z)) x := by
  have hp : ContDiffAt ℝ ∞ (fun z => u z + w z * ellA (η z) (v z)) x :=
    hu.add ((ellReal_diff hw).mul (ellA_diff he hv))
  exact (hf _).comp x (contDiffAt_id.prodMk hp)

lemma ellProfile_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (hu : ContDiffAt ℝ ∞ u x) (hw : ContDiffAt ℝ ∞ w x)
    (ha : ContDiffAt ℝ ∞ a x) (hz : ContDiffAt ℝ ∞ Z x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0)
    {f : E → ℂ → ℝ} (hf : ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffAt ℝ ∞ (fun z => ellProfile (η z) (h z) (u z) (w z) (a z) (f z) (Z z)) x := by
  have hv : ContDiffAt ℝ ∞ (fun z => (Z z).1) x := contDiffAt_fst.comp x hz
  exact ellEval_diff he hu hw (ellArg_diff he hh ha hv he1 hh0) hf

lemma ellFamily_fst {f : E → ℂ → ℝ} (hf : ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ∀ z, ContDiffAt ℝ ∞ (fun t : E × V => f t.1).uncurry ((x,v),z) := by
  intro z
  have h1 : ContDiffAt ℝ ∞ (fun t : (E × V) × ℂ => (t.1.1,t.2)) ((x,v),z) := by
    fun_prop
  exact (hf z).comp ((x,v),z) (f := fun t : (E × V) × ℂ => (t.1.1,t.2)) h1

end GSQ
