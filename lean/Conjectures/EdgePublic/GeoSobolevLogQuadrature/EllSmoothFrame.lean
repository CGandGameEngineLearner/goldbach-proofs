import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllNormal

noncomputable section
namespace GSQ
open MeasureTheory
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {η h u v : E → ℂ} {w a : E → ℝ}

lemma ellReal_diff (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun z => (a z : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x ha

lemma ellRe_diff (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => (v z).re) x :=
  Complex.reCLM.contDiff.contDiffAt.comp x hv

lemma ellConj_diff (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => conj (v z)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hv

lemma ellDiv_diff (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hv0 : v x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => u z / v z) x := by
  simp only [div_eq_mul_inv]
  exact hu.mul (hv.inv hv0)

lemma ellA_diff (he : ContDiffAt ℝ ∞ η x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => ellA (η z) (v z)) x := by
  simp only [ellA_apply]
  exact hv.add (he.mul (ellConj_diff hv))

lemma ellB_diff (he : ContDiffAt ℝ ∞ η x) (hv : ContDiffAt ℝ ∞ v x)
    (he1 : ‖η x‖ < 1) :
    ContDiffAt ℝ ∞ (fun z => ellB (η z) (v z)) x := by
  simp only [ellB_apply]
  exact ellDiv_diff (hv.sub (he.mul (ellConj_diff hv)))
    (contDiffAt_const.sub (he.mul (ellConj_diff he))) (ell_denom_ne he1)

lemma ellU_diff (he : ContDiffAt ℝ ∞ η x) (hv : ContDiffAt ℝ ∞ v x)
    (he1 : ‖η x‖ < 1) :
    ContDiffAt ℝ ∞ (fun z => ellU (η z) (v z)) x := by
  simp only [ellU_apply]
  exact ellA_diff he (contDiffAt_const.mul (ellB_diff he hv he1))

lemma ellL_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellL (η z) (h z)) x := by
  have hu := ellU_ne he1 hh0
  exact ((hh.norm ℝ hh0).log (norm_ne_zero_iff.mpr hh0)).sub
    (((ellU_diff he hh he1).norm ℝ hu).log (norm_ne_zero_iff.mpr hu))

lemma ellO_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellO (η z) (h z)) x := by
  have hb := ellB_diff he hh he1
  have hne := ellB_ne he1 hh0
  exact ellDiv_diff hb (ellReal_diff (hb.norm ℝ hne))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))

lemma ellShift_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (ha : ContDiffAt ℝ ∞ a x) (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellShift (η z) (h z) (a z)) x :=
  ha.mul ((ellB_diff he hh he1).norm ℝ (ellB_ne he1 hh0))

lemma ellArg_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x)
    (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellArg (η z) (h z) (a z) (v z)) x := by
  have hs := ellReal_diff (ellShift_diff he hh ha he1 hh0)
  exact (ellO_diff he hh he1 hh0).mul (hv.add (contDiffAt_const.mul hs))

lemma ellDirLog_diff (he : ContDiffAt ℝ ∞ η x) (hh : ContDiffAt ℝ ∞ h x)
    (hv : ContDiffAt ℝ ∞ v x) (he1 : ‖η x‖ < 1) (hh0 : h x ≠ 0) (hv0 : v x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ellDirLog (η z) (h z) (v z)) x := by
  have hd := ellDir_arg_ne he1 hh0 hv0
  have ho := ellO_diff he hh he1 hh0
  have hk := ellA_diff he ((ho.mul (contDiffAt_const (c := 1 - Complex.I))).mul hv)
  exact ((hh.norm ℝ hh0).log (norm_ne_zero_iff.mpr hh0)).sub
    ((hk.norm ℝ hd).log (norm_ne_zero_iff.mpr hd))

end GSQ
