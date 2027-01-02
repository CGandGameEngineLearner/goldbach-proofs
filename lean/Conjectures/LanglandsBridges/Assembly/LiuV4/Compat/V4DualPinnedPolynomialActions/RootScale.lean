-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.RootScale in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob cf51f2f4e986b0cfafb20da30c710ec3824de801.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.IsoRoots

namespace PinLines
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
  {T : TorusChart r G} {a : Weight r} {u : K → MatGroup n K}

theorem rescale (hu : RootMap T G a u) {c : K} (hc : c ≠ 0) :
    RootMap T G a (fun s => u (c*s)) := by
  obtain ⟨ha,h0,hm,hin,hp,⟨P,hP⟩,he⟩ := hu
  refine ⟨ha,by simpa only [mul_zero] using h0,?_,fun s => hin _,?_,?_,?_⟩
  · intro s t
    simp only [mul_add,hm]
  · intro i j
    obtain ⟨p,h⟩ := hp i j
    refine ⟨p.comp (Polynomial.C c * Polynomial.X),fun s => ?_⟩
    rw [h,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  · refine ⟨MvPolynomial.C c⁻¹ * P,fun s => ?_⟩
    rw [map_mul,MvPolynomial.eval_C,hP,inv_mul_cancel_left₀ hc]
  · intro t s
    rw [he,mul_left_comm]
end PinLines
