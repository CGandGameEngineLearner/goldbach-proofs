import Conjectures.CenterManuscripts.PlaneMazurBound.Dyadic31
import Conjectures.CenterManuscripts.PlaneMazurBound.Squares31

noncomputable section
namespace Level31
open Polynomial
open Level23 (E join_roots change_d)

theorem all_squares (W V : ℚ[X]) (hw : W.natDegree = 2) (hv : W ∣ F-V^2) :
    ∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ F ∣ s^2-C d*W := by
  obtain ⟨a,b,c,k,hk,hp,_,hn,hab⟩ := integral_descent W V hw hv
  obtain ⟨hnm,hsm⟩ := norm_both hw hv hk hp
  obtain ⟨d,hd,hs,ht⟩ := X31.common_squares a b c hn (hab false) (hab true) hnm hsm
  have hx : ix * liftK X31.α = 1 := ix_inv
  obtain ⟨p,hp'⟩ := root_mod gen_ix hx hp d hs
  obtain ⟨q,hq⟩ := root_mod gen_iy iy_inv hp d ht
  obtain ⟨s,he⟩ := join_roots coprime_ab hp' hq
  exact change_d (mul_ne_zero (Int.cast_ne_zero.mpr hd) hk) he

end Level31
end

namespace PlaneReduction

theorem no_thirtyone (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) : addOrderOf P ≠ 31 := by
  intro he
  obtain ⟨x,y,hx,hv,hy⟩ := Plane31.reduction E P he
  exact Level31.no_point x y hx hv hy Level31.all_squares Level31.half_special

end PlaneReduction
