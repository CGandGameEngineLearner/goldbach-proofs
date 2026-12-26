import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Bridge

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

abbrev baseP (D : Type*) [CommRing D] := Polynomial.mapRingHom (Int.castRingHom D)
abbrev atP {D : Type*} [CommRing D] (t : D) := (evalRingHom t).comp (baseP D)

lemma rem_eval {D : Type*} [CommRing D] (t e : D) (x y : D[X]) :
    (S.remQ P (baseP D) (C e) x y).eval t =
    S.remQ P (atP t) e (x.eval t) (y.eval t) := by
  simp only [remQ,probe,sumRow,atP,RingHom.comp_apply,coe_evalRingHom,eval_mul,eval_pow,
    eval_add,eval_sub,eval_C,eval_natCast]

end Chart

namespace Frame
open Chart
variable (A : Frame)
instance : Algebra ℚ A.R := ((algebraMap A.K A.R).comp (algebraMap ℚ A.K)).toAlgebra

lemma eval_res {t z : A.R} (h : A.res t = A.res z) (p : A.R[X]) :
    A.res (p.eval t) = A.res (p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add,eval_add,map_add,map_add,hp,hq]
  | monomial i a => simp only [eval_monomial,map_mul,map_pow,h]

lemma u2 : IsUnit (2:A.R) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map (algebraMap ℚ A.R)

variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
structure Ready (t : A.R) (n : Fin 3 → A.R) (x y : A.R[X]) : Prop where
  st : S.state (atP t) n
  nz : atP t S.G.F ≠ 0
  approx : S.app (atP t) n (x.eval t) (y.eval t)

lemma high_xy (t z : A.R) (ht : A.res t = A.res z) (nt : atP t S.G.F ≠ 0)
    (nz : atP z S.G.F ≠ 0) (j : ℕ) (hj : j < S.G.m) (x : A.R[X]) (u v : A.R)
    (he : A.res (atP t S.G.F^j*u) = A.res (atP z S.G.F^j*v))
    (hu : atP t S.G.F ^ S.G.m ∣ atP t S.G.F ^ j * u - atP t S.G.F ^ j * x.eval t)
    (hv : atP z S.G.F ^ S.G.m ∣ atP z S.G.F ^ j * v - atP z S.G.F ^ j * x.eval z) :
    A.res u = A.res v := by
  rw [← mul_sub] at hu hv
  have hf := A.eval_res ht (baseP A.R S.G.F)
  change A.res (atP t S.G.F) = A.res (atP z S.G.F) at hf
  have hm := m_ge S.G
  rw [show S.G.m = S.G.m-1+1 by omega] at hu hv
  have h := A.highQuot hf (show A.res (atP t S.G.F^j) = A.res (atP z S.G.F^j) by rw [map_pow,map_pow,hf])
    nt nz (pow_dvd_pow _ (by omega : j ≤ S.G.m-1)) (pow_dvd_pow _ (by omega)) hu hv
    (by rw [mul_sub,mul_sub,map_sub,map_sub,he]
        simp only [map_mul,map_pow,hf,A.eval_res ht x])
  rwa [map_sub,map_sub,A.eval_res ht,sub_left_inj] at h

end Frame

end
end SFP
