import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Local

namespace SFP
noncomputable section
open Filter Topology Finset
open SurfaceCore Polynomial SurfaceCore.Cfg
namespace Chart
variable {W : ℕ → Prop} (S : Chart W)
variable (P : S.Rows)

variable {D : Type*} [CommRing D] [Algebra ℚ D]

lemma crt_restore {n : ℕ} (t c : D) (f g : Fin n → D[X]) (h : ∀ i, (g i).eval t = c)
    (hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j)) :
    ∃ p : D[X], p.eval t = c ∧ ∀ i, f i ∣ p-g i := by
  have he (i : Fin n) : ∃ q, g i - C c = (X - C t)*q :=
    (dvd_iff_isRoot.mpr (by rw [IsRoot,eval_sub,eval_C,h,sub_self]))
  choose q hq using he
  obtain ⟨p,hp⟩ := SubstEx.crt_fin f q hc
  refine ⟨C c + (X-C t)*p,by simp,fun i => ?_⟩
  convert dvd_mul_of_dvd_right (hp i) (X-C t) using 1;linear_combination -hq i

lemma copScalar (i : Fin S.G.n) (c : ℚ) (hc : c ≠ 0) :
    IsCoprime (S.G.fQ i) (C c*S.G.ρ i) := by
  have hn := mul_ne_zero hc (r_ne S.ok i)
  obtain ⟨q,hq⟩ := S.r2 i
  have hu : IsUnit (C (c*rad S.G i)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨-a*C c*q,a*S.G.ρ i,?_⟩
  rw [map_mul] at ha
  linear_combination a*C c*hq + ha

lemma smooth (i : Fin S.G.n) : IsCoprime (S.G.fQ i) (S.cfs P i 3) ∨
    S.cfs P i 4 = 0 ∧ IsCoprime (S.G.fQ i) (S.cfs P i 2) := by
  have he : (P.E:ℚ) ≠ 0 := by exact_mod_cast P.ep.ne'
  have hf := mul_ne_zero he (S.fac_ne i)
  rcases (S.reg i).2.2 with h|⟨h,h'⟩
  · left
    change IsCoprime _ (C ((P.E:ℚ)*S.fac i) * (C (((S.τ i).β/S.η) / scale S.G (S.G.k+1)) * S.G.ρ i))
    rw [← mul_assoc,← map_mul]
    exact S.copScalar i _ (mul_ne_zero hf (div_ne_zero (div_ne_zero h (by exact_mod_cast S.hη.ne')) (S.scale_ne _)))
  · refine Or.inr ⟨by simp [cfs,h],?_⟩
    change IsCoprime _ (C ((P.E:ℚ)*S.fac i) * (C ((S.τ i).α / (rad S.G i * scale S.G S.G.k)) * S.G.ρ i))
    rw [← mul_assoc,← map_mul]
    exact S.copScalar i _ (mul_ne_zero hf (div_ne_zero h' (mul_ne_zero (r_ne S.ok i) (S.scale_ne _))))

lemma lift_eval (t : D) (p : ℚ[X]) :
    (liftRat (baseP D) p).eval t = liftRat (atP t) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,lift_C,lift_C,
      eval_mul,eval_pow]
    have he : (algebraMap ℚ D[X] a).eval t = algebraMap ℚ D a := by
      rw [Polynomial.algebraMap_apply,eval_C]
    rw [he]
    simp [liftRat,baseP,atP]

lemma localPoint (t e x y : D) (i : Fin S.G.n)
    (h : atP t (S.G.fZ i) ∣ S.check P (atP t) i e x y) :
    ∃ u v : D[X], u.eval t = x ∧ v.eval t = y ∧
      baseP D (S.G.fZ i) ∣ S.check P (baseP D) i (C e) u v := by
  let f := baseP D (S.G.fZ i)
  let a := fun j => liftRat (baseP D) (S.cfs P i j)
  let p := checkAt a (C e) (C x) (C y)
  have hpe : p.eval t = S.check P (atP t) i e x y := by
    simp only [p,a,check,checkAt,eval_add,eval_mul,eval_pow,eval_C,lift_eval]
  obtain ⟨d,hd⟩ : f.eval t ∣ p.eval t := hpe.symm ▸ h
  let r := p - f*C d
  have hr : r.eval t = 0 := by simp [r,hd]
  have ht : ∀ j, IsCoprime (S.G.fQ i) (S.cfs P i j) → IsCoprime f (a j) := by
    intro j hj
    have h1 := hj.map (liftRat (baseP D))
    unfold fQ at h1; rw [liftZ] at h1;exact h1
  rcases S.smooth P i with h|⟨h,h'⟩
  · obtain ⟨z,b,hb⟩ := ht 3 h
    refine ⟨C x,C y - b*r,eval_C,by simp [hr],z*r+C d,?_⟩
    change checkAt a (C e) (C x) (C y - b*r) = f*_
    have hdef : p = r + f*C d := by unfold r; ring
    unfold p checkAt at hdef;unfold checkAt
    linear_combination hdef-r*hb
  · obtain ⟨z,b,hb⟩ := ht 2 h'
    have hz : a 4 = 0 := by simp [a,h]
    refine ⟨C x - b*r,C y,by simp [hr],eval_C,z*r+C d,?_⟩
    change checkAt a (C e) (C x - b*r) (C y) = f*_
    have hdef : p = r + f*C d := by unfold r;ring
    unfold p checkAt at hdef;unfold checkAt
    rw [hz] at hdef ⊢
    linear_combination hdef-r*hb

end Chart

end
end SFP
