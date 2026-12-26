import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxSystem

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open SurfaceDigitLength.PD
namespace Sys
variable (S : Sys)

-- Triangular version of SurfaceDigitLength.Poly, with the shear absorbed
-- in the input coefficients.
def uF := cc S.A0 + cc S.B0 * MvPolynomial.X 0
def vF := cc S.A1 + cc S.B1 * MvPolynomial.X 0 + cc S.B2 * MvPolynomial.X 1
def wF := cc S.W0 + cc S.We * eC + cc S.Wx * MvPolynomial.X 0 + cc S.Wy * MvPolynomial.X 1 +
  cc S.Wz * MvPolynomial.X 2
def P := Gp (MvPolynomial.C (S.M : A2)) (cc S.D.K) (cc S.D.a) (cc S.D.b) (cc S.D.c)
  (cc S.D.κ) S.uF S.vF S.wF
def G := MvPolynomial.map (phi S.C S.A) S.P
def val (b e : ℕ) (t : ℤ) (p : Pt) :=
  MvPolynomial.eval₂ (MvPolynomial.eval ![(e:ℤ),(b:ℤ),t]) ![p 0,p 1,p 2] S.G
def cval (T : ℤ) (e : ℕ) (p : Pt) :=
  Gp (S.M:ℤ) (S.D.K.eval T) (S.D.a.eval T) (S.D.b.eval T) (S.D.c.eval T)
    (S.D.κ.eval T) (S.A0.eval T + S.B0.eval T * p 0)
    (S.A1.eval T + S.B1.eval T * p 0 + S.B2.eval T * p 1)
    (S.W0.eval T + S.We.eval T * e + S.Wx.eval T * p 0 + S.Wy.eval T * p 1 + S.Wz.eval T * p 2)
lemma evP_eval (T : ℤ) (e : ℕ) (p : Pt) :
    evP S.P T e (p 0) (p 1) (p 2) = S.cval T e p := by
  unfold evP P
  rw [← MvPolynomial.coe_eval₂Hom, Gp_map]
  simp [uF,vF,wF,cc,eC,eval_iota,cval]
lemma value_eval (b e : ℕ) (t : ℤ) (p : Pt) : S.val b e t p = S.cval (S.T b e t) e p := by
  rw [val,G,eval_map_phi,evP_eval];rfl
lemma ev_link {T : ℤ} {e : ℕ} {w : Word} {p : Pt} (h : S.link T e w p) :
    S.cval T e p = 0 := by
  rw [cval,h.1,h.2.1,h.2.2,Gp_cub,← p_eq,orbAt,SurfaceDigitLength.cub_act,← kappa_eval,sub_self,mul_zero]

lemma td_u : S.uF.totalDegree ≤ 1 := td_add (td_C _ _) (td_lin (td_X 0) _)
lemma td_v : S.vF.totalDegree ≤ 1 :=
  td_add (td_add (td_C _ _) (td_lin (td_X 0) _)) (td_lin (td_X 1) _)
lemma td_w : S.wF.totalDegree ≤ 1 :=
  td_add (td_add (td_add (td_add (td_C _ _) (by
    unfold cc eC; exact (td_mul (td_C _ 0) (td_C _ 1)).trans (by omega)))
    (td_lin (td_X 0) _)) (td_lin (td_X 1) _)) (td_lin (td_X 2) _)
lemma td_le : S.P.totalDegree ≤ 3 := by
  have hu := S.td_u; have hv := S.td_v; have hw := S.td_w
  unfold P Gp cc
  have s2 : ∀ {f : MvPolynomial (Fin 3) A2}, f.totalDegree ≤ 1 → (f ^ 2).totalDegree ≤ 2 :=
    fun h => (MvPolynomial.totalDegree_pow _ _).trans (by omega)
  have k0 : ∀ (x : A2) (n : ℕ),
      ((MvPolynomial.C x) ^ n : MvPolynomial (Fin 3) A2).totalDegree ≤ 0 := by
    intro x n; rw [← map_pow, MvPolynomial.totalDegree_C]
  refine td_sub (td_sub (td_sub (td_sub (td_sub (td_add (td_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (td_mul (k0 _ 2) (s2 hu)).trans (by omega)
  · exact (td_mul (k0 _ 2) (s2 hv)).trans (by omega)
  · exact (s2 hw).trans (by omega)
  · exact (td_mul (td_mul (td_mul (td_mul (td_C _ 0) (td_C _ 0)) hu) hv) hw).trans (by omega)
  · exact (td_mul (td_mul (k0 _ 2) (td_C _ 0)) hu).trans (by omega)
  · exact (td_mul (td_mul (k0 _ 2) (td_C _ 0)) hv).trans (by omega)
  · exact (td_mul (td_mul (td_C _ 0) (td_C _ 0)) hw).trans (by omega)
  · exact (td_mul (k0 _ 2) (td_C _ 0)).trans (by omega)

lemma nonconst {f : MvPolynomial (Fin 3) A2} {x y : Pt} (T : ℤ) (e : ℕ)
    (h : evP f T e (x 0) (x 1) (x 2) ≠ evP f T e (y 0) (y 1) (y 2)) :
    0 < f.totalDegree := by
  by_contra! hn
  have hf := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  apply h
  conv => lhs; unfold evP; rw [hf,MvPolynomial.eval₂_C]
  conv => rhs; unfold evP; rw [hf,MvPolynomial.eval₂_C]

lemma td_ne {f : MvPolynomial (Fin 3) A2} (h : 0 < f.totalDegree) : f ≠ 0 := by
  rintro rfl
  simp at h

set_option maxHeartbeats 1000000 in
lemma degree (hM : 0 < S.M) : S.G.totalDegree = 3 := by
  rw [G,totalDegree_map_phi]
  refine le_antisymm S.td_le ?_
  let T := S.T 0 0 0
  have hu : 0 < S.uF.totalDegree := by
    apply nonconst (x:=![1,0,0]) (y:=![0,0,0]) T 0
    have h : S.B0.eval T ≠ 0 := (S.B0pos _ _ _).ne'
    simp [evP,uF,cc,eval_iota,h]
  have hv : 0 < S.vF.totalDegree := by
    apply nonconst (x:=![0,1,0]) (y:=![0,0,0]) T 0
    have h : S.B2.eval T ≠ 0 := (S.B2pos _ _ _).ne'
    simp [evP,vF,cc,eval_iota,h]
  have hw : 0 < S.wF.totalDegree := by
    apply nonconst (x:=![0,0,1]) (y:=![0,0,0]) T 0
    have h : S.Wz.eval T ≠ 0 := (S.Wzpos _ _ _).ne'
    simp [evP,wF,cc,eC,eval_iota,h]
  let m : MvPolynomial (Fin 3) A2 := MvPolynomial.C (S.M : A2)
  have hm : m ≠ 0 := by simp [m,hM.ne']
  have hk : cc S.D.K ≠ 0 := by
    have h : 6 < S.D.K.eval T := (S.env_good 0 0 0).Kbig
    intro h0
    have hh := congrArg (fun p => evP p T 0 0 0 0) h0
    simp [evP,cc,eval_iota] at hh
    omega
  let f := m * cc S.D.K * S.uF * S.vF * S.wF
  have hf : 3 ≤ f.totalDegree := by
    unfold f
    rw [MvPolynomial.totalDegree_mul_of_isDomain
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hk) (td_ne hu)) (td_ne hv)) (td_ne hw),
      MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero (mul_ne_zero hm hk) (td_ne hu)) (td_ne hv),
      MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hm hk) (td_ne hu)]
    omega
  have hrem : (S.P + f).totalDegree ≤ 2 := by
    rw [show S.P + f = m^2 * S.uF^2 + m^2 * S.vF^2 + S.wF^2 - m^2 * cc S.D.a * S.uF
        - m^2 * cc S.D.b * S.vF - m * cc S.D.c * S.wF - m^2 * cc S.D.κ by
      unfold P Gp f m;ring]
    have s2 : ∀ {g : MvPolynomial (Fin 3) A2}, g.totalDegree ≤ 1 → (g ^ 2).totalDegree ≤ 2 :=
      fun h => (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    have hm2 : (m^2).totalDegree ≤ 0 := by unfold m;rw [← map_pow,MvPolynomial.totalDegree_C]
    refine td_sub (td_sub (td_sub (td_sub (td_add (td_add ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact td_mul hm2 (s2 S.td_u)
    · exact td_mul hm2 (s2 S.td_v)
    · exact s2 S.td_w
    · exact (td_mul (td_mul hm2 (td_C _ 0)) S.td_u).trans (by omega)
    · exact (td_mul (td_mul hm2 (td_C _ 0)) S.td_v).trans (by omega)
    · exact (td_mul (td_mul (td_C _ 0) (td_C _ 0)) S.td_w).trans (by omega)
    · exact (td_mul hm2 (td_C _ 0)).trans (by omega)
  by_contra! h
  have hh := td_sub hrem (show S.P.totalDegree ≤ 2 by omega)
  rw [add_sub_cancel_left] at hh
  omega

end Sys

end
end SFD
