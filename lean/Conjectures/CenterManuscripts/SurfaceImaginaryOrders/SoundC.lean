import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.GrowC
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.LiftC2
import Conjectures.CenterManuscripts.SurfaceDigitLength.SecFinal

/-!
Soundness of the sheared cubic of `SurfaceDigitLength` at one complex parameter `T` in the
maximal order of an imaginary quadratic field, under explicit inequalities `BigC` at `T`.
-/

namespace SIO

open SurfaceCore SurfaceDigitLength Polynomial

/-- Complex evaluation of a polynomial with coefficients in `ℤ[T, e]`. -/
noncomputable def evPC (P : MvPolynomial (Fin 3) A2) (T : ℂ) (e : ℕ) (x y z : ℂ) : ℂ :=
  MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![T, (e : ℂ)]) ![x, y, z] P

lemma eval_iotaC (p : Polynomial ℤ) (T : ℂ) (e : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![T, (e : ℂ)] (iota p) = ev p T := by
  change MvPolynomial.aeval ![T, (e : ℂ)] (iota p) = ev p T
  rw [iota, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

lemma ev_neg (p : Polynomial ℤ) (T : ℂ) : ev (-p) T = - ev p T := by simp [ev]

variable {D : Data}

/-- The numerator of the third coordinate, complex version. -/
noncomputable def wnumC (X : Aux D) (T : ℂ) (e : ℕ) (x y z : ℂ) : ℂ :=
  ev X.W0 T + ev X.We T * e + ev X.Wx T * x + ev X.Wy T * y
    + ev X.Wz T * (z - T ^ X.d * (1 + e + x + y))

lemma evPC_pd (X : Aux D) (T : ℂ) (e : ℕ) (x y z : ℂ) :
    evPC (pdOf X).P T e x y z = Gp (X.M : ℂ) (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T)
      (ev D.κ T) (ev D.α T + ev D.cX T * x) (ev D.β T + ev D.cY T * y) (wnumC X T e x y z) := by
  unfold evPC PD.P
  rw [← MvPolynomial.coe_eval₂Hom, Gp_map]
  simp [PD.uF, PD.vF, PD.wF, PD.zF, PD.cc, PD.eC, eval_iotaC, wnumC, pdOf, ev_pow, ev_X]

/-- Compatibility of the integral forms `X` with the lift data `L`. -/
structure Compat (D : Data) (X : Aux D) (L : LiftHyp D) : Prop where
  M_eq : X.M = L.M
  W0_eq : X.W0 = Polynomial.C (X.M : ℤ) * D.γ + D.S * L.g0
  We_eq : X.We = D.S * L.ge
  Wx_eq : X.Wx = D.S * L.FX * L.gx
  Wy_eq : X.Wy = D.S * L.FY * L.gy
  Wz_eq : X.Wz = D.S * L.H

/-- Coefficients of the identity `den z = c1 U + c2 V + c3 W + c4a + e c4b`. -/
noncomputable def pc1 (X : Aux D) : Polynomial ℤ := D.cY * (X.Wz * Polynomial.X ^ X.d - X.Wx)
noncomputable def pc2 (X : Aux D) : Polynomial ℤ := D.cX * (X.Wz * Polynomial.X ^ X.d - X.Wy)
noncomputable def pc3 (X : Aux D) : Polynomial ℤ := Polynomial.C (X.M : ℤ) * D.cX * D.cY
noncomputable def pc4a (X : Aux D) : Polynomial ℤ :=
  -(D.cX * D.cY * X.W0) + D.cY * X.Wx * D.α + D.cX * X.Wy * D.β
    + X.Wz * Polynomial.X ^ X.d * (D.cX * D.cY - D.cY * D.α - D.cX * D.β)
noncomputable def pc4b (X : Aux D) : Polynomial ℤ :=
  -(D.cX * D.cY * X.We) + X.Wz * Polynomial.X ^ X.d * (D.cX * D.cY)
noncomputable def pden (X : Aux D) : Polynomial ℤ := D.cX * D.cY * X.Wz

lemma den_identity (X : Aux D) (T : ℂ) (e : ℕ) (x y z U V W : ℂ)
    (hU : U = ev D.α T + ev D.cX T * x) (hV : V = ev D.β T + ev D.cY T * y)
    (hW : wnumC X T e x y z = (X.M : ℂ) * W) :
    ev (pden X) T * z = ev (pc1 X) T * U + ev (pc2 X) T * V + ev (pc3 X) T * W
      + (ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T) := by
  simp only [pden, pc1, pc2, pc3, pc4a, pc4b, ev_mul, ev_add, ev_sub, ev_pow, ev_X, ev_C,
    ev_neg, Int.cast_natCast]
  simp only [wnumC] at hW
  rw [hU, hV]
  linear_combination ev D.cX T * ev D.cY T * hW

/-- Everything needed at one complex parameter. -/
structure BigC (D : Data) (X : Aux D) (C2 : ℕ) (T : ℂ) : Prop where
  T1 : 1 ≤ ‖T‖
  pos0 : 1 ≤ ‖ev D.α T‖
  pos1 : 1 ≤ ‖ev D.β T‖
  pos2 : 1 ≤ ‖ev (D.γ + D.S) T‖
  d1 : 15 * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) ^ 2
    + 3 * (1 + ‖ev D.a T‖ + ‖ev D.b T‖ + ‖ev D.c T‖)
      * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) < ‖ev D.K T‖
  d2 : 15 * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) ^ 2
    + 3 * (‖ev D.a T‖ + ‖ev D.b T‖) * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖)
      < ‖ev D.c T‖
  d3 : 15 * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) ^ 2
    + 3 * ‖ev D.a T‖ * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) < ‖ev D.b T‖
  d4 : 4 * ((1 + ‖ev D.a T‖ + ‖ev D.b T‖ + ‖ev D.c T‖)
    + (3 * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) ^ 2
      + (1 + ‖ev D.a T‖ + ‖ev D.b T‖ + ‖ev D.c T‖)
        * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖))) ≤ ‖ev D.K T‖
  d5 : 288 + 144 * (1 + ‖ev D.a T‖ + ‖ev D.b T‖ + ‖ev D.c T‖)
    + 144 * ‖ev D.K T‖ * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖)
    + 144 * (3 * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖) ^ 2
      + (1 + ‖ev D.a T‖ + ‖ev D.b T‖ + ‖ev D.c T‖)
        * (‖ev D.α T‖ * ‖ev D.β T‖ * ‖ev (D.γ + D.S) T‖)) < ‖ev D.K T‖ ^ 2
  ne0 : ev D.α T ≠ 0
  ne1 : ev D.β T ≠ 0
  ne2 : ev D.γ T ≠ 0
  lt0 : ‖(X.M : ℂ) * ev D.α T‖ < ‖ev D.S T‖
  lt1 : ‖(X.M : ℂ) * ev D.β T‖ < ‖ev D.S T‖
  lt2 : ‖(X.M : ℂ) * ev D.γ T‖ < ‖ev D.S T‖
  gbig : 1 + ‖ev D.a T‖ + ‖ev D.b T‖ + ‖ev D.c T‖ + ‖ev D.α T‖ + ‖ev D.β T‖
    + ‖ev (D.γ + D.S) T‖ ≤ ‖ev D.K T‖ / 2
  gT : ‖T‖ ≤ ‖ev D.K T‖ / 2
  g31 : 1 / 2 ≤ ‖ev (pc1 X) T‖
  g32 : 1 / 2 ≤ ‖ev (pc2 X) T‖
  g33 : 1 / 2 ≤ ‖ev (pc3 X) T‖
  g4 : 8 * (‖ev (pc1 X) T‖ + ‖ev (pc2 X) T‖ + ‖ev (pc3 X) T‖) ≤ ‖ev D.K T‖ / 2
  g5 : 8 * (‖ev (pc4a X) T‖ + ‖T‖ * ‖ev (pc4b X) T‖) ≤ ‖ev D.K T‖ / 2
  g6 : 4 * ‖ev (pden X) T‖ ≤ ‖T‖ ^ C2
  g7 : ev (pden X) T ≠ 0

/-- The seed at a complex parameter. -/
noncomputable def seedC (D : Data) (T : ℂ) : Fin 3 → ℂ := fun i => ev (D.seed i) T

lemma seedC_val (T : ℂ) : seedC D T = ![ev D.α T, ev D.β T, ev (D.γ + D.S) T] := by
  funext i; fin_cases i <;> simp [seedC, Data.seed]

lemma orbC (w : List (Fin 3)) (T : ℂ) :
    (fun i => ev (D.orb w i) T) = act (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) w (seedC D T) :=
  act_map (Polynomial.aeval T).toRingHom D.K D.a D.b D.c w D.seed

lemma kappaC (T : ℂ) :
    ev D.κ T = cub (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) (seedC D T) := by
  rw [seedC_val]
  simp [Data.κ, cub, Data.seed, ev_add, ev_sub, ev_mul, ev_pow]

end SIO
