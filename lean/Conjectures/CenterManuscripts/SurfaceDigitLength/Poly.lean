import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Statement
import Conjectures.CenterManuscripts.SurfaceDigitLength.Core

/-!
The sheared cubic (manuscript (shear25)) with coefficients in `ℤ[T, e]`, its evaluation,
its total degree, integrality of the third coordinate, and evaluation of orbits.
-/

namespace SurfaceDigitLength

open SurfaceCore

/-- The coefficient ring `ℤ[T, e]`. -/
abbrev A2 := MvPolynomial (Fin 2) ℤ

/-- `ℤ[T] → ℤ[T, e]`. -/
noncomputable def iota : Polynomial ℤ →ₐ[ℤ] A2 := Polynomial.aeval (MvPolynomial.X 0)

lemma eval_iota (p : Polynomial ℤ) (T e : ℤ) : MvPolynomial.eval ![T, e] (iota p) = p.eval T := by
  change MvPolynomial.aeval ![T, e] (iota p) = p.eval T
  rw [iota, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  simp [Polynomial.coe_aeval_eq_eval]

/-- The scaled cubic `M^2 f(u, v, w / M) - M^2 κ`, written without division. -/
def Gp {R : Type*} [CommRing R] (m k a b c κ u v w : R) : R :=
  m ^ 2 * u ^ 2 + m ^ 2 * v ^ 2 + w ^ 2 - m * k * u * v * w - m ^ 2 * a * u - m ^ 2 * b * v
    - m * c * w - m ^ 2 * κ

lemma Gp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m k a b c κ u v w : R) :
    f (Gp m k a b c κ u v w) = Gp (f m) (f k) (f a) (f b) (f c) (f κ) (f u) (f v) (f w) := by
  simp [Gp, map_sub, map_add, map_mul, map_pow]

lemma Gp_cub {R : Type*} [CommRing R] (m k a b c κ u v r : R) :
    Gp m k a b c κ u v (m * r) = m ^ 2 * (cub k a b c ![u, v, r] - κ) := by
  simp [Gp, cub]; ring

/-- Data of the sheared polynomial. -/
structure PD where
  M : ℤ
  K : Polynomial ℤ
  a : Polynomial ℤ
  b : Polynomial ℤ
  c : Polynomial ℤ
  κ : Polynomial ℤ
  α : Polynomial ℤ
  β : Polynomial ℤ
  cX : Polynomial ℤ
  cY : Polynomial ℤ
  W0 : Polynomial ℤ
  We : Polynomial ℤ
  Wx : Polynomial ℤ
  Wy : Polynomial ℤ
  Wz : Polynomial ℤ
  d : ℕ

namespace PD

variable (Q : PD)

noncomputable section

/-- Constant coefficient. -/
def cc (p : Polynomial ℤ) : MvPolynomial (Fin 3) A2 := MvPolynomial.C (iota p)

/-- The input `e` as a coefficient. -/
def eC : MvPolynomial (Fin 3) A2 := MvPolynomial.C (MvPolynomial.X 1)

def uF : MvPolynomial (Fin 3) A2 := cc Q.α + cc Q.cX * MvPolynomial.X 0
def vF : MvPolynomial (Fin 3) A2 := cc Q.β + cc Q.cY * MvPolynomial.X 1
def zF : MvPolynomial (Fin 3) A2 :=
  MvPolynomial.X 2 - cc (Polynomial.X ^ Q.d) * (1 + eC + MvPolynomial.X 0 + MvPolynomial.X 1)
def wF : MvPolynomial (Fin 3) A2 :=
  cc Q.W0 + cc Q.We * eC + cc Q.Wx * MvPolynomial.X 0 + cc Q.Wy * MvPolynomial.X 1 + cc Q.Wz * Q.zF

/-- The sheared cubic. -/
def P : MvPolynomial (Fin 3) A2 :=
  Gp (MvPolynomial.C (Q.M : A2)) (cc Q.K) (cc Q.a) (cc Q.b) (cc Q.c) (cc Q.κ) Q.uF Q.vF Q.wF

/-- The integer value of the third coordinate numerator. -/
def wv (T e x y z : ℤ) : ℤ :=
  Q.W0.eval T + Q.We.eval T * e + Q.Wx.eval T * x + Q.Wy.eval T * y
    + Q.Wz.eval T * (z - T ^ Q.d * (1 + e + x + y))

lemma evP_P (T e x y z : ℤ) :
    evP Q.P T e x y z = Gp Q.M (Q.K.eval T) (Q.a.eval T) (Q.b.eval T) (Q.c.eval T) (Q.κ.eval T)
      (Q.α.eval T + Q.cX.eval T * x) (Q.β.eval T + Q.cY.eval T * y) (Q.wv T e x y z) := by
  unfold evP P
  rw [← MvPolynomial.coe_eval₂Hom, Gp_map]
  simp [uF, vF, wF, zF, cc, eC, eval_iota, wv]

/-! Total degree. -/

lemma td_cc (p : Polynomial ℤ) : (cc p).totalDegree = 0 := MvPolynomial.totalDegree_C _

lemma td_lin {u : MvPolynomial (Fin 3) A2} (h : u.totalDegree ≤ 1) (k : A2) :
    (MvPolynomial.C k * u).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega)

lemma td_X (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) A2).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

lemma td_add {u v : MvPolynomial (Fin 3) A2} {n : ℕ} (hu : u.totalDegree ≤ n)
    (hv : v.totalDegree ≤ n) : (u + v).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le hu hv)

lemma td_sub {u v : MvPolynomial (Fin 3) A2} {n : ℕ} (hu : u.totalDegree ≤ n)
    (hv : v.totalDegree ≤ n) : (u - v).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le hu hv)

lemma td_mul {u v : MvPolynomial (Fin 3) A2} {m n : ℕ} (hu : u.totalDegree ≤ m)
    (hv : v.totalDegree ≤ n) : (u * v).totalDegree ≤ m + n :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hu hv)

lemma td_C (k : A2) (n : ℕ) : (MvPolynomial.C k : MvPolynomial (Fin 3) A2).totalDegree ≤ n := by
  rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _

lemma td_u : Q.uF.totalDegree ≤ 1 := td_add (td_C _ _) (td_lin (td_X 0) _)
lemma td_v : Q.vF.totalDegree ≤ 1 := td_add (td_C _ _) (td_lin (td_X 1) _)
lemma td_z : Q.zF.totalDegree ≤ 1 :=
  td_sub (td_X 2) (td_lin (td_add (td_add (td_add (by
    rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _) (td_C _ _)) (td_X 0)) (td_X 1)) _)
lemma td_w : Q.wF.totalDegree ≤ 1 :=
  td_add (td_add (td_add (td_add (td_C _ _) (by
    unfold cc eC; exact (td_mul (td_C _ 0) (td_C _ 1)).trans (by omega)))
    (td_lin (td_X 0) _)) (td_lin (td_X 1) _)) (td_lin Q.td_z _)

lemma td_le : Q.P.totalDegree ≤ 3 := by
  have hu := Q.td_u; have hv := Q.td_v; have hw := Q.td_w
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

end

end PD

/-- Restriction to a line does not raise the degree. -/
lemma natDegree_eval₂_le (Q : MvPolynomial (Fin 3) A2) (f : Fin 3 → Polynomial A2)
    (hf : ∀ i, (f i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C f Q).natDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (f i ^ d i).natDegree ≤ ∑ i, d i := Finset.sum_le_sum (fun i _ =>
        (Polynomial.natDegree_pow_le).trans (by nlinarith [hf i]))
    _ = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hd

lemma lin_natDegree {R : Type*} [CommRing R] (a0 a1 : R) :
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le _
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

lemma lin_coeff1 {R : Type*} [CommRing R] (a0 a1 : R) :
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X).coeff 1 = a1 := by
  simp

/-- The cubic coefficient of the scaled cubic on linear polynomials. -/
lemma Gp_coeff3 {R : Type*} [CommRing R] (m k a b c κ : R) (u v w : Polynomial R)
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) (hw : w.natDegree ≤ 1) :
    (Gp (Polynomial.C m) (Polynomial.C k) (Polynomial.C a) (Polynomial.C b) (Polynomial.C c)
      (Polynomial.C κ) u v w).coeff 3 = -(m * k) * (u.coeff 1 * v.coeff 1 * w.coeff 1) := by
  open Polynomial in
  have e : Gp (C m) (C k) (C a) (C b) (C c) (C κ) u v w =
      C (-(m * k)) * (u * v * w) + (C (m ^ 2) * (u * u) + C (m ^ 2) * (v * v) + w * w
        - C (m ^ 2 * a) * u - C (m ^ 2 * b) * v - C (m * c) * w - C (m ^ 2 * κ)) := by
    simp only [Gp, map_mul, map_neg, map_pow]; ring
  have huv : (u * v).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
  have h3 : (u * v * w).coeff 3 = u.coeff 1 * v.coeff 1 * w.coeff 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, coeff_mul_add_eq_of_natDegree_le huv hw,
      show (2 : ℕ) = 1 + 1 by rfl, coeff_mul_add_eq_of_natDegree_le hu hv]
  have d2 : ∀ (k' : R) {f g : R[X]}, f.natDegree ≤ 1 → g.natDegree ≤ 1 →
      (C k' * (f * g)).natDegree ≤ 2 := fun k' f g hf hg =>
    (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans (by omega))
  have d1 : ∀ (k' : R) {f : R[X]}, f.natDegree ≤ 1 → (C k' * f).natDegree ≤ 2 :=
    fun k' f hf => (natDegree_C_mul_le _ _).trans (by omega)
  have dw : (w * w).natDegree ≤ 2 := (natDegree_mul_le).trans (by omega)
  have hrem : (C (m ^ 2) * (u * u) + C (m ^ 2) * (v * v) + w * w
        - C (m ^ 2 * a) * u - C (m ^ 2 * b) * v - C (m * c) * w - C (m ^ 2 * κ)).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (d1 _ hw))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (d1 _ hv))
    refine (natDegree_sub_le _ _).trans (max_le ?_ (d1 _ hu))
    refine (natDegree_add_le _ _).trans (max_le ?_ dw)
    exact (natDegree_add_le _ _).trans (max_le (d2 _ hu hu) (d2 _ hv hv))
  have hz : (C (m ^ 2) * (u * u) + C (m ^ 2) * (v * v) + w * w
        - C (m ^ 2 * a) * u - C (m ^ 2 * b) * v - C (m * c) * w - C (m ^ 2 * κ)).coeff 3 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [e, coeff_add, coeff_C_mul, h3, hz, add_zero]

namespace PD

variable (Q : PD)

/-- The total degree is exactly three. -/
theorem totalDegree_P (N0 : ℤ) (hM : Q.M ≠ 0) (hK : Q.K.eval 0 ≠ 0) (hX : Q.cX.eval 0 ≠ 0)
    (hY : Q.cY.eval 0 ≠ 0) (hW : Q.Wx.eval 0 + Q.Wy.eval 0 + N0 * Q.Wz.eval 0 ≠ 0) :
    Q.P.totalDegree = 3 := by
  refine le_antisymm Q.td_le ?_
  set c2 : A2 := (N0 : A2) + 2 * iota (Polynomial.X ^ Q.d) with hc2
  set f : Fin 3 → Polynomial A2 := ![Polynomial.X, Polynomial.X, Polynomial.C c2 * Polynomial.X]
    with hf
  have hf1 : ∀ i, (f i).natDegree ≤ 1 := by
    intro i; fin_cases i
    · show (Polynomial.X : Polynomial A2).natDegree ≤ 1; exact Polynomial.natDegree_X_le
    · show (Polynomial.X : Polynomial A2).natDegree ≤ 1; exact Polynomial.natDegree_X_le
    · show (Polynomial.C c2 * Polynomial.X).natDegree ≤ 1
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  refine le_trans ?_ (natDegree_eval₂_le Q.P f hf1)
  set φ := MvPolynomial.eval₂Hom (Polynomial.C : A2 →+* Polynomial A2) f with hφ
  have eu : φ Q.uF = Polynomial.C (iota Q.α) + Polynomial.C (iota Q.cX) * Polynomial.X := by
    simp [hφ, uF, cc, hf]
  have ev : φ Q.vF = Polynomial.C (iota Q.β) + Polynomial.C (iota Q.cY) * Polynomial.X := by
    simp [hφ, vF, cc, hf]
  set w0' : A2 := iota Q.W0 + iota Q.We * MvPolynomial.X 1
    - iota Q.Wz * iota (Polynomial.X ^ Q.d) * (1 + MvPolynomial.X 1) with hw0'
  set w1' : A2 := iota Q.Wx + iota Q.Wy + iota Q.Wz * (N0 : A2) with hw1'
  have ew : φ Q.wF = Polynomial.C w0' + Polynomial.C w1' * Polynomial.X := by
    simp only [hφ, wF, zF, cc, eC, hf, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_one, hw0', hw1', hc2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_sub, map_one, map_intCast,
      map_ofNat]
    ring
  have eP : MvPolynomial.eval₂ Polynomial.C f Q.P = Gp (Polynomial.C (Q.M : A2))
      (Polynomial.C (iota Q.K)) (Polynomial.C (iota Q.a)) (Polynomial.C (iota Q.b))
      (Polynomial.C (iota Q.c)) (Polynomial.C (iota Q.κ)) (φ Q.uF) (φ Q.vF) (φ Q.wF) := by
    rw [← MvPolynomial.coe_eval₂Hom, ← hφ]
    unfold P
    rw [Gp_map]
    simp [hφ, cc]
  rw [eP, eu, ev, ew]
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Gp_coeff3 _ _ _ _ _ _ _ _ _ (lin_natDegree _ _) (lin_natDegree _ _) (lin_natDegree _ _),
    lin_coeff1, lin_coeff1, lin_coeff1]
  intro h0
  have h1 := congrArg (MvPolynomial.eval ![(0 : ℤ), 0]) h0
  rw [map_zero] at h1
  simp only [hw1', map_mul, map_neg, map_add, map_intCast, eval_iota] at h1
  have : Q.M * Q.K.eval 0 * (Q.cX.eval 0 * Q.cY.eval 0 * (Q.Wx.eval 0 + Q.Wy.eval 0
      + Q.Wz.eval 0 * N0)) ≠ 0 := by
    have hW' : Q.Wx.eval 0 + Q.Wy.eval 0 + Q.Wz.eval 0 * N0 ≠ 0 := by
      rw [mul_comm]; exact hW
    exact mul_ne_zero (mul_ne_zero hM hK) (mul_ne_zero (mul_ne_zero hX hY) hW')
  simp only [Int.cast_id] at h1
  apply this
  linear_combination -h1

end PD

/-- A rational root of a monic integer quadratic is an integer. -/
lemma int_root {r : ℚ} {B C : ℤ} (h : r ^ 2 - B * r + C = 0) : ∃ n : ℤ, r = n := by
  refine ⟨r.num, ?_⟩
  have hden : (r.den : ℤ) ∣ r.num ^ 2 := by
    have e := Rat.num_div_den r
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [← e] at h
    field_simp at h
    refine ⟨B * r.num - C * r.den, ?_⟩
    have : ((r.num ^ 2 : ℤ) : ℚ) = ((r.den * (B * r.num - C * r.den) : ℤ) : ℚ) := by
      push_cast; linear_combination h
    exact_mod_cast this
  have h1 : r.den ∣ r.num.natAbs ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hden
    simpa [Int.natAbs_pow] using this
  have h2 : Nat.Coprime r.den (r.num.natAbs ^ 2) := (Nat.Coprime.pow_left 2 r.reduced).symm
  have h3 : r.den = 1 := Nat.Coprime.eq_one_of_dvd h2 h1
  exact (Rat.intCast_num_of_den_eq_one h3).symm

/-- Ring homomorphisms commute with the Vieta action. -/
lemma act_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (K a b c : R)
    (w : List (Fin 3)) (p : Fin 3 → R) :
    (fun i => f (act K a b c w p i)) = act (f K) (f a) (f b) (f c) w (fun i => f (p i)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [act, List.foldr_cons] at ih ⊢
    rw [← ih]
    funext j
    fin_cases i <;> fin_cases j <;> simp [vieta]

/-- The seed at an integer. -/
noncomputable def seedAt (D : Data) (T : ℤ) : Fin 3 → ℤ := fun i => (D.seed i).eval T

lemma orb_eval (D : Data) (w : List (Fin 3)) (T : ℤ) (i : Fin 3) :
    (D.orb w i).eval T = act (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) w (seedAt D T) i := by
  have := congrFun (act_map (Polynomial.evalRingHom T) D.K D.a D.b D.c w D.seed) i
  simp only [Polynomial.coe_evalRingHom] at this
  exact this

end SurfaceDigitLength
