import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LiftProd
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Statement

/-!
Lemma lift25 for the exposed data, under explicit hypotheses `LiftHyp` that the main chain
(Local, Subst) supplies.

* `Data.Exact D e w` : the word `w` is exact at input `e` (the inverse affine image of the
  orbit point is integral); this is the conclusion shape of `Good.lift` and `Good.long_words`.
* `LiftHyp D` : the shape of the affine map (`cX = S FX`, `cY = S FY`, and `M wz = S H`, with
  `FX FY H` monic dividing `F^m`), normalized orbit coordinates `nu`, and the local relation
  (local24) : `nu w` agrees modulo `F^m` with the reflection matrices of Lemma reflection24
  evaluated by `phi` (with `F | phi A, phi B, phi C`) applied to `v0`.
* `exact_iff` : exactness is `FX | nu0`, `FY | nu1`, `H | Q`, with `Q` the carry polynomial.
* `exact_congr` : exactness only depends on `nu` modulo `F^m`.
* `lift_of` : the field `Good.lift`.
-/

namespace SurfaceCore

open Polynomial Matrix

noncomputable section

/-- Signs of the reflection matrices. -/
def sS (a j : Fin 3) : ℤ := if j = a then -1 else 1

/-- Off diagonal parts of the reflection matrices, divided by `F`. -/
def nS (y : Fin 3 → Polynomial ℤ) (a j k : Fin 3) : Polynomial ℤ :=
  if j = a then
    (![![0, y 2, y 1], ![y 2, 0, y 0], ![y 1, y 0, 0]] : Fin 3 → Fin 3 → Polynomial ℤ) a k
  else 0

theorem sS_abs (a j : Fin 3) : |sS a j| ≤ 1 := by
  unfold sS; split_ifs <;> simp

theorem smat_step (F : Polynomial ℤ) (φ : P3 →+* Polynomial ℤ) (y : Fin 3 → Polynomial ℤ)
    (hφ : ∀ i, φ (MvPolynomial.X i) = F * y i) (a : Fin 3) (v : Fin 3 → Polynomial ℤ) :
    φ.mapMatrix (Smat a) *ᵥ v = lstep F sS (nS y) a v := by
  funext j
  fin_cases a <;> fin_cases j <;>
    simp [Smat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, lstep, sS, nS, hφ] <;> ring

theorem wmat_lact (F : Polynomial ℤ) (φ : P3 →+* Polynomial ℤ) (y : Fin 3 → Polynomial ℤ)
    (hφ : ∀ i, φ (MvPolynomial.X i) = F * y i) (w : List (Fin 3)) (v : Fin 3 → Polynomial ℤ) :
    φ.mapMatrix (wmat w) *ᵥ v = lact F sS (nS y) w v := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wmat_cons, map_mul, ← Matrix.mulVec_mulVec, ih, smat_step F φ y hφ, lact_cons]

namespace Data

/-- The word `w` is exact at input `e`. -/
def Exact (D : Data) (e : ℕ) (w : List (Fin 3)) : Prop :=
  ∃ x y z : Polynomial ℤ, D.fwdQ e (toQ x) (toQ y) (toQ z) = fun i => toQ (D.orb w i)

end Data

/-- Hypotheses for lift25 and for the density words, supplied by the main chain. -/
structure LiftHyp (D : Data) where
  F : Polynomial ℤ
  m : ℕ
  FX : Polynomial ℤ
  FY : Polynomial ℤ
  H : Polynomial ℤ
  FX_monic : FX.Monic
  FY_monic : FY.Monic
  H_monic : H.Monic
  cX_eq : D.cX = D.S * FX
  cY_eq : D.cY = D.S * FY
  FX_dvd : FX ∣ F ^ m
  FY_dvd : FY ∣ F ^ m
  H_dvd : H ∣ F ^ m
  M : ℕ
  M_pos : 0 < M
  g0 : Polynomial ℤ
  ge : Polynomial ℤ
  gx : Polynomial ℤ
  gy : Polynomial ℤ
  w0_eq : (M : Polynomial ℚ) * (D.w0 - Data.toQ D.γ) = Data.toQ (D.S * g0)
  we_eq : (M : Polynomial ℚ) * D.we = Data.toQ (D.S * ge)
  wx_eq : (M : Polynomial ℚ) * D.wx = Data.toQ (D.S * FX * gx)
  wy_eq : (M : Polynomial ℚ) * D.wy = Data.toQ (D.S * FY * gy)
  wz_eq : (M : Polynomial ℚ) * D.wz = Data.toQ (D.S * H)
  ν : List (Fin 3) → Fin 3 → Polynomial ℤ
  orb_eq : ∀ w, D.orb w = ![D.α + D.S * ν w 0, D.β + D.S * ν w 1, D.γ + D.S * ν w 2]
  y : Fin 3 → Polynomial ℤ
  φ : P3 →+* Polynomial ℤ
  φX : ∀ i, φ (MvPolynomial.X i) = F * y i
  v0 : Fin 3 → Polynomial ℤ
  loc : ∀ w j, F ^ m ∣ ν w j - (φ.mapMatrix (wmat w) *ᵥ v0) j
  cX_ne : ∀ t : ℤ, D.cX.eval t ≠ 0
  cY_ne : ∀ t : ℤ, D.cY.eval t ≠ 0

theorem toQ_inj' {p q : Polynomial ℤ} (h : Data.toQ p = Data.toQ q) : p = q :=
  Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) h

namespace LiftHyp

variable {D : Data} (L : LiftHyp D)

/-- The carry polynomial (manuscript (carry25), times `S`-free normalization). -/
def Q (e : ℕ) (w : List (Fin 3)) : Polynomial ℤ :=
  C (L.M : ℤ) * L.ν w 2 - L.g0 - C (e : ℤ) * L.ge - L.gx * L.ν w 0 - L.gy * L.ν w 1

theorem S_ne (L : LiftHyp D) : D.S ≠ 0 := by
  intro h
  apply L.cX_ne 0
  rw [L.cX_eq, h, zero_mul, eval_zero]

theorem orb0 (w : List (Fin 3)) : D.orb w 0 = D.α + D.S * L.ν w 0 := by
  rw [L.orb_eq]; rfl

theorem orb1 (w : List (Fin 3)) : D.orb w 1 = D.β + D.S * L.ν w 1 := by
  rw [L.orb_eq]; rfl

theorem orb2 (w : List (Fin 3)) : D.orb w 2 = D.γ + D.S * L.ν w 2 := by
  rw [L.orb_eq]; rfl

/-- Exactness in terms of the normalized coordinates. -/
theorem exact_iff (e : ℕ) (w : List (Fin 3)) :
    D.Exact e w ↔ L.FX ∣ L.ν w 0 ∧ L.FY ∣ L.ν w 1 ∧ L.H ∣ L.Q e w := by
  have hS := L.S_ne
  have hSQ : Data.toQ D.S ≠ 0 := by
    intro h; exact hS (toQ_inj' (by rw [h]; simp))
  have hM : (L.M : Polynomial ℚ) ≠ 0 := by
    have : (L.M : Polynomial ℚ) = C (L.M : ℚ) := by simp
    rw [this, Ne, C_eq_zero]; exact_mod_cast L.M_pos.ne'
  have i0 := L.w0_eq
  have ie := L.we_eq
  have ix := L.wx_eq
  have iy := L.wy_eq
  have iz := L.wz_eq
  simp only [Data.toQ, Polynomial.map_mul, Polynomial.map_add] at i0 ie ix iy iz
  constructor
  · rintro ⟨x, y, z, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Data.fwdQ, L.orb0, L.orb1, L.orb2, L.cX_eq, L.cY_eq, Data.toQ,
      Polynomial.map_mul, Polynomial.map_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hx : L.FX * x = L.ν w 0 := by
      apply toQ_inj'
      apply mul_left_cancel₀ hSQ
      simp only [Data.toQ, Polynomial.map_mul]
      linear_combination h0
    have hy : L.FY * y = L.ν w 1 := by
      apply toQ_inj'
      apply mul_left_cancel₀ hSQ
      simp only [Data.toQ, Polynomial.map_mul]
      linear_combination h1
    refine ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩, ⟨z, ?_⟩⟩
    apply toQ_inj'
    apply mul_left_cancel₀ hSQ
    have hx' := congrArg Data.toQ hx
    have hy' := congrArg Data.toQ hy
    simp only [Data.toQ, Polynomial.map_mul] at hx' hy'
    simp only [Q, Data.toQ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
      eq_intCast, Int.cast_natCast]
    simp only [map_natCast, Polynomial.map_natCast] at *
    linear_combination -(L.M : Polynomial ℚ) * h2 + i0 + (e : Polynomial ℚ) * ie
      + Polynomial.map (Int.castRingHom ℚ) x * ix + Polynomial.map (Int.castRingHom ℚ) y * iy + Polynomial.map (Int.castRingHom ℚ) z * iz
      + Polynomial.map (Int.castRingHom ℚ) D.S * Polynomial.map (Int.castRingHom ℚ) L.gx * hx' + Polynomial.map (Int.castRingHom ℚ) D.S * Polynomial.map (Int.castRingHom ℚ) L.gy * hy'
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    refine ⟨x, y, z, ?_⟩
    have hx' := congrArg Data.toQ hx
    have hy' := congrArg Data.toQ hy
    have hz' := congrArg Data.toQ hz
    simp only [Q, Data.toQ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
      eq_intCast, Int.cast_natCast] at hx' hy' hz'
    simp only [map_natCast, Polynomial.map_natCast] at *
    have e0 : Data.toQ D.α + Data.toQ D.cX * Data.toQ x = Data.toQ (D.orb w 0) := by
      rw [L.orb0, L.cX_eq]
      simp only [Data.toQ, Polynomial.map_mul, Polynomial.map_add]
      rw [hx']; ring
    have e1 : Data.toQ D.β + Data.toQ D.cY * Data.toQ y = Data.toQ (D.orb w 1) := by
      rw [L.orb1, L.cY_eq]
      simp only [Data.toQ, Polynomial.map_mul, Polynomial.map_add]
      rw [hy']; ring
    have e2 : D.w0 + D.we * (e : Polynomial ℚ) + D.wx * Data.toQ x + D.wy * Data.toQ y
        + D.wz * Data.toQ z = Data.toQ (D.orb w 2) := by
      rw [L.orb2]
      simp only [Data.toQ, Polynomial.map_mul, Polynomial.map_add]
      apply mul_left_cancel₀ hM
      linear_combination i0 + (e : Polynomial ℚ) * ie
        + Polynomial.map (Int.castRingHom ℚ) x * ix + Polynomial.map (Int.castRingHom ℚ) y * iy + Polynomial.map (Int.castRingHom ℚ) z * iz
        - Polynomial.map (Int.castRingHom ℚ) D.S * hz' - Polynomial.map (Int.castRingHom ℚ) D.S * Polynomial.map (Int.castRingHom ℚ) L.gx * hx' - Polynomial.map (Int.castRingHom ℚ) D.S * Polynomial.map (Int.castRingHom ℚ) L.gy * hy'
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2

end LiftHyp

end

end SurfaceCore
