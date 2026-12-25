import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.CoreFull

/-!
The substitution `T = C' (h + h^2 (2t+1)^2)^rr`, `h = 2 + e + b`, its injectivity on
coefficients (total degree is preserved), and the evaluation identities.
-/

namespace SIO

open SurfaceCore SurfaceDigitLength

noncomputable section

/-- The polynomial `T(e, b, t)`. -/
def Tp (C' rr : ℕ) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.C (C' : ℤ) * ((2 + MvPolynomial.X 0 + MvPolynomial.X 1)
    + (2 + MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 * (2 * MvPolynomial.X 2 + 1) ^ 2) ^ rr

/-- Coefficient map `ℤ[T, e] → ℤ[e, b, t]`. -/
def phiS (C' rr : ℕ) : A2 →+* MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![Tp C' rr, MvPolynomial.X 0]

/-- Integer value of `T`. -/
def Tz (C' rr : ℕ) (e b t : ℤ) : ℤ := (C' : ℤ) * ((2 + e + b) + (2 + e + b) ^ 2 * (2 * t + 1) ^ 2) ^ rr

/-- Complex value of `T`. -/
def Tc (C' rr : ℕ) (e b : ℕ) (t : ℂ) : ℂ :=
  (C' : ℂ) * ((2 + e + b) + (2 + (e : ℂ) + b) ^ 2 * (2 * t + 1) ^ 2) ^ rr

lemma eval_phiS (C' rr : ℕ) (e b t : ℤ) :
    (MvPolynomial.eval ![e, b, t]).comp (phiS C' rr) = MvPolynomial.eval ![Tz C' rr e b t, e] := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [phiS]
  · intro i; fin_cases i
    · simp [phiS, Tp, Tz]
    · simp [phiS]

lemma Tz_ge (C' rr : ℕ) (hC : 1 ≤ C') (hr : 1 ≤ rr) (e b : ℤ) (h1 : 1 ≤ 2 + e + b) :
    2 + e + b ≤ Tz C' rr e b 0 := by
  unfold Tz
  set h := 2 + e + b
  have hb : h ≤ h + h ^ 2 * (2 * 0 + 1) ^ 2 := by nlinarith
  have hb1 : 1 ≤ h + h ^ 2 * (2 * 0 + 1) ^ 2 := le_trans h1 hb
  have h2 : h + h ^ 2 * (2 * 0 + 1) ^ 2 ≤ (h + h ^ 2 * (2 * 0 + 1) ^ 2) ^ rr :=
    le_self_pow₀ hb1 (by omega)
  have h3 : (1 : ℤ) ≤ C' := by exact_mod_cast hC
  nlinarith

lemma phiS_injective (C' rr : ℕ) (hC : 1 ≤ C') (hr : 1 ≤ rr) : Function.Injective (phiS C' rr) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hev : ∀ e b t : ℤ, MvPolynomial.eval ![Tz C' rr e b t, e] p = 0 := by
    intro e b t
    rw [← eval_phiS, RingHom.comp_apply, hp, map_zero]
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set e0 := x 1
  let qp : Polynomial ℤ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C e0] p
  have hq : ∀ T : ℤ, qp.eval T = MvPolynomial.eval ![T, e0] p := by
    intro T
    have := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom T) Polynomial.C
      ![Polynomial.X, Polynomial.C e0] p
    simp only [Polynomial.coe_evalRingHom] at this
    rw [this]
    have e1 : (Polynomial.evalRingHom T).comp Polynomial.C = RingHom.id ℤ := by
      ext; simp
    rw [e1]
    have e2 : (Polynomial.eval T ∘ ![Polynomial.X, Polynomial.C e0]) = ![T, e0] := by
      funext i; fin_cases i <;> simp
    rw [e2]; rfl
  have hroot : ∀ b : ℤ, qp.IsRoot (Tz C' rr e0 b 0) := by
    intro b; rw [Polynomial.IsRoot, hq]; exact hev e0 b 0
  have hinf : Set.Infinite {T | qp.IsRoot T} := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    have ha := abs_nonneg e0; have hb := le_abs_self e0; have hc := neg_abs_le e0
    have hB1 := le_abs_self B; have hB0 := abs_nonneg B
    have h1 := Tz_ge C' rr hC hr e0 (|B| + |e0|) (by linarith)
    have h2 := hB (hroot (|B| + |e0|))
    linarith
  have hq0 := Polynomial.eq_zero_of_infinite_isRoot qp hinf
  have := hq (x 0)
  rw [hq0, Polynomial.eval_zero] at this
  have hx : x = ![x 0, e0] := by funext i; fin_cases i <;> rfl
  rw [hx, ← this]

lemma totalDegree_phiS (C' rr : ℕ) (hC : 1 ≤ C') (hr : 1 ≤ rr)
    (P : MvPolynomial (Fin 3) A2) :
    (MvPolynomial.map (phiS C' rr) P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ (phiS_injective C' rr hC hr)]

/-- The task evaluation equals `evPC` at `T = Tc`. -/
lemma Z_eq (C' rr : ℕ) (P : MvPolynomial (Fin 3) A2) (e b : ℕ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e : ℂ), (b : ℂ), v 0])
      ![v 1, v 2, v 3] (MvPolynomial.map (phiS C' rr) P) = evPC P (Tc C' rr e b (v 0)) e (v 1) (v 2) (v 3) := by
  rw [MvPolynomial.eval₂_map, evPC]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a; simp [phiS]
  · intro i; fin_cases i
    · simp [phiS, Tp, Tc]
    · simp [phiS]

/-- Complex evaluation at integers is the cast of the integer evaluation. -/
lemma evPC_int (P : MvPolynomial (Fin 3) A2) (T : ℤ) (e : ℕ) (x y z : ℤ) :
    evPC P (T : ℂ) e (x : ℂ) (y : ℂ) (z : ℂ) = ((evP P T e x y z : ℤ) : ℂ) := by
  unfold evPC evP
  have := MvPolynomial.eval₂_comp_left (Int.castRingHom ℂ) (MvPolynomial.eval ![T, (e : ℤ)])
    ![x, y, z] P
  simp only [eq_intCast] at this
  rw [this]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

lemma Tc_int (C' rr : ℕ) (e b : ℕ) (s : ℕ) :
    Tc C' rr e b (s : ℂ) = ((Tz C' rr e b s : ℤ) : ℂ) := by
  simp [Tc, Tz]

end

end SIO
