import Conjectures.CenterManuscripts.PlaneHighDecision.Plane
import Conjectures.CenterManuscripts.PlaneHighDecision.FractionTest

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

abbrev Input := List (ℤ × ℕ × ℕ)

noncomputable def sparse (l : Input) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
    MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

variable {K : Type*} [Field K]

noncomputable def coord (E : Affine K) : K[X][Y] →+* E.FunctionField :=
  (algebraMap E.CoordinateRing E.FunctionField).comp (CoordinateRing.mk E)

theorem coord_C (E : Affine K) (p : K[X]) :
    coord E (C p) = aeval (U E) p := by
  rw [evalU]
  rfl

theorem coord_zero (E : Affine K) (p : K[X][Y]) :
    coord E p = 0 ↔ E.polynomial ∣ p := by
  rw [coord, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact AdjoinRoot.mk_eq_zero

namespace FracData

variable (a b : FracData K) (E : Affine K)

noncomputable def num : K[X][Y] := C a.p + C a.q * Y

noncomputable def termNum (t : ℤ × ℕ × ℕ) : K[X][Y] :=
  t.1 * a.num ^ t.2.1 * b.num ^ t.2.2

noncomputable def termDen (t : ℤ × ℕ × ℕ) : K[X][Y] :=
  C a.d ^ t.2.1 * C b.d ^ t.2.2

noncomputable def den (l : Input) : K[X][Y] := (l.map (a.termDen b)).prod

noncomputable def clear : Input → K[X][Y]
  | [] => 0
  | t :: l => a.termNum b t * a.den b l + clear l * a.termDen b t

theorem num_coord : coord E a.num = aeval (U E) a.p + aeval (U E) a.q * V E := by
  rw [num, map_add, map_mul, coord_C, coord_C]
  rfl

theorem termDen_ne (ha : a.d ≠ 0) (hb : b.d ≠ 0) (t : ℤ × ℕ × ℕ) :
    coord E (a.termDen b t) ≠ 0 := by
  rw [termDen, map_mul, map_pow, map_pow, coord_C, coord_C]
  exact mul_ne_zero (pow_ne_zero _ (a.denominator_ne E ha)) (pow_ne_zero _ (b.denominator_ne E hb))

theorem den_ne (ha : a.d ≠ 0) (hb : b.d ≠ 0) (l : Input) :
    coord E (a.den b l) ≠ 0 := by
  induction l with
  | nil => simp [den]
  | cons t l ih =>
    rw [show a.den b (t :: l) = a.termDen b t * a.den b l by simp [den], map_mul]
    exact mul_ne_zero (a.termDen_ne b E ha hb t) ih

theorem term_identity (ha : a.d ≠ 0) (hb : b.d ≠ 0) (t : ℤ × ℕ × ℕ) :
    coord E (a.termNum b t) =
      (t.1 : E.FunctionField) * a.value E ^ t.2.1 * b.value E ^ t.2.2 *
        coord E (a.termDen b t) := by
  have hd := a.denominator_ne E ha
  have he := b.denominator_ne E hb
  simp only [termNum, termDen, map_mul, map_pow, map_intCast, num_coord, coord_C, value, div_pow]
  field_simp

theorem clear_identity (ha : a.d ≠ 0) (hb : b.d ≠ 0) (l : Input) :
    coord E (a.clear b l) =
      MvPolynomial.aeval ![a.value E,b.value E] (sparse l) * coord E (a.den b l) := by
  induction l with
  | nil => simp [clear, sparse]
  | cons t l ih =>
    rw [clear, map_add, map_mul, map_mul, a.term_identity b E ha hb, ih,
      show a.den b (t :: l) = a.termDen b t * a.den b l by simp [den], map_mul]
    have hs : sparse (t :: l) = MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2 + sparse l := by simp [sparse]
    rw [hs, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show algebraMap ℤ E.FunctionField t.1 = (t.1 : E.FunctionField) by
      rw [Subsingleton.elim (algebraMap ℤ E.FunctionField) (Int.castRingHom E.FunctionField)]
      rfl]
    ring

theorem test (ha : a.d ≠ 0) (hb : b.d ≠ 0) (l : Input) :
    E.polynomial ∣ a.clear b l ↔
      MvPolynomial.aeval ![a.value E,b.value E] (sparse l) = 0 := by
  rw [← coord_zero, a.clear_identity b E ha hb, mul_eq_zero,
    or_iff_left (a.den_ne b E ha hb l)]

end FracData

def negative (K : Type*) [Field K] (l : Input) : Prop :=
  ∃ (E : Affine K) (a b : FracData K), E.Δ ≠ 0 ∧ a.d ≠ 0 ∧ b.d ≠ 0 ∧
    (a.varying ∨ b.varying) ∧ E.polynomial ∣ a.clear b l

def exclusion (K : Type*) [Field K] (l : Input) : Prop :=
  ∀ E : WeierstrassCurve K, ∀ [_h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField,
    MvPolynomial.aeval ![x,y] (sparse l) = 0 → IsAlgebraic K x ∧ IsAlgebraic K y

theorem negative_iff [IsAlgClosed K] (l : Input) : negative K l ↔ ¬exclusion K l := by
  constructor
  · rintro ⟨E, a, b, hE, ha, hb, hv, ht⟩ hh
    have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hE⟩
    obtain ⟨hx, hy⟩ := hh E _ _ ((a.test b E ha hb l).mp ht)
    exact hv.elim (fun h => (a.varying_iff E ha).mp h hx)
      (fun h => (b.varying_iff E hb).mp h hy)
  · intro hn
    by_contra hc
    apply hn
    intro E hE x y he
    by_contra hxy
    obtain ⟨a, ha, rfl⟩ := FracData.exists_rep E x
    obtain ⟨b, hb, rfl⟩ := FracData.exists_rep E y
    refine hc ⟨E, a, b, E.isUnit_Δ.ne_zero, ha, hb, ?_, (a.test b E ha hb l).mpr he⟩
    rw [a.varying_iff E ha, b.varying_iff E hb]
    exact not_and_or.mp hxy

end Conjectures.CenterManuscripts.PlaneHighAux
