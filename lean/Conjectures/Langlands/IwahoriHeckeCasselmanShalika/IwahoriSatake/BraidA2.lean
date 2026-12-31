
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.IwahoriSatake.BernsteinDividedDiff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The integral braid via polynomial intertwiners. No fraction field is used. -/


noncomputable section

namespace LFInfra.IwahoriSatake.Bernstein

open AddMonoidAlgebra

namespace Datum

variable {L R : Type*} [AddCommGroup L] [CommRing R] (d e : Datum L) (q : R)

def C (f : Laurent R L) : Laurent R L :=
  (algebraMap R (Laurent R L) q * d.den R -
    algebraMap R (Laurent R L) (q - 1)) * d.S R f

theorem C_expand (f : Laurent R L) :
    d.C q f = d.den R * d.T q f - algebraMap R (Laurent R L) (q - 1) * f := by
  rw [C, T_apply, Algebra.smul_def, Algebra.smul_def]
  linear_combination -algebraMap R (Laurent R L) (q - 1) * d.fundamental f

theorem C_mul (g f : Laurent R L) : d.C q (g * f) = d.S R g * d.C q f := by
  rw [C, C, map_mul, mul_left_comm]

theorem C_sub (g f : Laurent R L) : d.C q (g - f) = d.C q g - d.C q f := by
  simp only [C, map_sub, mul_sub]

/-- Expand first the rightmost intertwiner, moving each coefficient past
the remaining intertwiners before expanding them. -/
theorem C_triple (f c : Laurent R L)
    (hd : d.S R (e.den R) = c) (he : e.S R (d.den R) = c)
    (hc : c = d.den R + e.den R - d.den R * e.den R) :
    d.C q (e.C q (d.C q f)) =
      let k := algebraMap R (Laurent R L) (q - 1)
      let a := d.den R
      let b := e.den R
      a * b * c * d.T q (e.T q (d.T q f)) -
        k * c * (b * e.T q (d.T q f) + a * d.T q (e.T q f)) +
        k ^ 2 * c * (d.T q f + e.T q f) -
        (k * a * b * algebraMap R (Laurent R L) q + k ^ 3) * f := by
  have hd' : d.S R c = e.den R := by rw [← hd, S_S]
  rw [C_expand d q f, C_sub, C_mul, C_mul, he, AlgHom.commutes]
  rw [C_expand e q (d.T q f), C_expand e q f]
  simp only [C_sub, C_mul, hd', hd, AlgHom.commutes]
  simp only [C_expand, quadratic, Algebra.smul_def]
  rw [hc]
  ring

end Datum

namespace A2

abbrev Weight := Fin 3 → ℤ

def coord (i : Fin 3) : Weight →ₗ[ℤ] ℤ := LinearMap.proj i

def first : Datum Weight where
  root := ![1, -1, 0]
  pairing := coord 0 - coord 1
  two := by change (1 : ℤ) - (-1) = 2; decide

def second : Datum Weight where
  root := ![0, 1, -1]
  pairing := coord 1 - coord 2
  two := by change (1 : ℤ) - (-1) = 2; decide

def highest : Datum Weight where
  root := ![1, 0, -1]
  pairing := coord 0 - coord 2
  two := by change (1 : ℤ) - (-1) = 2; decide

theorem reflect_first (x : Weight) : first.reflect x = ![x 1, x 0, x 2] := by
  funext i
  fin_cases i <;> simp [Datum.reflect_apply, first, coord, zsmul_eq_mul]

theorem reflect_second (x : Weight) : second.reflect x = ![x 0, x 2, x 1] := by
  funext i
  fin_cases i <;> simp [Datum.reflect_apply, second, coord, zsmul_eq_mul]

variable {R : Type*} [CommRing R]

theorem weyl_braid (f : Laurent R Weight) :
    first.S R (second.S R (first.S R f)) = second.S R (first.S R (second.S R f)) := by
  induction f using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k]
  | single x r =>
    simp only [Datum.S_single, reflect_first, reflect_second]
    rfl

theorem first_den : first.S R (second.den R) = highest.den R := by
  rw [Datum.den, map_sub, map_one, Datum.S_X, map_neg, reflect_first]
  rfl

theorem second_den : second.S R (first.den R) = highest.den R := by
  rw [Datum.den, map_sub, map_one, Datum.S_X, map_neg, reflect_second]
  rfl

theorem highest_den : highest.den R = first.den R + second.den R -
    first.den R * second.den R := by
  have h : -highest.root = -first.root + -second.root := by
    funext i
    fin_cases i <;> decide
  rw [Datum.den, h, ← X_mul, Datum.den, Datum.den]
  ring

theorem intertwiner_braid (q : R) (f : Laurent R Weight) :
    first.C q (second.C q (first.C q f)) = second.C q (first.C q (second.C q f)) := by
  have h₁ : first.S R (highest.den R) = second.den R := by
    rw [← first_den, Datum.S_S]
  have h₂ : second.S R (highest.den R) = first.den R := by
    rw [← second_den, Datum.S_S]
  simp only [Datum.C, map_mul, map_sub, AlgHom.commutes, first_den, second_den,
    h₁, h₂, weyl_braid]
  ring

/-- Braid on the full group algebra, including integral coefficients. -/
theorem braid (q : R) (f : Laurent R Weight) :
    first.T q (second.T q (first.T q f)) = second.T q (first.T q (second.T q f)) := by
  have hc : highest.den R = second.den R + first.den R - second.den R * first.den R := by
    rw [highest_den, add_comm, mul_comm]
  have h := intertwiner_braid q f
  rw [Datum.C_triple first second q f _ first_den second_den highest_den,
    Datum.C_triple second first q f _ second_den first_den hc] at h
  apply first.cancel_den
  apply second.cancel_den
  apply highest.cancel_den
  linear_combination h

theorem braid_end (q : R) :
    first.T q * second.T q * first.T q = second.T q * first.T q * second.T q := by
  apply LinearMap.ext
  exact braid q

end A2
end LFInfra.IwahoriSatake.Bernstein
