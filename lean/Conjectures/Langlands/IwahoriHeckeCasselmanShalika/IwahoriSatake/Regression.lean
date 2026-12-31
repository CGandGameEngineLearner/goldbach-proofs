
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.IwahoriSatake.IwahoriRankOne
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.IwahoriSatake.BraidA2
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.IwahoriSatake.WeylInversionProduct
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.IwahoriSatake.PieriSatake
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! Closed tests of normalizations and signs, plus symbolic tests on all chambers. -/


noncomputable section

namespace LFInfra.IwahoriSatake.Regression

open Finset

section Rank
open RankOne

theorem q2 (f : Line (ZMod 2) → ℤ) (p : Line (ZMod 2)) :
    T (T f) p = T f p + 2 * f p := by
  simpa [ZMod.card] using quadratic f p

theorem q3 (f : Line (ZMod 3) → ℤ) (p : Line (ZMod 3)) :
    T (T f) p = 2 * T f p + 3 * f p := by
  have h := quadratic f p
  norm_num [ZMod.card] at h
  exact h

theorem q5 (f : Line (ZMod 5) → ℤ) (p : Line (ZMod 5)) :
    T (T f) p = 4 * T f p + 5 * f p := by
  have h := quadratic f p
  norm_num [ZMod.card] at h
  exact h

/-- Test the base chamber and a distinct chamber, directly from the sums. -/
theorem pulse5 :
    let f : Line (ZMod 5) → ℤ := fun t => if t = none then 1 else 0
    T (T f) none = 5 ∧ T (T f) (some 0) = 4 := by
  intro f
  have hf (p : Line (ZMod 5)) : T f p = 1 - f p := by
    rw [eq_sub_of_add_eq (T_add f p)]
    simp [f]
  have ht (p : Line (ZMod 5)) : T (T f) p = 5 - T f p := by
    rw [T_apply]
    simp only [hf, sum_sub_distrib, sum_const, neighbor_count, ZMod.card]
    rw [← T_apply, hf]
    norm_num
  rw [ht, ht, hf, hf]
  norm_num [f]

end Rank

section Roots
open Bernstein Bernstein.A2

theorem negative_pairing :
    first.D ℤ (X ℤ ![0, 2, 0]) = -(X ℤ ![2, 0, 0] + X ℤ ![1, 1, 0]) := by
  have hp : first.pairing ![0, 2, 0] = -2 := by decide
  have he : (![2, 0, 0] : Weight) - first.root = ![1, 1, 0] := by
    funext i
    fin_cases i <;> decide
  rw [Datum.D_X, Datum.string, hp, ite_eq_left (by decide : (-2 : ℤ) < 0), reflect_first]
  change -first.segment ℤ ![2, 0, 0] 2 = _
  simp only [Datum.segment, sum_range_succ, range_zero, sum_empty, zero_smul,
    sub_zero, zero_add, one_smul, he]

theorem zero_pairing : first.D ℤ (X ℤ ![0, 0, 1]) = 0 := by
  rw [Datum.D_X, Datum.string_zero _ _ _ (by decide)]

theorem braid_monomial (q : ℤ) (x : Weight) :
    first.T q (second.T q (first.T q (X ℤ x))) =
      second.T q (first.T q (second.T q (X ℤ x))) := braid q _

def x1 : Weight := ![1, 0, 0]
def x2 : Weight := ![0, 1, 0]
def x3 : Weight := ![0, 0, 1]

theorem braid_expansion :
    let f := X ℤ x1
    let g := 4 * X ℤ x1 + 4 * X ℤ x2 + 8 * X ℤ x3
    first.T (2 : ℤ) (second.T 2 (first.T 2 f)) = g ∧
      second.T (2 : ℤ) (first.T 2 (second.T 2 f)) = g := by
  intro f g
  have h1 : first.T (2 : ℤ) (X ℤ x1) = (2 : ℤ) • X ℤ x2 + X ℤ x1 := by
    rw [Datum.T_apply, Datum.S_X, Datum.D_X, Datum.string, reflect_first]
    change (2 : ℤ) • X ℤ x2 + (1 : ℤ) • first.segment ℤ x1 1 = _
    simp [Datum.segment]
  have h2 : second.T (2 : ℤ) (X ℤ x2) = (2 : ℤ) • X ℤ x3 + X ℤ x2 := by
    rw [Datum.T_apply, Datum.S_X, Datum.D_X, Datum.string, reflect_second]
    change (2 : ℤ) • X ℤ x3 + (1 : ℤ) • second.segment ℤ x2 1 = _
    simp [Datum.segment]
  have h3 : first.T (2 : ℤ) (X ℤ x2) = X ℤ x1 := by
    rw [Datum.T_apply, Datum.S_X, Datum.D_X, Datum.string, reflect_first]
    change (2 : ℤ) • X ℤ x1 + (1 : ℤ) • (-first.segment ℤ x1 1) = _
    simp [Datum.segment, two_smul]
  have h4 : first.T (2 : ℤ) (X ℤ x3) = (2 : ℤ) • X ℤ x3 := by
    rw [Datum.T_apply, Datum.S_X, reflect_first, show first.D ℤ (X ℤ x3) = 0 from zero_pairing,
      smul_zero, add_zero]
    rfl
  have h5 : second.T (2 : ℤ) (X ℤ x1) = (2 : ℤ) • X ℤ x1 := by
    rw [Datum.T_apply, Datum.S_X, reflect_second, Datum.D_X, Datum.string_zero _ _ _ (by decide),
      smul_zero, add_zero]
    rfl
  rw [← braid_monomial, and_self]
  unfold f g
  simp only [h1, h2, h3, h4, h5, map_add, map_smul]
  simp only [two_smul]
  ring

end Roots

section Alternants
open Pieri

def μ : Fin 3 → ℕ := ![3, 1, 0]

theorem pieri_one : alternant μ * MvPolynomial.esymm (Fin 3) ℤ 1 =
    alternant ![4, 1, 0] + alternant ![3, 2, 0] := by
  have hs : powersetCard 1 (univ : Finset (Fin 3)) = {{0}, {1}, {2}} := by decide +kernel
  have h0 : step μ {0} = ![4, 1, 0] := by funext i; fin_cases i <;> decide
  have h1 : step μ {1} = ![3, 2, 0] := by funext i; fin_cases i <;> decide
  have h2 : alternant (step μ {2}) = 0 := repeated (i := 1) (j := 2) (by decide) (by decide)
  rw [pieri, hs, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h0, h1, h2, add_zero]

theorem pieri_two : alternant μ * MvPolynomial.esymm (Fin 3) ℤ 2 =
    alternant ![4, 2, 0] + alternant ![3, 2, 1] := by
  have hs : powersetCard 2 (univ : Finset (Fin 3)) =
      {{0, 1}, {0, 2}, {1, 2}} := by decide +kernel
  have h0 : step μ {0, 1} = ![4, 2, 0] := by funext i; fin_cases i <;> decide
  have h1 : alternant (step μ {0, 2}) = 0 :=
    repeated (i := 1) (j := 2) (by decide) (by decide)
  have h2 : step μ {1, 2} = ![3, 2, 1] := by funext i; fin_cases i <;> decide
  rw [pieri, hs, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h0, h1, h2, zero_add]

end Alternants
end LFInfra.IwahoriSatake.Regression
