
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.Characters
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.LogDerivative
import Mathlib.NumberTheory.Divisors



/-! Finite Euler coefficients for a cover. We retain actual places and their
degrees so that infinitely many occurrences means infinitely many places.
The ramified part of the regular representation is accounted for separately. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
variable {P : Type*}

structure Places (G P : Type*) where
  deg : P → ℕ
  U : ℕ → Finset P
  degree : ∀ d, ∀ v ∈ U d, deg v = d
  fr : P → G

namespace Places
variable (X : Places G P)

def count (T : Table G I) (c : I) (d e : ℕ) :=
  #{v ∈ X.U d | T.cl (X.fr v ^ e) = c}

def piC (T : Table G I) (c : I) (n : ℕ) := X.count T c n 1

def weighted (T : Table G I) (c : I) (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * X.count T c d (n/d)

def powers (T : Table G I) (c : I) (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d * X.count T c d (n/d)

def unram (T : Table G I) (n : ℕ) (i : I) : ℂ :=
  ∑ d ∈ n.divisors, (d : ℂ) * ∑ v ∈ X.U d, T.χ i (X.fr v ^ (n/d))

/-- Point count over the unramified locus of the covering curve. -/
def splitPoints (T : Table G I) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (d : ℂ) * ∑ v ∈ X.U d,
    if T.cl (X.fr v ^ (n/d)) = T.cl 1 then (Fintype.card G : ℂ) else 0

omit [Fintype I] in
theorem separate (T : Table G I) (c : I) {n : ℕ} (hn : 0 < n) :
    X.weighted T c n = n * X.piC T c n + X.powers T c n := by
  unfold weighted piC powers
  rw [← Nat.cons_self_properDivisors hn.ne', sum_cons, Nat.div_self hn]

theorem orthogonality (T : Table G I) (c : I) (n : ℕ) :
    T.project c (X.unram T n) = X.weighted T c n := by
  unfold unram weighted count
  rw [T.project_sum]
  push_cast
  refine sum_congr rfl fun d _ => ?_
  rw [T.project_mul, T.project_sum]
  simp only [Table.project, T.indicator, sum_boole]

theorem regularExpansion (T : Table G I) (n : ℕ) :
    (∑ i, (T.dim i : ℂ) * X.unram T n i) = X.splitPoints T n := by
  unfold unram splitPoints
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← T.regular, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype I] in
theorem base (T : Table G I) (n : ℕ) :
    X.unram T n T.trivialRow = ((∑ d ∈ n.divisors, d * (X.U d).card : ℕ) : ℂ) := by
  simp [unram, T.trivialChar]

end Places

/-- Local trace form of the Euler product at every positive degree.
ram records the missing logarithmic coefficients at inertia invariants. -/
structure Euler (T : Table G I) (X : Places G P) where
  L : I → Series
  ram : ℕ → I → ℂ
  normalized : ∀ i, PowerSeries.constantCoeff (L i).val = 1
  trace : ∀ n, 0 < n → ∀ i, ghost (L i) n = X.unram T n i + ram n i

namespace Euler
variable {T : Table G I} {X : Places G P} (A : Euler T X)

theorem classExpansion (c : I) {n : ℕ} (hn : 0 < n) :
    (X.weighted T c n : ℂ) =
      ∑ i, T.weight c i * (ghost (A.L i) n - A.ram n i) := by
  simp only [A.trace n hn, add_sub_cancel_right]
  exact (X.orthogonality T c n).symm

theorem unramifiedExpansion (c : I) {n : ℕ} (hn : 0 < n) (h : ∀ i, A.ram n i = 0) :
    (X.weighted T c n : ℂ) = (T.size c : ℂ) / Fintype.card G *
      ∑ i, conj (T.χ i (T.rep c)) * ghost (A.L i) n := by
  rw [A.classExpansion c hn, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Table.weight, h, sub_zero, div_eq_mul_inv]
  ring

/-- A point-count description independent of the product of Artin functions.
On the bad fibres the point trace is the dimension-weighted inertia trace. -/
def ZetaData (Z : Series) : Prop :=
  PowerSeries.constantCoeff Z.val = 1 ∧
    ∀ n, 0 < n → ghost Z n = X.splitPoints T n + ∑ i, (T.dim i : ℂ) * A.ram n i

theorem factorization {Z : Series} (hZ : A.ZetaData Z) :
    Z = ∏ i, A.L i ^ T.dim i := by
  apply ghost_ext
  · rw [hZ.1]
    change 1 = PowerSeries.constantCoeff ((Units.coeHom (PowerSeries ℂ)) (∏ i, A.L i ^ T.dim i))
    simp [map_prod, A.normalized]
  intro n hn
  rw [hZ.2 n hn, ghost_prod, ← X.regularExpansion]
  simp only [ghost_pow, A.trace n hn, mul_add, sum_add_distrib]

end Euler
end LanglandsGaloisGeo.WeightsChebotarev.Artin
