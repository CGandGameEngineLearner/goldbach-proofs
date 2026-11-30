import Mathlib

/-!
Main term monotonicity for Mertens-type explicit bounds.

Explicit bounds for the reciprocal prime sum take the shape

  log (log x) + B - c / log x  <=  sum over primes p < x of 1 / p

with a small positive constant `c` (for instance `2964e-9` or `6836e-9` in the
Goldbach project) and the Meissel-Mertens constant `B`.  Every interval or
ceiling transfer in that family needs the fact that the left-hand side is
non-decreasing in `x`, which is what this module packages once, with the
constant left free.

The argument is elementary and derivative free: `log` is monotone, hence
`log (log x)` is monotone on `(1, infinity)`, while `c / log x` is antitone
there because `c >= 0` and `log x > 0`.
-/

namespace Conjectures.Goldbach.MainTermMonotone_aux

/-- The Mertens main term with an arbitrary nonnegative error constant. -/
noncomputable def mainTerm (c x : ℝ) : ℝ := Real.log (Real.log x) - c / Real.log x

/-- The Mertens main term is non-decreasing in the upper endpoint whenever the
error constant is nonnegative. -/
theorem mainTerm_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 1 < a) (hab : a ≤ b) :
    mainTerm c a ≤ mainTerm c b := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hloglog : Real.log (Real.log a) ≤ Real.log (Real.log b) := Real.log_le_log hla hlog
  have hdiv : c / Real.log b ≤ c / Real.log a :=
    div_le_div_of_nonneg_left hc hla hlog
  unfold mainTerm
  linarith

/-- The main term also increases when the error constant decreases, so a bound
proved with a larger constant transfers to any smaller one at the same point. -/
theorem mainTerm_mono_const {c c' x : ℝ} (hcc' : c' ≤ c) (hx : 1 < x) :
    mainTerm c x ≤ mainTerm c' x := by
  have hx1 : 0 < Real.log x := Real.log_pos hx
  have hle : c' / Real.log x ≤ c / Real.log x :=
    div_le_div_of_nonneg_right hcc' hx1.le
  unfold mainTerm
  linarith

/-- Iterated logarithm is monotone above one. -/
theorem logLog_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.log (Real.log a) ≤ Real.log (Real.log b) := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  exact Real.log_le_log (Real.log_pos ha) (Real.log_le_log (by linarith) hab)

/-- The correction term is antitone above one for a nonnegative constant. -/
theorem divLog_antitone {c a b : ℝ} (hc : 0 ≤ c) (ha : 1 < a) (hab : a ≤ b) :
    c / Real.log b ≤ c / Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos ha
  exact div_le_div_of_nonneg_left hc hla (Real.log_le_log (by linarith) hab)


/-- Integer grid bridge for the Mertens main term: if a real point `x` sits
inside an integer window `(A, B]` with `A >= 2`, then its ceiling stays inside
the same window and the main term at `x` is bounded by the main term at the
ceiling.  This is the transfer used whenever an explicit reciprocal prime sum
bound is stated at integers but applied at real endpoints. -/
theorem ceil_bridge {c : ℝ} (hc : 0 ≤ c) {A B : ℕ} {x : ℝ}
    (hA : 1 < (A : ℝ)) (hx : (A : ℝ) < x) (hxB : x ≤ (B : ℝ)) :
    A < ⌈x⌉₊ ∧ ⌈x⌉₊ ≤ B
      ∧ mainTerm c x ≤ mainTerm c (⌈x⌉₊ : ℝ) := by
  have hx1 : (1 : ℝ) < x := lt_trans hA hx
  refine ⟨Nat.lt_ceil.mpr hx, Nat.ceil_le.mpr hxB, ?_⟩
  exact mainTerm_mono hc hx1 (Nat.le_ceil x)

/-- The grid bridge in the form used to move a lower bound stated at integers
onto a real point: the reciprocal prime sum at the ceiling dominates the main
term at the point whenever the sum dominates the main term at the ceiling. -/
theorem sum_ge_mainTerm_of_ceiling {c : ℝ} (hc : 0 ≤ c) {A B : ℕ} {x : ℝ}
    (S : ℕ → ℝ)
    (hA : 1 < (A : ℝ)) (hx : (A : ℝ) < x) (hxB : x ≤ (B : ℝ))
    (hS : mainTerm c (⌈x⌉₊ : ℝ) ≤ S ⌈x⌉₊) :
    mainTerm c x ≤ S ⌈x⌉₊ :=
  (ceil_bridge hc hA hx hxB).2.2.trans hS

end Conjectures.Goldbach.MainTermMonotone_aux

open Conjectures.Goldbach.MainTermMonotone_aux

/-- Main term monotonicity for Mertens-type explicit bounds, with a free
nonnegative error constant: for `c >= 0` and `1 < a <= b` the quantity
`log (log x) - c / log x` is non-decreasing in `x`.  Unconditional and
Mathlib-only, so any interval, ceiling or endpoint transfer in the reciprocal
prime sum family can use it directly instead of repeating the elementary
monotonicity argument. -/
theorem Conjectures.Goldbach.MainTermMonotone {c a b : ℝ} (hc : 0 ≤ c) (ha : 1 < a)
    (hab : a ≤ b) :
    Conjectures.Goldbach.MainTermMonotone_aux.mainTerm c a
      ≤ Conjectures.Goldbach.MainTermMonotone_aux.mainTerm c b :=
  mainTerm_mono hc ha hab

/-- Transfer of a Mertens-type lower bound between error constants at a fixed
point: a bound with constant `c` implies the bound with every smaller constant
`c' <= c`. -/
theorem Conjectures.Goldbach.MainTermConstMonotone {c c' x : ℝ} (hcc' : c' ≤ c) (hx : 1 < x) :
    Conjectures.Goldbach.MainTermMonotone_aux.mainTerm c x
      ≤ Conjectures.Goldbach.MainTermMonotone_aux.mainTerm c' x :=
  mainTerm_mono_const hcc' hx
