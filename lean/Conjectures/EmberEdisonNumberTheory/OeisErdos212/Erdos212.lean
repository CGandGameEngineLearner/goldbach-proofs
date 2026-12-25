/-
Erdős Problem #212 (Erdős–Ulam): rational-distance sets are nowhere dense, and in particular none is
dense, assuming they are not Zariski dense.

Mark Vladimir Prizmic, 8 December 2026.

`Erdos212Statement` is a verbatim copy of the body of `Erdos212.erdos_212` in
google-deepmind/formal-conjectures (FormalConjectures/ErdosProblems/212.lean, checked against commit
599cfdf of 7 Dec 2026, which uses Lean v4.33.1 and the same Mathlib commit as this project). It is
elaborated here using the Mathlib imports below instead of `FormalConjecturesUtil`.

Hypothesis `NotZariskiDense`: every rational-distance set lies in the zero set of a nonzero real
polynomial in two variables. This is Theorem A(1) of the accompanying paper, due to T. Tao (blog,
20 Dec 2014) and J. Shaffaf (Discrete Comput. Geom. 60 (2018)), and it is conditional on the
Bombieri–Lang conjecture for surfaces. L. Alpöge announced a proof of Bombieri–Lang on 7–8 Dec 2026.
The hypothesis carries ALL of the depth. What is formalized here is only the elementary step from
Zariski non-density to (nowhere) density. The step Bombieri–Lang ⟹ `NotZariskiDense` (Tao's
Theorem 4) is not formalized, because Mathlib cannot yet state "surface of general type".

No `sorry`. Axioms: propext, Classical.choice, Quot.sound (see `#print axioms` at the end).
The nowhere-density form and the weaker countable / somewhere-dense hypothesis are due to
independent review passes of 8 Dec 2026. This file is about a COPY of the formal-conjectures
statement (category `research open` there), not a pull request to formal-conjectures.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Bases
import Mathlib.Topology.GDelta.Basic

open Set

namespace Erdos212

def Erdos212Statement : Prop :=
  ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast

def IsRationalDistanceSet (u : Set ℂ) : Prop :=
  u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range (Rat.cast : ℚ → ℝ)

-- elaboration check: the two sides are definitionally equal
example : Erdos212Statement = ∃ u : Set ℂ, Dense u ∧ IsRationalDistanceSet u := rfl

def coords (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

lemma continuous_coords : Continuous coords := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [coords] using Complex.continuous_re
  · simpa [coords] using Complex.continuous_im

def NotZariskiDense : Prop :=
  ∀ u : Set ℂ, IsRationalDistanceSet u →
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0

/-- The real zero set of `p`, as a subset of `ℂ ≅ ℝ²`. -/
def zeroSet (p : MvPolynomial (Fin 2) ℝ) : Set ℂ := {z | MvPolynomial.eval (coords z) p = 0}

lemma isClosed_zeroSet (p : MvPolynomial (Fin 2) ℝ) : IsClosed (zeroSet p) :=
  isClosed_eq ((MvPolynomial.continuous_eval p).comp continuous_coords) continuous_const

/-- **Unconditional.** The zero set of a nonzero real polynomial in two variables has empty
interior (a polynomial vanishing on a nonempty open box is zero). -/
theorem interior_zeroSet_eq_empty {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    interior (zeroSet p) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  apply hp
  refine MvPolynomial.funext_set
    ![Ioo (z.re - ε / 2) (z.re + ε / 2), Ioo (z.im - ε / 2) (z.im + ε / 2)]
    (fun i => by fin_cases i <;> exact Set.Ioo_infinite (by linarith)) fun x hx => ?_
  have h0 := hx 0 (mem_univ _)
  have h1 := hx 1 (mem_univ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at h0 h1
  have hmem : (⟨x 0, x 1⟩ : ℂ) ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [Complex.sub_re, Complex.sub_im]
    have ha : |x 0 - z.re| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [h0.2], by linarith [h0.1]⟩
    have hb : |x 1 - z.im| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
    linarith
  have hzs := interior_subset (hball hmem)
  have hx' : coords ⟨x 0, x 1⟩ = x := by funext i; fin_cases i <;> rfl
  simp only [zeroSet, mem_ofPred_eq, hx'] at hzs
  simp [hzs]

/-- **Unconditional.** Any subset of the zero set of a nonzero real polynomial is nowhere dense. -/
theorem isNowhereDense_of_subset_zeroSet {u : Set ℂ} {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0)
    (hu : u ⊆ zeroSet p) : IsNowhereDense u := by
  rw [IsNowhereDense, ← subset_empty_iff, ← interior_zeroSet_eq_empty hp]
  exact interior_mono (closure_minimal hu (isClosed_zeroSet p))

/-- Under `NotZariskiDense`, every rational-distance set is nowhere dense. -/
theorem isNowhereDense_of_notZariskiDense (h : NotZariskiDense) {u : Set ℂ}
    (hu : IsRationalDistanceSet u) : IsNowhereDense u := by
  obtain ⟨p, hp0, hpu⟩ := h u hu
  exact isNowhereDense_of_subset_zeroSet hp0 hpu

/-- Strengthened Erdős #212: no rational-distance set is dense in *any* nonempty open set. -/
theorem not_dense_in_open_of_notZariskiDense (h : NotZariskiDense) :
    ¬ ∃ (u : Set ℂ) (U : Set ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ closure u ∧
      u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  rintro ⟨u, U, hU, hne, hUu, hr⟩
  have hnd := isNowhereDense_of_notZariskiDense h hr
  rw [IsNowhereDense, ← subset_empty_iff] at hnd
  obtain ⟨z, hz⟩ := hne
  exact hnd (interior_maximal hUu hU hz)

/-- Original statement, stated with the formal-conjectures body written out in full. -/
theorem not_erdos_212_of_notZariskiDense (h : NotZariskiDense) :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  rintro ⟨u, hd, hu⟩
  exact not_dense_in_open_of_notZariskiDense h
    ⟨u, univ, isOpen_univ, univ_nonempty, hd.closure_eq ▸ subset_rfl, hu⟩

/-- Sanity: the hypothesis is not contradicted by finite sets / circles. E.g. any subset of
the unit circle satisfies the conclusion, with `p = X₀² + X₁² - 1 ≠ 0`. -/
example (u : Set ℂ) (hu : ∀ z ∈ u, ‖z‖ = 1) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0 := by
  refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1, ?_, fun z hz => ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℝ))) h0
    simp at this
  · have h := hu z hz
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Real.sq_sqrt (by positivity : (0:ℝ) ≤ z.re ^ 2 + z.im ^ 2)
      rw [h] at this; linarith
    simp [coords, h2]

/-- A weaker hypothesis: a curve is needed only through *countable* rational-distance sets whose
closure has nonempty interior. -/
def NotZariskiDenseWeak : Prop :=
  ∀ u : Set ℂ, u.Countable → IsRationalDistanceSet u → (interior (closure u)).Nonempty →
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ ∀ z ∈ u, MvPolynomial.eval (coords z) p = 0

theorem notZariskiDenseWeak_of_notZariskiDense (h : NotZariskiDense) : NotZariskiDenseWeak :=
  fun u _ hu _ => h u hu

theorem isNowhereDense_of_notZariskiDenseWeak (h : NotZariskiDenseWeak) {u : Set ℂ}
    (hu : IsRationalDistanceSet u) : IsNowhereDense u := by
  by_contra hnd
  have hne : (interior (closure u)).Nonempty := by
    rw [IsNowhereDense, ← ne_eq, ← nonempty_iff_ne_empty] at hnd; exact hnd
  obtain ⟨t, htu, htc, hut⟩ :=
    ((TopologicalSpace.isSeparable_univ_iff.2 inferInstance).mono (subset_univ u)
      ).exists_countable_dense_subset
  have hcl : closure t = closure u :=
    (closure_mono htu).antisymm (closure_minimal hut isClosed_closure)
  have ht : IsRationalDistanceSet t := Set.Pairwise.mono htu hu
  obtain ⟨p, hp0, hpt⟩ := h t htc ht (hcl ▸ hne)
  have := isNowhereDense_of_subset_zeroSet hp0 hpt
  rw [IsNowhereDense, hcl] at this
  exact hnd this

theorem not_erdos_212_of_notZariskiDenseWeak (h : NotZariskiDenseWeak) : ¬ Erdos212Statement := by
  rintro ⟨u, hd, hu⟩
  have := isNowhereDense_of_notZariskiDenseWeak h hu
  rw [IsNowhereDense, hd.closure_eq, interior_univ] at this
  exact univ_nonempty.ne_empty this

end Erdos212


