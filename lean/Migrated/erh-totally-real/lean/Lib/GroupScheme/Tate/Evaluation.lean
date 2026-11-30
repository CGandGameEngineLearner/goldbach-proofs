import Mathlib

/-!
# Evaluation of integral power series on the open unit polydisc (node H1.M6a)

Let `K` be a complete field with an ultrametric norm and let `σ` be a finite set of variables.
A power series `f` in the variables `σ` with coefficients in `K` is *integral* if all its
coefficients have norm `≤ 1`. A *point* (of the open unit polydisc) is a family `ξ : σ → K` with
`‖ξ x‖ < 1` for all `x`. An integral series converges at every point: its terms tend to zero,
and in a complete ultrametric field this is enough.

This file defines the value `eval ξ f` of a series at a point as the sum of the terms
`term ξ f a = coeff a f * ξ ^ a`, and proves that evaluation at a point is compatible with the
algebraic operations and with substitution of series.

## Main definitions

* `term ξ f a`: the term of the monomial `a` of the series `f` at the point `ξ`.
* `eval ξ f`: the value of `f` at `ξ`, the sum of all terms.

## Main results

* `summable_term`, `hasSum_eval`, `eval_eq_of_hasSum`: the terms of an integral series at a
  point are summable, with sum `eval ξ f`.
* `norm_eval_le_of_forall`, `norm_eval_le_one`, `norm_eval_sub_constantCoeff_le`,
  `norm_eval_lt_one_of_constantCoeff_eq_zero`: ultrametric bounds for the value. In particular
  the values of a family of integral series without constant terms form again a point.
* `eval_add`, `eval_mul`, `eval_C`, `eval_X`, `eval_one`, `eval_pow`, `eval_finset_sum`,
  `eval_finset_prod`, `eval_finsupp_prod`, `eval_C_mul`: evaluation at a point is compatible
  with the ring operations.
* `norm_coeff_subst_le`: substituting integral series without constant terms into an integral
  series gives an integral series.
* `eval_subst`: the value of `g(F)` at `ξ` is the value of `g` at the point `F(ξ)`.
-/

open MvPowerSeries Filter Topology

namespace Tate.Evaluation

variable {K : Type*} [NormedField K]
variable {σ τ : Type*}

/-! ### Definitions -/

/-- The term of the monomial `a` of the series `f` at the point `ξ`. -/
noncomputable def term (ξ : σ → K) (f : MvPowerSeries σ K) (a : σ →₀ ℕ) : K :=
  coeff a f * a.prod fun x n ↦ ξ x ^ n

/-- The value of the series `f` at the point `ξ`. -/
noncomputable def eval (ξ : σ → K) (f : MvPowerSeries σ K) : K := ∑' a, term ξ f a

/-- The term of the zero monomial is the constant term of the series. -/
theorem term_zero (ξ : σ → K) (f : MvPowerSeries σ K) : term ξ f 0 = constantCoeff f := by
  rw [term, Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply]

/-- The terms of a sum of two series are the sums of the terms. -/
theorem term_add (ξ : σ → K) (f g : MvPowerSeries σ K) (a : σ →₀ ℕ) :
    term ξ (f + g) a = term ξ f a + term ξ g a := by
  rw [term, term, term, map_add, add_mul]

open Classical in
/-- The term of the monomial `a` of a product of two series is the sum, over the decompositions
`a = b + c`, of the products of the term of `b` of the first and the term of `c` of the
second. -/
theorem term_mul (ξ : σ → K) (f g : MvPowerSeries σ K) (a : σ →₀ ℕ) :
    term ξ (f * g) a =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, term ξ f p.1 * term ξ g p.2 := by
  rw [term, coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp only [term]
  ring

/-! ### Convergence -/

/-- A family in an ultrametric normed field tends to zero along the cofinite filter if it is
bounded by `r ^ h i` for some `0 ≤ r < 1` and some height function `h` such that, for every
`N`, only finitely many non-zero members of the family have height `≤ N`. -/
theorem tendsto_cofinite_zero_of_norm_le_pow {ι : Type*} {u : ι → K} {h : ι → ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : ∀ i, ‖u i‖ ≤ r ^ h i)
    (hfin : ∀ N, {i | u i ≠ 0 ∧ h i ≤ N}.Finite) : Tendsto u cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
  rw [Filter.eventually_cofinite]
  refine (hfin N).subset fun i hi ↦ ?_
  have hi : ¬dist (u i) 0 < ε := hi
  rw [dist_zero_right, not_lt] at hi
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero] at hi
    exact absurd hi (not_le.mpr hε)
  · by_contra hlt
    have h1 : r ^ h i ≤ r ^ N := pow_le_pow_of_le_one hr0 hr1.le (not_le.mp hlt).le
    linarith [hu i]

/-- The coordinates of a point in finitely many variables are bounded by a common radius
`r < 1`. -/
theorem exists_radius [Finite σ] {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x, ‖ξ x‖ ≤ r := by
  cases nonempty_fintype σ
  refine ⟨((Finset.univ.sup fun x ↦ ‖ξ x‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, fun x ↦ ?_⟩
  · have h : (Finset.univ.sup fun x ↦ ‖ξ x‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).mpr fun x _ ↦ by
        rw [← NNReal.coe_lt_coe]
        exact hξ x
    exact_mod_cast h
  · have h : ‖ξ x‖₊ ≤ Finset.univ.sup fun x ↦ ‖ξ x‖₊ :=
      Finset.le_sup (f := fun x ↦ ‖ξ x‖₊) (Finset.mem_univ x)
    exact_mod_cast h

/-- If the coordinates of `ξ` have norm `≤ r`, the monomial `a` has norm `≤ r ^ deg a`
at `ξ`. -/
theorem norm_monomial_le {ξ : σ → K} {r : ℝ} (hr : ∀ x, ‖ξ x‖ ≤ r) (a : σ →₀ ℕ) :
    ‖a.prod fun x n ↦ ξ x ^ n‖ ≤ r ^ a.degree := by
  rw [Finsupp.prod, norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  simp only [norm_pow]
  gcongr with x _
  exact hr x

/-- If `f` is integral and the coordinates of `ξ` have norm `≤ r`, the term of the monomial `a`
of `f` at `ξ` has norm `≤ r ^ deg a`. -/
theorem norm_term_le {ξ : σ → K} {f : MvPowerSeries σ K} {r : ℝ}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hr : ∀ x, ‖ξ x‖ ≤ r) (a : σ →₀ ℕ) :
    ‖term ξ f a‖ ≤ r ^ a.degree := by
  rw [term, norm_mul]
  calc ‖coeff a f‖ * ‖a.prod fun x n ↦ ξ x ^ n‖
      ≤ 1 * r ^ a.degree :=
        mul_le_mul (hf a) (norm_monomial_le hr a) (norm_nonneg _) zero_le_one
    _ = r ^ a.degree := one_mul _

/-- The terms of an integral series at a point have norm `≤ 1`. -/
theorem norm_term_le_one {ξ : σ → K} {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) (a : σ →₀ ℕ) : ‖term ξ f a‖ ≤ 1 :=
  (norm_term_le hf (fun x ↦ (hξ x).le) a).trans_eq (one_pow _)

/-- The terms of an integral series at a point tend to zero. -/
theorem tendsto_term [Finite σ] {ξ : σ → K} {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) :
    Tendsto (term ξ f) cofinite (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hξ
  exact tendsto_cofinite_zero_of_norm_le_pow hr0 hr1 (norm_term_le hf hr)
    fun N ↦ (Finsupp.finite_of_degree_le N).subset fun a ha ↦ ha.2

section Complete

variable [IsUltrametricDist K] [CompleteSpace K]

/-- The terms of an integral series at a point are summable. -/
theorem summable_term [Finite σ] {ξ : σ → K} {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) : Summable (term ξ f) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_term hf hξ)

/-- The terms of an integral series `f` at a point `ξ` have sum `eval ξ f`. -/
theorem hasSum_eval [Finite σ] {ξ : σ → K} {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) : HasSum (term ξ f) (eval ξ f) :=
  (summable_term hf hξ).hasSum

end Complete

/-- If the terms of `f` at `ξ` have sum `v`, then `eval ξ f = v`. -/
theorem eval_eq_of_hasSum {ξ : σ → K} {f : MvPowerSeries σ K} {v : K}
    (h : HasSum (term ξ f) v) : eval ξ f = v :=
  h.tsum_eq

/-- The value of a series depends only on the point. -/
theorem eval_congr_point {ξ ξ' : σ → K} (h : ∀ x, ξ x = ξ' x) (f : MvPowerSeries σ K) :
    eval ξ f = eval ξ' f := by
  rw [funext h]

/-! ### Norm bounds -/

/-- If all terms of `f` at `ξ` have norm `≤ θ`, then so has the value of `f` at `ξ`. -/
theorem norm_eval_le_of_forall [IsUltrametricDist K] {ξ : σ → K} {f : MvPowerSeries σ K}
    {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ a, ‖term ξ f a‖ ≤ θ) : ‖eval ξ f‖ ≤ θ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hθ h

/-- The value of an integral series at a point has norm `≤ 1`. -/
theorem norm_eval_le_one [IsUltrametricDist K] {ξ : σ → K} {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) : ‖eval ξ f‖ ≤ 1 :=
  norm_eval_le_of_forall zero_le_one (norm_term_le_one hf hξ)

/-- If all terms of non-zero monomials of an integral series `f` at a point `ξ` have norm `≤ θ`,
then the value of `f` at `ξ` is within `θ` of the constant term of `f`. -/
theorem norm_eval_sub_constantCoeff_le [IsUltrametricDist K] [Finite σ] [CompleteSpace K]
    {ξ : σ → K}
    {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ a, a ≠ 0 → ‖term ξ f a‖ ≤ θ) : ‖eval ξ f - constantCoeff f‖ ≤ θ := by
  classical
  have h1 : HasSum (fun a ↦ term ξ f a - if a = 0 then constantCoeff f else 0)
      (eval ξ f - constantCoeff f) := (hasSum_eval hf hξ).sub (hasSum_ite_eq 0 _)
  rw [← h1.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hθ fun a ↦ ?_
  by_cases ha : a = 0
  · simpa [ha, term_zero] using hθ
  · simpa [ha] using h a ha

/-- The value of an integral series without constant term at a point has norm `< 1`. -/
theorem norm_eval_lt_one_of_constantCoeff_eq_zero [IsUltrametricDist K] [Finite σ]
    [CompleteSpace K] {ξ : σ → K}
    {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1)
    (h0 : constantCoeff f = 0) : ‖eval ξ f‖ < 1 := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hξ
  have h := norm_eval_sub_constantCoeff_le hf hξ hr0 fun a ha ↦
    (norm_term_le hf hr a).trans
      (pow_le_of_le_one hr0 hr1.le ((Finsupp.degree_eq_zero_iff a).not.mpr ha))
  rw [h0, sub_zero] at h
  exact h.trans_lt hr1

/-! ### Integrality of sums, products and powers -/

/-- The series `1` is integral. -/
theorem norm_coeff_one_le (a : σ →₀ ℕ) : ‖coeff a (1 : MvPowerSeries σ K)‖ ≤ 1 := by
  classical
  rw [coeff_one]
  split_ifs
  · exact norm_one.le
  · exact norm_zero.trans_le zero_le_one

/-- A product of two integral series is integral. -/
theorem norm_coeff_mul_le [IsUltrametricDist K] {f g : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (f * g)‖ ≤ 1 := by
  classical
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- A power of an integral series is integral. -/
theorem norm_coeff_pow_le [IsUltrametricDist K] {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (n : ℕ)
    (a : σ →₀ ℕ) : ‖coeff a (f ^ n)‖ ≤ 1 := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact norm_coeff_one_le a
  | succ n ih => rw [pow_succ]; exact norm_coeff_mul_le ih hf a

/-- A finite sum of integral series is integral. -/
theorem norm_coeff_finset_sum_le [IsUltrametricDist K] {ι : Type*} {G : ι → MvPowerSeries σ K}
    (hG : ∀ i a, ‖coeff a (G i)‖ ≤ 1) (s : Finset ι) (a : σ →₀ ℕ) :
    ‖coeff a (∑ i ∈ s, G i)‖ ≤ 1 := by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ hG i a

/-- A finite product of integral series is integral. -/
theorem norm_coeff_finset_prod_le [IsUltrametricDist K] {ι : Type*} {G : ι → MvPowerSeries σ K}
    (hG : ∀ i a, ‖coeff a (G i)‖ ≤ 1) (s : Finset ι) (a : σ →₀ ℕ) :
    ‖coeff a (∏ i ∈ s, G i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => rw [Finset.prod_empty]; exact norm_coeff_one_le a
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact norm_coeff_mul_le (hG i) ih a

/-- A monomial in a family of integral series is integral. -/
theorem norm_coeff_finsupp_prod_le [IsUltrametricDist K] {F : τ → MvPowerSeries σ K}
    (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1) (e : τ →₀ ℕ) (a : σ →₀ ℕ) :
    ‖coeff a (e.prod fun t k ↦ F t ^ k)‖ ≤ 1 :=
  norm_coeff_finset_prod_le (fun t ↦ norm_coeff_pow_le (hF t) (e t)) e.support a

/-! ### Compatibility with the ring operations -/

/-- The value of a constant series is the constant. -/
theorem eval_C (ξ : σ → K) (c : K) : eval ξ (C c : MvPowerSeries σ K) = c := by
  classical
  rw [eval, tsum_eq_single 0 fun a ha ↦ by simp [term, coeff_C, ha], term_zero]
  exact (coeff_zero_eq_constantCoeff_apply _).symm.trans (coeff_zero_C c)

/-- The value of the series `0` is `0`. -/
theorem eval_zero (ξ : σ → K) : eval ξ (0 : MvPowerSeries σ K) = 0 := by
  rw [← map_zero (C : K →+* MvPowerSeries σ K), eval_C]

/-- The value of the series `1` is `1`. -/
theorem eval_one (ξ : σ → K) : eval ξ (1 : MvPowerSeries σ K) = 1 := by
  rw [← map_one (C : K →+* MvPowerSeries σ K), eval_C]

/-- The value of the variable `x` at the point `ξ` is the coordinate `ξ x`. -/
theorem eval_X (ξ : σ → K) (x : σ) : eval ξ (X x : MvPowerSeries σ K) = ξ x := by
  classical
  rw [eval, tsum_eq_single (Finsupp.single x 1) fun a ha ↦ by
    simp [term, coeff_X, ha]]
  simp [term, coeff_X]

/-- Multiplying a series by a constant multiplies its value by the constant. -/
theorem eval_C_mul (ξ : σ → K) (c : K) (f : MvPowerSeries σ K) :
    eval ξ (C c * f) = c * eval ξ f := by
  unfold eval
  rw [← tsum_mul_left]
  exact tsum_congr fun a ↦ by rw [term, term, coeff_C_mul, mul_assoc]

section Complete

variable [IsUltrametricDist K] [CompleteSpace K] [Finite σ]

/-- The value of a sum of two integral series at a point is the sum of the values. -/
theorem eval_add {ξ : σ → K} {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) :
    eval ξ (f + g) = eval ξ f + eval ξ g := by
  refine eval_eq_of_hasSum ?_
  rw [funext (term_add ξ f g)]
  exact (hasSum_eval hf hξ).add (hasSum_eval hg hξ)

/-- For two integral series `f`, `g` and a point `ξ`, the products of a term of `f` and a term
of `g` at `ξ` form a summable family. -/
theorem summable_term_mul_term {ξ : σ → K} {f g : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hg : ∀ a, ‖coeff a g‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) :
    Summable fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ term ξ f p.1 * term ξ g p.2 := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hξ
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_cofinite_zero_of_norm_le_pow (h := fun p ↦ p.1.degree + p.2.degree) hr0 hr1
      (fun p ↦ ?_) fun N ↦ ?_)
  · rw [norm_mul, pow_add]
    exact mul_le_mul (norm_term_le hf hr _) (norm_term_le hg hr _) (norm_nonneg _)
      (pow_nonneg hr0 _)
  · refine ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset ?_
    rintro ⟨a, b⟩ ⟨-, hab⟩
    exact ⟨(Nat.le_add_right _ _).trans hab, (Nat.le_add_left _ _).trans hab⟩

/-- The value of a product of two integral series at a point is the product of the values. -/
theorem eval_mul {ξ : σ → K} {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) :
    eval ξ (f * g) = eval ξ f * eval ξ g := by
  classical
  unfold eval
  rw [(summable_term hf hξ).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_term hg hξ)
    (summable_term_mul_term hf hg hξ)]
  exact tsum_congr fun a ↦ term_mul ξ f g a

/-- The value of a power of an integral series at a point is the power of the value. -/
theorem eval_pow {ξ : σ → K} {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hξ : ∀ x, ‖ξ x‖ < 1) (n : ℕ) : eval ξ (f ^ n) = eval ξ f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, eval_one]
  | succ n ih => rw [pow_succ, pow_succ, eval_mul (norm_coeff_pow_le hf n) hf hξ, ih]

/-- The value of a finite sum of integral series at a point is the sum of the values. -/
theorem eval_finset_sum {ι : Type*} {ξ : σ → K} {G : ι → MvPowerSeries σ K}
    (hG : ∀ i a, ‖coeff a (G i)‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) (s : Finset ι) :
    eval ξ (∑ i ∈ s, G i) = ∑ i ∈ s, eval ξ (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, eval_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      eval_add (hG i) (norm_coeff_finset_sum_le hG s) hξ, ih]

/-- The value of a finite product of integral series at a point is the product of the
values. -/
theorem eval_finset_prod {ι : Type*} {ξ : σ → K} {G : ι → MvPowerSeries σ K}
    (hG : ∀ i a, ‖coeff a (G i)‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) (s : Finset ι) :
    eval ξ (∏ i ∈ s, G i) = ∏ i ∈ s, eval ξ (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, eval_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      eval_mul (hG i) (norm_coeff_finset_prod_le hG s) hξ, ih]

/-- The value at a point of a monomial in a family of integral series is the same monomial in
the values of the family. -/
theorem eval_finsupp_prod {ξ : σ → K} {F : τ → MvPowerSeries σ K}
    (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) (e : τ →₀ ℕ) :
    eval ξ (e.prod fun t k ↦ F t ^ k) = e.prod fun t k ↦ eval ξ (F t) ^ k := by
  rw [Finsupp.prod, Finsupp.prod,
    eval_finset_prod (fun t ↦ norm_coeff_pow_le (hF t) (e t)) hξ e.support]
  exact Finset.prod_congr rfl fun t _ ↦ eval_pow (hF t) hξ (e t)

end Complete

/-! ### Substitution -/

/-- A monomial `e` in a family of series without constant terms has no terms of degree less
than the degree of `e`. -/
theorem coeff_finsupp_prod_eq_zero {F : τ → MvPowerSeries σ K}
    (hF0 : ∀ t, constantCoeff (F t) = 0) {e : τ →₀ ℕ} {m : σ →₀ ℕ}
    (h : m.degree < e.degree) : coeff m (e.prod fun t k ↦ F t ^ k) = 0 := by
  refine coeff_of_lt_order (lt_of_lt_of_le (b := (e.degree : ℕ∞)) (by exact_mod_cast h) ?_)
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum]
  exact (Finset.sum_le_sum fun t _ ↦ le_order_pow_of_constantCoeff_eq_zero (e t) (hF0 t)).trans
    (le_order_prod _ _)

/-- Substituting a family of integral series without constant terms into an integral series
gives an integral series. -/
theorem norm_coeff_subst_le [IsUltrametricDist K] [Finite τ] {F : τ → MvPowerSeries σ K}
    (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1) (hF0 : ∀ t, constantCoeff (F t) = 0)
    {g : MvPowerSeries τ K} (hg : ∀ e, ‖coeff e g‖ ≤ 1) (m : σ →₀ ℕ) :
    ‖coeff m (subst F g)‖ ≤ 1 := by
  have hs := hasSubst_of_constantCoeff_zero hF0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g m)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun e _ ↦ ?_
  rw [smul_eq_mul, norm_mul]
  exact (mul_le_mul (hg e) (norm_coeff_finsupp_prod_le hF e m) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- The double family whose two iterated sums are the two sides of `eval_subst`: the member at
`(e, m)` is the coefficient of `e` in `g` times the term of the monomial `m` of the monomial `e`
in the family `F`, at the point `ξ`. -/
noncomputable def substTerm (ξ : σ → K) (F : τ → MvPowerSeries σ K) (g : MvPowerSeries τ K)
    (p : (τ →₀ ℕ) × (σ →₀ ℕ)) : K :=
  coeff p.1 g * term ξ (p.1.prod fun t k ↦ F t ^ k) p.2

/-- For a fixed monomial `m`, the members `(e, m)` of the double family have sum the term of
`m` of the series `g(F)` at `ξ` (all but finitely many of them are zero). -/
theorem hasSum_substTerm_left [Finite τ] (ξ : σ → K) {F : τ → MvPowerSeries σ K}
    (hF0 : ∀ t, constantCoeff (F t) = 0) (g : MvPowerSeries τ K) (m : σ →₀ ℕ) :
    HasSum (fun e ↦ substTerm ξ F g (e, m)) (term ξ (subst F g) m) := by
  have hs := hasSubst_of_constantCoeff_zero hF0
  have hfs : (Function.support
      fun e ↦ coeff e g • coeff m (e.prod fun t k ↦ F t ^ k)).Finite :=
    coeff_subst_finite hs g m
  have h0 : HasSum (fun e ↦ coeff e g • coeff m (e.prod fun t k ↦ F t ^ k))
      (∑ e ∈ hfs.toFinset, coeff e g • coeff m (e.prod fun t k ↦ F t ^ k)) :=
    hasSum_sum_of_ne_finset_zero fun e he ↦
      Classical.by_contradiction fun hne ↦ he (hfs.mem_toFinset.mpr hne)
  have h := h0.mul_right (m.prod fun x n ↦ ξ x ^ n)
  rw [← finsum_eq_sum _ hfs, ← coeff_subst hs] at h
  have heq : (fun e ↦ substTerm ξ F g (e, m)) = fun e ↦
      coeff e g • coeff m (e.prod fun t k ↦ F t ^ k) * m.prod fun x n ↦ ξ x ^ n :=
    funext fun e ↦ by simp only [substTerm, term, smul_eq_mul, mul_assoc]
  rw [heq]
  exact h

section Complete

variable [IsUltrametricDist K] [CompleteSpace K] [Finite σ]

/-- For a fixed monomial `e`, the members `(e, m)` of the double family have sum the term of
`e` of the series `g` at the point `F(ξ)`. -/
theorem hasSum_substTerm_right {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1) {F : τ → MvPowerSeries σ K}
    (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1) (g : MvPowerSeries τ K) (e : τ →₀ ℕ) :
    HasSum (fun m ↦ substTerm ξ F g (e, m)) (term (fun t ↦ eval ξ (F t)) g e) := by
  have h := (hasSum_eval (norm_coeff_finsupp_prod_le hF e) hξ).mul_left (coeff e g)
  rw [eval_finsupp_prod hF hξ] at h
  exact h

/-- The double family is summable. -/
theorem summable_substTerm [Finite τ] {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1)
    {F : τ → MvPowerSeries σ K} (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1)
    (hF0 : ∀ t, constantCoeff (F t) = 0) {g : MvPowerSeries τ K} (hg : ∀ e, ‖coeff e g‖ ≤ 1) :
    Summable (substTerm ξ F g) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hξ
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_cofinite_zero_of_norm_le_pow (h := fun p ↦ p.2.degree) hr0 hr1
      (fun p ↦ ?_) fun N ↦ ?_)
  · rw [substTerm, norm_mul]
    calc ‖coeff p.1 g‖ * ‖term ξ (p.1.prod fun t k ↦ F t ^ k) p.2‖
        ≤ 1 * r ^ p.2.degree :=
          mul_le_mul (hg _) (norm_term_le (norm_coeff_finsupp_prod_le hF _) hr _)
            (norm_nonneg _) zero_le_one
      _ = r ^ p.2.degree := one_mul _
  · refine ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset ?_
    rintro ⟨e, m⟩ ⟨h0, hm⟩
    refine ⟨?_, hm⟩
    by_contra hlt
    refine h0 ?_
    rw [substTerm, term,
      coeff_finsupp_prod_eq_zero hF0 (lt_of_le_of_lt hm (not_le.mp hlt)), zero_mul, mul_zero]

/-- **Evaluation is compatible with substitution.** Let `F` be a family of integral series
without constant terms, `g` an integral series and `ξ` a point. Then the value of `g(F)` at `ξ`
is the value of `g` at the point `F(ξ)`. -/
theorem eval_subst [Finite τ] {F : τ → MvPowerSeries σ K} (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1)
    (hF0 : ∀ t, constantCoeff (F t) = 0) {g : MvPowerSeries τ K} (hg : ∀ e, ‖coeff e g‖ ≤ 1)
    {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1) :
    eval ξ (subst F g) = eval (fun t ↦ eval ξ (F t)) g := by
  have hsum := (summable_substTerm hξ hF hF0 hg).hasSum
  have h1 : HasSum (term (fun t ↦ eval ξ (F t)) g) (∑' p, substTerm ξ F g p) :=
    hsum.prod_fiberwise (hasSum_substTerm_right hξ hF g)
  have h2 : HasSum (term ξ (subst F g)) (∑' p, substTerm ξ F g p) :=
    ((Equiv.prodComm _ _).hasSum_iff.mpr hsum).prod_fiberwise
      (hasSum_substTerm_left ξ hF0 g)
  exact (eval_eq_of_hasSum h2).trans (eval_eq_of_hasSum h1).symm

/-- The values at a point `ξ` of a family `F` of integral series without constant terms form
again a point, so that the right side of `eval_subst` is the value of an integral series at a
point. -/
theorem norm_eval_family_lt_one {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1) {F : τ → MvPowerSeries σ K}
    (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1) (hF0 : ∀ t, constantCoeff (F t) = 0) (t : τ) :
    ‖eval ξ (F t)‖ < 1 :=
  norm_eval_lt_one_of_constantCoeff_eq_zero (hF t) hξ (hF0 t)

end Complete

end Tate.Evaluation
