import Mathlib
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.AdjointLimit
import Lib.GroupScheme.Tate.RescaleSubst

/-!
# The exponential intertwines the limit endomorphism with the Teichmüller limits

Let `K` be a field with an ultrametric norm and `σ` a finite set of variables. Let
`Xe : σ → MvPowerSeries σ K` be any family with constant terms zero (not assumed integral; think
of the formal parameters as series in the Lie variables, that is, the exponential).

This file proves: the exponential of a formal group intertwines the finite-order limit
endomorphism `ε = lim [b]^(q^n)` with the diagonal map of the Teichmüller limits of the
eigenvalues of `b`: hypothesis `hXε` of `Tate.LieVariableBridge`, from the relation for the single
endomorphism `[b]`.

## Main results

* `subst_iter_eq_rescale`: if `F i ∘ Xe = Xe i (w ·)` for a family `F` with constant terms zero,
  then `F^(k) i ∘ Xe = Xe i (w ^ k ·)` for every iterate `F^(k)` of `F`.
* `subst_limit_eq_rescale`: if `S n i ∘ Xe = Xe i (w n ·)` for every `n`, the families `S n`
  tend coefficientwise to `E` and the scalars `w n x` of norm `≤ 1` tend to `ev x`, then
  `E i ∘ Xe = Xe i (ev ·)`.
* `subst_limit_iter_eq_rescale`: the two statements combined, for `S n = F^(q^n)` and
  `w n = w₀ ^ (q^n)`; this is the form used with `Tate.LimitEndomorphism.exists_limit_iter`.
-/

open MvPowerSeries Filter Topology Tate.LimitEndomorphism

namespace Tate.ExponentialLimit

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*} [Finite σ]

/-! ### Differences of products in the unit ball -/

/-- If `x ≡ y` up to `ε` and `x`, `y` have norm `≤ 1`, then `x ^ k ≡ y ^ k` up to `ε`. -/
theorem norm_pow_sub_pow_le {ε : ℝ} (hε : 0 ≤ ε) {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ ≤ ε) (k : ℕ) : ‖x ^ k - y ^ k‖ ≤ ε := by
  induction k with
  | zero => rwa [pow_zero, pow_zero, sub_self, norm_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine norm_mul_sub_mul_le ?_ hx ih h
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg y) hy

/-- If `x i ≡ y i` up to `ε` and all `x i`, `y i` have norm `≤ 1`, then the products of the
`x i` and of the `y i` over a finite set are congruent up to `ε`. -/
theorem norm_prod_sub_prod_le {ι : Type*} {ε : ℝ} (hε : 0 ≤ ε) (s : Finset ι) {x y : ι → K}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (h : ∀ i ∈ s, ‖x i - y i‖ ≤ ε) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ ε := by
  induction s using Finset.cons_induction with
  | empty => rwa [Finset.prod_empty, Finset.prod_empty, sub_self, norm_zero]
  | cons i s hi ih =>
    have hi' : i ∈ Finset.cons i s hi := Finset.mem_cons.mpr (Or.inl rfl)
    have hs : ∀ j ∈ s, j ∈ Finset.cons i s hi := fun j hj ↦ Finset.mem_cons.mpr (Or.inr hj)
    rw [Finset.prod_cons, Finset.prod_cons]
    refine norm_mul_sub_mul_le (hy i hi') ?_ (h i hi')
      (ih (fun j hj ↦ hx j (hs j hj)) (fun j hj ↦ hy j (hs j hj)) fun j hj ↦ h j (hs j hj))
    exact Finset.prod_induction x (‖·‖ ≤ 1)
      (fun a b ha hb ↦ by
        rw [norm_mul]
        exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      (by rw [norm_one]) fun j hj ↦ hx j (hs j hj)

omit [Finite σ] in
/-- If `u x ≡ v x` up to `ε` for every variable `x` and all `u x`, `v x` have norm `≤ 1`, then
the monomials of exponent `a` in the `u x` and in the `v x` are congruent up to `ε`. -/
theorem norm_finsuppProd_sub_le {ε : ℝ} (hε : 0 ≤ ε) {u v : σ → K} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ 1) (h : ∀ x, ‖u x - v x‖ ≤ ε) (a : σ →₀ ℕ) :
    ‖(a.prod fun s m ↦ u s ^ m) - a.prod fun s m ↦ v s ^ m‖ ≤ ε := by
  rw [Finsupp.prod, Finsupp.prod]
  refine norm_prod_sub_prod_le hε _ (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    fun x _ ↦ norm_pow_sub_pow_le hε (hu x) (hv x) (h x) _
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu x)
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hv x)

/-! ### The iterates -/

omit [IsUltrametricDist K] [Finite σ] in
/-- Rescaling by `w ^ k` and then by `w` is rescaling by `w ^ (k + 1)`. -/
theorem rescale_rescale_pow (w : σ → K) (k : ℕ) (f : MvPowerSeries σ K) :
    rescale w (rescale (fun x ↦ w x ^ k) f) = rescale (fun x ↦ w x ^ (k + 1)) f := by
  ext a
  rw [coeff_rescale, coeff_rescale, coeff_rescale, ← mul_assoc]
  congr 1
  simp only [Finsupp.prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ ↦ by ring

omit [IsUltrametricDist K] in
/-- The intertwining relation passes to the iterates: if `F` is a family with constant terms
zero and `F i ∘ Xe` is `Xe i` rescaled by `w`, for a family `Xe` with constant terms zero, then
`F^(k) i ∘ Xe` is `Xe i` rescaled by `w ^ k`, for every `k`. The family `Xe` is arbitrary (not
assumed integral). -/
theorem subst_iter_eq_rescale {Xe F : σ → MvPowerSeries σ K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) (hF0 : ∀ i, constantCoeff (F i) = 0) {w : σ → K}
    (hF : ∀ i, (F i).subst Xe = rescale w (Xe i)) (k : ℕ) (i : σ) :
    (iter F k i).subst Xe = rescale (fun x ↦ w x ^ k) (Xe i) := by
  have hXs := hasSubst_of_constantCoeff_zero hXe0
  have hFs := hasSubst_of_constantCoeff_zero hF0
  induction k generalizing i with
  | zero =>
    rw [iter_zero, subst_X hXs]
    ext a
    rw [coeff_rescale]
    simp only [pow_zero, one_pow, Finsupp.prod, Finset.prod_const_one, one_mul]
  | succ k ih =>
    calc (iter F (k + 1) i).subst Xe = ((iter F k i).subst F).subst Xe := rfl
      _ = (iter F k i).subst (fun j ↦ (F j).subst Xe) := subst_comp_subst_apply hFs hXs _
      _ = (iter F k i).subst (fun j ↦ rescale w (Xe j)) :=
          congrArg (fun G ↦ (iter F k i).subst G) (funext hF)
      _ = rescale w ((iter F k i).subst Xe) :=
          (Tate.RescaleSubst.rescale_subst w hXs _).symm
      _ = rescale w (rescale (fun x ↦ w x ^ k) (Xe i)) := by rw [ih]
      _ = rescale (fun x ↦ w x ^ (k + 1)) (Xe i) := rescale_rescale_pow w k _

/-! ### The limit -/

/-- The intertwining relation passes to the limit: let the families `S n` tend to the family `E`
coefficientwise (congruence up to `c ^ N` below every degree, `0 ≤ c < 1`), and let the scalars
`w n x`, of norm `≤ 1`, tend to `ev x`. If `S n i ∘ Xe` is `Xe i` rescaled by `w n` for every
`n`, for a family `Xe` with constant terms zero, then `E i ∘ Xe` is `Xe i` rescaled by `ev`. The
family `Xe` is arbitrary (not assumed integral). -/
theorem subst_limit_eq_rescale {Xe : σ → MvPowerSeries σ K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {S : ℕ → σ → MvPowerSeries σ K} {E : σ → MvPowerSeries σ K}
    (hlim : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (E i) (S n i)) {w : ℕ → σ → K}
    {ev : σ → K} (hw1 : ∀ n x, ‖w n x‖ ≤ 1)
    (hw : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w n x‖ ≤ c ^ N)
    (hS : ∀ n i, (S n i).subst Xe = rescale (w n) (Xe i)) (i : σ) :
    (E i).subst Xe = rescale ev (Xe i) := by
  have hXs := hasSubst_of_constantCoeff_zero hXe0
  -- the limits `ev x` have norm `≤ 1`
  have hev1 : ∀ x, ‖ev x‖ ≤ 1 := by
    intro x
    obtain ⟨n₀, hn₀⟩ := hw 0
    have h := hn₀ n₀ le_rfl x
    rw [pow_zero] at h
    rw [← sub_add_cancel (ev x) (w n₀ x)]
    exact norm_add_le_of_le h (hw1 n₀ x)
  ext a
  -- a bound `M` for the finitely many coefficients of the monomials in `Xe` which matter
  set s : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le a.degree).toFinset with hs_def
  set M : ℝ := ‖coeff a (Xe i)‖ + ∑ e ∈ s, ‖coeff a (e.prod fun x k ↦ Xe x ^ k)‖ with hM_def
  have hsum0 : 0 ≤ ∑ e ∈ s, ‖coeff a (e.prod fun x k ↦ Xe x ^ k)‖ :=
    Finset.sum_nonneg fun e _ ↦ norm_nonneg _
  have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) hsum0
  have hMa : ‖coeff a (Xe i)‖ ≤ M := by linarith
  have hMe : ∀ e : σ →₀ ℕ, e.degree ≤ a.degree →
      ‖coeff a (e.prod fun x k ↦ Xe x ^ k)‖ ≤ M := by
    intro e he
    have hmem : e ∈ s := by
      rw [hs_def, Set.Finite.mem_toFinset]
      exact he
    have h1 : ‖coeff a (e.prod fun x k ↦ Xe x ^ k)‖ ≤
        ∑ e ∈ s, ‖coeff a (e.prod fun x k ↦ Xe x ^ k)‖ :=
      Finset.single_le_sum (f := fun e ↦ ‖coeff a (e.prod fun x k ↦ Xe x ^ k)‖)
        (fun e _ ↦ norm_nonneg _) hmem
    have := norm_nonneg (coeff a (Xe i))
    linarith
  -- the difference of the two coefficients is at most `M * c ^ N`, for every `N`
  have key : ∀ N : ℕ,
      ‖coeff a ((E i).subst Xe) - coeff a (rescale ev (Xe i))‖ ≤ M * c ^ N := by
    intro N
    have hε : 0 ≤ c ^ N := pow_nonneg hc0 N
    have hMε : 0 ≤ M * c ^ N := mul_nonneg hM0 hε
    obtain ⟨n₁, hn₁⟩ := hlim N (a.degree + 1)
    obtain ⟨n₂, hn₂⟩ := hw N
    set n := max n₁ n₂ with hn_def
    have hcong := hn₁ n (le_max_left _ _) i
    have hwn := hn₂ n (le_max_right _ _)
    have hdiff : ‖coeff a ((E i).subst Xe) - coeff a ((S n i).subst Xe)‖ ≤ M * c ^ N := by
      rw [coeff_subst hXs, coeff_subst hXs,
        ← finsum_sub_distrib (coeff_subst_finite hXs (E i) a) (coeff_subst_finite hXs (S n i) a)]
      refine finsum_induction (‖·‖ ≤ M * c ^ N) (by rwa [norm_zero])
        (fun _ _ ↦ norm_add_le_of_le) fun e ↦ ?_
      simp only [smul_eq_mul]
      by_cases he : a.degree < e.degree
      · rw [coeff_finsuppProd_eq_zero hXe0 he, mul_zero, mul_zero, sub_zero, norm_zero]
        exact hMε
      · rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul (hMe e (not_lt.mp he)) (hcong e (by omega)) (norm_nonneg _) hM0
    have hscal : ‖coeff a (rescale (w n) (Xe i)) - coeff a (rescale ev (Xe i))‖ ≤
        M * c ^ N := by
      rw [coeff_rescale, coeff_rescale, ← sub_mul, norm_mul, mul_comm]
      refine mul_le_mul hMa ?_ (norm_nonneg _) hM0
      rw [norm_sub_rev]
      exact norm_finsuppProd_sub_le hε hev1 (hw1 n) hwn a
    rw [← sub_add_sub_cancel (coeff a ((E i).subst Xe)) (coeff a ((S n i).subst Xe))
      (coeff a (rescale ev (Xe i)))]
    refine norm_add_le_of_le hdiff ?_
    rw [hS n i]
    exact hscal
  have ht : Tendsto (fun N : ℕ ↦ M * c ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).const_mul M
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' ht key))

/-- The intertwining relation for the limit of the iterates `F^(q^n)`: let `F` be an integral
family with constant terms zero such that `F i ∘ Xe` is `Xe i` rescaled by `w₀`, with
`‖w₀ x‖ ≤ 1`, for a family `Xe` with constant terms zero. If the iterates `F^(q^n)` tend
coefficientwise to a family `E` and the powers `w₀ x ^ (q^n)` tend to `ev x`, then `E i ∘ Xe` is
`Xe i` rescaled by `ev`. This is the form used with
`Tate.LimitEndomorphism.exists_limit_iter`. -/
theorem subst_limit_iter_eq_rescale {Xe : σ → MvPowerSeries σ K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (q : ℕ)
    {F E : σ → MvPowerSeries σ K} (hF0 : ∀ i, constantCoeff (F i) = 0) {w₀ : σ → K}
    (hw₀ : ∀ x, ‖w₀ x‖ ≤ 1) (hF : ∀ i, (F i).subst Xe = rescale w₀ (Xe i))
    (hlim : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (E i) (iter F (q ^ n) i))
    {ev : σ → K} (hw : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w₀ x ^ q ^ n‖ ≤ c ^ N) (i : σ) :
    (E i).subst Xe = rescale ev (Xe i) :=
  subst_limit_eq_rescale (S := fun n ↦ iter F (q ^ n)) (w := fun n x ↦ w₀ x ^ q ^ n) hXe0 hc0
    hc1 hlim
    (fun n x ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hw₀ x))
    hw (fun n ↦ subst_iter_eq_rescale hXe0 hF0 hF (q ^ n)) i

end Tate.ExponentialLimit
