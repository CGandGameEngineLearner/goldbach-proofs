import Lib.GroupScheme.Tate.PartialEvaluation
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.AdditiveSeries
import Mathlib

/-!
# What the Poincaré function gives formally (node H1.G4)

Let `K` be a field (here: a normed field, because the slices `sl` of `Tate.PartialEvaluation`
are defined for normed fields; the norm is used only in the last section) and let `σ` be a
finite set of variables. Let `P(x, y)` be a power series in two groups of variables `σ ⊕ σ`
with coefficients in `K` (not necessarily integral), symmetric (`P(y, x) = P(x, y)`) and with
`P(x, 0) = 1`.

## Dictionary (not formalised here)

`P(x, y) = θ(x + y) / (θ(x) θ(y))` is the Poincaré function of a symmetric line on an abelian
scheme, written in formal parameters. The series `hz P z` (the coefficient of `x_z` in
`P(x, y)`, a series in `y`) is the logarithmic derivative of `θ` in the direction `z` minus its
value at `0`, as a function of the second variable; `hy P v` is the combination of these
with the constant coefficients `v`.

* Theorem 1 (`unit_of_poincare`): for the series `Sp` of multiplication by `p`, the series
  `Vu(x, y) = P(x, [p] y) / P(x, y) ^ p` is equal to `1` on both axes and satisfies the relation
  of `Tate.PartialEvaluation.tower_of_unit`; and "the defect `p · h - h ∘ [p]` is minus the
  linear coefficient of the unit `P(x, [p] y) / P(x, y) ^ p`". This is hypothesis (h1) of
  `Tate.MarkedDefectCoupling`.
* Theorem 2 (`adjoint_of_poincare`): for the series `Sb` of an endomorphism `[b]` and the series
  `Sb'` of its Rosati adjoint, with `Wu(x, y) = P(x, [b] y) / P([b̄] x, y)` and an eigenvector
  `v` of the tangent map of `[b̄]` with eigenvalue `u`, the adjoint comparison (Ad) in the form
  `h ∘ [b] - u · h = ` the linear coefficient of `Wu`. This is the hypothesis of
  `Tate.AdjointLimit`.

## Main definitions

* `hz P z`: the coefficient of `x_z` in `P(x, y)`, a series in `y`.
* `hy P v`: the combination `∑ z, v z · hz P z`.

## Main results

* `sl_zero_mul`, `sl_single_mul`, `sl_zero_pow`, `sl_single_pow_succ`: the constant and the
  linear slices of products and powers.
* `sl_zero_substLeft`, `sl_single_substLeft`: the constant and the linear slices of
  `F(S(x), y)`.
* `swap_substRight`, `subst_substLeft_substRight`: exchanging the variables and substituting;
  substitutions in different groups of variables commute.
* `unit_of_poincare`, `adjoint_of_poincare`: Theorems 1 and 2.
* `norm_coeff_defect_le`, `norm_coeff_adjoint_le`: the norm forms.
-/

open MvPowerSeries

open Tate.PartialEvaluation Tate.FormalInverse

namespace Tate.PoincareDefect

variable {K : Type*} [NormedField K] {σ τ : Type*}

/-! ### Slices of products and powers -/

/-- Two series in `(x, y)` with the same slices are equal. -/
theorem sl_ext {F G : MvPowerSeries (σ ⊕ τ) K} (h : ∀ a, sl a F = sl a G) : F = G := by
  ext g
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  rw [← coeff_sl, ← coeff_sl, h a]

/-- The constant slice is multiplicative: `(F * G)(0, y) = F(0, y) * G(0, y)`. -/
theorem sl_zero_mul [DecidableEq σ] (F G : MvPowerSeries (σ ⊕ τ) K) :
    sl 0 (F * G) = sl 0 F * sl 0 G := by
  rw [sl_mul, Finsupp.antidiagonal_zero]
  exact Finset.sum_singleton _ _

/-- The constant slice of a power: `(F ^ n)(0, y) = F(0, y) ^ n`. -/
theorem sl_zero_pow [DecidableEq σ] (F : MvPowerSeries (σ ⊕ τ) K) (n : ℕ) :
    sl 0 (F ^ n) = sl 0 F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sl_one, ite_eq_left rfl]
  | succ n ih => rw [pow_succ, pow_succ, sl_zero_mul, ih]

/-- The linear slice of a product (the Leibniz rule): the coefficient of `x_z` in `F * G` is
`F(0, y)` times the coefficient of `x_z` in `G` plus the coefficient of `x_z` in `F` times
`G(0, y)`. -/
theorem sl_single_mul [DecidableEq σ] (z : σ) (F G : MvPowerSeries (σ ⊕ τ) K) :
    sl (Finsupp.single z 1) (F * G) =
      sl 0 F * sl (Finsupp.single z 1) G + sl (Finsupp.single z 1) F * sl 0 G := by
  have h1 : Finset.HasAntidiagonal.antidiagonal 1 = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := rfl
  rw [sl_mul, Finsupp.antidiagonal_single, Finset.sum_map, h1,
    Finset.sum_pair (by decide)]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Finsupp.single_zero]

/-- The linear slice of a power: the coefficient of `x_z` in `F ^ (n + 1)` is `n + 1` times
`F(0, y) ^ n` times the coefficient of `x_z` in `F`. -/
theorem sl_single_pow_succ [DecidableEq σ] (z : σ) (F : MvPowerSeries (σ ⊕ τ) K) (n : ℕ) :
    sl (Finsupp.single z 1) (F ^ (n + 1)) =
      C ((n + 1 : ℕ) : K) * sl 0 F ^ n * sl (Finsupp.single z 1) F := by
  induction n with
  | zero => simp only [zero_add, pow_one, pow_zero, Nat.cast_one, map_one, one_mul]
  | succ n ih =>
    rw [pow_succ F (n + 1), sl_single_mul, ih, sl_zero_pow]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- The linear slice of a power of a series `F` with `F(0, y) = 1`: the coefficient of `x_z` in
`F ^ n` is `n` times the coefficient of `x_z` in `F`. -/
theorem sl_single_pow_of_sl_zero_eq_one [DecidableEq σ] (z : σ) {F : MvPowerSeries (σ ⊕ τ) K}
    (hF : sl 0 F = 1) (n : ℕ) :
    sl (Finsupp.single z 1) (F ^ n) = C (n : K) * sl (Finsupp.single z 1) F := by
  cases n with
  | zero =>
    rw [pow_zero, sl_one, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), Nat.cast_zero,
      map_zero, zero_mul]
  | succ n => rw [sl_single_pow_succ, hF, one_pow, mul_one]

/-- A series `F(x, y)` satisfies `F(0, y) = 1` coefficientwise if and only if its constant slice
is the series `1`. -/
theorem sl_zero_eq_one_iff [DecidableEq τ] {F : MvPowerSeries (σ ⊕ τ) K} :
    sl 0 F = 1 ↔ ∀ b : τ →₀ ℕ, coeff (Finsupp.sumElim 0 b) F = if b = 0 then 1 else 0 := by
  constructor
  · intro h b
    rw [← coeff_sl, h, coeff_one]
  · intro h
    ext b
    rw [coeff_sl, h, coeff_one]

/-- A series `F(x, y)` satisfies `F(x, 0) = 1` coefficientwise if and only if the constant slice
of `F(y, x)` is the series `1`. -/
theorem sl_zero_swap_eq_one_iff [DecidableEq σ] {F : MvPowerSeries (σ ⊕ σ) K} :
    sl 0 (swap F) = 1 ↔
      ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) F = if a = 0 then 1 else 0 := by
  constructor
  · intro h a
    rw [← coeff_sl_swap, h, coeff_one]
  · intro h
    ext a
    rw [coeff_sl_swap, h, coeff_one]

/-! ### Slices of substitutions -/

section Subst

variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- The family `(S(x), y)` can be substituted, if `S` has no constant terms. -/
theorem hasSubst_left {S : σ → MvPowerSeries σ K} (hS0 : ∀ x, constantCoeff (S x) = 0) :
    HasSubst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y) :
      σ ⊕ σ → MvPowerSeries (σ ⊕ σ) K) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (x | y)
  · exact (constantCoeff_rename _ _).trans (hS0 x)
  · exact constantCoeff_X _

omit [DecidableEq σ] in
/-- The family `(x, R(y))` can be substituted, if `R` has no constant terms. -/
theorem hasSubst_right {R : σ → MvPowerSeries σ K} (hR0 : ∀ y, constantCoeff (R y) = 0) :
    HasSubst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y) :
      σ ⊕ σ → MvPowerSeries (σ ⊕ σ) K) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (x | y)
  · exact constantCoeff_X _
  · exact (constantCoeff_rename _ _).trans (hR0 y)

/-- The constant slice of `F(S(x), y)`, for a family `S` without constant terms, is the constant
slice of `F`: `F(S(0), y) = F(0, y)`. -/
theorem sl_zero_substLeft {S : σ → MvPowerSeries σ K} (hS0 : ∀ x, constantCoeff (S x) = 0)
    (F : MvPowerSeries (σ ⊕ σ) K) :
    sl 0 (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y))) =
      sl 0 F := by
  rw [sl_substLeft hS0, Finset.sum_eq_single 0]
  · rw [Finsupp.prod_zero_index, coeff_one, ite_eq_left rfl, map_one, one_mul]
  · intro e he hne
    rw [mem_degLE, map_zero, Nat.le_zero, Finsupp.degree_eq_zero_iff] at he
    exact absurd he hne
  · intro h
    exact absurd (mem_degLE.mpr (Nat.zero_le _)) h

/-- A non-zero exponent of degree `≤ 1` is the exponent of a variable. -/
theorem exists_eq_single_of_degree_le_one {e : σ →₀ ℕ} (hne : e ≠ 0) (he : e.degree ≤ 1) :
    ∃ w, e = Finsupp.single w 1 := by
  obtain ⟨w, hw⟩ : ∃ w, e w ≠ 0 := by
    by_contra hcon
    exact hne (Finsupp.ext fun w ↦ not_not.mp fun h ↦ hcon ⟨w, h⟩)
  have hle : Finsupp.single w 1 ≤ e := by
    intro x
    by_cases hx : x = w
    · subst hx
      rw [Finsupp.single_eq_same]
      exact Nat.one_le_iff_ne_zero.mpr hw
    · rw [Finsupp.single_eq_of_ne hx]
      exact Nat.zero_le _
  have hsplit : e = Finsupp.single w 1 + (e - Finsupp.single w 1) :=
    (add_tsub_cancel_of_le hle).symm
  have hdeg : (e - Finsupp.single w 1).degree = 0 := by
    have h := he
    rw [hsplit, map_add, Finsupp.degree_single] at h
    omega
  refine ⟨w, ?_⟩
  rw [hsplit, (Finsupp.degree_eq_zero_iff _).mp hdeg, add_zero]

/-- The linear slice of `F(S(x), y)`, for a family `S` without constant terms: the coefficient
of `x_z` in `F(S(x), y)` is the combination of the linear slices of `F` with the entries of the
column `z` of the Jacobian of `S`. -/
theorem sl_single_substLeft {S : σ → MvPowerSeries σ K} (hS0 : ∀ x, constantCoeff (S x) = 0)
    (F : MvPowerSeries (σ ⊕ σ) K) (z : σ) :
    sl (Finsupp.single z 1)
        (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y))) =
      ∑ w, C (jac S w z) * sl (Finsupp.single w 1) F := by
  have hinj : Function.Injective fun w : σ ↦ (Finsupp.single w 1 : σ →₀ ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  have hsub : (Finset.univ.image fun w : σ ↦ (Finsupp.single w 1 : σ →₀ ℕ)) ⊆
      degLE (Finsupp.single z 1 : σ →₀ ℕ).degree := by
    intro e he
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp he
    rw [mem_degLE, Finsupp.degree_single, Finsupp.degree_single]
  rw [sl_substLeft hS0, ← Finset.sum_subset hsub, Finset.sum_image fun a _ b _ h ↦ hinj h]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finsupp.prod_single_index (h := fun x k ↦ S x ^ k) (pow_zero _), pow_one, jac_apply]
  · intro e he hnot
    rw [mem_degLE, Finsupp.degree_single] at he
    have he0 : e = 0 := by
      by_contra hne
      obtain ⟨w, rfl⟩ := exists_eq_single_of_degree_le_one hne he
      exact hnot (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)
    rw [he0, Finsupp.prod_zero_index, coeff_one,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), map_zero, zero_mul]

omit [DecidableEq σ] in
/-- Exchanging the variables of `F(x, S(y))` gives the series `F(y, x)` with `S` substituted in
the first group of variables. -/
theorem swap_substRight {S : σ → MvPowerSeries σ K} (hS0 : ∀ x, constantCoeff (S x) = 0)
    (F : MvPowerSeries (σ ⊕ σ) K) :
    swap (F.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (S y))) =
      (swap F).subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y)) := by
  ext g
  obtain ⟨a, b, rfl⟩ := exists_eq_sumElim g
  rw [coeff_swap, ← coeff_sl b a, ← coeff_sl a b, sl_substRight hS0, coeff_subst_eq_sum hS0,
    sl_substLeft hS0, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_C_mul, coeff_sl_swap, coeff_sl, mul_comm]

omit [DecidableEq σ] in
/-- Substitutions in the two groups of variables commute: both `F(S(x), y)` with `R`
substituted for `y` and `F(x, R(y))` with `S` substituted for `x` are `F(S(x), R(y))`. -/
theorem subst_substLeft_substRight {S R : σ → MvPowerSeries σ K}
    (hS0 : ∀ x, constantCoeff (S x) = 0) (hR0 : ∀ y, constantCoeff (R y) = 0)
    (F : MvPowerSeries (σ ⊕ σ) K) :
    (F.subst (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y))).subst
        (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y)) =
      (F.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (R y))).subst
        (Sum.elim (fun x ↦ rename Sum.inl (S x)) fun y ↦ X (Sum.inr y)) := by
  refine sl_ext fun a ↦ ?_
  rw [sl_substRight hR0, sl_substLeft hS0,
    subst_sum_C_mul (hasSubst_of_constantCoeff_zero hR0), sl_substLeft hS0]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [sl_substRight hR0]

end Subst

/-! ### The logarithmic derivative of the Poincaré function -/

/-- The coefficient of `x_z` in `P(x, y)`, a series in `y`. For the Poincaré function `P` this
is the logarithmic derivative of `θ` in the direction `z`, minus its value at `0`. -/
noncomputable def hz (P : MvPowerSeries (σ ⊕ σ) K) (z : σ) : MvPowerSeries σ K :=
  sl (Finsupp.single z 1) P

/-- The combination `∑ z, v z · hz P z` of the linear slices of `P` with the constant
coefficients `v`. -/
noncomputable def hy [Fintype σ] (P : MvPowerSeries (σ ⊕ σ) K) (v : σ → K) :
    MvPowerSeries σ K :=
  ∑ z, C (v z) * hz P z

/-- The series `hz P z` is the linear slice of `P` in the direction `z`. -/
theorem hz_def (P : MvPowerSeries (σ ⊕ σ) K) (z : σ) : hz P z = sl (Finsupp.single z 1) P :=
  rfl

/-- The series `hy P v` is the combination of the series `hz P z` with the coefficients `v`. -/
theorem hy_def [Fintype σ] (P : MvPowerSeries (σ ⊕ σ) K) (v : σ → K) :
    hy P v = ∑ z, C (v z) * hz P z :=
  rfl

section Poincare

variable [Fintype σ] [DecidableEq σ] {P : MvPowerSeries (σ ⊕ σ) K}

omit [Fintype σ] in
/-- If `P(x, 0) = 1`, the constant slice of `P(y, x)` is `1`. -/
theorem sl_zero_swap_of_axis
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) :
    sl 0 (swap P) = 1 :=
  sl_zero_swap_eq_one_iff.mpr hP0

omit [Fintype σ] in
/-- If `P` is symmetric and `P(x, 0) = 1`, then `P(0, y) = 1`: the constant slice of `P`
is `1`. -/
theorem sl_zero_of_symm (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) :
    sl 0 P = 1 := by
  have h := sl_zero_swap_of_axis hP0
  rwa [hPsym] at h

omit [Fintype σ] in
/-- If `P` is symmetric and `P(x, 0) = 1`, then `P(0, y) = 1`, coefficientwise. -/
theorem coeff_sumElim_zero_left_of_symm (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    (b : σ →₀ ℕ) : coeff (Finsupp.sumElim 0 b) P = if b = 0 then 1 else 0 :=
  sl_zero_eq_one_iff.mp (sl_zero_of_symm hPsym hP0) b

omit [Fintype σ] in
/-- If `P(x, 0) = 1`, the constant term of `P` is `1`. -/
theorem constantCoeff_of_axis
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) :
    constantCoeff P = 1 := by
  have h := hP0 0
  rw [ite_eq_left rfl, Finsupp.sumElim_zero_zero] at h
  exact h

omit [Fintype σ] in
/-- If `P(x, 0) = 1`, the series `P` is not zero. -/
theorem ne_zero_of_axis
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) :
    P ≠ 0 := by
  intro h
  have h1 := constantCoeff_of_axis hP0
  rw [h, map_zero] at h1
  exact zero_ne_one h1

omit [Fintype σ] in
/-- If `P(x, 0) = 1`, the series `hz P z` has no constant term. -/
theorem constantCoeff_hz
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) (z : σ) :
    constantCoeff (hz P z) = 0 := by
  have h := hP0 (Finsupp.single z 1)
  rw [ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)] at h
  exact h

/-- If `P(x, 0) = 1`, the series `hy P v` has no constant term. -/
theorem constantCoeff_hy
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    (v : σ → K) : constantCoeff (hy P v) = 0 := by
  rw [hy_def, map_sum]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [map_mul, constantCoeff_hz hP0, mul_zero]

omit [DecidableEq σ] in
/-- Substitution in the combination `hy P v`: `(hy P v)(S) = ∑ z, v z · (hz P z)(S)`. -/
theorem hy_subst {S : σ → MvPowerSeries σ K} (hS0 : ∀ x, constantCoeff (S x) = 0)
    (P : MvPowerSeries (σ ⊕ σ) K) (v : σ → K) :
    (hy P v).subst S = ∑ z, C (v z) * (hz P z).subst S :=
  subst_sum_C_mul (hasSubst_of_constantCoeff_zero hS0) _ _ _

/-! ### Theorem 1: the two-variable unit and its relation -/

omit [DecidableEq σ] in
/-- For `Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p` with `P` symmetric:
`Vu(y, x) = P(Sp(x), y) / P(x, y) ^ p`. -/
theorem swap_unit_mul (hPsym : swap P = P) {p : ℕ} {Sp : σ → MvPowerSeries σ K}
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y))) :
    swap Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sp x)) fun y ↦ X (Sum.inr y)) := by
  have h := congrArg swap hVP
  rw [swap_mul, swap_pow, swap_substRight hSp0, hPsym] at h
  exact h

/-- **Theorem 1 (a).** The unit `Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p` is equal to `1` on both
axes: `Vu(0, y) = 1` and `Vu(x, 0) = 1`. -/
theorem unit_axes (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) {p : ℕ}
    {Sp : σ → MvPowerSeries σ K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y))) :
    sl 0 Vu = 1 ∧ sl 0 (swap Vu) = 1 := by
  have hP1 := sl_zero_of_symm hPsym hP0
  constructor
  · have h := congrArg (sl 0) hVP
    rw [sl_zero_mul, sl_zero_pow, hP1, one_pow, mul_one, sl_substRight hSp0, hP1,
      ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hSp0), map_one] at h
    exact h
  · have h := congrArg (sl 0) (swap_unit_mul hPsym hSp0 hVP)
    rw [sl_zero_mul, sl_zero_pow, hP1, one_pow, mul_one, sl_zero_substLeft hSp0, hP1] at h
    exact h

/-- **Theorem 1 (b).** The unit `Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p` satisfies
`Vu(Sp(x), y) * Vu(y, x) ^ p = Vu(x, y) ^ p * Vu(Sp(y), x)`: both sides are
`P(Sp(x), Sp(y)) / P(x, y) ^ (p ^ 2)`. -/
theorem unit_relation (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) {p : ℕ}
    {Sp : σ → MvPowerSeries σ K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y))) :
    Vu.subst (Sum.elim (fun x ↦ rename Sum.inl (Sp x)) fun y ↦ X (Sum.inr y)) *
        swap Vu ^ p =
      Vu ^ p * (swap Vu).subst (Sum.elim (fun x ↦ X (Sum.inl x))
        fun y ↦ rename Sum.inr (Sp y)) := by
  have hL := hasSubst_left hSp0
  have hR := hasSubst_right hSp0
  have hB := swap_unit_mul hPsym hSp0 hVP
  have hA := congrArg
    (subst (Sum.elim (fun x ↦ rename Sum.inl (Sp x)) fun y ↦ X (Sum.inr y))) hVP
  rw [subst_mul hL, subst_pow hL] at hA
  have hC := congrArg
    (subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y))) hB
  rw [subst_mul hR, subst_pow hR, subst_substLeft_substRight hSp0 hSp0] at hC
  have hQ : (P ^ p) ^ p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ne_zero_of_axis hP0))
  refine mul_right_cancel₀ hQ ?_
  have key := hA.trans hC.symm
  rw [← hB, ← hVP, mul_pow, mul_pow] at key
  linear_combination key

/-- **Theorem 1 (c).** The linear slices of the unit `Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p`:
the coefficient of `x_z` in `Vu` is `(hz P z)(Sp) - p · hz P z`. -/
theorem sl_single_unit (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) {p : ℕ}
    {Sp : σ → MvPowerSeries σ K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (z : σ) :
    sl (Finsupp.single z 1) Vu = (hz P z).subst Sp - C (p : K) * hz P z := by
  have hP1 := sl_zero_of_symm hPsym hP0
  have h := congrArg (sl (Finsupp.single z 1)) hVP
  rw [sl_single_mul, (unit_axes hPsym hP0 hSp0 hVP).1, sl_single_pow_of_sl_zero_eq_one z hP1,
    sl_zero_pow, hP1, one_pow, mul_one, one_mul, sl_substRight hSp0] at h
  rw [hz_def, ← h]
  ring

/-- **Theorem 1 (c), for a combination.** The defect `p · h - h ∘ Sp` of the combination
`h = hy P v` is minus the combination of the linear slices of the unit
`Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p`. -/
theorem defect_eq_neg_sum (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) {p : ℕ}
    {Sp : σ → MvPowerSeries σ K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (v : σ → K) :
    C (p : K) * hy P v - (hy P v).subst Sp =
      -∑ z, C (v z) * sl (Finsupp.single z 1) Vu := by
  rw [hy_subst hSp0, hy_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [sl_single_unit hPsym hP0 hSp0 hVP z]
  ring

/-- **Theorem 1: the two-variable unit of the Poincaré function and its relation.** Let
`P(x, y)` be symmetric with `P(x, 0) = 1`, let `Sp` be a family without constant terms and let
`Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p`. Then (a) `Vu(0, y) = 1` and `Vu(x, 0) = 1`;
(b) `Vu(Sp(x), y) * Vu(y, x) ^ p = Vu(x, y) ^ p * Vu(Sp(y), x)`; (c) the coefficient of `x_z`
in `Vu` is `(hz P z)(Sp) - p · hz P z`, and for every `v` the defect
`p · hy P v - (hy P v)(Sp)` is minus the combination with the coefficients `v` of the linear
slices of `Vu`. The statements (a) and (b) are the hypotheses `hVx`, `hVy`, `hb` of
`Tate.PartialEvaluation.tower_of_unit`. -/
theorem unit_of_poincare (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) (p : ℕ)
    {Sp : σ → MvPowerSeries σ K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y))) :
    (∀ b : σ →₀ ℕ, coeff (Finsupp.sumElim 0 b) Vu = if b = 0 then 1 else 0) ∧
      (∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) Vu = if a = 0 then 1 else 0) ∧
      Vu.subst (Sum.elim (fun x ↦ rename Sum.inl (Sp x)) fun y ↦ X (Sum.inr y)) *
          swap Vu ^ p =
        Vu ^ p * (swap Vu).subst (Sum.elim (fun x ↦ X (Sum.inl x))
          fun y ↦ rename Sum.inr (Sp y)) ∧
      (∀ z, sl (Finsupp.single z 1) Vu = (hz P z).subst Sp - C (p : K) * hz P z) ∧
      ∀ v : σ → K, C (p : K) * hy P v - (hy P v).subst Sp =
        -∑ z, C (v z) * sl (Finsupp.single z 1) Vu :=
  ⟨sl_zero_eq_one_iff.mp (unit_axes hPsym hP0 hSp0 hVP).1,
    sl_zero_swap_eq_one_iff.mp (unit_axes hPsym hP0 hSp0 hVP).2,
    unit_relation hPsym hP0 hSp0 hVP, sl_single_unit hPsym hP0 hSp0 hVP,
    defect_eq_neg_sum hPsym hP0 hSp0 hVP⟩

/-! ### Theorem 2: the adjoint comparison -/

/-- The linear slices of the series `Wu(x, y) = P(x, Sb(y)) / P(Sb'(x), y)`: the coefficient
of `x_z` in `Wu` is `(hz P z)(Sb)` minus the combination of the series `hz P w` with the
entries of the column `z` of the Jacobian of `Sb'`. -/
theorem sl_single_adjoint (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    {Sb Sb' : σ → MvPowerSeries σ K} (hSb0 : ∀ i, constantCoeff (Sb i) = 0)
    (hSb'0 : ∀ i, constantCoeff (Sb' i) = 0) {Wu : MvPowerSeries (σ ⊕ σ) K}
    (hW : Wu * P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y)))
    (z : σ) :
    sl (Finsupp.single z 1) Wu =
      (hz P z).subst Sb - ∑ w, C (jac Sb' w z) * hz P w := by
  have hP1 := sl_zero_of_symm hPsym hP0
  have hW1 : sl 0 Wu = 1 := by
    have h := congrArg (sl 0) hW
    rw [sl_zero_mul, sl_zero_substLeft hSb'0, hP1, mul_one, sl_substRight hSb0, hP1,
      ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hSb0), map_one] at h
    exact h
  have h := congrArg (sl (Finsupp.single z 1)) hW
  rw [sl_single_mul, hW1, one_mul, sl_zero_substLeft hSb'0, hP1, mul_one,
    sl_single_substLeft hSb'0, sl_substRight hSb0] at h
  exact eq_sub_of_add_eq' h

/-- **Theorem 2: the adjoint comparison in terms of the logarithmic derivative.** Let `P(x, y)`
be symmetric with `P(x, 0) = 1`, let `Sb`, `Sb'` be families without constant terms and let
`Wu(x, y) = P(x, Sb(y)) / P(Sb'(x), y)`. Let `v` be an eigenvector of the Jacobian of `Sb'`
with the eigenvalue `u`. Then, for `h = hy P v`, the series `h ∘ Sb - u · h` is the combination
with the coefficients `v` of the linear slices of `Wu`. -/
theorem adjoint_of_poincare (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    {Sb Sb' : σ → MvPowerSeries σ K} (hSb0 : ∀ i, constantCoeff (Sb i) = 0)
    (hSb'0 : ∀ i, constantCoeff (Sb' i) = 0) {Wu : MvPowerSeries (σ ⊕ σ) K}
    (hW : Wu * P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y)))
    {v : σ → K} {u : K} (hv : Matrix.mulVec (jac Sb') v = u • v) :
    (hy P v).subst Sb - C u * hy P v = ∑ z, C (v z) * sl (Finsupp.single z 1) Wu := by
  have key : C u * hy P v = ∑ z, C (v z) * ∑ w, C (jac Sb' w z) * hz P w := by
    rw [hy_def, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw : u * v w = ∑ z, jac Sb' w z * v z := (congrFun hv w).symm
    rw [← mul_assoc, ← map_mul, hw, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_mul]
    ring
  rw [hy_subst hSb0, key, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [sl_single_adjoint hPsym hP0 hSb0 hSb'0 hW z, mul_sub]

end Poincare

/-! ### Corollary 3: the norm forms -/

section Norm

variable [IsUltrametricDist K] [Fintype σ] [DecidableEq σ] {P : MvPowerSeries (σ ⊕ σ) K}

omit [DecidableEq σ] in
/-- A combination, with constant coefficients of norm `≤ 1`, of the linear slices of an integral
series is integral. -/
theorem norm_coeff_sum_C_mul_sl_le {F : MvPowerSeries (σ ⊕ σ) K} (hF : ∀ e, ‖coeff e F‖ ≤ 1)
    {v : σ → K} (hv : ∀ z, ‖v z‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a (∑ z, C (v z) * sl (Finsupp.single z 1) F)‖ ≤ 1 := by
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun z _ ↦ ?_
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_mul (hv z) (norm_coeff_sl_le hF _ a) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

/-- **Corollary 3, for the defect.** If the unit `Vu(x, y) = P(x, Sp(y)) / P(x, y) ^ p` is
integral and the coefficients `v` have norm `≤ 1`, the defect `p · h - h ∘ Sp` of `h = hy P v`
is integral. -/
theorem norm_coeff_defect_le (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) {p : ℕ}
    {Sp : σ → MvPowerSeries σ K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    {Vu : MvPowerSeries (σ ⊕ σ) K}
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1) {v : σ → K} (hv : ∀ z, ‖v z‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a (C (p : K) * hy P v - (hy P v).subst Sp)‖ ≤ 1 := by
  rw [defect_eq_neg_sum hPsym hP0 hSp0 hVP v, map_neg, norm_neg]
  exact norm_coeff_sum_C_mul_sl_le hVu hv a

/-- **Corollary 3, for the adjoint comparison.** If the series
`Wu(x, y) = P(x, Sb(y)) / P(Sb'(x), y)` is integral and the eigenvector `v` of the Jacobian of
`Sb'` (with the eigenvalue `u`) has coefficients of norm `≤ 1`, the series `h ∘ Sb - u · h`,
for `h = hy P v`, is integral. -/
theorem norm_coeff_adjoint_le (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    {Sb Sb' : σ → MvPowerSeries σ K} (hSb0 : ∀ i, constantCoeff (Sb i) = 0)
    (hSb'0 : ∀ i, constantCoeff (Sb' i) = 0) {Wu : MvPowerSeries (σ ⊕ σ) K}
    (hW : Wu * P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y)))
    {v : σ → K} {u : K} (hv : Matrix.mulVec (jac Sb') v = u • v) (hWu : ∀ e, ‖coeff e Wu‖ ≤ 1)
    (hv1 : ∀ z, ‖v z‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a ((hy P v).subst Sb - C u * hy P v)‖ ≤ 1 := by
  rw [adjoint_of_poincare hPsym hP0 hSb0 hSb'0 hW hv]
  exact norm_coeff_sum_C_mul_sl_le hWu hv1 a

end Norm

end Tate.PoincareDefect
