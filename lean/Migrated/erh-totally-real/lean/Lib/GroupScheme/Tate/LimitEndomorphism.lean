import Mathlib

/-!
# Coefficientwise limits of families of integral power series; the limit of the iterates

Let `K` be a complete field with an ultrametric norm and `σ` a finite set of variables. A power
series `f` over `K` is *integral* if all its coefficients have norm `≤ 1`. A *family* is a
function `F : σ → MvPowerSeries σ K`; families are composed by substitution,
`comp F G = fun i ↦ (F i).subst G`, which is defined when the series `G i` have constant term
zero. In this file "integral" is always written out as `∀ a, ‖coeff a f‖ ≤ 1`.

## Main definitions

* `CongrBelow ε m f g`: the coefficients of `f` and `g` in the degrees `< m` differ by at most
  `ε` in norm.
* `comp F G`: the composition of two families.
* `iter F k`: the `k`-fold iterate of a family `F` under substitution.

## Main results

* (L0) `congrBelow_refl`, `congrBelow_symm`, `congrBelow_trans`, `congrBelow_mono`,
  `congrBelow_anti`; `norm_coeff_add_le`, `norm_coeff_mul_le`, `norm_coeff_pow_le`,
  `norm_coeff_prod_le`, `norm_coeff_subst_le`, `norm_coeff_comp_le`, `norm_coeff_iter_le`: the
  integral series are closed under the ring operations and under substitution of integral
  families with constant terms zero.
* (L1) `congrBelow_mul`, `congrBelow_pow`, `congrBelow_prod`, `congrBelow_subst`,
  `congrBelow_comp`, `congrBelow_iter`: the congruence is compatible with products, with
  substitution and with iteration.
* (L2) `eq_of_forall_congrBelow`: two series which are congruent up to `c ^ N` below every
  degree, for every `N`, are equal (`0 ≤ c < 1`).
* (L3) `exists_limit`: a sequence of integral families with constant terms zero whose
  consecutive terms become congruent has a coefficientwise limit, which is an integral family
  with constant terms zero.
* (L4) `exists_limit_iter`: if `S (n + 1)` is the `q`-fold iterate of `S n` and the sequence
  converges coefficientwise, the limit `E` satisfies `iter E q = E`, commutes with every integral
  family which commutes with all `S n`, and inherits the eigen-series of the `S n`.
* (L5) `iter_add`, `iter_one`, `subst_iter_comm`: the iterates.
-/

open MvPowerSeries Filter Topology

namespace Tate.LimitEndomorphism

variable {K : Type*} [NormedField K] {σ : Type*}

/-! ### Definitions -/

/-- `f` and `g` agree up to `ε` below degree `m`. -/
def CongrBelow (ε : ℝ) (m : ℕ) (f g : MvPowerSeries σ K) : Prop :=
  ∀ a : σ →₀ ℕ, a.degree < m → ‖coeff a f - coeff a g‖ ≤ ε

/-- The composition of two families of power series: the family `F` with the family `G`
substituted for the variables. -/
noncomputable def comp (F G : σ → MvPowerSeries σ K) : σ → MvPowerSeries σ K :=
  fun i ↦ (F i).subst G

/-- The `k`-fold iterate of a family under substitution: `iter F 0 = X` and
`iter F (k + 1) i = (iter F k i).subst F`. -/
noncomputable def iter (F : σ → MvPowerSeries σ K) : ℕ → σ → MvPowerSeries σ K
  | 0 => X
  | k + 1 => fun i ↦ (iter F k i).subst F

/-- The components of the composition of two families. -/
theorem comp_apply (F G : σ → MvPowerSeries σ K) (i : σ) : comp F G i = (F i).subst G :=
  rfl

/-- The iterate of order zero is the family of the variables. -/
theorem iter_zero (F : σ → MvPowerSeries σ K) : iter F 0 = X :=
  rfl

/-- The iterate of order `k + 1` is the iterate of order `k` with `F` substituted. -/
theorem iter_succ (F : σ → MvPowerSeries σ K) (k : ℕ) (i : σ) :
    iter F (k + 1) i = (iter F k i).subst F :=
  rfl

/-- The iterate of order `k + 1` is the composition of the iterate of order `k` with `F`. -/
theorem iter_succ_eq_comp (F : σ → MvPowerSeries σ K) (k : ℕ) :
    iter F (k + 1) = comp (iter F k) F :=
  rfl

/-! ### (L5) The iterates -/

/-- The composition of two families with constant terms zero has constant terms zero. -/
theorem constantCoeff_comp [Finite σ] {F G : σ → MvPowerSeries σ K}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (hG0 : ∀ i, constantCoeff (G i) = 0) (i : σ) :
    constantCoeff (comp F G i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hG0) hG0 (hF0 i)

/-- The iterates of a family with constant terms zero have constant terms zero. -/
theorem constantCoeff_iter [Finite σ] {F : σ → MvPowerSeries σ K}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (k : ℕ) (i : σ) :
    constantCoeff (iter F k i) = 0 := by
  induction k generalizing i with
  | zero => exact constantCoeff_X i
  | succ k ih => exact constantCoeff_comp ih hF0 i

/-- The iterate of order one of a family with constant terms zero is the family. -/
theorem iter_one [Finite σ] {F : σ → MvPowerSeries σ K} (hF0 : ∀ i, constantCoeff (F i) = 0) :
    iter F 1 = F :=
  funext fun i ↦ subst_X (hasSubst_of_constantCoeff_zero hF0) i

/-- The iterate of order `k + l` is the iterate of order `k` with the iterate of order `l`
substituted. -/
theorem iter_add [Finite σ] {F : σ → MvPowerSeries σ K} (hF0 : ∀ i, constantCoeff (F i) = 0)
    (k l : ℕ) (i : σ) : iter F (k + l) i = (iter F k i).subst (iter F l) := by
  induction l with
  | zero => exact (congrFun subst_self (iter F k i)).symm
  | succ l ih =>
    calc iter F (k + (l + 1)) i = (iter F (k + l) i).subst F := rfl
      _ = ((iter F k i).subst (iter F l)).subst F := by rw [ih]
      _ = (iter F k i).subst (iter F (l + 1)) :=
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_iter hF0 l))
          (hasSubst_of_constantCoeff_zero hF0) _

/-- If a family `F` commutes with a family `T` (both with constant terms zero), then every
iterate of `F` commutes with `T`. -/
theorem subst_iter_comm [Finite σ] {F T : σ → MvPowerSeries σ K}
    (hF0 : ∀ i, constantCoeff (F i) = 0) (hT0 : ∀ i, constantCoeff (T i) = 0)
    (h : ∀ i, (T i).subst F = (F i).subst T) (k : ℕ) (i : σ) :
    (T i).subst (iter F k) = (iter F k i).subst T := by
  have hF := hasSubst_of_constantCoeff_zero hF0
  have hT := hasSubst_of_constantCoeff_zero hT0
  induction k generalizing i with
  | zero => exact (congrFun subst_self (T i)).trans (subst_X hT i).symm
  | succ k ih =>
    have hk := hasSubst_of_constantCoeff_zero (constantCoeff_iter hF0 k)
    calc (T i).subst (iter F (k + 1)) = ((T i).subst (iter F k)).subst F :=
          (subst_comp_subst_apply hk hF (T i)).symm
      _ = ((iter F k i).subst T).subst F := by rw [ih]
      _ = (iter F k i).subst (fun s ↦ (T s).subst F) := subst_comp_subst_apply hT hF _
      _ = (iter F k i).subst (fun s ↦ (F s).subst T) :=
          congrArg (fun G ↦ (iter F k i).subst G) (funext h)
      _ = ((iter F k i).subst F).subst T := (subst_comp_subst_apply hF hT _).symm
      _ = (iter F (k + 1) i).subst T := rfl

/-! ### The monomials of a family with constant terms zero -/

/-- The monomial of an exponent `e`, evaluated at a family with constant terms zero, has no
terms of degree `< |e|`. -/
theorem coeff_finsuppProd_eq_zero {F : σ → MvPowerSeries σ K}
    (hF0 : ∀ i, constantCoeff (F i) = 0) {a e : σ →₀ ℕ} (h : a.degree < e.degree) :
    coeff a (e.prod fun s k ↦ F s ^ k) = 0 := by
  apply coeff_of_lt_order
  calc (a.degree : ℕ∞) < (e.degree : ℕ∞) := by exact_mod_cast h
    _ = ∑ i ∈ e.support, (e i : ℕ∞) := by rw [Finsupp.degree_apply]; push_cast; rfl
    _ ≤ ∑ i ∈ e.support, (F i ^ e i).order :=
      Finset.sum_le_sum fun i _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (hF0 i)
    _ ≤ (e.prod fun s k ↦ F s ^ k).order := le_order_prod _ _

/-! ### (L0), (L2) The congruence: the facts which hold for every norm -/

/-- Every series is congruent to itself. -/
theorem congrBelow_refl {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) (f : MvPowerSeries σ K) :
    CongrBelow ε m f f := fun a _ ↦ by
  rw [sub_self, norm_zero]
  exact hε

/-- The congruence is symmetric. -/
theorem congrBelow_symm {ε : ℝ} {m : ℕ} {f g : MvPowerSeries σ K} (h : CongrBelow ε m f g) :
    CongrBelow ε m g f := fun a ha ↦ by
  rw [norm_sub_rev]
  exact h a ha

/-- The congruence is monotone in the bound `ε`. -/
theorem congrBelow_mono {ε ε' : ℝ} (hε : ε ≤ ε') {m : ℕ} {f g : MvPowerSeries σ K}
    (h : CongrBelow ε m f g) : CongrBelow ε' m f g := fun a ha ↦ (h a ha).trans hε

/-- The congruence is antitone in the degree `m`. -/
theorem congrBelow_anti {ε : ℝ} {m m' : ℕ} (hm : m' ≤ m) {f g : MvPowerSeries σ K}
    (h : CongrBelow ε m f g) : CongrBelow ε m' f g := fun a ha ↦ h a (ha.trans_le hm)

/-- (L2) Two series which are congruent up to `c ^ N` below every degree, for every `N`, with
`0 ≤ c < 1`, are equal. -/
theorem eq_of_forall_congrBelow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {f g : MvPowerSeries σ K}
    (h : ∀ N m, CongrBelow (c ^ N) m f g) : f = g := by
  ext a
  have h1 : ∀ N : ℕ, ‖coeff a f - coeff a g‖ ≤ c ^ N := fun N ↦
    h N (a.degree + 1) a (Nat.lt_succ_self _)
  have h2 : ‖coeff a f - coeff a g‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1) h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- The series `1` is integral. -/
theorem norm_coeff_one_le (a : σ →₀ ℕ) : ‖coeff a (1 : MvPowerSeries σ K)‖ ≤ 1 := by
  classical
  rw [coeff_one]
  split_ifs <;> simp

/-- The variables are integral series. -/
theorem norm_coeff_X_le (i : σ) (a : σ →₀ ℕ) : ‖coeff a (X i : MvPowerSeries σ K)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

/-- The negative of an integral series is integral. -/
theorem norm_coeff_neg_le {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a (-f)‖ ≤ 1 := by
  rw [map_neg, norm_neg]
  exact hf a

variable [IsUltrametricDist K]

/-! ### The ultrametric inequality -/

/-- The ultrametric inequality for a sum of two elements. -/
theorem norm_add_le_of_le {ε : ℝ} {x y : K} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) : ‖x + y‖ ≤ ε :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

/-- The ultrametric inequality for a difference of two elements. -/
theorem norm_sub_le_of_le {ε : ℝ} {x y : K} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) : ‖x - y‖ ≤ ε := by
  rw [sub_eq_add_neg]
  exact norm_add_le_of_le hx (by rwa [norm_neg])

/-- The ultrametric inequality for a finite sum. -/
theorem norm_sum_le_of_le {ι : Type*} {ε : ℝ} (hε : 0 ≤ ε) (s : Finset ι) {x : ι → K}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ ε) : ‖∑ i ∈ s, x i‖ ≤ ε :=
  Finset.sum_induction x (‖·‖ ≤ ε) (fun _ _ ↦ norm_add_le_of_le) (by rwa [norm_zero]) hx

/-- If `x ≡ x'` and `y ≡ y'` up to `ε`, and `x'`, `y` have norm `≤ 1`, then `x y ≡ x' y'` up to
`ε`. -/
theorem norm_mul_sub_mul_le {ε : ℝ} {x x' y y' : K} (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hx : ‖x - x'‖ ≤ ε) (hy' : ‖y - y'‖ ≤ ε) : ‖x * y - x' * y'‖ ≤ ε := by
  have h : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_mul]
    calc ‖x - x'‖ * ‖y‖ ≤ ε * 1 :=
          mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
      _ = ε := mul_one ε
  · rw [norm_mul]
    calc ‖x'‖ * ‖y - y'‖ ≤ 1 * ε := mul_le_mul hx' hy' (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

/-- If the consecutive terms of a sequence differ by at most `ε` from the index `n₀` on, then
any two terms of index `≥ n₀` differ by at most `ε`. -/
theorem norm_sub_le_of_forall_succ {ε : ℝ} (hε : 0 ≤ ε) {x : ℕ → K} {n₀ : ℕ}
    (h : ∀ n ≥ n₀, ‖x (n + 1) - x n‖ ≤ ε) (n : ℕ) (hn : n₀ ≤ n) (n' : ℕ) (hn' : n₀ ≤ n') :
    ‖x n - x n'‖ ≤ ε := by
  have key : ∀ k, n₀ ≤ k → ‖x k - x n₀‖ ≤ ε := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rwa [sub_self, norm_zero]
    | succ k hk ih =>
      have e : x (k + 1) - x n₀ = (x (k + 1) - x k) + (x k - x n₀) := by ring
      rw [e]
      exact norm_add_le_of_le (h k hk) ih
  rw [← sub_sub_sub_cancel_right (x n) (x n') (x n₀)]
  exact norm_sub_le_of_le (key n hn) (key n' hn')

/-! ### (L0) Integral series -/

/-- The sum of two integral series is integral. -/
theorem norm_coeff_add_le {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (f + g)‖ ≤ 1 := by
  rw [map_add]
  exact norm_add_le_of_le (hf a) (hg a)

/-- The difference of two integral series is integral. -/
theorem norm_coeff_sub_le {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (f - g)‖ ≤ 1 := by
  rw [map_sub]
  exact norm_sub_le_of_le (hf a) (hg a)

/-- The product of two integral series is integral. -/
theorem norm_coeff_mul_le {f g : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (f * g)‖ ≤ 1 := by
  classical
  rw [coeff_mul]
  refine norm_sum_le_of_le zero_le_one _ fun p _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- The powers of an integral series are integral. -/
theorem norm_coeff_pow_le {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1) (n : ℕ)
    (a : σ →₀ ℕ) : ‖coeff a (f ^ n)‖ ≤ 1 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero]
    exact norm_coeff_one_le a
  | succ n ih =>
    rw [pow_succ]
    exact norm_coeff_mul_le ih hf a

/-- A finite product of integral series is integral. -/
theorem norm_coeff_prod_le {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ K}
    (hf : ∀ i ∈ s, ∀ a, ‖coeff a (f i)‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (∏ i ∈ s, f i)‖ ≤ 1 :=
  Finset.prod_induction f (fun g ↦ ∀ a, ‖coeff a g‖ ≤ 1) (fun _ _ ↦ norm_coeff_mul_le)
    norm_coeff_one_le hf a

/-- A monomial evaluated at an integral family is an integral series. -/
theorem norm_coeff_finsuppProd_le {F : σ → MvPowerSeries σ K} (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1)
    (e a : σ →₀ ℕ) : ‖coeff a (e.prod fun s k ↦ F s ^ k)‖ ≤ 1 := by
  rw [Finsupp.prod]
  exact norm_coeff_prod_le _ (fun i _ ↦ norm_coeff_pow_le (hF i) _) a

/-- The substitution of an integral family with constant terms zero into an integral series is
an integral series. -/
theorem norm_coeff_subst_le [Finite σ] {f : MvPowerSeries σ K} {F : σ → MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1)
    (hF0 : ∀ i, constantCoeff (F i) = 0) (a : σ →₀ ℕ) : ‖coeff a (f.subst F)‖ ≤ 1 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hF0)]
  refine finsum_induction (‖·‖ ≤ 1) (by simp) (fun _ _ ↦ norm_add_le_of_le) fun e ↦ ?_
  simp only [smul_eq_mul, norm_mul]
  exact (mul_le_mul (hf e) (norm_coeff_finsuppProd_le hF e a) (norm_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- The composition of two integral families, the second with constant terms zero, is an
integral family. -/
theorem norm_coeff_comp_le [Finite σ] {F G : σ → MvPowerSeries σ K}
    (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1) (hG : ∀ i a, ‖coeff a (G i)‖ ≤ 1)
    (hG0 : ∀ i, constantCoeff (G i) = 0) (i : σ) (a : σ →₀ ℕ) : ‖coeff a (comp F G i)‖ ≤ 1 :=
  norm_coeff_subst_le (hF i) hG hG0 a

/-- The iterates of an integral family with constant terms zero are integral families. -/
theorem norm_coeff_iter_le [Finite σ] {F : σ → MvPowerSeries σ K}
    (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1) (hF0 : ∀ i, constantCoeff (F i) = 0) (k : ℕ) (i : σ)
    (a : σ →₀ ℕ) : ‖coeff a (iter F k i)‖ ≤ 1 := by
  induction k generalizing i a with
  | zero => exact norm_coeff_X_le i a
  | succ k ih => exact norm_coeff_comp_le ih hF hF0 i a

/-! ### (L0), (L1) The congruence is compatible with products and substitution -/

/-- The congruence is transitive, with the same bound (ultrametric inequality). -/
theorem congrBelow_trans {ε : ℝ} {m : ℕ} {f g h : MvPowerSeries σ K} (h₁ : CongrBelow ε m f g)
    (h₂ : CongrBelow ε m g h) : CongrBelow ε m f h := fun a ha ↦ by
  rw [← sub_add_sub_cancel (coeff a f) (coeff a g) (coeff a h)]
  exact norm_add_le_of_le (h₁ a ha) (h₂ a ha)

/-- (L1) The congruence is compatible with products of integral series. -/
theorem congrBelow_mul {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {f f' g g' : MvPowerSeries σ K}
    (hf' : ∀ a, ‖coeff a f'‖ ≤ 1) (hg : ∀ a, ‖coeff a g‖ ≤ 1) (h₁ : CongrBelow ε m f f')
    (h₂ : CongrBelow ε m g g') : CongrBelow ε m (f * g) (f' * g') := by
  classical
  intro a ha
  rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le hε _ fun p hp ↦ ?_
  have hpm : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : p.1.degree + p.2.degree = a.degree := by rw [← hpm, map_add]
  exact norm_mul_sub_mul_le (hf' _) (hg _) (h₁ _ (by omega)) (h₂ _ (by omega))

/-- (L1) The congruence is compatible with powers of integral series. -/
theorem congrBelow_pow {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {f f' : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hf' : ∀ a, ‖coeff a f'‖ ≤ 1) (h : CongrBelow ε m f f')
    (n : ℕ) : CongrBelow ε m (f ^ n) (f' ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact congrBelow_refl hε m 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact congrBelow_mul hε (norm_coeff_pow_le hf' n) hf ih h

/-- (L1) The congruence is compatible with finite products of integral series. -/
theorem congrBelow_prod {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {ι : Type*} (s : Finset ι)
    {f f' : ι → MvPowerSeries σ K} (hf : ∀ i ∈ s, ∀ a, ‖coeff a (f i)‖ ≤ 1)
    (hf' : ∀ i ∈ s, ∀ a, ‖coeff a (f' i)‖ ≤ 1) (h : ∀ i ∈ s, CongrBelow ε m (f i) (f' i)) :
    CongrBelow ε m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact congrBelow_refl hε m 1
  | cons i s hi ih =>
    have hi' : i ∈ Finset.cons i s hi := Finset.mem_cons.mpr (Or.inl rfl)
    have hs : ∀ j ∈ s, j ∈ Finset.cons i s hi := fun j hj ↦ Finset.mem_cons.mpr (Or.inr hj)
    rw [Finset.prod_cons, Finset.prod_cons]
    exact congrBelow_mul hε (hf' i hi') (norm_coeff_prod_le s fun j hj ↦ hf j (hs j hj))
      (h i hi') (ih (fun j hj ↦ hf j (hs j hj)) (fun j hj ↦ hf' j (hs j hj))
        fun j hj ↦ h j (hs j hj))

/-- (L1) The congruence is compatible with the evaluation of a monomial at integral families. -/
theorem congrBelow_finsuppProd {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {F F' : σ → MvPowerSeries σ K}
    (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1) (hF' : ∀ i a, ‖coeff a (F' i)‖ ≤ 1)
    (h : ∀ i, CongrBelow ε m (F i) (F' i)) (e : σ →₀ ℕ) :
    CongrBelow ε m (e.prod fun s k ↦ F s ^ k) (e.prod fun s k ↦ F' s ^ k) := by
  rw [Finsupp.prod, Finsupp.prod]
  exact congrBelow_prod hε _ (fun i _ ↦ norm_coeff_pow_le (hF i) _)
    (fun i _ ↦ norm_coeff_pow_le (hF' i) _) fun i _ ↦ congrBelow_pow hε (hF i) (hF' i) (h i) _

/-- (L1) The congruence is compatible with substitution: if `f ≡ f'` and `F i ≡ F' i` for the
integral families `F`, `F'` with constant terms zero, then `f ∘ F ≡ f' ∘ F'`. -/
theorem congrBelow_subst [Finite σ] {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} {f f' : MvPowerSeries σ K}
    {F F' : σ → MvPowerSeries σ K} (hf' : ∀ a, ‖coeff a f'‖ ≤ 1)
    (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1) (hF0 : ∀ i, constantCoeff (F i) = 0)
    (hF' : ∀ i a, ‖coeff a (F' i)‖ ≤ 1) (hF'0 : ∀ i, constantCoeff (F' i) = 0)
    (hff' : CongrBelow ε m f f') (hFF' : ∀ i, CongrBelow ε m (F i) (F' i)) :
    CongrBelow ε m (f.subst F) (f'.subst F') := by
  intro a ha
  have hS := hasSubst_of_constantCoeff_zero hF0
  have hS' := hasSubst_of_constantCoeff_zero hF'0
  rw [coeff_subst hS, coeff_subst hS',
    ← finsum_sub_distrib (coeff_subst_finite hS f a) (coeff_subst_finite hS' f' a)]
  refine finsum_induction (‖·‖ ≤ ε) (by rwa [norm_zero]) (fun _ _ ↦ norm_add_le_of_le)
    fun e ↦ ?_
  simp only [smul_eq_mul]
  by_cases he : a.degree < e.degree
  · rw [coeff_finsuppProd_eq_zero hF0 he, coeff_finsuppProd_eq_zero hF'0 he, mul_zero,
      mul_zero, sub_zero, norm_zero]
    exact hε
  · exact norm_mul_sub_mul_le (hf' e) (norm_coeff_finsuppProd_le hF e a) (hff' e (by omega))
      (congrBelow_finsuppProd hε hF hF' hFF' e a ha)

/-- (L1) The congruence is compatible with the composition of integral families. -/
theorem congrBelow_comp [Finite σ] {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ}
    {F F' G G' : σ → MvPowerSeries σ K} (hF' : ∀ i a, ‖coeff a (F' i)‖ ≤ 1)
    (hG : ∀ i a, ‖coeff a (G i)‖ ≤ 1) (hG0 : ∀ i, constantCoeff (G i) = 0)
    (hG' : ∀ i a, ‖coeff a (G' i)‖ ≤ 1) (hG'0 : ∀ i, constantCoeff (G' i) = 0)
    (hFF' : ∀ i, CongrBelow ε m (F i) (F' i)) (hGG' : ∀ i, CongrBelow ε m (G i) (G' i))
    (i : σ) : CongrBelow ε m (comp F G i) (comp F' G' i) :=
  congrBelow_subst hε (hF' i) hG hG0 hG' hG'0 (hFF' i) hGG'

/-- (L1) The congruence is compatible with the iterates of integral families with constant
terms zero. -/
theorem congrBelow_iter [Finite σ] {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ}
    {F F' : σ → MvPowerSeries σ K} (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1)
    (hF0 : ∀ i, constantCoeff (F i) = 0) (hF' : ∀ i a, ‖coeff a (F' i)‖ ≤ 1)
    (hF'0 : ∀ i, constantCoeff (F' i) = 0) (h : ∀ i, CongrBelow ε m (F i) (F' i)) (k : ℕ)
    (i : σ) : CongrBelow ε m (iter F k i) (iter F' k i) := by
  induction k generalizing i with
  | zero => exact congrBelow_refl hε m (X i)
  | succ k ih =>
    exact congrBelow_comp hε (norm_coeff_iter_le hF' hF'0 k) hF hF0 hF' hF'0 ih h i

/-! ### (L3) Limits -/

/-- (L3) A sequence of integral families with constant terms zero, whose consecutive terms are
eventually congruent up to `c ^ N` below every degree (`0 ≤ c < 1`), has a coefficientwise
limit: an integral family with constant terms zero which is eventually congruent to the terms of
the sequence. -/
theorem exists_limit [CompleteSpace K] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {F : ℕ → σ → MvPowerSeries σ K} (hF : ∀ n i a, ‖coeff a (F n i)‖ ≤ 1)
    (hF0 : ∀ n i, constantCoeff (F n i) = 0)
    (h : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (F (n + 1) i) (F n i)) :
    ∃ G : σ → MvPowerSeries σ K, (∀ i a, ‖coeff a (G i)‖ ≤ 1) ∧
      (∀ i, constantCoeff (G i) = 0) ∧
      ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (G i) (F n i) := by
  have key : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ n' ≥ n₀, ∀ i (a : σ →₀ ℕ), a.degree < m →
      ‖coeff a (F n i) - coeff a (F n' i)‖ ≤ c ^ N := by
    intro N m
    obtain ⟨n₀, hn₀⟩ := h N m
    exact ⟨n₀, fun n hn n' hn' i a ha ↦
      norm_sub_le_of_forall_succ (pow_nonneg hc0 N) (x := fun n ↦ coeff a (F n i))
        (fun k hk ↦ hn₀ k hk i a ha) n hn n' hn'⟩
  have hcau : ∀ i (a : σ →₀ ℕ), CauchySeq fun n ↦ coeff a (F n i) := by
    intro i a
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
    obtain ⟨n₀, hn₀⟩ := key N (a.degree + 1)
    refine ⟨n₀, fun n hn n' hn' ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hn₀ n hn n' hn' i a (Nat.lt_succ_self _)).trans_lt hN
  choose G hG using fun i a ↦ cauchySeq_tendsto_of_complete (hcau i a)
  refine ⟨G, fun i a ↦ ?_, fun i ↦ ?_, fun N m ↦ ?_⟩
  · exact le_of_tendsto' (hG i a).norm fun n ↦ hF n i a
  · have h0 : (fun n ↦ coeff 0 (F n i)) = fun _ ↦ (0 : K) := funext fun n ↦ hF0 n i
    have ht := hG i 0
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · obtain ⟨n₀, hn₀⟩ := key N m
    refine ⟨n₀, fun n hn i a ha ↦ ?_⟩
    have ht : Tendsto (fun n' ↦ ‖coeff a (F n' i) - coeff a (F n i)‖) atTop
        (𝓝 ‖G i a - coeff a (F n i)‖) := ((hG i a).sub_const _).norm
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨n₀, fun n' hn' ↦ hn₀ n' hn' n hn i a ha⟩)

/-! ### (L4) The limit of the iterates -/

/-- (L4) Let `S` be a sequence of integral families with constant terms zero such that
`S (n + 1)` is the `q`-fold iterate of `S n` and the consecutive terms are eventually congruent
up to `c ^ N` below every degree (`0 ≤ c < 1`). Then there is an integral family `E` with
constant terms zero such that: (a) `E` is the coefficientwise limit of the `S n`; (b) the
`q`-fold iterate of `E` is `E`; (c) `E` commutes with every integral family `T` with constant
terms zero which commutes with all the `S n`; (d) if `g ∘ S n` tends to `u g` for an integral
series `g` and a scalar `u`, then `g ∘ E = u g`; (e) the linear coefficients of `E` are the
limits of the linear coefficients of the `S n`. -/
theorem exists_limit_iter [Finite σ] [CompleteSpace K] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (q : ℕ) {S : ℕ → σ → MvPowerSeries σ K} (hS : ∀ n i a, ‖coeff a (S n i)‖ ≤ 1)
    (hS0 : ∀ n i, constantCoeff (S n i) = 0) (hq : ∀ n, S (n + 1) = iter (S n) q)
    (h : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (S (n + 1) i) (S n i)) :
    ∃ E : σ → MvPowerSeries σ K, (∀ i a, ‖coeff a (E i)‖ ≤ 1) ∧
      (∀ i, constantCoeff (E i) = 0) ∧
      (∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (E i) (S n i)) ∧
      iter E q = E ∧
      (∀ T : σ → MvPowerSeries σ K, (∀ i a, ‖coeff a (T i)‖ ≤ 1) →
        (∀ i, constantCoeff (T i) = 0) → (∀ n i, (T i).subst (S n) = (S n i).subst T) →
        ∀ i, (T i).subst E = (E i).subst T) ∧
      (∀ (g : MvPowerSeries σ K) (u : K), (∀ a, ‖coeff a g‖ ≤ 1) →
        (∀ N m, ∃ n₀, ∀ n ≥ n₀, CongrBelow (c ^ N) m (g.subst (S n)) (C u * g)) →
        g.subst E = C u * g) ∧
      ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ i j,
        ‖coeff (Finsupp.single j 1) (E i) - coeff (Finsupp.single j 1) (S n i)‖ ≤ c ^ N := by
  obtain ⟨E, hE, hE0, hlim⟩ := exists_limit hc0 hc1 hS hS0 h
  refine ⟨E, hE, hE0, hlim, ?_, ?_, ?_, ?_⟩
  · funext i
    refine eq_of_forall_congrBelow hc0 hc1 fun N m ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hlim N m
    have h1 : CongrBelow (c ^ N) m (iter E q i) (iter (S n₀) q i) :=
      congrBelow_iter (pow_nonneg hc0 N) hE hE0 (hS n₀) (hS0 n₀) (hn₀ n₀ le_rfl) q i
    rw [← hq n₀] at h1
    exact congrBelow_trans h1 (congrBelow_symm (hn₀ (n₀ + 1) (Nat.le_succ _) i))
  · intro T hT hT0 hcomm i
    refine eq_of_forall_congrBelow hc0 hc1 fun N m ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hlim N m
    have hε := pow_nonneg hc0 N
    have h1 : CongrBelow (c ^ N) m ((T i).subst E) ((T i).subst (S n₀)) :=
      congrBelow_subst hε (hT i) hE hE0 (hS n₀) (hS0 n₀) (congrBelow_refl hε m _)
        (hn₀ n₀ le_rfl)
    have h2 : CongrBelow (c ^ N) m ((S n₀ i).subst T) ((E i).subst T) :=
      congrBelow_subst hε (hE i) hT hT0 hT hT0 (congrBelow_symm (hn₀ n₀ le_rfl i))
        fun j ↦ congrBelow_refl hε m _
    rw [hcomm n₀ i] at h1
    exact congrBelow_trans h1 h2
  · intro g u hg hgu
    refine eq_of_forall_congrBelow hc0 hc1 fun N m ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hlim N m
    obtain ⟨n₁, hn₁⟩ := hgu N m
    have hε := pow_nonneg hc0 N
    have h1 : CongrBelow (c ^ N) m (g.subst E) (g.subst (S (max n₀ n₁))) :=
      congrBelow_subst hε hg hE hE0 (hS _) (hS0 _) (congrBelow_refl hε m _)
        (hn₀ _ (le_max_left _ _))
    exact congrBelow_trans h1 (hn₁ _ (le_max_right _ _))
  · intro N
    obtain ⟨n₀, hn₀⟩ := hlim N 2
    exact ⟨n₀, fun n hn i j ↦
      hn₀ n hn i _ ((Finsupp.degree_single j 1).trans_lt one_lt_two)⟩

end Tate.LimitEndomorphism
