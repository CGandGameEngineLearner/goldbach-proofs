import Mathlib

/-!
# The formal inverse function theorem for families of power series (node H1.M1)

Let `R` be a commutative ring and `σ`, `τ` finite index types. A *family* is a map
`Φ : τ → MvPowerSeries σ R`; it has *zero constant terms* if every `Φ i` has constant coefficient
zero. Families are composed by substitution. The *Jacobian* `jac Φ : Matrix τ σ R` of a family
is the matrix of the coefficients of its terms of degree one.

## Main results

* `coeff_subst_congr`: if `f` has no terms of degree `≤ 1` and two families with zero constant
  terms agree in the degrees `< n`, then the two substitutions in `f` agree in the degrees `≤ n`.
* `exists_rightInverse_of_jac_eq_one`, `exists_inverse_of_jac_eq_one`: a family
  `σ → MvPowerSeries σ R` with zero constant terms and Jacobian the identity matrix has a right
  inverse, which is a two-sided inverse.
* `exists_inverse`: a family `Φ : τ → MvPowerSeries σ R` with zero constant terms whose Jacobian
  has a two-sided inverse matrix `J'` has a two-sided inverse family with Jacobian `J'`.
* `eq_of_subst_eq_X`: the right inverse of such a family is unique.
* `subst_subst_cancel`, `subst_injective`, `subst_surjective`, `subst_bijective`: substitution of
  mutually inverse families gives mutually inverse bijections of the rings of power series.
* `jac_subst`: the Jacobian of a composition is the product of the Jacobians.
* `conj`, `conj_spec`, `constantCoeff_conj`, `conj_X`, `conj_comp`, `jac_conj`, `subst_conj`:
  an endomorphism `S` written in new coordinates.

The construction of the right inverse (successive approximation `Ψ ↦ X - N ∘ Ψ`) is the one of
`New.CyclicCarries.formalInverse`; it is repeated here so that this file imports Mathlib only.
-/

open MvPowerSeries

namespace Tate.FormalInverse

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-! ### Exponents and monomials in a family -/

/-- A nonzero exponent is the sum of an exponent and the exponent of one variable. -/
theorem exists_eq_add_single {e : σ →₀ ℕ} (he : e ≠ 0) :
    ∃ (e' : σ →₀ ℕ) (j : σ), e = e' + Finsupp.single j 1 := by
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
    by_contra! hc
    exact he (Finsupp.ext hc)
  exact ⟨e - Finsupp.single j 1, j, (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))).symm⟩

/-- A series with constant coefficient zero and with all coefficients of degree one zero has no
terms of degree `≤ 1`. -/
theorem coeff_eq_zero_of_degree_le_one {f : MvPowerSeries σ R} (h0 : constantCoeff f = 0)
    (h1 : ∀ j, coeff (Finsupp.single j 1) f = 0) {e : σ →₀ ℕ} (he : e.degree ≤ 1) :
    coeff e f = 0 := by
  by_cases h : e = 0
  · rw [h, coeff_zero_eq_constantCoeff_apply, h0]
  · obtain ⟨e', j, rfl⟩ := exists_eq_add_single h
    rw [map_add, Finsupp.degree_single] at he
    have he' : e' = 0 := (Finsupp.degree_eq_zero_iff e').mp (by omega)
    rw [he', zero_add]
    exact h1 j

/-- If the series `a i` have constant coefficient zero, the monomial `∏ i, a i ^ e i` has order at
least the degree of `e`. -/
theorem degree_le_order_monomial {a : σ → MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (e : σ →₀ ℕ) :
    (e.degree : ℕ∞) ≤ (e.prod fun i k ↦ a i ^ k).order := by
  rw [Finsupp.degree_apply, Finsupp.prod, Nat.cast_sum]
  exact (Finset.sum_le_sum fun i _ ↦ le_order_pow_of_constantCoeff_eq_zero (e i) (ha0 i)).trans
    (le_order_prod _ _)

/-- If two families `a`, `b` have zero constant terms and every `a i - b i` has order at least
`n`, then the difference of the monomials `∏ i, a i ^ e i` and `∏ i, b i ^ e i` has order at
least `n + (deg e - 1)`. -/
theorem le_order_monomial_sub_monomial {a b : σ → MvPowerSeries τ R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (hb0 : ∀ i, constantCoeff (b i) = 0) {n : ℕ}
    (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order) (e : σ →₀ ℕ) :
    ((n + (e.degree - 1) : ℕ) : ℕ∞) ≤
      ((e.prod fun i k ↦ a i ^ k) - e.prod fun i k ↦ b i ^ k).order := by
  suffices H : ∀ (m : ℕ) (e : σ →₀ ℕ), e.degree = m → ((n + (m - 1) : ℕ) : ℕ∞) ≤
      ((e.prod fun i k ↦ a i ^ k) - e.prod fun i k ↦ b i ^ k).order from H _ e rfl
  intro m
  induction m with
  | zero =>
    intro e h
    rw [(Finsupp.degree_eq_zero_iff e).mp h, Finsupp.prod_zero_index, Finsupp.prod_zero_index,
      sub_self, order_zero]
    exact le_top
  | succ m ih =>
    intro e h
    have he : e ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at h
      exact Nat.succ_ne_zero m h.symm
    obtain ⟨e', j, rfl⟩ := exists_eq_add_single he
    rw [map_add, Finsupp.degree_single] at h
    have hdeg : e'.degree = m := by omega
    have hprod (c : σ → MvPowerSeries τ R) : ((e' + Finsupp.single j 1).prod fun i k ↦ c i ^ k) =
        (e'.prod fun i k ↦ c i ^ k) * c j := by
      rw [Finsupp.prod_add_index' (h := fun i k ↦ c i ^ k) (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i k ↦ c i ^ k) (pow_zero _), pow_one]
    rw [hprod a, hprod b, show (e'.prod fun i k ↦ a i ^ k) * a j - (e'.prod fun i k ↦ b i ^ k) * b j
      = (e'.prod fun i k ↦ a i ^ k) * (a j - b j)
        + ((e'.prod fun i k ↦ a i ^ k) - e'.prod fun i k ↦ b i ^ k) * b j by ring]
    refine le_trans (le_min ?_ ?_) min_order_le_add
    · calc ((n + (m + 1 - 1) : ℕ) : ℕ∞) = (m : ℕ∞) + n := by
            rw [Nat.add_sub_cancel, Nat.cast_add, add_comm]
        _ ≤ (e'.prod fun i k ↦ a i ^ k).order + (a j - b j).order :=
            add_le_add (hdeg ▸ degree_le_order_monomial ha0 e') (hab j)
        _ ≤ _ := le_order_mul
    · calc ((n + (m + 1 - 1) : ℕ) : ℕ∞) ≤ ((n + (m - 1) : ℕ) : ℕ∞) + 1 := by
            exact_mod_cast (by omega : n + (m + 1 - 1) ≤ n + (m - 1) + 1)
        _ ≤ ((e'.prod fun i k ↦ a i ^ k) - e'.prod fun i k ↦ b i ^ k).order + (b j).order :=
            add_le_add (ih e' hdeg) (one_le_order_iff_constCoeff_eq_zero.mpr (hb0 j))
        _ ≤ _ := le_order_mul

/-! ### Substitution and low degrees -/

/-- If `f` has no terms of degree `< n` and the family `A` has zero constant terms, then
`f ∘ A` has no terms of degree `< n`. -/
theorem coeff_subst_eq_zero [Finite σ] {A : σ → MvPowerSeries τ R}
    (hA0 : ∀ i, constantCoeff (A i) = 0) {f : MvPowerSeries σ R} {n : ℕ}
    (hf : ∀ e : σ →₀ ℕ, e.degree < n → coeff e f = 0) {m : τ →₀ ℕ} (hm : m.degree < n) :
    coeff m (f.subst A) = 0 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hA0)]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases he : e.degree < n
  · rw [hf e he, zero_smul]
  · have h0 : coeff m (e.prod fun s k ↦ A s ^ k) = 0 := by
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (degree_le_order_monomial hA0 e)
      exact_mod_cast lt_of_lt_of_le hm (not_lt.mp he)
    rw [h0, smul_zero]

/-- The key lemma. If `f` has no terms of degree `≤ 1` and two families `A`, `B` with zero
constant terms agree in all degrees `< n`, then `f ∘ A` and `f ∘ B` agree in all degrees `≤ n`. -/
theorem coeff_subst_congr [Finite σ] {A B : σ → MvPowerSeries τ R}
    (hA0 : ∀ i, constantCoeff (A i) = 0) (hB0 : ∀ i, constantCoeff (B i) = 0)
    {f : MvPowerSeries σ R} (hf : ∀ e : σ →₀ ℕ, e.degree ≤ 1 → coeff e f = 0) {n : ℕ}
    (hAB : ∀ i (m : τ →₀ ℕ), m.degree < n → coeff m (A i) = coeff m (B i)) {m : τ →₀ ℕ}
    (hm : m.degree ≤ n) : coeff m (f.subst A) = coeff m (f.subst B) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hA0),
    coeff_subst (hasSubst_of_constantCoeff_zero hB0)]
  refine finsum_congr fun e ↦ ?_
  by_cases he : e.degree ≤ 1
  · rw [hf e he, zero_smul, zero_smul]
  · congr 1
    apply coeff_eq_of_lt_order_sub
    have hn : ∀ i, (n : ℕ∞) ≤ (A i - B i).order := fun i ↦ nat_le_order fun d hd ↦ by
      rw [map_sub, hAB i d hd, sub_self]
    refine lt_of_lt_of_le ?_ (le_order_monomial_sub_monomial hA0 hB0 hn e)
    exact_mod_cast (by omega : m.degree < n + (e.degree - 1))

/-- Substitution commutes with a finite linear combination with constant coefficients. -/
theorem subst_sum_C_mul {ι : Type*} {G : σ → MvPowerSeries τ R} (hG : HasSubst G) (s : Finset ι)
    (c : ι → R) (f : ι → MvPowerSeries σ R) :
    (∑ k ∈ s, C (c k) * f k).subst G = ∑ k ∈ s, C (c k) * (f k).subst G := by
  rw [← coe_substAlgHom hG, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, coe_substAlgHom, subst_C]

/-- A linear combination with constant coefficients of series with constant coefficient zero has
constant coefficient zero. -/
theorem constantCoeff_sum_C_mul {ι : Type*} (s : Finset ι) (c : ι → R)
    {f : ι → MvPowerSeries σ R} (hf : ∀ k, constantCoeff (f k) = 0) :
    constantCoeff (∑ k ∈ s, C (c k) * f k) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, hf k, mul_zero]

/-- The coefficient of the variable `X j` in the linear form `∑ k, c k * X k` is `c j`. -/
theorem coeff_single_sum_C_mul_X [Fintype σ] (c : σ → R) (j : σ) :
    coeff (Finsupp.single j 1) (∑ k, C (c k) * (X k : MvPowerSeries σ R)) = c j := by
  classical
  rw [map_sum, Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_index_single_X]
    simp only [↓reduceIte, mul_one]
  · intro k _ hk
    rw [coeff_C_mul, coeff_index_single_X]
    simp only [Ne.symm hk, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Two nested linear combinations with constant coefficients combine to the linear combination
whose coefficients are those of the product matrix. -/
theorem sum_C_mul_sum_C_mul {ι κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix ι κ R)
    (B : Matrix κ μ R) (f : μ → MvPowerSeries σ R) (i : ι) :
    ∑ k, C (A i k) * ∑ m, C (B k m) * f m = ∑ m, C ((A * B) i m) * f m := by
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]

/-- The linear combination whose coefficients are a row of the identity matrix is one term. -/
theorem sum_C_one_mul {μ : Type*} [Fintype μ] [DecidableEq μ] (f : μ → MvPowerSeries σ R)
    (i : μ) : ∑ m, C ((1 : Matrix μ μ R) i m) * f m = f i := by
  rw [Finset.sum_eq_single i
    (fun m _ hm ↦ by rw [Matrix.one_apply_ne (Ne.symm hm), map_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ i) h), Matrix.one_apply_eq, map_one, one_mul]

/-- The family of the linear combinations `∑ i, A k i * Φ i` of the series of a family `Φ`, for a
matrix `A` of constants. -/
noncomputable def linComb {κ : Type*} [Fintype τ] (A : Matrix κ τ R)
    (Φ : τ → MvPowerSeries σ R) : κ → MvPowerSeries σ R :=
  fun k ↦ ∑ i, C (A k i) * Φ i

/-- Linear combinations of a family with zero constant terms have zero constant terms. -/
theorem constantCoeff_linComb {κ : Type*} [Fintype τ] (A : Matrix κ τ R)
    {Φ : τ → MvPowerSeries σ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (k : κ) :
    constantCoeff (linComb A Φ k) = 0 :=
  constantCoeff_sum_C_mul _ _ hΦ0

/-- Linear combinations of linear combinations are the linear combinations for the product
matrix. -/
theorem linComb_linComb {ι κ : Type*} [Fintype κ] [Fintype τ] (A : Matrix ι κ R)
    (B : Matrix κ τ R) (Φ : τ → MvPowerSeries σ R) :
    linComb A (linComb B Φ) = linComb (A * B) Φ :=
  funext fun i ↦ sum_C_mul_sum_C_mul A B Φ i

/-- The linear combinations for the identity matrix are the family itself. -/
theorem linComb_one [Fintype τ] [DecidableEq τ] (Φ : τ → MvPowerSeries σ R) :
    linComb (1 : Matrix τ τ R) Φ = Φ :=
  funext fun i ↦ sum_C_one_mul Φ i

/-- Substitution commutes with linear combinations. -/
theorem subst_linComb {κ υ : Type*} [Fintype τ] {G : σ → MvPowerSeries υ R} (hG : HasSubst G)
    (A : Matrix κ τ R) (F : τ → MvPowerSeries σ R) (k : κ) :
    (linComb A F k).subst G = linComb A (fun i ↦ (F i).subst G) k :=
  subst_sum_C_mul hG _ _ _

/-! ### Mutually inverse families -/

/-- If the family `B` is a right inverse of the family `A` (that is `A i ∘ B = X i` for all `i`),
then substituting `A` and then `B` in a series gives the series back. With the two families
exchanged this also gives `(f ∘ B) ∘ A = f` when `B i ∘ A = X i`. -/
theorem subst_subst_cancel [Finite σ] [Finite τ] {A : τ → MvPowerSeries σ R}
    {B : σ → MvPowerSeries τ R} (hA0 : ∀ i, constantCoeff (A i) = 0)
    (hB0 : ∀ j, constantCoeff (B j) = 0) (hAB : ∀ i, (A i).subst B = X i)
    (g : MvPowerSeries τ R) : (g.subst A).subst B = g := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hA0)
    (hasSubst_of_constantCoeff_zero hB0), show (fun i ↦ (A i).subst B) = X from funext hAB,
    subst_self, id_eq]

/-- For mutually inverse families `Φ`, `Ψ`: substituting `Ψ` and then `Φ` in a series gives the
series back. This is `subst_subst_cancel` with the two families exchanged. -/
theorem subst_subst_cancel' [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (f : MvPowerSeries σ R) : (f.subst Ψ).subst Φ = f :=
  subst_subst_cancel hΨ0 hΦ0 hΨΦ f

/-- If the family `Φ` has a right inverse `Ψ`, then `g ↦ g ∘ Φ` is injective. -/
theorem subst_injective [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΦΨ : ∀ i, (Φ i).subst Ψ = X i) :
    Function.Injective fun g : MvPowerSeries τ R ↦ g.subst Φ :=
  Function.LeftInverse.injective (g := fun f : MvPowerSeries σ R ↦ f.subst Ψ)
    (subst_subst_cancel hΦ0 hΨ0 hΦΨ)

/-- If the family `Φ` has a left inverse `Ψ`, then `g ↦ g ∘ Φ` is surjective. -/
theorem subst_surjective [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) :
    Function.Surjective fun g : MvPowerSeries τ R ↦ g.subst Φ :=
  fun f ↦ ⟨f.subst Ψ, subst_subst_cancel' hΦ0 hΨ0 hΨΦ f⟩

/-- For mutually inverse families `Φ`, `Ψ` the map `g ↦ g ∘ Φ` is a bijection from the series in
the variables indexed by `τ` to the series in the variables indexed by `σ`. -/
theorem subst_bijective [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΦΨ : ∀ i, (Φ i).subst Ψ = X i)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) :
    Function.Bijective fun g : MvPowerSeries τ R ↦ g.subst Φ :=
  ⟨subst_injective hΦ0 hΨ0 hΦΨ, subst_surjective hΦ0 hΨ0 hΨΦ⟩

/-! ### The Jacobian -/

/-- The Jacobian of a family `Φ : τ → MvPowerSeries σ R`: the entry at `(i, j)` is the coefficient
of the variable `X j` in `Φ i`. -/
noncomputable def jac (Φ : τ → MvPowerSeries σ R) : Matrix τ σ R :=
  Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (Φ i)

/-- The entries of the Jacobian. -/
theorem jac_apply (Φ : τ → MvPowerSeries σ R) (i : τ) (j : σ) :
    jac Φ i j = coeff (Finsupp.single j 1) (Φ i) :=
  rfl

/-- The Jacobian of the family of the variables is the identity matrix. -/
theorem jac_X [DecidableEq σ] : jac (X : σ → MvPowerSeries σ R) = 1 := by
  ext i j
  rw [jac_apply, coeff_index_single_X, Matrix.one_apply]
  simp only [eq_comm]

/-- The Jacobian of the family of linear combinations `∑ i, A k i * Φ i` is the product of the
matrix `A` and the Jacobian of `Φ`. -/
theorem jac_linComb {κ : Type*} [Fintype τ] (A : Matrix κ τ R) (Φ : τ → MvPowerSeries σ R) :
    jac (linComb A Φ) = A * jac Φ := by
  ext k j
  simp only [jac_apply, linComb, map_sum, coeff_C_mul, Matrix.mul_apply]

/-- The Jacobian of a composition of families with zero constant terms is the product of the
Jacobians. -/
theorem jac_subst {ι : Type*} [Fintype σ] {F : ι → MvPowerSeries σ R}
    {G : σ → MvPowerSeries τ R} (hF0 : ∀ i, constantCoeff (F i) = 0)
    (hG0 : ∀ j, constantCoeff (G j) = 0) :
    jac (fun i ↦ (F i).subst G) = jac F * jac G := by
  have hG := hasSubst_of_constantCoeff_zero hG0
  ext i j
  obtain ⟨L, hL⟩ : ∃ L : MvPowerSeries σ R, L = ∑ k, C (jac F i k) * X k := ⟨_, rfl⟩
  have hN : ∀ e : σ →₀ ℕ, e.degree < 2 → coeff e (F i - L) = 0 := fun e he ↦
    coeff_eq_zero_of_degree_le_one
      (by rw [map_sub, hF0, hL, constantCoeff_sum_C_mul _ _ constantCoeff_X, sub_zero])
      (fun k ↦ by rw [map_sub, hL, coeff_single_sum_C_mul_X, jac_apply, sub_self]) (by omega)
  have hj : (Finsupp.single j 1 : τ →₀ ℕ).degree < 2 := by
    rw [Finsupp.degree_single]
    norm_num
  show coeff (Finsupp.single j 1) ((F i).subst G) = (jac F * jac G) i j
  rw [show F i = L + (F i - L) by ring, subst_add hG, map_add, coeff_subst_eq_zero hG0 hN hj,
    add_zero, hL, subst_sum_C_mul hG, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, subst_X hG, jac_apply G]

/-! ### The right inverse of a family with linear part the identity -/

/-- The successive approximations of the inverse of the family `X i + N i`: the first is the
family of the variables, and each next one is `X i - N i ∘ (the one before)`. -/
noncomputable def approx (N : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => X
  | n + 1 => fun i ↦ X i - (N i).subst (approx N n)

/-- The first approximation is the family of the variables. -/
theorem approx_zero (N : σ → MvPowerSeries σ R) : approx N 0 = X :=
  rfl

/-- The recursion for the approximations. -/
theorem approx_succ (N : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    approx N (n + 1) i = X i - (N i).subst (approx N n) :=
  rfl

/-- The approximations have zero constant terms. -/
theorem constantCoeff_approx [Finite σ] {N : σ → MvPowerSeries σ R}
    (hN0 : ∀ i, constantCoeff (N i) = 0) (n : ℕ) (i : σ) :
    constantCoeff (approx N n i) = 0 := by
  induction n generalizing i with
  | zero => rw [approx_zero, constantCoeff_X]
  | succ n ih =>
    rw [approx_succ, map_sub, constantCoeff_X,
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih (hN0 i), sub_zero]

/-- If the `N i` have no terms of degree `≤ 1`, two successive approximations of index `n + 1`
and `n` agree in the degrees `≤ n + 1`. -/
theorem coeff_approx_succ [Finite σ] {N : σ → MvPowerSeries σ R}
    (hN : ∀ i (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (N i) = 0) (n : ℕ) (i : σ) {m : σ →₀ ℕ}
    (hm : m.degree ≤ n + 1) : coeff m (approx N (n + 1) i) = coeff m (approx N n i) := by
  have hN0 : ∀ i, constantCoeff (N i) = 0 := fun i ↦ hN i 0 (by rw [map_zero]; exact zero_le_one)
  induction n generalizing i m with
  | zero =>
    have h : (N i).subst (X : σ → MvPowerSeries σ R) = N i := congrFun subst_self (N i)
    rw [approx_succ, approx_zero, h, map_sub, hN i m hm, sub_zero]
  | succ n ih =>
    rw [approx_succ N (n + 1), approx_succ N n, map_sub, map_sub]
    congr 1
    exact coeff_subst_congr (constantCoeff_approx hN0 (n + 1)) (constantCoeff_approx hN0 n)
      (hN i) (fun j d hd ↦ ih j (by omega)) hm

/-- The limit of the approximations: its coefficient at an exponent of degree `d` is that of the
approximation of index `d`. It is the right inverse of the family `X i + N i`. -/
noncomputable def inverse (N : σ → MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun m ↦ coeff m (approx N m.degree i)

/-- The coefficients of the limit of the approximations. -/
theorem coeff_inverse (N : σ → MvPowerSeries σ R) (i : σ) (m : σ →₀ ℕ) :
    coeff m (inverse N i) = coeff m (approx N m.degree i) :=
  rfl

/-- If the `N i` have no terms of degree `≤ 1`, the limit agrees with the approximation of index
`n` in the degrees `≤ n + 1`. -/
theorem coeff_inverse_eq_approx [Finite σ] {N : σ → MvPowerSeries σ R}
    (hN : ∀ i (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (N i) = 0) {n : ℕ} {m : σ →₀ ℕ}
    (hm : m.degree ≤ n + 1) (i : σ) : coeff m (inverse N i) = coeff m (approx N n i) := by
  rw [coeff_inverse]
  have h_eq : ∀ k, coeff m (approx N (m.degree + k) i) = coeff m (approx N m.degree i) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      exact coeff_approx_succ hN (m.degree + k) i (by omega)
  rcases Nat.lt_or_ge n m.degree with h | h
  · have hd : m.degree = n + 1 := by omega
    rw [hd]
    exact coeff_approx_succ hN n i hm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (h_eq k).symm

/-- The limit of the approximations has zero constant terms. -/
theorem constantCoeff_inverse [Finite σ] {N : σ → MvPowerSeries σ R}
    (hN : ∀ i (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (N i) = 0) (i : σ) :
    constantCoeff (inverse N i) = 0 := by
  have h0 : (0 : σ →₀ ℕ).degree ≤ 0 + 1 := by rw [map_zero]; exact zero_le_one
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_inverse_eq_approx hN h0, approx_zero,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_X]

/-- If the `N i` have no terms of degree `≤ 1`, the limit of the approximations is a right inverse
of the family `X i + N i`. -/
theorem subst_inverse [Finite σ] {N : σ → MvPowerSeries σ R}
    (hN : ∀ i (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (N i) = 0) (i : σ) :
    (X i + N i).subst (inverse N) = X i := by
  have hN0 : ∀ i, constantCoeff (N i) = 0 := fun i ↦ hN i 0 (by rw [map_zero]; exact zero_le_one)
  have hF0 := constantCoeff_inverse hN
  have hF : HasSubst (inverse N) := hasSubst_of_constantCoeff_zero hF0
  rw [subst_add hF, subst_X hF]
  ext m
  rw [map_add, coeff_subst_congr hF0 (constantCoeff_approx hN0 m.degree) (hN i)
    (fun j d hd ↦ coeff_inverse_eq_approx hN (n := m.degree) (by omega) j) le_rfl,
    coeff_inverse_eq_approx hN (n := m.degree + 1) (by omega) i, approx_succ, map_sub,
    sub_add_cancel]

/-- The formal inverse function theorem, core case: a family `Φ : σ → MvPowerSeries σ R` with
zero constant terms and Jacobian the identity matrix has a right inverse `Ψ` with zero constant
terms and Jacobian the identity matrix. -/
theorem exists_rightInverse_of_jac_eq_one [Fintype σ] [DecidableEq σ]
    {Φ : σ → MvPowerSeries σ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (hΦ1 : jac Φ = 1) :
    ∃ Ψ : σ → MvPowerSeries σ R, (∀ i, constantCoeff (Ψ i) = 0) ∧ jac Ψ = 1 ∧
      ∀ i, (Φ i).subst Ψ = X i := by
  obtain ⟨N, hΦN⟩ : ∃ N : σ → MvPowerSeries σ R, ∀ i, Φ i = X i + N i :=
    ⟨fun i ↦ Φ i - X i, fun i ↦ (add_sub_cancel _ _).symm⟩
  have hX : ∀ i j, coeff (Finsupp.single j 1) (X i : MvPowerSeries σ R) = (1 : Matrix σ σ R) i j :=
    fun i j ↦ congrFun (congrFun jac_X i) j
  have hN : ∀ i (e : σ →₀ ℕ), e.degree ≤ 1 → coeff e (N i) = 0 := fun i e he ↦ by
    have hNi : N i = Φ i - X i := by rw [hΦN i, add_sub_cancel_left]
    have hΦij : ∀ j, coeff (Finsupp.single j 1) (Φ i) = (1 : Matrix σ σ R) i j :=
      fun j ↦ congrFun (congrFun hΦ1 i) j
    rw [hNi]
    exact coeff_eq_zero_of_degree_le_one (by rw [map_sub, hΦ0, constantCoeff_X, sub_zero])
      (fun j ↦ by rw [map_sub, hΦij, hX, sub_self]) he
  refine ⟨inverse N, constantCoeff_inverse hN, ?_, fun i ↦ ?_⟩
  · ext i j
    rw [jac_apply, coeff_inverse_eq_approx hN (n := 0)
      ((Finsupp.degree_single j 1).le.trans (by norm_num)) i, approx_zero, hX]
  · rw [hΦN i]
    exact subst_inverse hN i

/-- The formal inverse function theorem for a family `Φ : σ → MvPowerSeries σ R` with zero
constant terms and Jacobian the identity matrix: there is a two-sided inverse `Ψ` with zero
constant terms and Jacobian the identity matrix. -/
theorem exists_inverse_of_jac_eq_one [Fintype σ] [DecidableEq σ]
    {Φ : σ → MvPowerSeries σ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (hΦ1 : jac Φ = 1) :
    ∃ Ψ : σ → MvPowerSeries σ R, (∀ i, constantCoeff (Ψ i) = 0) ∧ jac Ψ = 1 ∧
      (∀ i, (Φ i).subst Ψ = X i) ∧ ∀ i, (Ψ i).subst Φ = X i := by
  obtain ⟨Ψ, hΨ0, hΨ1, hΦΨ⟩ := exists_rightInverse_of_jac_eq_one hΦ0 hΦ1
  obtain ⟨Φ', hΦ'0, -, hΨΦ'⟩ := exists_rightInverse_of_jac_eq_one hΨ0 hΨ1
  have h : Φ' = Φ := funext fun i ↦ by
    rw [← subst_subst_cancel hΨ0 hΦ'0 hΨΦ' (Φ i), hΦΨ i,
      subst_X (hasSubst_of_constantCoeff_zero hΦ'0)]
  exact ⟨Ψ, hΨ0, hΨ1, hΦΨ, fun i ↦ by rw [← h]; exact hΨΦ' i⟩

/-! ### The general case -/

/-- **The formal inverse function theorem.** A family `Φ : τ → MvPowerSeries σ R` with zero
constant terms whose Jacobian has a two-sided inverse matrix `J'` has a two-sided inverse family
`Ψ : σ → MvPowerSeries τ R` with zero constant terms and Jacobian `J'`. -/
theorem exists_inverse [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {Φ : τ → MvPowerSeries σ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    {J' : Matrix σ τ R} (h1 : jac Φ * J' = 1) (h2 : J' * jac Φ = 1) :
    ∃ Ψ : σ → MvPowerSeries τ R, (∀ j, constantCoeff (Ψ j) = 0) ∧ jac Ψ = J' ∧
      (∀ i, (Φ i).subst Ψ = X i) ∧ (∀ j, (Ψ j).subst Φ = X j) := by
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  -- the family `J' ∘ Φ`, with Jacobian the identity
  have hΦ₁0 : ∀ j, constantCoeff (linComb J' Φ j) = 0 := constantCoeff_linComb J' hΦ0
  have hΦ₁1 : jac (linComb J' Φ) = 1 := (jac_linComb J' Φ).trans h2
  obtain ⟨Ψ₁, hΨ₁0, hΨ₁1, hΦ₁Ψ₁, hΨ₁Φ₁⟩ := exists_inverse_of_jac_eq_one hΦ₁0 hΦ₁1
  have hΨ₁s := hasSubst_of_constantCoeff_zero hΨ₁0
  -- the linear family `J'`
  have hL0 : ∀ k, constantCoeff (linComb J' (X : τ → MvPowerSeries τ R) k) = 0 :=
    constantCoeff_linComb J' constantCoeff_X
  have hLs := hasSubst_of_constantCoeff_zero hL0
  have hΨ0 : ∀ j, constantCoeff ((Ψ₁ j).subst (linComb J' (X : τ → MvPowerSeries τ R))) = 0 :=
    fun j ↦ constantCoeff_subst_eq_zero hLs hL0 (hΨ₁0 j)
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  have hΦ_eq : linComb (jac Φ) (linComb J' Φ) = Φ := by
    rw [linComb_linComb, h1, linComb_one]
  refine ⟨fun j ↦ (Ψ₁ j).subst (linComb J' X), hΨ0, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [jac_subst hΨ₁0 hL0, hΨ₁1, Matrix.one_mul, jac_linComb, jac_X, Matrix.mul_one]
  · have hcomp : (fun k ↦ (linComb J' Φ k).subst (fun j ↦ (Ψ₁ j).subst (linComb J' X))) =
        linComb J' (X : τ → MvPowerSeries τ R) := funext fun k ↦ by
      rw [← subst_comp_subst_apply hΨ₁s hLs, hΦ₁Ψ₁ k, subst_X hLs]
    have h : (linComb (jac Φ) (linComb J' Φ) i).subst (fun j ↦ (Ψ₁ j).subst (linComb J' X)) =
        X i := by
      rw [subst_linComb hΨs, hcomp, linComb_linComb, h1, linComb_one]
    rwa [hΦ_eq] at h
  · have hLΦ : (fun k ↦ (linComb J' (X : τ → MvPowerSeries τ R) k).subst Φ) = linComb J' Φ :=
      funext fun k ↦ by
        rw [subst_linComb hΦs]
        exact congrFun (congrArg (linComb J') (funext fun i ↦ subst_X hΦs i)) k
    show ((Ψ₁ j).subst (linComb J' X)).subst Φ = X j
    rw [subst_comp_subst_apply hLs hΦs, hLΦ, hΨ₁Φ₁ j]

/-- Uniqueness of the inverse: if the Jacobian of a family `Φ` with zero constant terms has a
two-sided inverse matrix, two right inverses of `Φ` with zero constant terms are equal. -/
theorem eq_of_subst_eq_X [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {Φ : τ → MvPowerSeries σ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    {J' : Matrix σ τ R} (h1 : jac Φ * J' = 1) (h2 : J' * jac Φ = 1)
    {Ψ Ψ' : σ → MvPowerSeries τ R} (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨ'0 : ∀ j, constantCoeff (Ψ' j) = 0) (hΨ : ∀ i, (Φ i).subst Ψ = X i)
    (hΨ' : ∀ i, (Φ i).subst Ψ' = X i) : Ψ = Ψ' := by
  obtain ⟨Θ, -, -, -, hΘΦ⟩ := exists_inverse hΦ0 h1 h2
  have key : ∀ {Ξ : σ → MvPowerSeries τ R}, (∀ j, constantCoeff (Ξ j) = 0) →
      (∀ i, (Φ i).subst Ξ = X i) → Ξ = Θ := fun {Ξ} hΞ0 hΞ ↦ funext fun j ↦ by
    rw [← subst_subst_cancel hΦ0 hΞ0 hΞ (Θ j), hΘΦ j,
      subst_X (hasSubst_of_constantCoeff_zero hΞ0)]
  exact (key hΨ0 hΨ).trans (key hΨ'0 hΨ').symm

/-! ### An endomorphism in new coordinates -/

/-- The family `S : σ → MvPowerSeries σ R` (an endomorphism in the coordinates indexed by `σ`)
written in the coordinates indexed by `τ`, for mutually inverse families `Φ` and `Ψ`:
`conj Φ Ψ S i = (Φ i ∘ S) ∘ Ψ`. -/
noncomputable def conj (Φ : τ → MvPowerSeries σ R) (Ψ : σ → MvPowerSeries τ R)
    (S : σ → MvPowerSeries σ R) : τ → MvPowerSeries τ R :=
  fun i ↦ ((Φ i).subst S).subst Ψ

/-- The defining property of the endomorphism in the new coordinates:
`Φ i ∘ S = (conj Φ Ψ S i) ∘ Φ`. -/
theorem conj_spec [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (S : σ → MvPowerSeries σ R) (i : τ) : (Φ i).subst S = (conj Φ Ψ S i).subst Φ :=
  (subst_subst_cancel' hΦ0 hΨ0 hΨΦ _).symm

/-- The endomorphism in the new coordinates has zero constant terms. -/
theorem constantCoeff_conj [Finite σ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} {S : σ → MvPowerSeries σ R}
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hS0 : ∀ j, constantCoeff (S j) = 0) (i : τ) : constantCoeff (conj Φ Ψ S i) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨ0) hΨ0
    (constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hS0) hS0 (hΦ0 i))

/-- The identity endomorphism in the new coordinates is the identity. -/
theorem conj_X {Φ : τ → MvPowerSeries σ R} {Ψ : σ → MvPowerSeries τ R}
    (hΦΨ : ∀ i, (Φ i).subst Ψ = X i) : conj Φ Ψ X = X :=
  funext fun i ↦ by
    show ((Φ i).subst X).subst Ψ = X i
    rw [subst_self, id_eq, hΦΨ i]

/-- The composition of two endomorphisms in the new coordinates is the composition of the two
endomorphisms in the new coordinates. -/
theorem conj_comp [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} {S T : σ → MvPowerSeries σ R}
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) (hS0 : ∀ j, constantCoeff (S j) = 0)
    (hT0 : ∀ j, constantCoeff (T j) = 0) :
    conj Φ Ψ (fun j ↦ (S j).subst T) = fun i ↦ (conj Φ Ψ S i).subst (conj Φ Ψ T) := by
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  have hSs := hasSubst_of_constantCoeff_zero hS0
  have hTs := hasSubst_of_constantCoeff_zero hT0
  have hTΨs : HasSubst fun j ↦ (T j).subst Ψ :=
    hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_subst_eq_zero hΨs hΨ0 (hT0 j)
  have hcs : HasSubst (conj Φ Ψ T) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_conj hΦ0 hΨ0 hT0)
  have h : (fun s ↦ (Ψ s).subst (conj Φ Ψ T)) = fun s ↦ (T s).subst Ψ := funext fun s ↦ by
    have h1 : conj Φ Ψ T = fun k ↦ (Φ k).subst (fun j ↦ (T j).subst Ψ) :=
      funext fun k ↦ subst_comp_subst_apply hTs hΨs (Φ k)
    rw [h1, ← subst_comp_subst_apply hΦs hTΨs, hΨΦ s, subst_X hTΨs]
  funext i
  show ((Φ i).subst (fun j ↦ (S j).subst T)).subst Ψ =
    (((Φ i).subst S).subst Ψ).subst (conj Φ Ψ T)
  rw [← subst_comp_subst_apply hSs hTs, subst_comp_subst_apply hΨs hcs, h,
    ← subst_comp_subst_apply hTs hΨs]

/-- The Jacobian of the endomorphism in the new coordinates is the conjugate of the Jacobian of
the endomorphism by the Jacobian of the change of coordinates. -/
theorem jac_conj [Fintype σ] {Φ : τ → MvPowerSeries σ R} {Ψ : σ → MvPowerSeries τ R}
    {S : σ → MvPowerSeries σ R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hS0 : ∀ j, constantCoeff (S j) = 0) :
    jac (conj Φ Ψ S) = jac Φ * jac S * jac Ψ :=
  (jac_subst (F := fun i ↦ (Φ i).subst S) (fun i ↦ constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero hS0) hS0 (hΦ0 i)) hΨ0).trans (by rw [jac_subst hΦ0 hS0])

/-- Transfer of a series to the new coordinates: for a series `g` in the new coordinates,
`(g ∘ Φ) ∘ S = (g ∘ conj Φ Ψ S) ∘ Φ`. -/
theorem subst_conj [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ R}
    {Ψ : σ → MvPowerSeries τ R} {S : σ → MvPowerSeries σ R}
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) (hS0 : ∀ j, constantCoeff (S j) = 0)
    (g : MvPowerSeries τ R) : (g.subst Φ).subst S = (g.subst (conj Φ Ψ S)).subst Φ := by
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  rw [subst_comp_subst_apply hΦs (hasSubst_of_constantCoeff_zero hS0),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_conj hΦ0 hΨ0 hS0)) hΦs]
  exact congrArg (fun a ↦ subst a g) (funext fun i ↦ conj_spec hΦ0 hΨ0 hΨΦ S i)

end Tate.FormalInverse
