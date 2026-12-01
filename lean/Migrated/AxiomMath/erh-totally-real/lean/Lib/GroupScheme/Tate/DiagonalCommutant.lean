import Mathlib

/-!
# Families of power series commuting with a diagonal linear family (node H1.M3a)

Let `R` be a commutative ring and `κ` a finite index type. A *family* is a map
`Q : κ → MvPowerSeries κ R`; families are composed by substitution. For scalars `dd : κ → R` the
*diagonal family* is `diag dd i = C (dd i) * X i`.

In the coordinates in which the limit endomorphism is linear and diagonal, every endomorphism
commuting with it preserves the slice `T' = 0` and has there only monomials of the exact
character. Precisely:

* `coeff_mul_eq`: if `Q` has zero constant terms and commutes with `diag dd`, then
  `dd ^ α * coeff α (Q i) = dd i * coeff α (Q i)` for every exponent `α`.
* For `κ = σ ⊕ τ'`, `R` a domain, `ζ ≠ 0` with `ζ ^ u = ζ ^ v → u ≡ v [MOD n]` and
  `dd = Sum.elim (fun x ↦ ζ ^ e x) (fun _ ↦ 0)`:
  `eq_zero_of_inr_ne_zero` (the coordinates `inl` of `Q` do not involve the variables `inr`),
  `modEq_of_coeff_ne_zero` (their monomials have the exact character) and
  `exists_inr_ne_zero_of_coeff_ne_zero` (every monomial of a coordinate `inr` of `Q` involves a
  variable `inr`).
* The slice: `slice` sets the variables `inr` to zero; `coeff_subst_slice` computes the
  coefficients of `g.subst slice`; `restr Q` is the family induced by `Q` on the slice;
  `subst_subst_slice`, `restr_comp`, `restr_X`, `coeff_single_restr`: if the coordinates `inr`
  of `Q` vanish on the slice, restriction to the slice is compatible with composition, and the
  Jacobian of `restr Q` is the `inl`-`inl` block of the Jacobian of `Q`.
* `subst_slice_inr_eq_zero`, `modEq_of_coeff_restr_ne_zero`: a family commuting with the diagonal
  family above preserves the slice and its restriction has only monomials of the exact character.
-/

open MvPowerSeries

namespace Tate.DiagonalCommutant

variable {R : Type*} [CommRing R]

/-! ### Part 1: commuting with a diagonal family -/

section Diagonal

variable {κ : Type*}

/-- The diagonal linear family with the scalars `dd`: its coordinate `i` is `dd i * X i`. -/
noncomputable def diag (dd : κ → R) (i : κ) : MvPowerSeries κ R :=
  C (dd i) * X i

/-- The diagonal family is the family `dd • X` of Mathlib. -/
theorem diag_eq_smul_X (dd : κ → R) : diag dd = dd • (X : κ → MvPowerSeries κ R) := by
  funext i
  rw [diag, Pi.smul_apply', smul_eq_C_mul]

/-- If the family `Q` has zero constant terms and commutes with the diagonal family `diag dd`,
then for every coordinate `i` and every exponent `α` the coefficient `c` of `X ^ α` in `Q i`
satisfies `dd ^ α * c = dd i * c`. -/
theorem coeff_mul_eq [Finite κ] {dd : κ → R} {Q : κ → MvPowerSeries κ R}
    (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hcomm : ∀ i, (Q i).subst (diag dd) = (diag dd i).subst Q) (i : κ) (α : κ →₀ ℕ) :
    (α.prod fun x n ↦ dd x ^ n) * coeff α (Q i) = dd i * coeff α (Q i) := by
  have hQ : HasSubst Q := hasSubst_of_constantCoeff_zero hQ0
  have h := congrArg (coeff α) (hcomm i)
  rwa [diag_eq_smul_X, ← rescale_eq_subst, coeff_rescale, ← diag_eq_smul_X, diag, subst_mul hQ,
    subst_C, subst_X hQ, coeff_C_mul] at h

end Diagonal

variable {σ τ' : Type*}

/-! ### Part 2: the diagonal family with the scalars `ζ ^ e x` and `0` -/

section Character

variable [Fintype σ] [Fintype τ']

/-- The monomial `dd ^ α` for the scalars `dd = (ζ ^ e x, 0)`: it is `ζ ^ (∑ x, α x * e x)` times
the product of the powers `0 ^ α y` over the variables `inr`. -/
theorem prod_elim_pow (ζ : R) (e : σ → ℕ) (α : σ ⊕ τ' →₀ ℕ) :
    (α.prod fun z k ↦ (Sum.elim (fun x ↦ ζ ^ e x) (fun _ ↦ (0 : R)) z) ^ k) =
      ζ ^ (∑ x, α (Sum.inl x) * e x) * ∏ y : τ', (0 : R) ^ α (Sum.inr y) := by
  have hsum : ∑ x, e x * α (Sum.inl x) = ∑ x, α (Sum.inl x) * e x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hsum]

variable [IsDomain R] {ζ : R} {e : σ → ℕ} {Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R}

/-- If `Q` has zero constant terms and commutes with the diagonal family with the scalars
`ζ ^ e x` (`ζ ≠ 0`) on the variables `inl` and `0` on the variables `inr`, then the coordinates
`inl` of `Q` do not involve the variables `inr`. -/
theorem eq_zero_of_inr_ne_zero (hζ0 : ζ ≠ 0) (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hcomm : ∀ i, (Q i).subst (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0)) =
      (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0) i).subst Q)
    (x : σ) {α : σ ⊕ τ' →₀ ℕ} {y : τ'} (hy : α (Sum.inr y) ≠ 0) :
    coeff α (Q (Sum.inl x)) = 0 := by
  have h := coeff_mul_eq hQ0 hcomm (Sum.inl x) α
  rw [prod_elim_pow, Finset.prod_eq_zero (Finset.mem_univ y) (zero_pow hy), mul_zero, zero_mul,
    Sum.elim_inl] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hζ0)

/-- If moreover `ζ ^ u = ζ ^ v` implies `u ≡ v [MOD n]`, then every monomial `X ^ α` of the
coordinate `inl x` of `Q` has the exact character: `∑ x', α x' * e x' ≡ e x [MOD n]`. -/
theorem modEq_of_coeff_ne_zero {n : ℕ} (hζ : ∀ u v : ℕ, ζ ^ u = ζ ^ v → u ≡ v [MOD n])
    (hζ0 : ζ ≠ 0) (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hcomm : ∀ i, (Q i).subst (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0)) =
      (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0) i).subst Q)
    {x : σ} {α : σ ⊕ τ' →₀ ℕ} (hc : coeff α (Q (Sum.inl x)) ≠ 0) :
    (∑ x' : σ, α (Sum.inl x') * e x') ≡ e x [MOD n] := by
  have hα : ∀ y, α (Sum.inr y) = 0 := fun y ↦
    by_contra fun hy ↦ hc (eq_zero_of_inr_ne_zero hζ0 hQ0 hcomm x hy)
  have h := coeff_mul_eq hQ0 hcomm (Sum.inl x) α
  rw [prod_elim_pow, Finset.prod_eq_one (fun y _ ↦ by rw [hα y, pow_zero]), mul_one,
    Sum.elim_inl] at h
  exact hζ _ _ (mul_right_cancel₀ hc h)

/-- Under the hypotheses of `eq_zero_of_inr_ne_zero`, every monomial of a coordinate `inr` of
`Q` involves a variable `inr`. -/
theorem exists_inr_ne_zero_of_coeff_ne_zero (hζ0 : ζ ≠ 0) (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hcomm : ∀ i, (Q i).subst (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0)) =
      (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0) i).subst Q)
    {y : τ'} {α : σ ⊕ τ' →₀ ℕ} (hc : coeff α (Q (Sum.inr y)) ≠ 0) :
    ∃ y', α (Sum.inr y') ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have h := coeff_mul_eq hQ0 hcomm (Sum.inr y) α
  rw [prod_elim_pow, Finset.prod_eq_one (fun y _ ↦ by rw [hne y, pow_zero]), mul_one,
    Sum.elim_inr, zero_mul] at h
  exact hc ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hζ0))

end Character

/-! ### Part 3: the slice -/

section Slice

/-- The slice: the variables `inl x` are kept and the variables `inr y` are set to zero. -/
noncomputable def slice : σ ⊕ τ' → MvPowerSeries σ R :=
  Sum.elim X fun _ ↦ 0

/-- The slice has zero constant terms. -/
theorem constantCoeff_slice (z : σ ⊕ τ') : constantCoeff (slice (R := R) z) = 0 := by
  cases z with
  | inl x => exact constantCoeff_X x
  | inr y => exact map_zero _

/-- The monomial `X ^ b` is the product of the powers of the variables. -/
theorem prod_X_pow (b : σ →₀ ℕ) :
    (b.prod fun s k ↦ (X s : MvPowerSeries σ R) ^ k) = monomial b 1 := by
  induction b using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index, monomial_zero_one]
  | single_add s k f _ _ ih =>
    rw [Finsupp.prod_add_index' (h := fun s k ↦ (X s : MvPowerSeries σ R) ^ k)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s k ↦ (X s : MvPowerSeries σ R) ^ k) (pow_zero _),
      ih, X_pow_eq, monomial_mul_monomial, one_mul]

variable [Finite σ] [Finite τ']

/-- The coefficient of `X ^ a` in the restriction of `g` to the slice is the coefficient in `g`
of the same monomial (the exponent `a` extended by zero to the variables `inr`). -/
theorem coeff_subst_slice (g : MvPowerSeries (σ ⊕ τ') R) (a : σ →₀ ℕ) :
    coeff a (g.subst slice) = coeff (a.mapDomain Sum.inl) g := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_slice),
    finsum_eq_single _ (a.mapDomain Sum.inl)]
  · rw [Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
    simp only [slice, Sum.elim_inl]
    rw [prod_X_pow, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro α hα
    by_cases hy : ∃ y, α (Sum.inr y) ≠ 0
    · obtain ⟨y, hy⟩ := hy
      have h0 : (α.prod fun z k ↦ slice (R := R) z ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hy) (zero_pow hy)
      rw [h0, map_zero, smul_zero]
    · simp only [not_exists, not_not] at hy
      have hαb : α = (α.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl := by
        ext z
        cases z with
        | inl x =>
          rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
        | inr y => rw [hy y, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      have hab : a ≠ α.comapDomain Sum.inl Sum.inl_injective.injOn := fun h ↦
        hα (by rw [hαb, ← h])
      rw [hαb, Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
      simp only [slice, Sum.elim_inl]
      rw [prod_X_pow, coeff_monomial_ne hab, smul_zero]

/-- A series all of whose monomials involve a variable `inr` vanishes on the slice. -/
theorem subst_slice_eq_zero {g : MvPowerSeries (σ ⊕ τ') R}
    (hg : ∀ α : σ ⊕ τ' →₀ ℕ, coeff α g ≠ 0 → ∃ y, α (Sum.inr y) ≠ 0) :
    g.subst slice = (0 : MvPowerSeries σ R) := by
  ext a
  rw [coeff_subst_slice, map_zero]
  by_contra hc
  obtain ⟨y, hy⟩ := hg _ hc
  exact hy (Finsupp.mapDomain_of_notMem_range _ _ (by simp))

/-- The family induced on the slice by a family `Q`: the coordinates `inl` of `Q` restricted to
the slice. -/
noncomputable def restr (Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R) (x : σ) : MvPowerSeries σ R :=
  (Q (Sum.inl x)).subst slice

/-- The coefficients of the family induced on the slice. -/
theorem coeff_restr (Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R) (x : σ) (a : σ →₀ ℕ) :
    coeff a (restr Q x) = coeff (a.mapDomain Sum.inl) (Q (Sum.inl x)) :=
  coeff_subst_slice _ a

/-- The family induced on the slice by a family with zero constant terms has zero constant
terms. -/
theorem constantCoeff_restr {Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R}
    (hQ0 : ∀ i, constantCoeff (Q i) = 0) (x : σ) : constantCoeff (restr Q x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_restr, Finsupp.mapDomain_zero,
    coeff_zero_eq_constantCoeff_apply, hQ0]

/-- The Jacobian of the family induced on the slice is the block `inl`, `inl` of the Jacobian
of `Q`. -/
theorem coeff_single_restr (Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R) (x x' : σ) :
    coeff (Finsupp.single x' 1) (restr Q x) =
      coeff (Finsupp.single (Sum.inl x') 1) (Q (Sum.inl x)) := by
  rw [coeff_restr, Finsupp.mapDomain_single]

/-- If `Q` has zero constant terms and its coordinates `inr` vanish on the slice, then
restricting `g ∘ Q` to the slice is the same as restricting `g` to the slice and composing with
the family induced by `Q` on the slice. -/
theorem subst_subst_slice {Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R}
    (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hQ : ∀ y, (Q (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R))
    (g : MvPowerSeries (σ ⊕ τ') R) :
    (g.subst Q : MvPowerSeries (σ ⊕ τ') R).subst slice =
      (g.subst slice : MvPowerSeries σ R).subst (restr Q) := by
  have hs : HasSubst (slice (R := R) (σ := σ) (τ' := τ')) :=
    hasSubst_of_constantCoeff_zero constantCoeff_slice
  have hr : HasSubst (restr Q) := hasSubst_of_constantCoeff_zero (constantCoeff_restr hQ0)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hQ0) hs,
    subst_comp_subst_apply hs hr]
  congr 1
  funext z
  cases z with
  | inl x => exact (subst_X hr x).symm
  | inr y =>
    change _ = subst (R := R) (restr Q) (0 : MvPowerSeries σ R)
    rw [hQ y, ← coe_substAlgHom hr, map_zero]

/-- Restriction to the slice is compatible with composition: if `Q'` has zero constant terms
and its coordinates `inr` vanish on the slice, the family induced by `Q ∘ Q'` is the
composition of the induced families. -/
theorem restr_comp (Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R)
    {Q' : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R} (hQ'0 : ∀ i, constantCoeff (Q' i) = 0)
    (hQ' : ∀ y, (Q' (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R)) :
    restr (fun i ↦ (Q i).subst Q') = fun x ↦ (restr Q x).subst (restr Q') := by
  funext x
  exact subst_subst_slice hQ'0 hQ' (Q (Sum.inl x))

/-- The identity family induces the identity family on the slice. -/
theorem restr_X : restr (X : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R) = X := by
  funext x
  exact subst_X (hasSubst_of_constantCoeff_zero constantCoeff_slice) (Sum.inl x)

end Slice

/-! ### The commutant of the diagonal family on the slice -/

section Commutant

variable [Fintype σ] [Fintype τ'] [IsDomain R] {ζ : R} {e : σ → ℕ}
  {Q : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R}

/-- A family with zero constant terms commuting with the diagonal family with the scalars
`ζ ^ e x` (`ζ ≠ 0`) and `0` preserves the slice: its coordinates `inr` vanish there. -/
theorem subst_slice_inr_eq_zero (hζ0 : ζ ≠ 0) (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hcomm : ∀ i, (Q i).subst (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0)) =
      (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0) i).subst Q) (y : τ') :
    (Q (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R) :=
  subst_slice_eq_zero fun _ hc ↦ exists_inr_ne_zero_of_coeff_ne_zero hζ0 hQ0 hcomm hc

/-- The family induced on the slice by a family commuting with the diagonal family has only
monomials of the exact character: if `X ^ a` occurs in its coordinate `x`, then
`∑ x', a x' * e x' ≡ e x [MOD n]`. -/
theorem modEq_of_coeff_restr_ne_zero {n : ℕ} (hζ : ∀ u v : ℕ, ζ ^ u = ζ ^ v → u ≡ v [MOD n])
    (hζ0 : ζ ≠ 0) (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hcomm : ∀ i, (Q i).subst (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0)) =
      (diag (Sum.elim (fun x ↦ ζ ^ e x) fun _ ↦ 0) i).subst Q)
    {x : σ} {a : σ →₀ ℕ} (hc : coeff a (restr Q x) ≠ 0) :
    (∑ x' : σ, a x' * e x') ≡ e x [MOD n] := by
  rw [coeff_restr] at hc
  have h := modEq_of_coeff_ne_zero hζ hζ0 hQ0 hcomm hc
  simpa only [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] using h

end Commutant

end Tate.DiagonalCommutant
