import Mathlib

/-!
# A multiplicative power series in characteristic zero is an exponential

Let `K` be a field of characteristic zero and `f` a power series in finitely many variables
`X = (X x)` over `K`, with constant term `1`, such that `f (X + X') = f X * f X'`. Then `f` is
the exponential of its linear form: with `a x` the coefficient of `X x` in `f`, the coefficient
of `X ^ l` in `f` is `(∏ x, a x ^ l x) / ∏ x, (l x)!`.

## Method

The key step is the differential equation `∂ f / ∂ X x = a x * f`, read on coefficients:
`(l x + 1) * coeff (l + single x 1) f = a x * coeff l f` (`succ_mul_coeff_add_single`). It is
obtained by specialising the functional equation at `X' = v * e x`, where `v` is an element of
square zero of a `K`-algebra (finally, the element `ε` of the dual numbers `K[ε]`):

* `coeff_subst_shift`: the coefficient of `X ^ m` in `f (X + v * e x)` is
  `coeff m f + (m x + 1) * coeff (m + single x 1) f * v`;
* `subst_C_eq_C`: the series `f (v * e x)` is a constant;
* `coeff_shift_eq`: the functional equation, specialised and read on the coefficient of `X ^ m`.

## Main results

* `succ_mul_coeff_add_single`: the differential equation on coefficients (no hypothesis on the
  characteristic).
* `factorial_mul_coeff`: `(∏ x, (l x)!) * coeff l f = ∏ x, a x ^ l x`.
* `coeff_eq_prod_pow_div_factorial`: the formula for the coefficients in characteristic zero.
* `coeff_equivFunOnFinite_symm`: the same for an exponent given as a function `σ → ℕ`.
-/

open MvPowerSeries

namespace Tate.MultiplicativeSeries

variable {σ : Type*}

/-- In a commutative ring, if `E` has square zero then
`(T + E) ^ (n + 1) = T ^ (n + 1) + (n + 1) * E * T ^ n`. -/
theorem add_pow_succ_of_sq_zero {A : Type*} [CommRing A] {E : A} (hE : E * E = 0) (T : A)
    (n : ℕ) : (T + E) ^ (n + 1) = T ^ (n + 1) + ((n + 1 : ℕ) : A) * E * T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((n : A) + 1) * T ^ n * hE

/-- The product of the powers `X s ^ b s` is the monomial `X ^ b`. -/
theorem prod_X_pow {S : Type*} [CommRing S] (b : σ →₀ ℕ) :
    (b.prod fun s k ↦ (X s : MvPowerSeries σ S) ^ k) = monomial b 1 := by
  induction b using Finsupp.induction with
  | zero => rw [Finsupp.prod_zero_index, monomial_zero_one]
  | single_add s k f _ _ ih =>
    rw [Finsupp.prod_add_index' (h := fun s k ↦ (X s : MvPowerSeries σ S) ^ k)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s k ↦ (X s : MvPowerSeries σ S) ^ k) (pow_zero _),
      ih, X_pow_eq, monomial_mul_monomial, one_mul]

section Shift

variable {K : Type*} [CommRing K] {S : Type*} [CommRing S] [Algebra K S] [DecidableEq σ]

/-- The family of the variables with the variable `x` shifted by the constant `v`: its
coordinate `y` is `X y` for `y ≠ x` and `X x + v` for `y = x`. -/
noncomputable def shift (x : σ) (v : S) (y : σ) : MvPowerSeries σ S :=
  X y + C ((Pi.single x v : σ → S) y)

/-- The shifted family can be substituted when `v` has square zero and there are finitely many
variables. -/
theorem hasSubst_shift [Finite σ] (x : σ) {v : S} (hv : v * v = 0) :
    HasSubst (shift x v) :=
  hasSubst_of_constantCoeff_nilpotent fun y ↦ by
    rw [shift, map_add, constantCoeff_X, zero_add, constantCoeff_C, Pi.single_apply]
    split_ifs
    · exact ⟨2, by rw [pow_two, hv]⟩
    · exact IsNilpotent.zero

/-- The coefficients of the monomial `X ^ e` evaluated on the shifted family, for `v` of square
zero: `(X + v * e x) ^ e = X ^ e + (e x) * v * X ^ (e - single x 1)`. -/
theorem coeff_prod_shift (x : σ) {v : S} (hv : v * v = 0) (e m : σ →₀ ℕ) :
    coeff m (e.prod fun y k ↦ shift x v y ^ k) =
      (if m = e then 1 else 0) +
        if e = m + Finsupp.single x 1 then ((m x + 1 : ℕ) : S) * v else 0 := by
  have h1 : ((e.erase x).prod fun y k ↦ shift x v y ^ k) = monomial (e.erase x) 1 := by
    rw [← prod_X_pow]
    refine Finsupp.prod_congr fun y hy ↦ ?_
    have hyx : y ≠ x := by
      rintro rfl
      simp at hy
    rw [shift, Pi.single_eq_of_ne hyx, map_zero, add_zero]
  have hP : (e.prod fun y k ↦ shift x v y ^ k) =
      monomial (e.erase x) 1 * shift x v x ^ e x := by
    conv_lhs => rw [← Finsupp.erase_add_single x e]
    rw [Finsupp.prod_add_index' (h := fun y k ↦ shift x v y ^ k)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun y k ↦ shift x v y ^ k) (pow_zero _), h1]
  obtain h0 | ⟨k, hk⟩ : e x = 0 ∨ ∃ k, e x = k + 1 := by
    rcases Nat.eq_zero_or_pos (e x) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨e x - 1, by omega⟩
  · have hee : e.erase x = e := by
      ext y
      by_cases hy : y = x
      · subst hy
        simp [h0]
      · simp [hy]
    have hne : e ≠ m + Finsupp.single x 1 := by
      intro h
      have h' := DFunLike.congr_fun h x
      simp [h0] at h'
    rw [hP, h0, pow_zero, mul_one, hee, coeff_monomial]
    simp only [hne, ↓reduceIte, add_zero]
  · have hE : (C v : MvPowerSeries σ S) * C v = 0 := by rw [← map_mul, hv, map_zero]
    have he₁ : e = (e.erase x + Finsupp.single x k) + Finsupp.single x 1 := by
      rw [add_assoc, ← Finsupp.single_add, ← hk, Finsupp.erase_add_single]
    have hx₁ : (e.erase x + Finsupp.single x k) x = k := by simp
    have hA : monomial (e.erase x) (1 : S) * X x ^ (k + 1) = monomial e 1 := by
      rw [X_pow_eq, monomial_mul_monomial, mul_one, ← hk, Finsupp.erase_add_single]
    have hB : monomial (e.erase x) (1 : S) * X x ^ k =
        monomial (e.erase x + Finsupp.single x k) 1 := by
      rw [X_pow_eq, monomial_mul_monomial, mul_one]
    have hP' : (e.prod fun y k ↦ shift x v y ^ k) = monomial e 1 +
        C (((k + 1 : ℕ) : S) * v) * monomial (e.erase x + Finsupp.single x k) 1 := by
      rw [hP, hk, shift, Pi.single_eq_same, add_pow_succ_of_sq_zero hE, mul_add, hA, ← hB,
        map_mul, map_natCast]
      ring
    rw [hP', map_add, coeff_monomial, coeff_C_mul, coeff_monomial]
    congr 1
    by_cases hm : m = e.erase x + Finsupp.single x k
    · simp only [hm, ← he₁, ↓reduceIte, mul_one, hx₁]
    · have hne : e ≠ m + Finsupp.single x 1 := fun h ↦
        hm (add_right_cancel (h.symm.trans he₁))
      simp only [hm, hne, ↓reduceIte, mul_zero]

/-- The coefficients of `f (X + v * e x)` for `v` of square zero:
the coefficient of `X ^ m` is `coeff m f + (m x + 1) * coeff (m + single x 1) f * v`. -/
theorem coeff_subst_shift [Finite σ] (f : MvPowerSeries σ K) (x : σ) {v : S}
    (hv : v * v = 0) (m : σ →₀ ℕ) :
    coeff m (f.subst (shift x v)) = algebraMap K S (coeff m f) +
      (((m x + 1 : ℕ) : K) * coeff (m + Finsupp.single x 1) f) • v := by
  have hne : m ≠ m + Finsupp.single x 1 := by
    intro h
    have h' := DFunLike.congr_fun h x
    simp at h'
  rw [coeff_subst (hasSubst_shift x hv),
    finsum_eq_sum_of_support_subset (s := {m, m + Finsupp.single x 1}), Finset.sum_pair hne]
  · simp only [coeff_prod_shift x hv, ↓reduceIte, hne, add_zero, zero_add]
    rw [Algebra.algebraMap_eq_smul_one]
    congr 1
    rw [mul_smul, Nat.cast_smul_eq_nsmul, ← nsmul_eq_mul, smul_comm]
  · refine Function.support_subset_iff'.mpr fun e he ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at he
    have h1 : m ≠ e := Ne.symm he.1
    simp only [coeff_prod_shift x hv, h1, he.2, ↓reduceIte, add_zero, smul_zero]

omit [DecidableEq σ] in
/-- Substituting constants for the variables gives a constant series. -/
theorem subst_C_eq_C {c : σ → S} (hc : HasSubst fun y ↦ (C (c y) : MvPowerSeries σ S))
    (f : MvPowerSeries σ K) :
    f.subst (fun y ↦ (C (c y) : MvPowerSeries σ S)) =
      C (constantCoeff (f.subst fun y ↦ (C (c y) : MvPowerSeries σ S))) := by
  classical
  ext n
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [coeff_C_of_ne_zero hn, coeff_subst hc, finsum_eq_zero_of_forall_eq_zero]
    intro e
    have h : (e.prod fun s k ↦ (C (c s) : MvPowerSeries σ S) ^ k) =
        C (e.prod fun s k ↦ c s ^ k) := by
      simp [Finsupp.prod]
    rw [h, coeff_C_of_ne_zero hn, smul_zero]

/-- The functional equation `f (X + X') = f X * f X'`, specialised at `X' = v * e x` with `v` of
square zero and read on the coefficient of `X ^ m`. -/
theorem coeff_shift_eq [Finite σ] {f : MvPowerSeries σ K}
    (hmul : f.subst (fun x : σ ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)) =
      f.subst (fun x ↦ (X (Sum.inl x) : MvPowerSeries (σ ⊕ σ) K)) *
        f.subst (fun x ↦ (X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)))
    (x : σ) {v : S} (hv : v * v = 0) (m : σ →₀ ℕ) :
    algebraMap K S (coeff m f) +
        (((m x + 1 : ℕ) : K) * coeff (m + Finsupp.single x 1) f) • v =
      algebraMap K S (coeff m f) *
        constantCoeff (f.subst fun y ↦ (C ((Pi.single x v : σ → S) y) : MvPowerSeries σ S)) := by
  obtain ⟨b, hbdef⟩ : ∃ b : σ ⊕ σ → MvPowerSeries σ S,
      b = Sum.elim (fun y ↦ (X y : MvPowerSeries σ S)) (fun y ↦ C ((Pi.single x v : σ → S) y)) :=
    ⟨_, rfl⟩
  have hv' : ∀ y, IsNilpotent ((Pi.single x v : σ → S) y) := fun y ↦ by
    rw [Pi.single_apply]
    split_ifs
    · exact ⟨2, by rw [pow_two, hv]⟩
    · exact IsNilpotent.zero
  have hb : HasSubst b := hasSubst_of_constantCoeff_nilpotent fun z ↦ by
    cases z with
    | inl y => simp [hbdef]
    | inr y => simpa [hbdef] using hv' y
  have hc : HasSubst (fun y ↦ (C ((Pi.single x v : σ → S) y) : MvPowerSeries σ S)) :=
    hasSubst_of_constantCoeff_nilpotent fun y ↦ by simpa using hv' y
  have h₁ : HasSubst (fun y : σ ↦ (X (Sum.inl y) + X (Sum.inr y) : MvPowerSeries (σ ⊕ σ) K)) :=
    hasSubst_of_constantCoeff_zero fun y ↦ by simp
  have h₂ : HasSubst (fun y : σ ↦ (X (Sum.inl y) : MvPowerSeries (σ ⊕ σ) K)) :=
    hasSubst_of_constantCoeff_zero fun y ↦ by simp
  have h₃ : HasSubst (fun y : σ ↦ (X (Sum.inr y) : MvPowerSeries (σ ⊕ σ) K)) :=
    hasSubst_of_constantCoeff_zero fun y ↦ by simp
  have h := congrArg (subst b) hmul
  rw [subst_mul hb, subst_comp_subst_apply h₁ hb, subst_comp_subst_apply h₂ hb,
    subst_comp_subst_apply h₃ hb] at h
  have e₁ : (fun y ↦ subst b (X (Sum.inl y) + X (Sum.inr y) : MvPowerSeries (σ ⊕ σ) K)) =
      shift x v := by
    funext y
    rw [subst_add hb, subst_X hb, subst_X hb, hbdef]
    rfl
  have e₂ : (fun y ↦ subst b (X (Sum.inl y) : MvPowerSeries (σ ⊕ σ) K)) =
      shift x (0 : S) := by
    funext y
    rw [subst_X hb, hbdef]
    simp [shift]
  have e₃ : (fun y ↦ subst b (X (Sum.inr y) : MvPowerSeries (σ ⊕ σ) K)) =
      fun y ↦ (C ((Pi.single x v : σ → S) y) : MvPowerSeries σ S) := by
    funext y
    rw [subst_X hb, hbdef]
    rfl
  rw [e₁, e₂, e₃, subst_C_eq_C hc f] at h
  have h' := congrArg (coeff m) h
  rw [coeff_subst_shift f x hv, coeff_mul_C, coeff_subst_shift f x (mul_zero (0 : S)),
    smul_zero, add_zero] at h'
  exact h'

end Shift

section Key

variable {K : Type*} [CommRing K] [DecidableEq σ]

/-- **The differential equation of a multiplicative series, on coefficients.** If
`f (X + X') = f X * f X'` and `f` has constant term `1`, then
`(l x + 1) * coeff (l + single x 1) f = a x * coeff l f`, where `a x` is the coefficient of
`X x` in `f`. -/
theorem succ_mul_coeff_add_single [Finite σ] {f : MvPowerSeries σ K}
    (hf : constantCoeff f = 1)
    (hmul : f.subst (fun x : σ ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)) =
      f.subst (fun x ↦ (X (Sum.inl x) : MvPowerSeries (σ ⊕ σ) K)) *
        f.subst (fun x ↦ (X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)))
    (l : σ →₀ ℕ) (x : σ) :
    ((l x : K) + 1) * coeff (l + Finsupp.single x 1) f =
      coeff (Finsupp.single x 1) f * coeff l f := by
  have hε : (DualNumber.eps : DualNumber K) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have h0 := coeff_shift_eq hmul x hε 0
  have hl := coeff_shift_eq hmul x hε l
  rw [coeff_zero_eq_constantCoeff_apply, hf, map_one, one_mul] at h0
  rw [← h0] at hl
  have h := congrArg TrivSqZeroExt.snd hl
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h
  linear_combination h

end Key

section Main

variable {K : Type*} [Fintype σ] [DecidableEq σ]

/-- Adding `single x 1` to an exponent multiplies the product of the factorials by
`l x + 1`. -/
theorem prod_factorial_add_single (l : σ →₀ ℕ) (x : σ) :
    ∏ y, ((l + Finsupp.single x 1 : σ →₀ ℕ) y).factorial = (l x + 1) * ∏ y, (l y).factorial := by
  have h : ∀ y, ((l + Finsupp.single x 1 : σ →₀ ℕ) y).factorial =
      (if y = x then l x + 1 else 1) * (l y).factorial := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp [Nat.factorial_succ]
    · simp [hy]
  rw [Fintype.prod_congr _ _ h, Finset.prod_mul_distrib]
  simp

/-- Adding `single x 1` to an exponent multiplies the monomial `∏ y, a y ^ l y` by `a x`. -/
theorem prod_pow_add_single [CommRing K] (a : σ → K) (l : σ →₀ ℕ) (x : σ) :
    ∏ y, a y ^ (l + Finsupp.single x 1 : σ →₀ ℕ) y = a x * ∏ y, a y ^ l y := by
  have h : ∀ y, a y ^ (l + Finsupp.single x 1 : σ →₀ ℕ) y =
      (if y = x then a x else 1) * a y ^ l y := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp [pow_succ, mul_comm]
    · simp [hy]
  rw [Fintype.prod_congr _ _ h, Finset.prod_mul_distrib]
  simp

/-- The coefficients of a multiplicative series with constant term `1`, with the factorials
cleared: `(∏ x, (l x)!) * coeff l f = ∏ x, a x ^ l x`, where `a x` is the coefficient of `X x`
in `f`. -/
theorem factorial_mul_coeff [CommRing K] {f : MvPowerSeries σ K}
    (hf : constantCoeff f = 1)
    (hmul : f.subst (fun x : σ ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)) =
      f.subst (fun x ↦ (X (Sum.inl x) : MvPowerSeries (σ ⊕ σ) K)) *
        f.subst (fun x ↦ (X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)))
    (l : σ →₀ ℕ) :
    ((∏ x, (l x).factorial : ℕ) : K) * coeff l f =
      ∏ x, coeff (Finsupp.single x 1) f ^ l x := by
  obtain ⟨n, hn⟩ : ∃ n, ∑ y, l y = n := ⟨_, rfl⟩
  induction n generalizing l with
  | zero =>
    have hl : l = 0 := by
      ext y
      exact (Finset.sum_eq_zero_iff.mp hn) y (Finset.mem_univ y)
    subst hl
    simp [hf]
  | succ n ih =>
    obtain ⟨x, hx⟩ : ∃ x, l x ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      simp [hc] at hn
    obtain ⟨k, hk⟩ : ∃ k, l x = k + 1 := ⟨l x - 1, by omega⟩
    have hl : l = (l.erase x + Finsupp.single x k) + Finsupp.single x 1 := by
      rw [add_assoc, ← Finsupp.single_add, ← hk, Finsupp.erase_add_single]
    obtain ⟨l', hl'⟩ : ∃ l' : σ →₀ ℕ, l' = l.erase x + Finsupp.single x k := ⟨_, rfl⟩
    rw [← hl'] at hl
    subst hl
    have hn' : ∑ y, l' y = n := by
      have h1 : ∑ y, (Finsupp.single x 1 : σ →₀ ℕ) y = 1 := by
        simp [Finsupp.single_apply]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1] at hn
      omega
    have key := succ_mul_coeff_add_single hf hmul l' x
    rw [prod_factorial_add_single, prod_pow_add_single, ← ih l' hn']
    push_cast
    linear_combination (∏ y, ((l' y).factorial : K)) * key

/-- **A multiplicative series in characteristic zero is the exponential of its linear form.**
If `K` is a field of characteristic zero, `f` has constant term `1` and
`f (X + X') = f X * f X'`, then the coefficient of `X ^ l` in `f` is
`(∏ x, a x ^ l x) / ∏ x, (l x)!`, where `a x` is the coefficient of `X x` in `f`. -/
theorem coeff_eq_prod_pow_div_factorial [Field K] [CharZero K] {f : MvPowerSeries σ K}
    (hf : constantCoeff f = 1)
    (hmul : f.subst (fun x : σ ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)) =
      f.subst (fun x ↦ (X (Sum.inl x) : MvPowerSeries (σ ⊕ σ) K)) *
        f.subst (fun x ↦ (X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)))
    (l : σ →₀ ℕ) :
    coeff l f = (∏ x, coeff (Finsupp.single x 1) f ^ l x) /
      ((∏ x, (l x).factorial : ℕ) : K) := by
  have h0 : ((∏ x, (l x).factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun y _ ↦ Nat.factorial_ne_zero _)
  rw [eq_div_iff h0, mul_comm]
  exact factorial_mul_coeff hf hmul l

/-- The formula for the coefficients of a multiplicative series in characteristic zero, for an
exponent given as a function `l : σ → ℕ`. -/
theorem coeff_equivFunOnFinite_symm [Field K] [CharZero K] {f : MvPowerSeries σ K}
    (hf : constantCoeff f = 1)
    (hmul : f.subst (fun x : σ ↦ (X (Sum.inl x) + X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)) =
      f.subst (fun x ↦ (X (Sum.inl x) : MvPowerSeries (σ ⊕ σ) K)) *
        f.subst (fun x ↦ (X (Sum.inr x) : MvPowerSeries (σ ⊕ σ) K)))
    (l : σ → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm l) f = (∏ x, coeff (Finsupp.single x 1) f ^ l x) /
      ((∏ x, (l x).factorial : ℕ) : K) :=
  coeff_eq_prod_pow_div_factorial hf hmul (Finsupp.equivFunOnFinite.symm l)

end Main

end Tate.MultiplicativeSeries
