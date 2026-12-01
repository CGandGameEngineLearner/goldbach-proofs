import Lib.GroupScheme.Tate.NormedLogarithm
import Mathlib

/-!
# A series commuting with a contracting endomorphism (node H1.R-Y)

Node H1.R-Y: the endomorphism `[p]` in the scaled coordinates is `p·(Y + N_p)` with
`N_p ≡ M⁻¹N'` modulo `π0`, from `[p]∘[π] = [π]∘[p]`; no logarithm is used.

Let `O` be a commutative ring, `π0` an element of its Jacobson radical which is not a zero
divisor, `M` a square matrix over `O` with invertible determinant, indexed by a finite type `σ`,
and `N' : σ → MvPowerSeries σ O` a family of series with no terms of degree `≤ 1`. Put
`P j = π0 · (∑ k, M j k · X k + N' j)` (`Tate.ScaledLogarithm.mulPi`). Let `c` be a multiple of
`π0` and `H : σ → MvPowerSeries σ O` a family of series with no terms of degree `≤ 1`, and put
`G j = c · X j + H j`. If `G ∘ P = P ∘ G`, then every coefficient of every `H j` is a multiple
`c · a` of `c`, and `a` is congruent modulo `π0` to the coefficient of `∑ k, M⁻¹ j k · N' k`.

## Main results

* `coeff_mul_mul_mem_mul`, `coeff_prod_mem_mul`, `coeff_subst_mem_mul`: if the series `G k` have
  constant coefficient zero and coefficients in an ideal `𝔞` in the degrees `< n`, and `f` has no
  terms of degree `≤ 1`, then the coefficients of `f ∘ G` in the degrees `≤ n` are in `𝔞 * 𝔞`.
* `coeff_commuting_eq`: the equation of degree `n + 2` for the coefficients of `H`.
* `exists_coeff_eq_mul`: the statement above, by induction on the degree.
* `norm_coeff_commuting`, `norm_coeff_le_of_commuting`: the same for a field with an ultrametric
  norm, where `O` is the closed unit ball.
-/

open MvPowerSeries Matrix
open scoped Kronecker

namespace Tate.CommutingSeries

open Tate.ScaledLogarithm

variable {O : Type*} [CommRing O] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### Products of series with small coefficients in low degrees -/

omit [Fintype σ] in
/-- If two series `u`, `v` have constant coefficient zero and coefficients in an ideal `𝔞` in the
degrees `< n`, then the coefficients of `u * v` in the degrees `≤ n` are in `𝔞 * 𝔞`. -/
theorem coeff_mul_mem_mul (𝔞 : Ideal O) {n : ℕ} {u v : MvPowerSeries σ O}
    (hu0 : constantCoeff u = 0) (hu : ∀ a : σ →₀ ℕ, a.degree < n → coeff a u ∈ 𝔞)
    (hv0 : constantCoeff v = 0) (hv : ∀ a : σ →₀ ℕ, a.degree < n → coeff a v ∈ 𝔞)
    {m : σ →₀ ℕ} (hm : m.degree ≤ n) : coeff m (u * v) ∈ 𝔞 * 𝔞 := by
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun p hp ↦ ?_
  have hpm : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hpm, map_add]
  by_cases h1 : p.1 = 0
  · rw [h1, coeff_zero_eq_constantCoeff_apply, hu0, zero_mul]
    exact zero_mem _
  by_cases h2 : p.2 = 0
  · rw [h2, coeff_zero_eq_constantCoeff_apply, hv0, mul_zero]
    exact zero_mem _
  have d1 : p.1.degree ≠ 0 := fun h ↦ h1 ((Finsupp.degree_eq_zero_iff _).mp h)
  have d2 : p.2.degree ≠ 0 := fun h ↦ h2 ((Finsupp.degree_eq_zero_iff _).mp h)
  exact Ideal.mul_mem_mul (hu _ (by omega)) (hv _ (by omega))

omit [Fintype σ] in
/-- If two series `u`, `v` have constant coefficient zero and coefficients in an ideal `𝔞` in the
degrees `< n`, then for every series `w` the coefficients of `u * v * w` in the degrees `≤ n`
are in `𝔞 * 𝔞`. -/
theorem coeff_mul_mul_mem_mul (𝔞 : Ideal O) {n : ℕ} {u v : MvPowerSeries σ O}
    (hu0 : constantCoeff u = 0) (hu : ∀ a : σ →₀ ℕ, a.degree < n → coeff a u ∈ 𝔞)
    (hv0 : constantCoeff v = 0) (hv : ∀ a : σ →₀ ℕ, a.degree < n → coeff a v ∈ 𝔞)
    (w : MvPowerSeries σ O) {m : σ →₀ ℕ} (hm : m.degree ≤ n) :
    coeff m (u * v * w) ∈ 𝔞 * 𝔞 := by
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun p hp ↦ Ideal.mul_mem_right _ _ ?_
  have hpm : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hpm, map_add]
  exact coeff_mul_mem_mul 𝔞 hu0 hu hv0 hv (by omega)

omit [Fintype σ] in
/-- A non-zero exponent is the sum of the exponent of a variable and an exponent. -/
theorem exists_eq_single_add {e : σ →₀ ℕ} (he : e ≠ 0) :
    ∃ (s : σ) (e' : σ →₀ ℕ), e = Finsupp.single s 1 + e' := by
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp he
  refine ⟨s, e - Finsupp.single s 1, ?_⟩
  ext t
  rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finsupp.zero_apply] at hs
  split_ifs with h
  · subst h
    omega
  · omega

omit [Fintype σ] in
/-- The monomial of an exponent `e` of degree `≥ 2`, evaluated at a family of series `G`, is a
product `G s * G s' * w`. -/
theorem exists_prod_eq_mul_mul (G : σ → MvPowerSeries σ O) {e : σ →₀ ℕ} (he : 2 ≤ e.degree) :
    ∃ (s s' : σ) (w : MvPowerSeries σ O), (e.prod fun t k ↦ G t ^ k) = G s * G s' * w := by
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨s, e1, rfl⟩ := exists_eq_single_add he0
  have he1 : e1 ≠ 0 := by
    rintro rfl
    simp at he
  obtain ⟨s', e2, rfl⟩ := exists_eq_single_add he1
  refine ⟨s, s', e2.prod fun t k ↦ G t ^ k, ?_⟩
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (a := s) (b := 1) (h := fun t k ↦ G t ^ k) (pow_zero _),
    Finsupp.prod_single_index (a := s') (b := 1) (h := fun t k ↦ G t ^ k) (pow_zero _),
    pow_one, pow_one, mul_assoc]

omit [Fintype σ] in
/-- If the series `G k` have constant coefficient zero and coefficients in an ideal `𝔞` in the
degrees `< n`, and `e` is an exponent of degree `≥ 2`, then the coefficients of the monomial of
`e` evaluated at `G`, in the degrees `≤ n`, are in `𝔞 * 𝔞`. -/
theorem coeff_prod_mem_mul (𝔞 : Ideal O) {n : ℕ} {G : σ → MvPowerSeries σ O}
    (hG0 : ∀ k, constantCoeff (G k) = 0)
    (hG : ∀ k (a : σ →₀ ℕ), a.degree < n → coeff a (G k) ∈ 𝔞)
    {e : σ →₀ ℕ} (he : 2 ≤ e.degree) {m : σ →₀ ℕ} (hm : m.degree ≤ n) :
    coeff m (e.prod fun t k ↦ G t ^ k) ∈ 𝔞 * 𝔞 := by
  obtain ⟨s, s', w, hw⟩ := exists_prod_eq_mul_mul G he
  rw [hw]
  exact coeff_mul_mul_mem_mul 𝔞 (hG0 s) (hG s) (hG0 s') (hG s') w hm

/-- If the series `G k` have constant coefficient zero and coefficients in an ideal `𝔞` in the
degrees `< n`, and `f` has no terms of degree `≤ 1`, then the coefficients of `f ∘ G` in the
degrees `≤ n` are in `𝔞 * 𝔞`. -/
theorem coeff_subst_mem_mul (𝔞 : Ideal O) {n : ℕ} {G : σ → MvPowerSeries σ O}
    (hG0 : ∀ k, constantCoeff (G k) = 0)
    (hG : ∀ k (a : σ →₀ ℕ), a.degree < n → coeff a (G k) ∈ 𝔞)
    {f : MvPowerSeries σ O} (hf : ∀ d : σ →₀ ℕ, d.degree ≤ 1 → coeff d f = 0)
    {m : σ →₀ ℕ} (hm : m.degree ≤ n) : coeff m (f.subst G) ∈ 𝔞 * 𝔞 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hG0)]
  refine finsum_induction _ (zero_mem _) (fun _ _ hx hy ↦ add_mem hx hy) fun e ↦ ?_
  by_cases he : e.degree ≤ 1
  · rw [hf e he, zero_smul]
    exact zero_mem _
  · rw [smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (coeff_prod_mem_mul 𝔞 hG0 hG (by omega) hm)

/-! ### The equation of degree `n + 2` -/

variable {M : Matrix σ σ O} {N' : σ → MvPowerSeries σ O}

/-- The coefficient of a monomial `m` of degree `n + 2` in `f ∘ P`, for a series `f` with no
terms of degree `≤ 1`: the terms from the exponents of degree `k + 2 < n + 2`, which carry
`π0 ^ (k + 2)`, and the terms from the exponents of degree `n + 2`, which carry `π0 ^ (n + 2)`. -/
theorem coeff_subst_mulPi_of_no_linear {π0 : O} (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0)
    {f : MvPowerSeries σ O} (hf : ∀ d : σ →₀ ℕ, d.degree ≤ 1 → coeff d f = 0) (n : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree = n + 2) :
    coeff m (f.subst fun j ↦ mulPi π0 M N' j) =
      π0 ^ 2 * (∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        π0 ^ k * (coeff m (monomialSubst M N' e) * coeff e f)) +
      π0 ^ (n + 2) * ∑ e ∈ degreeFinset σ (n + 2),
        coeff m (monomialSubst M N' e) * coeff e f := by
  have h := coeff_subst_mulPi (π0 := π0) (M := M) hN (RingHom.id O) f m
  simp only [MvPowerSeries.map_id, RingHom.id_apply] at h
  have hz : ∀ k, k ≤ 1 → ∑ e ∈ degreeFinset σ k,
      π0 ^ k * (coeff m (monomialSubst M N' e) * coeff e f) = 0 := fun k hk ↦
    Finset.sum_eq_zero fun e he ↦ by
      rw [hf e (by rw [mem_degreeFinset.mp he]; exact hk), mul_zero, mul_zero]
  have h2 : ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 1 + 1),
      π0 ^ (k + 1 + 1) * (coeff m (monomialSubst M N' e) * coeff e f) =
      π0 ^ 2 * (∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        π0 ^ k * (coeff m (monomialSubst M N' e) * coeff e f)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [h, hm, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ',
    hz 0 (by omega), hz (0 + 1) (by omega), h2, ← Finset.mul_sum]
  ring

/-- The equation of degree `n + 2` for the coefficients of a family `G j = c · X j + H j`
commuting with `P`, after cancelling one factor `π0`:
`∑ k, M j k · h k m - π0 ^ (n + 1) · ∑_{|e| = n + 2} c e m · h j e` equals
`c · coeff m (N' j)` minus the coefficient of `m` in `N' j ∘ G`, plus `π0` times a combination
of the coefficients `h j e` of lower degree. -/
theorem coeff_commuting_eq {π0 c : O} (hnzd : ∀ a : O, π0 * a = 0 → a = 0)
    (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0)
    {H : σ → MvPowerSeries σ O} (hH : ∀ i d, d.degree ≤ 1 → coeff d (H i) = 0)
    (hcomm : ∀ j, (C c * X j + H j).subst (fun k ↦ mulPi π0 M N' k) =
      (mulPi π0 M N' j).subst (fun k ↦ C c * X k + H k))
    (j : σ) (n : ℕ) {m : σ →₀ ℕ} (hm : m.degree = n + 2) :
    ∑ k, M j k * coeff m (H k) - π0 ^ (n + 1) * ∑ e ∈ degreeFinset σ (n + 2),
        coeff m (monomialSubst M N' e) * coeff e (H j) =
      c * coeff m (N' j) - coeff m ((N' j).subst fun k ↦ C c * X k + H k) +
        π0 * ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
          π0 ^ k * (coeff m (monomialSubst M N' e) * coeff e (H j)) := by
  have hP : HasSubst (fun k ↦ mulPi π0 M N' k) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp [mulPi, constantCoeff_companion hN]
  have hG : HasSubst (fun k ↦ C c * X k + H k) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by
      have h0 : constantCoeff (H s) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hH s 0 (by simp)
      simp [h0]
  have hc1 : coeff m (C c * mulPi π0 M N' j) = c * (π0 * coeff m (N' j)) := by
    rw [coeff_C_mul, mulPi, coeff_C_mul, coeff_companion (by omega)]
  have hl : coeff m ((C c * X j + H j).subst fun k ↦ mulPi π0 M N' k) =
      c * (π0 * coeff m (N' j)) +
      (π0 ^ 2 * (∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        π0 ^ k * (coeff m (monomialSubst M N' e) * coeff e (H j))) +
      π0 ^ (n + 2) * ∑ e ∈ degreeFinset σ (n + 2),
        coeff m (monomialSubst M N' e) * coeff e (H j)) := by
    rw [subst_add hP, subst_mul hP, subst_C, subst_X hP, map_add, hc1,
      coeff_subst_mulPi_of_no_linear hN (hH j) n hm]
  have hX : ∀ k, coeff m (X k : MvPowerSeries σ O) = 0 := fun k ↦ by
    rw [coeff_X, ite_eq_right]
    rintro rfl
    simp at hm
  have hr : coeff m ((mulPi π0 M N' j).subst fun k ↦ C c * X k + H k) =
      π0 * (∑ k, M j k * coeff m (H k) +
        coeff m ((N' j).subst fun k ↦ C c * X k + H k)) := by
    have hsum : (∑ k, C (M j k) * X k : MvPowerSeries σ O).subst (fun k ↦ C c * X k + H k) =
        ∑ k, C (M j k) * (C c * X k + H k) := by
      rw [← coe_substAlgHom hG, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coe_substAlgHom hG, subst_mul hG, subst_C, subst_X hG]
    rw [mulPi, companion, subst_mul hG, subst_C, subst_add hG, hsum, coeff_C_mul, map_add,
      map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_C_mul, map_add, coeff_C_mul, hX, mul_zero, zero_add]
  have h := congrArg (coeff m) (hcomm j)
  rw [hl, hr] at h
  rw [← sub_eq_zero]
  apply hnzd
  linear_combination (-1 : O) * h

/-! ### The induction on the degree -/

/-- A series commuting with a contracting endomorphism (node H1.R-Y). Let `π0` be an element of
the Jacobson radical of `O` which is not a zero divisor, `M` a matrix with invertible
determinant, `N'` a family of series with no terms of degree `≤ 1`, and
`P j = π0 · (∑ k, M j k · X k + N' j)`. Let `c` be a multiple of `π0`, `H` a family of series
with no terms of degree `≤ 1`, and `G j = c · X j + H j`. If `G j ∘ P = P j ∘ G` for all `j`,
then every coefficient of `H j` is of the form `c · a`, where `a` is congruent modulo `π0` to
the coefficient of `∑ k, M⁻¹ j k · N' k`. -/
theorem exists_coeff_eq_mul {π0 c : O} (hπ : π0 ∈ Ideal.jacobson (⊥ : Ideal O))
    (hnzd : ∀ a : O, π0 * a = 0 → a = 0) (hM : IsUnit M.det)
    (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (hc : c ∈ Ideal.span {π0})
    {H : σ → MvPowerSeries σ O} (hH : ∀ i d, d.degree ≤ 1 → coeff d (H i) = 0)
    (hcomm : ∀ j, (C c * X j + H j).subst (fun k ↦ mulPi π0 M N' k) =
      (mulPi π0 M N' j).subst (fun k ↦ C c * X k + H k))
    (j : σ) (m : σ →₀ ℕ) :
    ∃ a : O, coeff m (H j) = c * a ∧
      a - ∑ k, M⁻¹ j k * coeff m (N' k) ∈ Ideal.span {π0} := by
  suffices key : ∀ (n : ℕ) (j : σ) (m : σ →₀ ℕ), m.degree = n →
      ∃ a : O, coeff m (H j) = c * a ∧
        a - ∑ k, M⁻¹ j k * coeff m (N' k) ∈ Ideal.span {π0} from key _ j m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j m hm
  by_cases hn : n ≤ 1
  · refine ⟨0, by rw [hH j m (hm.trans_le hn), mul_zero], ?_⟩
    rw [zero_sub, Finset.sum_eq_zero fun k _ ↦ by rw [hN k m (hm.trans_le hn), mul_zero],
      neg_zero]
    exact zero_mem _
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have ih' : ∀ j e, e.degree < n + 2 → ∃ a, coeff e (H j) = c * a :=
    fun j e he ↦ (ih _ he j e rfl).imp fun a h ↦ h.1
  choose! b hb using ih'
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hc
  have hG0 : ∀ k, constantCoeff (C c * X k + H k) = 0 := fun k ↦ by
    have h0 : constantCoeff (H k) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hH k 0 (by simp)
    simp [h0]
  have hGc : ∀ k (a : σ →₀ ℕ), a.degree < n + 2 →
      coeff a (C c * X k + H k) ∈ Ideal.span {c} := fun k a ha ↦ by
    rw [map_add, coeff_C_mul, hb k a ha]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c))
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c))
  have hρ' : ∀ j (m : σ →₀ ℕ), m.degree ≤ n + 2 →
      ∃ ρ, coeff m ((N' j).subst fun k ↦ C c * X k + H k) = c * (π0 * ρ) := fun j m hm ↦ by
    have hmem := coeff_subst_mem_mul (Ideal.span {c}) hG0 hGc (hN j) hm
    rw [Ideal.span_singleton_mul_span_singleton] at hmem
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨x * t, ?_⟩
    rw [← hx, ← ht]
    ring
  choose! ρ hρ using hρ'
  let S := degreeFinset σ (n + 2)
  let A : Matrix (σ × S) (σ × S) O := M ⊗ₖ (1 : Matrix S S O)
  let B : Matrix (σ × S) (σ × S) O := Matrix.of fun p q ↦
    if p.1 = q.1 then π0 ^ n * coeff (p.2 : σ →₀ ℕ) (monomialSubst M N' q.2) else 0
  let r : σ × S → O := fun p ↦ -ρ p.1 p.2 + ∑ k ∈ Finset.range n,
    ∑ e ∈ degreeFinset σ (k + 2),
      π0 ^ k * (coeff (p.2 : σ →₀ ℕ) (monomialSubst M N' e) * b p.1 e)
  let w : σ × S → O := fun p ↦ coeff (p.2 : σ →₀ ℕ) (N' p.1) + π0 * r p
  let u : σ × S → O := fun p ↦ coeff (p.2 : σ →₀ ℕ) (H p.1)
  have hA : IsUnit A.det := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
    exact hM.pow _
  have hD := isUnit_det_sub_smul hπ A B hA
  have hsys : (A - π0 • B) *ᵥ u = c • w := by
    funext ⟨i', ⟨m', hm'⟩⟩
    have hdm' : m'.degree = n + 2 := mem_degreeFinset.mp hm'
    have hk := coeff_commuting_eq hnzd hN hH hcomm i' n hdm'
    have hr : ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        π0 ^ k * (coeff m' (monomialSubst M N' e) * coeff e (H i')) =
        c * ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
          π0 ^ k * (coeff m' (monomialSubst M N' e) * b i' e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hb i' e (by
        have := mem_degreeFinset.mp he
        have := Finset.mem_range.mp hk
        omega)]
      ring
    have h1 : (A *ᵥ u) (i', ⟨m', hm'⟩) = ∑ k, M i' k * coeff m' (H k) :=
      kronecker_one_mulVec M u i' ⟨m', hm'⟩
    have h2 : (B *ᵥ u) (i', ⟨m', hm'⟩) = π0 ^ n * ∑ e ∈ degreeFinset σ (n + 2),
        coeff m' (monomialSubst M N' e) * coeff e (H i') := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (degreeFinset σ (n + 2))]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, B, Matrix.of_apply, ite_mul,
        zero_mul, u]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
      rfl
    have hρm := hρ i' m' hdm'.le
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, h1,
      h2, smul_eq_mul, smul_eq_mul]
    change _ = c * (coeff m' (N' i') + π0 * (-ρ i' m' + ∑ k ∈ Finset.range n,
      ∑ e ∈ degreeFinset σ (k + 2), π0 ^ k * (coeff m' (monomialSubst M N' e) * b i' e)))
    linear_combination hk - hρm + π0 * hr
  have hu : u = c • ((A - π0 • B)⁻¹ *ᵥ w) := by
    rw [← Matrix.mulVec_smul, ← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD,
      Matrix.one_mulVec]
  have hmS : m ∈ S := mem_degreeFinset.mpr hm
  refine ⟨((A - π0 • B)⁻¹ *ᵥ w) (j, ⟨m, hmS⟩), congrFun hu (j, ⟨m, hmS⟩), ?_⟩
  have e1 : ((A - π0 • B)⁻¹ *ᵥ w) (j, ⟨m, hmS⟩) - (A⁻¹ *ᵥ w) (j, ⟨m, hmS⟩) ∈
      Ideal.span {π0} := by
    rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    refine Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_right _ _ ?_
    exact inv_sub_smul_sub_inv_mem hπ A B hA _ _
  have e2 : (A⁻¹ *ᵥ w) (j, ⟨m, hmS⟩) - ∑ k, M⁻¹ j k * coeff m (N' k) ∈ Ideal.span {π0} := by
    have hA' : A⁻¹ = M⁻¹ ⊗ₖ (1 : Matrix S S O) := by
      rw [Matrix.inv_kronecker, inv_one]
    have : (A⁻¹ *ᵥ w) (j, ⟨m, hmS⟩) - ∑ k, M⁻¹ j k * coeff m (N' k) =
        π0 * ∑ k, M⁻¹ j k * r (k, ⟨m, hmS⟩) := by
      rw [hA', kronecker_one_mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [w]
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π0)
  have := Ideal.add_mem _ e1 e2
  rwa [sub_add_sub_cancel] at this

/-! ### The norm form -/

open Tate.NormedLogarithm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- A series commuting with a contracting endomorphism, in norm form (node H1.R-Y). Let `K` be a
field with an ultrametric norm, `π0` an element with `0 < ‖π0‖ < 1`, `c` a non-zero element with
`‖c‖ ≤ ‖π0‖`, `M` a square matrix with entries of norm `≤ 1` which maps the vectors with entries
of norm `≤ 1` onto themselves, and `N'`, `H` two families of series with coefficients of norm
`≤ 1` and no terms of degree `≤ 1`. Put `P j = π0 · (∑ l, M j l · X l + N' j)` and
`G j = c · X j + H j`. If `G j ∘ P = P j ∘ G` for all `j`, then for every exponent `a` there is a
vector `v` with entries of norm `≤ 1` with `M v = (coeff a (N' j))_j` and
`‖c⁻¹ · coeff a (H j) - v j‖ ≤ ‖π0‖` for all `j`. -/
theorem norm_coeff_commuting {π0 c : K} (h0 : π0 ≠ 0) (h1 : ‖π0‖ < 1) (hc0 : c ≠ 0)
    (hc : ‖c‖ ≤ ‖π0‖)
    (M : Matrix σ σ K) (hMint : ∀ i j, ‖M i j‖ ≤ 1)
    (hMsurj : ∀ w : σ → K, (∀ j, ‖w j‖ ≤ 1) → ∃ v : σ → K, (∀ j, ‖v j‖ ≤ 1) ∧ M *ᵥ v = w)
    (N' : σ → MvPowerSeries σ K) (hNint : ∀ i a, ‖coeff a (N' i)‖ ≤ 1)
    (hN : ∀ i a, a.degree ≤ 1 → coeff a (N' i) = 0)
    (H : σ → MvPowerSeries σ K) (hHint : ∀ i a, ‖coeff a (H i)‖ ≤ 1)
    (hH : ∀ i a, a.degree ≤ 1 → coeff a (H i) = 0)
    (hcomm : ∀ j, (C c * X j + H j).subst (fun k ↦ C π0 * ((∑ l, C (M k l) * X l) + N' k)) =
      (C π0 * ((∑ l, C (M j l) * X l) + N' j)).subst (fun k ↦ C c * X k + H k)) :
    ∀ a : σ →₀ ℕ, ∃ v : σ → K, (∀ j, ‖v j‖ ≤ 1) ∧ M *ᵥ v = (fun j ↦ coeff a (N' j)) ∧
      ∀ j, ‖c⁻¹ * coeff a (H j) - v j‖ ≤ ‖π0‖ := by
  let φ : unitBall K →+* K := (unitBall K).subtype
  let p : unitBall K := ⟨π0, h1.le⟩
  let cO : unitBall K := ⟨c, hc.trans h1.le⟩
  let MO : Matrix σ σ (unitBall K) := liftMatrix M
  let NO : σ → MvPowerSeries σ (unitBall K) := fun i ↦ liftSeries (N' i)
  let HO : σ → MvPowerSeries σ (unitBall K) := fun i ↦ liftSeries (H i)
  have hp : φ p = π0 := rfl
  have hcO : φ cO = c := rfl
  have hMO : ∀ i j, φ (MO i j) = M i j := subtype_liftMatrix hMint
  have hNO : ∀ i, MvPowerSeries.map φ (NO i) = N' i := fun i ↦ map_liftSeries (hNint i)
  have hHO : ∀ i, MvPowerSeries.map φ (HO i) = H i := fun i ↦ map_liftSeries (hHint i)
  have hπ : p ∈ Ideal.jacobson (⊥ : Ideal (unitBall K)) := mem_jacobson_of_norm_lt_one h1
  have hdet : IsUnit MO.det := isUnit_det_liftMatrix hMint hMsurj
  have hNO0 : ∀ i d, d.degree ≤ 1 → coeff d (NO i) = 0 := by
    intro i d hd
    apply (unitBall K).subtype_injective
    rw [← coeff_map, hNO, hN i d hd, map_zero]
  have hHO0 : ∀ i d, d.degree ≤ 1 → coeff d (HO i) = 0 := by
    intro i d hd
    apply (unitBall K).subtype_injective
    rw [← coeff_map, hHO, hH i d hd, map_zero]
  have hnzd : ∀ a : unitBall K, p * a = 0 → a = 0 := fun a ha ↦
    (mul_eq_zero.mp ha).resolve_left fun h ↦ h0 ((congrArg φ h).trans (map_zero φ))
  have hcspan : cO ∈ Ideal.span {p} := by
    have hq : ‖c * π0⁻¹‖ ≤ 1 := by
      rw [← div_eq_mul_inv, norm_div]
      exact div_le_one_of_le₀ hc (norm_nonneg _)
    exact Ideal.mem_span_singleton'.mpr ⟨⟨c * π0⁻¹, hq⟩, Subtype.ext (inv_mul_cancel_right₀ h0 c)⟩
  have hinj : Function.Injective (MvPowerSeries.map (σ := σ) φ) := fun f g h ↦ by
    ext a
    have ha := congrArg (coeff a) h
    rw [coeff_map, coeff_map] at ha
    exact ha
  have hPO : HasSubst (fun k ↦ mulPi p MO NO k) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp [mulPi, constantCoeff_companion hNO0]
  have hGO : HasSubst (fun k ↦ C cO * X k + HO k) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by
      have hz : constantCoeff (HO s) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hHO0 s 0 (by simp)
      simp [hz]
  have hPmap : ∀ k, MvPowerSeries.map φ (mulPi p MO NO k) =
      C π0 * ((∑ l, C (M k l) * X l) + N' k) := by
    intro k
    simp only [mulPi, companion, map_mul, map_add, map_sum, MvPowerSeries.map_C,
      MvPowerSeries.map_X, hNO, hMO, hp]
  have hGmap : ∀ k, MvPowerSeries.map φ (C cO * X k + HO k) = C c * X k + H k := by
    intro k
    simp only [map_mul, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hHO, hcO]
  have hcomm' : ∀ j, (C cO * X j + HO j).subst (fun k ↦ mulPi p MO NO k) =
      (mulPi p MO NO j).subst (fun k ↦ C cO * X k + HO k) := by
    intro j
    apply hinj
    rw [map_subst hPO, map_subst hGO]
    simp only [hGmap, hPmap]
    exact hcomm j
  intro a
  let u : σ → unitBall K := fun k ↦ coeff a (NO k)
  refine ⟨fun j ↦ φ ((MO⁻¹ *ᵥ u) j), fun j ↦ ((MO⁻¹ *ᵥ u) j).2, ?_, fun j ↦ ?_⟩
  · have h : MO *ᵥ (MO⁻¹ *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    funext j
    have hj := congrArg φ (congrFun h j)
    rw [RingHom.map_mulVec, map_liftMatrix hMint] at hj
    exact hj.trans (by rw [← coeff_map, hNO])
  · obtain ⟨x, hx, hmem⟩ := exists_coeff_eq_mul hπ hnzd hdet hNO0 hcspan hHO0 hcomm' j a
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have hx' : coeff a (H j) = c * φ x := by
      rw [← hHO j, coeff_map, hx, map_mul, hcO]
    have ht' := congrArg φ ht
    rw [map_mul, map_sub, hp] at ht'
    have e : c⁻¹ * coeff a (H j) - φ ((MO⁻¹ *ᵥ u) j) = φ t * π0 := by
      rw [hx', inv_mul_cancel_left₀ hc0]
      exact ht'.symm
    rw [e, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2

/-- Under the hypotheses of `norm_coeff_commuting`, every coefficient of every `H j` has norm
`≤ ‖c‖`: the nonlinear part of a series `c · X + H` commuting with `P` is divisible by `c`. -/
theorem norm_coeff_le_of_commuting {π0 c : K} (h0 : π0 ≠ 0) (h1 : ‖π0‖ < 1) (hc0 : c ≠ 0)
    (hc : ‖c‖ ≤ ‖π0‖)
    (M : Matrix σ σ K) (hMint : ∀ i j, ‖M i j‖ ≤ 1)
    (hMsurj : ∀ w : σ → K, (∀ j, ‖w j‖ ≤ 1) → ∃ v : σ → K, (∀ j, ‖v j‖ ≤ 1) ∧ M *ᵥ v = w)
    (N' : σ → MvPowerSeries σ K) (hNint : ∀ i a, ‖coeff a (N' i)‖ ≤ 1)
    (hN : ∀ i a, a.degree ≤ 1 → coeff a (N' i) = 0)
    (H : σ → MvPowerSeries σ K) (hHint : ∀ i a, ‖coeff a (H i)‖ ≤ 1)
    (hH : ∀ i a, a.degree ≤ 1 → coeff a (H i) = 0)
    (hcomm : ∀ j, (C c * X j + H j).subst (fun k ↦ C π0 * ((∑ l, C (M k l) * X l) + N' k)) =
      (C π0 * ((∑ l, C (M j l) * X l) + N' j)).subst (fun k ↦ C c * X k + H k))
    (j : σ) (a : σ →₀ ℕ) : ‖coeff a (H j)‖ ≤ ‖c‖ := by
  obtain ⟨v, hv, -, hd⟩ :=
    norm_coeff_commuting h0 h1 hc0 hc M hMint hMsurj N' hNint hN H hHint hH hcomm a
  have h : ‖c⁻¹ * coeff a (H j)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c⁻¹ * coeff a (H j) - v j) (v j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((hd j).trans h1.le) (hv j))
  rw [norm_mul, norm_inv] at h
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  calc ‖coeff a (H j)‖ = ‖c‖ * (‖c‖⁻¹ * ‖coeff a (H j)‖) :=
        (mul_inv_cancel_left₀ hcpos.ne' _).symm
    _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left h hcpos.le
    _ = ‖c‖ := mul_one _

end Tate.CommutingSeries
