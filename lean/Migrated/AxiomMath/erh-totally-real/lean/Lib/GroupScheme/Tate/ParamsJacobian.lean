import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The Jacobian of the marked parameters on a tangent eigenvector (node H1.EP)

Source: the last step of equation (5) of `h1-full-proof-audit.md` §3: a `τ`-eigenvector of the
tangent space is the evaluation functional on the cyclic basis.

Let `K` be a field, `ι` the finite set of the old coordinates, and `Sε`, `Sπ` two families
`ι → MvPowerSeries ι K` with zero constant terms, with Jacobians `Aε = jac Sε`, `Aπ = jac Sπ`.
The *gradient* `grad g` of a series `g` is the vector of its coefficients of degree one. Let `ζ`
be a primitive root of unity of order `p ^ h - 1` in `K`, with `p ^ h - 1` invertible in `K`,
and let `Φ` be the family of the marked parameters of `Tate.MarkedParameters` for the exponents
`s ↦ p ^ s`.

Let `v` be a vector with `Aπ v = θ v` and `Aε v = ζ ^ (p ^ s) v` for a row `s < h`, and let `c`
be the pairing of the gradient of the generator of the row `s` with `v`. Then the vector
`jac Φ v` has the entry `θ ^ i * c` at the coordinate `(s, i)` and zero at all other
coordinates. Hence, if `J'` is a left inverse of `jac Φ`, every linear form `b` satisfies
`⟨b, v⟩ = c * ∑ i, θ ^ i * ⟨b, column (s, i) of J'⟩`; and in an ultrametric field, if the term
`i = 0` strictly dominates, `‖⟨b, v⟩‖ = ‖c‖ * ‖⟨b, column (s, 0) of J'⟩‖`.

## Main results

* `grad_subst`, `jac_iter`: the chain rule for a gradient, and the Jacobian of an iterate.
* `jac_params_mulVec_inl`, `jac_params_mulVec_inr`: the vector `jac Φ v`.
* `sum_mul_eq_sum_dual`, `sum_mul_eq_sum_row`: the pairing of a linear form with `v`.
* `norm_sum_mul_eq`: the norm of the pairing when the term `i = 0` dominates.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.LimitEndomorphism Tate.LeadingCoefficient Tate.MarkedParameters

namespace Tate.ParamsJacobian

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {τ' : Type*}

/-! ### Gradients -/

/-- The gradient of a power series: the vector of its coefficients of degree one. -/
noncomputable def grad (g : MvPowerSeries ι K) : ι → K :=
  fun z ↦ coeff (Finsupp.single z 1) g

/-- The entries of the gradient. -/
theorem grad_apply (g : MvPowerSeries ι K) (z : ι) : grad g z = coeff (Finsupp.single z 1) g :=
  rfl

/-- The chain rule: the gradient of `g ∘ F` is the row vector `grad g` times the Jacobian of
`F`, for a series `g` and a family `F` with zero constant terms. -/
theorem grad_subst [Fintype ι] {g : MvPowerSeries ι K} {F : ι → MvPowerSeries ι K}
    (hg0 : constantCoeff g = 0) (hF0 : ∀ i, constantCoeff (F i) = 0) :
    grad (g.subst F) = fun z ↦ ∑ w, grad g w * jac F w z := by
  have key := jac_subst (F := fun _ : Unit ↦ g) (fun _ ↦ hg0) hF0
  funext z
  exact (congrFun (congrFun key ()) z).trans (Matrix.mul_apply ..)

/-- The Jacobian of the `i`-fold iterate of a family with zero constant terms is the `i`-th
power of its Jacobian. -/
theorem jac_iter [Fintype ι] [DecidableEq ι] {S : ι → MvPowerSeries ι K}
    (hS0 : ∀ i, constantCoeff (S i) = 0) (i : ℕ) : jac (iter S i) = jac S ^ i := by
  induction i with
  | zero => rw [iter_zero, jac_X, pow_zero]
  | succ k ih =>
    have key : jac (iter S (k + 1)) = jac (iter S k) * jac S :=
      jac_subst (constantCoeff_iter hS0 k) hS0
    rw [key, ih, pow_succ]

/-- The pairing of the gradient of a constant multiple of a series with a vector. -/
theorem sum_grad_C_mul [Fintype ι] (a : K) (g : MvPowerSeries ι K) (v : ι → K) :
    ∑ z, grad (C a * g) z * v z = a * ∑ z, grad g z * v z := by
  simp only [grad_apply, coeff_C_mul, mul_assoc, Finset.mul_sum]

/-- The pairing of the gradient of a finite sum of series with a vector. -/
theorem sum_grad_sum [Fintype ι] {κ : Type*} (t : Finset κ) (f : κ → MvPowerSeries ι K)
    (v : ι → K) : ∑ z, grad (∑ k ∈ t, f k) z * v z = ∑ k ∈ t, ∑ z, grad (f k) z * v z := by
  simp only [grad_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The pairing of the gradient of a difference of series with a vector. -/
theorem sum_grad_sub [Fintype ι] (f g : MvPowerSeries ι K) (v : ι → K) :
    ∑ z, grad (f - g) z * v z = ∑ z, grad f z * v z - ∑ z, grad g z * v z := by
  simp only [grad_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- The pairing of the gradient of `g ∘ F` with an eigenvector `v` of the Jacobian of `F` for
the eigenvalue `μ` is `μ` times the pairing of the gradient of `g` with `v`. -/
theorem sum_grad_subst_mul [Fintype ι] {g : MvPowerSeries ι K} {F : ι → MvPowerSeries ι K}
    (hg0 : constantCoeff g = 0) (hF0 : ∀ i, constantCoeff (F i) = 0) {v : ι → K} {μ : K}
    (hF : jac F *ᵥ v = μ • v) :
    ∑ z, grad (g.subst F) z * v z = μ * ∑ w, grad g w * v w := by
  have h1 : ∑ z, grad (g.subst F) z * v z = ∑ w, grad g w * (jac F *ᵥ v) w := by
    rw [grad_subst hg0 hF0]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ mul_assoc _ _ _
  rw [h1, hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ mul_left_comm _ _ _

/-- An eigenvector of a matrix for the eigenvalue `μ` is an eigenvector of its `k`-th power for
the eigenvalue `μ ^ k`. -/
theorem pow_mulVec [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} {v : ι → K} {μ : K}
    (hA : A *ᵥ v = μ • v) (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ A k, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ' μ k]

/-- The sum of the powers `ω ^ (k + 1)`, `k < n`, of an element `ω ≠ 1` with `ω ^ n = 1` is
zero. -/
theorem sum_pow_succ_eq_zero {ω : K} {n : ℕ} (h1 : ω ^ n = 1) (hne : ω ≠ 1) :
    ∑ k ∈ Finset.range n, ω ^ (k + 1) = 0 := by
  have h2 : ∑ k ∈ Finset.range n, ω ^ (k + 1) = ω * ∑ k ∈ Finset.range n, ω ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ pow_succ' ω k
  rw [h2, geom_sum_eq hne, h1, sub_self, zero_div, mul_zero]

/-- If two powers of a nonzero primitive root of unity of order `k` are equal, the exponents
are congruent modulo `k`. -/
theorem dvd_of_pow_eq {ζ : K} {k a b : ℕ} (hζ : IsPrimitiveRoot ζ k) (hζ0 : ζ ≠ 0)
    (H : ζ ^ a = ζ ^ b) : (k : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = ζ := ⟨Units.mk0 ζ hζ0, rfl⟩
  have hu : IsPrimitiveRoot u k := IsPrimitiveRoot.coe_units_iff.mp hζ
  have H' : u ^ a = u ^ b :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, H])
  have hmod : a ≡ b [MOD orderOf u] := pow_eq_pow_iff_modEq.mp H'
  rw [← hu.eq_orderOf] at hmod
  exact Nat.modEq_iff_dvd.mp hmod

/-! ### The Fourier projection and the killed part -/

/-- The pairing of the gradient of the Fourier projection of `g` with an eigenvector `v` of the
Jacobian of `Sε` for the eigenvalue `μ`: the average of `(ζ⁻¹ ^ j * μ) ^ (k + 1)`, `k < q - 1`,
times the pairing of the gradient of `g` with `v`. -/
theorem sum_grad_fourier_mul [Fintype ι] [DecidableEq ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {v : ι → K} {μ : K} (hε : jac Sε *ᵥ v = μ • v)
    (ζ : K) (q j : ℕ) {g : MvPowerSeries ι K} (hg0 : constantCoeff g = 0) :
    ∑ z, grad (MarkedParameters.fourier Sε ζ q j g) z * v z = (((q - 1 : ℕ) : K))⁻¹ *
      ∑ k ∈ Finset.range (q - 1), (ζ⁻¹ ^ j * μ) ^ (k + 1) * ∑ z, grad g z * v z := by
  unfold MarkedParameters.fourier
  rw [sum_grad_C_mul, sum_grad_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : jac (iter Sε (k + 1)) *ᵥ v = μ ^ (k + 1) • v := by
    rw [jac_iter hSε0]
    exact pow_mulVec hε (k + 1)
  rw [sum_grad_C_mul, sum_grad_subst_mul hg0 (constantCoeff_iter hSε0 (k + 1)) hk, mul_pow,
    ← pow_mul, mul_assoc]

/-- The pairing of the gradient of the killed part of `g` with an eigenvector `v` of the
Jacobian of `Sε` for an eigenvalue `μ` with `μ ^ (q - 1) = 1` is zero. -/
theorem sum_grad_killed_mul [Fintype ι] [DecidableEq ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {v : ι → K} {μ : K} (hε : jac Sε *ᵥ v = μ • v)
    {q : ℕ} (hμ : μ ^ (q - 1) = 1) {g : MvPowerSeries ι K} (hg0 : constantCoeff g = 0) :
    ∑ z, grad (killed Sε q g) z * v z = 0 := by
  have hk : jac (iter Sε (q - 1)) *ᵥ v = μ ^ (q - 1) • v := by
    rw [jac_iter hSε0]
    exact pow_mulVec hε (q - 1)
  unfold killed
  rw [sum_grad_sub, sum_grad_subst_mul hg0 (constantCoeff_iter hSε0 (q - 1)) hk, hμ, one_mul,
    sub_self]

/-! ### The Jacobian of the marked parameters on an eigenvector -/

/-- The entry of `jac Φ v` at the coordinate `(s', i)`, for the marked parameters `Φ` and a
common eigenvector `v` of the Jacobians of `Sπ` (eigenvalue `θ`) and of `Sε` (eigenvalue
`ζ ^ (p ^ s)`): it is `θ ^ i` times the pairing of the gradient of the generator of the row `s`
with `v` if `s' = s`, and zero otherwise. -/
theorem jac_params_mulVec_inl [Fintype ι] [DecidableEq ι] {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) {ζ : K}
    {p : ℕ} (hp : 2 ≤ p) (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hq : (((p ^ h - 1 : ℕ)) : K) ≠ 0) {hgen : Fin h → MvPowerSeries ι K}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0) (U' : Matrix τ' ι K) {v : ι → K} {θ : K}
    {s : Fin h} (hπ : jac Sπ *ᵥ v = θ • v) (hε : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v)
    (x : Coord h d) :
    (jac (params Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v) (Sum.inl x) =
      if x.1 = s then θ ^ (x.2 : ℕ) * ∑ z, grad (hgen s) z * v z else 0 := by
  obtain ⟨s', i⟩ := x
  show (jac (params Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v) (Sum.inl ⟨s', i⟩) =
    if s' = s then θ ^ (i : ℕ) * ∑ z, grad (hgen s) z * v z else 0
  have hn0 : p ^ h - 1 ≠ 0 := fun h0 ↦ hq (by rw [h0, Nat.cast_zero])
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hpos : 1 ≤ p ^ h := Nat.one_le_pow _ _ (by omega)
  have hθ : jac (iter Sπ (i : ℕ)) *ᵥ v = θ ^ (i : ℕ) • v := by
    rw [jac_iter hSπ0]
    exact pow_mulVec hπ _
  have hstep : (jac (params Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v)
      (Sum.inl ⟨s', i⟩) =
      θ ^ (i : ℕ) *
        ∑ z, grad (MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (s' : ℕ)) (hgen s')) z * v z :=
    sum_grad_subst_mul (constantCoeff_fourier hSε0 ζ _ _ (hgen0 s'))
      (constantCoeff_iter hSπ0 _) hθ
  rw [hstep, sum_grad_fourier_mul hSε0 hε ζ (p ^ h) _ (hgen0 s')]
  by_cases hx : s = s'
  · subst hx
    have hω : ζ⁻¹ ^ p ^ (s : ℕ) * ζ ^ p ^ (s : ℕ) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
    rw [ite_eq_left rfl, hω]
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc (((p ^ h - 1 : ℕ) : K))⁻¹, inv_mul_cancel₀ hq, one_mul]
  · have hω1 : (ζ⁻¹ ^ p ^ (s' : ℕ) * ζ ^ p ^ (s : ℕ)) ^ (p ^ h - 1) = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (p ^ (s' : ℕ)) (p ^ h - 1),
        mul_comm (p ^ (s : ℕ)) (p ^ h - 1), pow_mul, pow_mul, inv_pow, hζ.pow_eq_one, inv_one,
        one_pow, one_pow, mul_one]
    have hωne : ζ⁻¹ ^ p ^ (s' : ℕ) * ζ ^ p ^ (s : ℕ) ≠ 1 := by
      intro h1
      rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ hζ0)] at h1
      have hdvd := dvd_of_pow_eq hζ hζ0 h1
      push_cast [Nat.cast_sub hpos] at hdvd
      exact hx (Fin.ext (eq_of_dvd_pow_sub_pow hp s.2 s'.2 hdvd))
    rw [ite_eq_right fun e ↦ hx e.symm, ← Finset.sum_mul, sum_pow_succ_eq_zero hω1 hωne, zero_mul,
      mul_zero, mul_zero]

/-- The entries of `jac Φ v` at the complement coordinates are zero, for the marked parameters
`Φ` and an eigenvector `v` of the Jacobian of `Sε` for the eigenvalue `ζ ^ (p ^ s)`. -/
theorem jac_params_mulVec_inr [Fintype ι] [DecidableEq ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (Sπ : ι → MvPowerSeries ι K) {ζ : K} {p : ℕ}
    (hζ : IsPrimitiveRoot ζ (p ^ h - 1)) (hgen : Fin h → MvPowerSeries ι K)
    (U' : Matrix τ' ι K) {v : ι → K} {s : Fin h}
    (hε : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v) (y : τ') :
    (jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v) (Sum.inr y) =
      0 := by
  have hμ : (ζ ^ p ^ (s : ℕ)) ^ (p ^ h - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  show ∑ z, grad (killed Sε (p ^ h) (∑ z', C (U' y z') * X z')) z * v z = 0
  exact sum_grad_killed_mul hSε0 hε hμ (constantCoeff_sum_C_mul _ _ constantCoeff_X)

/-! ### The pairing of a linear form with the eigenvector -/

/-- The pairing of a linear form `b` with the vector `J' w` is the sum over the columns `y` of
`J'` of `w y` times the pairing of `b` with the column `y`. -/
theorem sum_mul_mulVec [Fintype ι] {κ : Type*} [Fintype κ] (b : ι → K) (J' : Matrix ι κ K)
    (w : κ → K) : ∑ z, b z * (J' *ᵥ w) z = ∑ y, w y * ∑ z, b z * J' z y := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

/-- If `J'` is a left inverse of the Jacobian of the marked parameters, the pairing of a linear
form `b` with the eigenvector `v` is `c` times the sum over the coordinates `(s, i)` of the row
`s` of `θ ^ i` times the pairing of `b` with the column `(s, i)` of `J'`; here `c` is the
pairing of the gradient of the generator of the row `s` with `v`. -/
theorem sum_mul_eq_sum_dual [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) {ζ : K}
    {p : ℕ} (hp : 2 ≤ p) (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hq : (((p ^ h - 1 : ℕ)) : K) ≠ 0) {hgen : Fin h → MvPowerSeries ι K}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0) {U' : Matrix τ' ι K} {v : ι → K} {θ : K}
    {s : Fin h} (hπ : jac Sπ *ᵥ v = θ • v) (hε : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v)
    {J' : Matrix ι (Coord h d ⊕ τ') K}
    (hJ : J' * jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') = 1)
    (b : ι → K) :
    ∑ z, b z * v z = (∑ z, grad (hgen s) z * v z) * ∑ x : Coord h d,
      (if x.1 = s then θ ^ (x.2 : ℕ) * ∑ z, b z * J' z (Sum.inl x) else 0) := by
  have hv : v =
      J' *ᵥ (jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  have h1 : ∑ z, b z * v z = ∑ z, b z *
      (J' *ᵥ (jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v)) z := by
    rw [← hv]
  have h2 : ∑ y : τ', (jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') *ᵥ v)
      (Sum.inr y) * ∑ z, b z * J' z (Sum.inr y) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      rw [jac_params_mulVec_inr hSε0 Sπ hζ hgen U' hε y, zero_mul]
  rw [h1, sum_mul_mulVec, Fintype.sum_sum_type, h2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [jac_params_mulVec_inl hSε0 hSπ0 hp hζ hq hgen0 U' hπ hε x]
  split_ifs <;> ring

/-- If `J'` is a left inverse of the Jacobian of the marked parameters, the pairing of a linear
form `b` with the eigenvector `v` is `c` times the sum over `i < d s` of `θ ^ i` times the
pairing of `b` with the column `(s, i)` of `J'`; here `c` is the pairing of the gradient of the
generator of the row `s` with `v`. -/
theorem sum_mul_eq_sum_row [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) {ζ : K}
    {p : ℕ} (hp : 2 ≤ p) (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hq : (((p ^ h - 1 : ℕ)) : K) ≠ 0) {hgen : Fin h → MvPowerSeries ι K}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0) {U' : Matrix τ' ι K} {v : ι → K} {θ : K}
    {s : Fin h} (hπ : jac Sπ *ᵥ v = θ • v) (hε : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v)
    {J' : Matrix ι (Coord h d ⊕ τ') K}
    (hJ : J' * jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') = 1)
    (b : ι → K) :
    ∑ z, b z * v z = (∑ z, grad (hgen s) z * v z) * ∑ i : Fin (d s),
      θ ^ (i : ℕ) * ∑ z, b z * J' z (Sum.inl ⟨s, i⟩) := by
  refine (sum_mul_eq_sum_dual hSε0 hSπ0 hp hζ hq hgen0 hπ hε hJ b).trans ?_
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left rfl
  · intro s' _ hs'
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right hs'
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-! ### The norm of the pairing -/

/-- In an ultrametric field: if the pairing of `b` with the column `(s, 0)` of `J'` has norm
`B > 0` and, for every `i ≠ 0`, the pairing of `b` with the column `(s, i)` has norm `< B`
after multiplication by `‖θ‖ ^ i`, then the pairing of `b` with the eigenvector `v` has norm
`‖c‖ * B`; here `c` is the pairing of the gradient of the generator of the row `s` with `v`. -/
theorem norm_sum_mul_eq [IsUltrametricDist K] [Fintype ι] [DecidableEq ι] [Fintype τ']
    [DecidableEq τ'] {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) {ζ : K}
    {p : ℕ} (hp : 2 ≤ p) (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    (hq : (((p ^ h - 1 : ℕ)) : K) ≠ 0) {hgen : Fin h → MvPowerSeries ι K}
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0) {U' : Matrix τ' ι K} {v : ι → K} {θ : K}
    {s : Fin h} (hπ : jac Sπ *ᵥ v = θ • v) (hε : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v)
    {J' : Matrix ι (Coord h d ⊕ τ') K}
    (hJ : J' * jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s ↦ p ^ (s : ℕ)) hgen U') = 1) (b : ι → K)
    (hd : 0 < d s) {B r : ℝ} (hB : 0 < B) (hθ : ‖θ‖ = r)
    (hB0 : ‖∑ z, b z * J' z (Sum.inl ⟨s, ⟨0, hd⟩⟩)‖ = B)
    (hlt : ∀ i : Fin (d s), (i : ℕ) ≠ 0 →
      ‖∑ z, b z * J' z (Sum.inl ⟨s, i⟩)‖ * r ^ (i : ℕ) < B) :
    ‖∑ z, b z * v z‖ = ‖∑ z, grad (hgen s) z * v z‖ * B := by
  obtain ⟨T, hT⟩ : ∃ T : Fin (d s) → K,
      T = fun i : Fin (d s) ↦ θ ^ (i : ℕ) * ∑ z, b z * J' z (Sum.inl ⟨s, i⟩) := ⟨_, rfl⟩
  have hT0 : ‖T ⟨0, hd⟩‖ = B := by
    rw [hT]
    show ‖θ ^ 0 * ∑ z, b z * J' z (Sum.inl ⟨s, ⟨0, hd⟩⟩)‖ = B
    rw [pow_zero, one_mul, hB0]
  have hrest : ‖∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin (d s)), T i‖ < B :=
    norm_sum_lt _ T hB fun i hi ↦ by
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      rw [hT]
      show ‖θ ^ (i : ℕ) * ∑ z, b z * J' z (Sum.inl ⟨s, i⟩)‖ < B
      rw [norm_mul, norm_pow, hθ, mul_comm]
      exact hlt i hi0
  have hsum : ‖∑ i, T i‖ = B := by
    rw [← Finset.add_sum_erase _ T (Finset.mem_univ (⟨0, hd⟩ : Fin (d s))),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hT0]; exact hrest.ne'), hT0]
    exact max_eq_left hrest.le
  rw [sum_mul_eq_sum_row hSε0 hSπ0 hp hζ hq hgen0 hπ hε hJ b, norm_mul]
  congr 1
  rw [← hsum, hT]
