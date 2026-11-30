import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.NormedLogarithm
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The marked parameters (node H1.M3b)

Source: `h1-full-proof-audit.md`, §3, line 103: "Choose parameters `X_(s,i) = [π^i]^* X_(s,0)`".
This file makes the choice exact with the help of an endomorphism of finite order.

Let `K` be a field with an ultrametric norm; a power series over `K` is *integral* if all its
coefficients have norm `≤ 1`. Let `ι` be the finite set of the old coordinates, and let `Sε`,
`Sπ` be two commuting integral families `ι → MvPowerSeries ι K` with zero constant terms such
that the `q`-fold iterate of `Sε` is `Sε`. Let `ζ` be an element of `K` with `ζ ^ (q - 1) = 1`.

For a series `g`, the *Fourier projection* `fourier Sε ζ q j g` is the average of the series
`ζ ^ (-j m) · (g ∘ Sε^{∘m})`, `1 ≤ m ≤ q - 1`; it is an eigen-series of `g ↦ g ∘ Sε` for the
eigenvalue `ζ ^ j`. The series `killed Sε q g = g - g ∘ Sε^{∘(q-1)}` is killed by `Sε`.

The *marked parameters* are the family `params`, indexed by `Coord h d ⊕ τ'`:
`X_(s,i) = (fourier of the generator of the row s) ∘ Sπ^{∘i}` on the coordinates `(s, i)`, and
the killed parts of given linear forms on the complement `τ'`.

## Main results

* (P1) `fourier_subst`: `(fourier Sε ζ q j g) ∘ Sε = ζ ^ j · fourier Sε ζ q j g`.
* (P2) `killed_subst`: `(killed Sε q g) ∘ Sε = 0`.
* (P3) `constantCoeff_params`, `norm_coeff_params_le`: the marked parameters are integral series
  with zero constant terms.
* (P4) `params_inl_subst`, `params_inr_subst`, `params_shift`: the marked parameters are
  eigen-series of `Sε`, and `Sπ` maps `X_(s,i)` to `X_(s,i+1)`.
* (P5) `exists_integral_inverse`, `exists_inverse_params`: an integral family with zero constant
  terms whose Jacobian has an integral two-sided inverse matrix has an integral two-sided
  inverse family.
* (P6) `conj_params_eps`: in the new coordinates `Sε` is diagonal.
* (P7) `conj_comm`, `conj_params_comm`: conjugates of commuting families commute.
* (P8) `conj_params_shift`: in the new coordinates `Sπ` maps the variable `(s, i)` to the
  variable `(s, i + 1)`.
* (P9) `norm_coeff_subst_le'`, `norm_coeff_conj_le`: integrality of substitutions (for two index
  types) and of an integral endomorphism in new integral coordinates.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.LimitEndomorphism Tate.NormedLogarithm Tate.LeadingCoefficient

namespace Tate.MarkedParameters

/-! ### Algebra: the Fourier projection and the killed part -/

section Algebra

variable {K : Type*} [NormedField K] {ι : Type*}

/-- The Fourier projection of `g` on the eigenspace of `g ↦ g ∘ Sε` for the eigenvalue
`ζ ^ j`. -/
noncomputable def fourier (Sε : ι → MvPowerSeries ι K) (ζ : K) (q j : ℕ)
    (g : MvPowerSeries ι K) : MvPowerSeries ι K :=
  C (((q - 1 : ℕ) : K))⁻¹ *
    ∑ k ∈ Finset.range (q - 1), C (ζ⁻¹ ^ (j * (k + 1))) * g.subst (iter Sε (k + 1))

/-- The part of `g` killed by `Sε`: `g - g ∘ Sε^{∘(q-1)}`. -/
noncomputable def killed (Sε : ι → MvPowerSeries ι K) (q : ℕ) (g : MvPowerSeries ι K) :
    MvPowerSeries ι K :=
  g - g.subst (iter Sε (q - 1))

/-- Substitution commutes with the multiplication by a constant. -/
theorem subst_C_mul {σ τ : Type*} {G : σ → MvPowerSeries τ K} (hG : HasSubst G) (c : K)
    (f : MvPowerSeries σ K) : (C c * f).subst G = C c * f.subst G := by
  rw [← coe_substAlgHom hG, map_mul, coe_substAlgHom, subst_C]

/-- (P1) The Fourier projection for the eigenvalue `ζ ^ j` is an eigen-series of `g ↦ g ∘ Sε`
for the eigenvalue `ζ ^ j`, if the `q`-fold iterate of `Sε` is `Sε` and `ζ ^ (q - 1) = 1`. -/
theorem fourier_subst [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {ζ : K} {q : ℕ} (hq2 : 2 ≤ q)
    (hεq : iter Sε q = Sε) (hζ : ζ ^ (q - 1) = 1) (j : ℕ) (g : MvPowerSeries ι K) :
    (fourier Sε ζ q j g).subst Sε = C (ζ ^ j) * fourier Sε ζ q j g := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have hn : n + 2 - 1 = n + 1 := rfl
  rw [hn] at hζ
  have hS := hasSubst_of_constantCoeff_zero hSε0
  have hζ0 : ζ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero n)] at hζ
    exact zero_ne_one hζ
  -- the terms of the sum
  have hterm : ∀ k : ℕ, (g.subst (iter Sε (k + 1))).subst Sε = g.subst (iter Sε (k + 2)) :=
    fun k ↦ subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSε0 (k + 1))) hS g
  have hpow : ∀ k : ℕ, ζ⁻¹ ^ (j * (k + 1)) = ζ ^ j * ζ⁻¹ ^ (j * (k + 2)) := fun k ↦ by
    have e : j * (k + 2) = j + j * (k + 1) := by ring
    rw [e, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
  have hlast : C (ζ⁻¹ ^ (j * (n + 2))) * g.subst (iter Sε (n + 2)) =
      C (ζ⁻¹ ^ (j * (0 + 1))) * g.subst (iter Sε (0 + 1)) := by
    have e : j * (n + 2) = (n + 1) * j + j * (0 + 1) := by ring
    rw [hεq, zero_add, iter_one hSε0, e, pow_add, pow_mul, inv_pow, hζ, inv_one, one_pow,
      one_mul]
  have hsum : ∑ k ∈ Finset.range (n + 1),
        C (ζ⁻¹ ^ (j * (k + 2))) * g.subst (iter Sε (k + 2)) =
      ∑ k ∈ Finset.range (n + 1), C (ζ⁻¹ ^ (j * (k + 1))) * g.subst (iter Sε (k + 1)) := by
    rw [Finset.sum_range_succ, hlast,
      Finset.sum_range_succ' (fun k ↦ C (ζ⁻¹ ^ (j * (k + 1))) * g.subst (iter Sε (k + 1)))]
  unfold fourier
  rw [hn, subst_C_mul hS, subst_sum_C_mul hS, ← hsum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hterm k, hpow k, map_mul, mul_assoc]

/-- (P2) The series `g - g ∘ Sε^{∘(q-1)}` is killed by `Sε`, if the `q`-fold iterate of `Sε` is
`Sε`. -/
theorem killed_subst [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {q : ℕ} (hq2 : 2 ≤ q) (hεq : iter Sε q = Sε)
    (g : MvPowerSeries ι K) : (killed Sε q g).subst Sε = 0 := by
  have hS := hasSubst_of_constantCoeff_zero hSε0
  have h : (g.subst (iter Sε (q - 1))).subst Sε = g.subst (iter Sε (q - 1 + 1)) :=
    subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSε0 (q - 1))) hS g
  have e : q - 1 + 1 = q := by omega
  unfold killed
  rw [subst_sub hS, h, e, hεq, sub_self]

/-- The Fourier projection of a series with zero constant term has zero constant term. -/
theorem constantCoeff_fourier [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (ζ : K) (q j : ℕ) {g : MvPowerSeries ι K}
    (hg0 : constantCoeff g = 0) : constantCoeff (fourier Sε ζ q j g) = 0 := by
  unfold fourier
  rw [map_mul, constantCoeff_sum_C_mul _ _ fun k ↦ constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSε0 (k + 1)))
    (constantCoeff_iter hSε0 (k + 1)) hg0, mul_zero]

/-- The killed part of a series with zero constant term has zero constant term. -/
theorem constantCoeff_killed [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (q : ℕ) {g : MvPowerSeries ι K}
    (hg0 : constantCoeff g = 0) : constantCoeff (killed Sε q g) = 0 := by
  unfold killed
  rw [map_sub, hg0, constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSε0 (q - 1)))
    (constantCoeff_iter hSε0 (q - 1)) hg0, sub_zero]

/-- A root of unity has norm `1`. -/
theorem norm_eq_one_of_pow_eq_one {ζ : K} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) : ‖ζ‖ = 1 := by
  have h : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn).mp h

end Algebra

/-! ### Integrality -/

section Integrality

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ τ : Type*}

omit [IsUltrametricDist K] in
/-- The product of an integral series and a constant of norm `≤ 1` is integral. -/
theorem norm_coeff_C_mul_le {c : K} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (C c * f)‖ ≤ 1 := by
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_mul hc (hf a) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- A finite sum of integral series is integral. -/
theorem norm_coeff_sum_le {κ : Type*} (s : Finset κ) {f : κ → MvPowerSeries σ K}
    (hf : ∀ k ∈ s, ∀ a, ‖coeff a (f k)‖ ≤ 1) (a : σ →₀ ℕ) : ‖coeff a (∑ k ∈ s, f k)‖ ≤ 1 := by
  rw [map_sum]
  exact norm_sum_le_of_le zero_le_one s fun k hk ↦ hf k hk a

/-- (P9) The substitution of an integral family with zero constant terms into an integral
series is an integral series; here the series and the family may have different variables. -/
theorem norm_coeff_subst_le' [Finite τ] {f : MvPowerSeries τ K} {F : τ → MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hF : ∀ i a, ‖coeff a (F i)‖ ≤ 1)
    (hF0 : ∀ i, constantCoeff (F i) = 0) (a : σ →₀ ℕ) : ‖coeff a (f.subst F)‖ ≤ 1 := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hF0)]
  refine finsum_induction (‖·‖ ≤ 1) (by simp) (fun _ _ ↦ norm_add_le_of_le) fun e ↦ ?_
  have hprod : ‖coeff a (e.prod fun s k ↦ F s ^ k)‖ ≤ 1 := by
    rw [Finsupp.prod]
    exact norm_coeff_prod_le _ (fun i _ ↦ norm_coeff_pow_le (hF i) _) a
  simp only [smul_eq_mul, norm_mul]
  exact (mul_le_mul (hf e) hprod (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- (P9) An integral endomorphism `S` with zero constant terms, written in new coordinates given
by integral families `Φ` and `Ψ` (the second with zero constant terms), is integral. -/
theorem norm_coeff_conj_le [Finite σ] {Φ : τ → MvPowerSeries σ K}
    {Ψ : σ → MvPowerSeries τ K} {S : σ → MvPowerSeries σ K}
    (hΦ : ∀ i a, ‖coeff a (Φ i)‖ ≤ 1) (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hS : ∀ j a, ‖coeff a (S j)‖ ≤ 1)
    (hS0 : ∀ j, constantCoeff (S j) = 0) (i : τ) (a : τ →₀ ℕ) :
    ‖coeff a (conj Φ Ψ S i)‖ ≤ 1 :=
  norm_coeff_subst_le' (norm_coeff_subst_le (hΦ i) hS hS0) hΨ hΨ0 a

/-- The Fourier projection of an integral series is integral, if `Sε` is an integral family with
zero constant terms, `ζ ^ (q - 1) = 1` and `q - 1` has norm `1`. -/
theorem norm_coeff_fourier_le [Finite σ] {Sε : σ → MvPowerSeries σ K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {ζ : K} {q : ℕ}
    (hq2 : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1) (hq : ‖((q - 1 : ℕ) : K)‖ = 1) (j : ℕ)
    {g : MvPowerSeries σ K} (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a (fourier Sε ζ q j g)‖ ≤ 1 := by
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one (by omega) hζ
  refine norm_coeff_C_mul_le (by rw [norm_inv, hq, inv_one]) (norm_coeff_sum_le _ fun k _ ↦
    norm_coeff_C_mul_le (by rw [norm_pow, norm_inv, hζ1, inv_one, one_pow])
      (norm_coeff_subst_le hg (norm_coeff_iter_le hSε hSε0 (k + 1))
        (constantCoeff_iter hSε0 (k + 1)))) a

/-- The killed part of an integral series is integral, if `Sε` is an integral family with zero
constant terms. -/
theorem norm_coeff_killed_le [Finite σ] {Sε : σ → MvPowerSeries σ K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (q : ℕ)
    {g : MvPowerSeries σ K} (hg : ∀ a, ‖coeff a g‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a (killed Sε q g)‖ ≤ 1 :=
  norm_coeff_sub_le hg (norm_coeff_subst_le hg (norm_coeff_iter_le hSε hSε0 (q - 1))
    (constantCoeff_iter hSε0 (q - 1))) a

/-- (P5) An integral family `Φ` with zero constant terms whose Jacobian has a two-sided inverse
matrix `J'` with entries of norm `≤ 1` has a two-sided inverse family `Ψ` which is integral, has
zero constant terms and Jacobian `J'`. -/
theorem exists_integral_inverse [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {Φ : τ → MvPowerSeries σ K} (hΦ : ∀ i a, ‖coeff a (Φ i)‖ ≤ 1)
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) {J' : Matrix σ τ K} (hJ' : ∀ i j, ‖J' i j‖ ≤ 1)
    (h1 : jac Φ * J' = 1) (h2 : J' * jac Φ = 1) :
    ∃ Ψ : σ → MvPowerSeries τ K, (∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) ∧
      (∀ j, constantCoeff (Ψ j) = 0) ∧ jac Ψ = J' ∧
      (∀ i, (Φ i).subst Ψ = X i) ∧ (∀ j, (Ψ j).subst Φ = X j) := by
  let φ : unitBall K →+* K := (unitBall K).subtype
  let ΦO : τ → MvPowerSeries σ (unitBall K) := fun i ↦ liftSeries (Φ i)
  let JO : Matrix σ τ (unitBall K) := fun i j ↦ liftScalar (J' i j)
  have hφ : Function.Injective φ := (unitBall K).subtype_injective
  have hΦO : ∀ i, MvPowerSeries.map φ (ΦO i) = Φ i := fun i ↦ map_liftSeries (hΦ i)
  have hΦO0 : ∀ i, constantCoeff (ΦO i) = 0 := fun i ↦ by
    apply hφ
    rw [← constantCoeff_map, hΦO, hΦ0 i, map_zero]
  have hjac : (jac ΦO).map φ = jac Φ := by
    ext i j
    rw [Matrix.map_apply, jac_apply, jac_apply, ← coeff_map, hΦO]
  have hJO : JO.map φ = J' := by
    ext i j
    exact subtype_liftScalar (hJ' i j)
  have hJ1 : jac ΦO * JO = 1 := by
    apply Matrix.map_injective hφ
    show (jac ΦO * JO).map φ = (1 : Matrix τ τ (unitBall K)).map φ
    rw [Matrix.map_mul, hjac, hJO, h1, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hJ2 : JO * jac ΦO = 1 := by
    apply Matrix.map_injective hφ
    show (JO * jac ΦO).map φ = (1 : Matrix σ σ (unitBall K)).map φ
    rw [Matrix.map_mul, hjac, hJO, h2, Matrix.map_one _ (map_zero φ) (map_one φ)]
  obtain ⟨ΨO, hΨO0, hΨOJ, hΦΨO, hΨΦO⟩ := exists_inverse hΦO0 hJ1 hJ2
  refine ⟨fun j ↦ MvPowerSeries.map φ (ΨO j), fun j a ↦ ?_, fun j ↦ ?_, ?_, fun i ↦ ?_,
    fun j ↦ ?_⟩
  · rw [coeff_map]
    exact (coeff a (ΨO j)).2
  · rw [constantCoeff_map, hΨO0 j, map_zero]
  · ext j i
    rw [jac_apply, coeff_map, ← jac_apply ΨO, hΨOJ]
    exact subtype_liftScalar (hJ' j i)
  · have h := congrArg (MvPowerSeries.map φ) (hΦΨO i)
    rwa [map_subst (hasSubst_of_constantCoeff_zero hΨO0), hΦO, MvPowerSeries.map_X] at h
  · have h := congrArg (MvPowerSeries.map φ) (hΨΦO j)
    rw [map_subst (hasSubst_of_constantCoeff_zero hΦO0), MvPowerSeries.map_X] at h
    simp only [hΦO] at h
    exact h

omit [IsUltrametricDist K] in
/-- Conjugates of commuting families commute: if the endomorphisms `S` and `T` commute, then
they commute when written in the new coordinates. -/
theorem conj_comm [Finite σ] [Finite τ] {Φ : τ → MvPowerSeries σ K}
    {Ψ : σ → MvPowerSeries τ K} {S T : σ → MvPowerSeries σ K}
    (hΦ0 : ∀ i, constantCoeff (Φ i) = 0) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) (hS0 : ∀ j, constantCoeff (S j) = 0)
    (hT0 : ∀ j, constantCoeff (T j) = 0) (hST : ∀ j, (S j).subst T = (T j).subst S) (i : τ) :
    (conj Φ Ψ S i).subst (conj Φ Ψ T) = (conj Φ Ψ T i).subst (conj Φ Ψ S) := by
  have h1 : conj Φ Ψ (fun j ↦ (S j).subst T) i = (conj Φ Ψ S i).subst (conj Φ Ψ T) :=
    congrFun (conj_comp hΦ0 hΨ0 hΨΦ hS0 hT0) i
  have h2 : conj Φ Ψ (fun j ↦ (T j).subst S) i = (conj Φ Ψ T i).subst (conj Φ Ψ S) :=
    congrFun (conj_comp hΦ0 hΨ0 hΨΦ hT0 hS0) i
  rw [← h1, ← h2, show (fun j ↦ (S j).subst T) = fun j ↦ (T j).subst S from funext hST]

end Integrality

/-! ### The marked parameters -/

section Params

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ} {τ' : Type*}

/-- The marked parameters: `X_(s,i) = (fourier of the generator of row s) ∘ Sπ^{∘i}`, and the
complement coordinates. -/
noncomputable def params [Fintype ι] (Sε Sπ : ι → MvPowerSeries ι K) (ζ : K) (q : ℕ)
    (ex : Fin h → ℕ) (hgen : Fin h → MvPowerSeries ι K) (U' : Matrix τ' ι K) :
    Coord h d ⊕ τ' → MvPowerSeries ι K
  | Sum.inl x => (fourier Sε ζ q (ex x.1) (hgen x.1)).subst (iter Sπ (x.2 : ℕ))
  | Sum.inr y => killed Sε q (∑ z, C (U' y z) * X z)

variable [Fintype ι] {Sε Sπ : ι → MvPowerSeries ι K} {ζ : K} {q : ℕ} {ex : Fin h → ℕ}
  {hgen : Fin h → MvPowerSeries ι K} {U' : Matrix τ' ι K}

/-- (P3) The marked parameters have zero constant terms. -/
theorem constantCoeff_params (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (i : Coord h d ⊕ τ') : constantCoeff (params Sε Sπ ζ q ex hgen U' i) = 0 := by
  cases i with
  | inl x =>
    exact constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSπ0 _)) (constantCoeff_iter hSπ0 _)
      (constantCoeff_fourier hSε0 ζ q _ (hgen0 x.1))
  | inr y =>
    exact constantCoeff_killed hSε0 q (constantCoeff_sum_C_mul _ _ constantCoeff_X)

/-- (P3) The marked parameters are integral series. -/
theorem norm_coeff_params_le [IsUltrametricDist K] (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1)
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hq2 : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq : ‖((q - 1 : ℕ) : K)‖ = 1) (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hU' : ∀ y z, ‖U' y z‖ ≤ 1) (i : Coord h d ⊕ τ') (a : ι →₀ ℕ) :
    ‖coeff a (params Sε Sπ ζ q ex hgen U' i)‖ ≤ 1 := by
  cases i with
  | inl x =>
    exact norm_coeff_subst_le (norm_coeff_fourier_le hSε hSε0 hq2 hζ hq _ (hgen1 x.1))
      (norm_coeff_iter_le hSπ hSπ0 _) (constantCoeff_iter hSπ0 _) a
  | inr y =>
    exact norm_coeff_killed_le hSε hSε0 q (norm_coeff_sum_le _ fun z _ ↦
      norm_coeff_C_mul_le (hU' y z) (norm_coeff_X_le z)) a

/-- (P4) The marked parameter `X_(s,i)` is an eigen-series of `Sε` for the eigenvalue
`ζ ^ ex s`. -/
theorem params_inl_subst (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hq2 : 2 ≤ q) (hεq : iter Sε q = Sε)
    (hζ : ζ ^ (q - 1) = 1) (hεπ : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ) (x : Coord h d) :
    (params Sε Sπ ζ q ex hgen U' (Sum.inl x)).subst Sε =
      C (ζ ^ ex x.1) * params Sε Sπ ζ q ex hgen U' (Sum.inl x) := by
  have hS := hasSubst_of_constantCoeff_zero hSε0
  have hI := hasSubst_of_constantCoeff_zero (constantCoeff_iter hSπ0 (x.2 : ℕ))
  have hcomm : (fun s ↦ (iter Sπ (x.2 : ℕ) s).subst Sε) =
      fun s ↦ (Sε s).subst (iter Sπ (x.2 : ℕ)) := funext fun s ↦
    (subst_iter_comm hSπ0 hSε0 (fun i ↦ (hεπ i).symm) (x.2 : ℕ) s).symm
  show ((fourier Sε ζ q (ex x.1) (hgen x.1)).subst (iter Sπ (x.2 : ℕ))).subst Sε =
    C (ζ ^ ex x.1) * (fourier Sε ζ q (ex x.1) (hgen x.1)).subst (iter Sπ (x.2 : ℕ))
  rw [subst_comp_subst_apply hI hS, hcomm, ← subst_comp_subst_apply hS hI,
    fourier_subst hSε0 hq2 hεq hζ, subst_C_mul hI]

/-- (P4) The marked parameters on the complement are killed by `Sε`. -/
theorem params_inr_subst (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hq2 : 2 ≤ q)
    (hεq : iter Sε q = Sε) (y : τ') :
    (params (h := h) (d := d) Sε Sπ ζ q ex hgen U' (Sum.inr y)).subst Sε = 0 :=
  killed_subst hSε0 hq2 hεq _

/-- (P4) Substituting `Sπ` in the marked parameter `X_(s,i)` gives the marked parameter
`X_(s,i+1)`. -/
theorem params_shift (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (x y : Coord h d)
    (h1 : (y.1 : ℕ) = x.1) (h2 : (y.2 : ℕ) = (x.2 : ℕ) + 1) :
    (params Sε Sπ ζ q ex hgen U' (Sum.inl x)).subst Sπ =
      params Sε Sπ ζ q ex hgen U' (Sum.inl y) := by
  obtain ⟨s, i⟩ := x
  obtain ⟨t, k⟩ := y
  obtain rfl : t = s := Fin.ext h1
  have h2' : (k : ℕ) = (i : ℕ) + 1 := h2
  show ((fourier Sε ζ q (ex t) (hgen t)).subst (iter Sπ (i : ℕ))).subst Sπ =
    (fourier Sε ζ q (ex t) (hgen t)).subst (iter Sπ (k : ℕ))
  rw [h2']
  exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_iter hSπ0 _))
    (hasSubst_of_constantCoeff_zero hSπ0) _

variable [DecidableEq ι] [Fintype τ'] [DecidableEq τ']

/-- (P5) If the Jacobian of the marked parameters has a two-sided inverse matrix `J'` with
entries of norm `≤ 1`, the marked parameters have a two-sided inverse family which is integral,
has zero constant terms and Jacobian `J'`. -/
theorem exists_inverse_params [IsUltrametricDist K] (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1)
    (hSε0 : ∀ i, constantCoeff (Sε i) = 0) (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hq2 : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1)
    (hq : ‖((q - 1 : ℕ) : K)‖ = 1) (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0) (hU' : ∀ y z, ‖U' y z‖ ≤ 1)
    {J' : Matrix ι (Coord h d ⊕ τ') K} (hJ' : ∀ i j, ‖J' i j‖ ≤ 1)
    (hJ1 : jac (params (d := d) Sε Sπ ζ q ex hgen U') * J' = 1)
    (hJ2 : J' * jac (params (d := d) Sε Sπ ζ q ex hgen U') = 1) :
    ∃ Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K, (∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) ∧
      (∀ j, constantCoeff (Ψ j) = 0) ∧ jac Ψ = J' ∧
      (∀ i, (params Sε Sπ ζ q ex hgen U' i).subst Ψ = X i) ∧
      (∀ j, (Ψ j).subst (params Sε Sπ ζ q ex hgen U') = X j) :=
  exists_integral_inverse (norm_coeff_params_le hSε hSε0 hSπ hSπ0 hq2 hζ hq hgen1 hU')
    (constantCoeff_params hSε0 hSπ0 hgen0) hJ' hJ1 hJ2

omit [DecidableEq ι] [DecidableEq τ'] in
/-- (P6) In the coordinates given by the marked parameters the endomorphism `Sε` is diagonal:
it multiplies the variable `(s, i)` by `ζ ^ ex s` and kills the complement variables. -/
theorem conj_params_eps (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hq2 : 2 ≤ q) (hεq : iter Sε q = Sε)
    (hζ : ζ ^ (q - 1) = 1) (hεπ : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    {Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K} (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ i, (params Sε Sπ ζ q ex hgen U' i).subst Ψ = X i)
    (hΨΦ : ∀ j, (Ψ j).subst (params Sε Sπ ζ q ex hgen U') = X j) :
    conj (params Sε Sπ ζ q ex hgen U') Ψ Sε = fun i ↦
      C (Sum.elim (fun x : Coord h d ↦ ζ ^ ex x.1) (fun _ : τ' ↦ 0) i) * X i := by
  have hΦ0 := constantCoeff_params (d := d) (ζ := ζ) (q := q) (ex := ex) (U' := U') hSε0 hSπ0
    hgen0
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  funext i
  apply subst_injective hΦ0 hΨ0 hΦΨ
  show (conj (params Sε Sπ ζ q ex hgen U') Ψ Sε i).subst (params Sε Sπ ζ q ex hgen U') =
    (C (Sum.elim (fun x : Coord h d ↦ ζ ^ ex x.1) (fun _ : τ' ↦ 0) i) * X i).subst
      (params Sε Sπ ζ q ex hgen U')
  rw [← conj_spec hΦ0 hΨ0 hΨΦ Sε i, subst_C_mul hΦs, subst_X hΦs]
  cases i with
  | inl x => exact params_inl_subst hSε0 hSπ0 hq2 hεq hζ hεπ x
  | inr y =>
    rw [params_inr_subst hSε0 hq2 hεq y, Sum.elim_inr, map_zero, zero_mul]

omit [DecidableEq ι] [DecidableEq τ'] in
/-- (P7) If an endomorphism `Q0` commutes with `Sε`, then in the coordinates given by the marked
parameters `Q0` commutes with `Sε`. -/
theorem conj_params_comm (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    {Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K} (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst (params Sε Sπ ζ q ex hgen U') = X j)
    {Q0 : ι → MvPowerSeries ι K} (hQ0 : ∀ i, constantCoeff (Q0 i) = 0)
    (hQε : ∀ i, (Q0 i).subst Sε = (Sε i).subst Q0) (i : Coord h d ⊕ τ') :
    (conj (params Sε Sπ ζ q ex hgen U') Ψ Q0 i).subst
        (conj (params Sε Sπ ζ q ex hgen U') Ψ Sε) =
      (conj (params Sε Sπ ζ q ex hgen U') Ψ Sε i).subst
        (conj (params Sε Sπ ζ q ex hgen U') Ψ Q0) :=
  conj_comm (constantCoeff_params hSε0 hSπ0 hgen0) hΨ0 hΨΦ hQ0 hSε0 hQε i

omit [DecidableEq ι] [DecidableEq τ'] in
/-- (P8) In the coordinates given by the marked parameters the endomorphism `Sπ` maps the
variable `(s, i)` to the variable `(s, i + 1)`. -/
theorem conj_params_shift (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    {Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K} (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ i, (params Sε Sπ ζ q ex hgen U' i).subst Ψ = X i)
    (hΨΦ : ∀ j, (Ψ j).subst (params Sε Sπ ζ q ex hgen U') = X j) (x y : Coord h d)
    (h1 : (y.1 : ℕ) = x.1) (h2 : (y.2 : ℕ) = (x.2 : ℕ) + 1) :
    conj (params Sε Sπ ζ q ex hgen U') Ψ Sπ (Sum.inl x) = X (Sum.inl y) := by
  have hΦ0 := constantCoeff_params (d := d) (ζ := ζ) (q := q) (ex := ex) (U' := U') hSε0 hSπ0
    hgen0
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  apply subst_injective hΦ0 hΨ0 hΦΨ
  show (conj (params Sε Sπ ζ q ex hgen U') Ψ Sπ (Sum.inl x)).subst
      (params Sε Sπ ζ q ex hgen U') =
    (X (Sum.inl y) : MvPowerSeries (Coord h d ⊕ τ') K).subst (params Sε Sπ ζ q ex hgen U')
  rw [← conj_spec hΦ0 hΨ0 hΨΦ Sπ (Sum.inl x), subst_X hΦs]
  exact params_shift hSπ0 x y h1 h2

end Params

end Tate.MarkedParameters
