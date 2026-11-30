import Lib.GroupScheme.Cubical.IntegralFrame
import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import Lib.GroupScheme.Tate.PoincareDefect
import Mathlib

/-!
# The pairing of two points from the adjoint unit of multiplication by `p`

Let `P(x, y)` be the Poincaré series of a frame `θ` in the formal parameters `Xe`
(`P(Xe(z), Xe(z')) · θ(z) θ(z') = θ(z + z')`, symmetric, constant term `1`), let `Sp` be the series
of multiplication by `p` in the formal parameters and `Vu` the two-variable unit:
`Vu · P ^ p = P(x, [p] y)`. The *adjoint unit* of multiplication by `p` is a series `Wu` with
`Wu · P(x, [p] y) = P([p] x, y)`.

Since `P` is symmetric, `P([p] x, y)` is `P(x, [p] y)` with the two groups of variables exchanged,
and so `Wu · Vu = Vu(y, x)`. At a point `(a, b)` of the open unit polydisc this reads
`Wu(a, b) · Vu(a, b) = Vu(b, a)`, and `Vu(a, b) ≠ 0`. Hence `Wu(a, b) ≠ 1` implies
`Vu(a, b) ≠ Vu(b, a)`: this is the hypothesis `hN` of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`.

## Main definitions and results

* `Tate.PairingOfAdjoint.mul_eq_swap`: `Wu * Vu = rename Sum.swap Vu`.
* `Tate.PairingOfAdjoint.eval_ne_swap_of_adjoint`: `Wu(a, b) ≠ 1` implies `Vu(a, b) ≠ Vu(b, a)`.
* `Tate.PairingOfAdjoint.hN_of_adjoint`: the same for a pair `(P, Vu)` with
  `Tate.LogDerivativeUnitOfCube.IsPoincare`.
* `Tate.PairingOfAdjoint.Theta`: the series `θ(c z + d z')` in the Lie variables.
* `Tate.PairingOfAdjoint.adjoint_of_lie`: the relation `Wu · P(x, [p] y) = P([p] x, y)` from its
  form in the Lie variables,
  `Wu(Xe(z), Xe(z')) · θ(z + p z') θ(p z) θ(z') = θ(p z + z') θ(z) θ(p z')`.
* `Tate.PairingOfAdjoint.evalHom`: evaluation at a point, as a ring homomorphism on the series
  with coefficients in a subring of the unit ball.
-/

open MvPowerSeries

open Tate.Evaluation Tate.PartialEvaluation Tate.FormalInverse

namespace Tate.PairingOfAdjoint

variable {K : Type*} [NormedField K]

/-! ### The adjoint unit and the exchange of the variables -/

/-- **The adjoint unit exchanges the variables of the two-variable unit.** If `P` is symmetric
with constant term `1`, `Vu · P ^ p = P(x, [p] y)` and `Wu · P(x, [p] y) = P([p] x, y)`, then
`Wu · Vu = Vu(y, x)`. -/
theorem mul_eq_swap {ι : Type*} [Fintype ι] {p : ℕ} {Sp : ι → MvPowerSeries ι K}
    {P Vu Wu : MvPowerSeries (ι ⊕ ι) K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hPsym : rename Sum.swap P = P) (hP0 : constantCoeff P = 1)
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)))
    (hW : Wu * P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) =
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ X (Sum.inr τ))) :
    Wu * Vu = rename Sum.swap Vu := by
  have hsym : swap P = P := by rw [swap_eq_rename, hPsym]
  have h1 := PoincareDefect.swap_unit_mul hsym hSp0 hVP
  have hne : P ^ p ≠ 0 := fun h ↦ by
    have h2 := congrArg constantCoeff h
    rw [map_pow, hP0, one_pow, map_zero] at h2
    exact one_ne_zero h2
  refine mul_right_cancel₀ hne ?_
  rw [mul_assoc, hVP, hW, ← swap_eq_rename, h1]

/-- **The pairing from the adjoint unit.** If the value of the adjoint unit `Wu` at the point
`(a, b)` is not `1`, then the two-variable unit `Vu` takes different values at `(a, b)` and at
`(b, a)`. -/
theorem eval_ne_swap_of_adjoint [IsUltrametricDist K] [CompleteSpace K] {ι : Type*} [Fintype ι]
    {p : ℕ} {Sp : ι → MvPowerSeries ι K} {P Vu Wu : MvPowerSeries (ι ⊕ ι) K}
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hPsym : rename Sum.swap P = P) (hP0 : constantCoeff P = 1)
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)))
    (hW : Wu * P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) =
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ X (Sum.inr τ)))
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1) (hWu : ∀ e, ‖coeff e Wu‖ ≤ 1) {a b : ι → K}
    (ha : ∀ z, ‖a z‖ < 1) (hb : ∀ z, ‖b z‖ < 1) (hne : eval (Sum.elim a b) Wu ≠ 1) :
    eval (Sum.elim a b) Vu ≠ eval (Sum.elim b a) Vu := by
  have hpt : ∀ z, ‖Sum.elim a b z‖ < 1 := by
    rintro (z | z)
    exacts [ha z, hb z]
  -- the constant term of `Vu` is `1`
  have hV0 : constantCoeff Vu = 1 := by
    have h := congrArg constantCoeff hVP
    rw [map_mul, map_pow, hP0, one_pow, mul_one,
      Cubical.constantCoeff_subst_of_zero, hP0] at h
    · exact h
    · rintro (τ | τ)
      · exact constantCoeff_X _
      · exact (constantCoeff_rename _ _).trans (hSp0 τ)
  -- so the value of `Vu` is not zero
  have hVne : eval (Sum.elim a b) Vu ≠ 0 := by
    obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hpt
    have h := norm_eval_sub_constantCoeff_le hVu hpt hr0 fun e he ↦
      (norm_term_le hVu hr e).trans
        (pow_le_of_le_one hr0 hr1.le ((Finsupp.degree_eq_zero_iff e).not.mpr he))
    intro h0
    rw [h0, hV0, zero_sub, norm_neg, norm_one] at h
    exact absurd (h.trans_lt hr1) (lt_irrefl 1)
  have hmul := congrArg (eval (Sum.elim a b)) (mul_eq_swap hSp0 hPsym hP0 hVP hW)
  rw [eval_mul hWu hVu hpt, ← swap_eq_rename, eval_swap] at hmul
  intro heq
  rw [← heq] at hmul
  exact hne (mul_right_cancel₀ hVne (hmul.trans (one_mul _).symm))

/-- **The pairing `hN` from the adjoint unit**, in the form consumed by
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`: for a Poincaré
series `P` of the frame with two-variable unit `Vu`, and an integral adjoint unit `Wu` whose value
at the point `(a, b)` is not `1`, the unit `Vu` takes different values at `(a, b)` and `(b, a)`. -/
theorem hN_of_adjoint [IsUltrametricDist K] [CompleteSpace K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ℕ} {θ : MvPowerSeries ι K} {Xe Sp : ι → MvPowerSeries ι K}
    {P Vu Wu : MvPowerSeries (ι ⊕ ι) K}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0) (hWu : ∀ e, ‖coeff e Wu‖ ≤ 1)
    (hW : Wu * P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) =
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ X (Sum.inr τ)))
    {a b : ι → K} (ha : ∀ z, ‖a z‖ < 1) (hb : ∀ z, ‖b z‖ < 1)
    (hne : eval (Sum.elim a b) Wu ≠ 1) :
    eval (Sum.elim a b) Vu ≠ eval (Sum.elim b a) Vu := by
  obtain ⟨-, hPsym, hP0, hVP, hVu⟩ := hIs
  exact eval_ne_swap_of_adjoint hSp0 hPsym (PoincareDefect.constantCoeff_of_axis hP0) hVP hW hVu
    hWu ha hb hne

/-! ### The adjoint relation from its form in the Lie variables -/

/-- The series `θ(c z + d z')` in two groups of Lie variables. -/
noncomputable def Theta {ι : Type*} (θ : MvPowerSeries ι K) (c d : K) :
    MvPowerSeries (ι ⊕ ι) K :=
  θ.subst (fun τ ↦ (c • X (Sum.inl τ) + d • X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K))

/-- The definition of `Theta`: the series `θ(c z + d z')`. -/
theorem Theta_def {ι : Type*} (θ : MvPowerSeries ι K) (c d : K) :
    Theta θ c d =
      θ.subst (fun τ ↦ (c • X (Sum.inl τ) + d • X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)) :=
  rfl

/-- The family `(c z, d z')` has no constant terms. -/
private theorem constantCoeff_lin {ι : Type*} (c d : K) (τ : ι) :
    constantCoeff (c • X (Sum.inl τ) + d • X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K) = 0 := by
  rw [map_add, constantCoeff_smul, constantCoeff_smul, constantCoeff_X, constantCoeff_X,
    smul_zero, smul_zero, add_zero]

/-- If `θ` has constant term `1`, so has `θ(c z + d z')`. -/
theorem constantCoeff_Theta {ι : Type*} [Finite ι] {θ : MvPowerSeries ι K}
    (hθ : constantCoeff θ = 1) (c d : K) : constantCoeff (Theta θ c d) = 1 := by
  rw [Theta, Cubical.constantCoeff_subst_of_zero (constantCoeff_lin c d), hθ]

/-- If `θ` has constant term `1`, the series `θ(c z + d z')` is not zero. -/
theorem Theta_ne_zero {ι : Type*} [Finite ι] {θ : MvPowerSeries ι K}
    (hθ : constantCoeff θ = 1) (c d : K) : Theta θ c d ≠ 0 := fun h ↦ by
  have h1 := constantCoeff_Theta hθ c d
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The relation of the Poincaré series in the Lie variables, with the two groups of variables
rescaled by `c` and `d`:
`P(Xe(c z), Xe(d z')) · θ(c z) θ(d z') = θ(c z + d z')`. -/
theorem poincare_rescale {ι : Type*} [Finite ι] {θ : MvPowerSeries ι K}
    {Xe : ι → MvPowerSeries ι K} {P : MvPowerSeries (ι ⊕ ι) K}
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hP : P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) *
        (rename Sum.inl θ * rename Sum.inr θ) =
      θ.subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)))
    (c d : K) :
    P.subst (Sum.elim
        (fun τ ↦ (Xe τ).subst fun s ↦ (c • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
        fun τ ↦ (Xe τ).subst fun s ↦ (d • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K)) *
        (Theta θ c 0 * Theta θ 0 d) = Theta θ c d := by
  let Z : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) K :=
    Sum.elim (fun s ↦ c • X (Sum.inl s)) fun s ↦ d • X (Sum.inr s)
  have hZ : HasSubst Z := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (s | s)
    · change constantCoeff (c • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K) = 0
      rw [constantCoeff_smul, constantCoeff_X, smul_zero]
    · change constantCoeff (d • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K) = 0
      rw [constantCoeff_smul, constantCoeff_X, smul_zero]
  have hXX : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      fun τ ↦ rename Sum.inr (Xe τ) : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) K) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
  have hadd : HasSubst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)) :=
    hasSubst_of_constantCoeff_zero fun τ ↦ by
      rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
  have h := congrArg (subst Z) hP
  rw [subst_mul hZ, subst_mul hZ, subst_comp_subst_apply hXX hZ,
    subst_comp_subst_apply hadd hZ, Cubical.subst_rename Sum.inl hZ θ,
    Cubical.subst_rename Sum.inr hZ θ] at h
  have e1 : (fun s ↦ subst Z (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      (fun τ ↦ rename Sum.inr (Xe τ)) s)) =
      Sum.elim (fun τ ↦ (Xe τ).subst fun s ↦ (c • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
        fun τ ↦ (Xe τ).subst fun s ↦ (d • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K) := by
    funext s
    rcases s with s | s
    · exact Cubical.subst_rename Sum.inl hZ (Xe s)
    · exact Cubical.subst_rename Sum.inr hZ (Xe s)
  have e2 : (fun τ ↦ subst Z (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)) =
      fun τ ↦ (c • X (Sum.inl τ) + d • X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K) := by
    funext τ
    rw [subst_add hZ, subst_X hZ, subst_X hZ]
    rfl
  have e3 : Theta θ c 0 = θ.subst (Z ∘ Sum.inl) := by
    rw [Theta]
    congr 1
    funext τ
    rw [zero_smul, add_zero]
    rfl
  have e4 : Theta θ 0 d = θ.subst (Z ∘ Sum.inr) := by
    rw [Theta]
    congr 1
    funext τ
    rw [zero_smul, zero_add]
    rfl
  rw [e1, e2] at h
  rw [e3, e4]
  exact h

/-- **The adjoint relation from its form in the Lie variables.** Let `Xe` be an invertible family
of formal parameters with `Sp(Xe(z)) = Xe(p z)`, and `P` a series with
`P(Xe(z), Xe(z')) · θ(z) θ(z') = θ(z + z')`. If
`Wu(Xe(z), Xe(z')) · θ(z + p z') θ(p z) θ(z') = θ(p z + z') θ(z) θ(p z')`, then
`Wu · P(x, [p] y) = P([p] x, y)`. -/
theorem adjoint_of_lie {ι : Type*} [Finite ι] {p : ℕ} {θ : MvPowerSeries ι K}
    {Xe Sp : ι → MvPowerSeries ι K} {P Wu : MvPowerSeries (ι ⊕ ι) K}
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι K, (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = X τ) ∧ ∀ τ, (y τ).subst Xe = X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    (hP : P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) *
        (rename Sum.inl θ * rename Sum.inr θ) =
      θ.subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)))
    (hWL : Wu.subst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) *
        (Theta θ 1 p * Theta θ p 0 * Theta θ 0 1) =
      Theta θ p 1 * Theta θ 1 0 * Theta θ 0 p) :
    Wu * P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) =
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ X (Sum.inr τ)) := by
  obtain ⟨y, hy0, hXy, -⟩ := hinv
  have hXe : HasSubst Xe := hasSubst_of_constantCoeff_zero hXe0
  have hy : HasSubst y := hasSubst_of_constantCoeff_zero hy0
  have hXX0 : ∀ z, constantCoeff (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      (fun τ ↦ rename Sum.inr (Xe τ)) z : MvPowerSeries (ι ⊕ ι) K) = 0 := by
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
  have hYY0 : ∀ z, constantCoeff (Sum.elim (fun τ ↦ rename Sum.inl (y τ))
      (fun τ ↦ rename Sum.inr (y τ)) z : MvPowerSeries (ι ⊕ ι) K) = 0 := by
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hy0 τ)
    · exact (constantCoeff_rename _ _).trans (hy0 τ)
  have hXX := hasSubst_of_constantCoeff_zero hXX0
  have hYY := hasSubst_of_constantCoeff_zero hYY0
  -- substitution by `(Xe(z), Xe(z'))` is injective
  have hinj := subst_injective hXX0 hYY0 (by
    rintro (τ | τ)
    · change (rename Sum.inl (Xe τ)).subst _ = _
      rw [Cubical.subst_rename Sum.inl hYY (Xe τ)]
      change (Xe τ).subst (fun s ↦ rename Sum.inl (y s)) = _
      rw [← Cubical.rename_subst Sum.inl hy (Xe τ), hXy, rename_X]
    · change (rename Sum.inr (Xe τ)).subst _ = _
      rw [Cubical.subst_rename Sum.inr hYY (Xe τ)]
      change (Xe τ).subst (fun s ↦ rename Sum.inr (y s)) = _
      rw [← Cubical.rename_subst Sum.inr hy (Xe τ), hXy, rename_X])
  -- the two sides of the multiplication by `p`, in the Lie variables
  have hpX : HasSubst (fun s : ι ↦ ((p : K) • X s : MvPowerSeries ι K)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by
      rw [constantCoeff_smul, constantCoeff_X, smul_zero]
  have hSpX : ∀ τ, (Xe τ).subst (fun s ↦ ((p : K) • X s : MvPowerSeries ι K)) =
      (Sp τ).subst Xe := fun τ ↦ by
    rw [hXp τ, rescale_eq_subst]
    rfl
  have hSpl : ∀ τ, (rename (Sum.inl : ι → ι ⊕ ι) (Sp τ)).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      (Xe τ).subst fun s ↦ ((p : K) • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K) := fun τ ↦ by
    rw [Cubical.subst_rename Sum.inl hXX (Sp τ)]
    change (Sp τ).subst (fun s ↦ rename Sum.inl (Xe s)) = _
    rw [← Cubical.rename_subst Sum.inl hXe (Sp τ), ← hSpX,
      Cubical.rename_subst Sum.inl hpX (Xe τ)]
    congr 1
    funext s
    rw [map_smul, rename_X]
  have hSpr : ∀ τ, (rename (Sum.inr : ι → ι ⊕ ι) (Sp τ)).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      (Xe τ).subst fun s ↦ ((p : K) • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K) := fun τ ↦ by
    rw [Cubical.subst_rename Sum.inr hXX (Sp τ)]
    change (Sp τ).subst (fun s ↦ rename Sum.inr (Xe s)) = _
    rw [← Cubical.rename_subst Sum.inr hXe (Sp τ), ← hSpX,
      Cubical.rename_subst Sum.inr hpX (Xe τ)]
    congr 1
    funext s
    rw [map_smul, rename_X]
  have hXl : ∀ τ, rename (Sum.inl : ι → ι ⊕ ι) (Xe τ) =
      (Xe τ).subst fun s ↦ ((1 : K) • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K) := fun τ ↦ by
    rw [rename_eq_subst]
    congr 1
    funext s
    rw [one_smul]
    rfl
  have hXr : ∀ τ, rename (Sum.inr : ι → ι ⊕ ι) (Xe τ) =
      (Xe τ).subst fun s ↦ ((1 : K) • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K) := fun τ ↦ by
    rw [rename_eq_subst]
    congr 1
    funext s
    rw [one_smul]
    rfl
  have hR : HasSubst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ) :
      ι ⊕ ι → MvPowerSeries (ι ⊕ ι) K) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact constantCoeff_X _
    · exact (constantCoeff_rename _ _).trans (hSp0 τ)
  have hL : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ X (Sum.inr τ) :
      ι ⊕ ι → MvPowerSeries (ι ⊕ ι) K) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hSp0 τ)
    · exact constantCoeff_X _
  have hPr : (P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ))
      fun τ ↦ rename Sum.inr (Sp τ))).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      P.subst (Sum.elim
        (fun τ ↦ (Xe τ).subst fun s ↦ ((1 : K) • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
        fun τ ↦ (Xe τ).subst fun s ↦ ((p : K) • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K)) := by
    rw [subst_comp_subst_apply hR hXX]
    congr 1
    funext z
    rcases z with τ | τ
    · exact (subst_X hXX _).trans (hXl τ)
    · exact hSpr τ
  have hPl : (P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ))
      fun τ ↦ X (Sum.inr τ))).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      P.subst (Sum.elim
        (fun τ ↦ (Xe τ).subst fun s ↦ ((p : K) • X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
        fun τ ↦ (Xe τ).subst fun s ↦ ((1 : K) • X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K)) := by
    rw [subst_comp_subst_apply hL hXX]
    congr 1
    funext z
    rcases z with τ | τ
    · exact hSpl τ
    · exact (subst_X hXX _).trans (hXr τ)
  have hA := poincare_rescale hXe0 hP 1 (p : K)
  have hB := poincare_rescale hXe0 hP (p : K) 1
  rw [← hPr] at hA
  rw [← hPl] at hB
  refine hinj ?_
  change (Wu * _).subst _ = _
  rw [subst_mul hXX]
  have hne : Theta θ 1 0 * Theta θ 0 p * (Theta θ p 0 * Theta θ 0 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Theta_ne_zero hθ _ _) (Theta_ne_zero hθ _ _))
      (mul_ne_zero (Theta_ne_zero hθ _ _) (Theta_ne_zero hθ _ _))
  refine mul_right_cancel₀ hne ?_
  calc _ = Wu.subst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
          fun τ ↦ rename Sum.inr (Xe τ)) * (Theta θ 1 p * Theta θ p 0 * Theta θ 0 1) := by
        rw [← hA]
        ring
    _ = Theta θ p 1 * Theta θ 1 0 * Theta θ 0 p := hWL
    _ = _ := by
        rw [← hB]
        ring

/-! ### Evaluation as a ring homomorphism -/

/-- A series with coefficients in a subring of the unit ball is integral. -/
private theorem norm_coeff_map_le {σ : Type*} (R : Subring K) (hR : ∀ a ∈ R, ‖a‖ ≤ 1)
    (f : MvPowerSeries σ R) (e : σ →₀ ℕ) : ‖coeff e (map R.subtype f)‖ ≤ 1 := by
  rw [coeff_map]
  exact hR _ (coeff e f).2

section EvalHom

variable [IsUltrametricDist K] [CompleteSpace K] {σ : Type*} [Finite σ]

/-- Evaluation at a point `ξ` of the open unit polydisc, as a ring homomorphism from the series
with coefficients in a subring `R` of the unit ball of `K` to `K`. -/
noncomputable def evalHom (R : Subring K) (hR : ∀ a ∈ R, ‖a‖ ≤ 1) (ξ : σ → K)
    (hξ : ∀ x, ‖ξ x‖ < 1) : MvPowerSeries σ R →+* K where
  toFun f := eval ξ (map R.subtype f)
  map_one' := by rw [map_one, eval_one]
  map_mul' f g := by
    rw [map_mul, eval_mul (norm_coeff_map_le R hR f) (norm_coeff_map_le R hR g) hξ]
  map_zero' := by rw [map_zero, eval_zero]
  map_add' f g := by
    rw [map_add, eval_add (norm_coeff_map_le R hR f) (norm_coeff_map_le R hR g) hξ]

/-- The homomorphism `evalHom` sends `f` to the value at `ξ` of `f`, regarded as a series over
`K`. -/
@[simp]
theorem evalHom_apply (R : Subring K) (hR : ∀ a ∈ R, ‖a‖ ≤ 1) (ξ : σ → K)
    (hξ : ∀ x, ‖ξ x‖ < 1) (f : MvPowerSeries σ R) :
    evalHom R hR ξ hξ f = eval ξ (map R.subtype f) :=
  rfl

/-- The homomorphism `evalHom` sends a constant to itself. -/
@[simp]
theorem evalHom_C (R : Subring K) (hR : ∀ a ∈ R, ‖a‖ ≤ 1) (ξ : σ → K)
    (hξ : ∀ x, ‖ξ x‖ < 1) (c : R) : evalHom R hR ξ hξ (C c) = (c : K) := by
  rw [evalHom_apply, map_C, eval_C]
  rfl

/-- The homomorphism `evalHom` sends the variable `x` to the coordinate `ξ x`. -/
@[simp]
theorem evalHom_X (R : Subring K) (hR : ∀ a ∈ R, ‖a‖ ≤ 1) (ξ : σ → K)
    (hξ : ∀ x, ‖ξ x‖ < 1) (x : σ) : evalHom R hR ξ hξ (X x) = ξ x := by
  rw [evalHom_apply, map_X, eval_X]

end EvalHom

end Tate.PairingOfAdjoint
