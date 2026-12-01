import Lib.GroupScheme.Tate.MarkedUnitCoupling
import Lib.GroupScheme.Tate.DefectWeight
import Lib.GroupScheme.Tate.ScaledDefect
import Lib.GroupScheme.Tate.MarkedExponential
import Lib.GroupScheme.Tate.UnitCouplingReduction
import Lib.GroupScheme.Tate.ScaledExponential
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.ScaledEndomorphisms
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.RescaleSubst
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The unit coupling from the defect in marked parameters (node H1.G4, final statement)

Let `P` and `G` be the coordinate series of `[π]` and `[p]` in the marked parameters, `hs` a
series with zero constant term (not assumed integral), and `Dt = p · hs - hs ∘ [p]` its defect.
From two hypotheses only,

* (h1) the defect `Dt` is integral,
* (h2) `hs ∘ ε - ζ ^ p ^ c · hs` is integral, where `ε` multiplies the coordinate `X_x` by
  `ζ ^ p ^ (row of x)` and `c = s₀ + dd` is an unoccupied row,

and from the unit (the coefficient of `Ds = cj · Dt(lam · Y)` at `Y_(s₀,0) ^ p ^ dd` has norm
one), this file proves that the series `H = cj · p · hs(lam · Eg(Z))` is integral, that its unit
monomial of least degree is `Z_(s₀,0) ^ p ^ dd`, and that the pure Frobenius powers along the
chain of previous occupied rows are unit monomials. There is no kernel algebra, no unramified
model, no cocycle: only (h1), (h2) and the unit.

## Dictionary

* `hs` is the logarithmic derivative `h_j` of the theta frame (direction `v_j`) in the marked
  parameters of the factor on which it lives.
* `hD` is the integrality of the defect `D_j = p · h_j − h_j ∘ [p]` (it comes from the
  two-variable cube unit `P(x,[p]y)/P(x,y)^p`).
* `hg` is the adjoint comparison for the finite-order endomorphism `ε`.
* `cj` is the ratio `t_j / t_*`.
* `H` is `N_j`, the scaled logarithmic derivative in Lie coordinates, `κ₀⁻¹ · t_j · h_j(tZ)`.
* The conclusion of `isLeastDegUnit_of_defect` is `IsLeastDegUnitModMax` for `A_j(Z, 0)`.

## Results

* `pow_eq_pow_iff_dvd`, `subst_eps_of_character`: a series with the character of the row `c` is
  an eigen-series of `ε` for the eigenvalue `ζ ^ p ^ c`.
* `subst_defect_eps`: the equivariance identity
  `Dt ∘ ε − ζc · Dt = p · g − g ∘ G` for `g = hs ∘ ε − ζc · hs`.
* `norm_coeff_defect_lt_one`: `Ds` is integral and every coefficient of `Ds` other than the one
  at `Y_(s₀,0) ^ p ^ dd` has norm below one.
* `subst_scaled_defect`: the relation `Ds ∘ Eg = H − p⁻¹ · H(pZ)`.
* `norm_coeff_single_lt_one`: the linear coefficients of `H` have norm below one.
* `isLeastDegUnit_of_defect`: the main theorem.
* `norm_mul_eval_defect_eq_one_iff`: the unit read on a point: `cj · Dt(ξ)` has norm one if and
  only if the coefficient of `Ds` at `Y_(s₀,0) ^ p ^ dd` has norm one.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms
  Tate.OccupiedRows Tate.CharacterValuation Tate.ScaledExponential Tate.FormalInverse

namespace Tate.MarkedDefectCoupling

/-! ### Part 1: the equivariance identity -/

/-- Two powers of a primitive `n`-th root of unity, `n ≠ 0`, are equal if and only if the
exponents are congruent modulo `n`. -/
theorem pow_eq_pow_iff_dvd {K : Type*} [Field K] {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : n ≠ 0) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ (n : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn
  rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hζ0, zpow_natCast, zpow_natCast,
    div_eq_one_iff_eq (pow_ne_zero _ hζ0)]

section Character

variable {p h : ℕ} {d : ℕ → ℕ} {K : Type*} [Field K]

/-- A series in the marked parameters all of whose monomials have the character of the row `c`
is an eigen-series of the substitution `X_x ↦ ζ ^ p ^ (row of x) · X_x` for the eigenvalue
`ζ ^ p ^ c`, where `ζ` is a primitive `(p ^ h - 1)`-th root of unity. -/
theorem subst_eps_of_character (hp : 2 ≤ p) (hh : 0 < h) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ h - 1)) {F : MvPowerSeries (Coord h d) K} {c : ℕ}
    (hF : ∀ a, coeff a F ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ c) :
    F.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) = C (ζ ^ p ^ c) * F := by
  classical
  have hpn : 1 ≤ p ^ h := Nat.one_le_pow _ _ (by omega)
  have hk0 : p ^ h - 1 ≠ 0 := by
    have h1 : p ^ 1 ≤ p ^ h := Nat.pow_le_pow_right (by omega) hh
    rw [pow_one] at h1
    omega
  have hcast : ((p ^ h - 1 : ℕ) : ℤ) = (p : ℤ) ^ h - 1 := by
    rw [Nat.cast_sub hpn, Nat.cast_pow, Nat.cast_one]
  ext a
  rw [Tate.DefectWeight.subst_C_mul_X_fam, coeff_rescale, coeff_C_mul]
  by_cases h0 : coeff a F = 0
  · rw [h0, mul_zero, mul_zero]
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ x : Coord h d, p ^ (x.1 : ℕ) * a x := ⟨_, rfl⟩
    have hprod : (a.prod fun (s : Coord h d) (m : ℕ) ↦ (ζ ^ p ^ (s.1 : ℕ)) ^ m) = ζ ^ N := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), hN, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun x _ ↦ (pow_mul _ _ _).symm
    have hNint : ((N : ℕ) : ℤ) = ∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ) := by
      rw [hN]
      push_cast
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    have hpow : ζ ^ N = ζ ^ p ^ c := by
      rw [pow_eq_pow_iff_dvd hζ hk0, hcast, hNint, Nat.cast_pow]
      exact hF a h0
    rw [hprod, hpow]

end Character

section Equivariance

variable {σ : Type*} {K : Type*} [Field K]

/-- Substitution commutes with the multiplication by a constant. -/
theorem subst_C_mul {τ : Type*} {G : σ → MvPowerSeries τ K} (hG : HasSubst G) (c : K)
    (f : MvPowerSeries σ K) : (C c * f).subst G = C c * f.subst G := by
  rw [← coe_substAlgHom hG, map_mul, coe_substAlgHom, subst_C]

variable [Finite σ]

/-- **The equivariance identity for the defect.** Let `G` be a family with zero constant terms
and `w` a family of scalars with `G x ∘ ε = w x · G x`, where `ε` is the substitution
`X_x ↦ w x · X_x`. For a series `hs`, a scalar `c` and a scalar `ζc`, the defect
`Dt = c · hs − hs ∘ G` and the series `g = hs ∘ ε − ζc · hs` satisfy
`Dt ∘ ε − ζc · Dt = c · g − g ∘ G`. -/
theorem subst_defect_eps {G : σ → MvPowerSeries σ K} (hG0 : ∀ x, constantCoeff (G x) = 0)
    {w : σ → K} (hGε : ∀ x, (G x).subst (fun y : σ ↦ C (w y) * X y) = C (w x) * G x)
    (hs : MvPowerSeries σ K) (c ζc : K) :
    (C c * hs - hs.subst G).subst (fun y : σ ↦ C (w y) * X y) -
        C ζc * (C c * hs - hs.subst G) =
      C c * (hs.subst (fun y : σ ↦ C (w y) * X y) - C ζc * hs) -
        (hs.subst (fun y : σ ↦ C (w y) * X y) - C ζc * hs).subst G := by
  have hε0 : ∀ y : σ, constantCoeff (C (w y) * (X y : MvPowerSeries σ K)) = 0 := fun y ↦ by
    rw [map_mul, constantCoeff_X, mul_zero]
  have hεs := hasSubst_of_constantCoeff_zero hε0
  have hGs := hasSubst_of_constantCoeff_zero hG0
  have hsubε : ∀ f g : MvPowerSeries σ K, (f - g).subst (fun y : σ ↦ C (w y) * X y) =
      f.subst (fun y : σ ↦ C (w y) * X y) - g.subst (fun y : σ ↦ C (w y) * X y) := fun f g ↦ by
    rw [← coe_substAlgHom hεs, map_sub]
  have hsubG : ∀ f g : MvPowerSeries σ K, (f - g).subst G = f.subst G - g.subst G :=
    fun f g ↦ by rw [← coe_substAlgHom hGs, map_sub]
  have hcomm : (hs.subst G).subst (fun y : σ ↦ C (w y) * X y) =
      (hs.subst (fun y : σ ↦ C (w y) * X y)).subst G := by
    rw [subst_comp_subst_apply hGs hεs, subst_comp_subst_apply hεs hGs]
    refine congrArg (fun F ↦ subst F hs) (funext fun x ↦ ?_)
    rw [hGε x, subst_C_mul hGs, subst_X hGs]
  rw [hsubε, hsubG, subst_C_mul hεs, subst_C_mul hGs, hcomm]
  ring

/-- **The relation between the scaled defect and the scaled logarithmic derivative.** Let `lam`
be nonzero scaling factors, `G` a family with zero constant terms, `c ≠ 0`, and `Eg` a family
with zero constant terms such that the scaled family of `G` composed with `Eg` is `Eg(c · Z)`.
For a series `hs` and a scalar `cj`, the series `Ds = cj · (c · hs − hs ∘ G)(lam · Y)` and
`H = cj · c · hs(lam · Eg(Z))` satisfy `Ds ∘ Eg = H − c⁻¹ · H(c · Z)`. -/
theorem subst_scaled_defect {lam : σ → K} (hlam : ∀ x, lam x ≠ 0)
    {G : σ → MvPowerSeries σ K} (hG0 : ∀ x, constantCoeff (G x) = 0) {c : K} (hc0 : c ≠ 0)
    {Eg : σ → MvPowerSeries σ K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEgfe : ∀ x, (Tate.RescaleSubst.scaledFam lam G x).subst Eg =
      (Eg x).subst (fun y ↦ C c * X y))
    (hs : MvPowerSeries σ K) (cj : K) :
    (C cj * rescale lam (C c * hs - hs.subst G)).subst Eg =
      C (cj * c) * (rescale lam hs).subst Eg -
        C c⁻¹ * rescale (fun _ : σ ↦ c) (C (cj * c) * (rescale lam hs).subst Eg) := by
  have hEgs := hasSubst_of_constantCoeff_zero hEg0
  have hSs := hasSubst_of_constantCoeff_zero (Tate.RescaleSubst.constantCoeff_scaledFam lam hG0)
  have hcX0 : ∀ y : σ, constantCoeff (C c * (X y : MvPowerSeries σ K)) = 0 := fun y ↦ by
    rw [map_mul, constantCoeff_X, mul_zero]
  have hcXs := hasSubst_of_constantCoeff_zero hcX0
  have hsub : ∀ f g : MvPowerSeries σ K, (f - g).subst Eg = f.subst Eg - g.subst Eg :=
    fun f g ↦ by rw [← coe_substAlgHom hEgs, map_sub]
  have h1 : ((rescale lam hs).subst (Tate.RescaleSubst.scaledFam lam G)).subst Eg =
      rescale (fun _ : σ ↦ c) ((rescale lam hs).subst Eg) := by
    rw [subst_comp_subst_apply hSs hEgs,
      show (fun x ↦ (Tate.RescaleSubst.scaledFam lam G x).subst Eg) =
        fun x ↦ (Eg x).subst (fun y ↦ C c * X y) from funext hEgfe,
      ← subst_comp_subst_apply hEgs hcXs, Tate.MarkedUnitCoupling.subst_C_mul_X]
  have h2 : C c⁻¹ * (C (cj * c) * rescale (fun _ : σ ↦ c) ((rescale lam hs).subst Eg)) =
      C cj * rescale (fun _ : σ ↦ c) ((rescale lam hs).subst Eg) := by
    rw [← mul_assoc, ← map_mul, show c⁻¹ * (cj * c) = cj by field_simp]
  rw [map_sub, Tate.MarkedUnitCoupling.rescale_C_mul,
    Tate.RescaleSubst.rescale_subst_eq hlam hG0, subst_C_mul hEgs, hsub,
    subst_C_mul hEgs, h1, Tate.MarkedUnitCoupling.rescale_C_mul, h2,
    map_mul]
  ring

end Equivariance

/-! ### Part 2: the scaled defect has at most one unit monomial -/

section Main

variable {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The scaled defect has at most one unit monomial.** Let `P` and `G` be the coordinate
series of `[π]` and `[p]` in the marked parameters, `s₀` an occupied row whose next `dd ≥ 1`
rows are unoccupied, and `hs` a series with zero constant term (not assumed integral) such that
the defect `Dt = p · hs − hs ∘ G` is integral and `hs ∘ ε − ζ ^ p ^ (s₀ + dd) · hs` is integral,
where `ε` multiplies `X_x` by `ζ ^ p ^ (row of x)` and `ζ` is a primitive `(p ^ h - 1)`-th root
of unity. Let `cj` be a scalar with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and `‖cj · p‖ < 1`. Then
`Ds = cj · Dt(lam · Y)` is integral and every coefficient of `Ds` other than the one at
`Y_(s₀,0) ^ p ^ dd` has norm below one.

Indeed `G x ∘ ε = ζ ^ p ^ (row of x) · G x` by the character of `G`, so that
`Dt ∘ ε − ζ ^ p ^ (s₀ + dd) · Dt = p · g − g ∘ G` with `g = hs ∘ ε − ζ ^ p ^ (s₀ + dd) · hs`, and
`Tate.DefectWeight.norm_coeff_scaled_defect_of_equivariance` applies. -/
theorem norm_coeff_defect_lt_one [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hpK : ‖(p : K)‖ < 1)
    -- the root of unity and the rows
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative in the marked parameters
    {hs : MvPowerSeries (Coord h d) K} (hs0 : constantCoeff hs = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hs - hs.subst G)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs)‖ ≤ 1) :
    (∀ a, ‖coeff a (C cj * rescale (lam t π0) (C (p : K) * hs - hs.subst G))‖ ≤ 1) ∧
      ∀ a, a ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff a (C cj * rescale (lam t π0) (C (p : K) * hs - hs.subst G))‖ < 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hW := norm_coeff_W_le_one hp2 hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm
  have hGW := scaled_eq_C_mul_W t π0 hc0 G
  have hε0 : ∀ x : Coord h d,
      constantCoeff (C (ζ ^ p ^ (x.1 : ℕ)) * (X x : MvPowerSeries (Coord h d) K)) = 0 :=
    fun x ↦ by rw [map_mul, constantCoeff_X, mul_zero]
  have hεs := hasSubst_of_constantCoeff_zero hε0
  have hGε : ∀ x, (G x).subst (fun y : Coord h d ↦ C (ζ ^ p ^ (y.1 : ℕ)) * X y) =
      C (ζ ^ p ^ (x.1 : ℕ)) * G x := fun x ↦
    subst_eps_of_character hp2 hh hζ fun a ha ↦ by
      have h1 := hGchar x a ha
      rwa [character_toFamily] at h1
  have hg0 : constantCoeff (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs) = 0 := by
    rw [map_sub, constantCoeff_subst_eq_zero hεs hε0 hs0, map_mul, hs0, mul_zero, sub_zero]
  exact Tate.DefectWeight.norm_coeff_scaled_defect_of_equivariance hram hπ ht hpK hζ hGconst hW
    hGW s₀ hdd hfree hD hcj hcjp hg hg0
    (subst_defect_eps hGconst (w := fun y : Coord h d ↦ ζ ^ p ^ (y.1 : ℕ)) hGε hs (p : K)
      (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)))

/-! ### Part 3: the linear coefficients of the scaled logarithmic derivative -/

/-- **The linear coefficients of the scaled logarithmic derivative are small.** Let `s₀` be an
occupied row such that the row `s₀ + dd` is unoccupied, `ζ` a primitive `(p ^ h - 1)`-th root of
unity, and `hs` a series such that `hs ∘ ε − ζ ^ p ^ (s₀ + dd) · hs` is integral. Let `Eg` be a
family with `Eg x ≡ X x` modulo degree 2 and `‖cj · p‖ < 1`. Then the linear coefficients of
`H = cj · p · hs(lam · Eg(Z))` have norm below one.

Indeed the linear coefficient of `hs ∘ ε − ζ ^ p ^ (s₀ + dd) · hs` at `X_y` is
`(ζ ^ p ^ (row of y) − ζ ^ p ^ (s₀ + dd))` times that of `hs`, and the two roots of unity are
distinct (the row of `y` is occupied, the row `s₀ + dd` is not), so that their difference is a
unit: the linear coefficients of `hs` are integral. -/
theorem norm_coeff_single_lt_one [hp : Fact p.Prime] (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hpK : ‖(p : K)‖ < 1)
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcjp : ‖cj * (p : K)‖ < 1)
    {hs : MvPowerSeries (Coord h d) K}
    (hg : ∀ a, ‖coeff a (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs)‖ ≤ 1) (y : Coord h d) :
    ‖coeff (Finsupp.single y 1)
      (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ < 1 := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have hh : 0 < h := Fin.pos s₀.1
  have hpn : 1 ≤ p ^ h := Nat.one_le_pow _ _ (by omega)
  have hk0 : p ^ h - 1 ≠ 0 := by
    have h1 : p ^ 1 ≤ p ^ h := Nat.pow_le_pow_right (by omega) hh
    rw [pow_one] at h1
    omega
  have hcast : ((p ^ h - 1 : ℕ) : ℤ) = (p : ℤ) ^ h - 1 := by
    rw [Nat.cast_sub hpn, Nat.cast_pow, Nat.cast_one]
  -- the two roots of unity are distinct
  have hne : ζ ^ p ^ (y.1 : ℕ) ≠ ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h) := by
    intro heq
    rw [pow_eq_pow_iff_dvd hζ hk0, hcast, Nat.cast_pow, Nat.cast_pow] at heq
    have hrow := eq_of_dvd_pow_sub_pow hp2 y.1.isLt (Nat.mod_lt _ hh) heq
    have hd0 := hfree dd hdd le_rfl
    rw [← hrow] at hd0
    have hy := y.2.isLt
    omega
  have hu : ‖ζ ^ p ^ (y.1 : ℕ) - ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)‖ = 1 :=
    Tate.DefectWeight.norm_pow_sub_pow_eq_one hζ
      (Tate.MarkedCharacterValuation.norm_natCast_pow_sub_one (by omega) hh hpK) hne
  -- the linear coefficient of `hs` is integral
  have hlin : ‖coeff (Finsupp.single y 1) hs‖ ≤ 1 := by
    have h1 := hg (Finsupp.single y 1)
    rw [map_sub, Tate.DefectWeight.subst_C_mul_X_fam, coeff_rescale, coeff_C_mul,
      Finsupp.prod_single_index (h := fun (s : Coord h d) (m : ℕ) ↦ (ζ ^ p ^ (s.1 : ℕ)) ^ m)
        (pow_zero _), pow_one, ← sub_mul, norm_mul, hu, one_mul] at h1
    exact h1
  have hl1 : ‖lam t π0 y‖ ≤ 1 := (norm_lam_lt_one hp2 hram hπ ht y).le
  have hcoeff : coeff (Finsupp.single y 1)
      (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg) =
      cj * (p : K) * (lam t π0 y * coeff (Finsupp.single y 1) hs) := by
    rw [coeff_C_mul, Tate.MarkedCharacterValuation.coeff_single_subst hEg0]
    simp only [jac_apply, hEg1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [coeff_rescale, Finsupp.prod_single_index (h := fun (s : Coord h d) (m : ℕ) ↦
      lam t π0 s ^ m) (pow_zero _), pow_one]
  rw [hcoeff, norm_mul, norm_mul (lam t π0 y)]
  calc ‖cj * (p : K)‖ * (‖lam t π0 y‖ * ‖coeff (Finsupp.single y 1) hs‖)
      ≤ ‖cj * (p : K)‖ * (1 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul hl1 hlin (norm_nonneg _) zero_le_one) (norm_nonneg _)
    _ < 1 := by rw [mul_one, mul_one]; exact hcjp

/-! ### Part 4: the unit coupling from the defect -/

/-- **The unit coupling from the defect, in marked parameters** (node H1.G4). Let `P` and `G` be
the coordinate series of `[π]` and `[p]` in the marked parameters, with the leading coefficients
of `[π]` units, and `Eg` an exponential of the scaled family of `G`: `Eg x ≡ X x` modulo degree 2
and `[p] ∘ Eg = Eg ∘ (p ·)` in the scaled coordinates. Let `s₀` be an occupied row whose next
`dd ≥ 1` rows are unoccupied, `ζ` a primitive `(p ^ h - 1)`-th root of unity, `cj` a scalar with
`‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and `‖cj · p‖ < 1`, and `hs` a series with zero constant term
(the logarithmic derivative; not assumed integral) such that

* (h1) the defect `Dt = p · hs − hs ∘ G` is integral;
* (h2) `hs ∘ ε − ζ ^ p ^ (s₀ + dd) · hs` is integral, `ε` multiplying `X_x` by
  `ζ ^ p ^ (row of x)`;
* (the unit) the coefficient of `Ds = cj · Dt(lam · Y)` at `Y_(s₀,0) ^ p ^ dd` has norm one.

Then the series `H = cj · p · hs(lam · Eg(Z))` satisfies:

* `H` is integral;
* the coefficient of `H` at `Z_(s₀,0) ^ p ^ dd` has norm `1`;
* every other coefficient of `H` at an exponent of degree `≤ p ^ dd` has norm `< 1`;
* for every `k`, the coefficient of `H` at the pure power
  `Z_(prev^k s₀,0) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(k-1) s₀))` has norm `1`.

No kernel algebra, no unramified model, no cocycle: only (h1), (h2) and the unit. -/
theorem isLeastDegUnit_of_defect [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1)
    (hpK : ‖(p : K)‖ < 1)
    -- the exponential of the formal group in the scaled coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 G x).subst Eg = (Eg x).subst (fun y ↦ C (p : K) * X y))
    -- the root of unity and the rows
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative in the marked parameters
    {hs : MvPowerSeries (Coord h d) K} (hs0 : constantCoeff hs = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hs - hs.subst G)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs)‖ ≤ 1)
    -- the unit
    (hunit : ‖coeff (Finsupp.single (top s₀) (p ^ dd))
      (C cj * rescale (lam t π0) (C (p : K) * hs - hs.subst G))‖ = 1) :
    (∀ a, ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (top s₀) (p ^ dd))
        (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ = 1 ∧
      (∀ β : Coord h d →₀ ℕ, β.degree ≤ (Finsupp.single (top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ < 1) ∧
      ∀ k : ℕ, ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s₀))
        (p ^ (dd + ∑ j ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[j] s₀))))
        (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hl0 : ∀ x : Coord h d, lam t π0 x ≠ 0 := lam_ne_zero hp2 hπ ht
  have hDslt := (norm_coeff_defect_lt_one hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hpK hζ hdd hfree hcj hcjp hs0 hD hg).2
  have hHlin := norm_coeff_single_lt_one hram hπ ht hpK hEg0 hEg1 hζ hdd hfree hcjp hg
  have hrel := subst_scaled_defect hl0 hGconst hc0 hEg0 (fun x ↦ hEgfe x) hs cj
  have hH0 : constantCoeff (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg) = 0 := by
    have hr0 : constantCoeff (rescale (lam t π0) hs) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        hs0, mul_zero]
    rw [map_mul, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hEg0) hEg0 hr0,
      mul_zero]
  obtain ⟨L, E, hL0, hL1, -, hfe, -, hE, hE0, hE1, -, hEL, -, -, -, hchain⟩ :=
    Tate.MarkedExponential.exists_marked_exponential hh hram hπ ht hc0 hc hPint hPconst hPchar
      hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK
  have hW0 := constantCoeff_W t π0 (p : K) hGconst
  have hGW := scaled_eq_C_mul_W t π0 hc0 G
  have hcn : ∀ n : ℕ, 2 ≤ n → (p : K) ^ n ≠ (p : K) := fun n hn h1 ↦ by
    have h2 := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hc0) hpK (n := n) (by omega)
    rw [← norm_pow, h1] at h2
    exact lt_irrefl _ h2
  -- the exponential of the consumer is the integral exponential
  have hEgE : Eg = E :=
    Tate.MarkedUnitCoupling.exponential_unique hcn hW0 hL0 hL1 hfe hEL hEg0 hEg1 fun x ↦ by
      rw [← hGW x]
      exact hEgfe x
  subst hEgE
  have hleast := Tate.UnitCouplingReduction.isLeastDegUnit hpK hdd hE hE0 hE1 hunit hDslt hH0
    hHlin hrel
  refine ⟨Tate.UnitCouplingReduction.norm_coeff_le_one hpK hE hE0 hunit hDslt hH0 hHlin hrel,
    hleast.1, hleast.2, fun k ↦ ?_⟩
  have hk := Tate.UnitCouplingReduction.norm_coeff_chain hpK hdd hE hE0 hunit hDslt hrel
    (hchain s₀ k)
  rwa [Finsupp.smul_single, smul_eq_mul, ← pow_add] at hk

/-- **The unit, read on a point.** In the setting of `norm_coeff_defect_lt_one`, with `K`
complete, let `ξ` be a point with `‖ξ x‖ ≤ ‖lam x‖` for every coordinate and
`‖ξ (s₀,0)‖ = ‖lam (s₀,0)‖`. Then the value `cj · Dt(ξ)` of the defect `Dt = p · hs − hs ∘ G`
has norm one if and only if the coefficient of `Ds = cj · Dt(lam · Y)` at `Y_(s₀,0) ^ p ^ dd`
has norm one. -/
theorem norm_mul_eval_defect_eq_one_iff [CompleteSpace K] [hp : Fact p.Prime] (hh : 0 < h)
    (hram : 0 < ram) {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hpK : ‖(p : K)‖ < 1)
    -- the root of unity and the rows
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative in the marked parameters
    {hs : MvPowerSeries (Coord h d) K} (hs0 : constantCoeff hs = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hs - hs.subst G)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs)‖ ≤ 1)
    -- the point
    {ξ : Coord h d → K} (hξ : ∀ x, ‖ξ x‖ ≤ ‖lam t π0 x‖)
    (hξ₀ : ‖ξ (top s₀)‖ = ‖lam t π0 (top s₀)‖) :
    ‖cj * Tate.Evaluation.eval ξ (C (p : K) * hs - hs.subst G)‖ = 1 ↔
      ‖coeff (Finsupp.single (top s₀) (p ^ dd))
        (C cj * rescale (lam t π0) (C (p : K) * hs - hs.subst G))‖ = 1 := by
  have hDslt := (norm_coeff_defect_lt_one hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hpK hζ hdd hfree hcj hcjp hs0 hD hg).2
  refine Tate.ScaledDefect.norm_mul_eval_eq_one_iff (norm_lam_lt_one hp.out.two_le hram hπ ht)
    hξ hD cj ?_ hDslt
  rw [Finsupp.prod_single_index (h := fun x n ↦ ξ x ^ n) (pow_zero _),
    Finsupp.prod_single_index (h := fun x n ↦ lam t π0 x ^ n) (pow_zero _), norm_pow, norm_pow,
    hξ₀]

end Main

end Tate.MarkedDefectCoupling
