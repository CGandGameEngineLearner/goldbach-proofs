import Lib.GroupScheme.Tate.MarkedDefectCoupling
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.MarkedExponential
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.DiagonalCommutant
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.OccupiedRows
import Mathlib

/-!
# The unit coupling on a diagonalising chart (node H1.G4)

This file proves the unit coupling (9) of `h1-full-proof-audit.md` §5 on any formal chart with
diagonalising coordinates: from the logarithmic derivative `hy` of the frame with

* (h1) `p · hy − hy ∘ [p]` integral,
* (h2) `hy ∘ ε − ζ ^ (p ^ c) · hy` integral, and
* the unit `‖c_j · (p · hy − hy ∘ [p])(ξ)‖ = 1` at the kernel point `ξ`.

The chart has the finite set of coordinates `ι`, three commuting families `Sε`, `Sπ`, `Sp` (the
limit endomorphism, the multiplication by the uniformiser and the multiplication by `p`), and
integral coordinates `Φ` with an integral inverse `Ψ` in which `Sε` is diagonal and `Sπ` shifts
the rows, exactly as in `Tate.MarkedCharacterValuation.norm_jac_character_mul_dual_of_chart`. The
series `hy` is transported to the slice of the marked parameters, `hs = (hy ∘ Ψ)|slice`, where
the hypotheses (h1), (h2) and the unit become those of
`Tate.MarkedDefectCoupling.isLeastDegUnit_of_defect`.

## Results

* `subst_sub`, `subst_C_mul_sub`: substitution is compatible with differences and constants.
* `subst_restr_conj`: the transport of a composition `f ∘ S` to the slice.
* `restr_diag`, `subst_slice_diag_inr`: the diagonal family on the slice.
* `isLeastDegUnit_of_chart`: the main theorem.
-/

open MvPowerSeries

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation

namespace Tate.MarkedDefectChart

/-! ### Substitution and the slice -/

section Algebra

variable {R : Type*} [CommRing R]

/-- The composition of a difference with a family is the difference of the compositions. -/
theorem subst_sub {σ τ : Type*} {F : σ → MvPowerSeries τ R} (hF : HasSubst F)
    (f g : MvPowerSeries σ R) : (f - g).subst F = f.subst F - g.subst F := by
  rw [← coe_substAlgHom hF, map_sub]

/-- The composition of `c · f − g` with a family is `c · (f ∘ F) − g ∘ F`. -/
theorem subst_C_mul_sub {σ τ : Type*} {F : σ → MvPowerSeries τ R} (hF : HasSubst F) (c : R)
    (f g : MvPowerSeries σ R) : (C c * f - g).subst F = C c * f.subst F - g.subst F := by
  rw [← coe_substAlgHom hF, map_sub, map_mul, coe_substAlgHom, subst_C]

/-- The composition of `f − c · g` with a family is `f ∘ F − c · (g ∘ F)`. -/
theorem subst_sub_C_mul {σ τ : Type*} {F : σ → MvPowerSeries τ R} (hF : HasSubst F) (c : R)
    (f g : MvPowerSeries σ R) : (f - C c * g).subst F = f.subst F - C c * g.subst F := by
  rw [← coe_substAlgHom hF, map_sub, map_mul, coe_substAlgHom, subst_C]

/-- **The transport of a composition to the slice.** Let `Φ` be coordinates with the inverse `Ψ`
and `S` a family with zero constant terms which, written in the coordinates `Φ`, preserves the
slice. For every series `f` on the old chart, the restriction to the slice of `f ∘ S` in the
coordinates `Φ` is the restriction of `f`, composed with the family induced by `S` on the
slice. -/
theorem subst_restr_conj {ι σ τ' : Type*} [Finite ι] [Finite σ] [Finite τ']
    {Φ : σ ⊕ τ' → MvPowerSeries ι R} {Ψ : ι → MvPowerSeries (σ ⊕ τ') R}
    {S : ι → MvPowerSeries ι R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΦΨ : ∀ i, (Φ i).subst Ψ = X i)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) (hS0 : ∀ j, constantCoeff (S j) = 0)
    (hQ : ∀ y, (conj Φ Ψ S (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R))
    (f : MvPowerSeries ι R) :
    (((f.subst S).subst Ψ).subst slice : MvPowerSeries σ R) =
      ((f.subst Ψ).subst slice : MvPowerSeries σ R).subst (restr (conj Φ Ψ S)) := by
  have hQ0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := S) hΦ0 hΨ0 hS0
  have hcancel : (f.subst Ψ).subst Φ = f := subst_subst_cancel' hΦ0 hΨ0 hΨΦ f
  have h1 : (f.subst Ψ).subst (conj Φ Ψ S) = (f.subst S).subst Ψ := by
    apply subst_injective hΦ0 hΨ0 hΦΨ
    show ((f.subst Ψ).subst (conj Φ Ψ S)).subst Φ = ((f.subst S).subst Ψ).subst Φ
    rw [← subst_conj hΦ0 hΨ0 hΨΦ hS0, hcancel, subst_subst_cancel' hΦ0 hΨ0 hΨΦ]
  rw [← subst_subst_slice hQ0 hQ, h1]

/-- The family induced on the slice by the diagonal family with the scalars `c x` on the
coordinates of the slice and `0` on the complement is the diagonal family with the scalars
`c x`. -/
theorem restr_diag {σ τ' : Type*} [Finite σ] [Finite τ'] (c : σ → R) (x : σ) :
    restr (diag (Sum.elim c fun _ : τ' ↦ 0)) x = C (c x) * X x := by
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := R) (σ := σ) (τ' := τ'))
  show (C (c x) * X (Sum.inl x) : MvPowerSeries (σ ⊕ τ') R).subst slice = _
  rw [← coe_substAlgHom hss, map_mul, coe_substAlgHom, subst_C, subst_X hss]
  rfl

/-- The complement coordinates of the diagonal family with the scalars `0` on the complement
vanish on the slice. -/
theorem subst_slice_diag_inr {σ τ' : Type*} [Finite σ] [Finite τ'] (c : σ → R) (y : τ') :
    (diag (Sum.elim c fun _ : τ' ↦ 0) (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R) := by
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := R) (σ := σ) (τ' := τ'))
  show (C (0 : R) * X (Sum.inr y) : MvPowerSeries (σ ⊕ τ') R).subst slice = _
  rw [map_zero, zero_mul, ← coe_substAlgHom hss, map_zero]

end Algebra

/-! ### The main theorem -/

section Main

open Tate.CharacterValuation

/-- **The unit coupling on a diagonalising chart** (node H1.G4). Let `Φ` be integral coordinates
with an integral inverse `Ψ`, in which the limit endomorphism `Sε` is diagonal with the scalars
`ζ ^ p ^ s` on the coordinates `(s, i)` and `0` on the complement, and `Sπ` maps the coordinate
`(s, i)` to `(s, i + 1)`. Let `ξ` be a point killed by `Sπ` at which the complement coordinates
vanish, the coordinates `(s, 0)` have norm `p ^ (-ρ s)` and the coordinates `(s, i)`, `i > 0`,
vanish. Let `t s` be scalars of norm `p ^ (-ρ s)`, `s₀` an occupied row whose next `dd ≥ 1` rows
are unoccupied, `cj` a scalar with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and `‖cj · p‖ < 1`, and
`hy` a series on the chart with zero constant term (the logarithmic derivative; not assumed
integral) such that

* (h1) the defect `p · hy − hy ∘ Sp` is integral;
* (h2) `hy ∘ Sε − ζ ^ p ^ (s₀ + dd) · hy` is integral;
* (the unit) `cj · (p · hy − hy ∘ Sp)(ξ)` has norm one.

Let `Eg` be an exponential of `[p]` in the scaled marked coordinates. Then the series
`H = cj · p · hs(lam · Eg(Z))`, where `hs` is the restriction of `hy ∘ Ψ` to the slice of the
marked coordinates, is integral, its coefficient at `Z_(s₀,0) ^ p ^ dd` has norm one, every
other coefficient at an exponent of degree `≤ p ^ dd` has norm below one, and its coefficients
at the pure Frobenius powers along the chain of previous occupied rows have norm one. -/
theorem isLeastDegUnit_of_chart {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [hp : Fact p.Prime] (hh : 0 < h)
    (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K} (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- the coordinates
    {Φ : Coord h d ⊕ τ' → MvPowerSeries ι K} {Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sε = diag (Sum.elim (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπ (Sum.inl x) = X (Sum.inl y))
    (hrow : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hrow0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hinr : ∀ y, eval ξ (Φ (Sum.inr y)) = 0)
    (hξnorm : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖eval ξ (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → eval ξ (Φ (Sum.inl x)) = 0)
    -- the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    -- the target
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative on the chart
    {hy : MvPowerSeries ι K} (hy0 : constantCoeff hy = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hy - hy.subst Sp)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hy.subst Sε - C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy)‖ ≤ 1)
    (hunit : ‖cj * eval ξ (C (p : K) * hy - hy.subst Sp)‖ = 1)
    -- the exponential of the formal group in the scaled marked coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun y ↦ C (p : K) * X y)) :
    (∀ a, ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0)
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)).subst Eg)‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (top s₀) (p ^ dd)) (C (cj * (p : K)) * (rescale (lam t π0)
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)).subst Eg)‖ = 1 ∧
      (∀ β : Coord h d →₀ ℕ, β.degree ≤ (Finsupp.single (top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0)
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)).subst Eg)‖ < 1) ∧
      ∀ k : ℕ, ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s₀))
        (p ^ (dd + ∑ j ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[j] s₀))))
        (C (cj * (p : K)) * (rescale (lam t π0)
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)).subst Eg)‖ = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hn0 : 0 < p ^ h - 1 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0.ne'
  have hmod : ∀ u v : ℕ, ζ ^ u = ζ ^ v → u ≡ v [MOD p ^ h - 1] := modEq_of_pow_eq_pow hn0 hζ
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := K) (σ := Coord h d) (τ' := τ'))
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  -- the scalars
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hc0 : (p : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hpK]; exact (inv_pos.mpr hp0).ne')
  have hc : ‖(p : K)‖ ≤ ‖π0‖ := by
    have hr : (1 : ℝ) ≤ (ram : ℝ) := by exact_mod_cast hram
    rw [hpK, hπ, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ?_)
    rw [div_le_one (by linarith)]
    exact hr
  -- the two endomorphisms in the new coordinates
  have hQπ0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := Sπ) hΦ0 hΨ0 hSπ0
  have hQp0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := Sp) hΦ0 hΨ0 hSp0
  have hQπ1 : ∀ i a, ‖coeff a (conj Φ Ψ Sπ i)‖ ≤ 1 := norm_coeff_conj_le hΦ hΨ hΨ0 hSπ hSπ0
  have hQp1 : ∀ i a, ‖coeff a (conj Φ Ψ Sp i)‖ ≤ 1 := norm_coeff_conj_le hΦ hΨ hΨ0 hSp hSp0
  have hQπc : ∀ i, (conj Φ Ψ Sπ i).subst (conj Φ Ψ Sε) =
      (conj Φ Ψ Sε i).subst (conj Φ Ψ Sπ) := conj_comm hΦ0 hΨ0 hΨΦ hSπ0 hSε0 hπε
  have hQpc : ∀ i, (conj Φ Ψ Sp i).subst (conj Φ Ψ Sε) =
      (conj Φ Ψ Sε i).subst (conj Φ Ψ Sp) := conj_comm hΦ0 hΨ0 hΨΦ hSp0 hSε0 hpε
  rw [hE] at hQπc hQpc
  have hQπs : ∀ y, (conj Φ Ψ Sπ (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    subst_slice_inr_eq_zero hζ0 hQπ0 hQπc
  have hQps : ∀ y, (conj Φ Ψ Sp (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    subst_slice_inr_eq_zero hζ0 hQp0 hQpc
  have hQεs : ∀ y, (conj Φ Ψ Sε (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    fun y ↦ by
      rw [hE]
      exact subst_slice_diag_inr _ y
  have hQε : restr (conj Φ Ψ Sε) = fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x := by
    funext x
    rw [hE]
    exact restr_diag (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) x
  -- the hypotheses on `[π]`
  have hPint : ∀ x a, ‖coeff a (restr (conj Φ Ψ Sπ) x)‖ ≤ 1 := fun x a ↦ by
    rw [coeff_restr]
    exact hQπ1 _ _
  have hPconst : ∀ x, constantCoeff (restr (conj Φ Ψ Sπ) x) = 0 := constantCoeff_restr hQπ0
  have hPchar : ∀ x a, coeff a (restr (conj Φ Ψ Sπ) x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := fun x a hc ↦
    dvd_of_modEq (by omega) a x (modEq_of_coeff_restr_ne_zero hmod hζ0 hQπ0 hQπc hc)
  have hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 →
      coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x) =
        if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0 := by
    intro x y hx
    have hPx : restr (conj Φ Ψ Sπ) x = X (⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ : Coord h d) := by
      show (conj Φ Ψ Sπ (Sum.inl x)).subst slice = _
      rw [hshiftΦ x ⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ rfl rfl, subst_X hss]
      rfl
    have hiff : y = (⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ : Coord h d) ↔
        ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · obtain ⟨t, k⟩ := y
        rintro ⟨h1, h2⟩
        obtain rfl : t = x.1 := Fin.ext h1
        exact congrArg (Sigma.mk x.1) (Fin.ext h2)
    rw [hPx, coeff_index_single_X]
    simp only [hiff]
  have hjacπ : ∀ x y, coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x) =
      (jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y) := fun x y ↦ by
    rw [coeff_single_restr, ← jac_conj hΦ0 hΨ0 hSπ0]
    rfl
  have hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) :=
    fun x y hx hy ↦ by
      rw [hjacπ]
      exact hrow x y hx hy
  have hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) :=
    fun x y hx hy hy0 ↦ by
      rw [hjacπ]
      exact hrow0 x y hx hy hy0
  -- the hypotheses on `[p]`
  have hGint : ∀ x a, ‖coeff a (restr (conj Φ Ψ Sp) x)‖ ≤ 1 := fun x a ↦ by
    rw [coeff_restr]
    exact hQp1 _ _
  have hGconst : ∀ x, constantCoeff (restr (conj Φ Ψ Sp) x) = 0 := constantCoeff_restr hQp0
  have hGchar : ∀ x a, coeff a (restr (conj Φ Ψ Sp) x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := fun x a hc ↦
    dvd_of_modEq (by omega) a x (modEq_of_coeff_restr_ne_zero hmod hζ0 hQp0 hQpc hc)
  have hjSp : jac Sp = (p : K) • (1 : Matrix ι ι K) := by
    ext i j
    rw [jac_apply, hSplin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    simp only [eq_comm]
  have hGlin : ∀ x y, coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sp) x) =
      if y = x then (p : K) else 0 := fun x y ↦ by
    have h1 : coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sp) x) =
        (jac Φ * jac Sp * jac Ψ) (Sum.inl x) (Sum.inl y) := by
      rw [coeff_single_restr, ← jac_conj hΦ0 hΨ0 hSp0]
      rfl
    rw [h1, hjSp, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Sum.inl.injEq, eq_comm]
  have hcomm : ∀ x, (restr (conj Φ Ψ Sp) x).subst (restr (conj Φ Ψ Sπ)) =
      (restr (conj Φ Ψ Sπ) x).subst (restr (conj Φ Ψ Sp)) :=
    restr_comm hQp0 hQps hQπ0 hQπs (conj_comm hΦ0 hΨ0 hΨΦ hSp0 hSπ0 hpπ)
  -- the hypotheses on the point
  have hξ' : ∀ x : Coord h d, ‖eval ξ (Φ (Sum.inl x))‖ < 1 := fun x ↦
    norm_eval_family_lt_one hξ hΦ hΦ0 _
  have hPξ : ∀ x : Coord h d, (x.2 : ℕ) + 1 = d x.1 →
      HasSum (fun a : Coord h d →₀ ℕ ↦ coeff a (restr (conj Φ Ψ Sπ) x) *
        a.prod fun y n ↦ eval ξ (Φ (Sum.inl y)) ^ n) 0 := fun x _ ↦ by
    have h0 : eval (fun y ↦ eval ξ (Φ (Sum.inl y))) (restr (conj Φ Ψ Sπ) x) = 0 := by
      show eval _ ((conj Φ Ψ Sπ (Sum.inl x)).subst slice) = 0
      rw [eval_slice hΦ hΦ0 hξ hinr (hQπ1 _), ← conj_spec hΦ0 hΨ0 hΨΦ,
        eval_subst_eq_constantCoeff hSπ hSπ0 (hΦ _) hξ hξπ, hΦ0]
    have hs := hasSum_eval (hPint x) hξ'
    rw [h0] at hs
    exact hs
  have hlead := norm_coeff_lead hp2 hh hram hπ hPint hPconst hPchar hlast0
    (fun x : Coord h d ↦ eval ξ (Φ (Sum.inl x))) hξnorm hξ0 hPξ
  -- the transport of the logarithmic derivative
  have hs0 : constantCoeff ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) = 0 := by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_slice,
      constantCoeff_subst_of_constantCoeff_eq_zero hΨ0, hy0]
  have hDΨ : ∀ a, ‖coeff a ((C (p : K) * hy - hy.subst Sp).subst Ψ)‖ ≤ 1 :=
    norm_coeff_subst_le' hD hΨ hΨ0
  have hDeq : (((C (p : K) * hy - hy.subst Sp).subst Ψ).subst slice :
      MvPowerSeries (Coord h d) K) =
      C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp)) := by
    rw [subst_C_mul_sub hΨs, subst_C_mul_sub hss,
      subst_restr_conj hΦ0 hΨ0 hΦΨ hΨΦ hSp0 hQps hy]
  have hD' : ∀ a, ‖coeff a
      (C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp)))‖ ≤ 1 := fun a ↦ by
    rw [← hDeq, coeff_subst_slice]
    exact hDΨ _
  have hgeq : (((hy.subst Sε - C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy).subst Ψ).subst slice :
      MvPowerSeries (Coord h d) K) =
      ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) := by
    rw [subst_sub_C_mul hΨs, subst_sub_C_mul hss,
      subst_restr_conj hΦ0 hΨ0 hΦΨ hΨΦ hSε0 hQεs hy, hQε]
  have hg' : ∀ a, ‖coeff a
      (((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K))‖ ≤ 1 := fun a ↦ by
    rw [← hgeq, coeff_subst_slice]
    exact norm_coeff_subst_le' hg hΨ hΨ0 _
  -- the point in the marked coordinates
  have hξeq : ∀ x : Coord h d, (x.2 : ℕ) = 0 →
      ‖eval ξ (Φ (Sum.inl x))‖ = ‖lam t π0 x‖ := fun x hx ↦ by
    have hl : lam t π0 x = t (x.1 : ℕ) := by
      show t (x.1 : ℕ) * π0 ^ (x.2 : ℕ) = _
      rw [hx, pow_zero, mul_one]
    rw [hl, hξnorm x hx, ht _ x.1.isLt (Fin.pos x.2)]
  have hξle : ∀ x : Coord h d, ‖eval ξ (Φ (Sum.inl x))‖ ≤ ‖lam t π0 x‖ := fun x ↦ by
    by_cases hx : (x.2 : ℕ) = 0
    · exact (hξeq x hx).le
    · rw [hξ0 x hx, norm_zero]
      exact norm_nonneg _
  -- the unit
  have heval : eval (fun x : Coord h d ↦ eval ξ (Φ (Sum.inl x)))
      (C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp))) = eval ξ (C (p : K) * hy - hy.subst Sp) := by
    rw [← hDeq, eval_slice hΦ hΦ0 hξ hinr hDΨ, subst_subst_cancel' hΦ0 hΨ0 hΨΦ]
  have hunit' := (Tate.MarkedDefectCoupling.norm_mul_eval_defect_eq_one_iff hh hram hπ ht hc0 hc
    hPint hPconst hPchar hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hpK1 hζ hdd hfree
    hcj hcjp hs0 hD' hg' hξle (hξeq (top s₀) rfl)).mp (by rw [heval]; exact hunit)
  exact Tate.MarkedDefectCoupling.isLeastDegUnit_of_defect hh hram hπ ht hc0 hc hPint hPconst
    hPchar hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK1 hEg0 hEg1 hEgfe hζ hdd
    hfree hcj hcjp hs0 hD' hg' hunit'

end Main

end Tate.MarkedDefectChart
