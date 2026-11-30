import Lib.GroupScheme.Raynaud.ArtinSchreierStep
import Lib.GroupScheme.Tate.NormedLogarithm
import Mathlib

/-!
# The Artin–Schreier step for integral power series, in norm form (node H1.R-X3a)

Source: `h1-full-proof-audit.md`, §3, equations (3) and (4) and the paragraph after them: over
the residue field, `ψ̄ − ψ̄^p = ∑ b̂_{s,i} Z̄_{s,i}`, and "Equation (3) then forces `b̂_(s,i)` into
the maximal ideal for `i > 0` and forces the constant row coefficients `b̂_(s,0)` either all to be
units or all to vanish in the residue field."

The file `Lib.GroupScheme.Raynaud.ArtinSchreierStep` proves this for polynomials over a domain of
characteristic `p`. This file restates it for a power series `ψ` over a field `K` with an
ultrametric norm in which `‖p‖ < 1`: "integral" becomes "norm `≤ 1`", "in the maximal ideal"
becomes "norm `< 1`", and "unit" becomes "norm `= 1`".

## Main results

* `maxIdeal`, `isMaximal_maxIdeal`: the elements of norm `< 1` form a maximal ideal of the closed
  unit ball.
* `ResidueField`, `residue`, `residue_eq_zero_iff`, `charP_residueField`: the residue field of
  the unit ball, the reduction map, its kernel, and its characteristic.
* `red`, `red_eq_zero_iff`: the reduction of an element of `K` of norm `≤ 1`.
* `exists_polynomial_coeff`: a series with coefficients of norm `≤ 1`, of which only finitely
  many have norm `1`, reduces to a polynomial.
* `coeff_sub_pow_eq_sum`: the reduction of the congruence `ψ − ψ^p ≡ ∑ x, b x · W x`.
* `norm_linear_coeff`: the conclusion of the source, in norm form.
-/

open MvPowerSeries Tate.NormedLogarithm

namespace Tate.ResidueArtinSchreier

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ### The residue field of the unit ball -/

variable (K) in
/-- The elements of norm `< 1` of the closed unit ball of a field with an ultrametric norm, as an
ideal of the unit ball. -/
def maxIdeal : Ideal (unitBall K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' {x y} hx hy :=
    (IsUltrametricDist.norm_add_le_max (x : K) (y : K)).trans_lt (max_lt hx hy)
  zero_mem' := by
    change ‖(0 : K)‖ < 1
    rw [norm_zero]
    exact zero_lt_one
  smul_mem' c x hx := by
    change ‖(c : K) * (x : K)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hx

/-- An element of the unit ball is in `maxIdeal K` if and only if its norm is `< 1`. -/
theorem mem_maxIdeal {x : unitBall K} : x ∈ maxIdeal K ↔ ‖(x : K)‖ < 1 := Iff.rfl

/-- The ideal of the elements of norm `< 1` is maximal: an element of the unit ball of norm `1`
has its inverse in the unit ball. -/
instance isMaximal_maxIdeal : (maxIdeal K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h ↦ ?_, fun J x _ hx hxJ ↦ ?_⟩
  · have h1 : ‖(1 : K)‖ < 1 := h
    rw [norm_one] at h1
    exact lt_irrefl 1 h1
  · have h1 : ‖(x : K)‖ = 1 := le_antisymm (mem_unitBall.mp x.2) (not_lt.mp hx)
    have hne : (x : K) ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hinv : (x : K)⁻¹ ∈ unitBall K := by
      rw [mem_unitBall, norm_inv, h1, inv_one]
    have h2 : (1 : unitBall K) = ⟨_, hinv⟩ * x := Subtype.ext (inv_mul_cancel₀ hne).symm
    rw [h2]
    exact J.mul_mem_left _ hxJ

variable (K) in
/-- The residue field of a field with an ultrametric norm: the closed unit ball modulo the
elements of norm `< 1`. -/
abbrev ResidueField : Type _ := unitBall K ⧸ maxIdeal K

/-- The residue field is a field. -/
noncomputable instance : Field (ResidueField K) := Ideal.Quotient.field (maxIdeal K)

variable (K) in
/-- The reduction map from the closed unit ball to the residue field. -/
def residue : unitBall K →+* ResidueField K := Ideal.Quotient.mk (maxIdeal K)

/-- An element of the unit ball reduces to zero if and only if its norm is `< 1`. -/
theorem residue_eq_zero_iff {x : unitBall K} : residue K x = 0 ↔ ‖(x : K)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- If `‖p‖ < 1` for a prime number `p`, the residue field has characteristic `p`. -/
theorem charP_residueField {p : ℕ} [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1) :
    CharP (ResidueField K) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (residue K), residue_eq_zero_iff]
  exact hpK

/-! ### Reduction of elements of `K` -/

/-- The reduction of an element of `K`: the class in the residue field of the element if its norm
is `≤ 1`, and `0` otherwise. -/
noncomputable def red (c : K) : ResidueField K := residue K (liftScalar c)

/-- An element of norm `≤ 1` reduces to zero if and only if its norm is `< 1`. -/
theorem red_eq_zero_iff {c : K} (hc : ‖c‖ ≤ 1) : red c = 0 ↔ ‖c‖ < 1 := by
  rw [red, residue_eq_zero_iff]
  change ‖(unitBall K).subtype (liftScalar c)‖ < 1 ↔ _
  rw [subtype_liftScalar hc]

/-- The reduction of `0` is `0`. -/
theorem red_zero : red (0 : K) = 0 := by
  rw [red_eq_zero_iff (by rw [norm_zero]; exact zero_le_one), norm_zero]
  exact zero_lt_one

/-- The reduction of `1` is `1`. -/
theorem red_one : red (1 : K) = 1 := by
  have h : liftScalar (1 : K) = 1 :=
    (unitBall K).subtype_injective (by rw [subtype_liftScalar norm_one.le, map_one])
  rw [red, h, map_one]

variable {σ : Type*}

/-- A power series with coefficients of norm `≤ 1`, of which only finitely many have norm `1`,
reduces to a polynomial over the residue field. -/
theorem exists_polynomial_coeff (ψ : MvPowerSeries σ K) (hψ : ∀ a, ‖coeff a ψ‖ ≤ 1)
    (hfin : {a : σ →₀ ℕ | ‖coeff a ψ‖ = 1}.Finite) :
    ∃ P : MvPolynomial σ (ResidueField K),
      (P : MvPowerSeries σ (ResidueField K)) = MvPowerSeries.map (residue K) (liftSeries ψ) := by
  classical
  refine ⟨∑ a ∈ hfin.toFinset, MvPolynomial.monomial a (red (coeff a ψ)), ?_⟩
  ext m
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, coeff_map, coeff_liftSeries]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [red]
  · exact ((red_eq_zero_iff (hψ m)).mpr
      (lt_of_le_of_ne (hψ m) (fun h1 ↦ h (hfin.mem_toFinset.mpr h1)))).symm

/-- Reduction of the congruence (4) of the source. Let `ψ` and the `W x` have coefficients of
norm `≤ 1`, let the polynomial `P` be the reduction of `ψ`, and let the coefficient at `m` of
`ψ - ψ ^ p - ∑ x, b x · W x` have norm `< 1`, where `b x` is the coefficient of `X x` in `ψ`.
Then the coefficient at `m` of `P - P ^ p` is `∑ x, red (b x) * red (coeff m (W x))`. -/
theorem coeff_sub_pow_eq_sum [Fintype σ] {p : ℕ} {ψ : MvPowerSeries σ K}
    (hψ : ∀ a, ‖coeff a ψ‖ ≤ 1) {W : σ → MvPowerSeries σ K} (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1)
    {P : MvPolynomial σ (ResidueField K)}
    (hP : (P : MvPowerSeries σ (ResidueField K)) = MvPowerSeries.map (residue K) (liftSeries ψ))
    (m : σ →₀ ℕ)
    (h4 : ‖coeff m (ψ - ψ ^ p) - ∑ x, coeff (Finsupp.single x 1) ψ * coeff m (W x)‖ < 1) :
    (P - P ^ p).coeff m = ∑ x, red (coeff (Finsupp.single x 1) ψ) * red (coeff m (W x)) := by
  have hsub : MvPowerSeries.map (unitBall K).subtype (liftSeries ψ - liftSeries ψ ^ p) =
      ψ - ψ ^ p := by
    rw [map_sub, map_pow, map_liftSeries hψ]
  have hc : (P - P ^ p).coeff m = residue K (coeff m (liftSeries ψ - liftSeries ψ ^ p)) := by
    rw [MvPolynomial.coeff_sub, ← MvPolynomial.coeff_coe (φ := P ^ p),
      ← MvPolynomial.coeff_coe (φ := P), MvPolynomial.coe_pow, hP, ← map_pow, coeff_map,
      coeff_map, map_sub, map_sub]
  have h1 : (unitBall K).subtype (coeff m (liftSeries ψ - liftSeries ψ ^ p)) =
      coeff m (ψ - ψ ^ p) := by
    rw [← hsub, coeff_map]
  have hval : (unitBall K).subtype (coeff m (liftSeries ψ - liftSeries ψ ^ p) -
      ∑ x, liftScalar (coeff (Finsupp.single x 1) ψ) * liftScalar (coeff m (W x))) =
      coeff m (ψ - ψ ^ p) - ∑ x, coeff (Finsupp.single x 1) ψ * coeff m (W x) := by
    rw [map_sub, map_sum, h1]
    simp only [map_mul, subtype_liftScalar (hψ _), subtype_liftScalar (hW _ _)]
  have hres : residue K (coeff m (liftSeries ψ - liftSeries ψ ^ p)) -
      ∑ x, red (coeff (Finsupp.single x 1) ψ) * red (coeff m (W x)) =
      residue K (coeff m (liftSeries ψ - liftSeries ψ ^ p) -
        ∑ x, liftScalar (coeff (Finsupp.single x 1) ψ) * liftScalar (coeff m (W x))) := by
    simp only [red, map_sub, map_sum, map_mul]
  rw [hc, ← sub_eq_zero, hres, residue_eq_zero_iff]
  rw [← hval] at h4
  exact h4

/-! ### The main theorem -/

/-- The Artin–Schreier step for integral power series over a field with an ultrametric norm
(audit §3, equations (3) and (4) and the paragraph after them), in norm form.

Let `‖p‖ < 1` in `K`. Let `ψ` be a power series over `K` with zero constant term, coefficients of
norm `≤ 1`, and only finitely many coefficients of norm `1`. Let `W x` be power series with
coefficients of norm `≤ 1` and linear part `X x`, whose coefficients in degree `≥ 2` have norm
`< 1`, except that for the rows `x = top s` the coefficient of `X (top (prev s)) ^ p ^ g s` has
norm `1`; here `top` is injective, the rows `s` form one cycle under `prev`, and `g s ≥ 1`.
Suppose every coefficient of `ψ - ψ ^ p - ∑ x, b x · W x` has norm `< 1`, where `b x` is the
coefficient of `X x` in `ψ`. Then `‖b x‖ < 1` for every `x` that is not a row, and either all
coefficients of `ψ` have norm `< 1`, or `‖b (top s)‖ = 1` for every row `s`. -/
theorem norm_linear_coeff {p : ℕ} [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1)
    [Fintype σ] [DecidableEq σ] {S : Type*} {top : S → σ} (htop : Function.Injective top)
    {prev : Equiv.Perm S} (hcyc : ∀ s t : S, ∃ m : ℕ, prev^[m] s = t)
    {g : S → ℕ} (hg : ∀ s, 1 ≤ g s)
    {ψ : MvPowerSeries σ K} (hψ : ∀ a, ‖coeff a ψ‖ ≤ 1) (hψ0 : constantCoeff ψ = 0)
    (hfin : {a : σ →₀ ℕ | ‖coeff a ψ‖ = 1}.Finite)
    {W : σ → MvPowerSeries σ K} (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1)
    (hW1 : ∀ x y, coeff (Finsupp.single y 1) (W x) = if y = x then 1 else 0)
    (hWlt : ∀ x a, 2 ≤ a.degree →
      (∀ s, ¬ (x = top s ∧ a = Finsupp.single (top (prev s)) (p ^ g s))) →
      ‖coeff a (W x)‖ < 1)
    (hWeq : ∀ s, ‖coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s))‖ = 1)
    (h4 : ∀ m, ‖coeff m (ψ - ψ ^ p) -
      ∑ x, coeff (Finsupp.single x 1) ψ * coeff m (W x)‖ < 1) :
    (∀ x, x ∉ Set.range top → ‖coeff (Finsupp.single x 1) ψ‖ < 1) ∧
      ((∀ a, ‖coeff a ψ‖ < 1) ∨ ∀ s, ‖coeff (Finsupp.single (top s) 1) ψ‖ = 1) := by
  have : CharP (ResidueField K) p := charP_residueField hpK
  obtain ⟨P, hP⟩ := exists_polynomial_coeff ψ hψ hfin
  have hPc : ∀ a, P.coeff a = red (coeff a ψ) := fun a ↦ by
    rw [← MvPolynomial.coeff_coe (φ := P), hP, coeff_map, coeff_liftSeries, red]
  -- the coefficients of `Λ = P - P ^ p`
  have hΛ : ∀ m, (P - P ^ p).coeff m =
      ∑ x, red (coeff (Finsupp.single x 1) ψ) * red (coeff m (W x)) :=
    fun m ↦ coeff_sub_pow_eq_sum hψ hW hP m (h4 m)
  have hw1 : ∀ x y, red (coeff (Finsupp.single y 1) (W x)) = if y = x then 1 else 0 := by
    intro x y
    rw [hW1]
    split_ifs
    · exact red_one
    · exact red_zero
  have hw2 : ∀ x m, 2 ≤ m.degree →
      (∀ s, ¬ (x = top s ∧ m = Finsupp.single (top (prev s)) (p ^ g s))) →
      red (coeff m (W x)) = 0 :=
    fun x m hm h ↦ (red_eq_zero_iff (hW x m)).mpr (hWlt x m hm h)
  have hlin : ∀ y, (P - P ^ p).coeff (Finsupp.single y 1) =
      red (coeff (Finsupp.single y 1) ψ) := by
    intro y
    rw [hΛ]
    simp only [hw1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hdeg : ∀ (v : σ) (j : ℕ), 1 ≤ j → 2 ≤ (Finsupp.single v (p ^ j)).degree := by
    intro v j hj
    rw [Finsupp.degree_single]
    exact hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
  have hsing : ∀ (v : σ) (s : S) (j : ℕ),
      Finsupp.single v (p ^ j) = Finsupp.single (top (prev s)) (p ^ g s) →
      v = top (prev s) ∧ j = g s := by
    intro v s j h
    rcases (Finsupp.single_eq_single_iff _ _ _ _).mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, Nat.pow_right_injective hp.out.two_le h2⟩
    · exact absurd h1 (pow_ne_zero _ hp.out.ne_zero)
  -- the variables that are not rows
  have hA : ∀ x, x ∉ Set.range top → red (coeff (Finsupp.single x 1) ψ) = 0 := by
    intro x hx
    rw [← hlin x]
    refine Raynaud.ArtinSchreierStep.coeff_single_one_eq_zero (p := p) (ψ := P)
      (Λ := P - P ^ p) rfl x (fun j hj ↦ ?_)
    rw [hΛ]
    refine Finset.sum_eq_zero (fun y _ ↦ ?_)
    rw [hw2 y _ (hdeg x j hj) (fun s hs ↦ hx ⟨prev s, ((hsing _ _ _ hs.2).1).symm⟩), mul_zero]
  -- the row relation
  have hrow : ∀ s, red (coeff (Finsupp.single (top s) 1) ψ) *
      red (coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s))) =
      -(red (coeff (Finsupp.single (top (prev s)) 1) ψ)) ^ p ^ g s := by
    intro s
    have hsum : ∀ j, 1 ≤ j → (P - P ^ p).coeff (Finsupp.single (top (prev s)) (p ^ j)) =
        red (coeff (Finsupp.single (top s) 1) ψ) *
          red (coeff (Finsupp.single (top (prev s)) (p ^ j)) (W (top s))) := by
      intro j hj
      rw [hΛ]
      refine Finset.sum_eq_single (top s) (fun x _ hx ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [hw2 x _ (hdeg _ j hj) (fun s' hs' ↦ hx ?_), mul_zero]
      rw [hs'.1, prev.injective (htop (hsing _ _ _ hs'.2).1)]
    have h1 := Raynaud.ArtinSchreierStep.coeff_single_pow_eq_neg_pow (p := p) (ψ := P)
      (Λ := P - P ^ p) rfl (top (prev s)) (hg s) (fun j hj hne ↦ by
        rw [hsum j hj, hw2 (top s) _ (hdeg _ j hj) (fun s' hs' ↦ hne (by
          rw [htop hs'.1]
          exact (hsing _ _ _ hs'.2).2)), mul_zero])
    rw [hsum (g s) (hg s), hlin] at h1
    exact h1
  have hn : ∀ s, red (coeff (Finsupp.single (top (prev s)) (p ^ g s)) (W (top s))) ≠ 0 := by
    intro s h
    have h1 := (red_eq_zero_iff (hW _ _)).mp h
    rw [hWeq s] at h1
    exact lt_irrefl 1 h1
  -- the cycle
  have step : ∀ s, red (coeff (Finsupp.single (top (prev s)) 1) ψ) = 0 ↔
      red (coeff (Finsupp.single (top s) 1) ψ) = 0 := by
    intro s
    have hr := hrow s
    have hpg : p ^ g s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    constructor
    · intro h0
      rw [h0, zero_pow hpg, neg_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_right (hn s)
    · intro h0
      rw [h0, zero_mul, zero_eq_neg] at hr
      exact eq_zero_of_pow_eq_zero hr
  have iter : ∀ (m : ℕ) (s : S), red (coeff (Finsupp.single (top (prev^[m] s)) 1) ψ) = 0 ↔
      red (coeff (Finsupp.single (top s) 1) ψ) = 0 := by
    intro m s
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', step, ih]
  refine ⟨fun x hx ↦ (red_eq_zero_iff (hψ _)).mp (hA x hx), ?_⟩
  by_cases hall : ∀ s, red (coeff (Finsupp.single (top s) 1) ψ) = 0
  · left
    have hb : ∀ x, red (coeff (Finsupp.single x 1) ψ) = 0 := by
      intro x
      by_cases hx : x ∈ Set.range top
      · obtain ⟨s, rfl⟩ := hx
        exact hall s
      · exact hA x hx
    have hP0 : P = 0 := by
      refine Raynaud.ArtinSchreierStep.eq_of_sub_pow_eq_of_coeff_zero (p := p) ?_ ?_
        (by simp)
      · rw [zero_pow hp.out.ne_zero, sub_zero]
        refine MvPolynomial.ext _ _ (fun m ↦ ?_)
        rw [hΛ, Finset.sum_eq_zero (fun x _ ↦ by rw [hb, zero_mul])]
        simp
      · rw [hPc, coeff_zero_eq_constantCoeff_apply, hψ0, red_zero]
    intro a
    exact (red_eq_zero_iff (hψ a)).mp (by rw [← hPc, hP0]; simp)
  · right
    obtain ⟨s₀, hs₀⟩ := not_forall.mp hall
    intro t
    obtain ⟨m, rfl⟩ := hcyc s₀ t
    have hne : red (coeff (Finsupp.single (top (prev^[m] s₀)) 1) ψ) ≠ 0 := by
      rwa [Ne, iter]
    exact le_antisymm (hψ _) (not_lt.mp (fun h ↦ hne ((red_eq_zero_iff (hψ _)).mpr h)))

end Tate.ResidueArtinSchreier
