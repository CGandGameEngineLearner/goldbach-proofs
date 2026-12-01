import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.DiagonalCommutant
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Lib.GroupScheme.Tate.CharacterValuation
import Mathlib

/-!
# The valuations of the linear coefficients of the character on any formal chart

This file proves equation (5) of `h1-full-proof-audit.md` §3 before the pairing with the
eigenvector, from series identities on any formal chart: no choice of parameters is assumed, the
marked parameters are constructed.

Let `K` be a complete field with an ultrametric norm, `‖p‖ = p⁻¹`. On a chart with the finite
set of coordinates `ι` we are given three commuting integral families `Sε`, `Sπ`, `Sp` with zero
constant terms (the limit endomorphism, the multiplication by the uniformiser and the
multiplication by `p`), a primitive root of unity `ζ` of order `p ^ h - 1`, generators `hgen` and
complement linear forms `U'`. The marked parameters `Φ = params …` of
`Tate.MarkedParameters` are assumed to have a Jacobian with an integral two-sided inverse `J'`.
Then `Φ` has an integral inverse `Ψ`; in the coordinates `Φ` the family `Sε` is diagonal, the
families `Sπ`, `Sp` preserve the slice on which the complement coordinates vanish, and on the
slice all hypotheses of `Tate.CharacterValuation.norm_linear_coeff_character` hold.

## Main results

* `eval_zero_point`, `eval_sub`, `eval_subst_eq_constantCoeff`, `eval_killed`, `eval_fourier`,
  `eval_slice`: values of the series of the construction at a point.
* `modEq_of_pow_eq_pow`, `dvd_of_modEq`: the character of a monomial, as a divisibility.
* `coeff_single_subst`, `constantCoeff_subst_of_constantCoeff_eq_zero`: the linear and the
  constant coefficients of a composition.
* `restr_comm`, `subst_restr_conj_eq_pow`: commutation and the functional equation of the
  character on the slice.
* `norm_jac_character_mul_dual_of_chart`: the valuations of the linear coefficients of the
  character in any integral coordinates `Φ` (with integral inverse `Ψ`) in which `Sε` is diagonal
  and `Sπ` shifts the rows.
* `norm_jac_character_mul_dual`: the main theorem, for the marked parameters.
-/

open MvPowerSeries

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum

open Tate.LimitEndomorphism (iter iter_zero iter_succ constantCoeff_iter norm_coeff_iter_le
  norm_coeff_X_le)

namespace Tate.MarkedCharacterValuation

/-! ### Values at a point -/

section Values

variable {K : Type*} [NormedField K]

/-- The value of a series at the origin is its constant term. -/
theorem eval_zero_point {σ : Type*} (f : MvPowerSeries σ K) :
    eval (fun _ ↦ (0 : K)) f = constantCoeff f := by
  rw [eval, tsum_eq_single 0, term_zero]
  intro a ha
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact ha (Finsupp.ext hne)
  rw [term, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hx) (zero_pow hx),
    mul_zero]

/-- The slice is an integral family. -/
theorem norm_coeff_slice_le {σ τ' : Type*} (z : σ ⊕ τ') (a : σ →₀ ℕ) :
    ‖coeff a (slice (R := K) z)‖ ≤ 1 := by
  cases z with
  | inl x => exact norm_coeff_X_le x a
  | inr y =>
    show ‖coeff a (0 : MvPowerSeries σ K)‖ ≤ 1
    rw [map_zero, norm_zero]
    exact zero_le_one

/-- In an ultrametric field in which `p` has norm `< 1`, the integer `p ^ h - 1` has
norm `1`. -/
theorem norm_natCast_pow_sub_one [IsUltrametricDist K] {p h : ℕ} (hp : 1 ≤ p) (hh : 0 < h)
    (hpK : ‖(p : K)‖ < 1) :
    ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := by
  have hlt : ‖(p : K) ^ h‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hpK hh.ne'
  have hne : ‖(p : K) ^ h‖ ≠ ‖(-1 : K)‖ := by
    rw [norm_neg, norm_one]
    exact hlt.ne
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp), Nat.cast_pow, Nat.cast_one, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, norm_one]
  exact max_eq_right hlt.le

variable [IsUltrametricDist K] [CompleteSpace K]

/-- The value of a difference of two integral series at a point is the difference of the
values. -/
theorem eval_sub {σ : Type*} [Finite σ] {ξ : σ → K} {f g : MvPowerSeries σ K}
    (hf : ∀ a, ‖coeff a f‖ ≤ 1) (hg : ∀ a, ‖coeff a g‖ ≤ 1) (hξ : ∀ x, ‖ξ x‖ < 1) :
    eval ξ (f - g) = eval ξ f - eval ξ g := by
  have hneg : ∀ a, ‖coeff a (C (-1 : K) * g)‖ ≤ 1 :=
    norm_coeff_C_mul_le (by rw [norm_neg, norm_one]) hg
  have h : f - g = f + C (-1 : K) * g := by
    rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  rw [h, eval_add hf hneg hξ, eval_C_mul, neg_one_mul, sub_eq_add_neg]

/-- If all members of an integral family `F` without constant terms vanish at the point `ξ`,
the value of `g(F)` at `ξ` is the constant term of `g`. -/
theorem eval_subst_eq_constantCoeff {σ τ : Type*} [Finite σ] [Finite τ]
    {F : τ → MvPowerSeries σ K} (hF : ∀ t a, ‖coeff a (F t)‖ ≤ 1)
    (hF0 : ∀ t, constantCoeff (F t) = 0) {g : MvPowerSeries τ K} (hg : ∀ e, ‖coeff e g‖ ≤ 1)
    {ξ : σ → K} (hξ : ∀ x, ‖ξ x‖ < 1) (h0 : ∀ t, eval ξ (F t) = 0) :
    eval ξ (g.subst F) = constantCoeff g := by
  rw [eval_subst hF hF0 hg hξ, show (fun t ↦ eval ξ (F t)) = fun _ ↦ 0 from funext h0]
  exact eval_zero_point g

/-- The killed part `g - g ∘ Sε^{∘(q-1)}` of an integral series vanishes at a point fixed by
`Sε^{∘(q-1)}`. -/
theorem eval_killed {ι : Type*} [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {q : ℕ}
    {g : MvPowerSeries ι K} (hg : ∀ a, ‖coeff a g‖ ≤ 1) {ξ : ι → K} (hξ : ∀ x, ‖ξ x‖ < 1)
    (hfix : ∀ i, eval ξ (iter Sε (q - 1) i) = ξ i) : eval ξ (killed Sε q g) = 0 := by
  have hI := norm_coeff_iter_le hSε hSε0 (q - 1)
  have hI0 := constantCoeff_iter hSε0 (q - 1)
  unfold killed
  rw [eval_sub hg (norm_coeff_subst_le hI hI0 hg) hξ, eval_subst hI hI0 hg hξ,
    show (fun t ↦ eval ξ (iter Sε (q - 1) t)) = ξ from funext hfix, sub_self]

/-- If the values at `ξ` of the series `g ∘ Sε^{∘k}` are `ζ ^ (j k) · v`, the Fourier projection
of `g` for the eigenvalue `ζ ^ j` has the value `v` at `ξ`. -/
theorem eval_fourier {ι : Type*} [Finite ι] {Sε : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0) {ζ : K} {q : ℕ}
    (hq2 : 2 ≤ q) (hζ : ζ ^ (q - 1) = 1) (hq : ((q - 1 : ℕ) : K) ≠ 0) (j : ℕ)
    {g : MvPowerSeries ι K} (hg : ∀ a, ‖coeff a g‖ ≤ 1) {ξ : ι → K} (hξ : ∀ x, ‖ξ x‖ < 1)
    {v : K} (hval : ∀ k, eval ξ (g.subst (iter Sε k)) = ζ ^ (j * k) * v) :
    eval ξ (fourier Sε ζ q j g) = v := by
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one (by omega) hζ
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hζ1
    exact zero_ne_one hζ1
  have hterm : ∀ k a,
      ‖coeff a (C (ζ⁻¹ ^ (j * (k + 1))) * g.subst (iter Sε (k + 1)))‖ ≤ 1 := fun k ↦
    norm_coeff_C_mul_le (by rw [norm_pow, norm_inv, hζ1, inv_one, one_pow])
      (norm_coeff_subst_le (norm_coeff_iter_le hSε hSε0 (k + 1))
        (constantCoeff_iter hSε0 (k + 1)) hg)
  have hk : ∀ k ∈ Finset.range (q - 1),
      eval ξ (C (ζ⁻¹ ^ (j * (k + 1))) * g.subst (iter Sε (k + 1))) = v := fun k _ ↦ by
    rw [eval_C_mul, hval, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_mul]
  unfold MarkedParameters.fourier
  rw [eval_C_mul, eval_finset_sum hterm hξ, Finset.sum_congr rfl hk, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- The value of the restriction of `g'` to the slice, at the point of the slice with the
coordinates `Φ (inl x) (ξ)`, is the value of `g' ∘ Φ` at `ξ`, if the complement coordinates
`Φ (inr y)` vanish at `ξ`. -/
theorem eval_slice {ι σ τ' : Type*} [Finite ι] [Finite σ] [Finite τ']
    {Φ : σ ⊕ τ' → MvPowerSeries ι K} (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1)
    (hΦ0 : ∀ z, constantCoeff (Φ z) = 0) {ξ : ι → K} (hξ : ∀ x, ‖ξ x‖ < 1)
    (hinr : ∀ y, eval ξ (Φ (Sum.inr y)) = 0) {g' : MvPowerSeries (σ ⊕ τ') K}
    (hg' : ∀ a, ‖coeff a g'‖ ≤ 1) :
    eval (fun x ↦ eval ξ (Φ (Sum.inl x))) (g'.subst slice) = eval ξ (g'.subst Φ) := by
  have hξ' : ∀ x, ‖eval ξ (Φ (Sum.inl x))‖ < 1 := fun x ↦
    norm_eval_family_lt_one hξ hΦ hΦ0 _
  rw [eval_subst norm_coeff_slice_le constantCoeff_slice hg' hξ', eval_subst hΦ hΦ0 hg' hξ]
  refine eval_congr_point (fun z ↦ ?_) g'
  cases z with
  | inl x => exact eval_X _ x
  | inr y => exact (eval_zero _).trans (hinr y).symm

end Values

/-! ### The character of a monomial -/

section Character

/-- For a primitive root of unity `ζ` of order `n > 0`, `ζ ^ u = ζ ^ v` implies
`u ≡ v [MOD n]`. -/
theorem modEq_of_pow_eq_pow {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) (u v : ℕ) (h : ζ ^ u = ζ ^ v) : u ≡ v [MOD n] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hζ.pow_eq_one⟩
  have h2 := hfin.pow_eq_pow_iff_modEq.mp h
  rwa [← hζ.eq_orderOf] at h2

/-- The congruence of the character of a monomial modulo `p ^ h - 1`, as a divisibility of
integers in the form used by `norm_linear_coeff_character`. -/
theorem dvd_of_modEq {p h : ℕ} {d : ℕ → ℕ} (hp : 1 ≤ p) (a : Coord h d →₀ ℕ) (x : Coord h d)
    (hmod : (∑ x' : Coord h d, a x' * p ^ (x'.1 : ℕ)) ≡ p ^ (x.1 : ℕ) [MOD p ^ h - 1]) :
    ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := by
  have h2 := Nat.modEq_iff_dvd.mp hmod
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp), Nat.cast_pow, Nat.cast_one] at h2
  rw [character_toFamily, ← dvd_neg, neg_sub]
  exact_mod_cast h2

end Character

/-! ### Coefficients of a composition, and the slice -/

section Algebra

variable {R : Type*} [CommRing R]

/-- A composition `f ∘ G` is the constant term of `f` plus the composition with `G` of the
part of `f` without constant term. -/
theorem subst_eq_C_add {σ τ : Type*} {G : σ → MvPowerSeries τ R} (hG : HasSubst G)
    (f : MvPowerSeries σ R) :
    f.subst G = C (constantCoeff f) + (f - C (constantCoeff f)).subst G := by
  have h : (C (constantCoeff f) + (f - C (constantCoeff f))).subst G =
      C (constantCoeff f) + (f - C (constantCoeff f)).subst G := by
    rw [subst_add hG, subst_C]
  rw [← h, add_sub_cancel]

/-- The constant term of a composition with a family without constant terms. -/
theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type*} [Finite σ]
    {G : σ → MvPowerSeries τ R} (hG0 : ∀ j, constantCoeff (G j) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (f.subst G) = constantCoeff f := by
  have hG := hasSubst_of_constantCoeff_zero hG0
  rw [subst_eq_C_add hG, map_add, constantCoeff_C, constantCoeff_subst_eq_zero hG hG0
    (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]

/-- The linear coefficients of a composition `f ∘ G` with a family `G` without constant terms:
the row of the linear coefficients of `f` times the Jacobian of `G`. -/
theorem coeff_single_subst {σ τ : Type*} [Fintype σ] {G : σ → MvPowerSeries τ R}
    (hG0 : ∀ j, constantCoeff (G j) = 0) (f : MvPowerSeries σ R) (j : τ) :
    coeff (Finsupp.single j 1) (f.subst G) =
      ∑ z, coeff (Finsupp.single z 1) f * jac G z j := by
  classical
  have hG := hasSubst_of_constantCoeff_zero hG0
  have hF0 : ∀ _ : Unit, constantCoeff (f - C (constantCoeff f)) = 0 := fun _ ↦ by
    rw [map_sub, constantCoeff_C, sub_self]
  have hj : coeff (Finsupp.single j 1) ((f - C (constantCoeff f)).subst G) =
      (jac (fun _ : Unit ↦ f - C (constantCoeff f)) * jac G : Matrix Unit τ R) () j :=
    congrFun (congrFun (jac_subst (F := fun _ : Unit ↦ f - C (constantCoeff f)) hF0 hG0) ()) j
  have hne : ∀ z : σ, (Finsupp.single z 1 : σ →₀ ℕ) ≠ 0 := fun z ↦
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hne' : (Finsupp.single j 1 : τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [subst_eq_C_add hG, map_add, coeff_C, ite_eq_right_of_eq_false _ _ (eq_false hne'),
    zero_add, hj, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [jac_apply, map_sub, coeff_C, ite_eq_right_of_eq_false _ _ (eq_false (hne z)), sub_zero]

/-- Two commuting families which preserve the slice induce commuting families on the slice. -/
theorem restr_comm {σ τ' : Type*} [Finite σ] [Finite τ']
    {Q Q' : σ ⊕ τ' → MvPowerSeries (σ ⊕ τ') R} (hQ0 : ∀ i, constantCoeff (Q i) = 0)
    (hQ : ∀ y, (Q (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R))
    (hQ'0 : ∀ i, constantCoeff (Q' i) = 0)
    (hQ' : ∀ y, (Q' (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R))
    (hcomm : ∀ i, (Q i).subst Q' = (Q' i).subst Q) (x : σ) :
    (restr Q x).subst (restr Q') = (restr Q' x).subst (restr Q) := by
  have h1 : restr (fun i ↦ (Q i).subst Q') x = (restr Q x).subst (restr Q') :=
    congrFun (restr_comp Q hQ'0 hQ') x
  have h2 : restr (fun i ↦ (Q' i).subst Q) x = (restr Q' x).subst (restr Q) :=
    congrFun (restr_comp Q' hQ0 hQ) x
  rw [← h1, ← h2, show (fun i ↦ (Q i).subst Q') = fun i ↦ (Q' i).subst Q from funext hcomm]

/-- The functional equation on the slice: if `χ ∘ S = χ ^ n` on the old chart and the family
`S`, written in the coordinates `Φ`, preserves the slice, then the restriction to the slice of
`χ` in the coordinates `Φ` satisfies the same equation for the family induced by `S`. -/
theorem subst_restr_conj_eq_pow {ι σ τ' : Type*} [Finite ι] [Finite σ] [Finite τ']
    {Φ : σ ⊕ τ' → MvPowerSeries ι R} {Ψ : ι → MvPowerSeries (σ ⊕ τ') R}
    {S : ι → MvPowerSeries ι R} (hΦ0 : ∀ i, constantCoeff (Φ i) = 0)
    (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0) (hΦΨ : ∀ i, (Φ i).subst Ψ = X i)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j) (hS0 : ∀ j, constantCoeff (S j) = 0)
    (hQ : ∀ y, (conj Φ Ψ S (Sum.inr y)).subst slice = (0 : MvPowerSeries σ R))
    {χ : MvPowerSeries ι R} {n : ℕ} (hχ : χ.subst S = χ ^ n) :
    ((χ.subst Ψ).subst slice : MvPowerSeries σ R).subst (restr (conj Φ Ψ S)) =
      ((χ.subst Ψ).subst slice) ^ n := by
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  have hQ0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := S) hΦ0 hΨ0 hS0
  have hcancel : (χ.subst Ψ).subst Φ = χ := subst_subst_cancel' hΦ0 hΨ0 hΨΦ χ
  have h1 : (χ.subst Ψ).subst (conj Φ Ψ S) = (χ.subst Ψ) ^ n := by
    apply subst_injective hΦ0 hΨ0 hΦΨ
    show ((χ.subst Ψ).subst (conj Φ Ψ S)).subst Φ = ((χ.subst Ψ) ^ n).subst Φ
    rw [← subst_conj hΦ0 hΨ0 hΨΦ hS0, hcancel, subst_pow hΦs, hcancel, hχ]
  rw [← subst_subst_slice hQ0 hQ, h1,
    subst_pow (hasSubst_of_constantCoeff_zero constantCoeff_slice)]

end Algebra

/-! ### The main theorem -/

section Main

open Tate.CharacterValuation

/-- **The valuations of the linear coefficients of the character in diagonalising
coordinates.** Let `Φ` be integral coordinates with an integral inverse `Ψ`, in which the limit
endomorphism `Sε` is diagonal with the scalars `ζ ^ p ^ s` on the coordinates `(s, i)` and `0` on
the complement, and `Sπ` maps the coordinate `(s, i)` to `(s, i + 1)`. Let `ξ` be a point killed
by `Sπ` at which the complement coordinates vanish, the coordinates `(s, 0)` have norm
`p ^ (-ρ s)` and the coordinates `(s, i)`, `i > 0`, vanish. Then the linear coefficients of an
integral character `χ` (`χ ∘ Sp = χ ^ p`, value at `ξ` a non-trivial `p`-th root of unity), paired
with the columns `(s, i)` of the Jacobian of `Ψ`, have the norms of equation (5). -/
theorem norm_jac_character_mul_dual_of_chart {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [hp : Fact p.Prime] (hh : 0 < h)
    (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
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
    -- the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hinr : ∀ y, eval ξ (Φ (Sum.inr y)) = 0)
    (hξnorm : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖eval ξ (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → eval ξ (Φ (Sum.inl x)) = 0)
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp) :
    (∀ x : Coord h d, (x.2 : ℕ) = 0 →
        ‖∑ z, coeff (Finsupp.single z 1) χ * jac Ψ z (Sum.inl x)‖ =
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))) ∧
      ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 →
        ‖∑ z, coeff (Finsupp.single z 1) χ * jac Ψ z (Sum.inl x)‖ <
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ) -
              ((x.2 : ℕ) : ℝ) / (ram : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hn0 : 0 < p ^ h - 1 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0.ne'
  have hmod : ∀ u v : ℕ, ζ ^ u = ζ ^ v → u ≡ v [MOD p ^ h - 1] := modEq_of_pow_eq_pow hn0 hζ
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := K) (σ := Coord h d) (τ' := τ'))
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
  -- the hypotheses on the character
  have hχΨ : ∀ a, ‖coeff a (χ.subst Ψ)‖ ≤ 1 := norm_coeff_subst_le' hχ1 hΨ hΨ0
  have hχint : ∀ a, ‖coeff a ((χ.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)‖ ≤ 1 :=
    fun a ↦ by
      rw [coeff_subst_slice]
      exact hχΨ _
  have hχ0' : constantCoeff ((χ.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) = 1 := by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_slice,
      constantCoeff_subst_of_constantCoeff_eq_zero hΨ0, hχ0]
  have hχeq := subst_restr_conj_eq_pow hΦ0 hΨ0 hΦΨ hΨΦ hSp0 hQps hχp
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
  have hχξ' : HasSum (fun a : Coord h d →₀ ℕ ↦
      coeff a ((χ.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) *
        a.prod fun y n ↦ eval ξ (Φ (Sum.inl y)) ^ n) ζp := by
    have hs := hasSum_eval hχint hξ'
    rw [eval_slice hΦ hΦ0 hξ hinr hχΨ, subst_subst_cancel' hΦ0 hΨ0 hΨΦ, hχξ] at hs
    exact hs
  -- the linear coefficients
  have hcoef : ∀ x : Coord h d,
      coeff (Finsupp.single x 1) ((χ.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) =
        ∑ z, coeff (Finsupp.single z 1) χ * jac Ψ z (Sum.inl x) := fun x ↦ by
    rw [coeff_subst_slice, Finsupp.mapDomain_single, coeff_single_subst hΨ0]
  have key := norm_linear_coeff_character hh hram hpK hϖ hπ hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hχint hχ0' hχeq
    (fun x : Coord h d ↦ eval ξ (Φ (Sum.inl x))) hξnorm hξ0 hPξ hζp1 hζpp hχξ'
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hcoef]
    exact key.1 x hx
  · rw [← hcoef]
    exact key.2 x hx

/-- **Equation (5) before the pairing with the eigenvector, on any formal chart.** Let `Sε`,
`Sπ`, `Sp` be commuting integral families without constant terms on a chart with the coordinates
`ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is `p`), `ζ` a primitive root of unity of order
`p ^ h - 1`, and let the Jacobian of the marked parameters `Φ = params …` have the integral
two-sided inverse `J'`, the last rows of the matrix of `Sπ` on the new basis having the norms of
an Eisenstein matrix. Let `ξ` be a point killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at which
the eigen-series of the generators have the values `ζ ^ (p ^ s k) · xs s` with
`‖xs s‖ = p ^ (-ρ s)`, and let `χ` be an integral series with constant term `1`,
`χ ∘ Sp = χ ^ p`, whose value at `ξ` is a non-trivial `p`-th root of unity. Then the row of the
linear coefficients of `χ` times the column `(s, 0)` of `J'` has norm
`p ^ (-(1 / (p - 1) - ρ s))`, and times the column `(s, i)`, `i > 0`, has norm below
`p ^ (-(1 / (p - 1) - ρ s - i / ram))`. -/
theorem norm_jac_character_mul_dual {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- (a) the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (b) the root of unity
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (c) the generators and the complement forms
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    {U' : Matrix τ' ι K} (hU' : ∀ y z, ‖U' y z‖ ≤ 1)
    -- (d) the inverse of the Jacobian of the marked parameters
    {J' : Matrix ι (Coord h d ⊕ τ') K} (hJ' : ∀ i j, ‖J' i j‖ ≤ 1)
    (hJ1 : jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') * J' = 1)
    (hJ2 : J' * jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') = 1)
    -- (e) the last rows of the matrix of `Sπ` on the new basis
    (hrow : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖(jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') * jac Sπ *
        J') (Sum.inl x) (Sum.inl y)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hrow0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖(jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') * jac Sπ *
        J') (Sum.inl x) (Sum.inl y)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- (f) the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (g) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    {xs : Fin h → K}
    (hxs : ∀ s : Fin h, 0 < d s → ‖xs s‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hgenξ : ∀ s : Fin h, 0 < d s → ∀ k,
      eval ξ ((hgen s).subst (iter Sε k)) = ζ ^ (p ^ (s : ℕ) * k) * xs s)
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp) :
    (∀ x : Coord h d, (x.2 : ℕ) = 0 →
        ‖∑ z, coeff (Finsupp.single z 1) χ * J' z (Sum.inl x)‖ =
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))) ∧
      ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 →
        ‖∑ z, coeff (Finsupp.single z 1) χ * J' z (Sum.inl x)‖ <
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ) -
              ((x.2 : ℕ) : ℝ) / (ram : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hζq : ζ ^ (p ^ h - 1) = 1 := hζ.pow_eq_one
  have hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := norm_natCast_pow_sub_one (by omega) hh hpK1
  have hqK0 : ((p ^ h - 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hqK
    exact zero_ne_one hqK
  have hΦ := norm_coeff_params_le (h := h) (d := d) (ex := fun s : Fin h ↦ p ^ (s : ℕ)) hSε hSε0
    hSπ hSπ0 hq2 hζq hqK hgen1 hU'
  have hΦ0 := constantCoeff_params (h := h) (d := d) (ζ := ζ) (q := p ^ h)
    (ex := fun s : Fin h ↦ p ^ (s : ℕ)) (U' := U') hSε0 hSπ0 hgen0
  obtain ⟨Ψ, hΨ, hΨ0, rfl, hΦΨ, hΨΦ⟩ := exists_inverse_params hSε hSε0 hSπ hSπ0 hq2 hζq hqK
    hgen1 hgen0 hU' hJ' hJ1 hJ2
  have hE := conj_params_eps (d := d) (ex := fun s : Fin h ↦ p ^ (s : ℕ)) (U' := U') hSε0 hSπ0
    hq2 hεq hζq hπε hgen0 hΨ0 hΦΨ hΨΦ
  -- the complement coordinates vanish at the point
  have hinr : ∀ y, eval ξ
      (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U' (Sum.inr y)) = 0 :=
    fun y ↦ eval_killed hSε hSε0 (norm_coeff_sum_le _ fun z _ ↦
      norm_coeff_C_mul_le (hU' y z) (norm_coeff_X_le z)) hξ hξε
  -- the coordinates `(s, 0)` of the point
  have hξnorm : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖eval ξ
      (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U' (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)) := by
    intro x hx
    have hd : 0 < d x.1 := x.2.pos
    have hΦx : params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U'
        (Sum.inl x) = MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1) := by
      show (MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1)).subst
        (iter Sπ (x.2 : ℕ)) = _
      rw [hx, iter_zero, subst_self]
      rfl
    rw [hΦx, eval_fourier hSε hSε0 hq2 hζq hqK0 _ (hgen1 x.1) hξ (hgenξ x.1 hd)]
    exact hxs x.1 hd
  -- the coordinates `(s, i)`, `i > 0`, of the point
  have hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → eval ξ
      (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U' (Sum.inl x)) =
      0 := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, (x.2 : ℕ) = i + 1 := ⟨(x.2 : ℕ) - 1, by omega⟩
    have hI : ∀ j, eval ξ (iter Sπ (i + 1) j) = 0 := fun j ↦ by
      rw [iter_succ, eval_subst_eq_constantCoeff hSπ hSπ0 (norm_coeff_iter_le hSπ hSπ0 i j) hξ
        hξπ, constantCoeff_iter hSπ0]
    show eval ξ ((MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1)).subst
      (iter Sπ (x.2 : ℕ))) = 0
    rw [hi, eval_subst_eq_constantCoeff (norm_coeff_iter_le hSπ hSπ0 (i + 1))
      (constantCoeff_iter hSπ0 (i + 1))
      (norm_coeff_fourier_le hSε hSε0 hq2 hζq hqK _ (hgen1 x.1)) hξ hI,
      constantCoeff_fourier hSε0 ζ _ _ (hgen0 x.1)]
  exact norm_jac_character_mul_dual_of_chart hh hram hpK hϖ hπ hSε0 hSπ hSπ0 hSp hSp0 hπε hpε
    hpπ hSplin hζ hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ1 hE
    (conj_params_shift hSε0 hSπ0 hgen0 hΨ0 hΦΨ hΨΦ) hrow hrow0 hχ1 hχ0 hχp hξ hξπ hinr hξnorm
    hξ0 hζp1 hζpp hχξ

end Main

end Tate.MarkedCharacterValuation
