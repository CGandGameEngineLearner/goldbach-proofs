import Conjectures.Goldbach.PsiFromPsiInt
import Conjectures.Goldbach.PsiDeSmooth
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi

/-!
# From the explicit formula for `ψ₂` to a bound for `ψ`

From the truncated explicit formula for `ψ₂` to a bound for `ψ`.

`Conjectures.Goldbach.ZetaTruncatedExplicitPsi` states, for `x ≥ 2` and `T ≥ 3`, the existence of
a finite set `Z` of critical zeros with `|Im ρ| ≤ T` (characterised exactly, not merely contained)
such that

`‖(ψ₂ x : ℂ) - (x²/2 - ∑_{ρ ∈ Z} ord(ρ) x^{ρ+1}/(ρ(ρ+1)))‖ ≤ 2x²(log T + 5)/T + 4x`.

Two differences of this formula are computed here, and they play different roles.

* The **first** difference (de-smoothing, `GoldbachPsiDeSmooth`) is the chain that bounds `ψ`: the
  main term contributes `((x+h)² - x²)/2 = xh + h²/2`, so
  `ψ x ≤ x + h/2 + ‖zeroDiff Z x h‖/h + 2E/h` with `E = explErr (x+h) T`. This is
  `psi_upper_bound`.
* The **second** difference (`GoldbachPsiDiff`) is composed in `smoothed_psi_bound` and
  `fejer_psi_bound`: it produces the Fejér-smoothed `Λ`-sum, a local density of the prime measure
  of size `ψ x / x`, not an average of `ψ`, and it is not used to bound `ψ`.

The key point is that the *same* zero set `Z` may be used at the three points `x-h, x, x+h`:
the explicit formula characterises `Z` by a biconditional (`s ∈ Z ↔ ...`), so the sets obtained
at the three points coincide by extensionality. No hypothesis about conjugation symmetry of `Z`
is needed.

The barrier recorded here is a statement about the de-smoothing chain only: the `+4x` of `explErr`
does not decay in `T` and re-enters as `8x/h` after division by `h`, so the right-hand side of
`psi_upper_bound` is at least `x + 4√x` for every `h > 0` and `T ≥ 3`. Since `4x` is an *upper*
bound for the error of the explicit formula, this is a limit of this chain with this error term; it
does not exclude a sharper or sign-sensitive treatment of the same remainder.

## Main results

- `Conjectures.Goldbach.PsiFromExplicitFormula` — module main theorem: the de-smoothing bound for
  `ψ` and the `4√x` barrier of that chain.
- `zeroTerm`, `fExp`, `fExpRe`, `zeroDiff`, `explErr` — zero sum and error bookkeeping.
- `explErr_mono`, `fExp_secondDiff`, `fExp_diff`, `fExpRe_diff_le`.
- `smoothed_psi_bound` — the `ψ₂` explicit formula gives a bound for the Fejér-smoothed `Λ`-sum,
  with a single zero set shared by `x-h`, `x` and `x+h`.
- `fejer_psi_bound` — its normalised form, divided by the kernel mass `h²` (a density-level
  statement, of size `ψ x / x`).
- `psi_upper_bound` — `ψ x ≤ x + h/2 + ‖zeroDiff Z x h‖/h + 2 * explErr (x+h) T / h`.
- `psi_sub_le_split`, `psi_sub_le_optimal` — the concrete choice `h = 4√x` and `T = x²`.
- `deSmooth_barrier`, `barrier`, `no_094_of_barrier` — the `4√x` barrier of the de-smoothing
  chain.
-/

open ArithmeticFunction GoldbachPsiDiff

namespace GoldbachPsiExplicit

/-- One term of the explicit formula's zero sum. -/
noncomputable def zeroTerm (ρ : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))

/-- The explicit-formula approximation to `ψ₂`, for the zero set `Z`. -/
noncomputable def fExp (Z : Finset ℂ) (t : ℝ) : ℂ :=
  ((t ^ 2 / 2 : ℝ) : ℂ)
    - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * zeroTerm ρ t

/-- The error term of the truncated explicit formula. -/
noncomputable def explErr (t T : ℝ) : ℝ := 2 * t ^ 2 * (Real.log T + 5) / T + 4 * t

theorem explErr_mono {T s t : ℝ} (hT : 3 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) :
    explErr s T ≤ explErr t T := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T + 5 := by
    have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    linarith
  have hc : 0 ≤ (Real.log T + 5) / T := div_nonneg hlog hT0.le
  have hs2 : s ^ 2 ≤ t ^ 2 := by nlinarith
  unfold explErr
  simp only [mul_div_assoc]
  have h1 : 2 * s ^ 2 * ((Real.log T + 5) / T) ≤ 2 * t ^ 2 * ((Real.log T + 5) / T) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 2 * s ^ 2 ≤ 2 * t ^ 2) hc
    simpa using this
  linarith

/-- The second difference of the explicit-formula approximation: the main term contributes
exactly `h²`, and the zero sum is differentiated termwise. -/
theorem fExp_secondDiff (Z : Finset ℂ) (x h : ℝ) :
    fExp Z (x + h) - 2 * fExp Z x + fExp Z (x - h)
      = ((h ^ 2 : ℝ) : ℂ)
        - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            (zeroTerm ρ (x + h) - 2 * zeroTerm ρ x + zeroTerm ρ (x - h)) := by
  have hm : (((x + h) ^ 2 / 2 : ℝ) : ℂ) - 2 * ((x ^ 2 / 2 : ℝ) : ℂ)
        + ((x - h) ^ 2 / 2 : ℝ) = ((h ^ 2 : ℝ) : ℂ) := by
    have key : (x + h) ^ 2 / 2 - 2 * (x ^ 2 / 2) + (x - h) ^ 2 / 2 = h ^ 2 :=
      mainTerm_secondDiff x h
    calc (((x + h) ^ 2 / 2 : ℝ) : ℂ) - 2 * ((x ^ 2 / 2 : ℝ) : ℂ) + ((x - h) ^ 2 / 2 : ℝ)
        = (((x + h) ^ 2 / 2 - 2 * (x ^ 2 / 2) + (x - h) ^ 2 / 2 : ℝ) : ℂ) := by
          push_cast
          ring
      _ = ((h ^ 2 : ℝ) : ℂ) := by rw [key]
  have hS : (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * zeroTerm ρ (x + h))
        - 2 * (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * zeroTerm ρ x)
        + (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * zeroTerm ρ (x - h))
      = ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          (zeroTerm ρ (x + h) - 2 * zeroTerm ρ x + zeroTerm ρ (x - h)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  unfold fExp
  rw [← hm, ← hS]
  ring

/-- **M2.** The Fejér-weighted `Λ`-sum equals the second difference of the explicit formula's
approximation, with four times the explicit error, for a zero set that is *shared* by the three
sample points. -/
theorem smoothed_psi_bound (x T h : ℝ) (hT : 3 ≤ T) (hh : 0 < h) (h2 : 2 ≤ x - h) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      ‖(((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
            max (h - |x - (n : ℝ)|) 0 * vonMangoldt n : ℝ) : ℂ)
        - (fExp Z (x + h) - 2 * fExp Z x + fExp Z (x - h)))‖ ≤ 4 * explErr (x + h) T := by
  have hx1 : 1 ≤ x - h := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx3 : 2 ≤ x + h := by linarith
  obtain ⟨Z, hZ, hb1⟩ :=
    Conjectures.Goldbach.ZetaTruncatedExplicitPsi (x + h) T (by linarith) hT
  obtain ⟨Z₂, hZ₂, hb2⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x T hx2 hT
  obtain ⟨Z₃, hZ₃, hb3⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi (x - h) T h2 hT
  have e2 : Z₂ = Z := by
    refine Finset.ext fun s => ?_
    rw [hZ₂ s, hZ s]
  have e3 : Z₃ = Z := by
    refine Finset.ext fun s => ?_
    rw [hZ₃ s, hZ s]
  rw [e2] at hb2
  rw [e3] at hb3
  refine ⟨Z, hZ, ?_⟩
  have hE2 : explErr x T ≤ explErr (x + h) T :=
    explErr_mono hT (by linarith) (by linarith)
  have hE3 : explErr (x - h) T ≤ explErr (x + h) T :=
    explErr_mono hT (by linarith) (by linarith)
  have b1 : ‖((psiInt (x + h) : ℝ) : ℂ) - fExp Z (x + h)‖ ≤ explErr (x + h) T := by
    simpa [psiInt, fExp, zeroTerm, explErr, mul_div_assoc] using hb1
  have b2 : ‖((psiInt x : ℝ) : ℂ) - fExp Z x‖ ≤ explErr (x + h) T := by
    have : ‖((psiInt x : ℝ) : ℂ) - fExp Z x‖ ≤ explErr x T := by
      simpa [psiInt, fExp, zeroTerm, explErr, mul_div_assoc] using hb2
    linarith
  have b3 : ‖((psiInt (x - h) : ℝ) : ℂ) - fExp Z (x - h)‖ ≤ explErr (x + h) T := by
    have : ‖((psiInt (x - h) : ℝ) : ℂ) - fExp Z (x - h)‖ ≤ explErr (x - h) T := by
      simpa [psiInt, fExp, zeroTerm, explErr, mul_div_assoc] using hb3
    linarith
  exact psiInt_bound_of_secondDiff_complex x h (explErr (x + h) T) (fExp Z) hh.le hx1 b1 b2 b3

/-- Normalised form of the second-difference composition: divided by the kernel mass `h²`, the
Fejér-smoothed `Λ`-sum is `1` minus the second difference of the zero sum, again over `h²`. This
is a density-level statement of size `ψ x / x`, not a bound for `ψ`. -/
theorem fejer_psi_bound (x T h : ℝ) (hT : 3 ≤ T) (hh : 0 < h) (h2 : 2 ≤ x - h) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      ‖(((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
              max (h - |x - (n : ℝ)|) 0 * vonMangoldt n : ℝ) : ℂ) / ((h : ℂ) ^ 2)
          - (1 - (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                (zeroTerm ρ (x + h) - 2 * zeroTerm ρ x + zeroTerm ρ (x - h))) / ((h : ℂ) ^ 2)))‖
        ≤ 4 * explErr (x + h) T / h ^ 2 := by
  obtain ⟨Z, hZ, hbd⟩ := smoothed_psi_bound x T h hT hh h2
  refine ⟨Z, hZ, ?_⟩
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  have hhne : ((h : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hhc
  have hkey :
      (((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
            max (h - |x - (n : ℝ)|) 0 * vonMangoldt n : ℝ) : ℂ) / ((h : ℂ) ^ 2)
          - (1 - (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                (zeroTerm ρ (x + h) - 2 * zeroTerm ρ x + zeroTerm ρ (x - h))) / ((h : ℂ) ^ 2)))
        = ((((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
              max (h - |x - (n : ℝ)|) 0 * vonMangoldt n : ℝ) : ℂ)
            - (fExp Z (x + h) - 2 * fExp Z x + fExp Z (x - h))) / ((h : ℂ) ^ 2)) := by
    rw [fExp_secondDiff, Complex.ofReal_pow]
    field_simp
  rw [hkey, norm_div]
  have hc : ‖((h : ℂ) ^ 2)‖ = h ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [hc]
  calc ‖((((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
            max (h - |x - (n : ℝ)|) 0 * vonMangoldt n : ℝ) : ℂ)
          - (fExp Z (x + h) - 2 * fExp Z x + fExp Z (x - h))))‖ / h ^ 2
      ≤ (4 * explErr (x + h) T) / h ^ 2 :=
        div_le_div_of_nonneg_right hbd (by positivity)
    _ = 4 * explErr (x + h) T / h ^ 2 := by ring

/-- Real part of the explicit-formula approximation, so that the real de-smoothing bounds apply. -/
noncomputable def fExpRe (Z : Finset ℂ) (t : ℝ) : ℝ := (fExp Z t).re

/-- The real part of the explicit formula's error is bounded by its complex norm. -/
theorem abs_psiInt_sub_fExpRe_le {Z : Finset ℂ} {t T : ℝ}
    (h : ‖((psiInt t : ℝ) : ℂ) - fExp Z t‖ ≤ explErr t T) :
    |psiInt t - fExpRe Z t| ≤ explErr t T := by
  have h1 : |psiInt t - fExpRe Z t| = |(((psiInt t : ℝ) : ℂ) - fExp Z t).re| := by
    simp [fExpRe]
  rw [h1]
  exact (Complex.abs_re_le_norm _).trans h

/-- The second difference of the zero sum, as it appears after de-smoothing. -/
noncomputable def zeroDiff (Z : Finset ℂ) (x h : ℝ) : ℂ :=
  ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * (zeroTerm ρ (x + h) - zeroTerm ρ x)

theorem fExp_diff (Z : Finset ℂ) (x h : ℝ) :
    fExp Z (x + h) - fExp Z x
      = (((x + h) ^ 2 / 2 - x ^ 2 / 2 : ℝ) : ℂ) - zeroDiff Z x h := by
  have hmain : (((x + h) ^ 2 / 2 : ℝ) : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ)
      = (((x + h) ^ 2 / 2 - x ^ 2 / 2 : ℝ) : ℂ) := (Complex.ofReal_sub _ _).symm
  have hsum : (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * zeroTerm ρ (x + h))
        - (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * zeroTerm ρ x)
      = zeroDiff Z x h := by
    rw [zeroDiff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  simp only [fExp]
  rw [← hmain, ← hsum]
  ring

theorem fExpRe_diff_le (Z : Finset ℂ) (x h : ℝ) :
    fExpRe Z (x + h) - fExpRe Z x ≤ x * h + h ^ 2 / 2 + ‖zeroDiff Z x h‖ := by
  have hsub : fExpRe Z (x + h) - fExpRe Z x = (fExp Z (x + h) - fExp Z x).re := by
    simp [fExpRe]
  rw [hsub, fExp_diff]
  simp only [Complex.sub_re, Complex.ofReal_re]
  have h2 : -(zeroDiff Z x h).re ≤ ‖zeroDiff Z x h‖ := by
    have h3 : -((zeroDiff Z x h).re) ≤ |(zeroDiff Z x h).re| := neg_le_abs _
    have h4 := Complex.abs_re_le_norm (zeroDiff Z x h)
    linarith
  have h5 : (x + h) ^ 2 / 2 - x ^ 2 / 2 = x * h + h ^ 2 / 2 := by ring
  linarith

/-- **M2 + M3.** The classical de-smoothing shape, unconditional apart from the zero sum:
`ψ x ≤ x + h/2 + ‖zero sum‖/h + 2·(explicit formula error)/h`. -/
theorem psi_upper_bound (x T h : ℝ) (hT : 3 ≤ T) (hh : 0 < h) (hx : 2 ≤ x) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      Chebyshev.psi x ≤ x + h / 2 + ‖zeroDiff Z x h‖ / h + 2 * explErr (x + h) T / h := by
  obtain ⟨Z, hZ, hb1⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x T hx hT
  obtain ⟨Z₂, hZ₂, hb2⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi (x + h) T (by linarith) hT
  have e : Z₂ = Z := by
    refine Finset.ext fun s => ?_
    rw [hZ₂ s, hZ s]
  rw [e] at hb2
  refine ⟨Z, hZ, ?_⟩
  have hE : explErr x T ≤ explErr (x + h) T := explErr_mono hT (by linarith) (by linarith)
  have a1 : |psiInt x - fExpRe Z x| ≤ explErr (x + h) T := by
    have h : ‖((psiInt x : ℝ) : ℂ) - fExp Z x‖ ≤ explErr x T := by
      simpa [psiInt, fExp, zeroTerm, explErr, mul_div_assoc] using hb1
    exact le_trans (abs_psiInt_sub_fExpRe_le h) hE
  have a2 : |psiInt (x + h) - fExpRe Z (x + h)| ≤ explErr (x + h) T := by
    have h : ‖((psiInt (x + h) : ℝ) : ℂ) - fExp Z (x + h)‖ ≤ explErr (x + h) T := by
      simpa [psiInt, fExp, zeroTerm, explErr, mul_div_assoc] using hb2
    exact abs_psiInt_sub_fExpRe_le h
  have hstep := GoldbachPsiDeSmooth.psi_le_of_approx (f := fExpRe Z) hh (by linarith) a1 a2
  have hnum : fExpRe Z (x + h) - fExpRe Z x + 2 * explErr (x + h) T
      ≤ x * h + h ^ 2 / 2 + ‖zeroDiff Z x h‖ + 2 * explErr (x + h) T := by
    have := fExpRe_diff_le Z x h
    linarith
  have hrhs : (x * h + h ^ 2 / 2 + ‖zeroDiff Z x h‖ + 2 * explErr (x + h) T) / h
      = x + h / 2 + ‖zeroDiff Z x h‖ / h + 2 * explErr (x + h) T / h := by
    field_simp
  have hmono : (fExpRe Z (x + h) - fExpRe Z x + 2 * explErr (x + h) T) / h
      ≤ x + h / 2 + ‖zeroDiff Z x h‖ / h + 2 * explErr (x + h) T / h := by
    rw [← hrhs]
    exact div_le_div_of_nonneg_right hnum hh.le
  linarith

/-! ### The barrier: the `ψ₂` route cannot reach `0.94 √x` -/

/-- The de-smoothing cost `h/2` plus the irreducible `8x/h` term is minimised at `h = 4√x`, where
it equals `4√x`. -/
theorem deSmooth_barrier {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    4 * Real.sqrt x ≤ h / 2 + 8 * x / h := by
  have hkey : h / 2 + 8 * x / h - 4 * Real.sqrt x
      = (h - 4 * Real.sqrt x) ^ 2 / (2 * h) := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  have hnn : 0 ≤ (h - 4 * Real.sqrt x) ^ 2 / (2 * h) := by positivity
  linarith

/-- **Barrier of the de-smoothing chain.** For every `h > 0` and `T ≥ 3`, the right-hand side of
`psi_upper_bound` is at least `x + 4√x`. The zero-sum term `‖zeroDiff Z x h‖/h` is nonnegative, so
no choice of `h`, `T` and no bound on the zero sum brings *this* right-hand side below
`x + 4√x`.

The reason is the `+4x` of `explErr` (inherited from `GoldbachRealPsi.first_premise`): it does not
shrink with `T`, and de-smoothing divides by `h`, so it re-enters as `8x/h`. As `4x` is an *upper*
bound for the error of the explicit formula, this rules out this chain with this error term, not
every conceivable use of the integral formula. -/
theorem barrier {x T h : ℝ} (hx : 0 < x) (hT : 3 ≤ T) (hh : 0 < h) :
    x + 4 * Real.sqrt x ≤ x + h / 2 + 2 * explErr (x + h) T / h := by
  have hb := deSmooth_barrier hx hh
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (3 : ℝ) ≤ T := hT
  have hlog : 0 ≤ Real.log T + 5 := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ T)
    linarith
  have hnn : 0 ≤ 2 * (x + h) ^ 2 * (Real.log T + 5) / T :=
    div_nonneg (by positivity) hT0.le
  have key : 8 * x ≤ 2 * (2 * (x + h) ^ 2 * (Real.log T + 5) / T + 4 * (x + h)) := by
    nlinarith
  have h2 := div_le_div_of_nonneg_right key hh.le
  unfold explErr
  linarith

/-- Consequently `0.94 √x` is out of reach for the right-hand side of this chain. -/
theorem no_094_of_barrier {x T h : ℝ} (hx : 0 < x) (hT : 3 ≤ T) (hh : 0 < h) :
    0.94 * Real.sqrt x < h / 2 + 2 * explErr (x + h) T / h := by
  have hb := barrier hx hT hh
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  linarith

/-! ### Path D: a concrete unconditional bound with an explicit zero-sum term -/

/-- The de-smoothing bound with all four contributions separated. -/
theorem psi_sub_le_split (x T h : ℝ) (hT : 3 ≤ T) (hh : 0 < h) (hx : 2 ≤ x) :
    ∃ Z : Finset ℂ, (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      Chebyshev.psi x - x ≤ h / 2 + 8 * (x + h) / h
        + 4 * (x + h) ^ 2 * (Real.log T + 5) / (T * h) + ‖zeroDiff Z x h‖ / h := by
  obtain ⟨Z, hZ, hb⟩ := psi_upper_bound x T h hT hh hx
  refine ⟨Z, hZ, ?_⟩
  have hkey : 2 * explErr (x + h) T / h
      = 8 * (x + h) / h + 4 * (x + h) ^ 2 * (Real.log T + 5) / (T * h) := by
    unfold explErr
    field_simp
    ring
  linarith

/-- **Path D.** With the optimal smoothing `h = 4√x` and `T = x²`, the bound becomes
`ψ x - x ≤ 4√x + 8 + o(1) + ‖zero sum‖/(4√x)`.

The `4√x` is the barrier of `barrier`: it is not removable by any choice of `h`, `T` in this
chain, so this is the strongest statement the chain produces. Everything beyond it is the single
quantity `(zeroDiff Z x (4√x))/(4√x)`, which is the differentiated zero sum and which the verified
zero data must control. -/
theorem psi_sub_le_optimal (x : ℝ) (hx : 2 ≤ x) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ x ^ 2 ∧ riemannZeta s = 0) ∧
      Chebyshev.psi x - x ≤ 4 * Real.sqrt x + 8
        + (x + 4 * Real.sqrt x) ^ 2 * (2 * Real.log x + 5) / (x ^ 2 * Real.sqrt x)
        + ‖zeroDiff Z x (4 * Real.sqrt x)‖ / (4 * Real.sqrt x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hT : (3 : ℝ) ≤ x ^ 2 := by nlinarith
  have hh : (0 : ℝ) < 4 * Real.sqrt x := by linarith
  obtain ⟨Z, hZ, hb⟩ := psi_sub_le_split x (x ^ 2) (4 * Real.sqrt x) hT hh hx
  refine ⟨Z, hZ, ?_⟩
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [sq, Real.log_mul hx0.ne' hx0.ne']
    ring
  rw [hlog] at hb
  have e1 : (4 * Real.sqrt x) / 2 = 2 * Real.sqrt x := by ring
  have e2 : 8 * (x + 4 * Real.sqrt x) / (4 * Real.sqrt x) = 2 * Real.sqrt x + 8 := by
    field_simp
    nlinarith [hs]
  have e3 : 4 * (x + 4 * Real.sqrt x) ^ 2 * (2 * Real.log x + 5)
        / (x ^ 2 * (4 * Real.sqrt x))
      = (x + 4 * Real.sqrt x) ^ 2 * (2 * Real.log x + 5) / (x ^ 2 * Real.sqrt x) := by
    field_simp
  rw [e1, e2, e3] at hb
  linarith

end GoldbachPsiExplicit

/-- **Main theorem.** The de-smoothing bound for `ψ` from the truncated explicit formula for `ψ₂`,
together with the `4√x` barrier of that chain. -/
theorem Conjectures.Goldbach.PsiFromExplicitFormula :
    (∀ x T h : ℝ, 3 ≤ T → 0 < h → 2 ≤ x → ∃ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
          Chebyshev.psi x ≤ x + h / 2 + ‖GoldbachPsiExplicit.zeroDiff Z x h‖ / h
            + 2 * GoldbachPsiExplicit.explErr (x + h) T / h) ∧
      (∀ x T h : ℝ, 0 < x → 3 ≤ T → 0 < h →
        x + 4 * Real.sqrt x ≤ x + h / 2 + 2 * GoldbachPsiExplicit.explErr (x + h) T / h) := by
  refine ⟨fun x T h hT hh hx => GoldbachPsiExplicit.psi_upper_bound x T h hT hh hx, ?_⟩
  exact fun x T h hx hT hh => GoldbachPsiExplicit.barrier hx hT hh
