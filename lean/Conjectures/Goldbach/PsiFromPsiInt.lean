import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second difference of `ψ₂`: the Fejér-smoothed `Λ`-sum

`ψ₂ x = ∑ n ∈ Icc 1 ⌊x⌋₊, (x - n) * Λ n` (`psiInt`) is the *first* integral of `ψ`, that is
`ψ₂ x = ∫_0^x ψ`. `GoldbachRealPsi.first_premise` and
`Conjectures.Goldbach.ZetaTruncatedExplicitPsi` give an explicit formula for it,

`ψ₂ x = x²/2 - ∑_ρ ord(ρ) x^{ρ+1}/(ρ(ρ+1)) + O(x)` in the untruncated form, and
`ψ₂ x = x²/2 - ∑_{|Im ρ| ≤ T} ord(ρ) x^{ρ+1}/(ρ(ρ+1)) + O(x² log T / T + x)` in the truncated
form.

This file computes the second difference of that identity exactly. With

`Δ²ψ₂ x = ψ₂ (x+h) - 2 ψ₂ x + ψ₂ (x-h)`

the arithmetic content is

`Δ²ψ₂ x = ∑ n ∈ Icc 1 ⌊x+h⌋₊, max (h - |x - n|) 0 * Λ n`   (`psiInt_secondDiff`),

obtained with no differentiability or integration hypothesis. The weight
`t ↦ max (h - |t|) 0` is the tent (Fejér) kernel: it is the second difference of the ramp, and its
total mass is `h²` (`mainTerm_secondDiff`).

**What the normalised second difference is, and is not.** The right-hand side is the
Fejér-smoothed `Λ`-sum, a local density of the prime measure, *not* an average of `ψ`. Divided by
the kernel mass `h²` it has size `ψ x / x ≈ 1`: by the explicit formula the second difference of
`x^{ρ+1}/(ρ(ρ+1))` is about `h² x^{ρ-1}`, so the normalised value is `1 - ∑_ρ x^{ρ-1}/ρ = ψ x / x`
up to lower order. A three-point bound `E` on `ψ₂` therefore propagates to `4E/h²` for that
density (`psiInt_bound_of_secondDiff`), and bounding `ψ x` through it would cost a further factor
`x`. The `ψ`-bound chain accordingly does *not* use this file: it de-smooths with the *first*
difference divided by `h`, at cost `h/2 + 2E/h` (see `Conjectures.Goldbach.PsiDeSmooth` and
`psi_upper_bound` in `Conjectures.Goldbach.PsiFromExplicitFormula`). This module is an exact
identity available to density-level statements, not a step of the `ψ` bound.

Nothing here depends on the zeta function: the file only uses `ArithmeticFunction.vonMangoldt`
and `Nat.floor`, so any file can use it cheaply.

## Main results

- `Conjectures.Goldbach.PsiFromPsiInt` — module main theorem: the tent identity, the exact second
  difference of `ψ₂`, and the kernel mass `h²`.
- `psiInt` — the integrated von Mangoldt sum `ψ₂ x = ∑_{n ≤ x} (x - n) Λ n`.
- `tent_second_diff` — the second difference of the ramp is the tent kernel.
- `psiInt_eq_sum_tent` — `ψ₂` evaluated with any upper limit at least `⌊x⌋`.
- `psiInt_secondDiff` — `Δ²ψ₂ x = ∑ n ∈ Icc 1 ⌊x+h⌋₊, max (h - |x - n|) 0 * Λ n`.
- `mainTerm_secondDiff` — the tent kernel has total mass `h²`.
- `psiInt_secondDiff_div`, `tent_nonneg`, `tent_le`.
- `psiInt_bound_of_secondDiff` and `psiInt_bound_of_secondDiff_complex` — a three-point bound on
  `ψ₂` gives the same-order bound for the tent sum against the second difference of `f`; the
  quantity bounded is the smoothed `Λ`-density, of size `ψ x / x`.
-/

open ArithmeticFunction

namespace GoldbachPsiDiff

/-- The integrated weighted von Mangoldt sum `ψ₂ x = ∑_{n ≤ x} (x - n) Λ(n)`, the first integral
of `ψ`.

This is the function appearing in `GoldbachRealPsi.first_premise` and in
`Conjectures.Goldbach.ZetaTruncatedExplicitPsi`; its second difference is the Fejér-smoothed
`Λ`-sum computed in `psiInt_secondDiff`, and its *first* difference (in `PsiDeSmooth`) is what
recovers `ψ`. -/
noncomputable def psiInt (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n

/-! ### The scalar kernel identity -/

/-- Second difference of the ramp `t ↦ max t 0` is the tent `t ↦ max (h - |t|) 0`. -/
theorem tent_second_diff (a h : ℝ) (hh : 0 ≤ h) :
    max (a + h) 0 - 2 * max a 0 + max (a - h) 0 = max (h - |a|) 0 := by
  rcases le_total 0 a with ha | ha
  · rcases le_total h a with hha | hha
    · -- `h ≤ a`
      have h1 : 0 ≤ a - h := by linarith
      have h2 : 0 ≤ a + h := by linarith
      have h3 : h - a ≤ 0 := by linarith
      rw [max_eq_left h2, max_eq_left ha, max_eq_left h1, abs_of_nonneg ha, max_eq_right h3]
      ring
    · -- `0 ≤ a ≤ h`
      have h1 : a - h ≤ 0 := by linarith
      have h2 : 0 ≤ a + h := by linarith
      have h3 : 0 ≤ h - a := by linarith
      rw [max_eq_left h2, max_eq_left ha, max_eq_right h1, abs_of_nonneg ha, max_eq_left h3]
      ring
  · rcases le_total (-h) a with hha | hha
    · -- `-h ≤ a ≤ 0`
      have h1 : a - h ≤ 0 := by linarith
      have h2 : 0 ≤ a + h := by linarith
      have h3 : 0 ≤ h - -a := by linarith
      rw [max_eq_left h2, max_eq_right ha, max_eq_right h1, abs_of_nonpos ha, max_eq_left h3]
      ring
    · -- `a ≤ -h`
      have h1 : a - h ≤ 0 := by linarith
      have h2 : a + h ≤ 0 := by linarith
      have h3 : h - -a ≤ 0 := by linarith
      rw [max_eq_right h2, max_eq_right ha, max_eq_right h1, abs_of_nonpos ha, max_eq_right h3]
      ring

/-! ### Rewriting `ψ₂` as a tent sum -/

/-- `ψ₂` can be evaluated with any upper limit `N ≥ ⌊x⌋₊`: the extra terms vanish because
`x - n < 0` there. -/
theorem psiInt_eq_sum_tent {x : ℝ} {N : ℕ} (hN : ⌊x⌋₊ ≤ N) (hx : 0 ≤ x) :
    psiInt x = ∑ n ∈ Finset.Icc 1 N, max (x - (n : ℝ)) 0 * vonMangoldt n := by
  have hstep : psiInt x
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, max (x - (n : ℝ)) 0 * vonMangoldt n := by
    rw [psiInt]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hnx : (n : ℝ) ≤ x := by
      have h2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn2
      have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      linarith
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - (n : ℝ))]
  rw [hstep]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hnN hnnot => ?_
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnN
  have hgt : ⌊x⌋₊ < n := by
    rcases Nat.lt_or_ge ⌊x⌋₊ n with h | h
    · exact h
    · exact absurd (Finset.mem_Icc.mpr ⟨hn1, h⟩) hnnot
  have hxlt : x < (n : ℝ) := by
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
      have h3 : ⌊x⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hgt
      exact_mod_cast h3
    have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), zero_mul]

/-! ### The differentiation step -/

/-- **The differentiation step.** The second difference of `ψ₂` is the Fejér-smoothed `Λ`-sum,
a local weighted density of the prime measure with kernel `t ↦ max (h - |t|) 0` centred at `x`.
This is not an average of `ψ`; see the module header. -/
theorem psiInt_secondDiff (x h : ℝ) (hh : 0 ≤ h) (hx : 1 ≤ x - h) :
    psiInt (x + h) - 2 * psiInt x + psiInt (x - h)
      = ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, max (h - |x - (n : ℝ)|) 0 * vonMangoldt n := by
  have hx0 : 0 ≤ x := by linarith
  have hx' : 0 ≤ x - h := by linarith
  have hN1 : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hN2 : ⌊x - h⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  rw [psiInt_eq_sum_tent (x := x + h) (N := ⌊x + h⌋₊) (le_refl _)
      (by linarith : (0 : ℝ) ≤ x + h),
    psiInt_eq_sum_tent (x := x) (N := ⌊x + h⌋₊) hN1 hx0,
    psiInt_eq_sum_tent (x := x - h) (N := ⌊x + h⌋₊) hN2 hx']
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have key := tent_second_diff (x - (n : ℝ)) h hh
  have e1 : x + h - (n : ℝ) = (x - (n : ℝ)) + h := by ring
  have e2 : x - h - (n : ℝ) = (x - (n : ℝ)) - h := by ring
  rw [e1, e2, ← key]
  ring

/-- The Fejér kernel has total mass `h²`: this is the second difference of the main term
`t ↦ t²/2` of the explicit formula. -/
theorem mainTerm_secondDiff (x h : ℝ) :
    (x + h) ^ 2 / 2 - 2 * (x ^ 2 / 2) + (x - h) ^ 2 / 2 = h ^ 2 := by ring

/-- Normalised form of the differentiation step: dividing the second difference by `h²` turns it
into the tent sum divided by its total mass `h²`, the smoothed `Λ`-density of size `ψ x / x`. -/
theorem psiInt_secondDiff_div (x h : ℝ) (hh : 0 < h) (hx : 1 ≤ x - h) :
    (psiInt (x + h) - 2 * psiInt x + psiInt (x - h)) / h ^ 2
      = (∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, max (h - |x - (n : ℝ)|) 0 * vonMangoldt n) / h ^ 2 := by
  rw [psiInt_secondDiff x h hh.le hx]

/-! ### Bounds -/

/-- The Fejér kernel is nonnegative. -/
theorem tent_nonneg (h t : ℝ) : 0 ≤ max (h - |t|) 0 := le_max_right _ _

/-- The Fejér kernel is bounded by `h` for `h ≥ 0`. -/
theorem tent_le (h t : ℝ) (hh : 0 ≤ h) : max (h - |t|) 0 ≤ h := by
  rcases le_total (h - |t|) 0 with h1 | h1
  · rw [max_eq_right h1]; exact hh
  · rw [max_eq_left h1]; linarith [abs_nonneg t]

private lemma abs_three_sub (u v w : ℝ) : |u - 2 * v + w| ≤ |u| + 2 * |v| + |w| := by
  have h1 : u - 2 * v + w = u + -(2 * v) + w := by ring
  rw [h1]
  have h2 : |u + -(2 * v) + w| ≤ |u + -(2 * v)| + |w| := abs_add_le _ _
  have h3 : |u + -(2 * v)| ≤ |u| + |-(2 * v)| := abs_add_le _ _
  have h4 : |-(2 * v)| = 2 * |v| := by
    rw [abs_neg, abs_mul, abs_two]
  linarith

/-- **Three-point error propagation.** A bound `|ψ₂ t - f t| ≤ E` at the three points
`x-h, x, x+h` yields the same-order bound for the Fejér-smoothed `Λ`-sum against the second
difference of `f`.

The intended instantiation is `f t = t²/2 - ∑_{ρ ∈ Z} ord(ρ) t^{ρ+1}/(ρ(ρ+1))`: by
`mainTerm_secondDiff` the main term contributes exactly `h²`, so dividing by `h²` gives
`1 - Δ²(zero sum)/h²`, the normalised smoothed `Λ`-density. That quantity has size `ψ x / x`, so
this is a density-level statement; the bound for `ψ` itself comes from the first difference
(`Conjectures.Goldbach.PsiDeSmooth`), at cost `h/2 + 2E/h`. -/
theorem psiInt_bound_of_secondDiff (x h E : ℝ) (f : ℝ → ℝ) (hh : 0 ≤ h)
    (hx : 1 ≤ x - h)
    (h1 : |psiInt (x + h) - f (x + h)| ≤ E)
    (h2 : |psiInt x - f x| ≤ E)
    (h3 : |psiInt (x - h) - f (x - h)| ≤ E) :
    |(∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, max (h - |x - (n : ℝ)|) 0 * vonMangoldt n)
        - (f (x + h) - 2 * f x + f (x - h))| ≤ 4 * E := by
  rw [← psiInt_secondDiff x h hh hx]
  have key : psiInt (x + h) - 2 * psiInt x + psiInt (x - h)
        - (f (x + h) - 2 * f x + f (x - h))
      = (psiInt (x + h) - f (x + h)) - 2 * (psiInt x - f x)
        + (psiInt (x - h) - f (x - h)) := by ring
  rw [key]
  have := abs_three_sub (psiInt (x + h) - f (x + h)) (psiInt x - f x)
    (psiInt (x - h) - f (x - h))
  linarith

private lemma norm_three_sub (u v w : ℂ) : ‖u - 2 * v + w‖ ≤ ‖u‖ + 2 * ‖v‖ + ‖w‖ := by
  have h1 : u - 2 * v + w = u + -(2 * v) + w := by ring
  rw [h1]
  have h2 : ‖u + -(2 * v) + w‖ ≤ ‖u + -(2 * v)‖ + ‖w‖ := norm_add_le _ _
  have h3 : ‖u + -(2 * v)‖ ≤ ‖u‖ + ‖-(2 * v)‖ := norm_add_le _ _
  have h4 : ‖-(2 * v)‖ = 2 * ‖v‖ := by
    rw [norm_neg, norm_mul]
    norm_num
  linarith

/-- Complex-valued form of `psiInt_bound_of_secondDiff`, matching the shape in which
`Conjectures.Goldbach.ZetaTruncatedExplicitPsi` states its error term: three bounds
`‖(ψ₂ t : ℂ) - f t‖ ≤ E` give the same-order bound for the Fejér sum against `Δ²f`. -/
theorem psiInt_bound_of_secondDiff_complex (x h E : ℝ) (f : ℝ → ℂ) (hh : 0 ≤ h)
    (hx : 1 ≤ x - h)
    (h1 : ‖((psiInt (x + h) : ℝ) : ℂ) - f (x + h)‖ ≤ E)
    (h2 : ‖((psiInt x : ℝ) : ℂ) - f x‖ ≤ E)
    (h3 : ‖((psiInt (x - h) : ℝ) : ℂ) - f (x - h)‖ ≤ E) :
    ‖(((∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
            max (h - |x - (n : ℝ)|) 0 * vonMangoldt n : ℝ) : ℂ)
        - (f (x + h) - 2 * f x + f (x - h)))‖ ≤ 4 * E := by
  rw [← psiInt_secondDiff x h hh hx]
  push_cast
  have key : ((psiInt (x + h) : ℝ) : ℂ) - 2 * ((psiInt x : ℝ) : ℂ) + ((psiInt (x - h) : ℝ) : ℂ)
        - (f (x + h) - 2 * f x + f (x - h))
      = (((psiInt (x + h) : ℝ) : ℂ) - f (x + h)) - 2 * (((psiInt x : ℝ) : ℂ) - f x)
        + (((psiInt (x - h) : ℝ) : ℂ) - f (x - h)) := by ring
  rw [key]
  have := norm_three_sub (((psiInt (x + h) : ℝ) : ℂ) - f (x + h))
    (((psiInt x : ℝ) : ℂ) - f x) (((psiInt (x - h) : ℝ) : ℂ) - f (x - h))
  linarith

end GoldbachPsiDiff

/-- **Main theorem.** The tent identity, the exact second difference of `ψ₂` as the
Fejér-smoothed `Λ`-sum, and the mass `h²` of the tent kernel. -/
theorem Conjectures.Goldbach.PsiFromPsiInt :
    (∀ a h : ℝ, 0 ≤ h → max (a + h) 0 - 2 * max a 0 + max (a - h) 0 = max (h - |a|) 0) ∧
      (∀ x h : ℝ, 0 ≤ h → 1 ≤ x - h →
        GoldbachPsiDiff.psiInt (x + h) - 2 * GoldbachPsiDiff.psiInt x
            + GoldbachPsiDiff.psiInt (x - h)
          = ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
              max (h - |x - (n : ℝ)|) 0 * ArithmeticFunction.vonMangoldt n) ∧
      (∀ x h : ℝ, (x + h) ^ 2 / 2 - 2 * (x ^ 2 / 2) + (x - h) ^ 2 / 2 = h ^ 2) :=
  ⟨GoldbachPsiDiff.tent_second_diff,
    fun x h hh hx => GoldbachPsiDiff.psiInt_secondDiff x h hh hx,
    GoldbachPsiDiff.mainTerm_secondDiff⟩
