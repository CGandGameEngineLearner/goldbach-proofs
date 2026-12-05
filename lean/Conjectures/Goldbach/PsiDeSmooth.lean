import Conjectures.Goldbach.PsiFromPsiInt
import Mathlib.NumberTheory.Chebyshev

/-!
# De-smoothing `ψ` from `ψ₂` (M3)

De-smoothing: one-sided bounds for `ψ` from first differences of `ψ₂`.

`ψ₂` is the first integral of `ψ`, so a bound on `ψ₂` alone does not pin down `ψ`; nothing in `ψ₂`
is an average of `ψ` either (its second difference is a smoothed `Λ`-density, see
`Conjectures.Goldbach.PsiFromPsiInt`). The first difference recovers a one-sided bound without any
integration or differentiability hypothesis:

`ψ₂ x - ψ₂ (x-h) = ∑ n ∈ Icc 1 ⌊x⌋₊, min h (max (x-n) 0) * Λ n`   (`psiInt_diff_eq`),

because the first difference of the ramp is the *truncated* ramp `t ↦ min h (max t 0)`
(`ramp_diff`). Every weight in that sum is at most `h` and the sum runs over `n ≤ x`, so

`ψ₂ x - ψ₂ (x-h) ≤ h · ψ x`   (`psiInt_sub_diff_le`).

Shifting up instead, the weights at `n ≤ x` are exactly `h`, hence

`h · ψ x ≤ ψ₂ (x+h) - ψ₂ x`   (`mul_psi_le_psiInt_add_diff`).

Together these give the two one-sided inversions

`(ψ₂ x - ψ₂ (x-h))/h ≤ ψ x ≤ (ψ₂ (x+h) - ψ₂ x)/h`,

and `psi_le_of_approx` feeds an explicit-formula approximation `f ≈ ψ₂` into the upper bound:
`ψ x ≤ (f (x+h) - f x + 2E)/h`. Since the main term of the explicit formula contributes
`(x+h)²/2 - x²/2 = xh + h²/2`, this reads `ψ x ≤ x + h/2 + (zero sum) + 2E/h`: the classical
de-smoothing shape, with de-smoothing cost `h/2` (not `h log²x`).

## Main results

- `Conjectures.Goldbach.PsiDeSmooth` — module main theorem: the two one-sided inversions
  `(ψ₂ x - ψ₂ (x-h))/h ≤ ψ x ≤ (ψ₂ (x+h) - ψ₂ x)/h`.
- `ramp_diff` — the first difference of the ramp is the truncated ramp.
- `psi_eq_sum_Icc_one` — `ψ` written as a sum over `Icc 1`.
- `psiInt_diff_eq` — `ψ₂ x - ψ₂ (x-h) = ∑ n ∈ Icc 1 ⌊x⌋₊, min h (max (x-n) 0) * Λ n`.
- `psiInt_sub_diff_le`, `psiInt_sub_div_le` — the lower inversion `(ψ₂ x - ψ₂ (x-h))/h ≤ ψ x`.
- `mul_psi_le_psiInt_add_diff`, `psi_le_psiInt_add_div` — the upper inversion.
- `psi_le_of_approx` — an approximation to `ψ₂` with error `E` at `x` and `x+h` bounds `ψ x`.
-/

open ArithmeticFunction GoldbachPsiDiff

namespace GoldbachPsiDeSmooth

/-- The first difference of the ramp is the truncated ramp. -/
theorem ramp_diff (a h : ℝ) (hh : 0 ≤ h) :
    max a 0 - max (a - h) 0 = min h (max a 0) := by
  rcases le_total 0 a with ha | ha
  · rcases le_total h a with hha | hha
    · have h1 : 0 ≤ a - h := by linarith
      rw [max_eq_left ha, max_eq_left h1, min_eq_left hha]
      ring
    · have h1 : a - h ≤ 0 := by linarith
      rw [max_eq_left ha, max_eq_right h1, min_eq_right hha]
      ring
  · have h1 : a - h ≤ 0 := by linarith
    rw [max_eq_right ha, max_eq_right h1, min_eq_right hh]
    ring

/-- `ψ` written over `Icc 1`, matching `psiInt`. -/
theorem psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num : (0 : ℕ) ≤ 1)) ?_).symm
  intro n hn0 hn1
  have hn : n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact h
    · exact absurd (Finset.mem_Icc.mpr ⟨h, (Finset.mem_Icc.mp hn0).2⟩) hn1
  subst hn
  simp

/-- First difference of `ψ₂` is the truncated-ramp weighted `Λ`-sum. -/
theorem psiInt_diff_eq {x h : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x - h) :
    psiInt x - psiInt (x - h)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, min h (max (x - (n : ℝ)) 0) * vonMangoldt n := by
  have hx0 : 0 ≤ x := by linarith
  have hN : ⌊x - h⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  rw [psiInt_eq_sum_tent (x := x) (N := ⌊x⌋₊) (le_refl _) hx0,
    psiInt_eq_sum_tent (x := x - h) (N := ⌊x⌋₊) hN hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : x - h - (n : ℝ) = (x - (n : ℝ)) - h := by ring
  rw [e, ← ramp_diff (x - (n : ℝ)) h hh]
  ring

/-- The first difference is at most `h ψ`. -/
theorem psiInt_sub_diff_le {x h : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x - h) :
    psiInt x - psiInt (x - h) ≤ h * Chebyshev.psi x := by
  rw [psiInt_diff_eq hh hx, psi_eq_sum_Icc_one, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_right (min_le_left _ _) vonMangoldt_nonneg

/-- Lower inversion: `(ψ₂ x - ψ₂ (x-h))/h ≤ ψ x`. -/
theorem psiInt_sub_div_le {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x - h) :
    (psiInt x - psiInt (x - h)) / h ≤ Chebyshev.psi x := by
  rw [div_le_iff₀ hh, mul_comm]
  exact psiInt_sub_diff_le hh.le hx

/-- Upper inversion, raw form: `h ψ x ≤ ψ₂ (x+h) - ψ₂ x`. -/
theorem mul_psi_le_psiInt_add_diff {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    h * Chebyshev.psi x ≤ psiInt (x + h) - psiInt x := by
  have hxh : 0 ≤ x + h := by linarith
  have hN : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  rw [psiInt_eq_sum_tent (x := x + h) (N := ⌊x + h⌋₊) (le_refl _) hxh,
    psiInt_eq_sum_tent (x := x) (N := ⌊x + h⌋₊) hN hx, ← Finset.sum_sub_distrib,
    psi_eq_sum_Icc_one, Finset.mul_sum]
  set S := Finset.Icc 1 ⌊x⌋₊ with hSdef
  set T := Finset.Icc 1 ⌊x + h⌋₊ with hTdef
  set g : ℕ → ℝ := fun n => max (x + h - (n : ℝ)) 0 * vonMangoldt n
    - max (x - (n : ℝ)) 0 * vonMangoldt n with hgdef
  have hsub : S ⊆ T := Finset.Icc_subset_Icc_right hN
  have hsd : ∑ n ∈ T, g n = ∑ n ∈ S, g n + ∑ n ∈ T \ S, g n := by
    rw [(Finset.sum_sdiff hsub).symm, add_comm]
  have hnonneg : 0 ≤ ∑ n ∈ T \ S, g n := by
    refine Finset.sum_nonneg fun n _ => ?_
    simp only [hgdef]
    exact sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (max_le_max_right 0 (by linarith)) vonMangoldt_nonneg)
  have hSeval : ∑ n ∈ S, g n = ∑ n ∈ S, h * vonMangoldt n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
    have hnx : (n : ℝ) ≤ x := by
      have h2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnN
      have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      linarith
    simp only [hgdef]
    have h1 : max (x + h - (n : ℝ)) 0 = x + h - (n : ℝ) := max_eq_left (by linarith)
    have h2 : max (x - (n : ℝ)) 0 = x - (n : ℝ) := max_eq_left (by linarith)
    rw [h1, h2]
    ring
  rw [hsd, hSeval]
  linarith

/-- Upper inversion: `ψ x ≤ (ψ₂ (x+h) - ψ₂ x)/h`. -/
theorem psi_le_psiInt_add_div {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (psiInt (x + h) - psiInt x) / h := by
  rw [le_div_iff₀ hh, mul_comm]
  exact mul_psi_le_psiInt_add_diff hh hx

/-- **De-smoothing.** An approximation `f` to `ψ₂` with error `E` at `x` and `x+h` bounds `ψ x`
by `(f (x+h) - f x + 2E)/h`. -/
theorem psi_le_of_approx {x h E : ℝ} {f : ℝ → ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (h1 : |psiInt x - f x| ≤ E) (h2 : |psiInt (x + h) - f (x + h)| ≤ E) :
    Chebyshev.psi x ≤ (f (x + h) - f x + 2 * E) / h := by
  have hbase := mul_psi_le_psiInt_add_diff hh hx
  have hkey : psiInt (x + h) - psiInt x
      = (psiInt (x + h) - f (x + h)) + (f (x + h) - f x) - (psiInt x - f x) := by ring
  rw [hkey] at hbase
  have hb1 : psiInt (x + h) - f (x + h) ≤ E := (le_abs_self _).trans h2
  have hb2 : -(psiInt x - f x) ≤ E := by
    have := neg_abs_le (psiInt x - f x)
    linarith
  rw [le_div_iff₀ hh, mul_comm]
  linarith

end GoldbachPsiDeSmooth

/-- **Main theorem.** The two one-sided de-smoothing inversions
`(ψ₂ x - ψ₂ (x-h))/h ≤ ψ x ≤ (ψ₂ (x+h) - ψ₂ x)/h`, with no integration hypothesis. -/
theorem Conjectures.Goldbach.PsiDeSmooth :
    (∀ x h : ℝ, 0 < h → 0 ≤ x - h →
        (GoldbachPsiDiff.psiInt x - GoldbachPsiDiff.psiInt (x - h)) / h ≤ Chebyshev.psi x) ∧
      (∀ x h : ℝ, 0 < h → 0 ≤ x →
        Chebyshev.psi x ≤ (GoldbachPsiDiff.psiInt (x + h) - GoldbachPsiDiff.psiInt x) / h) :=
  ⟨fun _ _ hh hx => GoldbachPsiDeSmooth.psiInt_sub_div_le hh hx,
    fun _ _ hh hx => GoldbachPsiDeSmooth.psi_le_psiInt_add_div hh hx⟩
