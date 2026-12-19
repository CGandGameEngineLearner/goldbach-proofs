import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
Interface and gluing layer for explicit Chebyshev error bounds.

The desk cuts the explicit bound `x - psi x <= 0.94 * sqrt x` (and its mirror
direction) into dozens of interval segments, and every cut stub re-derives the
same three steps by hand: glue two adjacent segments, drop the constant, and
replace `theta` by `psi`. Those steps are range-independent, so they belong in
one reusable module instead of in every proof file.

Nothing here is specific to a range, to the constant 0.94, or to one direction.
-/

namespace Conjectures.Goldbach.ExplicitPsiErrorInterface_aux

/-- On the segment from `a` to `b`, `psi` is not far below the identity. -/
def PsiLower (c a b : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → x ≤ b → x - Chebyshev.psi x ≤ c * Real.sqrt x

/-- On the segment from `a` to `b`, `psi` is not far above the identity. -/
def PsiUpper (c a b : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → x ≤ b → Chebyshev.psi x - x ≤ c * Real.sqrt x

/-- The one-sided lower estimate with `theta` in place of `psi`. Since
`theta <= psi`, this is the cheaper analytic input. -/
def ThetaLower (c a b : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → x ≤ b → x - Chebyshev.theta x ≤ c * Real.sqrt x

/-- The two-sided error bound on the segment from `a` to `b`. The desk premises
are exactly its two halves. -/
def PsiSymmetric (c a b : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → x ≤ b → |Chebyshev.psi x - x| ≤ c * Real.sqrt x

/-! ## Gluing adjacent segments -/

theorem psiLower_glue {c a b d : ℝ} (h₁ : PsiLower c a b) (h₂ : PsiLower c b d) :
    PsiLower c a d := by
  intro x ha hd
  by_cases hxb : x ≤ b
  · exact h₁ x ha hxb
  · exact h₂ x (le_of_lt (lt_of_not_ge hxb)) hd

theorem psiUpper_glue {c a b d : ℝ} (h₁ : PsiUpper c a b) (h₂ : PsiUpper c b d) :
    PsiUpper c a d := by
  intro x ha hd
  by_cases hxb : x ≤ b
  · exact h₁ x ha hxb
  · exact h₂ x (le_of_lt (lt_of_not_ge hxb)) hd

theorem thetaLower_glue {c a b d : ℝ} (h₁ : ThetaLower c a b) (h₂ : ThetaLower c b d) :
    ThetaLower c a d := by
  intro x ha hd
  by_cases hxb : x ≤ b
  · exact h₁ x ha hxb
  · exact h₂ x (le_of_lt (lt_of_not_ge hxb)) hd

theorem psiSymmetric_glue {c a b d : ℝ} (h₁ : PsiSymmetric c a b)
    (h₂ : PsiSymmetric c b d) : PsiSymmetric c a d := by
  intro x ha hd
  by_cases hxb : x ≤ b
  · exact h₁ x ha hxb
  · exact h₂ x (le_of_lt (lt_of_not_ge hxb)) hd

/-! ## Enlarging the constant and shrinking the segment -/

theorem psiLower_weaken {c d a b a' b' : ℝ} (hcd : c ≤ d) (ha : a ≤ a') (hb : b' ≤ b)
    (h : PsiLower c a b) : PsiLower d a' b' := by
  intro x ha' hb'
  have hx : x - Chebyshev.psi x ≤ c * Real.sqrt x := h x (le_trans ha ha') (le_trans hb' hb)
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmul : c * Real.sqrt x ≤ d * Real.sqrt x := mul_le_mul_of_nonneg_right hcd hs
  linarith

theorem psiUpper_weaken {c d a b a' b' : ℝ} (hcd : c ≤ d) (ha : a ≤ a') (hb : b' ≤ b)
    (h : PsiUpper c a b) : PsiUpper d a' b' := by
  intro x ha' hb'
  have hx : Chebyshev.psi x - x ≤ c * Real.sqrt x := h x (le_trans ha ha') (le_trans hb' hb)
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmul : c * Real.sqrt x ≤ d * Real.sqrt x := mul_le_mul_of_nonneg_right hcd hs
  linarith

theorem thetaLower_weaken {c d a b a' b' : ℝ} (hcd : c ≤ d) (ha : a ≤ a') (hb : b' ≤ b)
    (h : ThetaLower c a b) : ThetaLower d a' b' := by
  intro x ha' hb'
  have hx : x - Chebyshev.theta x ≤ c * Real.sqrt x := h x (le_trans ha ha') (le_trans hb' hb)
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmul : c * Real.sqrt x ≤ d * Real.sqrt x := mul_le_mul_of_nonneg_right hcd hs
  linarith

/-! ## Two-sided error implies both one-sided premises -/

theorem psiLower_of_symmetric {c a b : ℝ} (h : PsiSymmetric c a b) : PsiLower c a b := by
  intro x ha hb
  have habs : |Chebyshev.psi x - x| ≤ c * Real.sqrt x := h x ha hb
  have hlow : -(c * Real.sqrt x) ≤ Chebyshev.psi x - x := (abs_le.mp habs).1
  linarith

theorem psiUpper_of_symmetric {c a b : ℝ} (h : PsiSymmetric c a b) : PsiUpper c a b := by
  intro x ha hb
  have habs : |Chebyshev.psi x - x| ≤ c * Real.sqrt x := h x ha hb
  exact (abs_le.mp habs).2

/-! ## Transferring lower estimates from `theta` to `psi` -/

theorem psiLower_of_thetaLower {c a b : ℝ} (h : ThetaLower c a b) : PsiLower c a b := by
  intro x ha hb
  have hθ : x - Chebyshev.theta x ≤ c * Real.sqrt x := h x ha hb
  have hle : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  linarith

/-- Upper direction: the prime power correction `psi - theta` is bounded by the
module `Conjectures.Goldbach.ExplicitPsiSubTheta`, so an upper estimate for
`theta` at constant `c` and the correction at constant `e` give `psi` at `c + e`.
This is the assembly step the mirror 0.94 premises keep repeating by hand. -/
theorem psiUpper_of_thetaUpper {c e c' a b : ℝ} (ha2 : 2 ≤ a)
    (hθ : ∀ x : ℝ, a ≤ x → x ≤ b → Chebyshev.theta x - x ≤ c * Real.sqrt x)
    (he : ∀ x : ℝ, a ≤ x → x ≤ b →
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ e * Real.sqrt x)
    (hce : c + e ≤ c') :
    ∀ x : ℝ, a ≤ x → x ≤ b → Chebyshev.psi x - x ≤ c' * Real.sqrt x := by
  intro x ha hb
  have hx2 : 2 ≤ x := le_trans ha2 ha
  have hθx : Chebyshev.theta x - x ≤ c * Real.sqrt x := hθ x ha hb
  have hcorr : Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x :=
    (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hx2).2
  have hex : Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ e * Real.sqrt x :=
    he x ha hb
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsum : c * Real.sqrt x + e * Real.sqrt x ≤ c' * Real.sqrt x := by
    have hmul : (c + e) * Real.sqrt x ≤ c' * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hce hs
    linarith
  linarith

end Conjectures.Goldbach.ExplicitPsiErrorInterface_aux

/-- Bundled entry point: the two-sided error splits into both one-sided premises,
and adjacent segments glue. A proof file can reuse this module to discharge the
splitting and gluing steps in one rewrite. -/
theorem Conjectures.Goldbach.ExplicitPsiErrorInterface :
    (∀ (c a b : ℝ), (∀ x : ℝ, a ≤ x → x ≤ b → |Chebyshev.psi x - x| ≤ c * Real.sqrt x) →
        (∀ x : ℝ, a ≤ x → x ≤ b → x - Chebyshev.psi x ≤ c * Real.sqrt x)) ∧
      (∀ (c a b : ℝ), (∀ x : ℝ, a ≤ x → x ≤ b → |Chebyshev.psi x - x| ≤ c * Real.sqrt x) →
        (∀ x : ℝ, a ≤ x → x ≤ b → Chebyshev.psi x - x ≤ c * Real.sqrt x)) ∧
      (∀ (c a b d : ℝ),
        (∀ x : ℝ, a ≤ x → x ≤ b → x - Chebyshev.psi x ≤ c * Real.sqrt x) →
        (∀ x : ℝ, b ≤ x → x ≤ d → x - Chebyshev.psi x ≤ c * Real.sqrt x) →
        (∀ x : ℝ, a ≤ x → x ≤ d → x - Chebyshev.psi x ≤ c * Real.sqrt x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c a b h
    exact Conjectures.Goldbach.ExplicitPsiErrorInterface_aux.psiLower_of_symmetric h
  · intro c a b h
    exact Conjectures.Goldbach.ExplicitPsiErrorInterface_aux.psiUpper_of_symmetric h
  · intro c a b d h₁ h₂
    exact Conjectures.Goldbach.ExplicitPsiErrorInterface_aux.psiLower_glue h₁ h₂
