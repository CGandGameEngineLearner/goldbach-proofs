import Mathlib

/-!
# Generalized Ramanujan — standard triple with vanishing raising element

Volume 4, C2 (manuscript: `papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L321`).

For a standard `sl₂`-triple `(e, h, f)` in a complex Lie algebra,
`⁅e,f⁆ = h`, `⁅h,e⁆ = 2 • e`, `⁅h,f⁆ = -2 • f`, we show that `e = 0` forces
`h = 0` and `f = 0`.  This is the differential step used to eliminate the
triple's differential in the generic temperedness proof (C3).
-/

theorem Conjectures.GeneralizedRamanujan.TripleVanish : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] (e h f : L), ⁅e,f⁆=h → ⁅h,e⁆=(2:ℂ) • e → ⁅h,f⁆=(-2:ℂ) • f → e=0 → h=0 ∧ f=0) := by
  intro L _ _ e h f hef hhe hhf he
  subst he
  have hh : h = 0 := by
    rw [← hef, zero_lie]
  constructor
  · exact hh
  · have h2 : (-2 : ℂ) • f = 0 := by
      rw [← hhf, hh, zero_lie]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
