/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Anthropic FLT source material is identified by code comparison;
the exact source-file correspondence remains unresolved.
Upstream repository: https://github.com/anthropics/fermats-last-theorem
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.SchemeTheory.Modules.Tensor.Monoidal

/-!
# Tensor powers of module sheaves

Tensor powers start at the unit, adjoin one tensor factor at a time, and carry
the canonical degree-one comparison.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The iterated tensor power, with the tensor unit in degree zero. -/
def nyllTensorPow (L : X.Modules) : ℕ → X.Modules
  | 0 => 𝟙_ X.Modules
  | n + 1 => nyllTensorPow L n ⊗ L

@[simp] theorem nyllTensorPow_zero (L : X.Modules) : L.nyllTensorPow 0 = 𝟙_ X.Modules := rfl

@[simp] theorem nyllTensorPow_succ (L : X.Modules) (n : ℕ) : L.nyllTensorPow (n + 1) = L.nyllTensorPow n ⊗ L :=
    rfl

/-- The degree-one tensor power identified with the original module by the left unitor. -/
def tensorPowOneIso (L : X.Modules) : L.nyllTensorPow 1 ≅ L := λ_ L

/-
Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted Anthropic FLT source (pinned comparison revision):
https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero.lean
Upstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION (earlier FLT and Mathlib notices): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md

Local adaptation and maintenance: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
AI assistance in local adaptation and maintenance: OpenAI Codex.
-/

/-- The class of a tensor power is the corresponding power in the monoidal skeleton. -/
theorem toSkeleton_tensorPow (L : X.Modules) (n : ℕ) :
    toSkeleton (L.nyllTensorPow n) = toSkeleton L ^ n := by
  induction n with
  | zero => rw [nyllTensorPow_zero, ← Skeleton.one_eq, pow_zero]
  | succ n ih => rw [nyllTensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ]

end AlgebraicGeometry.Scheme.Modules

end
