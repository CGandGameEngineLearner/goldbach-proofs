/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.OfFn

/-!
# Equations for a triangular field model

The list of polynomial equations `h T - 1, P₀, …, Pᵣ₋₁` presenting a triangular field
model.

## References

* Stacks Project, Algebra, proof of Tag 07BV, and the presentation in Tag 08JZ.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

namespace FieldTheory

/-- The equations `h T - 1, P₀, ..., Pᵣ₋₁` in `d + 1 + r` variables.
The first `d` variables are the transcendence variables, variable `d` is `T`, and
variable `d + 1 + i` is the new variable of `p i`. Its coefficients involve only
preceding variables. -/
noncomputable def triangularFieldModelEquations
    (k : Type u) [CommRing k] (d r : ℕ) (h : MvPolynomial (Fin d) k)
    (p : (i : Fin r) → Polynomial (MvPolynomial (Fin (d + 1 + i.val)) k)) :
    List (MvPolynomial (Fin (d + 1 + r)) k) :=
  (MvPolynomial.rename (fun j : Fin d =>
      (⟨j.val, by omega⟩ : Fin (d + 1 + r))) h *
      MvPolynomial.X ⟨d, by omega⟩ - 1) ::
    List.ofFn (fun i : Fin r =>
      Polynomial.eval₂
        (MvPolynomial.rename (fun j : Fin (d + 1 + i.val) =>
          (⟨j.val, by omega⟩ : Fin (d + 1 + r)))).toRingHom
        (MvPolynomial.X ⟨d + 1 + i.val, by omega⟩) (p i))

/-- The list of triangular field model equations has length `r + 1`: one localization
equation and one equation per tower generator. -/
@[simp] theorem triangularFieldModelEquations_length
    (k : Type u) [CommRing k] (d r : ℕ) (h : MvPolynomial (Fin d) k)
    (p : (i : Fin r) → Polynomial (MvPolynomial (Fin (d + 1 + i.val)) k)) :
    (triangularFieldModelEquations k d r h p).length = r + 1 := by
  simp [triangularFieldModelEquations]

end FieldTheory
