import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Quadratic

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Pencil.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Two relative polynomials over the same open subset of the affine line.
One is counted by ordinary orthogonality, the cubic by a quadratic character. -/
noncomputable section
namespace OGP.Dw
open Rows R40.PAdic R41 Family Finset Polynomial

structure Pencil where
  R : ℤ[X]
  nz : R ≠ 0
  Y : Block R
  E : Block R
  y : Y.odd = false
  e : E.odd = true
  pos : positiveCoeffs R
  py : ∀ j, positiveCoeffs (Y.P.coeff j)
  pe : ∀ j, positiveCoeffs (E.P.coeff j)

namespace Pencil
variable (Z : Pencil) (w : ℕ)

def system : Family where
  G := Option (Option (Fin w))
  I := Option (Fin w)
  gf := inferInstance
  gi := inferInstance
  bf := inferInstance
  bi := inferInstance
  root := none
  R := Z.R
  active
    | none => true
    | some none => true
    | some (some _) => false
  initial := rfl
  pair
    | none => Z.Y
    | some _ => Z.E

theorem good : Good (Z.system w) := by
  refine ⟨Z.pos,?_⟩
  rintro (_|i)
  · exact Z.py
  exact Z.pe

def mult (p : ℕ) : (Z.system w).G → ℕ
  | none => 1
  | some _ => p-1

theorem size : Fintype.card (Z.system w).V = w+1+2*(w+2) := by
  change Fintype.card (Option (Option (Option (Fin w)) ⊕ Option (Fin w) × Bool)) = _
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  omega

variable {p : ℕ} [hp : Fact p.Prime]
theorem units (g : (Z.system w).G) : ‖(Z.mult w p g : ℂ_[p])‖ = 1 := by
  rcases g with _|g
  · change ‖((1:ℕ):ℂ_[p])‖ = 1
    simp
  have h := hp.out.one_lt
  exact cp_unit p (n:=p-1) (by omega) (by omega)

theorem orient : direction (spec (Z.mult w p)) = (-1:ℤ)^w := by
  change -((-1:ℤ)^Fintype.card (Z.system w).V) = _
  rw [size,pow_add,pow_mul,pow_succ]
  simp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def value (s : F) : ℤ :=
  if atS s Z.R = 0 then 0 else (nroots s Z.Y.P:ℤ) * (trace s Z.E.P)^w

def count (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℤ := ∑ s : F, Z.value w s

variable {K : Type} [Field K] (ψ : AddChar F K)
theorem rel_prod (s : F) (two : ringChar F ≠ 2) (h : ψ.IsPrimitive) :
    (∏ i : (Z.system w).I, sectionSum ψ s (((Z.system w).pair i).odd)
      (((Z.system w).pair i).P)) =
    (nroots s Z.Y.P:K) * (Fintype.card F:K) * (-(trace s Z.E.P:K)*gs ψ)^w := by
  change (∏ i : Option (Fin w), _) = _
  rw [Fintype.prod_option]
  change sectionSum ψ s Z.Y.odd Z.Y.P * (∏ _ : Fin w, sectionSum ψ s Z.E.odd Z.E.P) = _
  rw [Z.e,Z.y,false_section _ _ _ h,true_section _ _ _ two,prod_const,card_univ,Fintype.card_fin]

theorem aux_prod (s : F) (two : ringChar F ≠ 2) [CharP F p] :
    (∏ g : (Z.system w).G, linear ψ true (atS s (Family.factor (Z.mult w p) g))) =
    (quad F K (atS s Z.R))^2 * (quad F K (-1) * gs ψ ^ 2) * (quad F K (-1) * gs ψ)^w := by
  have a : ((p-1:ℕ):F) = -1 := by
    rw [Nat.cast_sub hp.out.one_lt.le,Nat.cast_one,CharP.cast_eq_zero,zero_sub]
  have z : ∀ n : ℕ, atS s (C (n:ℤ)) = (n:F) := by
    intro n
    change eval₂ (Int.castRingHom F) s (C (n:ℤ)) = _
    simp only [eval₂_C,Int.coe_castRingHom,Int.cast_natCast]
  change (∏ g : Option (Option (Fin w)), _) = _
  rw [Fintype.prod_option,Fintype.prod_option]
  change linear ψ true (atS s (C ((1:ℕ):ℤ)*Z.R)) *
    (linear ψ true (atS s (C ((p-1:ℕ):ℤ)*Z.R)) *
      ∏ _ : Fin w, linear ψ true (atS s (C ((p-1:ℕ):ℤ)*1))) = _
  simp only [prod_const,card_univ,Fintype.card_fin,true_linear ψ two,map_mul,z,a,
    map_one,Nat.cast_one,one_mul,mul_one]
  ring
end Pencil
end OGP.Dw
