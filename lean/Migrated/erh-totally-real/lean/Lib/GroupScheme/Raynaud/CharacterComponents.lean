import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Schemes in `F`-vector spaces: the character components and the constants `w`

This file formalises the first part of the proof of Théorème 1.4.1 of
M. Raynaud, *Schémas en groupes de type `(p, …, p)`*, Bull. Soc. Math. France 102 (1974),
§1.2, pp. 245–248, formulas (2)–(10 ter), in the affine case.

`F` is a finite field with `q` elements, `D` is a domain in which `q - 1` is invertible, `R` is a
`D`-algebra (hypothesis (★) of the source) and `A` is a commutative `R`-bialgebra carrying
bialgebra endomorphisms `[λ]`, `λ ∈ F`, which satisfy (2) and (3) of the source
(`Raynaud.VectorSpaceAction`).

* `Raynaud.VectorSpaceAction.i χ` is the endomorphism `i_χ` of p. 246; the `i_χ` are orthogonal
  idempotents of sum `1` which preserve the augmentation ideal `I`.
* `Raynaud.VectorSpaceAction.component χ` is `I_χ = i_χ(I)`; `I` is the direct sum of the `I_χ`.
* `Raynaud.VectorSpaceAction.comulComponent`, `mulComponent` are the maps `c_{χ',χ''}`,
  `d_{χ',χ''}` of (4), and `Raynaud.VectorSpaceAction.T` is the composite `d ∘ c_{χ',χ''}`.
* `Raynaud.VectorSpaceAction.act_add_eq` is formula (8).
* `Raynaud.w` is the constant defined by formula (9), and
  `Raynaud.VectorSpaceAction.T_apply_eq_w_smul` says that `T χ₁ χ₂` is multiplication by
  `w χ₁ χ₂` on `I_{χ₁ χ₂}`; `Raynaud.w_eq_jacobiSum`, `Raynaud.w_one_left`, `Raynaud.w_one_right`,
  `Raynaud.w_one_one` are (10), (10 bis), (10 ter).

The value at `0` of a multiplicative character of `F` is `0` in Mathlib, which agrees with the
source, where all the sums are over `F^*`.
-/

open scoped TensorProduct

open Coalgebra

namespace Raynaud

/-- The structure of scheme in `F`-vector spaces on the affine group scheme of bialgebra `A`
(Raynaud, p. 245): bialgebra endomorphisms `[λ]`, `λ ∈ F`, with `[1] = id`, the conditions (2)
and (3) of the source, and `[0]` the zero endomorphism of the group scheme (the unit composed
with the counit; for a group scheme this last condition follows from (3)). -/
structure VectorSpaceAction (F R A : Type*) [Field F] [CommRing R] [CommRing A]
    [Bialgebra R A] where
  /-- The bialgebra endomorphism `[λ]` of `A`. -/
  act : F → (A →ₐc[R] A)
  /-- The endomorphism `[1]` is the identity. -/
  act_one : act 1 = BialgHom.id R A
  /-- Formula (2) of the source: `[λ] ∘ [μ] = [λ μ]`. -/
  act_mul : ∀ l m : F, act (l * m) = (act l).comp (act m)
  /-- Formula (3) of the source: `d ∘ ([λ] ⊗ [μ]) ∘ c = [λ + μ]`. -/
  act_add : ∀ l m : F, LinearMap.mul' R A ∘ₗ
    TensorProduct.map (act l : A →ₗ[R] A) (act m : A →ₗ[R] A) ∘ₗ comul = (act (l + m) : A →ₗ[R] A)
  /-- The endomorphism `[0]` is the unit composed with the counit. -/
  act_zero : (act 0 : A →ₗ[R] A) = Algebra.linearMap R A ∘ₗ counit

/-! ### Characters of `F^*` with values in `D` -/

section Characters

variable (F D : Type*) [Field F] [Fintype F] [DecidableEq F] [CommRing D]

/-- The inverse of `q - 1` in `D` (it is `0` if `q - 1` is not invertible). -/
noncomputable def qinv : D := Ring.inverse ((Fintype.card F : D) - 1)

omit [Field F] [DecidableEq F] in
/-- The element `qinv` is the inverse of `q - 1`. -/
lemma qinv_mul (hq : IsUnit ((Fintype.card F : D) - 1)) :
    qinv F D * ((Fintype.card F : D) - 1) = 1 :=
  Ring.inverse_mul_cancel _ hq

/-- The group `F^*` has `q - 1` elements. -/
lemma card_units_cast : ((Fintype.card Fˣ : ℕ) : D) = (Fintype.card F : D) - 1 := by
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

variable {F D}

/-- A sum over `F^*` of a function vanishing at `0` is the sum over `F`. -/
lemma sum_units_eq_sum {M : Type*} [AddCommMonoid M] (f : F → M) (h0 : f 0 = 0) :
    ∑ u : Fˣ, f u = ∑ x : F, f x := by
  have h : ∑ x : F, f x = ∑ x : {x : F // x ≠ 0}, f x := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ (0 : F))) (by simp) f]
    refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
    rintro rfl
    exact hx h0
  rw [h]
  exact Fintype.sum_equiv unitsEquivNeZero _ _ fun u => rfl

omit [Fintype F] [DecidableEq F] in
/-- The values of a character and of its inverse at an element of `F^*` are inverse. -/
lemma inv_mul_apply (χ : MulChar F D) (u : Fˣ) : χ⁻¹ u * χ u = 1 := by
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]

omit [Fintype F] [DecidableEq F] in
/-- The value of a character at the inverse is the value of the inverse character. -/
lemma apply_units_inv (χ : MulChar F D) (u : Fˣ) : χ ((u⁻¹ : Fˣ) : F) = χ⁻¹ u := by
  rw [MulChar.inv_apply', Units.val_inv_eq_inv_val]

omit [Fintype F] [DecidableEq F] in
/-- A character vanishes at `0`. -/
lemma apply_zero (χ : MulChar F D) : χ 0 = 0 :=
  χ.map_nonunit not_isUnit_zero

variable [IsDomain D]

open Classical in
/-- First orthogonality relation: the sum over `F^*` of the values of a character is `q - 1`
for the trivial character and `0` otherwise. -/
lemma sum_units_apply (χ : MulChar F D) :
    ∑ u : Fˣ, χ u = if χ = 1 then (Fintype.card F : D) - 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_units_cast F D
  · obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp h
    refine eq_zero_of_mul_eq_self_left hb ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun u => by
      rw [Equiv.coe_mulLeft, Units.val_mul, map_mul]

/-- Second orthogonality relation: when `D` contains a primitive `(q - 1)`-th root of unity,
the sum over all characters `χ` of `χ(u)` is `q - 1` for `u = 1` and `0` otherwise. -/
lemma sum_chars_apply [Fintype (MulChar F D)] {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) (u : Fˣ) :
    ∑ χ : MulChar F D, χ u = if u = 1 then (Fintype.card F : D) - 1 else 0 := by
  have hexp : Monoid.exponent Fˣ = Fintype.card F - 1 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_units]
  have : HasEnoughRootsOfUnity D (Monoid.exponent Fˣ) :=
    ⟨⟨ζ, hexp ▸ hζ⟩, rootsOfUnity.isCyclic D _⟩
  split_ifs with h
  · subst h
    simp only [Units.val_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← card_units_cast F D, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F D]
  · obtain ⟨χ₀, hχ₀⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F D
      (a := (u : F)) (by simpa using h)
    refine eq_zero_of_mul_eq_self_left hχ₀ ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ => by
      rw [Equiv.coe_mulLeft, MulChar.mul_apply]

omit [IsDomain D] in
/-- The left side of formula (9) of the source: the sum over `λ, μ ∈ F^*` of
`χ₁⁻¹(λ) χ₂⁻¹(μ) (χ₁ χ₂)(λ + μ)` is `q - 1` times the sum over `u + v = 1` of
`χ₁⁻¹(u) χ₂⁻¹(v)` (substitution `λ = ν u`, `μ = ν v` of p. 248). -/
lemma sum_sum_add (χ₁ χ₂ : MulChar F D) :
    ∑ l : Fˣ, ∑ m : Fˣ, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) ((l : F) + m) =
      ((Fintype.card F : D) - 1) * ∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (1 - u) := by
  calc ∑ l : Fˣ, ∑ m : Fˣ, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) ((l : F) + m)
      = ∑ l : F, ∑ m : F, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) (l + m) := by
        rw [← sum_units_eq_sum (fun l : F => ∑ m : F, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) (l + m))
          (by simp [apply_zero])]
        refine Finset.sum_congr rfl fun l _ => ?_
        exact sum_units_eq_sum (fun m : F => χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) (l + m))
          (by simp [apply_zero])
    _ = ∑ l : F, ∑ n : F, χ₁⁻¹ l * χ₂⁻¹ (n - l) * (χ₁ * χ₂) n := by
        refine Finset.sum_congr rfl fun l _ => ?_
        exact Fintype.sum_equiv (Equiv.addLeft l) _ _ fun m => by
          rw [Equiv.coe_addLeft, add_sub_cancel_left]
    _ = ∑ n : F, ∑ l : F, χ₁⁻¹ l * χ₂⁻¹ (n - l) * (χ₁ * χ₂) n := Finset.sum_comm
    _ = ∑ n : Fˣ, ∑ l : F, χ₁⁻¹ l * χ₂⁻¹ ((n : F) - l) * (χ₁ * χ₂) n :=
        (sum_units_eq_sum (fun n : F => ∑ l : F, χ₁⁻¹ l * χ₂⁻¹ (n - l) * (χ₁ * χ₂) n)
          (by simp [apply_zero])).symm
    _ = ∑ _n : Fˣ, ∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (1 - u) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        refine (Fintype.sum_equiv (Equiv.mulLeft₀ (n : F) n.ne_zero) _ _ fun u => ?_).symm
        have e : (n : F) - n * u = n * (1 - u) := by ring
        rw [Equiv.mulLeft₀_apply, e, map_mul, map_mul, MulChar.mul_apply]
        linear_combination (-(χ₁⁻¹ u * χ₂⁻¹ (1 - u) * χ₂⁻¹ n * χ₂ n)) * inv_mul_apply χ₁ n +
          (-(χ₁⁻¹ u * χ₂⁻¹ (1 - u))) * inv_mul_apply χ₂ n
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_cast F D]

omit [IsDomain D] in
/-- The first of the two sums on the right side of the display before (9): the sum over
`λ, μ ∈ F^*` of `χ₁⁻¹(λ) χ₂⁻¹(μ) (χ₁ χ₂)(λ) = χ₂(λ μ⁻¹)` is `q - 1` times the sum of `χ₂`. -/
lemma sum_sum_left (χ₁ χ₂ : MulChar F D) :
    ∑ l : Fˣ, ∑ m : Fˣ, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) l =
      ((Fintype.card F : D) - 1) * ∑ g : Fˣ, χ₂ g := by
  rw [Finset.sum_comm]
  have h : ∀ m : Fˣ, ∑ l : Fˣ, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) l = ∑ g : Fˣ, χ₂ g := fun m =>
    Fintype.sum_equiv (Equiv.mulRight m⁻¹) _ _ fun l => by
      rw [Equiv.coe_mulRight, Units.val_mul, map_mul, apply_units_inv, MulChar.mul_apply]
      linear_combination (χ₂⁻¹ m * χ₂ l) * inv_mul_apply χ₁ l
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_cast F D]

omit [IsDomain D] in
/-- The second of the two sums on the right side of the display before (9): the sum over
`λ, μ ∈ F^*` of `χ₁⁻¹(λ) χ₂⁻¹(μ) (χ₁ χ₂)(μ) = χ₁(μ λ⁻¹)` is `q - 1` times the sum of `χ₁`. -/
lemma sum_sum_right (χ₁ χ₂ : MulChar F D) :
    ∑ l : Fˣ, ∑ m : Fˣ, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) m =
      ((Fintype.card F : D) - 1) * ∑ g : Fˣ, χ₁ g := by
  have h : ∀ l : Fˣ, ∑ m : Fˣ, χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) m = ∑ g : Fˣ, χ₁ g := fun l =>
    Fintype.sum_equiv (Equiv.mulRight l⁻¹) _ _ fun m => by
      rw [Equiv.coe_mulRight, Units.val_mul, map_mul, apply_units_inv, MulChar.mul_apply]
      linear_combination (χ₁⁻¹ l * χ₁ m) * inv_mul_apply χ₂ m
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_cast F D]

/-! ### The constants `w` : formulas (9), (10), (10 bis), (10 ter) -/

/-- The constant `w_{χ₁,χ₂}` of the source, defined by formula (9):
`(q - 1) w_{χ₁,χ₂} = ∑_{u + v = 1} χ₁⁻¹(u) χ₂⁻¹(v) - ∑_{g ∈ F^*} (χ₁(g) + χ₂(g))`. -/
noncomputable def w (χ₁ χ₂ : MulChar F D) : D :=
  qinv F D * (∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (1 - u) - ∑ g : Fˣ, (χ₁ g + χ₂ g))

omit [IsDomain D] in
/-- Formula (9) of the source. -/
theorem sub_one_mul_w (hq : IsUnit ((Fintype.card F : D) - 1)) (χ₁ χ₂ : MulChar F D) :
    ((Fintype.card F : D) - 1) * w χ₁ χ₂ =
      ∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (1 - u) - ∑ g : Fˣ, (χ₁ g + χ₂ g) := by
  rw [w, ← mul_assoc, mul_comm _ (qinv F D), qinv_mul F D hq, one_mul]

omit [IsDomain D] in
/-- The constant `w` in terms of the Jacobi sum of Mathlib (the sum over `u + v = 1`). -/
lemma w_eq (χ₁ χ₂ : MulChar F D) :
    w χ₁ χ₂ = qinv F D * (jacobiSum χ₁⁻¹ χ₂⁻¹ - ∑ g : Fˣ, (χ₁ g + χ₂ g)) :=
  rfl

omit [IsDomain D] in
/-- The sum which is computed in the proof of formula (9): the sum over `λ, μ ∈ F^*` of
`(q-1)⁻¹ χ₁⁻¹(λ) (q-1)⁻¹ χ₂⁻¹(μ) (χ(λ + μ) - χ(λ) - χ(μ))`, where `χ = χ₁ χ₂`, is `w χ₁ χ₂`. -/
lemma sum_sum_eq_w (hq : IsUnit ((Fintype.card F : D) - 1)) (χ₁ χ₂ : MulChar F D) :
    ∑ l : Fˣ, ∑ m : Fˣ, qinv F D * χ₁⁻¹ l * (qinv F D * χ₂⁻¹ m) *
      ((χ₁ * χ₂) ((l : F) + m) - (χ₁ * χ₂) l - (χ₁ * χ₂) m) = w χ₁ χ₂ := by
  have e : ∀ l m : Fˣ, qinv F D * χ₁⁻¹ l * (qinv F D * χ₂⁻¹ m) *
      ((χ₁ * χ₂) ((l : F) + m) - (χ₁ * χ₂) l - (χ₁ * χ₂) m) =
      qinv F D * qinv F D * (χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) ((l : F) + m)) -
      qinv F D * qinv F D * (χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) l) -
      qinv F D * qinv F D * (χ₁⁻¹ l * χ₂⁻¹ m * (χ₁ * χ₂) m) := fun l m => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sum_add, sum_sum_left,
    sum_sum_right, w, Finset.sum_add_distrib]
  linear_combination (qinv F D * ∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (1 - u) - qinv F D * ∑ g : Fˣ, χ₂ g -
    qinv F D * ∑ g : Fˣ, χ₁ g) * qinv_mul F D hq

/-- Formula (10) of the source, first line: if `χ₁` and `χ₂` are not trivial, then
`w_{χ₁,χ₂}` is `(q - 1)⁻¹` times the sum over `u + v = 1` of `χ₁⁻¹(u) χ₂⁻¹(v)`, which is the
Jacobi sum of Mathlib. -/
theorem w_eq_jacobiSum {χ₁ χ₂ : MulChar F D} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) :
    w χ₁ χ₂ = qinv F D * jacobiSum χ₁⁻¹ χ₂⁻¹ := by
  rw [w_eq, Finset.sum_add_distrib, sum_units_apply, sum_units_apply, ite_eq_right h₁,
    ite_eq_right h₂, add_zero, sub_zero]

omit [IsDomain D] [DecidableEq F] in
/-- The Jacobi sum of the source (the sum over `u + v + 1 = 0`, as in Weil's paper cited
there) is `(χ₁ χ₂)(-1)` times the Jacobi sum of Mathlib (the sum over `u + v = 1`). -/
lemma neg_one_mul_sum_eq_jacobiSum (χ₁ χ₂ : MulChar F D) :
    (χ₁ * χ₂) (-1) * ∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (-1 - u) = jacobiSum χ₁⁻¹ χ₂⁻¹ := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.neg F) _ _ fun u => ?_
  have e₁ : -u = (-1) * u := by ring
  have e₂ : -1 - u = (-1) * (1 + u) := by ring
  have h₁ := inv_mul_apply χ₁ (-1)
  have h₂ := inv_mul_apply χ₂ (-1)
  rw [Units.val_neg, Units.val_one] at h₁ h₂
  have h₃ : χ₁ (-1) * χ₁ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  rw [Equiv.neg_apply, sub_neg_eq_add, e₂, e₁, map_mul, map_mul, MulChar.mul_apply]
  linear_combination (χ₁ (-1) * χ₁⁻¹ u * χ₂⁻¹ (1 + u)) * h₂ -
    (χ₁⁻¹ u * χ₂⁻¹ (1 + u) * χ₁ (-1)) * h₁ + (χ₁⁻¹ u * χ₂⁻¹ (1 + u) * χ₁⁻¹ (-1)) * h₃

/-- Formula (10) of the source, as printed: if `χ₁` and `χ₂` are not trivial, then
`w_{χ₁,χ₂} = (χ₁ χ₂)(-1) j(χ₁⁻¹, χ₂⁻¹) / (q - 1)`, where `j(χ', χ'')` is the sum over
`u + v + 1 = 0` of `χ'(u) χ''(v)`. -/
theorem w_eq_neg_one_mul {χ₁ χ₂ : MulChar F D} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) :
    w χ₁ χ₂ = qinv F D * ((χ₁ * χ₂) (-1) * ∑ u : F, χ₁⁻¹ u * χ₂⁻¹ (-1 - u)) := by
  rw [w_eq_jacobiSum h₁ h₂, neg_one_mul_sum_eq_jacobiSum]

/-- Formula (10 bis) of the source: `w_{1,χ} = -q/(q - 1)` for `χ ≠ 1`. -/
theorem w_one_left {χ : MulChar F D} (h : χ ≠ 1) :
    w 1 χ = -((Fintype.card F : D) * qinv F D) := by
  rw [w_eq, inv_one, jacobiSum_one_nontrivial (inv_ne_one.mpr h), Finset.sum_add_distrib,
    sum_units_apply, sum_units_apply, ite_eq_left rfl, ite_eq_right h]
  ring

/-- Formula (10 bis) of the source: `w_{χ,1} = -q/(q - 1)` for `χ ≠ 1`. -/
theorem w_one_right {χ : MulChar F D} (h : χ ≠ 1) :
    w χ 1 = -((Fintype.card F : D) * qinv F D) := by
  rw [w_eq, inv_one, jacobiSum_comm, jacobiSum_one_nontrivial (inv_ne_one.mpr h),
    Finset.sum_add_distrib, sum_units_apply, sum_units_apply, ite_eq_left rfl, ite_eq_right h]
  ring

/-- Formula (10 ter) of the source: `w_{1,1} = -q/(q - 1)`. -/
theorem w_one_one : w (1 : MulChar F D) 1 = -((Fintype.card F : D) * qinv F D) := by
  rw [w_eq, inv_one, jacobiSum_one_one, Finset.sum_add_distrib, sum_units_apply, ite_eq_left rfl]
  ring

end Characters

/-! ### Modules over a `D`-algebra -/

section Module

variable {F D R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing D] [IsDomain D]
  [CommRing R] [Algebra D R]

local notation "ι" => algebraMap D R

open Classical in
/-- In an `R`-module, the average over `λ ∈ F^*` of `χ⁻¹(λ) ψ(λ) x` is `x` if `χ = ψ` and `0`
otherwise. -/
lemma smul_sum_smul_smul {M : Type*} [AddCommGroup M] [Module R M]
    (hq : IsUnit ((Fintype.card F : D) - 1)) (χ ψ : MulChar F D) (x : M) :
    ι (qinv F D) • ∑ l : Fˣ, ι (χ⁻¹ l) • ι (ψ l) • x = if χ = ψ then x else 0 := by
  have h : ∑ l : Fˣ, χ⁻¹ l * ψ l = if χ = ψ then (Fintype.card F : D) - 1 else 0 := by
    have h' := sum_units_apply (χ⁻¹ * ψ)
    simp only [MulChar.mul_apply, inv_mul_eq_one] at h'
    exact h'
  have h' : ∑ l : Fˣ, ι (χ⁻¹ l) • ι (ψ l) • x = ι (∑ l : Fˣ, χ⁻¹ l * ψ l) • x := by
    simp only [smul_smul, ← map_mul, ← Finset.sum_smul, ← map_sum]
  rw [h', h, smul_smul, ← map_mul]
  split_ifs
  · rw [qinv_mul F D hq, map_one, one_smul]
  · rw [mul_zero, map_zero, zero_smul]

/-- An element of an `R`-module on which two different characters of `F^*` act in the same way
is zero. -/
lemma eq_zero_of_smul_eq_smul {M : Type*} [AddCommGroup M] [Module R M]
    (hq : IsUnit ((Fintype.card F : D) - 1)) {χ ψ : MulChar F D} (hne : χ ≠ ψ) {x : M}
    (h : ∀ l : Fˣ, ι (χ l) • x = ι (ψ l) • x) : x = 0 := by
  have h₁ := smul_sum_smul_smul (R := R) hq χ χ x
  have h₂ := smul_sum_smul_smul (R := R) hq χ ψ x
  rw [ite_eq_left rfl] at h₁
  simp only [h] at h₁
  rw [ite_eq_right hne] at h₂
  exact h₁.symm.trans h₂

end Module

/-! ### The idempotents `i_χ` and the components `I_χ` (p. 246) -/

/-- A tensor product of two linear combinations of linear maps is the linear combination of the
tensor products. -/
lemma map_sum_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {ι₁ ι₂ : Type*}
    (s : Finset ι₁) (t : Finset ι₂) (r : ι₁ → R) (r' : ι₂ → R) (f : ι₁ → A →ₗ[R] A)
    (g : ι₂ → A →ₗ[R] A) :
    TensorProduct.map (∑ i ∈ s, r i • f i) (∑ j ∈ t, r' j • g j) =
      ∑ i ∈ s, ∑ j ∈ t, (r i * r' j) • TensorProduct.map (f i) (g j) := by
  simp only [← TensorProduct.mapBilinear_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

section Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The augmentation ideal `I` of the bialgebra `A`, as a submodule: the kernel of the counit. -/
def augmentation : Submodule R A := LinearMap.ker (counit : A →ₗ[R] R)

/-- The projection `a ↦ a - ε(a)` of `A` onto its augmentation ideal, along the constants. -/
def aug : A →ₗ[R] A := LinearMap.id - Algebra.linearMap R A ∘ₗ counit

variable {R A}

/-- An element is in the augmentation ideal if and only if its counit is zero. -/
lemma mem_augmentation {a : A} : a ∈ augmentation R A ↔ counit (R := R) a = 0 :=
  LinearMap.mem_ker

/-- The value of the projection onto the augmentation ideal. -/
lemma aug_apply (a : A) : aug R A a = a - algebraMap R A (counit a) :=
  rfl

/-- The projection `aug` takes its values in the augmentation ideal. -/
lemma aug_mem (a : A) : aug R A a ∈ augmentation R A := by
  rw [mem_augmentation, aug_apply, map_sub, Bialgebra.counit_algebraMap, sub_self]

/-- The projection `aug` is the identity on the augmentation ideal. -/
lemma aug_of_mem {a : A} (ha : a ∈ augmentation R A) : aug R A a = a := by
  rw [aug_apply, mem_augmentation.1 ha, map_zero, sub_zero]

/-- By the counit axiom, `(f ⊗ η ε)(c a) = f a ⊗ 1`. -/
lemma map_unit_counit_right (f : A →ₗ[R] A) (a : A) :
    TensorProduct.map f (Algebra.linearMap R A ∘ₗ counit) (comul a) = f a ⊗ₜ[R] 1 := by
  have h : TensorProduct.map f (Algebra.linearMap R A ∘ₗ counit) =
      TensorProduct.map f (Algebra.linearMap R A) ∘ₗ (counit : A →ₗ[R] R).lTensor A := by
    rw [LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.comp_id]
  rw [h, LinearMap.comp_apply, lTensor_counit_comul, TensorProduct.map_tmul,
    Algebra.linearMap_apply, map_one]

/-- By the counit axiom, `(η ε ⊗ f)(c a) = 1 ⊗ f a`. -/
lemma map_unit_counit_left (f : A →ₗ[R] A) (a : A) :
    TensorProduct.map (Algebra.linearMap R A ∘ₗ counit) f (comul a) = 1 ⊗ₜ[R] f a := by
  have h : TensorProduct.map (Algebra.linearMap R A ∘ₗ counit) f =
      TensorProduct.map (Algebra.linearMap R A) f ∘ₗ (counit : A →ₗ[R] R).rTensor A := by
    rw [LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.comp_id]
  rw [h, LinearMap.comp_apply, rTensor_counit_comul, TensorProduct.map_tmul,
    Algebra.linearMap_apply, map_one]

end Bialgebra

namespace VectorSpaceAction

variable {F D R A : Type*} [Field F] [CommRing D] [CommRing R] [Algebra D R] [CommRing A]
  [Bialgebra R A] (V : VectorSpaceAction F R A)

local notation "ι" => algebraMap D R

/-- The endomorphism `[λ]`, as an `R`-linear map. -/
def lin (l : F) : A →ₗ[R] A := (V.act l : A →ₗ[R] A)

/-- The linear map `lin λ` is `[λ]`. -/
@[simp]
lemma lin_apply (l : F) (a : A) : V.lin l a = V.act l a :=
  rfl

/-- The endomorphism `[1]` is the identity. -/
lemma act_one_apply (a : A) : V.act 1 a = a := by
  rw [V.act_one]
  rfl

/-- Formula (2) of the source, on elements. -/
lemma act_mul_apply (l m : F) (a : A) : V.act (l * m) a = V.act l (V.act m a) := by
  rw [V.act_mul]
  rfl

/-- Formula (3) of the source, on elements. -/
lemma act_add_apply (l m : F) (a : A) :
    LinearMap.mul' R A (TensorProduct.map (V.lin l) (V.lin m) (comul a)) = V.act (l + m) a :=
  LinearMap.congr_fun (V.act_add l m) a

/-- The endomorphism `[0]` is the unit composed with the counit. -/
lemma act_zero_apply (a : A) : V.act 0 a = algebraMap R A (counit a) :=
  LinearMap.congr_fun V.act_zero a

/-- The endomorphism `[λ]` commutes with the counit. -/
lemma counit_act (l : F) (a : A) : counit (R := R) (V.act l a) = counit a :=
  CoalgHomClass.counit_comp_apply (V.act l) a

/-- The endomorphism `[λ]` commutes with the comultiplication. -/
lemma comul_act (l : F) (a : A) :
    comul (R := R) (V.act l a) = TensorProduct.map (V.lin l) (V.lin l) (comul a) :=
  (CoalgHomClass.map_comp_comul_apply (V.act l) a).symm

/-- The endomorphism `[λ]` is `R`-linear. -/
lemma act_smul (l : F) (r : R) (a : A) : V.act l (r • a) = r • V.act l a :=
  map_smul (V.act l) r a

/-- The endomorphism `[λ]` fixes the constants. -/
lemma act_algebraMap (l : F) (r : R) : V.act l (algebraMap R A r) = algebraMap R A r :=
  AlgHomClass.commutes (V.act l) r

/-- The endomorphism `[λ]` commutes with the projection onto the augmentation ideal. -/
lemma act_aug (l : F) (a : A) : V.act l (aug R A a) = aug R A (V.act l a) := by
  rw [aug_apply, aug_apply, map_sub, act_algebraMap, counit_act]

/-- A consequence of formula (3) of the source and of the counit axioms: for all `a`,
`d (([λ] ⊗ [μ]) (c a - a ⊗ 1 - 1 ⊗ a + ε(a) 1 ⊗ 1)) = [λ + μ] a - [λ] a - [μ] a + ε(a)`. -/
lemma mul_map_aug (l m : F) (a : A) :
    LinearMap.mul' R A (TensorProduct.map (V.lin l ∘ₗ aug R A) (V.lin m ∘ₗ aug R A) (comul a)) =
      V.act (l + m) a - V.act l a - V.act m a + algebraMap R A (counit a) := by
  have h : ∀ l : F, V.lin l ∘ₗ aug R A = V.lin l - Algebra.linearMap R A ∘ₗ counit := by
    intro l
    ext b
    simp only [LinearMap.comp_apply, lin_apply, LinearMap.sub_apply, Algebra.linearMap_apply,
      aug_apply, map_sub, act_algebraMap]
  have h' : TensorProduct.map (V.lin l - Algebra.linearMap R A ∘ₗ counit)
      (V.lin m - Algebra.linearMap R A ∘ₗ counit) =
      TensorProduct.map (V.lin l) (V.lin m) -
      TensorProduct.map (V.lin l) (Algebra.linearMap R A ∘ₗ counit) -
      (TensorProduct.map (Algebra.linearMap R A ∘ₗ counit) (V.lin m) -
      TensorProduct.map (Algebra.linearMap R A ∘ₗ counit) (Algebra.linearMap R A ∘ₗ counit)) := by
    simp only [← TensorProduct.mapBilinear_apply, map_sub, LinearMap.sub_apply]
    abel
  rw [h l, h m, h']
  simp only [LinearMap.sub_apply, map_sub, V.act_add_apply, map_unit_counit_right,
    map_unit_counit_left, LinearMap.mul'_apply, mul_one, one_mul, lin_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply]
  ring

variable [Fintype F] [DecidableEq F]

/-- The endomorphism `i_χ = (q - 1)⁻¹ ∑_{λ ∈ F^*} χ⁻¹(λ) [λ]` of the `R`-module `A`
(Raynaud, p. 246). -/
noncomputable def i (χ : MulChar F D) : A →ₗ[R] A :=
  ι (qinv F D) • ∑ l : Fˣ, ι (χ⁻¹ l) • V.lin l

/-- The value of `i_χ` on an element. -/
lemma i_apply (χ : MulChar F D) (a : A) :
    V.i χ a = ι (qinv F D) • ∑ l : Fˣ, ι (χ⁻¹ l) • V.act l a := by
  simp only [i, LinearMap.smul_apply, LinearMap.sum_apply, lin_apply]

/-- The endomorphism `[λ]`, `λ ∈ F^*`, acts on the image of `i_χ` by `χ(λ)`. -/
lemma act_i (χ : MulChar F D) (m : Fˣ) (a : A) : V.act m (V.i χ a) = ι (χ m) • V.i χ a := by
  rw [i_apply, V.act_smul, map_sum, smul_comm (ι (χ m))]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft m) _ _ fun l => ?_
  rw [Equiv.coe_mulLeft, Units.val_mul, V.act_mul_apply, V.act_smul, smul_smul, ← map_mul,
    map_mul χ⁻¹, ← mul_assoc, mul_comm (χ m), inv_mul_apply, one_mul]

/-- The endomorphisms `i_χ` commute with every `[λ]`, `λ ∈ F`. -/
lemma act_i_comm (χ : MulChar F D) (l : F) (a : A) : V.act l (V.i χ a) = V.i χ (V.act l a) := by
  rw [i_apply, i_apply, V.act_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [V.act_smul, ← V.act_mul_apply, ← V.act_mul_apply, mul_comm]

/-- The endomorphisms `i_χ` commute with every `[λ]`, as linear maps. -/
theorem lin_comp_i (χ : MulChar F D) (l : F) : V.lin l ∘ₗ V.i χ = V.i χ ∘ₗ V.lin l :=
  LinearMap.ext fun a => V.act_i_comm χ l a

/-- The endomorphisms `i_χ` preserve the augmentation ideal `I` (Raynaud, p. 246). -/
theorem i_mem_augmentation (χ : MulChar F D) {a : A} (ha : a ∈ augmentation R A) :
    V.i χ a ∈ augmentation R A := by
  rw [mem_augmentation] at ha ⊢
  simp only [i_apply, map_smul, map_sum, counit_act, ha, smul_zero, Finset.sum_const_zero]

variable [IsDomain D]

open Classical in
/-- If `[λ]` acts on `a` by `ψ(λ)` for all `λ ∈ F^*`, then `i_χ a` is `a` for `χ = ψ` and `0`
otherwise. -/
lemma i_apply_of_act (hq : IsUnit ((Fintype.card F : D) - 1)) (χ : MulChar F D)
    {ψ : MulChar F D} {a : A} (h : ∀ l : Fˣ, V.act l a = ι (ψ l) • a) :
    V.i χ a = if χ = ψ then a else 0 := by
  rw [i_apply]
  simp only [h]
  exact smul_sum_smul_smul hq χ ψ a

open Classical in
/-- The `i_χ` are orthogonal idempotents, on elements (Raynaud, p. 246). -/
lemma i_i (hq : IsUnit ((Fintype.card F : D) - 1)) (χ ψ : MulChar F D) (a : A) :
    V.i χ (V.i ψ a) = if χ = ψ then V.i ψ a else 0 :=
  V.i_apply_of_act hq χ fun l => V.act_i ψ l a

/-- The `i_χ` are idempotents (Raynaud, p. 246). -/
theorem i_comp_i_self (hq : IsUnit ((Fintype.card F : D) - 1)) (χ : MulChar F D) :
    V.i χ ∘ₗ V.i χ = V.i χ :=
  LinearMap.ext fun a => by rw [LinearMap.comp_apply, V.i_i hq, ite_eq_left rfl]

/-- The `i_χ` are orthogonal (Raynaud, p. 246). -/
theorem i_comp_i_of_ne (hq : IsUnit ((Fintype.card F : D) - 1)) {χ ψ : MulChar F D}
    (h : χ ≠ ψ) : V.i χ ∘ₗ V.i ψ = 0 :=
  LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, V.i_i hq, ite_eq_right h, LinearMap.zero_apply]

/-- The sum of the `i_χ` over all the characters of `F^*` is the identity, on elements
(Raynaud, p. 246). -/
lemma sum_i_apply [Fintype (MulChar F D)] (hq : IsUnit ((Fintype.card F : D) - 1)) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) (a : A) :
    ∑ χ : MulChar F D, V.i χ a = a := by
  have key : ∀ l : Fˣ, ∑ χ : MulChar F D, ι (χ⁻¹ l) • V.act l a =
      ι (if l = 1 then (Fintype.card F : D) - 1 else 0) • V.act l a := by
    intro l
    rw [← Finset.sum_smul, ← map_sum]
    congr 2
    have h := sum_chars_apply hζ l⁻¹
    simp only [apply_units_inv, inv_eq_one] at h
    exact h
  simp only [i_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [key]
  rw [Finset.sum_eq_single 1 (fun l _ hl => by rw [ite_eq_right hl, map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, Units.val_one, V.act_one_apply,
    smul_smul, ← map_mul, qinv_mul F D hq, map_one, one_smul]

/-- The sum of the `i_χ` over all the characters of `F^*` is the identity (Raynaud, p. 246). -/
theorem sum_i [Fintype (MulChar F D)] (hq : IsUnit ((Fintype.card F : D) - 1)) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) :
    ∑ χ : MulChar F D, V.i χ = (LinearMap.id : A →ₗ[R] A) :=
  LinearMap.ext fun a => by
    rw [LinearMap.sum_apply, V.sum_i_apply hq hζ, LinearMap.id_apply]

/-- The component `I_χ = i_χ(I)` of the augmentation ideal (Raynaud, p. 246). -/
noncomputable def component (χ : MulChar F D) : Submodule R A :=
  (augmentation R A).map (V.i χ)

/-- The component `I_χ` is the set of the `a ∈ I` such that `[λ] a = χ(λ) a` for all
`λ ∈ F^*` (Raynaud, p. 246). -/
theorem mem_component_iff (hq : IsUnit ((Fintype.card F : D) - 1)) {χ : MulChar F D} {a : A} :
    a ∈ V.component χ ↔ a ∈ augmentation R A ∧ ∀ l : Fˣ, V.act l a = ι (χ l) • a := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨V.i_mem_augmentation χ hb, fun l => V.act_i χ l b⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨a, h₁, by rw [V.i_apply_of_act hq χ h₂, ite_eq_left rfl]⟩

/-- The component `I_χ` is contained in the augmentation ideal. -/
lemma component_le (hq : IsUnit ((Fintype.card F : D) - 1)) (χ : MulChar F D) :
    V.component χ ≤ augmentation R A :=
  fun _ ha => ((V.mem_component_iff hq).1 ha).1

open Classical in
/-- On `I_ψ`, the endomorphism `i_χ` is the identity for `χ = ψ` and zero otherwise. -/
lemma i_apply_of_mem (hq : IsUnit ((Fintype.card F : D) - 1)) (χ : MulChar F D)
    {ψ : MulChar F D} {a : A} (ha : a ∈ V.component ψ) : V.i χ a = if χ = ψ then a else 0 :=
  V.i_apply_of_act hq χ ((V.mem_component_iff hq).1 ha).2

/-- On `I_χ`, the endomorphism `[λ]` is the multiplication by `χ(λ)`, for all `λ ∈ F`
(with `χ(0) = 0`). -/
lemma act_apply_of_mem (hq : IsUnit ((Fintype.card F : D) - 1)) {χ : MulChar F D} {a : A}
    (ha : a ∈ V.component χ) (l : F) : V.act l a = ι (χ l) • a := by
  by_cases hl : l = 0
  · subst hl
    rw [act_zero_apply, mem_augmentation.1 (V.component_le hq χ ha), apply_zero, map_zero,
      map_zero, zero_smul]
  · exact ((V.mem_component_iff hq).1 ha).2 (Units.mk0 l hl)

/-- The components `I_χ` are independent: first half of the decomposition `I = ⊕ I_χ`
(Raynaud, p. 246). -/
theorem iSupIndep_component (hq : IsUnit ((Fintype.card F : D) - 1)) :
    iSupIndep fun χ : MulChar F D => V.component χ := by
  intro χ
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h₁ : V.i χ x = x := by rw [V.i_apply_of_mem hq χ hx, ite_eq_left rfl]
  have h₂ : (⨆ ψ, ⨆ (_ : ψ ≠ χ), V.component ψ) ≤ LinearMap.ker (V.i χ) :=
    iSup₂_le fun ψ hψ y hy => by
      rw [LinearMap.mem_ker, V.i_apply_of_mem hq χ hy, ite_eq_right (Ne.symm hψ)]
  rw [← h₁]
  exact h₂ hx'

/-- The augmentation ideal is the sum of the components `I_χ`: second half of the
decomposition `I = ⊕ I_χ` (Raynaud, p. 246). -/
theorem iSup_component [Fintype (MulChar F D)] (hq : IsUnit ((Fintype.card F : D) - 1))
    {ζ : D} (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) :
    ⨆ χ : MulChar F D, V.component χ = augmentation R A := by
  apply le_antisymm
  · exact iSup_le fun χ => V.component_le hq χ
  · intro a ha
    rw [← V.sum_i_apply hq hζ a]
    exact Submodule.sum_mem _ fun χ _ =>
      Submodule.mem_iSup_of_mem χ (Submodule.mem_map_of_mem ha)

/-! ### The graded structure: formulas (4) -/

/-- The bialgebra is graded for the multiplication: the product of an element of `I_χ'` and an
element of `I_χ''` is in `I_{χ' χ''}` (Raynaud, p. 246). -/
theorem mul_mem_component (hq : IsUnit ((Fintype.card F : D) - 1)) {χ' χ'' : MulChar F D}
    {a b : A} (ha : a ∈ V.component χ') (hb : b ∈ V.component χ'') :
    a * b ∈ V.component (χ' * χ'') := by
  rw [mem_component_iff V hq] at ha hb ⊢
  refine ⟨?_, fun l => ?_⟩
  · rw [mem_augmentation, Bialgebra.counit_mul, mem_augmentation.1 ha.1, zero_mul]
  · rw [map_mul, ha.2 l, hb.2 l, smul_mul_smul_comm, MulChar.mul_apply, map_mul]

/-- The bialgebra is graded for the comultiplication: if `[λ] a = χ(λ) a` for all `λ ∈ F^*`
and if `f`, `g` are linear maps with `f ∘ [λ] = χ'(λ) f` and `g ∘ [λ] = χ''(λ) g`, then
`(f ⊗ g)(c a) = 0` unless `χ' χ'' = χ`. This uses only that `[λ]` is a morphism of coalgebras
(Raynaud, p. 246). -/
theorem map_comul_eq_zero (hq : IsUnit ((Fintype.card F : D) - 1)) {χ χ' χ'' : MulChar F D}
    (hne : χ' * χ'' ≠ χ) {f g : A →ₗ[R] A} (hf : ∀ (l : Fˣ) (b : A), f (V.act l b) = ι (χ' l) • f b)
    (hg : ∀ (l : Fˣ) (b : A), g (V.act l b) = ι (χ'' l) • g b) {a : A}
    (ha : ∀ l : Fˣ, V.act l a = ι (χ l) • a) : TensorProduct.map f g (comul a) = 0 := by
  refine eq_zero_of_smul_eq_smul (R := R) hq hne.symm fun l => ?_
  have h : TensorProduct.map f g (comul (V.act l a)) =
      ι (χ' l * χ'' l) • TensorProduct.map f g (comul a) := by
    have hf' : f ∘ₗ V.lin l = ι (χ' l) • f := LinearMap.ext (hf l)
    have hg' : g ∘ₗ V.lin l = ι (χ'' l) • g := LinearMap.ext (hg l)
    rw [comul_act, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hf', hg',
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_smul, ← map_mul]
  rw [ha l, LinearMap.map_smul, LinearMap.map_smul] at h
  rw [MulChar.mul_apply]
  exact h

/-- For `a ∈ I_χ`, `(i_χ' ⊗ i_χ'')(c a) = 0` unless `χ' χ'' = χ` (Raynaud, p. 246). -/
theorem map_i_comul_eq_zero (hq : IsUnit ((Fintype.card F : D) - 1)) {χ χ' χ'' : MulChar F D}
    (hne : χ' * χ'' ≠ χ) {a : A} (ha : a ∈ V.component χ) :
    TensorProduct.map (V.i χ') (V.i χ'') (comul a) = 0 :=
  V.map_comul_eq_zero hq hne (fun l b => by rw [← act_i_comm, act_i])
    (fun l b => by rw [← act_i_comm, act_i]) ((V.mem_component_iff hq).1 ha).2

/-- The projection `p_χ = i_χ ∘ aug` of `A` onto `I_χ`, along the constants and the other
components. -/
noncomputable def p (χ : MulChar F D) : A →ₗ[R] A := V.i χ ∘ₗ aug R A

omit [IsDomain D] in
/-- The value of the projection `p_χ`. -/
lemma p_apply (χ : MulChar F D) (a : A) : V.p χ a = V.i χ (aug R A a) :=
  rfl

omit [IsDomain D] in
/-- The projection `p_χ` takes its values in `I_χ`. -/
lemma p_mem (χ : MulChar F D) (a : A) : V.p χ a ∈ V.component χ :=
  Submodule.mem_map_of_mem (aug_mem a)

omit [IsDomain D] in
/-- The endomorphism `[λ]`, `λ ∈ F^*`, acts on the image of `p_χ` by `χ(λ)`. -/
lemma act_p (χ : MulChar F D) (l : Fˣ) (a : A) : V.act l (V.p χ a) = ι (χ l) • V.p χ a :=
  V.act_i χ l _

omit [IsDomain D] in
/-- The projection `p_χ` composed with `[λ]`, `λ ∈ F^*`, is `χ(λ) p_χ`. -/
lemma p_act (χ : MulChar F D) (l : Fˣ) (a : A) : V.p χ (V.act l a) = ι (χ l) • V.p χ a := by
  rw [p_apply, ← act_aug, ← act_i_comm, act_i, p_apply]

open Classical in
/-- On `I_ψ`, the projection `p_χ` is the identity for `χ = ψ` and zero otherwise. -/
lemma p_apply_of_mem (hq : IsUnit ((Fintype.card F : D) - 1)) (χ : MulChar F D)
    {ψ : MulChar F D} {a : A} (ha : a ∈ V.component ψ) : V.p χ a = if χ = ψ then a else 0 := by
  rw [p_apply, aug_of_mem (V.component_le hq ψ ha), V.i_apply_of_mem hq χ ha]

open Classical in
/-- The idempotent `i_χ` is the projection `p_χ` onto `I_χ`, plus the projection `η ∘ ε` onto
the constants when `χ = 1`: the image of `i_1` is not `I_1` but the sum of `I_1` and of the
constants. -/
lemma i_eq_p_add (hq : IsUnit ((Fintype.card F : D) - 1)) (χ : MulChar F D) (a : A) :
    V.i χ a = V.p χ a + if χ = 1 then algebraMap R A (counit a) else 0 := by
  have h : V.i χ (algebraMap R A (counit a)) =
      if χ = 1 then algebraMap R A (counit a) else 0 :=
    V.i_apply_of_act hq χ fun l => by
      rw [act_algebraMap, MulChar.one_apply_coe, map_one, one_smul]
  rw [p_apply, aug_apply, map_sub, h, sub_add_cancel]

/-- The component `c_{χ',χ''} = (p_χ' ⊗ p_χ'') ∘ c` of the comultiplication: formula (4) of
the source. It takes its values in the image of `I_χ' ⊗ I_χ''` (`comulComponent_mem_range`),
and vanishes on `I_χ` unless `χ' χ'' = χ` (`comulComponent_eq_zero`). -/
noncomputable def comulComponent (χ' χ'' : MulChar F D) : A →ₗ[R] A ⊗[R] A :=
  TensorProduct.map (V.p χ') (V.p χ'') ∘ₗ comul

/-- The component `d_{χ',χ''} : I_χ' ⊗ I_χ'' → A` of the multiplication: formula (4) of the
source. It takes its values in `I_{χ' χ''}` (`mulComponent_mem`). -/
noncomputable def mulComponent (χ' χ'' : MulChar F D) :
    V.component χ' ⊗[R] V.component χ'' →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map (V.component χ').subtype (V.component χ'').subtype

/-- The composite `d ∘ c_{χ',χ''}` of the two maps of formula (4) of the source, as an
endomorphism of the `R`-module `A`. -/
noncomputable def T (χ' χ'' : MulChar F D) : A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ V.comulComponent χ' χ''

omit [IsDomain D] in
/-- The value of `T χ' χ''` on an element. -/
lemma T_apply (χ' χ'' : MulChar F D) (a : A) :
    V.T χ' χ'' a = LinearMap.mul' R A (TensorProduct.map (V.p χ') (V.p χ'') (comul a)) :=
  rfl

omit [IsDomain D] in
/-- The map `c_{χ',χ''}` takes its values in the image of `I_χ' ⊗ I_χ''` in `A ⊗ A`:
formula (4) of the source. -/
theorem comulComponent_mem_range (χ' χ'' : MulChar F D) (a : A) :
    V.comulComponent χ' χ'' a ∈ LinearMap.range
      (TensorProduct.map (V.component χ').subtype (V.component χ'').subtype) :=
  ⟨TensorProduct.map ((V.p χ').codRestrict _ (V.p_mem χ'))
    ((V.p χ'').codRestrict _ (V.p_mem χ'')) (comul a), by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl⟩

/-- The map `c_{χ',χ''}` vanishes on `I_χ` unless `χ' χ'' = χ`: formula (4) of the source. -/
theorem comulComponent_eq_zero (hq : IsUnit ((Fintype.card F : D) - 1))
    {χ χ' χ'' : MulChar F D} (hne : χ' * χ'' ≠ χ) {a : A} (ha : a ∈ V.component χ) :
    V.comulComponent χ' χ'' a = 0 :=
  V.map_comul_eq_zero hq hne (V.p_act χ') (V.p_act χ'') ((V.mem_component_iff hq).1 ha).2

/-- The map `d_{χ',χ''}` takes its values in `I_{χ' χ''}`: formula (4) of the source. -/
theorem mulComponent_mem (hq : IsUnit ((Fintype.card F : D) - 1)) (χ' χ'' : MulChar F D)
    (x : V.component χ' ⊗[R] V.component χ'') :
    V.mulComponent χ' χ'' x ∈ V.component (χ' * χ'') := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact V.mul_mem_component hq a.2 b.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The endomorphism `T χ' χ'' = d ∘ c_{χ',χ''}` takes its values in `I_{χ' χ''}`. -/
theorem T_mem (hq : IsUnit ((Fintype.card F : D) - 1)) (χ' χ'' : MulChar F D) (a : A) :
    V.T χ' χ'' a ∈ V.component (χ' * χ'') := by
  obtain ⟨y, hy⟩ := V.comulComponent_mem_range χ' χ'' a
  have h : V.T χ' χ'' a = V.mulComponent χ' χ'' y := by
    rw [T, LinearMap.comp_apply, ← hy]
    rfl
  rw [h]
  exact V.mulComponent_mem hq χ' χ'' y

/-! ### Formula (8) -/

omit [IsDomain D] in
/-- The projection `p_χ` is `(q - 1)⁻¹ ∑_{λ ∈ F^*} χ⁻¹(λ) [λ] ∘ aug`. -/
lemma p_eq_sum (χ : MulChar F D) :
    V.p χ = ∑ l : Fˣ, ι (qinv F D * χ⁻¹ l) • (V.lin l ∘ₗ aug R A) := by
  ext b
  simp only [p_apply, i_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    lin_apply, Finset.smul_sum, smul_smul, map_mul]

/-- For `λ ∈ F^*`, the map `[λ] ∘ aug` is the sum over all characters `χ` of `χ(λ) p_χ`. -/
lemma lin_comp_aug_eq_sum [Fintype (MulChar F D)] (hq : IsUnit ((Fintype.card F : D) - 1))
    {ζ : D} (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) (l : Fˣ) :
    V.lin l ∘ₗ aug R A = ∑ χ : MulChar F D, ι (χ l) • V.p χ := by
  ext b
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, lin_apply,
    ← V.act_p]
  rw [← map_sum]
  simp only [p_apply]
  rw [V.sum_i_apply hq hζ]

/-- Formula (8) of the source: for `a ∈ I_χ` and `λ, μ ∈ F^*`,
`[λ + μ] a = χ(λ) a + χ(μ) a + ∑_{χ' χ'' = χ} χ'(λ) χ''(μ) (d ∘ c_{χ',χ''}) a`.
On `I_χ` the left side is `χ(λ + μ) a` (`act_apply_of_mem`), with `χ(0) = 0`. -/
theorem act_add_eq [Fintype (MulChar F D)] [DecidableEq (MulChar F D)]
    (hq : IsUnit ((Fintype.card F : D) - 1)) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) {χ : MulChar F D} {a : A}
    (ha : a ∈ V.component χ) (l m : Fˣ) :
    V.act ((l : F) + m) a = ι (χ l) • a + ι (χ m) • a +
      ∑ x ∈ Finset.univ.filter (fun x : MulChar F D × MulChar F D => x.1 * x.2 = χ),
        ι (x.1 l * x.2 m) • V.T x.1 x.2 a := by
  have hK := V.mul_map_aug (l : F) m a
  rw [V.act_apply_of_mem hq ha l, V.act_apply_of_mem hq ha m,
    mem_augmentation.1 (V.component_le hq χ ha), map_zero, add_zero,
    V.lin_comp_aug_eq_sum hq hζ l, V.lin_comp_aug_eq_sum hq hζ m, map_sum_smul] at hK
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] at hK
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq] at hK
  rw [← hK, Finset.sum_filter, Fintype.sum_prod_type]
  have h : ∀ χ' χ'' : MulChar F D,
      (ι (χ' l) * ι (χ'' m)) • LinearMap.mul' R A
        (TensorProduct.map (V.p χ') (V.p χ'') (comul a)) =
      if χ' * χ'' = χ then ι (χ' l * χ'' m) • V.T χ' χ'' a else 0 := by
    intro χ' χ''
    split_ifs with hχ
    · rw [T_apply, map_mul]
    · have h0 := V.comulComponent_eq_zero hq hχ ha
      rw [comulComponent, LinearMap.comp_apply] at h0
      rw [h0, map_zero, smul_zero]
  simp only [h]
  abel

/-! ### Formula (9) : the endomorphism `d ∘ c_{χ₁,χ₂}` of `I_{χ₁ χ₂}` is the constant `w` -/

/-- Formulas (8) and (9) of the source: if `χ₁ χ₂ = χ`, the endomorphism `d ∘ c_{χ₁,χ₂}` of
`I_χ` is the multiplication by the constant `w χ₁ χ₂` of formula (9). The components `I_χ` are
not assumed to be invertible. -/
theorem T_apply_eq_w_smul (hq : IsUnit ((Fintype.card F : D) - 1)) {χ χ₁ χ₂ : MulChar F D}
    (hχ : χ₁ * χ₂ = χ) {a : A} (ha : a ∈ V.component χ) :
    V.T χ₁ χ₂ a = ι (w χ₁ χ₂) • a := by
  subst hχ
  rw [T_apply, p_eq_sum, p_eq_sum, map_sum_smul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, V.mul_map_aug,
    V.act_apply_of_mem hq ha, mem_augmentation.1 (V.component_le hq _ ha), map_zero, add_zero]
  have h : ∀ l m : Fˣ, (ι (qinv F D * χ₁⁻¹ l) * ι (qinv F D * χ₂⁻¹ m)) •
      (ι ((χ₁ * χ₂) ((l : F) + m)) • a - ι ((χ₁ * χ₂) l) • a - ι ((χ₁ * χ₂) m) • a) =
      ι (qinv F D * χ₁⁻¹ l * (qinv F D * χ₂⁻¹ m) *
        ((χ₁ * χ₂) ((l : F) + m) - (χ₁ * χ₂) l - (χ₁ * χ₂) m)) • a := by
    intro l m
    rw [← sub_smul, ← sub_smul, smul_smul, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
  simp only [h, ← Finset.sum_smul, ← map_sum]
  rw [sum_sum_eq_w hq]

end VectorSpaceAction

end Raynaud
