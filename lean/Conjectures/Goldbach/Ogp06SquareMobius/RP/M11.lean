import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Localization.Away.Basic
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M10

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M11.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
-- Reopen Mathlib names before entering the local namespace.
open WeierstrassCurve
open RamanujanPetersson
-- Use explicit function calls for the locally scoped declaration.
open TauCeti
open TauCeti.Isogeny hiding degree_map baseChange
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
section
section
universe u
open Polynomial
namespace WeierstrassCurve
variable {R : Type*} [CommRing R]
def deuringNormalForm (a : R) : WeierstrassCurve R where
  a₁ := a
  a₂ := 0
  a₃ := 1
  a₄ := 0
  a₆ := 0
variable (a : R)
@[simp] theorem deuringNormalForm_a₁ : (deuringNormalForm a).a₁ = a := (rfl)
@[simp] theorem deuringNormalForm_a₂ : (deuringNormalForm a).a₂ = 0 := (rfl)
@[simp] theorem deuringNormalForm_a₃ : (deuringNormalForm a).a₃ = 1 := (rfl)
@[simp] theorem deuringNormalForm_a₄ : (deuringNormalForm a).a₄ = 0 := (rfl)
@[simp] theorem deuringNormalForm_a₆ : (deuringNormalForm a).a₆ = 0 := (rfl)
@[simp]
theorem deuringNormalForm_b₂ : (deuringNormalForm a).b₂ = a ^ 2 := by
  simp [b₂, sq]
@[simp]
theorem deuringNormalForm_b₄ : (deuringNormalForm a).b₄ = a := by
  simp [b₄]
@[simp]
theorem deuringNormalForm_b₆ : (deuringNormalForm a).b₆ = 1 := by
  simp [b₆]
@[simp]
theorem deuringNormalForm_b₈ : (deuringNormalForm a).b₈ = 0 := by
  simp [b₈]
@[simp]
theorem deuringNormalForm_c₄ : (deuringNormalForm a).c₄ = a * (a ^ 3 - 24) := by
  rw [c₄, deuringNormalForm_b₂, deuringNormalForm_b₄]
  ring
@[simp]
theorem deuringNormalForm_c₆ : (deuringNormalForm a).c₆ = -a ^ 6 + 36 * a ^ 3 - 216 := by
  rw [c₆, deuringNormalForm_b₂, deuringNormalForm_b₄, deuringNormalForm_b₆]
  ring
@[simp]
theorem deuringNormalForm_Δ : (deuringNormalForm a).Δ = a ^ 3 - 27 := by
  rw [Δ, deuringNormalForm_b₂, deuringNormalForm_b₄, deuringNormalForm_b₆, deuringNormalForm_b₈]
  ring
theorem isElliptic_deuringNormalForm_iff :
    (deuringNormalForm a).IsElliptic ↔ IsUnit (a ^ 3 - 27) := by
  rw [isElliptic_iff, deuringNormalForm_Δ]
@[simp]
theorem deuringNormalForm_j {F : Type*} [Field F] (a : F) [(deuringNormalForm a).IsElliptic] :
    (deuringNormalForm a).j = a ^ 3 * (a ^ 3 - 24) ^ 3 / (a ^ 3 - 27) := by
  rw [j_eq, deuringNormalForm_c₄, deuringNormalForm_Δ, div_eq_inv_mul, mul_pow]
theorem equation_deuringNormalForm_zero : (deuringNormalForm a).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (deuringNormalForm_a₆ a)
@[simp]
theorem eval_Ψ₃_deuringNormalForm_zero : (deuringNormalForm a).Ψ₃.eval 0 = 0 := by
  simp [eval_Ψ₃]
@[simp]
theorem map_deuringNormalForm {A : Type*} [CommRing A] (φ : R →+* A) :
    (deuringNormalForm a).map φ = deuringNormalForm (φ a) := by
  ext <;> simp
variable {W : WeierstrassCurve R}
theorem exists_variableChange_smul_eq_deuringNormalForm {x y : R} (h : W.toAffine.Equation x y)
    (hΨ₃ : W.Ψ₃.eval x = 0) (u : Rˣ) (hu : (u : R) ^ 3 = 2 * y + W.a₁ * x + W.a₃) :
    ∃ (C : VariableChange R) (a : R), C • W = deuringNormalForm a := by
  set v : R := ↑u⁻¹
  have hv : v * u = 1 := u.inv_mul
  set s := (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * v ^ 3
  have hs : s * (2 * y + W.a₁ * x + W.a₃) = W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2 := by
    rw [← hu]
    linear_combination (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) *
      (v ^ 2 * u ^ 2 + v * u + 1) * hv
  have ha₂ : W.a₂ - s * W.a₁ + 3 * x - s ^ 2 = 0 := by
    have h₂ := a₂_mul_ψ₂_sq_eq_eval_Ψ₃ h hs
    rw [hΨ₃, ← hu] at h₂
    have hu6 : IsUnit (((u : R) ^ 3) ^ 2) := (u.isUnit.pow 3).pow 2
    exact hu6.mul_left_eq_zero.mp h₂
  rw [Affine.equation_iff] at h
  refine ⟨⟨u, x, s, y⟩, v * (W.a₁ + 2 * s), ?_⟩
  ext
  · rw [variableChange_a₁, deuringNormalForm_a₁]
  · rw [variableChange_a₂, deuringNormalForm_a₂, ha₂, mul_zero]
  · rw [variableChange_a₃, deuringNormalForm_a₃]
    linear_combination (-v ^ 3) * hu + (v ^ 2 * u ^ 2 + v * u + 1) * hv
  · rw [variableChange_a₄, deuringNormalForm_a₄]
    linear_combination (-v ^ 4) * hs
  · rw [variableChange_a₆, deuringNormalForm_a₆]
    linear_combination (-v ^ 6) * h
private theorem exists_equation_eval_Ψ₃_eq_zero_baseChange {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h3 : (3 : K) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L) (x y : L), (W.baseChange L).toAffine.Equation x y ∧
      (W.baseChange L).Ψ₃.eval x = 0 ∧
      2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 := by
  have hsep₁ : W.Ψ₃.Separable := by
    rw [← preΨ_three]
    exact W.separable_preΨ (by exact_mod_cast h3)
  let L₁ := SplittingField W.Ψ₃
  have : IsGalois K L₁ := IsGalois.of_separable_splitting_field hsep₁
  obtain ⟨x₀, hx₀⟩ := (SplittingField.splits W.Ψ₃).exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree (W.Ψ₃_ne_zero h3), W.natDegree_Ψ₃ h3]
    norm_num)
  set W₁ := W.baseChange L₁ with hW₁
  have hΨ₁ : W₁.Ψ₃.eval x₀ = 0 := by rw [hW₁, baseChange, map_Ψ₃]; exact hx₀
  have hD : W₁.Ψ₂Sq.eval x₀ ≠ 0 := by
    refine W₁.eval_Ψ₂Sq_ne_zero_of_eval_Ψ₃_eq_zero ?_ hΨ₁
    rw [hW₁, baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K L₁).injective).mpr W.isUnit_Δ.ne_zero
  obtain ⟨b, hb⟩ : ∃ b, b = W₁.a₁ * x₀ + W₁.a₃ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x₀ ^ 3 + W₁.a₂ * x₀ ^ 2 + W₁.a₄ * x₀ + W₁.a₆ := ⟨_, rfl⟩
  set q : L₁[X] := C 1 * X ^ 2 + C b * X + C (-c)
  have hDq : W₁.Ψ₂Sq.eval x₀ = discrim 1 b (-c) := by
    simp only [Ψ₂Sq, b₂, b₄, b₆, eval_add, eval_mul, eval_pow, eval_C, eval_X, hb, hc, discrim]
    ring
  have hsep₂ : q.Separable :=
    separable_quadratic_of_isUnit_discrim (hDq ▸ isUnit_iff_ne_zero.mpr hD)
  let L₂ := SplittingField q
  have : IsGalois L₁ L₂ := IsGalois.of_separable_splitting_field hsep₂
  obtain ⟨y₀, hy₀⟩ := (SplittingField.splits q).exists_eval_eq_zero (by
    rw [degree_map, degree_quadratic one_ne_zero]
    norm_num)
  set ι := algebraMap L₁ L₂
  have hy : y₀ ^ 2 + ι b * y₀ - ι c = 0 := by
    simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      Polynomial.map_neg, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X, map_one, one_mul,
      map_neg] at hy₀
    linear_combination hy₀
  have hw : (2 * y₀ + ι b) ^ 2 = ι (discrim 1 b (-c)) := by
    rw [discrim, map_sub, map_pow, map_mul, map_mul, map_neg, map_one, map_ofNat]
    linear_combination 4 * hy
  have hw0 : 2 * y₀ + ι b ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, eq_comm, map_eq_zero_iff ι ι.injective, ← hDq] at hw
    exact hD hw
  have : Algebra.IsSeparable K L₂ := Algebra.IsSeparable.trans K L₁ L₂
  have : FiniteDimensional K L₂ := Module.Finite.trans L₁ L₂
  have hW₂ : W₁.map ι = W.baseChange L₂ := map_baseChange W (IsScalarTower.toAlgHom K L₁ L₂)
  refine ⟨L₂, _, _, ‹_›, ‹_›, ι x₀, y₀, ?_, ?_, ?_⟩ <;> rw [← hW₂]
  · rw [Affine.equation_iff]
    simp only [hb, hc, map_add, map_mul, map_pow] at hy
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    linear_combination hy
  · rw [map_Ψ₃, eval_map, eval₂_at_apply, hΨ₁, map_zero]
  · rwa [map_a₁, map_a₃, add_assoc, ← map_mul, ← map_add, ← hb]
theorem exists_variableChange_smul_baseChange_eq_deuringNormalForm {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h3 : (3 : K) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L) (C : VariableChange L) (a : L),
      C • W.baseChange L = deuringNormalForm a := by
  obtain ⟨L₁, _, _, _, _, x, y, hE, hΨ₃, hψ₂⟩ := exists_equation_eval_Ψ₃_eq_zero_baseChange W h3
  set W₁ := W.baseChange L₁
  have h3₁ : ((3 : ℕ) : L₁) ≠ 0 := by
    rw [Nat.cast_ofNat, ← map_ofNat (algebraMap K L₁)]
    exact (map_ne_zero_iff _ (algebraMap K L₁).injective).mpr h3
  let L := SplittingField (X ^ 3 - C (2 * y + W₁.a₁ * x + W₁.a₃) : L₁[X])
  have : IsGalois L₁ L := IsGalois.of_separable_splitting_field (separable_X_pow_sub_C _ h3₁ hψ₂)
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K L₁ L
  have : FiniteDimensional K L := Module.Finite.trans L₁ L
  obtain ⟨u, hu⟩ := (SplittingField.splits
    (X ^ 3 - C (2 * y + W₁.a₁ * x + W₁.a₃) : L₁[X])).exists_eval_eq_zero
    (by rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hu
  set f := algebraMap L₁ L
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, eq_comm, map_eq_zero_iff f f.injective] at hu
    exact hψ₂ hu
  have hW : W₁.map f = W.baseChange L := map_baseChange W (IsScalarTower.toAlgHom K L₁ L)
  have hu₃ : ((Units.mk0 u hu0 : Lˣ) : L) ^ 3 = 2 * f y + (W₁.map f).a₁ * f x + (W₁.map f).a₃ := by
    rw [Units.val_mk0, hu, map_a₁, map_a₃]
    simp only [map_add, map_mul, map_ofNat]
  obtain ⟨C, a, hC⟩ := exists_variableChange_smul_eq_deuringNormalForm (hE.map f)
    (by rw [map_Ψ₃, eval_map, eval₂_at_apply, hΨ₃, map_zero]) _ hu₃
  exact ⟨L, _, _, ‹_›, ‹_›, C, a, hW ▸ hC⟩
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
section
section
universe u
open Polynomial TauCeti
namespace TauCeti
theorem isElliptic_freyCurve_one_neg_iff {R : Type*} [CommRing R] {l : R} :
    (freyCurve 1 (-l)).IsElliptic ↔ IsUnit (2 * l * (l - 1)) := by
  rw [isElliptic_freyCurve_iff, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.neg_iff,
    ← sub_eq_add_neg, ← neg_sub l, IsUnit.neg_iff]
  simp only [isUnit_one, true_and, and_assoc]
end TauCeti
namespace WeierstrassCurve
section CommRing
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}
noncomputable def toLegendre (h2 : IsUnit (2 : R)) (u : Rˣ) (x₁ y₁ : R) : VariableChange R where
  u := u
  r := x₁
  s := -W.a₁ * ↑h2.unit⁻¹
  t := y₁
variable (h2 : IsUnit (2 : R)) (u : Rˣ)
@[simp] theorem toLegendre_u : (toLegendre W h2 u x₁ y₁).u = u := (rfl)
@[simp] theorem toLegendre_r : (toLegendre W h2 u x₁ y₁).r = x₁ := (rfl)
@[simp] theorem toLegendre_s : (toLegendre W h2 u x₁ y₁).s = -W.a₁ * ↑h2.unit⁻¹ := (rfl)
@[simp] theorem toLegendre_t : (toLegendre W h2 u x₁ y₁).t = y₁ := (rfl)
theorem toLegendre_map {A : Type*} [CommRing A] (φ : R →+* A) :
    (toLegendre W h2 u x₁ y₁).map φ =
      toLegendre (W.map φ) (map_ofNat φ 2 ▸ h2.map φ) (Units.map φ u) (φ x₁) (φ y₁) := by
  have e (h : IsUnit (2 : A)) : Units.map (φ : R →* A) h2.unit = h.unit :=
    Units.ext <| by simp [map_ofNat]
  ext : 1
  · rfl
  · rfl
  · simp only [VariableChange.map, toLegendre_s, ← e, Units.coe_map_inv, MonoidHom.coe_coe,
      map_mul, map_neg, map_a₁]
  · rfl
variable {W}
theorem toLegendre_smul (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0) (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hu : x₂ - x₁ = u ^ 2) :
    toLegendre W h2 u x₁ y₁ • W =
      freyCurve 1 ((W.b₂ * ↑h2.unit⁻¹ ^ 2 + 2 * x₁ + x₂) * ↑u⁻¹ ^ 2) := by
  have f₁ : 4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆ = 0 := by
    simpa [Ψ₂Sq, hψ₁] using (W.evalEval_ψ₂_sq h₁).symm
  have f₂ : 4 * x₂ ^ 3 + W.b₂ * x₂ ^ 2 + 2 * W.b₄ * x₂ + W.b₆ = 0 := by
    simpa [Ψ₂Sq, hψ₂] using (W.evalEval_ψ₂_sq h₂).symm
  rw [ψ₂, Affine.evalEval_polynomialY] at hψ₁ hψ₂
  rw [Affine.equation_iff] at h₁ h₂
  have hi : 2 * (↑h2.unit⁻¹ : R) = 1 := h2.mul_val_inv
  have hv : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
  have hv2 : (↑u⁻¹ : R) ^ 2 * (x₂ - x₁) = 1 := by
    linear_combination (↑u⁻¹ : R) ^ 2 * hu + ((u : R) * ↑u⁻¹ + 1) * hv
  have hb₂ : W.b₂ = W.a₁ ^ 2 + 4 * W.a₂ := (rfl)
  have hb₄ : W.b₄ = 2 * W.a₄ + W.a₁ * W.a₃ := (rfl)
  have hx : IsUnit (x₁ - x₂) := IsUnit.of_mul_eq_one (-(↑u⁻¹ : R) ^ 2) (by linear_combination hv2)
  have hG : 4 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + W.b₂ * (x₁ + x₂) + 2 * W.b₄ = 0 :=
    hx.mul_right_eq_zero.mp (by linear_combination f₁ - f₂)
  ext
  · rw [variableChange_a₁, freyCurve_a₁, toLegendre_u, toLegendre_s]
    linear_combination -((↑u⁻¹ : R) * W.a₁) * hi
  · rw [variableChange_a₂, freyCurve_a₂, toLegendre_u, toLegendre_s, toLegendre_r]
    linear_combination (-((↑u⁻¹ : R) ^ 2 * (W.a₂ * (2 * ↑h2.unit⁻¹ + 1) +
      W.a₁ ^ 2 * ↑h2.unit⁻¹))) * hi - hv2 - (↑h2.unit⁻¹ : R) ^ 2 * (↑u⁻¹ : R) ^ 2 * hb₂
  · rw [variableChange_a₃, freyCurve_a₃, toLegendre_u, toLegendre_r, toLegendre_t]
    linear_combination (↑u⁻¹ : R) ^ 3 * hψ₁
  · rw [variableChange_a₄, freyCurve_a₄, toLegendre_u, toLegendre_s, toLegendre_r, toLegendre_t]
    linear_combination (↑u⁻¹ : R) ^ 4 * ((↑h2.unit⁻¹ : R) ^ 2 * hG +
      (-(2 * ↑h2.unit⁻¹ + 1) * (W.a₄ + 2 * W.a₂ * x₁ + x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) -
        ↑h2.unit⁻¹ * (W.a₁ * W.a₃ + W.a₁ ^ 2 * x₁) + W.a₁ * y₁) * hi -
      2 * (↑h2.unit⁻¹ : R) ^ 2 * x₁ * hb₂ - 2 * (↑h2.unit⁻¹ : R) ^ 2 * hb₄) -
      (W.b₂ * ↑h2.unit⁻¹ ^ 2 + 2 * x₁ + x₂) * (↑u⁻¹ : R) ^ 2 * hv2
  · rw [variableChange_a₆, freyCurve_a₆, toLegendre_u, toLegendre_r, toLegendre_t]
    linear_combination -(↑u⁻¹ : R) ^ 6 * h₁
theorem toLegendre_one_zero (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0) (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0)
    (hu : x₂ - x₁ = u ^ 2) :
    ((toLegendre W h2 u x₁ y₁).u : R) ^ 2 + (toLegendre W h2 u x₁ y₁).r = x₂ ∧
      ((toLegendre W h2 u x₁ y₁).u : R) ^ 2 * (toLegendre W h2 u x₁ y₁).s +
        (toLegendre W h2 u x₁ y₁).t = y₂ := by
  rw [ψ₂, Affine.evalEval_polynomialY] at hψ₁ hψ₂
  have hi : 2 * (↑h2.unit⁻¹ : R) = 1 := h2.mul_val_inv
  simp only [toLegendre_u, toLegendre_r, toLegendre_s, toLegendre_t]
  refine ⟨by linear_combination -hu, ?_⟩
  linear_combination -(↑h2.unit⁻¹ : R) * hψ₂ + ↑h2.unit⁻¹ * hψ₁ + W.a₁ * ↑h2.unit⁻¹ * hu +
    (y₂ - y₁) * hi
theorem eq_toLegendre {C : VariableChange R} (hu : C.u = u) (hr : C.r = x₁) (ht : C.t = y₁)
    {B : R} (hC : C • W = freyCurve 1 B) : C = toLegendre W h2 u x₁ y₁ := by
  have h₁ : (C • W).a₁ = 0 := by simp [hC]
  rw [variableChange_a₁, (Units.isUnit _).mul_right_eq_zero] at h₁
  have hi : 2 * (↑h2.unit⁻¹ : R) = 1 := h2.mul_val_inv
  ext : 1
  · rw [toLegendre_u, hu]
  · rw [toLegendre_r, hr]
  · rw [toLegendre_s]
    linear_combination ↑h2.unit⁻¹ * h₁ - C.s * hi
  · rw [toLegendre_t, ht]
include h2 in
theorem existsUnique_variableChange_legendre (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0)
    (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hu : x₂ - x₁ = u ^ 2) :
    ∃! C : VariableChange R, C.u = u ∧ C.r = x₁ ∧ C.t = y₁ ∧ (C.u : R) ^ 2 + C.r = x₂ ∧
      (C.u : R) ^ 2 * C.s + C.t = y₂ ∧ ∃ B : R, C • W = freyCurve 1 B :=
  ⟨toLegendre W h2 u x₁ y₁, ⟨toLegendre_u .., toLegendre_r .., toLegendre_t ..,
    (toLegendre_one_zero h2 u hψ₁ hψ₂ hu).1, (toLegendre_one_zero h2 u hψ₁ hψ₂ hu).2, _,
      toLegendre_smul h2 u h₁ h₂ hψ₁ hψ₂ hu⟩,
    fun _ ⟨hu, hr, ht, _, _, _, hC⟩ ↦ eq_toLegendre h2 u hu hr ht hC⟩
theorem exists_variableChange_legendre_iff [W.IsElliptic] :
    (∃ C : VariableChange R, C.u = u ∧ C.r = x₁ ∧ C.t = y₁ ∧ (C.u : R) ^ 2 + C.r = x₂ ∧
      (C.u : R) ^ 2 * C.s + C.t = y₂ ∧ ∃ B : R, C • W = freyCurve 1 B) ↔
      W.toAffine.Equation x₁ y₁ ∧ W.toAffine.Equation x₂ y₂ ∧ W.ψ₂.evalEval x₁ y₁ = 0 ∧
        W.ψ₂.evalEval x₂ y₂ = 0 ∧ x₂ - x₁ = u ^ 2 := by
  refine ⟨fun ⟨C, hu, hr, ht, hx₂, hy₂, B, hC⟩ ↦ ?_, fun ⟨h₁, h₂, hψ₁, hψ₂, hu⟩ ↦ ?_⟩
  ·
    have e₀ := (Affine.variableChange_equation W C 0 0).mpr
      (by rw [hC]; exact Affine.equation_zero.mpr (freyCurve_a₆ 1 B))
    have e₁ := (Affine.variableChange_equation W C 1 0).mpr
      (by rw [hC, Affine.equation_iff]; simp)
    have p₀ := Affine.variableChange_evalEval_polynomialY W C 0 0
    have p₁ := Affine.variableChange_evalEval_polynomialY W C 1 0
    simp only [mul_zero, mul_one, zero_add, add_zero, hC] at e₀ e₁ p₀ p₁
    rw [hr, ht] at e₀ p₀
    rw [hx₂, hy₂] at e₁ p₁
    refine ⟨e₀, e₁, ?_, ?_, by rw [← hx₂, hr, hu, add_sub_cancel_right]⟩
    · rw [ψ₂, p₀, Affine.evalEval_polynomialY]
      simp
    · rw [ψ₂, p₁, Affine.evalEval_polynomialY]
      simp
  · have h2 := W.isUnit_two_of_evalEval_ψ₂_eq_zero hψ₁ hψ₂ (hu ▸ (u.isUnit.pow 2))
    exact (existsUnique_variableChange_legendre h2 u h₁ h₂ hψ₁ hψ₂ hu).exists
end CommRing
section Field
variable {F : Type*} [Field F] {W : WeierstrassCurve F}
theorem exists_variableChange_smul_eq_freyCurve_one (h2 : (2 : F) ≠ 0) {e₁ e₂ e₃ u : F}
    (h : W.twoTorsionPolynomial.toPoly = C 4 * (X - C e₁) * (X - C e₂) * (X - C e₃))
    (he : e₂ ≠ e₁) (hu : u ^ 2 = e₂ - e₁) :
    ∃ C : VariableChange F, C • W = freyCurve 1 ((e₁ - e₃) / (e₂ - e₁)) := by
  rw [Cubic.C_mul_prod_X_sub_C_eq, Cubic.toPoly_injective, twoTorsionPolynomial] at h
  simp only [Cubic.mk.injEq, true_and] at h
  obtain ⟨hb₂, hb₄, hb₆⟩ := h
  have hα : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr he
  have hu0 : u ≠ 0 := by rintro rfl; exact hα (by rw [← hu]; ring)
  have hψ (e : F) : W.ψ₂.evalEval e (-(W.a₁ * e + W.a₃) / 2) = 0 := by
    rw [ψ₂, Affine.evalEval_polynomialY]
    field_simp
    ring
  have heq (e : F) (he : (e - e₁) * (e - e₂) * (e - e₃) = 0) :
      W.toAffine.Equation e (-(W.a₁ * e + W.a₃) / 2) := by
    rw [Affine.equation_iff]
    field_simp
    have hb₂' : W.b₂ = W.a₁ ^ 2 + 4 * W.a₂ := (rfl)
    have hb₄' : W.b₄ = 2 * W.a₄ + W.a₁ * W.a₃ := (rfl)
    have hb₆' : W.b₆ = W.a₃ ^ 2 + 4 * W.a₆ := (rfl)
    linear_combination -(e ^ 2 * (hb₂ - hb₂') + e * (hb₄ - 2 * hb₄') + hb₆ - hb₆') - 4 * he
  refine ⟨toLegendre W h2.isUnit (Units.mk0 u hu0) e₁ (-(W.a₁ * e₁ + W.a₃) / 2), ?_⟩
  rw [toLegendre_smul h2.isUnit _ (heq e₁ (by ring)) (heq e₂ (by ring)) (hψ e₁) (hψ e₂)
    (by rw [Units.val_mk0, hu])]
  congr 1
  simp only [hb₂, Units.val_inv_eq_inv_val, Units.val_mk0, IsUnit.unit_spec, inv_pow, hu]
  field_simp
  ring
theorem exists_variableChange_smul_baseChange_eq_freyCurve_one {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L) (C : VariableChange L) (B : L),
      C • W.baseChange L = freyCurve 1 B := by
  set P := W.twoTorsionPolynomial
  have hPa : P.a = 4 := by simp only [P, twoTorsionPolynomial]
  have ha : P.a ≠ 0 := by
    rw [hPa, show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  let L₁ := SplittingField P.toPoly
  have hsplit : (P.toPoly.map (algebraMap K L₁)).Splits := SplittingField.splits P.toPoly
  obtain ⟨e₁, e₂, e₃, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hsplit
  have hdisc : P.discr ≠ 0 := by
    rw [twoTorsionPolynomial_discr]
    exact mul_ne_zero (by rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2)
      W.isUnit_Δ.ne_zero
  obtain ⟨h12, -, -⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hdisc
  have hsep₁ : P.toPoly.Separable := by
    have hnd := (Cubic.discr_ne_zero_iff_roots_nodup ha hsplit).mp hdisc
    rw [Cubic.roots, Cubic.map_toPoly, nodup_roots_iff_of_splits
      ((Polynomial.map_ne_zero_iff (algebraMap K L₁).injective).mpr
        (Cubic.ne_zero_of_a_ne_zero ha)) hsplit] at hnd
    exact (separable_map _).mp hnd
  have : IsGalois K L₁ := IsGalois.of_separable_splitting_field hsep₁
  have h2₁ : ((2 : ℕ) : L₁) ≠ 0 := by
    rw [Nat.cast_ofNat, ← map_ofNat (algebraMap K L₁)]
    exact (map_ne_zero_iff _ (algebraMap K L₁).injective).mpr h2
  let L := SplittingField (X ^ 2 - C (e₂ - e₁) : L₁[X])
  have : IsGalois L₁ L := IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C _ h2₁ (sub_ne_zero.mpr (Ne.symm h12)))
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K L₁ L
  have : FiniteDimensional K L := Module.Finite.trans L₁ L
  obtain ⟨u, hu⟩ := (SplittingField.splits (X ^ 2 - C (e₂ - e₁) : L₁[X])).exists_eval_eq_zero
    (by rw [degree_map, degree_X_pow_sub_C two_pos]; norm_num)
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hu
  set ψ := algebraMap L₁ L
  have hfac : (W.baseChange L).twoTorsionPolynomial.toPoly =
      C 4 * (X - C (ψ e₁)) * (X - C (ψ e₂)) * (X - C (ψ e₃)) := by
    have h := congrArg (Polynomial.map ψ) (Cubic.eq_prod_three_roots ha h3)
    rw [Cubic.map_toPoly, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at h
    rw [hPa, map_ofNat, map_ofNat] at h
    have hmap : (W.baseChange L).twoTorsionPolynomial = Cubic.map (algebraMap K L) P := by
      simp only [twoTorsionPolynomial, Cubic.map, baseChange, map_b₂, map_b₄, map_b₆, map_mul,
        map_ofNat, P]
    rw [hmap, Cubic.map_toPoly, h]
  have he : ψ e₂ ≠ ψ e₁ := fun h ↦ h12 (ψ.injective h).symm
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr h2
  obtain ⟨C, hC⟩ := exists_variableChange_smul_eq_freyCurve_one h2L hfac he (by rw [hu, map_sub])
  exact ⟨L, _, _, ‹_›, ‹_›, C, _, hC⟩
end Field
namespace UniversalLegendre
abbrev Ring : Type := Localization.Away (2 * X * (X - 1) : ℤ[X])
noncomputable abbrev param : Ring := algebraMap ℤ[X] Ring X
noncomputable def curve : WeierstrassCurve Ring := freyCurve 1 (-param)
theorem curve_def : curve = freyCurve 1 (-param) := (rfl)
variable {R : Type*} [CommRing R]
instance : curve.IsElliptic :=
  (OgpMobiusProof.TauCeti.isElliptic_freyCurve_one_neg_iff (l := param)).mpr <| by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Ring) (2 * X * (X - 1) : ℤ[X])
    rwa [map_mul, map_mul, map_sub, map_ofNat, map_one] at h
theorem Ring.ringHom_ext {S : Type*} [Semiring S] {f g : Ring →+* S} (h : f param = g param) :
    f = g :=
  IsLocalization.ringHom_ext (.powers (2 * X * (X - 1) : ℤ[X])) <|
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simpa using h)
noncomputable def lift {l : R} (h : IsUnit (2 * l * (l - 1))) : Ring →+* R :=
  IsLocalization.Away.lift (2 * X * (X - 1) : ℤ[X])
    (g := Polynomial.eval₂RingHom (Int.castRingHom R) l) (by simpa using h)
theorem lift_comp_algebraMap {l : R} (h : IsUnit (2 * l * (l - 1))) :
    (lift h).comp (algebraMap ℤ[X] Ring) = Polynomial.eval₂RingHom (Int.castRingHom R) l :=
  IsLocalization.Away.lift_comp ..
theorem lift_algebraMap {l : R} (h : IsUnit (2 * l * (l - 1))) (p : ℤ[X]) :
    lift h (algebraMap ℤ[X] Ring p) = Polynomial.eval₂RingHom (Int.castRingHom R) l p :=
  IsLocalization.Away.lift_eq ..
@[simp]
theorem lift_param {l : R} (h : IsUnit (2 * l * (l - 1))) : lift h param = l := by
  simp [lift]
theorem comp_lift {S : Type*} [CommRing S] (φ : R →+* S) {l : R} (h : IsUnit (2 * l * (l - 1))) :
    φ.comp (lift h) = lift (l := φ l)
      (by rw [← map_ofNat φ 2, ← map_one φ, ← map_sub, ← map_mul, ← map_mul]; exact h.map φ) := by
  apply Ring.ringHom_ext
  simp
theorem eq_lift {l : R} (h : IsUnit (2 * l * (l - 1))) {f : Ring →+* R} (hf : f param = l) :
    f = lift h := by
  apply Ring.ringHom_ext
  rw [hf, lift_param]
@[simp]
theorem map_lift {l : R} (h : IsUnit (2 * l * (l - 1))) :
    curve.map (lift h) = freyCurve 1 (-l) := by
  simp [curve]
variable {W : WeierstrassCurve R} {x₁ y₁ x₂ y₂ : R} (u : Rˣ)
theorem existsUnique_legendre [W.IsElliptic] (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hψ₁ : W.ψ₂.evalEval x₁ y₁ = 0)
    (hψ₂ : W.ψ₂.evalEval x₂ y₂ = 0) (hu : x₂ - x₁ = u ^ 2) :
    ∃! p : (Ring →+* R) × VariableChange R, p.2.u = u ∧ p.2.r = x₁ ∧ p.2.t = y₁ ∧
      (p.2.u : R) ^ 2 + p.2.r = x₂ ∧ (p.2.u : R) ^ 2 * p.2.s + p.2.t = y₂ ∧
        p.2 • W = curve.map p.1 := by
  have h2 := W.isUnit_two_of_evalEval_ψ₂_eq_zero hψ₁ hψ₂ (hu ▸ (u.isUnit.pow 2))
  obtain ⟨C, ⟨hCu, hCr, hCt, hCx, hCy, B, hC⟩, hCuniq⟩ :=
    existsUnique_variableChange_legendre h2 u h₁ h₂ hψ₁ hψ₂ hu
  have hB : IsUnit (2 * -B * (-B - 1)) := by
    rw [← OgpMobiusProof.TauCeti.isElliptic_freyCurve_one_neg_iff, neg_neg, ← hC]
    infer_instance
  refine ⟨(lift hB, C), ⟨hCu, hCr, hCt, hCx, hCy, ?_⟩,
    fun ⟨f, D⟩ ⟨hDu, hDr, hDt, hDx, hDy, hD⟩ ↦ ?_⟩
  · rw [hC, map_lift, neg_neg]
  rw [curve_def, map_freyCurve, map_one, map_neg] at hD
  obtain rfl : D = C := hCuniq D ⟨hDu, hDr, hDt, hDx, hDy, _, hD⟩
  have hf : f param = -B := by simpa using congrArg a₄ (hD.symm.trans hC)
  rw [eq_lift hB hf]
end UniversalLegendre
end WeierstrassCurve
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsCM
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson WeierstrassCurve TauCeti
private theorem exists_smul_eq_mapW {K : Type*} [Field K] [IsAlgClosed K] (E : WeierstrassCurve K)
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] (C : VariableChange L)
    (W' : WeierstrassCurve L) (h : C • E.baseChange L = W') :
    ∃ (σ : L →+* K) (C' : VariableChange K), C' • E = W'.map σ := by
  let σ : L →ₐ[K] K := IsAlgClosed.lift
  refine ⟨σ.toRingHom, C.map σ.toRingHom, ?_⟩
  have h1 := map_variableChange (W := E.baseChange L) (C := C) (φ := σ.toRingHom)
  rw [h] at h1
  rw [← h1]
  have : (E.baseChange L).map σ.toRingHom = E := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    have : σ.toRingHom.comp (algebraMap K L) = RingHom.id K := by ext x; simp
    rw [this, WeierstrassCurve.map_id]
  rw [this]
private theorem isIntegral_deuringW {K : Type*} [Field K] (B : ValuationSubring K) {c : B} {a : K}
    (h : a ^ 3 * (a ^ 3 - 24) ^ 3 = algebraMap B K c * (a ^ 3 - 27)) : IsIntegral B a := by
  open Polynomial in
  refine ⟨X ^ 3 * (X ^ 3 - 24) ^ 3 - C c * (X ^ 3 - 27), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, eval₂_ofNat]
    rw [h, sub_self]
private theorem isIntegral_legendreW {K : Type*} [Field K] (B : ValuationSubring K) {c : B} {x : K}
    (h : (x ^ 2 + x + 1) ^ 3 = algebraMap B K c * (x ^ 2 * (x + 1) ^ 2)) : IsIntegral B x := by
  open Polynomial in
  refine ⟨(X ^ 2 + X + 1) ^ 3 - C c * (X ^ 2 * (X + 1) ^ 2), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_sub, eval₂_pow, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eval₂_one]
    rw [h, sub_self]
private theorem residue_Δ_ne_zeroW {K : Type*} [Field K] (B : ValuationSubring K)
    (E₁ : WeierstrassCurve B) (h : IsUnit E₁.Δ) : (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  rw [WeierstrassCurve.map_Δ]
  exact (h.map _).ne_zero
private theorem goodModel_deuringW {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (h3 : IsUnit (3 : B)) (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  have h3K : (3 : K) ≠ 0 := by
    have := (h3.map B.subtype).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨L, _, _, _, _, C, a, hC⟩ := exists_variableChange_smul_baseChange_eq_deuringNormalForm E h3K
  obtain ⟨σ, C', hC'⟩ := exists_smul_eq_mapW E C _ hC
  rw [map_deuringNormalForm] at hC'
  set a' := σ a with ha'
  haveI : (deuringNormalForm a').IsElliptic := by rw [← hC']; infer_instance
  have hjeq : (deuringNormalForm a').j = E.j := by convert variableChange_j E C' using 2; exact hC'.symm
  have hΔ : a' ^ 3 - 27 ≠ 0 := ((isElliptic_deuringNormalForm_iff a').mp ‹_›).ne_zero
  obtain ⟨c, hc⟩ : ∃ c : B, (c : K) = E.j := ⟨⟨_, hj⟩, rfl⟩
  have key : a' ^ 3 * (a' ^ 3 - 24) ^ 3 = algebraMap B K c * (a' ^ 3 - 27) := by
    have : algebraMap B K c = E.j := hc
    rw [this, ← hjeq, deuringNormalForm_j, div_mul_cancel₀ _ hΔ]
  obtain ⟨α, hα⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_deuringW B key)
  have hdvd : (α ^ 3 - 27) * (c - (α ^ 9 - 45 * α ^ 6 + 513 * α ^ 3 + 27)) = 3 ^ 6 :=
    IsFractionRing.injective B K (by
      simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, hα]
      linear_combination (-1 : K) * key)
  have hunit : IsUnit (α ^ 3 - 27) := isUnit_of_mul_isUnit_left (hdvd ▸ h3.pow 6)
  have hmap : (deuringNormalForm α).map B.subtype = deuringNormalForm a' := by
    rw [map_deuringNormalForm]; exact congrArg _ hα
  refine ⟨deuringNormalForm α, C', by rw [hC', ← hmap], ?_⟩
  exact residue_Δ_ne_zeroW B _ (by rw [deuringNormalForm_Δ]; exact hunit)
private theorem goodModel_legendreW {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (h2 : IsUnit (2 : B)) (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  have h2K : (2 : K) ≠ 0 := by
    have := (h2.map B.subtype).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨L, _, _, _, _, C, b₀, hC⟩ := exists_variableChange_smul_baseChange_eq_freyCurve_one E h2K
  obtain ⟨σ, C', hC'⟩ := exists_smul_eq_mapW E C _ hC
  rw [map_freyCurve, map_one] at hC'
  set b := σ b₀ with hb
  haveI hell : (freyCurve 1 b).IsElliptic := by rw [← hC']; infer_instance
  have hjeq : (freyCurve 1 b).j = E.j := by convert variableChange_j E C' using 2; exact hC'.symm
  obtain ⟨-, -, hbu, hb1u⟩ := (isElliptic_freyCurve_iff 1 b).mp hell
  have hb0 : b ≠ 0 := hbu.ne_zero
  have hb1 : 1 + b ≠ 0 := hb1u.ne_zero
  obtain ⟨J, hJ⟩ : ∃ c : B, (c : K) = E.j := ⟨⟨_, hj⟩, rfl⟩
  have h256 : IsUnit (256 : B) := by
    rw [show (256 : B) = 2 ^ 8 by norm_num]
    exact h2.pow 8
  set c : B := J * ↑h256.unit⁻¹
  have hc : algebraMap B K c * 256 = algebraMap B K J := by
    rw [← map_ofNat (algebraMap B K) 256, ← map_mul, mul_assoc, h256.val_inv_mul, mul_one]
  have key : (b ^ 2 + b + 1) ^ 3 = algebraMap B K c * (b ^ 2 * (b + 1) ^ 2) := by
    have hden : (1 : K) ^ 2 * b ^ 2 * (1 + b) ^ 2 ≠ 0 := by
      rw [one_pow, one_mul]
      exact mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 hb1)
    have hJ' : algebraMap B K J = (freyCurve 1 b).j := by rw [hjeq]; exact hJ
    rw [freyCurve_j, ← hc, eq_div_iff hden] at hJ'
    have h256K : (256 : K) ≠ 0 := by
      rw [show (256 : K) = 2 ^ 8 by norm_num]
      exact pow_ne_zero 8 h2K
    exact mul_left_cancel₀ h256K (by linear_combination -hJ')
  obtain ⟨β, hβ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_legendreW B key)
  obtain ⟨ς, hς⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_legendreW B (x := b⁻¹) (c := c) (by field_simp; linear_combination key))
  obtain ⟨ρ, hρ⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_legendreW B (x := -(1 + b)⁻¹) (c := c) (by field_simp; linear_combination key))
  have hinj := IsFractionRing.injective B K
  have hβu : IsUnit β := .of_mul_eq_one ς (hinj (by
    rw [map_mul, hβ, hς, mul_inv_cancel₀ hb0, map_one]))
  have hβ1 : IsUnit (1 + β) := .of_mul_eq_one (-ρ) (hinj (by
    rw [map_mul, map_add, map_neg, map_one, hβ, hρ, neg_neg, mul_inv_cancel₀ hb1]))
  have hmap : (freyCurve 1 β).map B.subtype = freyCurve 1 b := by
    rw [map_freyCurve, map_one]; exact congrArg _ hβ
  refine ⟨freyCurve 1 β, C', by rw [hC', ← hmap], ?_⟩
  refine residue_Δ_ne_zeroW B _ ?_
  rw [freyCurve_Δ]
  have : IsUnit (16 : B) := by
    rw [show (16 : B) = 2 ^ 4 by norm_num]; exact h2.pow 4
  simp only [one_pow, one_mul, mul_one]
  exact (this.mul (hβu.pow 2)).mul (hβ1.pow 2)
theorem exists_goodModelW {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  by_cases h3 : IsUnit (3 : B)
  · exact goodModel_deuringW B h3 E hj
  · refine goodModel_legendreW B ?_ E hj
    by_contra h2
    have h2' : (2 : B) ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 h2
    have h3' : (3 : B) ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 h3
    have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
      have e : (1 : B) = 3 - 2 := by norm_num
      rw [e]; exact Ideal.sub_mem _ h3' h2'
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 h1)
open RamanujanPetersson.CM in
private theorem exists_rationalHom_cm_abW {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) (a b : ℤ) :
    ∃ β : (cmLattice ht).weierstrassCurve.toAffine.Point →+
        (cmLattice ht).weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom β ∧
        ∀ P, β (β P) - (2 * a + b * t) • β P + (a ^ 2 + a * b * t + b ^ 2 * (q : ℤ)) • P = 0 := by
  set L := cmLattice ht
  obtain ⟨β, hβ, hβz⟩ := L.exists_isRationalHom_mul (α := (a : ℂ) + b * cmPi t q)
    (mul_mem_cmLattice ht a b)
  refine ⟨β, hβ, fun P => ?_⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hsq := cmPi_sq ht
  have key : ((a : ℂ) + b * cmPi t q) * (((a : ℂ) + b * cmPi t q) * z) -
      ((2 * a + b * t : ℤ) : ℂ) * (((a : ℂ) + b * cmPi t q) * z) +
      ((a ^ 2 + a * b * t + b ^ 2 * (q : ℤ) : ℤ) : ℂ) * z = 0 := by
    push_cast; linear_combination (b : ℂ) ^ 2 * z * hsq
  have hz : ∀ (n : ℤ) (w : ℂ), n • L.weierstrassPoint w = L.weierstrassPoint ((n : ℂ) * w) := by
    intro n w
    rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply, ← map_zsmul, zsmul_eq_mul]
  rw [hβz, hβz, hz, hz, ← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply,
    ← L.weierstrassPointHom_apply, ← map_sub, ← map_add, key, map_zero]
open RamanujanPetersson.CM in
theorem exists_reduction_cmW (p : ℕ) [Fact p.Prime] (t : ℤ) (q : ℕ)
    (ht : t ^ 2 < 4 * (q : ℤ)) (a b : ℤ) (hm : ¬ (p : ℤ) ∣ a ^ 2 + a * b * t + b ^ 2 * q) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (_ : DecidableEq κ)
      (W : WeierstrassCurve κ) (_ : W.IsElliptic) (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      γ * γ - (2 * a + b * t) • γ + (a ^ 2 + a * b * t + b ^ 2 * (q : ℤ)) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
  classical
  set E := (cmLattice ht).weierstrassCurve
  obtain ⟨β, hβ, hrel⟩ := exists_rationalHom_cm_abW ht a b
  have hjE : IsIntegral ℤ E.j := isIntegral_j_cmLattice ht
  obtain ⟨B, hjB, hchar⟩ := exists_valuationSubring_mem_charP p E.j hjE
  set v := B.valuation
  have hvB : v.valuationSubring = B := B.valuationSubring_valuation
  rw [← hvB] at hjB hchar
  have hκ : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    ValuationSubring.isAlgClosed_residueField' _
  obtain ⟨E₁, C, hC, hΔ⟩ := exists_goodModelW v.valuationSubring E hjB
  obtain ⟨W, hW, ν, hν, hνrel⟩ := exists_reduced_rationalHom v E E₁ C hC hΔ hβ _ _ hrel
  obtain ⟨f, hf⟩ := exists_hom_pointMap_eq_of_isRationalHom W hν
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, hκ, hchar, inferInstance,
    W, hW, f, ?_⟩
  exact hom_relation_of_pointMap f _ _ (fun P => by simpa only [hf] using hνrel P)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsCharP
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson RamanujanPetersson.PB TauCeti TauCeti.Isogeny WeierstrassCurve
  WeierstrassCurve.Affine
private theorem exists_traceFrob_eq_ofSepW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W W)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W W) = 0) :
    ∃ W₁ : WeierstrassCurve (GaloisField p n), W₁.IsElliptic ∧ traceFrob W₁ = t := by
  have hp : p.Prime := Fact.out
  haveI : ExpChar κ p := ExpChar.prime hp
  have hq : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hdeg : φ.degree = p ^ n :=
    degree_eq_of_rel W φ t (p ^ n) (by rw [← hq]; exact ht) (by rw [← hq]; exact hrel)
  obtain ⟨C, V, hC, hC', h1, hEq⟩ := exists_descent p n hn hp.one_lt W φ hφ hdeg
  have hV : V.map (iterateFrobenius κ p n) = V := by rw [one_smul] at h1; exact h1
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  let ι0 : GaloisField p n →ₐ[ZMod p] κ := IsAlgClosed.lift
  let ι : GaloisField p n →+* κ := ι0.toRingHom
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  obtain ⟨W₁, hW₁⟩ := exists_model ι (iterateFrobenius κ p n)
    (fun x => by rw [iterateFrobenius_def, hcard]) V hV
  letI : Algebra (GaloisField p n) κ := ι.toAlgebra
  have hW₁' : W₁.map (algebraMap (GaloisField p n) κ) = V := hW₁
  have hell : (C • W).IsElliptic := inferInstance
  subst hW₁'
  haveI hell1 : (W₁.map (algebraMap (GaloisField p n) κ)).IsElliptic := hC ▸ hell
  haveI : W₁.IsElliptic := by
    rw [isElliptic_iff] at hell1 ⊢
    rw [map_Δ] at hell1
    rw [isUnit_iff_ne_zero] at hell1 ⊢
    intro h0; apply hell1; rw [h0, map_zero]
  have hq' : Nat.card (GaloisField p n) = p ^ n := by rw [Nat.card_eq_fintype_card]; exact hcard
  rw [match_frobenius p n hq' W₁ h1] at hEq
  have hinv2 : (C⁻¹)⁻¹ • W = W₁.map (algebraMap (GaloisField p n) κ) := by rw [inv_inv]; exact hC
  have e1 := variableChangeIsogeny_inv_comp C hC hC'
  have e2 := variableChangeIsogeny_inv_comp C⁻¹ hC' hinv2
  have e3 : variableChangeIsogeny (C⁻¹)⁻¹ hinv2 = variableChangeIsogeny C hC :=
    (variableChangeIsogeny_inj _ _ _ _).2 (inv_inv C)
  rw [e3] at e2
  have rel := conj_rel (variableChangeIsogeny C hC) (variableChangeIsogeny C⁻¹ hC') e1 e2 φ t
    ((p : ℤ) ^ n) hrel
  rw [hEq] at rel
  have htr : W₁.frobeniusTrace = t := by
    refine frobeniusTrace_eq_of_rel (κ := κ) W₁ t (baseChangeFrobenius κ W₁)
      (baseChangeFrobenius_def W₁) ?_
    have : (Nat.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by rw [hq']; push_cast; rfl
    rw [this]; exact rel
  exact ⟨W₁, inferInstance, by rw [traceFrob_eq_frobeniusTrace, htr]⟩
theorem exists_traceFrob_eqW_of_root (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (π : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hπ : π * π - t • π + ((p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0) :
    ∃ W₀ : WeierstrassCurve (GaloisField p n), W₀.IsElliptic ∧ traceFrob W₀ = t := by
  obtain ⟨φ, hφ, hrel⟩ := exists_sepDeg_one_aux p n hn t hpt ht W π hπ
  exact exists_traceFrob_eq_ofSepW p n hn t ht W φ hφ hrel
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Relation
section
section
namespace RamanujanPeterssonGeneral.ExistsTwo
open TauCeti.Isogeny WeierstrassCurve.Affine
variable {κ : Type*} [Field κ] (W : WeierstrassCurve.Affine κ) [W.IsElliptic]
theorem pullbackDifferential_eq_zero_of_invariant_ex2 (f : Hom W W)
    (h : f.pullbackDifferential (invariantDifferential W) = 0) : f.pullbackDifferential = 0 := by
  refine LinearMap.ext fun etaVar ↦ ?_
  obtain ⟨c, rfl⟩ := (existsUnique_smul_invariantDifferential W etaVar).exists
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨a, rfl⟩
  · simp
  · rw [Hom.pullbackDifferential_ofIsogeny] at h ⊢
    simp [h]
section Relation
variable [CharP κ 2]
theorem two_zsmul_eq_zero_ex2 {M : Type*} [AddCommGroup M] [Module κ M] (v : M) :
    (2 : ℤ) • v = 0 := by
  have h2 : (2 : κ) = 0 := CharP.ofNat_eq_zero κ 2
  have : ((2 : ℤ) : κ) • v = 0 := by
    rw [Int.cast_ofNat, h2, zero_smul]
  rwa [Int.cast_smul_eq_zsmul] at this
theorem pullbackDifferential_invariant_eq_zero_ex2 (α : Hom W W) (t q : ℤ)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom W W)) :
    α.pullbackDifferential (invariantDifferential W) = 0 := by
  have h1 : (α * α).pullbackDifferential (invariantDifferential W) = 0 := by
    rw [h, Hom.pullbackDifferential_sub_invariantDifferential,
      Hom.pullbackDifferential_zsmul_invariantDifferential, mul_smul, two_zsmul_eq_zero_ex2 (κ := κ)]
    have : (4 * q : ℤ) = 2 * (2 * q) := by ring
    rw [this, Hom.pullbackDifferential_zsmul_invariantDifferential, mul_smul,
      two_zsmul_eq_zero_ex2 (κ := κ)]
    simp
  rcases Hom.eq_zero_or_exists_ofIsogeny α with rfl | ⟨a, rfl⟩
  · simp
  obtain ⟨x, hx⟩ := (existsUnique_smul_invariantDifferential W
    ((Hom.ofIsogeny a).pullbackDifferential (invariantDifferential W))).exists
  have e : (Hom.ofIsogeny a).pullbackDifferential (x • invariantDifferential W) =
      a.fieldPullback x • (Hom.ofIsogeny a).pullbackDifferential (invariantDifferential W) := by
    rw [Hom.pullbackDifferential_ofIsogeny, TauCeti.Isogeny.pullbackDifferential_smul,
      ← Hom.pullbackDifferential_ofIsogeny]
  rw [Hom.mul_def, Hom.pullbackDifferential_comp, LinearMap.comp_apply, ← hx, e, ← hx,
    smul_smul] at h1
  have hx0 : x = 0 := by
    rcases smul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact (map_eq_zero_iff _ a.fieldPullback.injective).mp h3
      · exact h3
    · exact absurd h2 (invariantDifferential_ne_zero W)
  rw [hx0, zero_smul] at hx
  exact hx.symm
end Relation
theorem int_smul_one_eq_zero_ex2 (n : ℤ) (h : n • (1 : Hom W W) = 0) : n = 0 := by
  rw [zsmul_eq_mul] at h
  rw [mul_one] at h
  exact Int.cast_eq_zero.mp h
theorem degree_eq_ex2 (α : Hom W W) (t q : ℤ) (ht : t ^ 2 < 4 * q)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom W W)) : (α.degree : ℤ) = 4 * q := by
  set T := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) α 1 with hT
  set d : ℤ := (α.degree : ℤ) with hd
  have h' := Hom.mul_self_eq_polar_smul_sub_degree α
  rw [← hT, ← hd] at h'
  have e : (T - 2 * t) • α = (d - 4 * q) • (1 : Hom W W) := by
    have := h'.symm.trans h
    rw [sub_smul, sub_smul]
    linear_combination (norm := module) this
  by_cases hm : T - 2 * t = 0
  · rw [hm, zero_smul] at e
    have := int_smul_one_eq_zero_ex2 W (d - 4 * q) e.symm
    omega
  · exfalso
    set m := T - 2 * t
    set c := d - 4 * q
    have e2 : (m • α) * (m • α) = (c • (1 : Hom W W)) * (c • (1 : Hom W W)) := by rw [e]
    have e3 : (c * c - 2 * t * m * c + 4 * q * m * m) • (1 : Hom W W) = 0 := by
      have : (m • α) * (m • α) = (m * m) • (α * α) := by
        rw [smul_mul_smul_comm]
      rw [this, h] at e2
      simp only [smul_mul_smul_comm, mul_one, smul_sub, smul_smul] at e2
      have e4 : (m * m * (2 * t)) • α = (2 * t * m) • (m • α) := by
        rw [smul_smul]; ring_nf
      rw [e4, e] at e2
      simp only [smul_smul] at e2
      linear_combination (norm := module) -e2
    have := int_smul_one_eq_zero_ex2 W _ e3
    nlinarith [sq_nonneg (c - t * m), sq_pos_of_ne_zero hm]
section Torsion
variable {κ' : Type*} [Field κ'] [ExpChar κ' 2] (E : WeierstrassCurve κ') [E.IsElliptic]
open scoped Classical in
theorem pointMap_eq_zero_of_two_nsmul_eq_zero_ex2 (α : Hom E.toAffine E.toAffine) (t q : ℤ)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom E.toAffine E.toAffine))
    (P : E.toAffine.Point) (hP : 2 • P = 0) : α.pointMap P = 0 := by
  have hP' : (2 : ℤ) • P = 0 := by rw [← natCast_zsmul] at hP; simpa using hP
  have h2Q : (2 : ℤ) • α.pointMap P = 0 := by
    exact (Hom.pointMap_zsmul α 2 P).symm.trans (by rw [hP', Hom.pointMap_zero])
  have hQQ : α.pointMap (α.pointMap P) = 0 := by
    have e : (α * α).pointMap P = α.pointMap (α.pointMap P) := by
      rw [Hom.mul_def, Hom.comp_pointMap]
    rw [← e, h, Hom.sub_pointMap, Hom.zsmul_pointMap, Hom.zsmul_pointMap, Hom.one_def,
      Hom.id_pointMap, mul_comm (2 : ℤ) t, mul_smul, h2Q, smul_zero,
      show (4 * q : ℤ) = q * 2 * 2 by ring, mul_smul, mul_smul, hP', smul_zero, smul_zero,
      sub_zero]
  by_contra hQ0
  have h2Qn : (2 : ℕ) • α.pointMap P = 0 := by
    have := h2Q
    rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at this
  have hcyc := WeierstrassCurve.torsionBy_eq_zmultiples 2 E (Q := α.pointMap P) h2Qn hQ0
  have hPm : P ∈ AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) := by
    refine (Submodule.mem_torsionBy_iff _ _).2 ?_
    simpa using hP'
  have hPm' : P ∈ AddSubgroup.zmultiples (α.pointMap P) := hcyc ▸ hPm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hPm'
  have : α.pointMap P = 0 := by
    calc α.pointMap P = α.pointMap (k • α.pointMap P) := by rw [hk]
      _ = 0 := by rw [Hom.pointMap_zsmul, hQQ, smul_zero]
  exact hQ0 this
theorem pointMap_eq_zero_of_two_nsmul_eq_zero_ex2' [DecidableEq κ']
    (α : Hom E.toAffine E.toAffine) (t q : ℤ)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom E.toAffine E.toAffine))
    (P : E.toAffine.Point) (hP : 2 • P = 0) : α.pointMap P = 0 := by
  obtain rfl : ‹DecidableEq κ'› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  exact pointMap_eq_zero_of_two_nsmul_eq_zero_ex2 E α t q h P hP
end Torsion
end RamanujanPeterssonGeneral.ExistsTwo
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Kernel
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁ W₂)
theorem valuation_fieldPullback_lt_one_ex2 {Q : W₁.Point} {x' y' : F}
    {h' : W₂.Nonsingular x' y'} (hQ : (Hom.ofIsogeny φ).pointMap Q = .some x' y' h')
    {z : W₂.FunctionField}
    (hz : (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1)).valuation z < 1) :
    (pointEquivDegreeOnePlace W₁ Q).1.valuation (φ.fieldPullback z) < 1 := by
  have he := Hom.isEquiv_comap_pointMap_ofIsogeny φ Q
  rw [hQ, coe_pointEquivDegreeOnePlace_some] at he
  have := (Valuation.isEquiv_iff_val_lt_one.mp he).mpr hz
  rwa [Valuation.comap_apply, RingHom.coe_coe] at this
theorem translation_fieldPullback_of_forall_exists_ex2 {P : W₁.Point} {z : W₂.FunctionField}
    (hz : ∀ (x' y' : F) (h' : W₂.Nonsingular x' y'), ∃ c : F,
      (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h'.1)).valuation
        (z - algebraMap F W₂.FunctionField c) < 1) :
    translation W₁ (Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) =
      φ.fieldPullback (translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) z) := by
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P) with hσ
  set ρ := translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) with hρ
  set g := σ (φ.fieldPullback z) - φ.fieldPullback (ρ z) with hg
  have hzero : ∀ Q : W₁.Point, (Hom.ofIsogeny φ).pointMap Q ≠ 0 → (Hom.ofIsogeny φ).pointMap (Q + P) ≠ 0 →
      (pointEquivDegreeOnePlace W₁ Q).1.valuation g < 1 := by
    intro Q hQ hQP
    obtain ⟨x', y', h', hQP'⟩ : ∃ x' y' h', (Hom.ofIsogeny φ).pointMap (Q + P) = .some x' y' h' := by
      cases h : (Hom.ofIsogeny φ).pointMap (Q + P) with
      | zero => exact (hQP h).elim
      | some x' y' h' => exact ⟨x', y', h', rfl⟩
    obtain ⟨x'', y'', h'', hQ'⟩ : ∃ x' y' h', (Hom.ofIsogeny φ).pointMap Q = .some x' y' h' := by
      cases h : (Hom.ofIsogeny φ).pointMap Q with
      | zero => exact (hQ h).elim
      | some x' y' h' => exact ⟨x', y', h', rfl⟩
    obtain ⟨c, hc⟩ := hz x' y' h'
    have hσval : (pointEquivDegreeOnePlace W₁ Q).1.valuation
        (σ (φ.fieldPullback z) - algebraMap F W₁.FunctionField c) < 1 := by
      have hsmul : σ • (pointEquivDegreeOnePlace W₁ (Q + P)).1 =
          (pointEquivDegreeOnePlace W₁ Q).1 := by
        rw [hσ, translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
      have hval := valuation_fieldPullback_lt_one_ex2 φ hQP' hc
      rw [map_sub, AlgHom.commutes] at hval
      rw [← σ.commutes c, ← map_sub, ← hsmul, Place.valuation_smul_apply]
      exact hval
    have hρval : (Place.ofPrime F W₂.FunctionField (CoordinateRing.pointPlace h''.1)).valuation
        (ρ z - algebraMap F W₂.FunctionField c) < 1 := by
      have hsmul : ρ • (pointEquivDegreeOnePlace W₂ ((Hom.ofIsogeny φ).pointMap (Q + P))).1 =
          (pointEquivDegreeOnePlace W₂ ((Hom.ofIsogeny φ).pointMap Q)).1 := by
        rw [hρ, translation_smul_pointEquivDegreeOnePlace, Hom.pointMap_add, add_sub_cancel_right]
      rw [hQP', hQ', coe_pointEquivDegreeOnePlace_some, coe_pointEquivDegreeOnePlace_some]
        at hsmul
      rw [← ρ.commutes c, ← map_sub, ← hsmul, Place.valuation_smul_apply]
      exact hc
    have hval := valuation_fieldPullback_lt_one_ex2 φ hQ' hρval
    rw [map_sub, AlgHom.commutes] at hval
    rw [hg, ← sub_sub_sub_cancel_right _ _ (algebraMap F W₁.FunctionField c)]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hσval hval)
  by_contra hne
  have hg0 : g ≠ 0 := sub_ne_zero.mpr hne
  have hfib : {Q : W₁.Point | (Hom.ofIsogeny φ).pointMap Q = 0 ∨ (Hom.ofIsogeny φ).pointMap (Q + P) = 0}.Finite :=
    (Hom.finite_setOf_pointMap_eq (Hom.ofIsogeny_ne_zero φ) 0).union
      ((Hom.finite_setOf_pointMap_eq (Hom.ofIsogeny_ne_zero φ) 0).preimage (add_left_injective P).injOn)
  have hf : Function.Injective fun Q : W₁.Point ↦ (pointEquivDegreeOnePlace W₁ Q).1 :=
    Subtype.val_injective.comp (pointEquivDegreeOnePlace W₁).injective
  refine ((Set.infinite_image_iff hf.injOn).mpr hfib.infinite_compl).mono ?_
    (Place.finite_setOf_ord_pos W₁.isFunctionField g)
  rintro _ ⟨Q, hQ, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hQ
  exact (Place.valuation_lt_one_iff_ord_pos _ hg0).mp (hzero Q hQ.1 hQ.2)
theorem translation_fieldPullback_ex2 (P : W₁.Point) (z : W₂.FunctionField) :
    translation W₁ (Point.equivBaseChangeSelf W₁ P) (φ.fieldPullback z) =
      φ.fieldPullback (translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P)) z) := by
  set σ := translation W₁ (Point.equivBaseChangeSelf W₁ P)
  set ρ := translation W₂ (Point.equivBaseChangeSelf W₂ ((Hom.ofIsogeny φ).pointMap P))
  have hcoord : (σ.toAlgHom.comp φ.fieldPullback).comp
      (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) =
      (φ.fieldPullback.comp ρ.toAlgHom).comp
        (IsScalarTower.toAlgHom F W₂.CoordinateRing W₂.FunctionField) := by
    refine CoordinateRing.algHom_ext ?_ ?_
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        ← AdjoinRoot.mk_C, ← genericX_def]
      exact translation_fieldPullback_of_forall_exists_ex2 φ fun x' _ h' ↦
        ⟨x', valuation_pointPlace_genericX_sub_lt_one W₂ h'.1⟩
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        ← AdjoinRoot.mk_X, ← genericY_def]
      exact translation_fieldPullback_of_forall_exists_ex2 φ fun _ y' h' ↦
        ⟨y', valuation_pointPlace_genericY_sub_lt_one W₂ h'.1⟩
  have hext := IsFractionRing.ringHom_ext (A := W₂.CoordinateRing) (K := W₂.FunctionField)
    (f1 := (σ.toAlgHom.comp φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField))
    (f2 := (φ.fieldPullback.comp ρ.toAlgHom : W₂.FunctionField →+* W₁.FunctionField))
    fun x ↦ AlgHom.congr_fun hcoord x
  exact RingHom.congr_fun hext z
theorem mem_ker_of_pointMap_eq_zero_ex2 {P : W₁.Point} (hP : (Hom.ofIsogeny φ).pointMap P = 0) :
    Point.equivBaseChangeSelf W₁ P ∈ φ.ker := by
  refine mem_ker_iff.mpr fun _ hz ↦ ?_
  obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.mp hz
  rw [translation_fieldPullback_ex2, hP, map_zero, translation_zero, AlgEquiv.one_apply]
end TauCeti.Isogeny
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Factor
section
section
namespace TauCeti.Isogeny
open WeierstrassCurve.Affine
variable {κ : Type*} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [ExpChar κ 2]
  (E : WeierstrassCurve.Affine κ) [E.IsElliptic]
theorem two_dvd_inseparableDegree_of_not_separable_ex2 {E₂ : WeierstrassCurve.Affine κ}
    (a : Isogeny E E₂) (h : ¬ Algebra.IsSeparable a.fieldPullback.fieldRange E.FunctionField) :
    2 ∣ a.inseparableDegree := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a.inseparableDegree = 2 ^ r :=
    a.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ 2
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact absurd ((inseparableDegree_eq_one_iff_isSeparable a).1 (by simpa using hr)) h
  · rw [hr]; exact dvd_pow_self 2 hr0.ne'
theorem fieldRange_le_relFrob_iff_ex2 {E₂ : WeierstrassCurve.Affine κ} (a : Isogeny E E₂) :
    a.fieldPullback.fieldRange ≤ (relativeFrobeniusIsogeny 2 E).fieldPullback.fieldRange ↔
      2 ∣ a.inseparableDegree := by
  have := fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff 2 a (n := 1)
  rwa [fieldRange_iterateRelativeFrobeniusIsogeny, pow_one, ← fieldRange_relativeFrobeniusIsogeny] at this
theorem exists_comp_mulBy_two_ex2 (a : Isogeny E E)
    (hins : ¬ Algebra.IsSeparable a.fieldPullback.fieldRange E.FunctionField)
    (hker : ∀ P : E.Point, 2 • P = 0 → (Hom.ofIsogeny a).pointMap P = 0)
    (hdeg : 4 ∣ a.degree) :
    ∃ χ : Isogeny E E, χ.comp (mulByIntIsogenyOfNeZero E (n := ((2 : ℕ) : ℤ))
      (mod_cast expChar_ne_zero κ 2)) = a := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Isogeny (E.map (frobenius κ 2)) E,
      a₁.comp (relativeFrobeniusIsogeny 2 E) = a := by
    obtain ⟨a₁, h, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le (relativeFrobeniusIsogeny 2 E) a).2
      ((fieldRange_le_relFrob_iff_ex2 E a).2 (two_dvd_inseparableDegree_of_not_separable_ex2 E a hins))
    exact ⟨a₁, h⟩
  suffices ∃ χ : Isogeny E E, χ.comp (verschiebungIsogeny 2 E) = a₁ by
    obtain ⟨χ, hχ⟩ := this
    exact ⟨χ, by rw [← verschiebungIsogeny_comp_relativeFrobeniusIsogeny, ← comp_assoc, hχ, ha₁]⟩
  rcases isSeparable_or_isPurelyInseparable_verschiebungIsogeny 2 E with hVs | hVp
  · haveI := hVs
    have hcard := card_ker_eq_degree (verschiebungIsogeny 2 E)
    obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_ker_le hcard a₁).2 (by
      intro Q hQ
      obtain ⟨Q₀, rfl⟩ := (Point.equivBaseChangeSelf _).surjective Q
      rw [mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom] at hQ
      obtain ⟨P, rfl⟩ := Hom.pointMap_surjective
        (Hom.ofIsogeny_ne_zero (relativeFrobeniusIsogeny 2 E)) Q₀
      have h2 : 2 • P = 0 := by
        rw [← pointMap_verschiebungIsogeny_pointMap_relativeFrobeniusIsogeny]; exact hQ
      apply mem_ker_of_pointMap_eq_zero_ex2
      have := hker P h2
      rwa [← ha₁, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap] at this)
    exact ⟨χ, hχ⟩
  · set F := relativeFrobeniusIsogeny 2 E with hF
    set V := verschiebungIsogeny 2 E with hV
    have hVsep : V.separableDegree = 1 := (separableDegree_eq_one_iff_isPurelyInseparable V).2 hVp
    have hFsep : F.separableDegree = 1 := separableDegree_relativeFrobeniusIsogeny 2 E
    have hFinj : ∀ P : E.Point, (Hom.ofIsogeny F).pointMap P = 0 → P = 0 := fun P hP => by
      have := mem_ker_of_pointMap_eq_zero_ex2 F hP
      rw [ker_eq_bot_of_separableDegree_eq_one hFsep] at this
      simpa using this
    have hE2 : ∀ P : E.Point, 2 • P = 0 → P = 0 := fun P hP => by
      have hM : (mulByIntIsogenyOfNeZero E (n := ((2 : ℕ) : ℤ))
          (mod_cast expChar_ne_zero κ 2)).separableDegree = 1 := by
        rw [← verschiebungIsogeny_comp_relativeFrobeniusIsogeny, separableDegree_comp, hVsep,
          hFsep]
      have := (mem_ker_mulByIntIsogenyOfNeZero_iff E (n := ((2 : ℕ) : ℤ))
        (mod_cast expChar_ne_zero κ 2) (P := Point.equivBaseChangeSelf E P)).2
        (by rw [← map_zsmul, natCast_zsmul, hP, map_zero])
      rw [ker_eq_bot_of_separableDegree_eq_one hM] at this
      simpa using this
    have h2 : 2 ∣ a₁.inseparableDegree := by
      by_contra hn
      obtain ⟨r, hr⟩ : ∃ r : ℕ, a₁.inseparableDegree = 2 ^ r :=
        a₁.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ 2
      have hr0 : r = 0 := by
        by_contra h0; exact hn (hr ▸ dvd_pow_self 2 h0)
      have hsep : Algebra.IsSeparable a₁.fieldPullback.fieldRange
          (E.map (frobenius κ 2)).FunctionField :=
        (inseparableDegree_eq_one_iff_isSeparable a₁).1 (by rw [hr, hr0]; rfl)
      have hdeg2 : a.degree = a₁.degree * 2 := by
        rw [← ha₁, degree_comp, hF, degree_relativeFrobeniusIsogeny]
      have hev : 2 ∣ a₁.degree := by omega
      have hcard := card_ker_eq_degree a₁
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := a₁.ker) 2 (hcard ▸ hev)
      obtain ⟨Q₀, hQ₀⟩ := (Point.equivBaseChangeSelf (E.map (frobenius κ 2))).surjective x.1
      have hx0 : x ≠ 0 := fun h => by simp [h] at hx
      have hQ0 : Q₀ ≠ 0 := fun h => hx0 (Subtype.ext (by rw [← hQ₀, h]; simp))
      have hQ2 : 2 • Q₀ = 0 := by
        apply (Point.equivBaseChangeSelf (E.map (frobenius κ 2))).injective
        rw [map_nsmul, hQ₀, map_zero]
        have := addOrderOf_nsmul_eq_zero x
        rw [hx] at this
        exact congrArg Subtype.val this
      obtain ⟨P, rfl⟩ := Hom.pointMap_surjective (Hom.ofIsogeny_ne_zero F) Q₀
      have hmap : (Hom.ofIsogeny F).pointMap (2 • P) = 2 • (Hom.ofIsogeny F).pointMap P :=
        by simpa only [Hom.pointMapHom_apply] using map_nsmul (Hom.pointMapHom (Hom.ofIsogeny F)) 2 P
      have h2P : 2 • P = 0 := hFinj _ (by rw [hmap, hQ2])
      have hP0 := hE2 P h2P
      exact hQ0 (by rw [hP0, Hom.pointMap_zero])
    set F' := relativeFrobeniusIsogeny 2 (E.map (frobenius κ 2)) with hF'
    have hVdeg : V.degree = 2 := by rw [hV, degree_verschiebungIsogeny]
    have hVle : V.fieldPullback.fieldRange ≤ F'.fieldPullback.fieldRange := by
      rw [fieldRange_le_relFrob_iff_ex2]
      rw [inseparableDegree_eq_degree_of_isPurelyInseparable V, hVdeg]
    have hVeq : V.fieldPullback.fieldRange = F'.fieldPullback.fieldRange := by
      refine IntermediateField.eq_of_le_of_finrank_eq' hVle ?_
      rw [← degree_def, ← degree_def, hVdeg, hF', degree_relativeFrobeniusIsogeny]
    have hle : a₁.fieldPullback.fieldRange ≤ V.fieldPullback.fieldRange := by
      rw [hVeq]; exact (fieldRange_le_relFrob_iff_ex2 _ a₁).2 h2
    obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le V a₁).2 hle
    exact ⟨χ, hχ⟩
end TauCeti.Isogeny
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem exists_eq_two_mul_of_insep {κ : Type*} [Field κ] [IsAlgClosed κ] [CharP κ 2]
    [DecidableEq κ] (W : WeierstrassCurve κ) [W.IsElliptic]
    (α : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hins : α.pullbackDifferential = 0)
    (hker : ∀ P : W.toAffine.Point, 2 • P = 0 → α.pointMap P = 0)
    (hdeg : 4 ∣ α.degree) :
    ∃ β : TauCeti.Isogeny.Hom W.toAffine W.toAffine, α = 2 • β := by
  haveI : ExpChar κ 2 := ExpChar.prime Nat.prime_two
  rcases eq_or_ne α 0 with rfl | hα0
  · exact ⟨0, by simp⟩
  set a := TauCeti.Isogeny.Hom.toIsogeny hα0 with hadef
  have ha : TauCeti.Isogeny.Hom.ofIsogeny a = α := TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny hα0
  have hasep : ¬ Algebra.IsSeparable a.fieldPullback.fieldRange W.toAffine.FunctionField := by
    intro h
    apply (TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero a).1 h
    rw [← TauCeti.Isogeny.Hom.pullbackDifferential_ofIsogeny, ha, hins]
    rfl
  have hdeg' : 4 ∣ a.degree := by
    rw [← TauCeti.Isogeny.Hom.degree_ofIsogeny, ha]; exact hdeg
  obtain ⟨χ, hχ⟩ := TauCeti.Isogeny.exists_comp_mulBy_two_ex2 W.toAffine a hasep
    (fun P hP => by rw [ha]; exact hker P hP) hdeg'
  refine ⟨TauCeti.Isogeny.Hom.ofIsogeny χ, ?_⟩
  rw [← ha, ← hχ, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
  have hM : TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.mulByIntIsogenyOfNeZero W.toAffine
      (n := ((2 : ℕ) : ℤ)) (mod_cast expChar_ne_zero κ 2)) =
      (2 : ℕ) • TauCeti.Isogeny.Hom.id W.toAffine := by
    simp only [TauCeti.Isogeny.mulByIntIsogenyOfNeZero]
    rw [TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, natCast_zsmul]
  rw [hM, TauCeti.Isogeny.Hom.comp_nsmul, TauCeti.Isogeny.Hom.comp_id]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Exists
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset WeierstrassCurve
theorem exists_traceFrob_eqW_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ∃ W : WeierstrassCurve (GaloisField p n), W.IsElliptic ∧ traceFrob W = t := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ¬ (p : ℤ) ∣ c ^ 2 + t * c + (p : ℤ) ^ n := by
    by_cases h1 : (p : ℤ) ∣ 1 ^ 2 + t * 1 + (p : ℤ) ^ n
    · refine ⟨2, fun h2 => ?_⟩
      have a1 : (p : ℤ) ∣ 1 + t :=
        (dvd_add_left hpn).1 (by simpa using h1 : (p : ℤ) ∣ (1 + t) + (p : ℤ) ^ n)
      have a2 : (p : ℤ) ∣ 4 + 2 * t :=
        (dvd_add_left hpn).1 (by simpa [add_assoc, mul_comm] using h2 :
          (p : ℤ) ∣ (4 + 2 * t) + (p : ℤ) ^ n)
      have a3 : (p : ℤ) ∣ 2 := by
        have e : (2 : ℤ) = (4 + 2 * t) - 2 * (1 + t) := by ring
        rw [e]; exact dvd_sub a2 (dvd_mul_of_dvd_right a1 2)
      have := Int.le_of_dvd (by norm_num) a3
      omega
    · exact ⟨1, h1⟩
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cmW p t (p ^ n) (by exact_mod_cast ht)
    c 1 (by simpa [mul_comm, add_comm, add_left_comm] using
      (by exact_mod_cast hc : ¬ (p : ℤ) ∣ c ^ 2 + t * c + ((p ^ n : ℕ) : ℤ)))
  refine exists_traceFrob_eqW_of_root p n hn t hpt ht W (γ - c • (1 : TauCeti.Isogeny.Hom
    W.toAffine W.toAffine)) ?_
  have h2 := hγ
  push_cast at h2
  rw [← h2]
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, add_smul, one_smul, mul_one]
  module
theorem exists_traceFrob_eqW_two (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (2 : ℤ) ∣ t)
    (ht : t ^ 2 < 4 * (2 : ℤ) ^ n) :
    ∃ W : WeierstrassCurve (GaloisField 2 n), W.IsElliptic ∧ traceFrob W = t := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : ¬ ((2 : ℕ) : ℤ) ∣ 1 ^ 2 + 1 * 2 * t + 2 ^ 2 * (((2 ^ n : ℕ)) : ℤ) := by
    push_cast; omega
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cmW 2 t (2 ^ n)
    (by push_cast; exact ht) 1 2 hm
  set α : TauCeti.Isogeny.Hom W.toAffine W.toAffine := γ - 1 with hαdef
  have hαα : α * α = γ * γ - (2 : ℤ) • γ + (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
    rw [hαdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]
    module
  have hrel : α * α = (2 * t) • α - (4 * (2 : ℤ) ^ n) •
      (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
    rw [hαα, hαdef]
    push_cast at hγ
    linear_combination (norm := module) hγ
  have hdeg := ExistsTwo.degree_eq_ex2 W.toAffine α t (2 ^ n) ht hrel
  have hins := ExistsTwo.pullbackDifferential_eq_zero_of_invariant_ex2 W.toAffine α
    (ExistsTwo.pullbackDifferential_invariant_eq_zero_ex2 W.toAffine α t _ hrel)
  have hker : ∀ P : W.toAffine.Point, 2 • P = 0 → α.pointMap P = 0 := fun P hP =>
    ExistsTwo.pointMap_eq_zero_of_two_nsmul_eq_zero_ex2' W α t _ hrel P hP
  have h4 : 4 ∣ α.degree := by
    have : α.degree = 4 * 2 ^ n := by exact_mod_cast hdeg
    exact ⟨2 ^ n, this⟩
  obtain ⟨β, hβ⟩ := exists_eq_two_mul_of_insep W α hins hker h4
  have hββ : β * β - t • β + ((2 : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
    have h0 : (4 : ℤ) • (β * β - t • β + ((2 : ℤ) ^ n) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) = 0 := by
      have hβ' : α = (2 : ℤ) • β := by rw [hβ, ← natCast_zsmul]; rfl
      have := hrel
      rw [hβ', smul_mul_smul_comm, smul_smul] at this
      linear_combination (norm := module) this
    rw [zsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (four_ne_zero : (4 : ℤ) ≠ 0))
  exact exists_traceFrob_eqW_of_root 2 n hn t hpt ht W β hββ
theorem exists_traceFrob_eqW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ∃ W : WeierstrassCurve (GaloisField p n), W.IsElliptic ∧ traceFrob W = t := by
  by_cases hp2 : p = 2
  · subst hp2; exact exists_traceFrob_eqW_two n hn t hpt ht
  · exact exists_traceFrob_eqW_odd p hp2 n hn t hpt ht
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Quotient
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti Waterhouse
open scoped WeierstrassCurve
theorem exists_quotientW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} [Fact p.Prime] [ExpChar F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (G : AddSubgroup (GeomPt W)) (hGfin : Finite G) (hGp : (Nat.card G).Coprime p)
    (hG : ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W.toAffine)) P ∈ G) :
    ∃ (W' : WeierstrassCurve F) (_ : W'.IsElliptic) (φ : Isogeny W.toAffine W'.toAffine),
      geomKer φ = G ∧ φ.degree = Nat.card G := by
  classical
  haveI : CharP F p := by
    rcases ‹ExpChar F p› with _ | ⟨_, hc⟩
    · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
    · assumption
  let Φ : AddSubgroup ((W⁄(AlgebraicClosure F)).toAffine.Point) := G
  haveI : Finite Φ := hGfin
  have hΦ : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ P ∈ Φ,
      Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ := fun σ =>
    galois_stable_of_frob_stable (p := p) W G hG σ
  obtain ⟨V₀, hV₀, ψ, hdeg, hinsep, hker⟩ :=
    exists_velu_descent (K := AlgebraicClosure F) W Φ hΦ
  haveI : Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (Isogeny.inseparableDegree_eq_one_iff_isSeparable ψ).1 hinsep
  haveI : Algebra.IsSeparable (ψ.map (algebraMap F (AlgebraicClosure F))).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))).FunctionField :=
    Isogeny.isSeparable_map ψ _
  have hgk : geomKer ψ = G := by
    ext P
    rw [mem_geomKer_iff ψ P, hker]
    exact AddSubgroup.mem_map_iff_mem
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W⁄(AlgebraicClosure F)).toAffine).injective
  exact ⟨V₀, hV₀, ψ, hgk, hdeg⟩
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Basic
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson TauCeti TauCeti.Isogeny Waterhouse
abbrev EndFW {F : Type*} [Field F] (W : WeierstrassCurve F) : Type _ :=
  TauCeti.Isogeny.Hom W.toAffine W.toAffine
def frobEnd_volc {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) : EndFW W :=
  TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny W.toAffine)
theorem endIndexW_eq {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic] :
    endIndexW W =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({frobEnd_volc W} : Set (EndFW W)))).toAddSubgroup.index := by
  unfold endIndexW frobEnd_volc; rw [dite_eq_left (inferInstance : W.IsElliptic)]
def EndStableW {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic] (G : AddSubgroup (GeomPt W)) : Prop :=
  ∀ α : EndFW W, ∀ P ∈ G, act α P ∈ G
theorem frob_mem_of_endStableW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) [W.IsElliptic]
    (G : AddSubgroup (GeomPt W)) (hG : EndStableW W G) :
    ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W.toAffine)) P ∈ G :=
  fun P hP => hG _ P hP
theorem traceFrob_eq_of_isogeny_volc {F : Type*} [Field F] [Fintype F]
    (W W' : WeierstrassCurve F) [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) : traceFrob W' = traceFrob W := by
  rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace]
  exact (φ.frobeniusTrace_eq).symm
theorem exists_generator_torsion_volc {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    [Fact p.Prime] [ExpChar F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) (N : ℕ) (hN0 : 0 < N) (hN : N.Coprime p)
    [DecidableEq (AlgebraicClosure F)] :
    ∃ P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • P = 0 ∧
      ∀ Q : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point, N • Q = 0 →
        ∃ α : TauCeti.Isogeny.Hom W.toAffine W.toAffine,
          (α.map (algebraMap F (AlgebraicClosure F))).pointMap P = Q := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_of_prime_pow (endAct W) N hN0 (fun ℓ hℓ hℓN => by
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hne : ℓ ≠ p := by
      rintro rfl
      exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).1 hN.symm hℓN |>.elim
    exact exists_generator_prime_pow W (by rw [← Nat.card_eq_fintype_card]; exact sq_lt_four_card_of_isOrdinary W hW) ℓ hne (N.factorization ℓ))
  exact ⟨P, hP, fun Q hQ => by
    obtain ⟨r, hr⟩ := hgen Q hQ
    exact ⟨r, by rw [← endAct_apply]; exact hr⟩⟩
theorem isDiscMod_endIndexW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic]
    (hpt : ¬ (p : ℤ) ∣ traceFrob W) :
    IsDiscMod ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (endIndexW W : ℤ) ^ 2) := by
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hW : W.IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hpt
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  obtain ⟨ω, s, m, -, -, h⟩ := exists_basis_endW p n hn W hW
  have hf : ((endIndexW W : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hpos.ne')
  rw [← h, Int.mul_ediv_cancel_left _ hf]
  unfold IsDiscMod
  have hs : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one s with h0 | h1
    · left
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ s := Int.dvd_of_emod_eq_zero h0
      subst hk; ring_nf; omega
    · right
      obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
      subst hk; ring_nf; omega
  omega
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.EndEmb
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open TauCeti
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem exists_endEmbedding_volc (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) :
    ∃ ι : Isogeny.Hom W'.toAffine W'.toAffine →+*
        FractionRing (OrdinaryEnd hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (OrdinaryEnd hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W'.toAffine)) =
        algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm (frobEnd_volc W)) := by
  classical
  set e := OrdinaryEnd.ringEquiv hW with he
  set K := FractionRing (OrdinaryEnd hW) with hK
  let T : Hom W'.toAffine W'.toAffine →+ K :=
    { toFun := fun β => algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ β))
      map_zero' := by
        have : sandwich φ 0 = 0 := (sandwich_eq_zero φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_add] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    show algebraMap _ K (e.symm (sandwich φ β)) * algebraMap _ K (e.symm (sandwich φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwich φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mul, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    show algebraMap _ K (e.symm (sandwich φ 1)) = _
    rw [sandwich_one, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom W'.toAffine W'.toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        show T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
        rw [div_mul_div_comm, hTmul]
        exact (mul_div_mul_left _ _ hN).symm
      map_zero' := by simp
      map_add' := fun β β' => by simp [add_div] }
  refine ⟨ι, ?_, ?_, ?_⟩
  · intro β β' h
    have h1 : T β = T β' := by
      have := congrArg (fun z => z * (φ.degree : K)) h
      simpa [ι, hN] using this
    have h2 : T (β - β') = 0 := by rw [map_sub, h1, sub_self]
    have h3 : sandwich φ (β - β') = 0 := by
      have : algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zero φ _).1 h3)
  · intro β
    show algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    show T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwich φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny W'.toAffine)) =
        (φ.degree : ℤ) • frobEnd_volc W := by
      unfold sandwich frobEnd_volc
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    show T _ / (φ.degree : K) = _
    show algebraMap _ K (e.symm (sandwich φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.EndData
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem exists_endDataW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] (hW : W.IsOrdinary p) :
    ∃ (a c s m : ℤ) (ω : TauCeti.OrdinaryEnd hW),
      Function.Bijective (coordMap ω) ∧ ω ^ 2 = s * ω - m ∧
      (TauCeti.OrdinaryEnd.ringEquiv hW).symm (frobEnd_volc W) = (a : TauCeti.OrdinaryEnd hW) + c * ω ∧
      c.natAbs = endIndexW W := by
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob W = W.frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [htr]; exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  have hend : endIndexW W =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({frobEnd_volc W} : Set (EndFW W)))).toAddSubgroup.index := by
    exact endIndexW_eq W
  rw [hend]
  set t := traceFrob W with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := W)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd_volc W * frobEnd_volc W = (t : EndFW W) * frobEnd_volc W - ((p ^ n : ℕ) : EndFW W) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      W.toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd_volc
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd_volc W)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd_volc W) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd_volc W)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({frobEnd_volc W} : Set (EndFW W)))).toAddSubgroup.index
      = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd_volc W))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  refine ⟨a, c, s, m, ω, hb, hω, hπ', ?_⟩
  rw [← hind]
end RamanujanPeterssonGeneral
end
end
