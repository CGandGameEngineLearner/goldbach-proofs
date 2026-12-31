import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.CenterQuotient
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic.FinCases

namespace LanglandsBCKit.GlobalInterfaces

/-! A unit pivot makes every positive real character of projective
GL₂ trivial. In particular the Haar measure is right invariant. -/

noncomputable section
namespace LanglandsBCGlobal.Projective

open Matrix MeasureTheory Centered
open scoped NNReal

variable {R : Type*} [CommRing R]

abbrev GL2 (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

def shear (t : R) : GL2 R :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

def lower (t : R) : GL2 R :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

def reflect : GL2 R :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

def exchange : GL2 R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two],
    by simp [one_fin_two]⟩

variable (χ : GL2 R →* ℝ≥0)

theorem mirrored (g b : GL2 R) (h : g * b * g = b) : χ g = 1 := by
  have hχ : χ b ≠ 0 := (Group.isUnit b).map χ |>.ne_zero
  apply (sq_eq_sq₀ zero_le zero_le).mp
  rw [one_pow, pow_two]
  apply mul_right_cancel₀ hχ
  rw [mul_assoc, mul_comm (χ g) (χ b), ← mul_assoc, ← map_mul, ← map_mul, h, one_mul]

theorem shearOne (t : R) : χ (shear t) = 1 := by
  apply mirrored _ _ reflect
  apply Units.ext
  simp [shear, reflect]

theorem lowerOne (t : R) : χ (lower t) = 1 := by
  apply mirrored _ _ reflect
  apply Units.ext
  simp [lower, reflect]

variable (hc : ∀ g ∈ Subgroup.center (GL2 R), χ g = 1)
include hc

theorem diagonalOne (g : GL2 R) (u : g.val 0 1 = 0) (l : g.val 1 0 = 0) : χ g = 1 := by
  have hs : χ exchange = 1 := by
    apply mirrored _ _ 1
    rw [mul_one]
    exact Units.ext (by simp [exchange, one_fin_two])
  have hz : g * exchange * g * exchange ∈ Subgroup.center (GL2 R) := by
    apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
    refine ⟨g.val 0 0 * g.val 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exchange, Matrix.mul_apply, Fin.sum_univ_two, u, l, mul_comm]
  have h := hc _ hz
  rw [map_mul, map_mul, map_mul, hs, mul_one, mul_one] at h
  exact (sq_eq_sq₀ zero_le zero_le).mp (by rw [one_pow, pow_two]; exact h)

theorem unitOne (g : GL2 R) (h : IsUnit (g.val 0 0)) : χ g = 1 := by
  let b := (-g.val 1 0) * h.unit⁻¹.val
  let c := h.unit⁻¹.val * (-g.val 0 1)
  have e : g.val 0 0 * h.unit⁻¹.val = 1 := h.unit.mul_inv
  have e' : h.unit⁻¹.val * g.val 0 0 = 1 := h.unit.inv_mul
  have h₀ : (lower b * g).val 1 0 = 0 := by
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two, b, mul_assoc, e']
  have h₁ (j : Fin 2) : (lower b * g).val 0 j = g.val 0 j := by
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
  have hd := diagonalOne χ hc (lower b * g * shear c) (by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₁]
    change g.val 0 0 * c + g.val 0 1 * 1 = 0
    dsimp only [c]
    rw [← mul_assoc, e, one_mul, mul_one, neg_add_cancel]) (by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h₀]
      change 0 * 1 + _ * 0 = 0
      simp)
  simpa only [map_mul, shearOne, lowerOne, one_mul, mul_one] using hd

def Pivot (R : Type*) [CommRing R] : Prop :=
  ∀ a b x y : R, a * x + b * y = 1 → ∃ t : R, IsUnit (a + t * b)

theorem trivial (p : Pivot R) (g : GL2 R) : χ g = 1 := by
  have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m 0 0) g.inv_mul
  simp only [Matrix.mul_apply, Fin.sum_univ_two, one_apply_eq] at e
  rw [mul_comm (g⁻¹.val 0 0), mul_comm (g⁻¹.val 0 1)] at e
  obtain ⟨t, ht⟩ := p _ _ _ _ e
  have h := unitOne χ hc (shear t * g) (by
    simpa [shear, Matrix.mul_apply, Fin.sum_univ_two] using ht)
  simpa only [map_mul, shearOne, one_mul] using h

omit hc

variable [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace (Adj (GL2 R))]

theorem modulus (p : Pivot R) (a : Adj (GL2 R)) : Measure.modularCharacter a = 1 := by
  induction a using QuotientGroup.induction_on with
  | _ g =>
    exact trivial (Measure.modularCharacter.comp quotient) (fun z hz => by
      rw [MonoidHom.comp_apply, show quotient z = 1 from
        (QuotientGroup.eq_one_iff _).mpr hz, map_one]) p g

theorem rightHaar [MeasurableSpace (Adj (GL2 R))] [BorelSpace (Adj (GL2 R))]
    (p : Pivot R) (μ : Measure (Adj (GL2 R))) [μ.IsHaarMeasure] [μ.InnerRegular] :
    μ.IsMulRightInvariant := by
  constructor
  intro a
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,
    show Measure.modularCharacterFun a = 1 from modulus p a, one_smul]

end LanglandsBCGlobal.Projective
end

end LanglandsBCKit.GlobalInterfaces
