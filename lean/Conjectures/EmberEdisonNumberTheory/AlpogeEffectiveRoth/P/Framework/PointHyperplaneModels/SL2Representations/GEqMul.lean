module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ValueNonpos

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

variable {k : Type} [Field k]

theorem wronskianIdentity (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem wronskianLeMul {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * maxNatDegree f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := natDegreeBound_3 f g
  have hg := natDegreeBound_2 f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have rEqZero : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rEqZero
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskianIdentity f g c] at hW ⊢
  have hNeInProof : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have hdegImpl : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree rEqZero, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree hNeInProof hdegImpl
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem vAddBound_4 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    vAdd v (maxNatDegree f g) (elimVAdd v f g) ≤ vAdd v (2 * maxNatDegree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := natDegreeBound_2 f g
    have hf := natDegreeBound_3 f g
    simp only [vAddEqNatDegree, elimVAddEqF]
    omega
  | coe v =>
    simp only [vAddEqMultiplicity, elimVAddEqMul]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← wronskianIdentity f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem vAddLeCard {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, vAdd v (maxNatDegree f g) (elimVAdd v f g) + 2 ≤ 2 * maxNatDegree f g + N.card := by
  have hdegImpl := wronskianLeMul hW
  have h₁ := vAddLeD hW (D := 2 * maxNatDegree f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => vAddBound_4 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem gEqMul_2 {f g : k[X]} (hD : maxNatDegree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, vAdd v 1 (elimVAdd v f g) ≠ 0) : g = f * X := by
  by_contra hNeInProof
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 hNeInProof
  have hf := natDegreeBound_3 f g
  have hg := natDegreeBound_2 f g
  have hdegImpl : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := vAddLeD hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ vAdd v 2 (g - f * X) := by
    intro v hvImpl
    have hv' := hfix v hvImpl
    induction v using OnePoint.rec with
    | infty =>
      simp only [vAddEqNatDegree, elimVAddEqF] at hv' ⊢
      omega
    | coe v =>
      simp only [vAddEqMultiplicity, elimVAddEqMul] at hv' ⊢
      have oneLeExpExp : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using oneLeExpExp
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
