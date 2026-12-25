module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.GenFrRootJacData_2

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem repIdentity_13 : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem repIdentity_4 (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def dimInProof_4 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem dimIff {s t : OnePoint K} : dimInProof_4 (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [dimInProof_4, sub_eq_zero]

theorem dimIdentity_9 (r : K) (x y : Fin 2 → K) : dimInProof_4 (r • x) y = r * dimInProof_4 x y := by
  simp only [dimInProof_4, Pi.smul_apply, smul_eq_mul]
  ring

theorem dimEqDet (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    dimInProof_4 (M *ᵥ x) (M *ᵥ y) = M.det * dimInProof_4 x y := by
  simp only [dimInProof_4, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem rNeRep (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem dIdentity_7 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := rNeRep γ c
  have hw : dimInProof_4 (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, dimIdentity_9]
    simp [dimInProof_4, mul_comm]
  rw [dimIdentity_9] at hw
  exact dimIff.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem onePointIdentity_44 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : dimInProof_4 (rep s) (rep t) ≠ 0 := fun h => h₁ (dimIff.1 h)
  have ha : dimInProof_4 (rep u) (rep t) ≠ 0 := fun h => h₃ (dimIff.1 h).symm
  have hb : dimInProof_4 (rep s) (rep u) ≠ 0 := fun h => h₂ (dimIff.1 h)
  set a := dimInProof_4 (rep u) (rep t) with ha'
  set b := dimInProof_4 (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have hdetImpl : M.det ≠ 0 := by
    have : M.det = a * b * dimInProof_4 (rep s) (rep t) := by
      simp only [M, det_fin_two_of, dimInProof_4]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hdetImpl, dIdentity_7 (r := a) ?_,
    dIdentity_7 (r := b) ?_, dIdentity_7 (r := dimInProof_4 (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', dimInProof_4] <;> ring

theorem addEqCoprime {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := onePointIdentity_44 h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := onePointIdentity_44 h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end ArithmeticProofFramework.ResidueGeometry.GenFrRootJacData_2
