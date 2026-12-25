module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem arithmeticActionIdentity_10 (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1) (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : arithmeticAction W t x = fun k => x (f k) := by
  ext k
  rw [arithmeticActionEqSum, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul]) (by simp), h₁, one_smul]

end act

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem aEqB {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)

theorem xMembership_4 {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem xMemSub (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := Submodule.mem_top

theorem subIff_3 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem iffIff {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem addIff_3 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup

theorem comapSubmoduleIff_3 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap t :=
  Submodule.map_le_iff_le_comap

theorem smulMemMapSmulEq {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  obtain ⟨c, rfl⟩ := hc
  refine aEqB fun y => ⟨fun ⟨x, hx, e⟩ => ⟨(c : R) • x, A.1.smul_mem _ hx, ?_⟩,
    fun ⟨x, hx, e⟩ => ⟨((c⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩⟩
  · rw [map_smul, ← actIdentity, e]
  · rw [actIdentity, map_smul, smul_smul, Units.mul_inv, one_smul, e]

theorem comapSubmoduleIdentity_6 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.comap (c • t) = B.comap t := by
  refine aEqB fun x => ?_
  rw [submoduleSystemIffArithmeticAction, submoduleSystemIffArithmeticAction, actIdentity]
  obtain ⟨c, rfl⟩ := hc
  exact Submodule.smul_mem_iff' _ c

omit [Fintype ι] in
theorem sIdentity_2 [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  aEqB fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end SubmoduleSystem.Sub

end ArithmeticProofFramework
