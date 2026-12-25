module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

theorem relEqZero_2 (A : M.toSubmoduleSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl
theorem relIdentity (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matrixEqS, comapIffValuation_4] using M.rel_map 1 A B
theorem relIdentity_7 (A B : M.toSubmoduleSystem.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, relIdentity]
theorem relIdentity_3 {A B B' : M.toSubmoduleSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]
theorem relBound_3 {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.rel_eq_zero_of_le h] using M.relBound_2 A A' B
theorem relBound (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.rel_eq_zero_of_le h] using M.relBound_2 A B B'
theorem relIdentity_6 (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, relIdentity]
theorem relIdentity_21 (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap t ⊥) := by rw [relIdentity_6, algebraMapEqI]
theorem relIdentity_32 (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap t ⊥) := by
  rw [relIdentity_21, ← M.rel_inf, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem relIdentity_8 (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap t ⊥) B := by
  rw [M.relIdentity_32 t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ comap t ⊥) (sup_le h inf_le_left),
    relIdentity_7]
theorem relIdentity_31 (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : (A ⊔ B) ⊓ comap t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← relIdentity, ← Sub.subDirectSumSubmodules, M.relIdentity_32 t le_sup_right, h, sup_bot_eq, relIdentity]
theorem relIdentity_10 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.relIdentity_31 t (by rw [comapSubmoduleEqBot h, inf_bot_eq])
theorem relIdentity_13 (A B : M.toSubmoduleSystem.Sub ι) (A' B' : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.directSum A') (B.directSum B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toSubmoduleSystem.Sub ι) (X' : M.toSubmoduleSystem.Sub κ), (X.directSum X').map (matrixInProof_76 R Sum.inl) = X := fun X X' =>
    aEqB fun y => by
      simp only [specIffTop, directSumSubmodulesIffInl, arithmeticActionIdentity_19]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toSubmoduleSystem.Sub ι) (X' : M.toSubmoduleSystem.Sub κ), (X.directSum X').map (matrixInProof_76 R Sum.inr) = X' := fun X X' =>
    aEqB fun y => by
      simp only [specIffTop, directSumSubmodulesIffInl, arithmeticActionIdentity_19]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.directSum A') ((A ⊓ B).directSum A') = M.rel A B := by
    rw [← hl A A', relIdentity_6, hl]
    refine M.relIdentity_3 (aEqB fun x => ?_)
    simp only [iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19]
    tauto
  have h₂ : M.rel ((A ⊓ B).directSum A') ((A ⊓ B).directSum (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', relIdentity_6, hr]
    refine M.relIdentity_3 (aEqB fun x => ?_)
    simp only [iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19]
    tauto
  rw [← M.rel_inf, directSumSubmodulesIdentity_3, M.rel_add (directSumSubmodulesBound le_rfl inf_le_left) (directSumSubmodulesBound inf_le_left le_rfl), h₁, h₂]
end MeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem valueNonneg_5 (A : M.Sub ι) : 0 ≤ rank A := ENNReal.toReal_nonneg
theorem powLePowLeftSuccLeSuccLe {A B : M.Sub ι} (h : A ≤ B) : rank A ≤ rank B := strictMono_rank.monotone h
theorem aEqB_4 {A B : M.Sub ι} (h : A ≤ B) (h' : rank B ≤ rank A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (strictMono_rank hlt).not_ge h'
theorem relEqSub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = rank A - rank B := by
  rw [rank, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _), rank,
    add_sub_cancel_right]
theorem subIdentity_3 {A B : M.Sub ι} (h : B ≤ A) : RealValuedLattice.rankDistance A B = rank A - rank B := by
  rw [RealValuedLattice.rankDistance, sup_eq_left.2 h, inf_eq_right.2 h, subCardEq, subCardEq]
theorem subBound_17 (t : Matrix κ ι R) (A B : M.Sub ι) :
    RealValuedLattice.rankDistance (A.map t : M.Sub κ) (B.map t) + RealValuedLattice.rankDistance (A ⊓ SubmoduleSystem.Sub.comap t ⊥) (B ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤
      RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.rankDistance, subCardEq]
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t (A ⊔ B)
  have h₂ := rank_eq_rank_map_add_rank_inf_ker t (A ⊓ B)
  have h₃ := powLePowLeftSuccLeSuccLe (M := M) (SubmoduleSystem.Sub.leInfInfLeLeftLe t A B)
  have h₄ : rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥ ⊔ B ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤ rank ((A ⊔ B) ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
    powLePowLeftSuccLeSuccLe (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
