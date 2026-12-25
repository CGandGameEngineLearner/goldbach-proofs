module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure SubmoduleSystemSubSubmoduleData (M : SubmoduleSystem.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  subInProof_121 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  hComapSubmoduleEqComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.comap t) = (ψ B).comap (arithmeticAction F t)
  matrixSub_12 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (arithmeticAction F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubmoduleSystemSubSubmoduleData
variable {M : SubmoduleSystem.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubmoduleSystemSubSubmoduleData M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem infEqLeftLe {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.subInProof_121, inf_eq_left.2 h]

theorem subEqTop_21 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comapSubmoduleEqTop (κ := ι) ⊥, P.hComapSubmoduleEqComap, arithmeticActionEqZero_2, Submodule.comap_zero]

def cardEqLinearMap : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem subIff_50 {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.cardEqLinearMap := by
  rw [← Sub.subEqBot_8, Sub.powEqENNReal,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.subInProof_121 P.subEqTop_21, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.hComapSubmoduleEqComap, Submodule.mem_comap, arithmeticActionIdentity_7]
  rfl

abbrev W : Type u := F ⧸ P.cardEqLinearMap

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.cardEqLinearMap.mkQ.compLeft α

theorem surjectiveInProof_24 (α : Type) : Surjective (P.q α) := fun w => by
  choose v hvImpl using fun i => P.cardEqLinearMap.mkQ_surjective (w i)
  exact ⟨v, funext hvImpl⟩

theorem linearMapEqSub : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [subIff_50, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem arithmeticActionIdentity_25 (t : Matrix κ ι R) (v : ι → F) : P.q κ (arithmeticAction F t v) = arithmeticAction P.W t (P.q ι v) := by
  funext k
  change P.cardEqLinearMap.mkQ (arithmeticAction F t v k) = _
  simp only [arithmeticActionEqSum, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comapIdentity_26 (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, linearMapEqSub, sup_eq_left.2 (P.infEqLeftLe bot_le)]

theorem iffComapIdentitySubmodule {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comapIdentity_26, Submodule.mem_comap]

theorem iffSubmoduleMapLeIffLeComap {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comapIdentity_26]

theorem subEqBot_20 : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← linearMapEqSub, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem subEqTop_20 : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, subEqTop_21, Submodule.map_top, LinearMap.range_eq_top.2 (P.surjectiveInProof_24 ι)]

theorem surjectiveSubmoduleEq (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjectiveInProof_24 ι w
  simp only [Submodule.mem_inf, iffComapIdentitySubmodule, P.subInProof_121]

theorem comapSubmoduleEqComap_3 (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap t) = (P.φ B).comap (arithmeticAction P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.surjectiveInProof_24 ι w
  simp only [Submodule.mem_comap, ← arithmeticActionIdentity_25, iffComapIdentitySubmodule, P.hComapSubmoduleEqComap]

theorem arithmeticActionIdentity_123 (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (arithmeticAction P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hvImpl, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.matrixSub_12 t A hvImpl)
    rw [← linearMapEqSub, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.iffComapIdentitySubmodule.2 ha, by rw [map_add, hz, add_zero, arithmeticActionIdentity_25]⟩
  · rw [Submodule.map_le_iff_le_comap, ← comapSubmoduleEqComap_3, iffSubmoduleMapLeIffLeComap]
    exact P.infEqLeftLe (Sub.comapSubmoduleIff.1 le_rfl)

theorem _root_.ArithmeticProofFramework.ElimCompMapPullTheory.directSumSubmodulesIdentity_11 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (directSum A B).map (arithmeticAction W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, arithmeticActionIdentity_6, arithmeticActionEqEval, directSumSubmodulesIffInl_3]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem directSumSubmodulesMatrixEq (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.directSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (directSumSubmodulesIdentity_11 A.1 B.1)
  rw [e, arithmeticActionIdentity_123, Sub.directSumSubmodulesEqComap, surjectiveSubmoduleEq, comapSubmoduleEqComap_3, comapSubmoduleEqComap_3, directSumSubmodulesIdentity_11, arithmeticActionEqLinearMap_2, arithmeticActionEqLinearMap_2, directSum]

theorem rangeGt : SubmoduleBotMemInfMemBotMemData R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.subEqBot_20⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.surjectiveSubmoduleEq A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.directSumSubmodulesMatrixEq A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.arithmeticActionIdentity_123 t A⟩
  aMemComap := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.comap t, P.comapSubmoduleEqComap_3 t B⟩

def cardIdentity : SubmoduleSystem.{u} R := SubmoduleSystem.subringLinearMap P.W _ P.rangeGt

def hom : M.Hom P.cardIdentity where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.directSumSubmodulesMatrixEq A B)
      map_inf' A B := Subtype.ext (P.surjectiveSubmoduleEq A B)
      map_top' := Subtype.ext P.subEqTop_20
      map_bot' := Subtype.ext P.subEqBot_20 }
  app_map t A := Subtype.ext (P.arithmeticActionIdentity_123 t A)
  app_comap t B := Subtype.ext (P.comapSubmoduleEqComap_3 t B)

theorem surjectiveApp : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem appIff {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.iffSubmoduleMapLeIffLeComap

end SubmoduleSystemSubSubmoduleData
end ArithmeticProofFramework.ElimCompMapPullTheory
