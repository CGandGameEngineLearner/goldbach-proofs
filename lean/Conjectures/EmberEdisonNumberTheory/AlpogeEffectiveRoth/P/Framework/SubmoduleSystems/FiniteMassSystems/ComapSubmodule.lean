module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.Coord

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def toAffinePoint (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => coordImpl l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, coordIdentity_2] using hy _

omit [Fintype ι] in
theorem ackMembershipMembership_3 {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    ackMembership K' x ∈ toAffinePoint K' A := fun l => by simp only [ackMembership, coordIdentity_9]; exact A.smul_mem (l 1) hx

structure SubmoduleSystemBasisSubmoduleRetData {M : SubmoduleSystem.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  xMemU : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, existsMatrix b π y ∈ X.1

namespace SubmoduleSystemBasisSubmoduleRetData
section PP
variable {M : SubmoduleSystem.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem valuationIffComap (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => yMemS b fun π => h'.xMemU _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := algebraMapIdentity_55 F K'
  rw [← existsMatrixEqX b π hπ x]
  exact h'.ret_mem _ (l (h.xMemU x hx)) π

theorem hcEq_2 (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X) : S = S' :=
  le_antisymm ((h.valuationIffComap h').2 le_rfl) ((h'.valuationIffComap h).2 le_rfl)

theorem someInjectiveHcEq (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S X') : X = X' :=
  le_antisymm ((h.valuationIffComap h').1 le_rfl) ((h'.valuationIffComap h).1 le_rfl)

theorem numberFieldEqOne (b : Module.Basis n K F) : SubmoduleSystemBasisSubmoduleRetData b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.subIff_3.1 hx, valueEqZero_239]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, valueEqZero_283]; exact zero_mem _⟩

theorem degreeOfLeN (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : SubmoduleSystemBasisSubmoduleRetData b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.xMemU x hx.1, h'.xMemU x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem submoduleEqTop (h : SubmoduleSystemBasisSubmoduleRetData b S X) (h' : SubmoduleSystemBasisSubmoduleRetData b S' X') : SubmoduleSystemBasisSubmoduleRetData b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.addIff_3.1 hx
    rw [injectiveMatrix_10]
    exact Submodule.add_mem_sup (h.xMemU a ha) (h'.xMemU a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [existsMatrixIdentity_2]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : SubmoduleSystemBasisSubmoduleRetData b S X) (t : Matrix κ ι F) :
    SubmoduleSystemBasisSubmoduleRetData b (S.map (arithmeticAction _ (t.map (algebraMap F K')))) (X.map (matrixInProof_179 b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.xMemU x hx, (injEqArithmeticAction b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (existsMatrixEqArithmeticAction b π t y).symm⟩

theorem comapSubmodule (h : SubmoduleSystemBasisSubmoduleRetData b T Y) (t : Matrix κ ι F) :
    SubmoduleSystemBasisSubmoduleRetData b (T.comap (arithmeticAction _ (t.map (algebraMap F K')))) (Y.comap (matrixInProof_179 b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← injEqArithmeticAction]; exact h.xMemU _ hx,
    fun y hy π => by rw [Sub.submoduleSystemIffArithmeticAction, ← existsMatrixEqArithmeticAction]; exact h.ret_mem _ hy π⟩

theorem toAffinePoint (b : Module.Basis n K F) (A : M.Sub ι) : SubmoduleSystemBasisSubmoduleRetData b (toAffinePoint K' A.1) (Sub.pi fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.submoduleSystemIff.2 fun l => hy (natDegreeIdentity b π l)⟩
  rw [injEqAlgebraMap]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ackMembershipMembership_3 (Sub.submoduleSystemIff.1 hx l))

theorem uEqSubmodule [DecidableEq ι] (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    S = (BasisTensorProductTheory.toAffinePoint K' X.1).map (arithmeticAction _ ((matrixInProof_255 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => yMemS b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, ackMembershipMembership_3 (h.ret_mem y hy π), arithmeticActionEqInj b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => yMemS b fun π => ?_
    rw [injEqAlgebraMap]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, arithmeticActionEqInj]
    exact h.xMemU _ (hy (natDegreeIdentity b π l))
end PP

theorem up {M : FiniteMassSubmoduleSystem.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : SubmoduleSystemBasisSubmoduleRetData b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), SubmoduleSystemBasisSubmoduleRetData c S Y ∧ Fintype.card n * FiniteMassSubmoduleSystem.rank Y = Fintype.card m * FiniteMassSubmoduleSystem.rank X := by
  classical
  have hX : (Sub.pi fun _ : n => X).map (matrixInProof_179 b (matrixInProof_255 b ι)) = X :=
    ((toAffinePoint b X).map (matrixInProof_255 b ι)).someInjectiveHcEq (by rwa [← h.uEqSubmodule])
  have e : ((matrixInProof_255 b ι).map φ).map (algebraMap E K') = (matrixInProof_255 b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (toAffinePoint (K' := K') c X).map ((matrixInProof_255 b ι).map φ)
  rw [e, ← h.uEqSubmodule] at hY
  exact ⟨_, hY, by rw [cardInProof_43 φ b c, hX]⟩
end SubmoduleSystemBasisSubmoduleRetData

section Bc
variable {M : SubmoduleSystem.{u} K}

theorem submoduleForallAndEq (A B : M.Sub ι) : toAffinePoint K' (A ⊓ B).1 = toAffinePoint K' A.1 ⊓ toAffinePoint K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem subEqTop_16 : toAffinePoint K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem subEqBot_15 : toAffinePoint K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.subEqBot_10] at h
  exact h.hcEq_2 (.numberFieldEqOne _)

theorem subEq_2 (A B : M.Sub ι) : toAffinePoint K' (A ⊔ B).1 = toAffinePoint K' A.1 ⊔ toAffinePoint K' B.1 := by
  have h := SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.subIdentity_10] at h
  exact h.hcEq_2 ((SubmoduleSystemBasisSubmoduleRetData.toAffinePoint _ A).submoduleEqTop (.toAffinePoint _ B))

theorem arithmeticActionIdentity_57 (t : Matrix κ ι K) (A : M.Sub ι) :
    toAffinePoint K' (A.map t).1 = (toAffinePoint K' A.1).map (arithmeticAction _ (t.map (algebraMap K K'))) := by
  have h := (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [matrixIdentity_234, subIdentity_30] at h
  exact (SubmoduleSystemBasisSubmoduleRetData.toAffinePoint _ _).hcEq_2 h

theorem comapSubmoduleEqComap_2 (t : Matrix κ ι K) (B : M.Sub κ) :
    toAffinePoint K' (B.comap t).1 = (toAffinePoint K' B.1).comap (arithmeticAction _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [arithmeticActionEqSum]
end Bc

end ArithmeticProofFramework.BasisTensorProductTheory
