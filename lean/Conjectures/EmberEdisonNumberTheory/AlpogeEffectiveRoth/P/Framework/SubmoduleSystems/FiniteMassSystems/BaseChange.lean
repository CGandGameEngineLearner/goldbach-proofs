module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.Length
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure FiniteMassSubmoduleSystem.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteMassSubmoduleSystem.{u} K) (N : FiniteMassSubmoduleSystem.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  hSubGt : ∀ ι [Fintype ι] A, FiniteMassSubmoduleSystem.rank (app ι A) = FiniteMassSubmoduleSystem.rank A
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  hAppIdentity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * FiniteMassSubmoduleSystem.rank (M := N) ((app ι A).map (t.map F.val)) = FiniteMassSubmoduleSystem.rank (M := M)
      ((SubmoduleSystem.Sub.pi fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    RealValuedLattice.rankDistance B ((app κ A).map t) < ε
theorem FiniteMassSubmoduleSystem.existsBaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : FiniteMassSubmoduleSystem.{u} K) : ∃ N : FiniteMassSubmoduleSystem.{u} K', Nonempty (FiniteMassSubmoduleSystem.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (BasisTensorProductTheory.submoduleSystemENNReal K' M).existsSubmoduleSystem_2
  have fin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.appEqTop, ← φ.appEqBot, rel]
    exact BasisTensorProductTheory.relDistinct _ _
  obtain ⟨N, rfl⟩ : ∃ N' : FiniteMassSubmoduleSystem.{u} K', N'.toCompleteMeasuredSubmoduleSystem = N := ⟨⟨N, fin⟩, rfl⟩
  have hAppIdentity_2 : ∀ ι [Fintype ι] S, rank (M := N) (φ.app ι S) = ((BasisTensorProductTheory.submoduleSystemENNReal K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.appEqBot]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (BasisTensorProductTheory.boundedLatticeHomSub_4 K' M ι)
      hSubGt ι _ A := (hAppIdentity_2 ι _).trans (BasisTensorProductTheory.relIdentity_50 A)
      kroneckerMapApplyOneApplyEq t A := (congrArg _ (BasisTensorProductTheory.algebraMapIdentity_119 t A)).trans (φ.app_map _ _)
      hAppIdentity t A := (congrArg _ (BasisTensorProductTheory.comapSubmoduleIdentity_39 t A)).trans (φ.app_comap _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.app_map, hAppIdentity_2]
    exact BasisTensorProductTheory.cardIdentity_51 b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := BasisTensorProductTheory.sIdentity_24 S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.app_map, RealValuedLattice.relIdentity_2, ← relIdentity_4, ← relIdentity_4,
      ← ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace FiniteMassSubmoduleSystem.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : FiniteMassSubmoduleSystem.{u} K} {N N' : FiniteMassSubmoduleSystem.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem appIdentity_9 (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.directSum C) = (B.app ι A).directSum (B.app κ C) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, SubmoduleSystem.Sub.directSumSubmodulesEqComap, InfHomClass.map_inf, B.hAppIdentity, B.hAppIdentity, mulVecLinInProof_2, mulVecLinInProof_2]
theorem appEqSub {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (SubmoduleSystem.Sub.pi A) = SubmoduleSystem.Sub.pi fun j => B.app ι (A j) := by
  simp only [SubmoduleSystem.Sub.subEqUniv, map_finset_inf, Function.comp_def, B.hAppIdentity, mulVecLinInProof_2]
variable [Algebra.IsAlgebraic K K']
private theorem submoduleSystemSub_22 (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      rank (M := M) ((SubmoduleSystem.Sub.pi fun _ : Fin n => A).map (BasisTensorProductTheory.matrixInProof_179 b s)) =
        rank (M := M') ((SubmoduleSystem.Sub.pi fun _ : Fin n => A').map (BasisTensorProductTheory.matrixInProof_179 b s))) :
    rank (M := N) ((B.app ι A).map t) = rank (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisTensorProductTheory.algebraMapEqZero_2 t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (BasisTensorProductTheory.cardPos b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem submoduleSystemSub_19 (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U (a i))) =
      rank (M := M') (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B.app Unit (U (a i)))) =
      rank (M := N') (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [submoduleSystemIdentity_2, submoduleSystemIdentity_2, ← B.appEqSub, ← B'.appEqSub]
  refine B.submoduleSystemSub_22 B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, BasisTensorProductTheory.subIdentity_38, BasisTensorProductTheory.subIdentity_38]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U (a i))) =
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B.app Unit (U (a i)))) =
      rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => t r i) (B.app Unit (U' (a i)))) := B.submoduleSystemSub_19 B U U' h t a
theorem appIdentity_46 (B' : BaseChange M' N') (ψ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hψ : SubAppCondition ψ) :
    ∃! χ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ RealValuedLattice.isAlgClosedIsLocalRing {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have relIdentity_11 : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → rank T' = rank T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.submoduleSystemSub_22 B _ _ t fun F n b s => ?_
    rw [← ψ.appEqSub, ← ψ.app_map, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.directSum A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.appIdentity_9, SubmoduleSystem.Sub.directSumSubmodulesIdentity]
    · rw [ψ.appIdentity_9, B'.appIdentity_9, SubmoduleSystem.Sub.directSumSubmodulesIdentity]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, SubmoduleSystem.Sub.hIdentity .., SubmoduleSystem.Sub.hIdentity ..⟩
  obtain ⟨χ, hχ, ext⟩ := BasisTensorProductTheory.appIdentity_31 relIdentity_11 top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (SubmoduleSystem.Sub.matrixEqS _).symm, (SubmoduleSystem.Sub.matrixEqS _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine SubmoduleSystem.Hom.ext fun ι _ => RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.inrLeCard S T).le) (fun S T => (hχ.inrLeCard S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.app_map, e]
theorem subEqApp {G : Type} [Group G] (a : ClosedAppSubAppData G M) :
    ∃ b : ClosedAppSubAppData G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.appIdentity_46 B (a.hom g) (a.coneStep g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (SubmoduleSystem.Hom.idImpl _) ⟨SubAppCondition.idImpl N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [SubmoduleSystem.Hom.appIdentity_10, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end FiniteMassSubmoduleSystem.BaseChange

end ArithmeticProofFramework
