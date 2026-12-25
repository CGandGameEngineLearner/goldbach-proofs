module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap R M.W s))
private def subalgebraEnd_11 (s : S) : M.toSubmoduleSystem.subalgebraEnd := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem submoduleSystemEqArithmeticAction {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    SubmoduleSystem.linearMapProj (t.map (subalgebraEnd_11 M h)) x = arithmeticAction M.W t x := funext fun k => SubmoduleSystem.sumIdentity_15 _ x k
private theorem restrict_mapImpl {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (arithmeticAction M.W t)).restrictScalars R = (A.restrictScalars R).map (SubmoduleSystem.linearMapProj (t.map (subalgebraEnd_11 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, submoduleSystemEqArithmeticAction]
omit [SMulCommClass S R M.W] in
private theorem restrictScalarsIdentity_4 {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem comapEqRestrictScalars_3 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (arithmeticAction M.W t)).restrictScalars R = (B.restrictScalars R).comap (SubmoduleSystem.linearMapProj (t.map (subalgebraEnd_11 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, submoduleSystemEqArithmeticAction]
include h in
theorem restrictScalarsGt : SubmoduleBotMemInfMemBotMemData S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, restrict_mapImpl M h]
    exact SubmoduleSystem.memInrIffMem _ ⟨_, hA⟩
  aMemComap t B hB := by
    rw [Set.mem_ofPred_eq, comapEqRestrictScalars_3 M h]
    exact SubmoduleSystem.comapMembership_2 _ ⟨_, hB⟩
def submoduleSystem_23 : SubmoduleSystem.{u} S := SubmoduleSystem.subringLinearMap M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (restrictScalarsGt M h)
def subInProof_135 {ι : Type} (A : (submoduleSystem_23 M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem submoduleSystemGtRel_6 : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_23 M h) fun A B => M.rel (subInProof_135 M h A) (subInProof_135 M h B) where
  relEqZero hAB := M.rel_eq_zero_of_le hAB
  hRelIdentity A B := M.rel_inf (subInProof_135 M h A) (subInProof_135 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : subInProof_135 M h (A.map t ⊔ B) = (subInProof_135 M h A).subInProof_34 (t.map (subalgebraEnd_11 M h)) ⊔ subInProof_135 M h B :=
      Subtype.ext ((restrictScalarsIdentity_4 (S := S) M _ _).trans (congrArg (· ⊔ (subInProof_135 M h B).1) (restrict_mapImpl M h t A.1)))
    have e' : subInProof_135 M h (B.comap t) = (subInProof_135 M h B).subInProof_53 (t.map (subalgebraEnd_11 M h)) :=
      Subtype.ext (comapEqRestrictScalars_3 M h t B.1)
    rw [e, e', M.toMeasuredSubmoduleSystem.relIdentity_26]
private def submoduleSystemSub_18 {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (submoduleSystem_23 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem bBound_34 {ι : Type} [Fintype ι] (f : M.toSubmoduleSystem.subalgebraEnd) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).subInProof_3 f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.subInProof_3 f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.relBound_2 _ (A n) B).trans ?_))
  rw [add_comm, ← M.toMeasuredSubmoduleSystem.relIdentity (B.subInProof_3 f), M.toMeasuredSubmoduleSystem.relIdentity_56]
  exact add_le_add le_rfl (M.toMeasuredSubmoduleSystem.relBound B ((SubmoduleSystem.Sub.galoisConnectionSub f).le_u (hA n)))
theorem submoduleSystemGtRel_8 :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_23 M h) (fun A B => M.rel (subInProof_135 M h A) (subInProof_135 M h B)) (submoduleSystemGtRel_6 M h)) where
  strict e := M.strict e
  complete := MeasuredSubmoduleSystem.cauchySeqTendstoConstNhds fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.existsLimSig (fun n => subInProof_135 M h (A n)) hA
    refine ⟨submoduleSystemSub_18 M h B fun s x hx => bBound_34 M (subalgebraEnd_11 M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def submoduleSystemRel : FiniteMassSubmoduleSystem.{u} S := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_23 M h) (fun A B => M.rel (subInProof_135 M h A) (subInProof_135 M h B))
  (submoduleSystemGtRel_6 M h)) (submoduleSystemGtRel_8 M h)
end Over

structure AppSubMatrixDistribSMulData (M : FiniteMassSubmoduleSystem.{u} R) (N : FiniteMassSubmoduleSystem.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  hSubGt : ∀ ι [Fintype ι] A, rank (app ι A) = rank A
  kroneckerMapApplyOneApplyEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  hAppIdentity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap R S))
section Fractions
variable (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem iffAlgebraMapSmulMulComm {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem distribSMulToLinearMap : M.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (SubmoduleSystem.Sub.comap (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, DistribSMul.toLinearMap_apply, iffAlgebraMapSmulMulComm hq e]
  simp [funext_iff, arithmeticActionEqSum, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem kerSubmoduleSystemMem {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := SubmoduleSystem.Sub.subIff_3.1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hy)
    rw [actIdentity, arithmeticActionEqEval, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact SubmoduleSystem.Sub.subIff_3.2 this
  have gEqInl : A.map (q • (1 : Matrix ι ι R)) = A :=
    aEqB_4 ((SubmoduleSystem.Sub.matrixLeS q 1 A).trans (SubmoduleSystem.Sub.matrixEqS A).le) (subInfBotEq ker A).ge
  obtain ⟨a, ha, singleIdentity⟩ := SubmoduleSystem.Sub.specIffTop.1 (gEqInl.ge (A.1.smul_mem r hx))
  rw [actIdentity, arithmeticActionEqEval, ← iffAlgebraMapSmulMulComm hq e] at singleIdentity
  exact singleIdentity ▸ ha
end Fractions
private theorem existsDistribSMulToLinearMap (M : FiniteMassSubmoduleSystem.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toSubmoduleSystem.InrInlCondition_6 (DistribSMul.toLinearMap R M.W s) := fun s => distribSMulToLinearMap M (hq s) (e s)
  have hMatrix_14 : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      arithmeticAction M.W (t.map (algebraMap R S)) x = arithmeticAction M.W t x := fun t x => funext fun k => by simp [arithmeticActionEqSum]
  refine ⟨submoduleSystemRel M h, ⟨⟨fun ι _ =>
    { toFun A := submoduleSystemSub_18 M h A fun s _ => kerSubmoduleSystemMem M (hq s) (e s) A
      invFun := subInProof_135 M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => SubmoduleSystem.Sub.ext fun y => ?_, fun t A => SubmoduleSystem.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← hMatrix_14 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (hMatrix_14 t x).symm)
private theorem existsMatrixIdentityArithmeticAction (M : FiniteMassSubmoduleSystem.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  have matrixIdentity_107 : ∀ (q : R) (x : Unit → M.W), arithmeticAction M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [arithmeticActionEqSum]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (SubmoduleSystem.Sub.subIff_3.1 ((h q q.2).le (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 (SubmoduleSystem.Sub.subIff_3.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [matrixIdentity_107]
      exact funext fun _ => hw
    · have gEqInl := aEqB_4 le_top (subInfBotEq (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := SubmoduleSystem.Sub.specIffTop.1 (gEqInl.ge (SubmoduleSystem.Sub.xMemSub fun _ => w))
      rw [matrixIdentity_107] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine existsDistribSMulToLinearMap M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem existsKillSubmoduleSystem (M : FiniteMassSubmoduleSystem.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} S, Nonempty (AppSubMatrixDistribSMulData M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [arithmeticActionEqSum] using congrFun (SubmoduleSystem.Sub.subIff_3.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine existsDistribSMulToLinearMap M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
theorem existsNonZeroDivisorsNeZero (M : FiniteMassSubmoduleSystem.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → SubmoduleSystem.Sub.comap (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} ℚ, Nonempty (AppSubMatrixDistribSMulData M N) :=
  existsMatrixIdentityArithmeticAction M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
theorem existsZMod_2 (M : FiniteMassSubmoduleSystem.{u} ℤ) (n : ℕ)
    (h : SubmoduleSystem.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteMassSubmoduleSystem.{u} (ZMod n), Nonempty (AppSubMatrixDistribSMulData M N) :=
  existsKillSubmoduleSystem M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
