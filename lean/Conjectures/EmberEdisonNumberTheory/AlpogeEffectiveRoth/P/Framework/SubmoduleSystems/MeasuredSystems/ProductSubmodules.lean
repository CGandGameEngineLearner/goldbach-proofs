module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ToFunMapAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem subGt_22 {I : Type} (M : I → SubmoduleSystem.{u} R) : SubmoduleBotMemInfMemBotMemData R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (CompLeftFromRowsTheory.arithmeticActionIdentity_23 t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((CompLeftFromRowsTheory.arithmeticActionIdentity_23 t (fun k i => y i k) i).trans (e i)) k⟩
  aMemComap := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).comap t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [CompLeftFromRowsTheory.arithmeticActionIdentity_23, Sub.submoduleSystemIffArithmeticAction]
def productSubmodules {I : Type} (M : I → SubmoduleSystem.{u} R) : SubmoduleSystem.{u} R := subringLinearMap (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (subGt_22 M)
def submoduleQuotient_3 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem addMemSubmoduleQuotient (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ submoduleQuotient_3 A B S) (hy : y ∈ submoduleQuotient_3 A B S) : x + y ∈ submoduleQuotient_3 A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem zeroMemSubmoduleQuotient (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ submoduleQuotient_3 A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem submoduleQuotientMembership (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ submoduleQuotient_3 A B S) : c • x ∈ submoduleQuotient_3 A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def submoduleInProof_129 (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := submoduleQuotient_3 A B S
  add_mem' := addMemSubmoduleQuotient A B S
  zero_mem' := zeroMemSubmoduleQuotient A B S
  smul_mem' := submoduleQuotientMembership A B S
section appInProof_9
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem submoduleEqComap_2 (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B S = CompLeftFromRowsTheory.aevalEqZero_3 (CompLeftFromRowsTheory.toFunMapAdd_4 A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem surjectiveComap (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  CompLeftFromRowsTheory.surjectiveCompLeft (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem submoduleIff_46 {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    submoduleInProof_129 A B S ≤ submoduleInProof_129 A B T ↔ S ≤ T := by
  rw [submoduleEqComap_2, submoduleEqComap_2, CompLeftFromRowsTheory.valuationLeOne_8 (CompLeftFromRowsTheory.injectiveInProof_69 _) (surjectiveComap A B ι)]
omit [Fintype κ] in
private theorem submoduleIdentity_163 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S ⊓ T) = submoduleInProof_129 A B S ⊓ submoduleInProof_129 A B T := by
  rw [submoduleEqComap_2, submoduleEqComap_2, submoduleEqComap_2, CompLeftFromRowsTheory.aboveIdentity_2 (CompLeftFromRowsTheory.injectiveInProof_69 _)]
omit [Fintype κ] in
private theorem submoduleIdentity_121 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S ⊔ T) = submoduleInProof_129 A B S ⊔ submoduleInProof_129 A B T := by
  simp only [submoduleEqComap_2, CompLeftFromRowsTheory.aboveIdentity (surjectiveComap A B ι)]
omit [Fintype κ] in
private theorem submoduleIff_85 {x : ι × κ → M.W} : x ∈ submoduleInProof_129 A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem iffSubmoduleSystemSubmodule (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ submoduleInProof_129 A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem subIff_7 [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.comapSubmoduleIff_2.trans Sub.submoduleSystemIff
private theorem submoduleInProof_420 [Fintype ι] :
    submoduleInProof_129 A B (ι := ι) ⊤ = ((Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)).1 :=
  Submodule.ext fun _ => (submoduleIff_85 A B).trans (subIff_7 A).symm
private theorem submoduleInProof_386 [Fintype ι] (hBA : B ≤ A) :
    submoduleInProof_129 A B (ι := ι) ⊥ = ((Sub.pi fun _ : ι => B).comap (selImpl R Prod.swap)).1 :=
  Submodule.ext fun _ => (iffSubmoduleSystemSubmodule A B hBA).trans (subIff_7 B).symm
open Classical in
private theorem submoduleIdentity_110 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S.map (arithmeticAction _ t)) =
      (submoduleInProof_129 A B S).map (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ submoduleInProof_129 A B ⊥ := by
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.subIdentity_7 (surjectiveComap A B ι) (CompLeftFromRowsTheory.arithmeticActionEqCompLeft _ t) (CompLeftFromRowsTheory.arithmeticActionIdentity_58 _ t) S
open Classical in
private theorem submoduleIdentity_153 [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    submoduleInProof_129 A B (S.comap (arithmeticAction _ t)) =
      (submoduleInProof_129 A B S).comap (arithmeticAction M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ submoduleInProof_129 A B ⊤ := by
  simp only [submoduleEqComap_2]
  exact CompLeftFromRowsTheory.comapIdentity_8 (CompLeftFromRowsTheory.injectiveInProof_69 _) (CompLeftFromRowsTheory.arithmeticActionEqCompLeft _ t) (CompLeftFromRowsTheory.arithmeticActionIdentity_58 _ t) S
omit [Fintype κ] in
private theorem submoduleIdentity_116 (X : Submodule R (ι × κ → M.W)) :
    ∃ S, submoduleInProof_129 A B S = X ⊓ submoduleInProof_129 A B ⊤ ⊔ submoduleInProof_129 A B ⊥ := by
  simp only [submoduleEqComap_2]
  exact ⟨_, CompLeftFromRowsTheory.comapEqBot X⟩
end appInProof_9
theorem comapGtSubmodule (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleBotMemInfMemBotMemData R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | submoduleInProof_129 A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], submoduleInProof_129 A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [submoduleInProof_420]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], submoduleInProof_129 A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [submoduleInProof_386 A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact submoduleIdentity_163 A B _ _ ▸ M.inf_mem hS hT
  · exact submoduleIdentity_121 A B _ _ ▸ M.sup_mem hS hT
  · exact submoduleIdentity_110 A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact submoduleIdentity_153 A B t _ ▸ M.inf_mem (M.comap_mem _ hS) (top _)
def sNeMass (A B : M.Sub κ) (hBA : B ≤ A) : SubmoduleSystem.{u} R :=
  subringLinearMap (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | submoduleInProof_129 A B S ∈ M.D (ι × κ)}) (comapGtSubmodule A B hBA)
def productSubmodulesSub {I : Type} {M : I → SubmoduleSystem.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (productSubmodules M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section appInProof_8
variable {I : Type} {N : I → SubmoduleSystem.{u} R}
omit [Fintype ι] in
theorem iffSubmoduleMemIInf_2 {S : ∀ i, (N i).Sub ι} {x} : x ∈ (productSubmodulesSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem subIff_44 (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (productSubmodulesSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => iffSubmoduleMemIInf_2.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem bijectiveSub : Function.Bijective (productSubmodulesSub : (∀ i, (N i).Sub ι) → (productSubmodules N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => iffSubmoduleMemIInf_2.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := subIff_44 i x
  rw [← hy, ← hy, e]
theorem iffSubIffSub {S T : ∀ i, (N i).Sub ι} : productSubmodulesSub S ≤ productSubmodulesSub T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => iffSubmoduleMemIInf_2.2 fun i => h i (iffSubmoduleMemIInf_2.1 hx i)⟩
  obtain ⟨y, hy⟩ := subIff_44 i x
  exact (hy T).1 (h ((hy S).2 hx))
private def subSubmoduleSystem_2 : (∀ i, (N i).Sub ι) ≃o (productSubmodules N).Sub ι := ⟨Equiv.ofBijective productSubmodulesSub bijectiveSub, iffSubIffSub⟩
theorem mapInfSubEq (S T : ∀ i, (N i).Sub ι) : productSubmodulesSub (S ⊓ T) = productSubmodulesSub S ⊓ productSubmodulesSub T := subSubmoduleSystem_2.map_inf S T
theorem mapSupSubEq (S T : ∀ i, (N i).Sub ι) : productSubmodulesSub (S ⊔ T) = productSubmodulesSub S ⊔ productSubmodulesSub T := subSubmoduleSystem_2.map_sup S T
theorem subEqTop_8 : productSubmodulesSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := subSubmoduleSystem_2.map_top
theorem subEqBot_11 : productSubmodulesSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := subSubmoduleSystem_2.map_bot
theorem subTheoreGt (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : productSubmodulesSub (fun i => (S i).map t) = (productSubmodulesSub S).map t := by
  refine Sub.ext fun x => iffSubmoduleMemIInf_2.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, iffSubmoduleMemIInf_2.2 hy,
      funext fun k => funext fun i => congrFun ((CompLeftFromRowsTheory.arithmeticActionIdentity_23 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, iffSubmoduleMemIInf_2.1 hy i, (CompLeftFromRowsTheory.arithmeticActionIdentity_23 t y i).symm⟩
theorem comapSubmoduleIdentity_9 (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    productSubmodulesSub (fun i => (S i).comap t) = (productSubmodulesSub S).comap t :=
  Sub.ext fun x => iffSubmoduleMemIInf_2.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (CompLeftFromRowsTheory.arithmeticActionIdentity_23 t x i).symm)).trans (Sub.submoduleSystemIffArithmeticAction.trans iffSubmoduleMemIInf_2).symm
def subInProof_52 (A : (productSubmodules N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem aIdentity_11 (A : (productSubmodules N).Sub ι) : productSubmodulesSub (subInProof_52 A) = A :=
  Sub.ext fun x => iffSubmoduleMemIInf_2.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem sIdentity_10 (S : ∀ i, (N i).Sub ι) : subInProof_52 (productSubmodulesSub S) = S := bijectiveSub.1 (aIdentity_11 _)
def Hom.productSubmodules_2 (φ : ∀ i, M.Hom (N i)) : M.Hom (productSubmodules N) where
  app ι _ :=
    { toFun A := productSubmodulesSub fun i => (φ i).app ι A
      map_sup' A B := by rw [← mapSupSubEq]; congr; funext i; exact (φ i).appIdentity_3 A B
      map_inf' A B := by rw [← mapInfSubEq]; congr; funext i; exact (φ i).appIdentity A B
      map_top' := by rw [← subEqTop_8]; congr; funext i; exact (φ i).appEqTop
      map_bot' := by rw [← subEqBot_11]; congr; funext i; exact (φ i).appEqBot }
  app_map t A := (congrArg productSubmodulesSub (funext fun i => (φ i).app_map t A)).trans (subTheoreGt t _)
  app_comap t A := (congrArg productSubmodulesSub (funext fun i => (φ i).app_comap t A)).trans (comapSubmoduleIdentity_9 t _)
theorem Hom.productSubmodulesEqApp (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.productSubmodules_2 φ).app ι A = productSubmodulesSub fun i => (φ i).app ι A := rfl
theorem appIdentity_19 (i : I) : ∃ φ : (productSubmodules N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (productSubmodulesSub S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => subInProof_52 A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (sIdentity_10 S) i⟩
  · rw [← aIdentity_11 A, ← aIdentity_11 B, ← mapSupSubEq]
    simp only [sIdentity_10, Pi.sup_apply]
  · rw [← aIdentity_11 A, ← aIdentity_11 B, ← mapInfSubEq]
    simp only [sIdentity_10, Pi.inf_apply]
  · rw [← subEqTop_8]
    exact congrFun (sIdentity_10 _) i
  · rw [← subEqBot_11]
    exact congrFun (sIdentity_10 _) i
  · change subInProof_52 (A.map t) i = (subInProof_52 A i).map t
    rw [← aIdentity_11 A, ← subTheoreGt, sIdentity_10, sIdentity_10]
  · change subInProof_52 (A.comap t) i = (subInProof_52 A i).comap t
    rw [← aIdentity_11 A, ← comapSubmoduleIdentity_9, sIdentity_10, sIdentity_10]
end appInProof_8
section Matrix2g
variable {A B : M.Sub κ} {hBA : B ≤ A}
def subInProof_58 (S : (sNeMass A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨submoduleInProof_129 A B S.1, S.2⟩
def Sub.mvPolynomialIffEval (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.pi fun _ : ι => A).comap (selImpl R Prod.swap)
theorem Sub.subIff_7 {A : M.Sub κ} {x} : x ∈ (A.mvPolynomialIffEval ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.comapSubmoduleIff_2.trans Sub.submoduleSystemIff
theorem iffSubmoduleIffSub {S T : (sNeMass A B hBA).Sub ι} : subInProof_58 S ≤ subInProof_58 T ↔ S ≤ T := submoduleIff_46 A B
theorem subtypeSubmoduleIdentityEq_2 (S T : (sNeMass A B hBA).Sub ι) : subInProof_58 (S ⊓ T) = subInProof_58 S ⊓ subInProof_58 T :=
  Subtype.ext (submoduleIdentity_163 A B S.1 T.1)
theorem subtypeSubmoduleIdentityEq_3 (S T : (sNeMass A B hBA).Sub ι) : subInProof_58 (S ⊔ T) = subInProof_58 S ⊔ subInProof_58 T :=
  Subtype.ext (submoduleIdentity_121 A B S.1 T.1)
theorem subIdentity_24 : subInProof_58 (⊤ : (sNeMass A B hBA).Sub ι) = A.mvPolynomialIffEval ι := Subtype.ext (submoduleInProof_420 A B)
theorem subIdentity_27 : subInProof_58 (⊥ : (sNeMass A B hBA).Sub ι) = B.mvPolynomialIffEval ι := Subtype.ext (submoduleInProof_386 A B hBA)
open Classical in
theorem matrixIdentity_187 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sNeMass A B hBA).Sub ι) :
    subInProof_58 (S.map t) = (subInProof_58 S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.mvPolynomialIffEval ι' :=
  Subtype.ext ((submoduleIdentity_110 A B t S.1).trans (congrArg _ (submoduleInProof_386 A B hBA)))
open Classical in
theorem comapSubmoduleIdentity_22 {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (sNeMass A B hBA).Sub ι') :
    subInProof_58 (S.comap t) = (subInProof_58 S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.mvPolynomialIffEval ι :=
  Subtype.ext ((submoduleIdentity_153 A B t S.1).trans (congrArg _ (submoduleInProof_420 A B)))
theorem existsSub_9 (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (sNeMass A B hBA).Sub ι, subInProof_58 S = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι := by
  obtain ⟨S, hS⟩ := submoduleIdentity_116 A B X.1
  rw [submoduleInProof_420, submoduleInProof_386 A B hBA] at hS
  have mem : submoduleInProof_129 A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def subInProof_67 (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (sNeMass A B hBA).Sub ι := (existsSub_9 hBA X).choose
theorem existsSubInjectiveEq (X : M.Sub (ι × κ)) : subInProof_58 (subInProof_67 hBA X) = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι :=
  (existsSub_9 hBA X).choose_spec
private theorem injectiveSub_2 : Function.Injective (subInProof_58 : (sNeMass A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (iffSubmoduleIffSub.1 e.le) (iffSubmoduleIffSub.1 e.ge)
private theorem xIdentity_36 {X : M.Sub (ι × κ)} (hB : B.mvPolynomialIffEval ι ≤ X) (hA : X ≤ A.mvPolynomialIffEval ι) :
    subInProof_58 (subInProof_67 hBA X) = X := by rw [existsSubInjectiveEq, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem subIdentityBotLeLe (S : (sNeMass A B hBA).Sub ι) : B.mvPolynomialIffEval ι ≤ subInProof_58 S :=
  subIdentity_27.ge.trans (iffSubmoduleIffSub.2 bot_le)
private theorem leTopSubIdentityLe (S : (sNeMass A B hBA).Sub ι) : subInProof_58 S ≤ A.mvPolynomialIffEval ι :=
  (iffSubmoduleIffSub.2 le_top).trans subIdentity_24.le
theorem supLeSupRightInfLeInfRightLe {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : subInProof_67 hBA X ≤ subInProof_67 hBA Y :=
  iffSubmoduleIffSub.1 (by rw [existsSubInjectiveEq, existsSubInjectiveEq]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.appIdentity_24 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.mvPolynomialIffEval ι) = (φ.app κ A).mvPolynomialIffEval ι := by rw [Sub.mvPolynomialIffEval, φ.app_comap, φ.appEqSub, Sub.mvPolynomialIffEval]
theorem Hom.tagEqMul {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (sNeMass A B hBA).Hom (sNeMass A' B' h'),
      ∀ ι [Fintype ι] S, subInProof_58 (ψ.app ι S) = φ.app _ (subInProof_58 S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (sNeMass A B hBA).Sub ι), ∃ T : (sNeMass _ _ h').Sub ι, subInProof_58 T = φ.app _ (subInProof_58 S) :=
    fun ι _ S => ⟨_, xIdentity_36 ((φ.appIdentity_24 B).ge.trans (φ.mono (subIdentityBotLeLe S)))
      ((φ.mono (leTopSubIdentityLe S)).trans (φ.appIdentity_24 A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => injectiveSub_2 ?_⟩,
    fun S T => injectiveSub_2 ?_⟩, injectiveSub_2 ?_, injectiveSub_2 ?_⟩,
    fun t S => injectiveSub_2 ?_, fun t S => injectiveSub_2 ?_⟩, lift⟩
  · simp only [lift, subtypeSubmoduleIdentityEq_3, appIdentity_3]
  · simp only [lift, subtypeSubmoduleIdentityEq_2, appIdentity]
  · simp only [lift, subIdentity_24, appIdentity_24]
  · simp only [lift, subIdentity_27, appIdentity_24]
  · refine (lift _ _).trans ?_
    rw [matrixIdentity_187, matrixIdentity_187, appIdentity_3, φ.app_map, appIdentity_24]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [comapSubmoduleIdentity_22, comapSubmoduleIdentity_22, appIdentity, φ.app_comap, appIdentity_24]
    exact congrArg (fun X => Sub.comap _ X ⊓ _) (lift _ S).symm
theorem Action.tagEqMul {G : Type} [Group G] (a : Action G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : Action G (sNeMass A B hBA),
      ∀ g ι [Fintype ι] S, subInProof_58 ((b.hom g).app ι S) = (a.hom g).app _ (subInProof_58 S) := by
  choose ψ hψ using fun g => (a.hom g).tagEqMul hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => injectiveSub_2 ?_, fun g h ι _ S => injectiveSub_2 ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end Matrix2g
theorem Hom.appIdentity_40 {I : Type} {N N' : I → SubmoduleSystem.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (productSubmodules N).Hom (productSubmodules N'), ∀ ι [Fintype ι] S, Φ.app ι (productSubmodulesSub S) = productSubmodulesSub fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => appIdentity_19 (N := N) i
  exact ⟨Hom.productSubmodules_2 fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.productSubmodulesEqApp, Hom.appIdentity_10, hπ]⟩
end SubmoduleSystem

end ArithmeticProofFramework
