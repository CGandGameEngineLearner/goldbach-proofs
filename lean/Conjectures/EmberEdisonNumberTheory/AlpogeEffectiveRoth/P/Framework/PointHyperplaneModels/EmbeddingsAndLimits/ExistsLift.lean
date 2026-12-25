module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.RangeEqEq
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : FiniteMassSubmoduleSystem.{0} K}

theorem appIdentity_48 (j : N.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toSubmoduleSystem.Hom M.toSubmoduleSystem) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toSubmoduleSystem.Hom N.toSubmoduleSystem, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.appIdentity_3, hf, hf, hf, φ.appIdentity_3]
  · exact (hf ι _).trans (by rw [j.appIdentity, φ.appIdentity]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.appEqTop, φ.appEqTop])
  · exact (hf ι _).trans (by rw [j.appEqBot, φ.appEqBot])
  · exact (hf _ _).trans (by rw [j.app_map, φ.app_map]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.app_comap, φ.app_comap]; exact congrArg _ (hf _ A).symm)

theorem existsGen_2 (a : Action G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : Action G (M.gen 𝒰)) (j : SubAppZModLeComapData a₀ a), j.hom = M.genInProof_3 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.genInProof_3 𝒰).app ι) :=
    fun ι _ => FiniteMassSubmoduleSystem.appInjective _ (M.genApp 𝒰)
  choose ψ hψ using fun g => appIdentity_48 (M.genInProof_3 𝒰) inj ((a.hom g).comp (M.genInProof_3 𝒰)) fun ι _ A =>
    (M.rangeIff_4 𝒰).2 (FiniteMassSubmoduleSystem.appMembership_2 (a.rank_hom_app g ι) (h g) ((M.rangeIff_4 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.genInProof_3 𝒰, fun ι _ => M.genApp 𝒰, hψ⟩, rfl⟩
  · rw [hψ, SubmoduleSystem.Hom.appIdentity_10, a.one]
  · rw [hψ, hψ, SubmoduleSystem.Hom.appIdentity_10, SubmoduleSystem.Hom.appIdentity_10, hψ, SubmoduleSystem.Hom.appIdentity_10, a.mul]
  · rw [← M.genApp 𝒰, hψ, SubmoduleSystem.Hom.appIdentity_10, a.rank_hom_app, M.genApp]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel

theorem PointHyperplaneModel.exists_liftImpl (j : SubAppZModLeComapData b a) (X : PointHyperplaneModel a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.linearMapIff)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → X.H φ ∈ Set.range j.linearMapIff) : ∃ Y : PointHyperplaneModel b, Eqv (Y.topNullCondition j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.linearMapIff := (isometryCone_2 _ _).injective
  have iooCarrier : ∀ {v}, v ≠ 0 → j.linearMapIff (Function.invFun j.linearMapIff (X.F v)) = X.F v :=
    fun hvImpl => Function.invFun_eq (hF _ hvImpl)
  have logInProof_5 : ∀ {φ}, IsNonzeroFinitelySupported p φ → j.linearMapIff (Function.invFun j.linearMapIff (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.linearMapIff (x ⊞₂ y) = j.linearMapIff x ⊞₂ j.linearMapIff y := coneIdentity _ _
  have hMatrixIdentity_82 : ∀ x y, conePairing x y = conePairing (j.linearMapIff x) (j.linearMapIff y) := fun x y => (matrixIdentity_20 _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
  have hFinsuppLapplyEqBy : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := by
    rw [← finsuppLapplyIdentity_3, ← finsuppLapplyIdentity_3, ← addIdentity_67]
    exact injectiveMono e₀₁
  refine ⟨{ F v := Function.invFun j.linearMapIff (X.F v)
            H φ := Function.invFun j.linearMapIff (X.H φ)
            smul_F g d hd := inj ?_
            smul_H g φ hφ := inj ?_
            F_smul c d hc := by rw [X.F_smul c d hc]
            H_smul c φ hc := by rw [X.H_smul c φ hc]
            mean := ?_
            antipodal := (coneInProof_5 j.hom (j.logLeNatAbs Unit)).1 ?_
            conePairing_F_F_eq_zero := ?_
            conePairing_F_H_eq_zero := ?_
            conePairing_H_H_eq_zero := ?_
            box_F_add_self_left := inj ?_
            box_H_add_self_left := inj ?_ }, iooCarrier (valueNeZero_3 0), logInProof_5 (eventuallyGtAtTopMono 0)⟩
  · rw [j.zModEq, iooCarrier hd, iooCarrier (g.1.map_ne_zero_iff.2 hd), X.smul_F g d hd]
  · rw [j.zModEq, logInProof_5 hφ, logInProof_5 (hφ.toLinearMapOnePoint g), X.smul_H g φ hφ]
  · exact (coneIdentity_5 j.hom (j.logLeNatAbs Unit) _).symm.trans ((congrArg L2Filtration.firstMoment (iooCarrier (valueNeZero_3 0))).trans X.mean)
  · exact (congrArg₂ L2Filtration.IsOpposite (iooCarrier (valueNeZero_3 0)) (logInProof_5 (eventuallyGtAtTopMono 0))).mpr X.antipodal
  · rw [hMatrixIdentity_82, iooCarrier (valueNeZero_3 0), iooCarrier (valueNeZero_3 1), X.conePairing_F_F_eq_zero]
  · rw [hMatrixIdentity_82, iooCarrier (valueNeZero_3 0), logInProof_5 (eventuallyGtAtTopMono 1), X.conePairing_F_H_eq_zero]
  · rw [hMatrixIdentity_82, logInProof_5 (eventuallyGtAtTopMono 0), logInProof_5 (eventuallyGtAtTopMono 1), X.conePairing_H_H_eq_zero]
  · rw [box, box, iooCarrier e₀₁, iooCarrier (valueNeZero_3 0), iooCarrier (valueNeZero_3 1), X.box_F_add_self_left]
  · rw [box, box, logInProof_5 hFinsuppLapplyEqBy, logInProof_5 (eventuallyGtAtTopMono 0), logInProof_5 (eventuallyGtAtTopMono 1), X.box_H_add_self_left]

variable {ι : Type}
def finiteDimensionalLeDegree (𝒢 : ι → PointHyperplaneModel a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, IsNonzeroFinitelySupported p φ ∧ S = ((𝒢 i).H φ).step t}

theorem appMembership_3 (𝒢 : ι → PointHyperplaneModel a) (g : eventuallyFixingGL p) : ∀ U ∈ finiteDimensionalLeDegree 𝒢, (a.hom g).app Unit U ∈ finiteDimensionalLeDegree 𝒢 := by
  rintro _ ⟨i, t, ⟨v, hvImpl, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 hvImpl, by rw [← (𝒢 i).smul_F g v hvImpl]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.toLinearMapOnePoint g, by rw [← (𝒢 i).smul_H g φ hφ]; rfl⟩⟩

theorem eqvEqUniv (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (𝒢 : ι → PointHyperplaneModel O.a) :
    ∃ (valuationSubringRatFunc_4 : FamIsClosedIInterData K (eventuallyFixingGL p)) (j : SubAppZModLeComapData valuationSubringRatFunc_4.a O.a) (germInProof_17 : ι → PointHyperplaneModel valuationSubringRatFunc_4.a), (∀ i, Eqv ((germInProof_17 i).topNullCondition j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.genClosure (finiteDimensionalLeDegree 𝒢) Unit) ∧
      ∀ κ [Fintype κ], valuationSubringRatFunc_4.M.genClosure {S | j.hom.app Unit S ∈ finiteDimensionalLeDegree 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := existsGen_2 O.a (finiteDimensionalLeDegree 𝒢) (appMembership_3 𝒢)
  have mem : ∀ U ∈ finiteDimensionalLeDegree 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (FiniteMassSubmoduleSystem.rangeIff_4 _ _).2 (FiniteMassSubmoduleSystem.sMembership_3 (.gen hU))
  choose germInProof_17 hMemUnionLeftGt using fun i => (𝒢 i).exists_liftImpl j
    (fun v hvImpl => FiniteMassSubmoduleSystem.coneEqY _ _ fun t => mem _ ⟨i, t, .inl ⟨v, hvImpl, rfl⟩⟩)
    fun φ hφ => FiniteMassSubmoduleSystem.coneEqY _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, germInProof_17, hMemUnionLeftGt, fun S => ?_, fun κ _ => FiniteMassSubmoduleSystem.genEqUniv fun U hU => ?_⟩
  · rw [hj]
    exact (FiniteMassSubmoduleSystem.rangeIff_4 _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem submoduleSystem_19 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : SubmoduleSystem.GeneratedBy 𝒰 κ B) :
    ∀ᶠ n in l, SubmoduleSystem.GeneratedBy (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → PointHyperplaneModel a} {Y : PointHyperplaneModel a} (h : ∀ i, Compatible (𝒢 i) Y)
include h

theorem atTopInProof_27 : ∀ U ∈ finiteDimensionalLeDegree 𝒢, ∀ᶠ n in atTop, L2Filtration.PairingsCancelAt (Y.f n) (Y.h n) U := by
  have one : ∀ n, coordFunctional p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, hvImpl, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have signIdentity : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact signIdentity.mono fun n hn => (h i).impTopSmulEq (eventuallyGtAtTopMono n) (one n) hvImpl (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono n) (one n) hφ (.inl hn) t

theorem fixFix {S : M.Sub Unit} (hS : S ∈ M.genClosure (finiteDimensionalLeDegree 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    L2Filtration.PairingsCancelAt (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.smul g (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement S := fun g => (coneEqApp_2 _ _ S).trans (by rw [fix])
  refine (isClosedInProof_6 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (submoduleSystem_19 (𝒱 := fun n => {U | L2Filtration.PairingsCancelAt (Y.f n) (Y.h n) U}) (atTopInProof_27 h) hB).exists
  have comapBoundZeroLeOneLe : L2Filtration.PairingsCancelAt (Y.f n) (Y.h n) B := FiniteMassSubmoduleSystem.subIffClosureSubset (Y.valueEqZero_32 (eventuallyGtAtTopMono n) (by simp))
    (Y.normIdentity (valueNeZero_3 n)) (fun _ hU => hU) (FiniteMassSubmoduleSystem.sMembership_3 hn)
  refine ⟨a.smul (subgroupZMod_5 p 0 n)⁻¹ (L2Filtration.ofLatticeElement B), ?_, ?_⟩
  · have back : a.smul (subgroupZMod_5 p 0 n) (a.smul (subgroupZMod_5 p 0 n)⁻¹ (L2Filtration.ofLatticeElement B)) = L2Filtration.ofLatticeElement B := by
      rw [← Action.mulIdentity_47, mul_inv_cancel, Action.xIdentity_9]
    rwa [Set.mem_ofPred_eq, IdealIndRenameBindData, ← a.matrixIdentity_111 (subgroupZMod_5 p 0 n), ← a.matrixIdentity_111 (subgroupZMod_5 p 0 n) _ (Y.h 0), back, Y.equivIdentity_2,
      Y.equivIdentity_3]
  · rw [← L2Filtration.distIdentity_19] at hd
    rw [← fix' (subgroupZMod_5 p 0 n)⁻¹]
    exact ((isometryCone_2 _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end ArithmeticProofFramework.ResidueGeometry
