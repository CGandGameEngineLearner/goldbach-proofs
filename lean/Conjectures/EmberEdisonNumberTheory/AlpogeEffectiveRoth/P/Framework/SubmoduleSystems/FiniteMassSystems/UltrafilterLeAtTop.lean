module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.StepStrictBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open RadialMetricAction

theorem L2Filtration.IsOpposite.distIdentity_15 {L : Type*} [CompleteRankLattice L] {x x' : L2Filtration L} (h : L2Filtration.IsOpposite x x') (A : ℝ≥0) :
    dist x' (x'.truncate A) = dist x (x.truncate A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [L2Filtration.distEqMax, L2Filtration.distEqMax, h.castGtNeSec, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  {x x' : ∀ i, L2Filtration (L i)}

theorem L2Filtration.FilterDistCondition.topInProof (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : ∀ i, L2Filtration.IsOpposite (x i) (x' i)) : L2Filtration.FilterDistCondition 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).distIdentity_15 A).trans_le hi

theorem L2Filtration.FilterDistCondition.rootFilterEventuallyLeConst (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    L2Filtration.FilterDistCondition 𝒰 x' := .rootFilter fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)
theorem distEqZeroTendstoNhdsUniqueEq (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.mvPolynomialIffHyperfilter x = U.mvPolynomialIffHyperfilter x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendstoGtDist hx (hx.rootFilterEventuallyLeConst h)) h)

theorem limIdentityConstIdentity (hx : L2Filtration.FilterDistCondition 𝒰 x) (h : ∀ i, L2Filtration.IsOpposite (x i) (x' i)) : L2Filtration.IsOpposite (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') := by
  rw [L2Filtration.IsOpposite, ← (U.limIdentity hx (hx.topInProof h)).2, U.limsupCongrMonoEq (y := fun _ => L2Filtration.const 0) (.of_forall h),
    (U.constIdentity_4 0).2, L2Filtration.constIdentity_2]

theorem clsInProof_6 (hx : L2Filtration.FilterDistCondition 𝒰 x) (hx' : L2Filtration.FilterDistCondition 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, L2Filtration.PairingsCancelAt (x i) (x' i) (S i)) : L2Filtration.PairingsCancelAt (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') (U.cls S) := by
  rw [L2Filtration.PairingsCancelAt, ← (U.clsIdentity_3 S).2]
  exact tendsto_nhds_unique ((U.tendstoGtLim (U.clsIdentity_3 S).1 hx).add (U.tendstoGtLim (U.clsIdentity_3 S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CompleteRankLattice.UltrafilterSubmoduleSystemProduct
end Lattice

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem stepIdentityApplyIteEq_3 {M : FiniteMassSubmoduleSystem.{u} R} (x : M.F) (A : ℝ≥0) : (subInProof_49 ι x).truncate A = subInProof_49 ι (x.truncate A) := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [L2Filtration.stepIdentity, stepIdentity_9, apply_ite (SubmoduleSystem.Sub.pow ι), SubmoduleSystem.Sub.subEqTop_3, SubmoduleSystem.Sub.subEqBot_8]

theorem subIdentity_177 {M : FiniteMassSubmoduleSystem.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => SubmoduleSystem.Sub.spanBound_2 (iInf_le U j)) ?_
  rw [SubmoduleSystem.Sub.powEqENNReal]
  refine Finset.le_inf fun i _ => ?_
  rw [comap_iInfImpl]
  exact iInf_mono fun j => by rw [SubmoduleSystem.Sub.powEqENNReal]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{u} R} {N : FiniteMassSubmoduleSystem.{u} R} {x : ∀ i, (P i).F}
theorem posCardGt (hx : L2Filtration.FilterDistCondition 𝒰 x) : L2Filtration.FilterDistCondition 𝒰 fun i => subInProof_49 ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [stepIdentityApplyIteEq_3]
  refine (L2Filtration.distBound_67 _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).truncate A)]

theorem UltrafilterSubmoduleSystemProduct.subIdentityPowGt (U : UltrafilterSubmoduleSystemProduct 𝒰 P N) (hx : L2Filtration.FilterDistCondition 𝒰 x) :
    subInProof_49 ι (U.mvPolynomialIffHyperfilter x) = (U.subInProof_35 ι).mvPolynomialIffHyperfilter fun i => subInProof_49 ι (x i) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity_9, CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio _ hx, CompleteRankLattice.UltrafilterSubmoduleSystemProduct.stepEqIio _ (posCardGt hx)]
  simp only [subIdentity_177, UltrafilterSubmoduleSystemProduct.clsEqIdealInclusion, stepIdentity_9, U.idealInclusionIdentity_9]
end Pow

theorem LaxHom.distBound_241 {M N : FiniteMassSubmoduleSystem.{u} R} {d : LaxHom M N} {V : M.F} {V' : N.F} (topInProof : L2Filtration.IsOpposite (d.mapFiltration V) V')
    (comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (d.mapFiltration V) V' (d.mapFiltration x)) (lowIdentity : ∀ x, conePairing (d.mapFiltration x) (d.mapFiltration V) = conePairing x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.mapFiltration x) (d.mapFiltration y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.mapFiltration (z ⊞₂ t • V) = d.mapFiltration z ⊞₂ t • d.mapFiltration V := fun z => by
    rw [d.continuousContinuousEq, d.continuousContinuousEq_2]
    rw [d.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, lowIdentity]
  rw [← (topInProof.smul t).distBound (topInProof.smulStepCondition (comapBound x) t) (topInProof.smulStepCondition (comapBound y) t), ← box, ← box]
  simpa using d.lipschitzWithInProof_2.dist_le_mul _ _

theorem tendstoGeDist_3 {M : FiniteMassSubmoduleSystem.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [boxMidIdentityEq _ x, boxMidIdentityEq _ y]
  exact tendsto_atTop_ciInf (antitoneGeDist V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : FiniteMassSubmoduleSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.SubAntiAntitoneCastSuccLeSuccData} (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (isOpenMemTarget : Tendsto (fun i => dist ((C i).stepCondition_4 V) ((C i).univTopIdentity (v i))) 𝒰 (𝓝 0))
include isOpenMemTarget

theorem powGt_52 : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).univTopIdentity (v i) :=
  (UltrafilterSubmoduleSystemProduct.ofForallGt (fun i => (C i).valueNonnegPolynomialLe) V).rootFilterEventuallyLeConst isOpenMemTarget

theorem topGt_4 : L2Filtration.FilterDistCondition 𝒰 fun i => (C i).univTopIdentity fun j => -v i j :=
  (powGt_52 isOpenMemTarget).topInProof fun i => (C i).matrixFiniteRangeGt (v i)

theorem UltrafilterSubmoduleSystemProduct.appGtGt_2 : (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V = U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity (v i) :=
  (U.appGt _ V).trans ((U.subInProof_35 Unit).distEqZeroTendstoNhdsUniqueEq (UltrafilterSubmoduleSystemProduct.ofForallGt _ V) isOpenMemTarget)

theorem UltrafilterSubmoduleSystemProduct.topGtClsGt (S : M.Sub ι) : L2Filtration.PairingsCancelAt (subInProof_49 ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V))
    (subInProof_49 ι (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j)) ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := by
  rw [U.appGtGt_2 isOpenMemTarget, U.subIdentityPowGt (powGt_52 isOpenMemTarget), U.subIdentityPowGt (topGt_4 isOpenMemTarget)]
  exact (U.subInProof_35 ι).clsInProof_6 (posCardGt (powGt_52 isOpenMemTarget)) (posCardGt (topGt_4 isOpenMemTarget))
    fun i => (C i).stepIdentityLeTotalGt_2 (v i) S

theorem UltrafilterSubmoduleSystemProduct.lamGtTopGt (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
  have lamGt := UltrafilterSubmoduleSystemProduct.ofForallGt (𝒰 := 𝒰) fun i => (C i).valueNonnegPolynomialLe
  have topInProof : L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j) := by
    rw [U.appGtGt_2 isOpenMemTarget]
    exact (U.subInProof_35 Unit).limIdentityConstIdentity (powGt_52 isOpenMemTarget) fun i => (C i).matrixFiniteRangeGt (v i)
  have comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) (U.mvPolynomialIffHyperfilter fun i => (C i).univTopIdentity fun j => -v i j)
      ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x) := fun x a => by
    rw [U.appGtGt_2 isOpenMemTarget]
    exact (U.subInProof_35 Unit).clsInProof_6 (powGt_52 isOpenMemTarget) (topGt_4 isOpenMemTarget)
      fun i => (C i).stepIdentityLeTotalGt (v i) (x.step a)
  have lowIdentity : ∀ x, conePairing ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration x) ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V) = conePairing x V :=
    fun x => by
      rw [U.appGt, U.appGt]
      exact tendsto_nhds_unique ((U.subInProof_35 Unit).tendstoGtLim (lamGt x) (lamGt V))
        (tendsto_const_nhds.congr fun i => ((C i).matrixIdentity_371 (hC i) x).symm)
  refine ⟨topInProof, comapBound, lowIdentity, fun x y => ?_⟩
  convert tendstoGeDist_3 V x y using 2
  refine le_antisymm (le_ciInf (LaxHom.distBound_241 topInProof comapBound lowIdentity x y)) ?_
  rw [U.appGt, U.appGt]
  exact ge_of_tendsto' ((U.subInProof_35 Unit).tendstoGtDist (lamGt x) (lamGt y)) fun i => (C i).distGe (hC i) x y
end Limit

theorem ultrafilterLeAtTop_2 (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (C : ℕ → M.SubAntiAntitoneCastSuccLeSuccData) (𝒰 : Ultrafilter ℕ) (N : FiniteMassSubmoduleSystem.{u} R)
      (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) (V' : N.F) (b : ClosedAppSubAppData G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V V' ∧ (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).SubAppCondition_2 a b ∧
      (∀ g, b.linearMapIff g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subInProof_49 ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)) (subInProof_49 ι V')
        ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := by
  choose C v hC lt using fun i : ℕ => stepStrictBound V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have isOpenMemTarget : Tendsto (fun i => dist ((C i).stepCondition_4 V) ((C i).univTopIdentity (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := subGt (hyperfilter ℕ) (fun i => (C i).grImpl) M.mass fun i => (C i).valueNonnegPolynomialLe.eNNRealLeMetric.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).appEqTop, (a.hom g).appEqBot, congrArg (·.step t) (hV g)]
  choose b zMod_5 lift using fun i => (C i).subEqApp a (fix i)
  obtain ⟨β, hβ⟩ := U.appEqIdealInclusion b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.lamGtTopGt isOpenMemTarget hC, U.idealInclusionSubmoduleSystem _ zMod_5 hβ, fun g => ?_,
    fun ι _ => U.topGtClsGt isOpenMemTarget⟩
  rw [U.srcEqLim (fun i => (b i).coneStep g) (hβ g Unit) (topGt_4 isOpenMemTarget)]
  exact congrArg U.mvPolynomialIffHyperfilter (funext fun i => (C i).injectiveSubAppEq (fix i) (lift i) g _)
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
