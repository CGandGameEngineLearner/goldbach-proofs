module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.SublatticeBotTopIciData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure SubmoduleSystem.ClosedImpl {M : SubmoduleSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap t ∈ 𝒲 ι
theorem SubmoduleSystem.submoduleSystemGt {M : SubmoduleSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.ClosedImpl fun ι _ => {S | SubmoduleSystem.GeneratedBy 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem FiniteMassSubmoduleSystem.submoduleSystemGt_4 {M : FiniteMassSubmoduleSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.ClosedImpl fun ι _ => M.genClosure 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.genClosure 𝒰 ι ↔ ∃ B, (M.genInProof_3 𝒰).app ι B = A :=
    (M.rangeIff_4 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, SubmoduleSystem.Hom.appEqBot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SubmoduleSystem.Hom.appIdentity _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SubmoduleSystem.Hom.appIdentity_3 _ A B⟩
  · exact lift.2 ⟨_, SubmoduleSystem.Hom.app_map _ t A⟩
  · exact lift.2 ⟨_, SubmoduleSystem.Hom.app_comap _ t A⟩

namespace SubmoduleSystem.ClosedImpl
variable {M : SubmoduleSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleSystem.ClosedImpl 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem productSubmodules {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    SubmoduleSystem.Sub.pi A ∈ 𝒲 (ι × J) := by
  rw [SubmoduleSystem.Sub.subEqUniv]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def iffLinearIndependentSubmodule : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end SubmoduleSystem.ClosedImpl

namespace SubmoduleSystem.Sub
variable {M : SubmoduleSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem iffAndCongrSwap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr submoduleSystemIff (submoduleSystemIffArithmeticAction.trans ?_)
  rw [arithmeticActionIdentity_10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact submoduleSystemIff
open Classical in
theorem comapSubmoduleIdentity_47 (S : M.Sub ι) (T : M.Sub κ) :
    T.rectProd S = (S.rectProd T).comap fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  aEqB fun x => by
    refine Iff.trans ?_ submoduleSystemIffArithmeticAction.symm
    rw [arithmeticActionIdentity_10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact iffAndCongrSwap.trans (and_comm.trans (iffAndCongrSwap (x := fun k => x k.swap)).symm)
open Classical in
theorem singleIdentityEqComapSubmodule (S : M.Sub ι) (U : M.Sub Unit) :
    S.rectProd U = (S ⊓ U.pow ι).comap fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  aEqB fun x => by
    refine Iff.trans ?_ submoduleSystemIffArithmeticAction.symm
    rw [arithmeticActionIdentity_10 (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact iffAndCongrSwap.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (aevalMemSubmodule_3 (x := fun i => x (i, ()))).symm)

private theorem productSubmodulesIdentity_5 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (pi fun i => V i ⊓ U) = pi V ⊓ U.pow (Unit × κ) :=
  aEqB fun x => by
    simp only [iffIff, submoduleSystemIff, aevalMemSubmodule_3, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem comapSubmoduleSel (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : rank (M := M) (X.comap t) = rank X := by
  have gEqInl : (X.comap t).map t = X := SubmoduleSystem.Sub.aEqB fun y => by
    simp only [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_10 e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.comap t ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => SubmoduleSystem.Sub.subIff_3.2 <| by
    have := SubmoduleSystem.Sub.subIff_3.1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hx.2)
    rw [arithmeticActionIdentity_10 e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [rank_eq_rank_map_add_rank_inf_ker t, gEqInl, ker, rank_bot, add_zero]
open Classical in
private theorem singleIdentity_32 (S : M.Sub ι) (T : M.Sub κ) : rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_47]
  exact comapSubmoduleSel (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem singleIdentitySubmoduleSystem (S : M.Sub ι) (U : M.Sub Unit) :
    rank (M := M) (S.rectProd U) = rank (M := M) (S ⊓ U.pow ι) := by
  rw [SubmoduleSystem.Sub.singleIdentityEqComapSubmodule]
  exact comapSubmoduleSel (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end FiniteMassSubmoduleSystem

def FiniteMassSubmoduleSystem.Indep (M : FiniteMassSubmoduleSystem.{u} R) (𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ matrixSub_16 κ,
    FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T

namespace FiniteMassSubmoduleSystem.Indep
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 matrixSub_16) : M.Indep matrixSub_16 𝒲 := fun T hT S hS => by
  rw [singleIdentity_32, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16)
include h c c'
theorem matrixSub_11 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSub_16 Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ U.pow ι) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank U := by
  rw [← singleIdentitySubmoduleSystem, h S hS U hU]
theorem submoduleSystemIdentity_22 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ matrixSub_16 Unit) : SubmoduleSystem.Sub.isUnitGtElim v (fun i => V i ⊓ U) = SubmoduleSystem.Sub.isUnitGtElim v V ⊓ U.pow ι := by
  rw [SubmoduleSystem.Sub.subIdentity_17, SubmoduleSystem.Sub.subIdentity_17, SubmoduleSystem.Sub.productSubmodulesIdentity_5]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.productSubmodules hV
  refine aEqB_4 (le_inf (SubmoduleSystem.Sub.monoIdentity t inf_le_left)
    ((SubmoduleSystem.Sub.monoIdentity t inf_le_right).trans (SubmoduleSystem.Sub.arithmeticActionSumMemLe t U))) ?_
  have h₁ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (SubmoduleSystem.Sub.pi V ⊓ U.pow _)
  rw [inf_right_comm, h.matrixSub_11 c c' hS hU, h.matrixSub_11 c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    rank_eq_rank_map_add_rank_inf_ker t (SubmoduleSystem.Sub.pi V)] at h₁
  rw [h.matrixSub_11 c c' (c.map t _ hS) hU]
  linarith
private theorem subBot : SublatticeBotTopIciData (L := M.Sub Unit) c.iffLinearIndependentSubmodule c'.iffLinearIndependentSubmodule :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [SubmoduleSystem.Sub.nIdentity, subCardEq] using h.matrixSub_11 c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.mass = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ matrixSub_16 Unit)
include hm hy hz
theorem prodIdentity_7 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ matrixSub_16 Unit) :
    L2Filtration.jointRankMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((L2Filtration.jointRankMeasure y y').prod (L2Filtration.jointRankMeasure z z')).map fun p => p.1 + p.2 :=
  (h.subBot c c').prodIdentity_7 hy hz hy' hz'
theorem distIdentity_29 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ matrixSub_16 Unit)
    (h0 : y.firstMoment = y'.firstMoment) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.subBot c c').distIdentity_29 hy hz hy' hz' hm h0
end FiniteMassSubmoduleSystem.Indep

theorem IndependentRanksMultiply.pEqZero {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K}
    {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : IndependentRanksMultiply Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I) ι S}) fun ι _ => {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end ArithmeticProofFramework
