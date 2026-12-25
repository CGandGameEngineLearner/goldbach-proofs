module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.TransitionMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure CompleteRankLattice.UltrafilterSubmoduleSystemProduct {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)] (N : Type u) [CompleteRankLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  hClsEqTendstoGt : ∀ a, val (cls a) = ultralimit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C
theorem CompleteRankLattice.existsLimUniv {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteRankLattice N), Nonempty (CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) :=
  letI := LatticeInfCommTheory.QuotientSetoidCarrier.strictInProof h
  ⟨LatticeInfCommTheory.QuotientSetoidCarrier 𝒰 L, this, ⟨⟨LatticeInfCommTheory.QuotientSetoidCarrier.idealInclusion 𝒰 L, LatticeInfCommTheory.QuotientSetoidCarrier.surjectiveInProof_10, fun _ => rfl, C, h⟩⟩⟩
theorem CompleteRankLattice.subGt {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)] (C : ℝ)
    (h : ∀ i, totalRank (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteRankLattice N), Nonempty (CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) :=
  CompleteRankLattice.existsLimUniv 𝒰 L C (.of_forall h)
namespace CompleteRankLattice.UltrafilterSubmoduleSystemProduct
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N)
theorem tendstoGtAtTop_8 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.hClsEqTendstoGt a ▸ LatticeInfCommTheory.tendstoGt_25 hC a
theorem tendstoGtRel (a b : ∀ i, L i) :
    Tendsto (fun i => RealValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 (RealValuedLattice.rel (U.cls a) (U.cls b))) := by
  rw [RealValuedLattice.rel, ← InfHomClass.map_inf]
  exact (U.tendstoGtAtTop_8 a).sub (U.tendstoGtAtTop_8 (a ⊓ b))
theorem tendstoGtStep_2 (a b : ∀ i, L i) :
    Tendsto (fun i => RealValuedLattice.rankDistance (a i) (b i)) 𝒰 (𝓝 (RealValuedLattice.rankDistance (U.cls a) (U.cls b))) := by
  simpa only [RealValuedLattice.relIdentity_2] using (U.tendstoGtRel a b).add (U.tendstoGtRel b a)
theorem clsIffTendsto {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => RealValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => RealValuedLattice.relEqZero h ▸ U.tendstoGtRel a b,
    fun h => RealValuedLattice.aLeB (tendsto_nhds_unique (U.tendstoGtRel a b) h).le⟩
theorem clsIdentity {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  RealValuedLattice.aEqB_5 (tendsto_nhds_unique (U.tendstoGtStep_2 a b) (LatticeInfCommTheory.CondSuccCondition.tendstoConstNhdsCongr h))
theorem idealInclusionEqTop : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem clsEqBot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendstoGtLam_4 : Tendsto (fun i => totalRank (L i)) 𝒰 (𝓝 (totalRank N)) := by
  have h := U.tendstoGtAtTop_8 ⊤
  rwa [U.idealInclusionEqTop] at h
theorem injectiveEqIsPushout {L' : I → Type u} [∀ i, CompleteRankLattice (L' i)] {N' : Type u} [CompleteRankLattice N'] (U' : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.clsIffTendsto.2 (squeeze_zero' (.of_forall fun _ => RealValuedLattice.relNonneg ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.clsIffTendsto.1 hab).const_mul C))
    exact (sub_le_sub_left (RealValuedLattice.strictMonotoneLe (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendstoGtAtTop_8 _).sub (U'.tendstoGtAtTop_8 _))
    (((U.tendstoGtAtTop_8 a).sub (U.tendstoGtAtTop_8 (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end CompleteRankLattice.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
