module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.SubmodulePowerSeries
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.QuotientAndGradedSystems.Isomorphic

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure SubalgebraEndIdemSupportIdentityData (M : FiniteMassSubmoduleSystem.{0} K) (ι : Type) where
  π : ι →₀ M.toSubmoduleSystem.subalgebraEnd
  idem : ∀ i, π i * π i = π i
  supportIdentity : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace SubalgebraEndIdemSupportIdentityData
variable {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)
open Classical in
def degreeOfEqMinpoly (s : Set ι) : M.toSubmoduleSystem.subalgebraEnd := G.π.sum fun i f => if i ∈ s then f else 0
def intermediateFieldGt (s : Set ι) : M.Sub Unit := Sub.subInProof_3 (G.degreeOfEqMinpoly s) ⊤
def IsLocalRingIdealCondition (S : M.Sub Unit) : Prop := ∀ i, S.subInProof_3 (G.π i) ≤ S

open Classical in
private theorem inlIdentity_3 (s : Set ι) : G.degreeOfEqMinpoly s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem mulIdentity_88 (s : Set ι) (i : ι) : G.degreeOfEqMinpoly s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [inlIdentity_3, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.supportIdentity j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem inlIdentitySumEqSingleEq (i : ι) : G.degreeOfEqMinpoly {i} = G.π i := by
  rw [inlIdentity_3, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem mulEqInter (s s' : Set ι) : G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly s' = G.degreeOfEqMinpoly (s ∩ s') := by
  rw [G.inlIdentity_3 s', inlIdentity_3 G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', mulIdentity_88]
theorem univEqOne_2 : G.degreeOfEqMinpoly Set.univ = 1 := by
  simpa [degreeOfEqMinpoly] using G.total
theorem unionEqAdd {s s' : Set ι} (h : Disjoint s s') : G.degreeOfEqMinpoly (s ∪ s') = G.degreeOfEqMinpoly s + G.degreeOfEqMinpoly s' := by
  rw [inlIdentity_3, inlIdentity_3, inlIdentity_3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem interIdentity_6 (s s' : Set ι) (w : M.toSubmoduleSystem.W) : (G.degreeOfEqMinpoly s).1 ((G.degreeOfEqMinpoly s').1 w) = (G.degreeOfEqMinpoly (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.mulEqInter s s')) w
private theorem iffInterIdentityInterSelf {s : Set ι} {x : Unit → M.toSubmoduleSystem.W} : x ∈ (G.intermediateFieldGt s).1 ↔ (G.degreeOfEqMinpoly s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.interIdentity_6 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem sBound_20 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.subInProof_3 (G.π i) ≤ S) :
    A.subInProof_3 (G.degreeOfEqMinpoly s) ≤ S := by
  classical
  rw [inlIdentity_3]
  refine Finset.sum_induction _ (fun f => A.subInProof_3 f ≤ S)
    (fun f g hf hg => (Sub.addBound_11 f g A).trans (sup_le hf hg)) ((Sub.botIdentity A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.botIdentity A).trans_le bot_le
private theorem subIdentity_114 (i : ι) : G.intermediateFieldGt {i} = Sub.subInProof_3 (G.π i) ⊤ := by rw [intermediateFieldGt, inlIdentitySumEqSingleEq]
private theorem mulBoundInProof_264 (s : Set ι) (f : M.toSubmoduleSystem.subalgebraEnd) (A : M.Sub Unit) :
    A.subInProof_3 (G.degreeOfEqMinpoly s * f) ≤ G.intermediateFieldGt s := (Sub.mulIdentity_15 _ _ A).trans_le ((Sub.galoisConnectionSub _).monotone_l le_top)
theorem sBoundSubLe {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.intermediateFieldGt s ≤ G.intermediateFieldGt s' := by
  refine G.sBound_20 fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.botIdentity]
    exact bot_le
  · have := G.mulBoundInProof_264 s' (G.π i) ⊤
    rwa [mulIdentity_88, ite_eq_left (h i hi h₀)] at this
theorem univEqTop : G.intermediateFieldGt Set.univ = ⊤ := by rw [intermediateFieldGt, univEqOne_2, Sub.aIdentity_4]
theorem emptyEqBot : G.intermediateFieldGt ∅ = ⊥ := bot_unique (G.sBound_20 fun _ hi => hi.elim)
theorem interIdentity_3 (s s' : Set ι) : G.intermediateFieldGt (s ∩ s') = G.intermediateFieldGt s ⊓ G.intermediateFieldGt s' := by
  refine le_antisymm (le_inf (G.sBoundSubLe fun _ hi _ => hi.1) (G.sBoundSubLe fun _ hi _ => hi.2)) fun x hx => ?_
  rw [iffInterIdentityInterSelf, ← interIdentity_6, G.iffInterIdentityInterSelf.1 hx.2, G.iffInterIdentityInterSelf.1 hx.1]
theorem coordLeWithZero {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.intermediateFieldGt {i} ≤ S) : G.intermediateFieldGt s ≤ S :=
  G.sBound_20 fun i hi => G.subIdentity_114 i ▸ h i hi
theorem sBound_3 {s : Set ι} {S : M.Sub Unit} {f : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ i ∈ s, (G.intermediateFieldGt {i}).subInProof_3 f ≤ S) :
    (G.intermediateFieldGt s).subInProof_3 f ≤ S :=
  (Sub.galoisConnectionSub f _ _).2 (G.coordLeWithZero fun i hi => (Sub.galoisConnectionSub f _ _).1 (h i hi))
theorem sBoundSubIdentityLe {f : M.toSubmoduleSystem.subalgebraEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.intermediateFieldGt s).subInProof_3 f ≤ G.intermediateFieldGt (φ '' s) := by
  refine G.sBound_3 fun i hi => ?_
  rw [subIdentity_114, ← Sub.mulIdentity_15, h i, mul_assoc, ← G.inlIdentitySumEqSingleEq (φ i)]
  exact (G.mulBoundInProof_264 _ _ ⊤).trans (G.sBoundSubLe fun _ e _ => ⟨i, hi, e.symm⟩)
theorem subInProof_79 {f : M.toSubmoduleSystem.subalgebraEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.IsLocalRingIdealCondition (Sub.subInProof_18 f ⊥) := fun i => by
  rw [← Sub.galoisConnectionSub f, ← Sub.mulIdentity_15, h i, Sub.mulIdentity_15]
  exact ((Sub.galoisConnectionSub _).monotone_l ((Sub.galoisConnectionSub f).l_u_le ⊥)).trans (Sub.galoisConnectionSub _).l_bot.le
private theorem IsLocalRingIdealCondition.unionIdentity_14 {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (h : G.IsLocalRingIdealCondition S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.intermediateFieldGt (s ∪ s') = S ⊓ G.intermediateFieldGt s ⊔ S ⊓ G.intermediateFieldGt s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.sBoundSubLe fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.sBoundSubLe fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.degreeOfEqMinpoly u).1 (x k)) ∈ (S ⊓ G.intermediateFieldGt u).1 := fun u =>
    ⟨G.sBound_20 (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.iffInterIdentityInterSelf.1 hx.2
  rw [G.unionEqAdd hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem IsLocalRingIdealCondition.unionEqAdd_7 {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (h : G.IsLocalRingIdealCondition S) {s s' : Set ι}
    (hs : Disjoint s s') : rank (S ⊓ G.intermediateFieldGt (s ∪ s')) = rank (S ⊓ G.intermediateFieldGt s) + rank (S ⊓ G.intermediateFieldGt s') := by
  rw [← rank_sup_add_rank_inf, ← h.unionIdentity_14 hs, ← inf_inf_distrib_left, ← interIdentity_3, hs.inter_eq, emptyEqBot, inf_bot_eq,
    FiniteMassSubmoduleSystem.rank_bot, add_zero]
theorem IsLocalRingIdealCondition.sumIdentity_93 {G : SubalgebraEndIdemSupportIdentityData M ι} {S : M.Sub Unit} (h : G.IsLocalRingIdealCondition S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : rank (S ⊓ G.intermediateFieldGt (⋃ k ∈ t, s k)) = ∑ k ∈ t, rank (S ⊓ G.intermediateFieldGt (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [emptyEqBot, FiniteMassSubmoduleSystem.rank_bot]
  | insert k t hk ih =>
    have disjointSpan : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.unionEqAdd_7 disjointSpan, Finset.sum_insert hk, ih (hs.subset (by simp))]
end SubalgebraEndIdemSupportIdentityData

section monotoneL
variable {ι : Type} [Fintype ι]
theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSubmoduleSystem.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := EvalApplyInjectiveMapQTheory.existsMatrixFinrank_2 b
  ⟨_, h.leAntisymmSubmoduleEq U⟩
def singleIdentity_2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
private theorem singleIdentityIdentity_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (singleIdentity_2 b U).1 = EvalApplyInjectiveMapQTheory.submodulePowerSeries b U :=
  (subEqEval b U).choose_spec
theorem singleIdentityIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    singleIdentity_2 b U ≤ S ↔ ∀ v ∈ b, U.columnImage v ≤ S := by
  rw [Sub.iffIffConst, singleIdentityIdentity_11, Submodule.span_le]
  exact ⟨fun h v hvImpl x hx => h ⟨v, hvImpl, Sub.scalarColumnImageIff.1 hx⟩, fun h x ⟨v, hvImpl, hx⟩ => h v hvImpl (Sub.scalarColumnImageIff.2 hx)⟩
theorem singleIdentityIdentity_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : singleIdentity_2 (b ⊔ b') U = singleIdentity_2 b U ⊔ singleIdentity_2 b' U := by
  refine le_antisymm (singleIdentityIffScalarColumnImage.2 fun v hvImpl x hx => ?_) (sup_le
    (singleIdentityIffScalarColumnImage.2 fun v hvImpl => singleIdentityIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvImpl))
    (singleIdentityIffScalarColumnImage.2 fun v hvImpl => singleIdentityIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvImpl)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvImpl
  obtain ⟨w, hw, rfl⟩ := Sub.scalarColumnImageIff.1 hx
  exact Submodule.mem_sup.2 ⟨_, singleIdentityIffScalarColumnImage.1 le_rfl c hc (Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩),
    _, singleIdentityIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarColumnImageIff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem singleIdentityIdentity_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : singleIdentity_2 (b ⊓ b') U = singleIdentity_2 b U ⊓ singleIdentity_2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.subMatrixEq, Submodule.mem_inf, singleIdentityIdentity_11, EvalApplyInjectiveMapQTheory.dualIff_2, forall_and]
    exact and_and_left
theorem singleIdentityEqFinrank (b : Submodule K (ι → K)) (U : M.Sub Unit) : rank (singleIdentity_2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalApplyInjectiveMapQTheory.existsMatrixFinrank_2 b
  rw [← h.subEqMul_2 U]
  exact congrArg rank (Subtype.ext ((singleIdentityIdentity_11 b U).trans (h.leAntisymmSubmoduleEq U).symm))
end monotoneL

section Matrix2g
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem submoduleIdentity_32 (hBA : B ≤ A) (t : Matrix κ κ M.toSubmoduleSystem.subalgebraEnd) (hA : A.subInProof_34 t ≤ A) (hB : B.subInProof_34 t ≤ B) :
    ∃ g : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (relDistinct _ _)).toSubmoduleSystem.subalgebraEnd, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨linearMapProj t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  EvalApplyInjectiveMapQTheory.submoduleIdentity_32 hBA t hA hB
def subalgebraSubalgebraEnd (b a : M.Sub Unit) : Subalgebra K M.toSubmoduleSystem.subalgebraEnd where
  carrier := {f | a.subInProof_3 f ≤ a ∧ b.subInProof_3 f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.mulIdentity_15 f g a).trans_le (((Sub.galoisConnectionSub f).monotone_l hg.1).trans hf.1),
    (Sub.mulIdentity_15 f g b).trans_le (((Sub.galoisConnectionSub f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.addBound_11 f g a).trans (sup_le hf.1 hg.1),
    (Sub.addBound_11 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem existsSubalgebraEndSub {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : subalgebraSubalgebraEnd b a →ₐ[K] (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd,
    (∀ f (S : M.Sub Unit), S ≤ a → (subInProof_31 h Unit S).subInProof_3 (ψ f) = subInProof_31 h Unit (S.subInProof_3 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.subInProof_3 f.1 ≤ b := by
  choose g hg using fun f : subalgebraSubalgebraEnd b a => EvalApplyInjectiveMapQTheory.existsActMatrix h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).isomorphicImpl (EvalApplyInjectiveMapQTheory.algebraMapInProof_29 h r) (algebraMap K (subalgebraSubalgebraEnd b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).isomorphicImpl ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).isomorphicImpl ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).subMonotoneLEq f.2.1 hS, fun f => (hg f).iffGIdentity f.2.1⟩
end Matrix2g

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
