module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.SubalgebraSubalgebraEnd

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)

theorem interIdentity_4 (s s' : Set ι) (v : M.toSubmoduleSystem.W) : (G.degreeOfEqMinpoly s).1 ((G.degreeOfEqMinpoly s').1 v) = (G.degreeOfEqMinpoly (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.mulEqInter s s')) v

theorem iffInterIdentityInterSelf {s : Set ι} {v : M.toSubmoduleSystem.W} : (fun _ : Unit => v) ∈ (G.intermediateFieldGt s).1 ↔ (G.degreeOfEqMinpoly s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.degreeOfEqMinpoly s).1 (u ()) = v := congrFun e ()
  rw [← e, interIdentity_4, Set.inter_self]

theorem disjointComplRightMem (s : Set ι) (v : M.toSubmoduleSystem.W) : (fun _ : Unit => (G.degreeOfEqMinpoly s).1 v) ∈ (G.intermediateFieldGt s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem emptyEqZero : G.degreeOfEqMinpoly ∅ = 0 := by simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly]

theorem disjointComplRightUnionComplSelfMem {s : Set ι} {v : M.toSubmoduleSystem.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.intermediateFieldGt s).1 := by
  have split : G.degreeOfEqMinpoly s + G.degreeOfEqMinpoly sᶜ = 1 := by rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne_2]
  have off : (G.degreeOfEqMinpoly sᶜ).1 v = 0 := by
    rw [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.degreeOfEqMinpoly s).1 v + (G.degreeOfEqMinpoly sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← iffInterIdentityInterSelf] at sum

theorem hiLinearMapMem {s s' : Set ι} {f : M.toSubmoduleSystem.subalgebraEnd} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toSubmoduleSystem.W} (hvImpl : (fun _ : Unit => v) ∈ (G.intermediateFieldGt s).1) : (fun _ : Unit => f.1 v) ∈ (G.intermediateFieldGt s').1 := by
  refine G.sBound_3 (f := f) (fun i hi => ?_) ⟨_, hvImpl, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine disjointComplRightUnionComplSelfMem G (v := f.1 ((G.degreeOfEqMinpoly {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.inlIdentitySumEqSingleEq]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sumEqOne_2 {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.degreeOfEqMinpoly {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem valueEqZero_213 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.degreeOfEqMinpoly s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
