module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration
open RadialMetricAction
namespace Flat
variable {L : Type*} [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : L2Filtration L} {A B : Set Ω} {S T : L}

theorem subringInProof_10.isomorphicImpl (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem subringInProof_10.congr (hS : Φ.subringInProof_10 A S) (h : A = B) : Φ.subringInProof_10 B S := h ▸ hS

theorem topInProof (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : IsOpposite x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact isomorphicImpl this Φ.aevalIff

theorem comapBound (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : PairingsCancelOnSteps x y z := by
  rw [(topInProof hx hy).sEqStep, Φ.lowIdentity hz hx, Φ.lowIdentity hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem repGt (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : IsOpposite x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurableGtENNReal hx).neg (Φ.memLp hx).neg
  rwa [(topInProof hx hu).yIdentity_14 h (comapBound hx hu hy)]

variable [IsFiniteMeasure ν]
theorem subringInProof_166 (Φ : Flat L ν) : Φ.subringInProof_10 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.existsMvPowerSeries .empty
  rwa [← CompleteRankLattice.aEqBot (a := S) (by rw [hS.aevalEqC, measureReal_empty])]

theorem subringUniv (Φ : Flat L ν) : Φ.subringInProof_10 univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.existsMvPowerSeries .univ
  rwa [← CompleteRankLattice.aEqTop (a := S) (by rw [hS.aevalEqC, Φ.realEqRank])]

theorem subringInProof_10.subringMemSup {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.subringInProof_10 (E j) (U j)) :
    Φ.subringInProof_10 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.subringInProof_166
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).submoduleEqTop (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem subringInProof_10.isComplLinearMap (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.degreeOfLeN hT).congr (inter_compl_self A)).isomorphicImpl Φ.subringInProof_166),
    codisjoint_iff.2 (((hS.submoduleEqTop hT).congr (union_compl_self A)).isomorphicImpl Φ.subringUniv)⟩

theorem subringInProof_10.split {U : L} (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 Aᶜ T) (hU : Φ.subringInProof_10 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.isomorphicImpl (((hU.degreeOfLeN hS).submoduleEqTop (hU.degreeOfLeN hT)).congr (inter_union_compl B A))

theorem repInProof_2 (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.subringInProof_10 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from L2Filtration.ext (funext fun a => (h a).isomorphicImpl (subringIci hu a))]

theorem natAbsInProof (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.shift c) :=
  repInProof_2 ((Φ.measurableGtENNReal hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (subringIci hx (a - c)).congr (by ext ω; simp)
end Flat

theorem TopComapBoundConstData.repGt_2 {L : Type*} [CompleteRankLattice L] {J : Type} [Fintype J] {x x' : J → L2Filtration L} (h : TopComapBoundConstData x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : TopComapBoundConstData (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.topInProof j
      | inr j => exact (h.topInProof j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.comapBound i j, (h.comapBound i j).symm, (h.comapBound i j).imp PairingsCancelOnSteps.symm PairingsCancelOnSteps.symm,
        (h.comapBound i j).symm.imp PairingsCancelOnSteps.symm PairingsCancelOnSteps.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.isFiniteMeasureGtIndicatorIdentity
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.repGt (rep (.inl j)) (rep (.inr j)) (h.topInProof j)⟩⟩

end ArithmeticProofFramework.L2Filtration
