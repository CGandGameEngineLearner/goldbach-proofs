module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem invFunEqU (v : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding p).injective v

private theorem subfieldInvFunMem_2 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (onePointEmbedding (K := PrimeFieldClosure p) p), P (Function.invFun (onePointEmbedding p) v) := fun v hvImpl => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [invFunEqU]
  exact h w hw

theorem memMapInvFunEq (h : ∀ v ∈ C, z v = z' v) : fibZMod p C z s = fibZMod p C z' s :=
  rangeConditionOnePointEq p _ _ _ _ (subfieldInvFunMem_2 h)

theorem sumBound_10 (u : M.F) : ∑ v ∈ C, conePairing u (z v) ≤ conePairing u (fibZMod p C z s) := by
  have := matrixBound_6 p (C.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) u
  simp only [Finset.sum_map, invFunEqU, matrixIdentity _ u] at this
  exact this

open Classical in
theorem cardIdentity_13 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) :
    RadialMetricAction.IdealIndRenameBindData n n' (fibZMod p C z s) ∧
      ∀ a ∈ C, fibZMod p C (fun v => if v = a then z v ⊞₂ n else z v) s = fibZMod p C z s ⊞₂ n := by
  have comapBound := subfieldInvFunMem_2 fun v hvImpl => (L2Filtration.IsOpposite.sEqStep hn _).2 (hk v hvImpl)
  refine ⟨(L2Filtration.IsOpposite.sEqStep hn _).1 (onePointLab p _ _ _ hn comapBound), fun a ha => ?_⟩
  have := sumIdentity_6 p _ _ (onePointEmbedding p s) hn comapBound fun v => if Function.invFun (onePointEmbedding p) v = a then 1 else 0
  simp only [Finset.sum_map, invFunEqU, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (rangeConditionOnePointEq p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem cardIdentity_18 {P : Set M.F} (hP : SmulBoxSpanDisjointUnionRightData P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, CharZeroCondition_2 P (x v) (φ v)) {y : M.F}
    (hy : CharZeroCondition_2 P y fun u => ∑ v ∈ C, φ v u) : fibZMod p C (fun v => z v ⊞₂ x v) s = fibZMod p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, CharZeroCondition_2 P y (fun u => ∑ v ∈ D, φ v u) ∧
      fibZMod p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = fibZMod p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, CharZeroCondition_2.aevalIff hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', topInProof, par⟩ := (hx a).lamEqFinrankIdentity
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v hvImpl => by
        split_ifs
        exacts [hP.box _ (hz v hvImpl) _ (hx v).mem, hz v hvImpl]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof (cardIdentity_13 topInProof fun v hvImpl => par _ (hz v hvImpl)).1 (par y hy.mem), ← e,
        ← (cardIdentity_13 topInProof fun v hvImpl => par _ (mem v hvImpl)).2 a (hD (Finset.mem_insert_self a D))]
      refine memMapInvFunEq fun v _ => ?_
      by_cases hvImpl : v = a
      · simp [hvImpl, ha]
      · simp [hvImpl]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.isomorphicImpl hy' fun _ _ => rfl, ← e]
  exact memMapInvFunEq fun v hvImpl => (ite_eq_left hvImpl).symm

end ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
