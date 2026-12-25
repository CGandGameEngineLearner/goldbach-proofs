module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} 

section IsUniformLocal
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : MixedSampleSpace → Γ} {E' schemeIdealSheafData_4 : MixedSampleSpace → Δ}
theorem IsUniformLocal.conj (h₀ : IsUniformLocal E₀) (h : IsUniformLocal E) : ∃ g : mixedRenamingGroup, ResidueGeometry.moveVar g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem IsUniformLocal.residualByPowEqDecayLog (h₀ : IsUniformLocal (pairVariables E₀ schemeIdealSheafData_4)) (h : IsUniformLocal (pairVariables E E')) :
    ∃ g : mixedRenamingGroup, ResidueGeometry.moveVar g E₀ = E ∧ ResidueGeometry.moveVar g schemeIdealSheafData_4 = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem IsUniformLocal.computableGt (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E := (indepIff.1 h).1
theorem IsUniformLocal.snd (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E' := (indepIff.1 h).2.1
theorem IsUniformLocal.pEqZero (h : IsUniformLocal (pairVariables E E')) : Indep E E' := (indepIff.1 h).2.2
theorem IsUniformLocal.swap (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal (pairVariables E' E) := h.comp (uniqueApplySymmApply (Equiv.prodComm Γ Δ))
theorem IsUniformLocal.mvPolynomialDvdAeval (h : IsUniformLocal (pairVariables E E')) (e : Δ → Γ ≃ Γ) : IsUniformLocal (pairVariables (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (uniqueApplySymmApply (Equiv.prodCongrLeft e))
theorem IsUniformLocal.addGt [AddCommGroup Γ] (h : IsUniformLocal (pairVariables E E')) (κ : Δ → Γ) :
    IsUniformLocal (pairVariables (fun ω => E ω + κ (E' ω)) E') := h.mvPolynomialDvdAeval fun c => Equiv.addRight (κ c)
theorem IsUniformLocal.finTwoArrowEquivFinCasesGt {E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal fun ω α => ![E, E'] α ω := by
  convert h.comp (uniqueApplySymmApply (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem IsUniformLocal.existsIndRangeIdentity (h : IsUniformLocal E) : ∃ B : FamElimInrDepNilData, B.Is E := by
  obtain ⟨Z, -, ind⟩ := isRatLeSqrt Unit h.1
  exact (h.rangeIdentity ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : GaussianGeometry K} {x y : (MixedSampleSpace → Γ) → W.M.F}
theorem Eqv.lowIdentity (hx : Eqv x) (hy : Eqv y) (h₀ : IsUniformLocal E₀) (h : IsUniformLocal E) : conePairing (x E) (y E) = conePairing (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, matrixIdentity_11]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [isometrySmulLipschitzWithEq, hx g E hE, hy g E hE]
theorem Le.smulLeS [AddCommGroup Γ] (hx : Le x x) {ϱ realInProof_38 : ℝ≥0} (hLamBound_3 : ϱ ≤ realInProof_38) :
    Le (fun E => ϱ • x E) fun E => realInProof_38 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hLamBound_3
  rw [← addIdentity_28, ← addIdentity_28, hx.smul ϱ E E' hE]
end IsUniformLocal

open IsDenseAtTopTheory
namespace ConjMetricSpaceTheory
theorem zModIdentity_8 (x : ZMod (p ^ (j + 1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [digitAt, ZMod.natCast_val]
theorem zModNeZero_2 (i : ℕ) : reduceModP (basisVec i : VectorModPow p j) ≠ 0 := by simp [zModEqFinsupp]
theorem submoduleZModFinrankIdentity_7 (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (evenForm (column g i)) := submoduleZMod_15 (zModNeZero g i)
theorem submoduleZModSubmoduleSubfield (i : ℕ) : IsUniformLocal (evenForm (basisVec i : VectorModPow p j)) := submoduleZMod_15 (zModNeZero_2 i)
theorem submoduleZModFinrankIdentity_4 (g : stableGLModPow p j) : IsUniformLocal (pairVariables (evenForm (column g 0)) (evenForm (column g 1))) :=
  (submoduleZModGt g Fin.valEmbedding).comp (uniqueApplySymmApply (finTwoArrowEquiv _))
theorem finrankIdentityIdentity_5 {a b : VectorModPow p j} (h : LinearIndependent (ZMod p) ![reduceModP a, reduceModP b]) :
    ∃ g : stableGLModPow p j, column g 0 = a ∧ column g 1 = b := by
  have e : (fun i => reduceModP (![a, b] i)) = ![reduceModP a, reduceModP b] := by
    funext i
    fin_cases i <;> rfl
  exact (derivationIdentity ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end ConjMetricSpaceTheory
open ConjMetricSpaceTheory
theorem Eqv.matrixZModEqSubmoduleZMod {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (g : stableGLModPow p j) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    stableGLToRenaming _ evenEmbedding g • x (evenForm a) = x (evenForm (g.1 a)) := by
  rw [hx _ _ (submoduleZMod_15 ha), matrixZModIdentity_2 _ powBoundInProof_21]
theorem Eqv.submoduleZModFinrankIdentity_8 [W.IsDense] {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (g : stableGLModPow p j) {i i' : ℕ} (h : i ≠ i') :
    (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W (x (evenForm (column g i'))) := by
  rw [FamElimInrDepNilData.subalgebraMvPolynomial, ← hx.matrixZModEqSubmoduleZMod g (zModNeZero_2 i'), matrixZModSubgroupZMod, inv_smul_smul]
  refine ((hx.aevalEqU (submoduleZModSubmoduleSubfield i')).renamingZIdentity (I := {coordIndex (p ^ (j + 1)) (evenEmbedding i')}) ?_).existsMvPolynomialAeval ?_
  · rw [evenForm, finsuppEqCoord]
    intro ω ω' e
    rw [coordVar, coordVar, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (evenEmbedding.injective (congrArg Prod.snd e))

namespace ConjMetricSpaceTheory
theorem spanIdentity_34 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    boxSum s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, boxSum]
    rcases perm with e | e <;> simp [e, boxMidIdentityEq (u a)]
  · rw [show s = {a} by grind, spanIdentity_8, hu b hb, boxEqTop]
  · rw [show s = {b} by grind, spanIdentity_8, hu a ha, xIdentity]
  · rw [show s = ∅ by grind, spanEqZero, hu a ha, hu b hb, boxEqTop]
theorem subMembershipIdentity_7 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (n n' : X) (c : ℝ≥0) : subMembership n n' c = c • n := by
  simp [subMembership, Real.toNNReal_of_nonpos]
theorem finsuppEqSubmoduleZMod (g : stableGLModPow p j) (a b : ℝ≥0) : AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • entropyFiltration W (evenForm (column g 0)) ⊞₂ b • entropyFiltration W (evenForm (column g 1)) := by
  rw [AddSubmonoidIsFormCondition, spanIdentity_34 zero_ne_one, (submoduleZModFinrankIdentity_2 g 0).top, (submoduleZModFinrankIdentity_2 g 1).top]
  · simp [subMembershipIdentity_7]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (subMembershipIdentity_7 _ _ 0).trans (RadialMetricAction.valueEqZero_3 _)
theorem heightLeConstantSizeC (g : stableGLModPow p j) (a : ℝ≥0) : AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single 0 (a : ℝ)) = a • entropyFiltration W (evenForm (column g 0)) := by
  simpa using finsuppEqSubmoduleZMod (W := W) g a 0
theorem finsuppIdentity_8 (g : stableGLModPow p j) (i : ℕ) : AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single i (-1)) = (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W := by
  rw [AddSubmonoidIsFormCondition, Finsupp.support_single _ (by norm_num), spanIdentity_8]
  simp [subMembership, Real.toNNReal_of_nonpos]
end ConjMetricSpaceTheory
theorem AtTopMatrixCondition.zModIff {G : PrimePowerFiltrationRule W j} {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) : u ∈ subInProof_15 G g :=
  subset_closure ⟨β, hu⟩

end ArithmeticProofFramework.ResidueGeometry
