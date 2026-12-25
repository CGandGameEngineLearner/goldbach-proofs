module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.LiftingModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.RangeRenamingOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace LiftingModel
variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
open IsDenseAtTopTheory

omit [W.IsDense] in
theorem matrixIdentityEq_2 (u : W.M.F) : radius (O.embed u) = radius u := (L2Filtration.matrixIdentity_18 _ _ _ u u).2
omit [W.IsDense] in
theorem matrixBound_8 (u u' : W.M.F) : conePairing u u' ≤ conePairing (O.embed u) (O.embed u') := (L2Filtration.matrixIdentity_18 _ _ _ u u').1

include h hG
theorem matrixNonneg_6 {d : FpSpace p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) u ≤ conePairing (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ conePairing (O.embed u) (O.Z.F 1 d) := by
  rw [O.F_one_eq_low d hd, matrixIdentity]
  exact O.T.rLeMatrix (rangeRenamingOnePoint_2 h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem powEqLog_2 {d : FpSpace p} (hd : d ≠ 0) : radius (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.F_one_eq_low d hd, O.T.powEqFinrank_2 (rangeRenamingOnePoint_2 h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [submoduleBound_6 d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, integrableOnEqIoi, onePointEqLog h hG hd hn, ← matrixEqPow, matrixEqMul_4 h hG, matrixIdentity, rangeRenamingEqMul h hG hn]
  congr 1
  ring

theorem realEqLog : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : FpSpace p) ≠ 0 := by simp
  have := O.Z.matrixEqIntegral (γ := 1) (γ' := 1) (IsBoundedWeight.const 1) (IsBoundedWeight.const 1) hd
  rw [matrixEqPow, O.powEqLog_2 h hG hd] at this
  simp [this]

theorem succCondition_2 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : O.Z.SuccCondition (O.G' a) := by
  refine O.Z.succCondition_4 (fun d hd => O.matrixNonneg_6 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submoduleBound_6 d, supportSubsetRange_2 a, matrixEqMul_8 h hG ha] with n hn ha' e
    rw [e, matrixEqMul_3 h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((AtTopSubgroupZModCondition.finsuppEqZero_2 hφ).and (supportSubsetRange_2 a)).exists
    have one : stableGL.ActsBelow (1 : stableGLModPow p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨topInProof, -, -, -, comapBound⟩ := supportSubsetRange h hG one
    have e := (topInProof.sEqStep _).1 (comapBound a ha ha')
    have e₁ : conePairing (G.up (j + 1) (evenForm a)) (Vf G n) = j * windowMass η := by rw [matrixIdentity, Vf, matrixEqMul_3 h hG le_rfl ha ha']
    have e₂ : conePairing (G.up (j + 1) (evenForm a)) (subspaceFiltration G (LinearMap.ker φ ⊓ coordSubspace p n) n) = j * windowMass η := by
      rw [matrixIdentity, matrixEqMul_3 h hG inf_le_right ha ha']
    rw [O.H_one_eq_embed φ hφ, finsuppSingleIdentity h hG hφ hn]
    refine le_trans (le_trans ?_ (matrixBound _ _ _)) (O.matrixBound_8 _ _)
    linarith

theorem succCondition_5 {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) : O.Z.SuccCondition (O.embed y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have disjointSpan : ∀ s : Finset ℕ, Disjoint (s.image fun i => coordIndex (p ^ (j + 1)) (evenEmbedding i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ BsImpl ≤ coordSubspace p n, conePairing (subspaceFiltration G BsImpl n) y = 0 := fun n BsImpl hB =>
    matrixEqZero_6 (disjointSpan _) (matrixNonneg_2 h hG hB).1 ((matrixNonneg_2 h hG hB).2.1.renamingZIdentity (dependsOnSubmoduleSize _)) hI
  refine O.Z.succCondition_4 (fun d hd => O.matrixNonneg_6 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submoduleBound_6 d] with n hn
    rw [← onePointEqRangeRenaming h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (AtTopSubgroupZModCondition.finsuppEqZero_2 hφ).exists
    have on := (matrixConditionEqImage h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.H_one_eq_embed φ hφ, matrixIdentity]
    exact (matrixEqZero_6 (disjointSpan _) (matrixConditionEqImage h hG hφ).1 on hI).ge.trans (O.matrixBound_8 _ _)

theorem finrankIdentityLowRange_2 (g : stableGLModPow p j) (i : ℕ) : L2Filtration.IsOpposite (O.G' (column g i)) (O.lowRange g i) := by
  have hG' := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  have hRangeRenamingIdentity : UnifSqIntegrableDiff (coordBoxSum G) (coordBoxSum G) := (ofForallAtTopGt (coordBoxSum G) 0).congr (Eventually.of_forall fun _ => xIdentity _)
  have e : ∀ᶠ n in atTop, coordBoxSum G n = columnBoxSum G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (evenForm (column g i)) :=
    (rangeRenamingEqSubmoduleZMod h hG g i).mono fun _ hn => hn.trans (boxMidIdentityEq _ _)
  rw [L2Filtration.IsOpposite, boxMidIdentityEq, lowRange, O.T.lowIdentity_5 (rangeRenamingGtRange h hG g i) (hRangeRenamingIdentity.congr e), ← O.T.lowIdentity_2 hRangeRenamingIdentity e,
    O.T.lowEqZero]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (smulBoxIdentityGe (columnBoxSum G g ((Finset.range n).erase i)) (G.up (j + 1) (evenForm (column g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem rLeMatrix_2 (g : stableGLModPow p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ conePairing (columnBoxSum G g ((Finset.range n).erase i)) u - conePairing (coordBoxSum G n) u) :
    r ≤ conePairing (O.embed u) (O.lowRange g i) := by
  rw [matrixIdentity]
  exact O.T.rLeMatrix (rangeRenamingGtRange h hG g i) u hu

theorem finrankIdentityEqZero (g : stableGLModPow p j) (i : ℕ) : L2Filtration.IsOpposite (O.G' (column g i)) (O.lowRange g i) ∧
    ∀ u, (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W u → L2Filtration.PairingsCancelOnSteps (O.G' (column g i)) (O.lowRange g i) (O.embed u) ∧ conePairing (O.G' (column g i)) (O.embed u) = 0 := by
  have topInProof := O.finrankIdentityLowRange_2 h hG g i
  refine ⟨topInProof, fun u hu => ?_⟩
  have hG' := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  have h₁ : 0 ≤ conePairing (O.G' (column g i)) (O.embed u) := (matrixEqZero_8 hG'.1 (subringInProof_62 hG'.2) hu).ge.trans (O.matrixBound_8 _ _)
  have h₂ := O.rLeMatrix_2 h hG g i ((matrixIdentity_132 h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := topInProof.matrixNonpos (O.embed u)
  rw [topInProof.sEqStep, matrixIdentity (O.G' _)] at *
  constructor <;> linarith

theorem xLeExp {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : O.embed (lowDigitExtension G (evenForm a)) = O.G' a ⊞₂ O.Z.F 1 (reduceModP a) := by
  have e : ∀ᶠ n in atTop, lowDigitExtension G (evenForm a) ⊞₂ coordBoxSum G n =
      subspaceFiltration G (Submodule.span (ZMod p) {reduceModP a}) n ⊞₂ G.up (j + 1) (evenForm a) :=
    (supportSubsetRange_2 a).mono fun _ => submoduleZModEqOnePoint h hG ha
  rw [boxMidIdentityEq, O.F_one_eq_low _ ha, O.T.lowIdentity_5 (rangeRenamingOnePoint_2 h hG _) ((ofForallAtTopGt _ _).congr e), ← O.T.lowIdentity_2 (ofForallAtTopGt _ _) e,
    ← O.T.embed_eq_low]
  filter_upwards [e, matrixEqMul_7 h hG ha, matrixEqMul_8 h hG ha, submoduleBound_6 (reduceModP a)] with n hn hf hG' hB
  rw [← hn, hG', rangeRenamingEqMul h hG hB, (smulBoxIdentityGe (lowDigitExtension G (evenForm a)) (coordBoxSum G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, matrixEqMul_4 h hG, add_comm]
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
