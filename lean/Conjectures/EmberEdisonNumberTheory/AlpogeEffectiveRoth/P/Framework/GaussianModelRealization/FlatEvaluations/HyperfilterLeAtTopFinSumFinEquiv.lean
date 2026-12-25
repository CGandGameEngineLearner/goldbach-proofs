module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.TendstoBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.StatementEqProofType
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.HrWithLp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open CastSuccLtLastIntegrableOnConstTheory

variable {F : Flat} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixCondition_4 F r)
include h

theorem TagMatrixCondition_4.differentialEqAevalAeval (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex) (hx : ∀ j, (x j).IsNonnegativeFiltration)
    (hc : PartitionPath.OnCommonChain I (x false) (x true)) :
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (x j)) (fun j => aevalIffEvalIff (x j)) fun j j' => PartitionPath.entropyProfilePairing I (x j) (x j') := by
  have hon : ∀ o, TagCondition I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : MatrixElimInrMonoAntitoneData I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.PrimesPminLogPminData (x o) (ξ o) := by
    obtain ⟨c, ξ, finiteIndexInProof, h₀, h₁⟩ := existsMatrixRange (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ finiteIndexInProof, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := tendstoGtLog_7 c
  refine hrWithLp F n c.e c.valuePos hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).valuationBound_16 (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨aevalIffEvalIff (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨aevalIffEvalIff (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).aevalIffEvalIff _) fun i => (hon _).aevalIffEvalIff _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have statement_eq_proof_type : ∀ o (y : ℝ≥0), ReadCondition (cMFieldProperties_2 I j (aevalIffEvalIff (x o) y)) ((hend (n j) j ((y : ℝ) • ξ o)).comapSubmodule R.e) :=
    fun o y => R.statement_eq_proof_type ((hξ o).aevalIffEvalIff y.2) ((hon o).aevalIffEvalIff y).1.1
  exact (adjoinIdentityIdentity_4 F one_pos (fun k => (statement_eq_proof_type _ _).up _) (fun i => (statement_eq_proof_type _ _).up _) m).trans
    (comapSubmoduleIdentity_15 F R.e 1 1 (fun k => (hend (n j) j _).up _) (fun i => (hend (n j) j _).up _) m)

theorem TagMatrixCondition_4.add (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : TagCondition I x) (hx' : TagCondition I' x') (hd : Disjoint I I') :
    EuclideanSpaceInnerCondition r (fun j => aevalIffEvalIff (![x, x', x.add x'] j)) (fun j => aevalIffEvalIff (![x, x', x.add x'] j))
      !![PartitionPath.entropyProfilePairing I x x, 0, PartitionPath.entropyProfilePairing I x x;
        0, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I' x' x';
        PartitionPath.entropyProfilePairing I x x, PartitionPath.entropyProfilePairing I' x' x', PartitionPath.entropyProfilePairing I x x + PartitionPath.entropyProfilePairing I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := existsMatrixRange hx hx hx.valueNonnegMatrix
  obtain ⟨c', finiteIndexInProof, -, hAevalIffEval, -⟩ := existsMatrixRange hx' hx' hx'.valueNonnegMatrix
  obtain ⟨n, hR, hn⟩ := tendstoGtLog_7 c
  obtain ⟨n', hR', hn'⟩ := tendstoGtLog_7 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → PartitionPath BinaryIndex × PartitionPath BinaryIndex := fun o y => (aevalIffEvalIff x (y * α o), aevalIffEvalIff x' (y * α' o))
  have hz : ∀ o y, TagCondition I (z o y).1 ∧ TagCondition I' (z o y).2 := fun o y => ⟨hx.aevalIffEvalIff _, hx'.aevalIffEvalIff _⟩
  have haddImpl : ∀ o y, (z o y).1.add (z o y).2 = aevalIffEvalIff (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : PartitionPath BinaryIndex, aevalIffEvalIff w 0 = PartitionPath.zero := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, aevalIffEqX, unfoldEvalIffEq]
  refine hrWithLp F (fun j => linearIndependentIdentity (n j) (n' j)) (linearIndependentIdentity c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => linearIndependentIdentity (α o • ξ) (α' o • finiteIndexInProof)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [finSumFinEquivEqElim]
    exacts [c.valuePos p, c'.valuePos p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [finSumFinEquivEqElim]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [finSumFinEquivEqElim]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (hAevalIffEval.nonneg p)]
  · rw [sumEqFinSumFinEquiv, hξ.valuationBound_16 hξ hx hx, hAevalIffEval.valuationBound_16 hAevalIffEval hx' hx']
    simp only [finSumFinEquivEqElim, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨aevalIffEvalIff (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aevalIffEvalIff (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => haddImpl _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => haddImpl _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendstoInProof_4 (by simpa only [haddImpl] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (atTopInProof_2 F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have statement_eq_proof_type : ∀ o (y : ℝ≥0), ∃ e, ReadCondition ((cMFieldProperties_2 I j (z o y).1).mul (cMFieldProperties_2 I' j (z o y).2)) e ∧
      ReadCondition e ((hend (linearIndependentIdentity (n j) (n' j)) j ((y : ℝ) • linearIndependentIdentity (α o • ξ) (α' o • finiteIndexInProof))).comapSubmodule
        ((R.e.prodCongr R'.e).trans (equivSumPiEquivProdPi (n j) (n' j)))) := fun o y => by
    rw [finSumFinEquivSurjectiveEq, smul_smul, smul_smul]
    exact R.existsComapSubmoduleProdCongr R' (hξ.aevalIffEvalIff (mul_nonneg y.2 (hα o).1)) (hAevalIffEval.aevalIffEvalIff (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using statement_eq_proof_type
  exact ((adjoinIdentityIdentity_4 F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (adjoinIdentityIdentity_4 F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (comapSubmoduleIdentity_15 F _ 1 1 (fun k => (hend _ j _).up _) (fun i => (hend _ j _).up _) m)

end ArithmeticProofFramework.FlatRealization
