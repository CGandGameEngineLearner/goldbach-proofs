module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory

section Lattice
variable {L : Type*} [CompleteRankLattice L]

theorem matrixNonposMatrixIdentity_2 {n n' z z' : L2Filtration L} (hn : L2Filtration.IsOpposite n n') (hz : L2Filtration.IsOpposite z z') (k : L2Filtration.PairingsCancelOnSteps n n' z)
    (k' : L2Filtration.PairingsCancelOnSteps n n' z') : L2Filtration.PairingsCancelOnSteps z z' n ∧ L2Filtration.PairingsCancelOnSteps z z' n' := by
  have h₁ := (hn.sEqStep z).1 k
  have h₂ := (hn.sEqStep z').1 k'
  have h₃ := hz.matrixNonpos n
  have h₄ := hz.matrixNonpos n'
  rw [hz.sEqStep, hz.sEqStep]
  rw [matrixIdentity z n, matrixIdentity z n'] at h₁
  rw [matrixIdentity z' n, matrixIdentity z' n'] at h₂
  constructor <;> linarith

theorem addBound_375 {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  rw [h]
  linarith [RealValuedLattice.val_sup_add_val_inf A B, CompleteRankLattice.padicValRatNonneg (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

variable [Infinite K]

theorem submonoidEndBound_22 (x : submonoidEnd_2 Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ submonoidEnd_2.coeffEqSupport Λ S) ≤ val (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) + val (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) :=
  le_of_tendsto_of_tendsto' (submonoidEnd_2.tendstoGt_2 x (submonoidEnd_2.coeffEqSupport Λ S))
    ((submonoidEnd_2.tendstoGt_2 x (submonoidEnd_2.coeffEqSupport Λ A)).add (submonoidEnd_2.tendstoGt_2 x (submonoidEnd_2.coeffEqSupport Λ B))) h

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c : TopIntSmulSubData M} {F F' : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

theorem submonoidEndIdentity_19 (x : submonoidEnd_2 Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (powEqMul : L2Filtration.PairingsCancelAt c.z c.z' A) (powEqMul_2 : L2Filtration.PairingsCancelAt c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ submonoidEnd_2.coeffEqSupport Λ S) = F (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) ⊔ F (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) :=
  CompleteRankLattice.supLeIndEq F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (submonoidEndBound_22 x fun t => addBound_375 (h t))
    (hAB.mono (hF.aBound_4 powEqMul inf_le_right) (hF.aBound_4 powEqMul_2 inf_le_right))

theorem topHz {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hz : L2Filtration.PairingsCancelOnSteps n n' c.z) (hz' : L2Filtration.PairingsCancelOnSteps n n' c.z')
    {x : submonoidEnd_2 Λ M} (hx : ∀ t, L2Filtration.PairingsCancelAt n n' (x.1 t)) : L2Filtration.PairingsCancelAt n n' (F x) := by
  obtain ⟨k, k'⟩ := matrixNonposMatrixIdentity_2 hn c.topInProof hz hz'
  refine (hn.sEqStep_2 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.submonoidEndIdentity_19 x le_top le_top (hn.isComplLinearMap ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.sEqStep_2 _).1 (hx t) a ha
  rw [submonoidEnd_2.subEqTop_4, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.aBound_4 (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.aBound_4 (k' (-a)) inf_le_right)))

end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
