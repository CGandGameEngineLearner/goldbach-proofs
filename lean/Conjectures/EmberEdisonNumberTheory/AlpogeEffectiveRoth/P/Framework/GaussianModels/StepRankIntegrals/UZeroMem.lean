module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.AevalIffMonotone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SMembership

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
  {hQ : PlusAevalIffScaleMoveAddData Q} {h : GaussianFunctionalAxioms Q J Δ} {hf : BGtIsAdmissibleSubData Q J f} (W : (hf.aevalIffMonotone hQ h).Real)

namespace BGtIsAdmissibleSubData
theorem memIdentity (l : MemFromBlocksData Q) : W.U l = W.C.scale (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.hEqInProof_6]
  exact congrArg W.U (by simp [BGtIsAdmissibleSubData.aevalIffMonotone, MemFromBlocksData.mvPolynomialPolynomial_2])

theorem submoduleSystemIdentity_36 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q)
    (hvImpl : (MemFromBlocksData.linearIndependentEqInl v l).IsAdmissible Q) : SubmoduleSystem.Sub.isUnitGtElim v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => W.U (l i)) = f (MemFromBlocksData.linearIndependentEqInl v l) := by
  have e : ∀ φ, W.C.toLatticeSystem.logIndex (W.C.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v fun i => W.U (l i))) = f ((MemFromBlocksData.linearIndependentEqInl v l).subInProof φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (MemFromBlocksData.cardIdentity_35 φ v l))
  have hL := ClosedSubmoduleSystem.sMembership_8 (ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => W.mem (l i))
    fun φ => (hf.bGt.isAdmissibleReflLe hQ.zero hvImpl φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((ClosedSubmoduleSystem.tendstoGtIntegralIdentity hL).congr e) (hf.tendstoGtAtTop_30 hQ h hvImpl)⟩

theorem isAdmissibleMemMem (l : MemFromBlocksData Q) : W.U l ∈ W.C.L Unit := by
  have := (submoduleSystemIdentity_36 W 1 (fun _ : Unit => l) (FilteredColumnSystem.isAdmissibleInProof (fun _ => l.mem) _)).1
  rwa [SubmoduleSystem.Sub.matrixEqU] at this

open Classical in
def subInProof_153 (x : PartitionPath N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem diteEqLeftEq_3 {x : PartitionPath N} (hx : Q x) : subInProof_153 W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem aevalIffIdentity_14 : subInProof_153 W PartitionPath.zero = W.C.o := (diteEqLeftEq_3 W hQ.zero).trans W.unitInProof

theorem generalPositionGt_2 : W.C.toLatticeSystem.GeneralPositionImpl fun p : {x // Q x} × ℝ => W.C.scale p.2 (subInProof_153 W p.1.1) := by
  refine ⟨fun p => ClosedSubmoduleSystem.hSTendstoMem _ (diteEqLeftEq_3 W p.1.2 ▸ isAdmissibleMemMem W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', heImpl⟩ := GenDirectSumSubmodulesMatrixSubCases.polynomialEqAlgebraMap (V := fun p : {x // Q x} × ℝ => W.C.scale p.2 (subInProof_153 W p.1.1))
    (U := fun p : MemFromBlocksData Q × ℝ => W.C.subInProof p.2 (W.U p.1)) (fun p => by
      have := GenDirectSumSubmodulesMatrixSubCases.lIdentity_3 (fun p : {x // Q x} × ℝ => W.C.scale p.2 (subInProof_153 W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [aevalIffIdentity_14, diteEqLeftEq_3 W p.1.mem, ← memIdentity, ← SubmoduleSystem.Sub.nIdentity W.C.o] at this) e
  exact ⟨e', heImpl ▸ he⟩

def uZeroMem : ClosedSubUZeroData Q f where
  T := W.C
  U := subInProof_153 W
  U_zero := aevalIffIdentity_14 W
  mem _ hx := diteEqLeftEq_3 W hx ▸ W.mem _
  gen := generalPositionGt_2 W
  value s hs := by
    have := (submoduleSystemIdentity_36 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [memIdentity W ⟨_, _, s.β _⟩, ← diteEqLeftEq_3] at this
    exact this
end BGtIsAdmissibleSubData

end ArithmeticProofFramework
