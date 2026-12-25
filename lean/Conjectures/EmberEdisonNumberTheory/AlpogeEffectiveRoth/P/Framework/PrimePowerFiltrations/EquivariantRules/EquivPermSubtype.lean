module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ExpectNbijSqrtInv

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {q q' : ℕ}

theorem dependsOnCoord (q l : ℕ) : DependsOn (coordVar q l) (({coordIndex q l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun ω ω' h => by simp only [coordVar, h (coordIndex q l) (by simp)]

def sizeZMod [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (CoordinateAlphabet.size (coordIndex q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (zMod_35 q)
theorem coordEqAlgebraMap [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : MixedSampleSpace) : coordVar q l ω = sizeZMod h l (ω (coordIndex q l)) := rfl

theorem coordInProof_2 [NeZero q] (h : 2 ≤ q) (l : ℕ) : IsUniformLocal (coordVar q l) :=
  (coordGt h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniqueApplySymmApply (Equiv.funUnique Unit _))

theorem indepCoord {l l' : ℕ} (ne : coordIndex q l ≠ coordIndex q' l') : Indep (coordVar q l) (coordVar q' l') :=
  indepInProof (dependsOnCoord q l) (dependsOnCoord q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (naturalInProof_3 : ℕ) (q' naturalInProof_2 : ℕ)

def submoduleInProof_228 (v : ℤ) (ω : MixedSampleSpace) : MixedSampleSpace :=
  Function.update ω (coordIndex q naturalInProof_3) ((sizeZMod h naturalInProof_3).symm (coordVar q naturalInProof_3 ω - (v * (coordVar q' naturalInProof_2 ω).val : ℤ)))

theorem coordIdentity_20 (v : ℤ) (ω : MixedSampleSpace) :
    coordVar q naturalInProof_3 (submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω) = coordVar q naturalInProof_3 ω - (v * (coordVar q' naturalInProof_2 ω).val : ℤ) := by
  rw [coordEqAlgebraMap h, submoduleInProof_228, Function.update_self, Equiv.apply_symm_apply]
theorem submoduleIdentity_165 (v : ℤ) (ω : MixedSampleSpace) {n : MixedAlphabetIndex} (hn : n ≠ coordIndex q naturalInProof_3) : submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem submoduleIdentity_75 (ω : MixedSampleSpace) : submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 0 ω = ω := by
  simp [submoduleInProof_228, coordEqAlgebraMap h]

variable {naturalInProof_3 q' naturalInProof_2} (ne : coordIndex q naturalInProof_3 ≠ coordIndex q' naturalInProof_2)
include ne
theorem coordIdentity_18 (v : ℤ) (ω : MixedSampleSpace) : coordVar q' naturalInProof_2 (submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω) = coordVar q' naturalInProof_2 ω := by
  rw [coordVar, submoduleIdentity_165 _ _ _ _ _ _ ne.symm, coordVar]
theorem submoduleIdentity_69 (v v' : ℤ) (ω : MixedSampleSpace) :
    submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v (submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v' ω) = submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 (v + v') ω := by
  rw [submoduleInProof_228, coordIdentity_20, coordIdentity_18 h ne, submoduleInProof_228, Function.update_idem, submoduleInProof_228]
  congr 2
  push_cast
  ring

def equivPerm_34 (v : ℤ) : Equiv.Perm MixedSampleSpace where
  toFun := submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v
  invFun := submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 (-v)
  left_inv ω := by rw [submoduleIdentity_69 h ne, neg_add_cancel, submoduleIdentity_75]
  right_inv ω := by rw [submoduleIdentity_69 h ne, add_neg_cancel, submoduleIdentity_75]

theorem renamingEquivPerm_2 (v : ℤ) : Renaming (equivPerm_34 h ne v) {coordIndex q naturalInProof_3, coordIndex q' naturalInProof_2} := by
  refine ⟨fun ω => funext fun n => submoduleIdentity_165 _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have eXImpl : ω (coordIndex q naturalInProof_3) = ω' (coordIndex q naturalInProof_3) := congrFun e ⟨coordIndex q naturalInProof_3, by simp⟩
  have mvPolynomialInProof_12 : ω (coordIndex q' naturalInProof_2) = ω' (coordIndex q' naturalInProof_2) := congrFun e ⟨coordIndex q' naturalInProof_2, by simp⟩
  change submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω n = submoduleInProof_228 h naturalInProof_3 q' naturalInProof_2 v ω' n
  by_cases hn : n.1 = coordIndex q naturalInProof_3
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [submoduleInProof_228, Function.update_self, coordVar, eXImpl, mvPolynomialInProof_12]
  · rw [submoduleIdentity_165 _ _ _ _ _ _ hn, submoduleIdentity_165 _ _ _ _ _ _ hn]
    exact congrFun e n

def equivPermSubtype (v : ℤ) : mixedRenamingGroup := ⟨equivPerm_34 h ne v, _, renamingEquivPerm_2 h ne v⟩
theorem addEqMul_21 (v v' : ℤ) : equivPermSubtype h ne (v + v') = equivPermSubtype h ne v * equivPermSubtype h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (submoduleIdentity_69 h ne v v' ω).symm)
theorem coordIdentity_8 (v : ℤ) :
    moveVar (equivPermSubtype h ne v) (coordVar q naturalInProof_3) = fun ω => coordVar q naturalInProof_3 ω + (v * (coordVar q' naturalInProof_2 ω).val : ℤ) :=
  funext fun ω => (coordIdentity_20 h naturalInProof_3 q' naturalInProof_2 (-v) ω).trans (by push_cast; ring)
theorem coordIdentity_4 (v : ℤ) : moveVar (equivPermSubtype h ne v) (coordVar q' naturalInProof_2) = coordVar q' naturalInProof_2 :=
  funext fun ω => coordIdentity_18 h ne (-v) ω
end Shift

end ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
