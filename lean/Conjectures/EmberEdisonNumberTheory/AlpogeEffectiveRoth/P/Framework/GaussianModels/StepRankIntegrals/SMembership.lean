module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem scalarColumnImageEqMatrix (q : R) (U : M.Sub Unit) : U.columnImage (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [columnImage]
  congr 1
  ext
  simp
theorem submoduleSystemEqU (U : M.Sub Unit) : U.columnImage (fun _ : Unit => 1) = U := by rw [scalarColumnImageEqMatrix, one_smul, matrixEqS]
theorem scalarColumnImageIdentity_4 (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    isUnitGtElim v U = (U false).columnImage (fun j => v j false) ⊔ (U true).columnImage fun j => v j true := by
  simp [isUnitGtElim, sup_comm]
theorem matrixEqU (U : M.Sub Unit) : isUnitGtElim (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [isUnitGtElim] using submoduleSystemEqU U
theorem matrixEqInl (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem matrixIdentity_133 [DecidableEq ρ] (U : M.Sub Unit) : isUnitGtElim (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (monoIdentity _ (nIdentity U).ge).trans (arithmeticActionSumMemLe _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => columnImage (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine scalarColumnImageIff.2 ⟨x i, aevalMemSubmodule_3.1 hx i, funext fun j => ?_⟩
    by_cases hji : j = i <;> simp [Matrix.one_apply, Pi.single_apply, hji]
end SubmoduleSystem.Sub

theorem GenDirectSumSubmodulesMatrixSubCases.polynomialEqAlgebraMap {R : Type} [CommRing R] {A B : Type} {M : SubmoduleSystem.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : GenDirectSumSubmodulesMatrixSubCases R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ e' : GenDirectSumSubmodulesMatrixSubCases R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | directSumSubmodules _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.directSumSubmodules b, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ha]⟩
  | elimFromRows t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.elimFromRows t b, by simp only [GenDirectSumSubmodulesMatrixSubCases.eval, ha, hb]⟩

theorem GenDirectSumSubmodulesMatrixSubCases.lIdentity_3 {R : Type} [CommRing R] {A : Type} {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((GenDirectSumSubmodulesMatrixSubCases.gen a).directSumSubmodules (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relDistinct_6 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.relBound_2 S _ S')

theorem relIdentity_4 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toLatticeSystem.logIndex (S ⊔ S') - T.toLatticeSystem.logIndex S' := by
  rw [← comapDistinctEqIntegralIdentity ((T.L ι).sup_mem hS hS') hS', comapDistinct, T.relIdentity, T.rel_eq_zero_of_le le_sup_right]
  simp

theorem sIdentity_17 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toLatticeSystem.logIndex S' ≤ T.toLatticeSystem.logIndex S) : S = S' := by
  by_contra hNeInProof
  exact (T.toLatticeSystem.strictMonoGtIntegralIdentity ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne hNeInProof)).not_ge h

theorem isomMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS
theorem subLeSupLeftMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.C ι := T.L_le_C ι (isomMem φ hS)
theorem isAdmissibleReflLe (φ : ℝ) (S : T.Sub ι) : S ≤ T.subInProof φ S := le_sup_left
theorem shiftMonotoneLe {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ' S ≤ T.subInProof φ S :=
  sup_le_sup_left (subAddCancelSubNonnegLe h hSSIdentityMem) S

theorem sMembership_8 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toLatticeSystem.logIndex (T.subInProof φ S)) : S ∈ T.L ι := by
  rw [relIff hS, T.rel_eq_iSup_rel_sup_scale _ hSSIdentityMem S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toLatticeSystem.logIndex (T.subInProof 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.subInProof φ S ≤ T.subInProof 0 S := shiftMonotoneLe φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.scale φ (T.o.pow ι) ≤ T.subInProof 0 S :=
    sup_le (sup_le (le_sup_of_le_right (sIdentity hSSIdentityMem).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.relBound_3 e _).trans ?_
  have h₀ := isomMem 0 hS
  have h₁ := isomMem φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (relDistinct_6 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (relIdentity_4 h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end ClosedSubmoduleSystem

end ArithmeticProofFramework
