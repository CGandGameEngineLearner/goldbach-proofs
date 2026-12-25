module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

section PP
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem scalarColumnImageBound_2 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).columnImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).columnImage fun j => v j i) (Finset.mem_univ i)

theorem atomBound {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).columnImage (fun j => v j i) ≤ B) : isUnitGtElim v U ≤ B := Finset.sup_le fun i _ => h i

theorem iSupMonoLe (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : isUnitGtElim v U ≤ isUnitGtElim v V :=
  atomBound fun i => (scalarColumnImageInclusion _ (h i)).trans (scalarColumnImageBound_2 v V i)

theorem matrixEqInl (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  refine le_antisymm (atomBound ?_) (sup_le (atomBound fun i => ?_) (atomBound fun i => ?_))
  · rintro (i | i)
    · exact (scalarColumnImageBound_2 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (scalarColumnImageBound_2 v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact scalarColumnImageBound_2 (Matrix.fromCols v v') U (.inl i)
  · exact scalarColumnImageBound_2 (Matrix.fromCols v v') U (.inr i)

theorem scalarColumnImageBound (v : ρ → R) (U : M.Sub Unit) : U.columnImage v ≤ U.pow ρ := by
  have h := arithmeticActionSumMemLe (Matrix.of fun i (_ : Unit) => v i) U
  rwa [nIdentity] at h

theorem vMemSubmodule_6 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (isUnitGtElim (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : isUnitGtElim (1 : Matrix ρ ρ R) U ≤ (U j).comap (matrixInProof_76 R fun _ => j) := atomBound fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := scalarColumnImageIff.1 hy
      rw [comapSubmoduleIff_4]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact comapSubmoduleIff_4.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => scalarColumnImageBound_2 1 U i (scalarColumnImageIff.2 ⟨x i, h i, rfl⟩)

theorem matrixIdentity_334 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    isUnitGtElim (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = isUnitGtElim 1 fun j => V ⊓ U j :=
  aEqB fun x => by
    simp only [iffIff, vMemSubmodule_6, aevalMemSubmodule_3]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem matrixMulApply_3 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : GaussianRealCondition v) : ValuationSubringFintyCondition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem relBound_12 (A A' B : M.toSubmoduleSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.relBound_19 A A' B)

theorem relBound_22 (v : Matrix ρ κ R) (U : κ → M.toSubmoduleSystem.Sub Unit) (B : M.toSubmoduleSystem.Sub ρ) :
    M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel ((U i).columnImage fun j => v j i) B := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (relBound_12 M _ _ _).trans (add_le_add le_rfl ih)

theorem rangeEqRel {A : ℕ → M.toSubmoduleSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.relEqZero_2]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem supportMonomialEqMatrix_2 [DecidableEq ρ] (U : ρ → M.Sub Unit) : BinaryForms.piSubspace U = isUnitGtElim (1 : Matrix ρ ρ K) U := by
  have e : BinaryForms.piSubspace U = ⨅ j, (U j).comap (matrixInProof_76 K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => vMemSubmodule_6.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact comapSubmoduleIff_4.1 (iInf_le (fun j => (U j).comap (matrixInProof_76 K fun _ : Unit => j)) j hx)
  · exact comapSubmoduleIff_4.2 (vMemSubmodule_6.1 hx j)

theorem subBound_21 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FiniteMassSubmoduleSystem.rank (B ⊔ C) - FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank (A ⊔ C) - FiniteMassSubmoduleSystem.rank A := by
  have h₁ := RealValuedLattice.relBound C h
  rwa [RealValuedLattice.relEqSub_2, RealValuedLattice.relEqSub_2, sup_comm C, sup_comm C] at h₁

theorem scalarColumnImageLeSub (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.columnImage v ≤ B) :
    FiniteMassSubmoduleSystem.rank (B ⊔ U'.columnImage v) - FiniteMassSubmoduleSystem.rank B ≤ FiniteMassSubmoduleSystem.rank U' - FiniteMassSubmoduleSystem.rank U := by
  refine (subBound_21 hB _).trans ?_
  rw [sup_eq_right.2 (scalarColumnImageInclusion v h), ← FiniteMassSubmoduleSystem.relEqSub (scalarColumnImageInclusion v h), ← FiniteMassSubmoduleSystem.relEqSub h]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (M.toMeasuredSubmoduleSystem.relBound_5 _ _ _)

theorem matrixUnfold [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (1 : Matrix ρ ρ K) U) = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
  unfold isUnitGtElim
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [FiniteMassSubmoduleSystem.rank_bot]
  | insert i s hi ih =>
    have hcol : FiniteMassSubmoduleSystem.rank (M := M) ((U i).columnImage fun j => (1 : Matrix ρ ρ K) j i) = FiniteMassSubmoduleSystem.rank (U i) := by
      have hs : matrixInProof_76 K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [matrixEqSubmatrix]
      have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [comapSubmoduleEqBot hs, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero] at this
      exact this.symm
    have hkerImpl : (s.sup fun k => (U k).columnImage fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).comap (matrixInProof_76 K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := scalarColumnImageIff.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine comapSubmoduleIff_4.2 (Sub.subIff_3.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).columnImage fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).columnImage fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := scalarColumnImageIff.1 hy.1
      have h₀ := congrFun (Sub.subIff_3.1 (comapSubmoduleIff_4.1 (hkerImpl hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.subIff_3.2 ?_
      funext
      simp [h₀]
    have hmodImpl := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := M) ((U i).columnImage fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).columnImage fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, FiniteMassSubmoduleSystem.rank_bot, add_zero, hcol, ih] at hmodImpl
    rw [Finset.sup_insert, Finset.sum_insert hi, hmodImpl]
end FiniteMassSubmoduleSystem

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
