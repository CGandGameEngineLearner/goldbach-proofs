module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} {ρ κ ρ' κ' : Type}

structure MemFromBlocksData (Q : PartitionPath N → Prop) where
  x : PartitionPath N
  mem : Q x
  β : ℝ

namespace MemFromBlocksData
instance : Preorder (MemFromBlocksData Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def mvPolynomialPolynomial_2 (ϑ : ℝ) (l : MemFromBlocksData Q) : MemFromBlocksData Q := ⟨l.x, l.mem, l.β + ϑ⟩
def linearIndependentEqInl (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : FilteredColumnSystem N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def uNeFinrank (f : ColumnFunctional N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : ℝ :=
  f ((linearIndependentEqInl v l).subInProof φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem cardIdentity_35 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ v l = f ((linearIndependentEqInl v l).subInProof φ) + Fintype.card ρ * φ := by
  unfold uNeFinrank
  congr!

variable (hz : Q PartitionPath.zero) (h : ColumnFunctionalAxioms Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem isAdmissibleInProof_6 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : ((linearIndependentEqInl v l).subInProof φ).IsAdmissible Q :=
  FilteredColumnSystem.isAdmissibleInProof_6 hz (fun i => (l i).mem) φ
include h

theorem wittVectorEqCard [DecidableEq ρ] (φ : ℝ) :
    f (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem valueEqZero_86 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : uNeFinrank f φ v l = 0 := by
  classical
  have hd : (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ).IsAdmissible Q := FilteredColumnSystem.isAdmissibleInProof (fun _ => hz) _
  rw [cardIdentity_35, ← h.leAntisymmHsEq (isAdmissibleInProof_6 hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, wittVectorEqCard hz h, neg_add_cancel]

theorem matrixEqCard_3 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPolynomialPolynomial_2 (-φ) ⟨PartitionPath.zero, hz, 0⟩) =
      uNeFinrank f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [cardIdentity_35, cardIdentity_35, le_antisymm
    (h.monoSelLe (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.monoSelLe (isAdmissibleInProof_6 hz φ' _ _) (isAdmissibleInProof_6 hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, mvPolynomialPolynomial_2, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, mvPolynomialPolynomial_2]

theorem subIdentity_32 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f (φ - ϑ) v (fun i => mvPolynomialPolynomial_2 ϑ (l i)) = uNeFinrank f φ v l := by
  classical
  have e : (linearIndependentEqInl v fun i => mvPolynomialPolynomial_2 ϑ (l i)).subInProof (φ - ϑ) =
      ((linearIndependentEqInl v l).subInProof φ).withShifts fun i => ((linearIndependentEqInl v l).subInProof φ).β i + ϑ := by
    simp only [FilteredColumnSystem.subInProof, FilteredColumnSystem.withShifts, linearIndependentEqInl, mvPolynomialPolynomial_2]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [cardIdentity_35, cardIdentity_35, e, h.raise _ _ (isAdmissibleInProof_6 hz φ v l)]
  ring

theorem fromColsIdentity_3 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MemFromBlocksData Q) :
    (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)).IsAdmissible Q ∧
    f ((linearIndependentEqInl (fromBlocks v w 0 v') (Sum.elim l l')).subInProof φ) =
      f (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)) := by
  have hb : (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)).IsAdmissible Q :=
    (isAdmissibleInProof_6 hz φ v l).elimEqMatrix (isAdmissibleInProof_6 hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [FilteredColumnSystem.subInProof, Matrix.one_apply], fun _ => rfl⟩
  refine ⟨hb, h.leAntisymmHsEq hb (isAdmissibleInProof_6 hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [FilteredColumnSystem.subInProof, FilteredColumnSystem.blockUpperTriangular, linearIndependentEqInl, Matrix.one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem matrixEqAdd_7 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MemFromBlocksData Q) :
    uNeFinrank f φ (fromBlocks v 0 0 v') (Sum.elim l l') = uNeFinrank f φ v l + uNeFinrank f φ v' l' := by
  classical
  have e := h.add _ _ (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ v' l')
  rw [cardIdentity_35, cardIdentity_35, cardIdentity_35, (fromColsIdentity_3 hz h φ v l 0 v' l').2, fromCols_zero, ← FilteredColumnSystem.directSum, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem addLeMatrix_3 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → MemFromBlocksData Q) : uNeFinrank f φ v l + uNeFinrank f φ v' l' ≤ uNeFinrank f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := fromColsIdentity_3 hz h φ v l w v' l'
  have := h.triangular _ _ _ (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ v' l') hb
  rw [h.add _ _ (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ v' l')] at this
  rw [cardIdentity_35, cardIdentity_35, cardIdentity_35, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem mulBoundInProof_37 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (q : Matrix κ κ' ℤ) (l' : κ' → MemFromBlocksData Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : uNeFinrank f φ (v * q) l' ≤ uNeFinrank f φ v l := by
  classical
  rw [cardIdentity_35, cardIdentity_35, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (isAdmissibleInProof_6 hz φ v l) (isAdmissibleInProof_6 hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem mulBoundInProof_36 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ (p * v) l ≤ uNeFinrank f φ v l := by
  classical
  have hd : (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ).IsAdmissible Q := FilteredColumnSystem.isAdmissibleInProof (fun _ => hz) _
  have hd' : (FilteredColumnSystem.identitySystem (fun _ : ρ' => PartitionPath.zero) fun _ => -φ).IsAdmissible Q := FilteredColumnSystem.isAdmissibleInProof (fun _ => hz) _
  have hb := hd.elimEqMatrix (u := fromCols v 0) (isAdmissibleInProof_6 hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [FilteredColumnSystem.subInProof, Matrix.one_apply], fun _ => rfl⟩
  have h₁ := h.triangular _ _ _ hd (isAdmissibleInProof_6 hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((isAdmissibleInProof_6 hz φ v l).mprInProof hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.directSum, FilteredColumnSystem.identitySystem, FilteredColumnSystem.subInProof, linearIndependentEqInl, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.directSum, FilteredColumnSystem.identitySystem, FilteredColumnSystem.subInProof, linearIndependentEqInl, Matrix.one_apply])
  rw [h.add _ _ hd (isAdmissibleInProof_6 hz φ _ l), wittVectorEqCard hz h] at h₁
  rw [h.add _ _ (isAdmissibleInProof_6 hz φ v l) hd', wittVectorEqCard hz h] at h₂
  rw [cardIdentity_35, cardIdentity_35]
  linarith

theorem rankEqOne (φ : ℝ) (l : MemFromBlocksData Q) :
    uNeFinrank f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (FilteredColumnSystem.twoColumnTest l.x PartitionPath.zero (-φ - l.β)) - (-φ - l.β) := by
  rw [cardIdentity_35, ← h.leAntisymmHsEq (isAdmissibleInProof_6 hz φ _ fun _ => l) (FilteredColumnSystem.starIdentityIsAdmissible l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.starIdentityEqAdd l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end MemFromBlocksData

theorem ColumnFunctionalAxioms.diagHxLe (h : ColumnFunctionalAxioms Q f) {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.monoSelLe (FilteredColumnSystem.starIdentityIsAdmissible hx hx' 0 ϑ) (FilteredColumnSystem.isAdmissibleInProof (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem BGtIsAdmissibleSubData.tendstoGtAtBot (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) (l : MemFromBlocksData Q) :
    Tendsto (fun φ => MemFromBlocksData.uNeFinrank f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (MemFromBlocksData.rankEqOne hQ.zero hf.bGt φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.bGt.diagHxLe l.mem hQ.zero _))
    (fun φ => (hf.subLeNorm hQ h l.mem _).1) ((tendstoAtTop_6 _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def BGtIsAdmissibleSubData.aevalIffMonotone (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) : PreorderMonotoneMonotoneShiftData (MemFromBlocksData Q) where
  o := ⟨PartitionPath.zero, hQ.zero, 0⟩
  sh := MemFromBlocksData.mvPolynomialPolynomial_2
  monotoneInProof_6 _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  addBound_27 _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  lBound _ := ⟨rfl, (add_zero _).le⟩
  lBound_2 _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := MemFromBlocksData.uNeFinrank f
  valueEqZero_86 φ := MemFromBlocksData.valueEqZero_86 hQ.zero hf.bGt φ
  matrixEqCard_3 _ _ hφ := MemFromBlocksData.matrixEqCard_3 hQ.zero hf.bGt hφ
  subIdentity_32 φ ϑ := MemFromBlocksData.subIdentity_32 hQ.zero hf.bGt φ ϑ
  matrixEqAdd_7 φ := MemFromBlocksData.matrixEqAdd_7 hQ.zero hf.bGt φ
  mulBoundInProof_37 φ := MemFromBlocksData.mulBoundInProof_37 hQ.zero hf.bGt φ
  mulBoundInProof_36 φ := MemFromBlocksData.mulBoundInProof_36 hQ.zero hf.bGt φ
  addLeMatrix_3 φ := MemFromBlocksData.addLeMatrix_3 hQ.zero hf.bGt φ
  tendstoGtAtBot := hf.tendstoGtAtBot hQ h

end ArithmeticProofFramework
