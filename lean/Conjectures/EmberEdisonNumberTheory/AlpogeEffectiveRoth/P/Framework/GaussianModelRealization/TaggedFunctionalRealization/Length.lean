module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ElimBound

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory

structure MatrixAttributeFromColsData (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure MatrixAttributeFromColsData.MatrixColRowSumProdDistribData (τ τ' : MatrixAttributeFromColsData C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem cBound_19 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem cBound_11 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [Matrix.one_apply] using h
  exact le_rfl

theorem MatrixAttributeFromColsData.existsCBoundVecMulOne (τ : MatrixAttributeFromColsData C R) : ∃ f g, τ.MatrixColRowSumProdDistribData τ f g := by
  classical
  exact ⟨1, 1, cBound_11, cBound_11, vecMul_one _, by simp⟩

theorem MatrixAttributeFromColsData.existsCBoundCol (τ τ' τ'' : MatrixAttributeFromColsData C R) (h : ∃ f g, τ.MatrixColRowSumProdDistribData τ' f g) (h' : ∃ f g, τ'.MatrixColRowSumProdDistribData τ'' f g) :
    ∃ f g, τ.MatrixColRowSumProdDistribData τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, cBound_19 h'.col h.col, cBound_19 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (MatrixAttributeFromColsData C R) where
  le τ τ' := ∃ f g, τ.MatrixColRowSumProdDistribData τ' f g
  le_refl := MatrixAttributeFromColsData.existsCBoundVecMulOne
  le_trans := MatrixAttributeFromColsData.existsCBoundCol

theorem MatrixAttributeFromColsData.existsDiagonalOfNotNot (τ : MatrixAttributeFromColsData C R) : ∃ f g, τ.MatrixColRowSumProdDistribData ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (MatrixAttributeFromColsData C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := MatrixAttributeFromColsData.existsDiagonalOfNotNot

variable (r : PreorderMatrixColTagData C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def isIntegralToSubring (τ : ι → MatrixAttributeFromColsData C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def matrixAckMembership (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def algebraMapIdentity (τ : ι → MatrixAttributeFromColsData C R) : ℝ≥0 := r.N Prod.snd Prod.snd (isIntegralToSubring τ)
def submoduleMembership_2 (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (isIntegralToSubring τ) (matrixAckMembership τ t))

theorem submoduleMembershipBound (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : algebraMapIdentity r τ ≤ submoduleMembership_2 r τ t := elimBound_9 r _ _ _ _ _

theorem submoduleMembershipBound_3 (τ : ι → MatrixAttributeFromColsData C R) : submoduleMembership_2 r τ (0 : Matrix κ ι ℚ) ≤ algebraMapIdentity r τ := by
  classical
  refine mulLeMax r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [Matrix.one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [Matrix.one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [matrixAckMembership]

theorem submoduleMembershipBound_4 (τ : ι → MatrixAttributeFromColsData C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : submoduleMembership_2 r τ (s * t) ≤ submoduleMembership_2 r τ t := by
  classical
  refine mulLeMax r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [Matrix.one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [Matrix.one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [matrixAckMembership, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem submoduleMembershipBound_2 (σ : κ → MatrixAttributeFromColsData C R) (τ : ι → MatrixAttributeFromColsData C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : submoduleMembership_2 r τ (s * t) + algebraMapIdentity r σ ≤ algebraMapIdentity r τ + submoduleMembership_2 r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).MatrixColRowSumProdDistribData (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : matrixAckMembership σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = matrixAckMembership τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [matrixAckMembership, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold submoduleMembership_2 algebraMapIdentity
  rw [← hout]
  refine elimBound_5 r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [isIntegralToSubring, Matrix.mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [Matrix.mul_apply] at this
      simp [isIntegralToSubring, Matrix.mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem elimEqFromBlocks (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    isIntegralToSubring (Sum.elim τ τ') x y =
      fromBlocks (isIntegralToSubring τ) 0 0 (isIntegralToSubring τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [isIntegralToSubring, h]
  · simp [isIntegralToSubring]
  · simp [isIntegralToSubring]
  · by_cases h : k = i <;> simp [isIntegralToSubring, h]

theorem elimEqAdd_5 (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) : algebraMapIdentity r (Sum.elim τ τ') = algebraMapIdentity r τ + algebraMapIdentity r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine leAntisymmHsEq r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact elimEqFromBlocks τ τ'

theorem submoduleMembershipEqElim (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : submoduleMembership_2 r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (isIntegralToSubring τ) (matrixAckMembership τ t)) (fromRows 0 (matrixAckMembership τ' w)) 0 (fromRows (isIntegralToSubring τ') (matrixAckMembership τ' t'))) := by
  refine leAntisymmHsEq r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [elimEqFromBlocks, matrixAckMembership]

theorem submoduleMembershipIdentity_3 (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : submoduleMembership_2 r (Sum.elim τ τ') (fromBlocks t 0 0 t') = submoduleMembership_2 r τ t + submoduleMembership_2 r τ' t' ∧
      submoduleMembership_2 r τ t + submoduleMembership_2 r τ' t' ≤ submoduleMembership_2 r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (matrixAckMembership τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [matrixAckMembership]
  rw [submoduleMembershipEqElim, submoduleMembershipEqElim, h0]
  exact r.block _ _ _ _ _ _ _

def lengthInProof (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : ℝ≥0 := submoduleMembership_2 r τ t - algebraMapIdentity r τ

theorem submoduleMembershipIdentity (τ : ι → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) : (lengthInProof r τ t : ℝ) = submoduleMembership_2 r τ t - algebraMapIdentity r τ :=
  NNReal.coe_sub (submoduleMembershipBound r τ t)

theorem matrixEqZero_126 (τ : ι → MatrixAttributeFromColsData C R) : lengthInProof r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (submoduleMembershipBound_3 r τ)

theorem mulEqM (σ : κ → MatrixAttributeFromColsData C R) (τ : ι → MatrixAttributeFromColsData C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : lengthInProof r τ (s * t) ≤ lengthInProof r σ s ∧ lengthInProof r τ (s * t) ≤ lengthInProof r τ t := by
  refine ⟨?_, tsub_le_tsub_right (submoduleMembershipBound_4 r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (submoduleMembershipBound_2 r σ τ s t h)
  rw [← NNReal.coe_le_coe, submoduleMembershipIdentity, submoduleMembershipIdentity]
  push_cast at this
  linarith

theorem elimIdentity_71 (τ : ι → MatrixAttributeFromColsData C R) (τ' : ι' → MatrixAttributeFromColsData C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : lengthInProof r (Sum.elim τ τ') (fromBlocks t 0 0 t') = lengthInProof r τ t + lengthInProof r τ' t' ∧
      lengthInProof r τ t + lengthInProof r τ' t' ≤ lengthInProof r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := submoduleMembershipIdentity_3 r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, submoduleMembershipIdentity, elimEqAdd_5, h₁] at h₃ ⊢
  constructor <;> linarith

def rankBoundElimIdentity : PreorderMatrixRankBoundElimLamData ℚ (MatrixAttributeFromColsData C R) where
  rk _ τ t := lengthInProof r τ t
  eRkIffIsAlgebraic _ τ := matrixEqZero_126 r τ
  rankBound_3 _ σ τ s t _ h := mulEqM r σ τ s t h
  hMap_53 _ _ τ τ' t t' w _ _ _ := elimIdentity_71 r τ τ' t t' w

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
