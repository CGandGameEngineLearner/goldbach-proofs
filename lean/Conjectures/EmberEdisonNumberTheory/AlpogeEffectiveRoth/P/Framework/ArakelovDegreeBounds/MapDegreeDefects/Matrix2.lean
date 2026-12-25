module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MatrixMulApplyGt

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace NestShrinkNestData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem wEqSpan {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem mulGt_3 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.SubNilIsEmptyNilCases ι S (fun _ => α) 0 X (α * FiniteMassSubmoduleSystem.rank S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [sEqBot S, FiniteMassSubmoduleSystem.rank_bot, mul_zero]
    exact SubNilIsEmptyNilCases.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := wEqSpan hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (rationalImage (matrixInProof_280 e 0) S)
    have hstepImpl := SubNilIsEmptyNilCases.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.globalImageDefectENNReal (matrixInProof_280 e 0) S + X, ?_⟩
    convert hstepImpl using 1
    simp
    ring

def inlInr_15 (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def matrixInProof_673 {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def toFunElim_10 {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem matrixIdentity_531 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    matrixInProof_673 (g.submatrix id fun i => e (some i)) *
      matrixInProof_280 (toFunElim_10 e κ) (Sum.elim 0 fun k => -g k (e none)) = matrixInProof_673 g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, matrixInProof_673, matrixInProof_280, toFunElim_10, Matrix.one_apply]
  · simp [Matrix.mul_apply, matrixInProof_673, matrixInProof_280, toFunElim_10, Matrix.one_apply]

omit [Fintype κ] in
theorem inlInrIdentity_8 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    inlInr_15 g k = (if g k (e none) = 0 then 0 else 1) + inlInr_15 (g.submatrix id fun i => e (some i)) k := by
  rw [inlInr_15, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem logEqEvalDistinct {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      FiniteMassSubmoduleSystem.rank (rationalImage (matrixInProof_673 g) S) = FiniteMassSubmoduleSystem.rank S →
      A.SubNilIsEmptyNilCases κ (rationalImage (matrixInProof_673 g) S) b (fun k => c k + inlInr_15 g k) X y →
      ∃ X', X + A.globalImageDefectENNReal (matrixInProof_673 g) S ≤ X' ∧ A.SubNilIsEmptyNilCases (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : matrixInProof_673 g = reindexMatrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [matrixInProof_673, reindexMatrix, hk, eq_comm]
    obtain ⟨h0, hrunImpl⟩ := matrixMulApplyGt (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hrunImpl using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [inlInr_15]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := wEqSpan hι
    set p := matrixInProof_280 (toFunElim_10 e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : matrixInProof_673 g' * p = matrixInProof_673 g := matrixIdentity_531 e g
    have himgImpl : rationalImage (matrixInProof_673 g') (rationalImage p S) = rationalImage (matrixInProof_673 g) S := by rw [mulIdentity_204, hmul]
    have hSmoothHypersurfacesEqIdx : FiniteMassSubmoduleSystem.rank (rationalImage p S) = FiniteMassSubmoduleSystem.rank S := by
      refine le_antisymm (subBound_3 _ S) ?_
      rw [← hlg, ← himgImpl]
      exact subBound_3 _ _
    obtain ⟨X₁, hX, hrunImpl⟩ := ih (Fin n) (Fintype.card_fin n) g' (rationalImage p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [himgImpl, hlg, hSmoothHypersurfacesEqIdx])
      (by
        rw [himgImpl]
        convert h using 2 with k
        rw [inlInrIdentity_8 e g k, add_assoc])
    have hstepImpl := SubNilIsEmptyNilCases.step (toFunElim_10 e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [toFunElim_10] using hab k (e none) (by simpa using hj))
      (by convert hrunImpl using 1 <;> funext j <;> cases j <;> simp [toFunElim_10])
    refine ⟨A.globalImageDefectENNReal p S + X₁, ?_, ?_⟩
    · calc X + A.globalImageDefectENNReal (matrixInProof_673 g) S
          ≤ X + (A.globalImageDefectENNReal (matrixInProof_673 g') (rationalImage p S) + A.globalImageDefectENNReal p S) := by
            rw [← hmul]
            exact add_le_add_right (mulLeAdd_21 _ _ S) _
        _ = A.globalImageDefectENNReal p S + (X + A.globalImageDefectENNReal (matrixInProof_673 g') (rationalImage p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, hSmoothHypersurfacesEqIdx] at hstepImpl
      simpa [toFunElim_10] using hstepImpl

open Classical in
def matrixInProof_605 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inclRightMatrix κ μ)

omit [Fintype κ] in
theorem arithmeticActionEqElim_4 (x : ι ⊕ μ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_605 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [arithmeticActionEqSum, matrixInProof_605, inclRightMatrix, Matrix.one_apply]

theorem matrixEqOne_75 [DecidableEq ι] [DecidableEq μ] : (matrixInProof_605 ι κ μ).transpose * matrixInProof_605 ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, matrixInProof_605, inclRightMatrix, Matrix.one_apply, eq_comm]

theorem matrixIdentity_560 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    matrixInProof_673 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * matrixInProof_605 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, matrixInProof_673, matrixInProof_605, inclRightMatrix, Matrix.one_apply, eq_comm]

theorem evalDistinctEqSub (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    rationalImage (matrixInProof_605 ι κ μ) (directSumSubspace S S') = directSumSubspace S (directSumSubspace (⊥ : A.M.Sub κ) S') := by
  refine sIdentity_6 fun z => ?_
  simp only [specIffTop, directSumSubmodulesIffInl, subIff_3, arithmeticActionEqElim_4]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem evalDistinctIdentity_5 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    rationalImage (Matrix.fromBlocks g 0 0 1) (directSumSubspace S S') = directSumSubspace (rationalImage g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, arithmeticAction A.M.W (intMatrixCast ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (arithmeticAction A.M.W (intMatrixCast ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [arithmeticActionEqSum, Matrix.one_apply]
  refine sIdentity_6 fun z => ?_
  simp only [specIffTop, directSumSubmodulesIffInl, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem equivIdentity_6 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    reindexSubspace (Equiv.sumAssoc ι κ μ).symm (directSumSubspace S (directSumSubspace T S')) = directSumSubspace (directSumSubspace S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, arithmeticAction A.M.W (reindexMatrix ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [arithmeticActionEqSum, reindexMatrix, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine sIdentity_6 fun z => ?_
  simp only [specIffTop, directSumSubmodulesIffInl, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem logEqLogUniv (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + inlInr_15 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = logRowSupportCost g := by
  simp [logRowSupportCost, inlInr_15, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem evalDistinctElim {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.SubNilIsEmptyNilCases (κ ⊕ μ) (directSumSubspace (rationalImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.globalImageDefectENNReal g S ≤ X' ∧ y - logRowSupportCost g ≤ y' ∧
      A.SubNilIsEmptyNilCases ((ι ⊕ κ) ⊕ μ) (directSumSubspace (directSumSubspace S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := matrixInProof_673 (Matrix.fromRows g 0) with ht
  have hnew : rationalImage t (directSumSubspace S (directSumSubspace ⊥ S')) = directSumSubspace (rationalImage g S) S' := by
    rw [← evalDistinctEqSub, mulIdentity_204, matrixIdentity_560, evalDistinctIdentity_5]
  have hlg : FiniteMassSubmoduleSystem.rank (rationalImage t (directSumSubspace S (directSumSubspace ⊥ S'))) = FiniteMassSubmoduleSystem.rank (directSumSubspace S (directSumSubspace (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_bot, zero_add, addZeroEq hg]
  have hUnfoldIdentity : A.globalImageDefectENNReal g S ≤ A.globalImageDefectENNReal t (directSumSubspace S (directSumSubspace ⊥ S')) := by
    calc A.globalImageDefectENNReal g S = A.globalImageDefectENNReal (t * matrixInProof_605 ι κ μ) (directSumSubspace S S') := by
          simp [ht, matrixIdentity_560, globalImageDefectENNReal, localImageDefectENNReal_blockDiagonal, localImageDefectENNReal_eq_zero_of_leftInverse _ (Matrix.one_mul 1)]
      _ ≤ _ := mulLeAdd_21 _ _ _
      _ = _ := by rw [primesENNRealEqZero matrixEqOne_75, add_zero, evalDistinctEqSub]
  obtain ⟨y', hy, hcountImpl⟩ := h.countImpl (inlInr_15 (Matrix.fromRows g 0))
  rw [logEqLogUniv] at hy
  rw [← hnew] at hcountImpl
  obtain ⟨X', hX, hrunImpl⟩ := logEqEvalDistinct _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg hcountImpl
  refine ⟨X', y', (add_le_add_right hUnfoldIdentity _).trans hX, hy, ?_⟩
  have := hrunImpl.cardLeFactorial (Equiv.sumAssoc ι κ μ).symm
  rw [equivIdentity_6] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end NestShrinkNestData
end ArithmeticProofFramework
