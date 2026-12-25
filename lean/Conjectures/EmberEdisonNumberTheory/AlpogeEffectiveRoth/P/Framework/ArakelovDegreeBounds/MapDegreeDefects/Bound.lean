module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Reindex

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open AnalyticOnNhdBallMapsToKroneckerData
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def SubElimCondition (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.stepSubspaces) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.AbsoluteValueCastCondition (directSumSubspace S S') (Sum.elim 0 a') (directSumSubspace (BinaryForms.piSubspace U) S') (Sum.elim a₀ a') (A.binEntropyInProof U a₀ - B)

namespace SubElimCondition
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem polynomialIdentity_2 {U : A.M.Sub Unit} (hU : U ∈ A.stepSubspaces) : A.SubElimCondition U (A.binEntropyInProof (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [uIdentity, sub_self]
  exact AbsoluteValueCastCondition.reindexImpl (Equiv.refl _) equivEqS fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.SubElimCondition S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [binEntropyEqZero, sub_self, sIdentity_2 (BinaryForms.piSubspace _) S]
  exact AbsoluteValueCastCondition.reindexImpl (Equiv.refl _) equivEqS fun _ => rfl

theorem monoInProof_22 (h : A.SubElimCondition S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.AbsoluteValueCastCondition (directSumSubspace T S') (Sum.elim 0 a') (directSumSubspace S S') (Sum.elim 0 a') 0) : A.SubElimCondition T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem cardLeFactorial (h : A.SubElimCondition S B) (e : ι ≃ κ) : A.SubElimCondition (reindexSubspace e S) B :=
  h.monoInProof_22 fun _ _ => AbsoluteValueCastCondition.left e.symm (sIdentity_14 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.SubElimCondition Q B) : A.SubElimCondition (flat Q) B := h.monoInProof_22 fun _ _ => AbsoluteValueCastCondition.flat Q

theorem elimInProof_3 {Q : A.M.Sub (ι ⊕ κ)} (h : A.SubElimCondition Q B) : A.SubElimCondition (firstProjection Q) B := h.monoInProof_22 fun _ _ => AbsoluteValueCastCondition.elimInProof_3 Q

theorem subInProof_5 (h : A.SubElimCondition S B) (h' : A.SubElimCondition T B') : A.SubElimCondition (directSumSubspace S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [elimIdentity_5, elimEqAdd_2, ← Sum.elim_zero_zero]
  refine ((((AbsoluteValueCastCondition.elimInProof.trans (h _ _)).trans AbsoluteValueCastCondition.swap).trans (h' _ _)).trans AbsoluteValueCastCondition.elimInProof_69).mono ?_
  linarith

theorem existsMatrixDiagonal (h : A.SubElimCondition S B) (n : ℕ) : A.SubElimCondition (existsMatrixDiagonal n S) (n * B) := by
  induction n with
  | zero => simpa using empty (ArithmeticGaussianGeometry.existsMatrixDiagonal 0 S)
  | succ n ih =>
    rw [← addIdentity_242, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.subInProof_5 ih).cardLeFactorial _

theorem evalDistinct (h : A.SubElimCondition S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.SubElimCondition (rationalImage g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -logRowSupportCost g - r * FiniteMassSubmoduleSystem.rank S + (A.binEntropyInProof U a - B) + r * FiniteMassSubmoduleSystem.rank (BinaryForms.piSubspace U)
  refine ⟨A.binEntropyInProof U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.subMembership_3⟩,
    fun V c => ?_⟩
  have gate : A.AbsoluteValueCastCondition (ArithmeticGaussianGeometry.directSumSubspace (ArithmeticGaussianGeometry.rationalImage g S) V) (Sum.elim 0 c) (ArithmeticGaussianGeometry.directSumSubspace S (ArithmeticGaussianGeometry.directSumSubspace ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-logRowSupportCost g + 0) :=
    (AbsoluteValueCastCondition.evalDistinctElim hg fun k i _ => by simpa using hr (k, i)).trans AbsoluteValueCastCondition.elimInProof
  have down : A.AbsoluteValueCastCondition (ArithmeticGaussianGeometry.directSumSubspace S (ArithmeticGaussianGeometry.directSumSubspace (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    AbsoluteValueCastCondition.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.AbsoluteValueCastCondition (ArithmeticGaussianGeometry.directSumSubspace (BinaryForms.piSubspace U) (ArithmeticGaussianGeometry.directSumSubspace (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    AbsoluteValueCastCondition.shift r (by rintro (i | i | i) <;> simp)
  rw [elimIdentity_5, subEqBot_6]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans AbsoluteValueCastCondition.elimInProof_69).mono (le_of_eq ?_)
  simp only [d, FiniteMassSubmoduleSystem.rank_directSum]
  ring

theorem bound (h : A.SubElimCondition S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.stepSubspaces) {c : μ → ℝ} {X y}
    (hc : A.SubNilIsEmptyNilCases (ι ⊕ μ) (ArithmeticGaussianGeometry.directSumSubspace S (BinaryForms.piSubspace V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.binEntropyInProof V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← elimIdentity_5] at hc'
  obtain ⟨hX', hle⟩ := hc'.logBound_24 (Sum.forall.2 ⟨hU, hV⟩)
  rw [elimEqAdd_2] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem primesENNRealDistinct {Q : A.M.Sub (ι ⊕ κ)} (h : A.SubElimCondition Q B) : A.globalImageDefectENNReal (projLeftMatrix ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := SubNilIsEmptyNilCases.mulGt_3 (ArithmeticGaussianGeometry.flat Q) 0
  obtain ⟨X, h₀⟩ := SubNilIsEmptyNilCases.mulGt_3 (ArithmeticGaussianGeometry.firstProjection Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.primesENNRealLeX h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.reindexImpl (T := ArithmeticGaussianGeometry.directSumSubspace Q (BinaryForms.piSubspace (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (sIdentity_14 equivEqS_2) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end SubElimCondition

theorem existsPolynomialIdentityEvalDistinct {S : A.M.Sub ι} (h : A.IsStepGenerated S) : ∃ B, A.SubElimCondition S B := by
  refine closedSub (P := fun ι _ S => ∃ B, A.SubElimCondition S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, SubElimCondition.polynomialIdentity_2 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.subInProof_5 h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.cardLeFactorial e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.evalDistinct hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.elimInProof_3⟩

theorem primesENNRealBound [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal t S ≤ A.globalImageDefectENNReal (projLeftMatrix κ ι) (rationalImage (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := localImageDefectENNReal_mul_le ℓ (projLeftMatrix κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [matrixEqT, localImageDefectENNReal_eq_zero_of_leftInverse ℓ split, add_zero] at this

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
