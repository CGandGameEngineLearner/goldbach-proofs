module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.IdealInclusion
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MvPolynomial

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem logUnivIdentity_3 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : logRowSupportCost (q • g) = logRowSupportCost g := by
  simp [logRowSupportCost, hq]

theorem logUnivIdentity (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : logRowSupportCost (g.submatrix f id) = logRowSupportCost g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem matrixEqAdd_9 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    logRowSupportCost (Matrix.fromRows g g') = logRowSupportCost g + logRowSupportCost g' := by
  simp only [logRowSupportCost, Fintype.sum_sum_type]; rfl

theorem logUnivIdentity_5 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    logRowSupportCost (Matrix.fromBlocks g 0 0 g') = logRowSupportCost g + logRowSupportCost g' := by
  simp [logRowSupportCost, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem logUnivEqCard [DecidableEq ι] : logRowSupportCost (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [logRowSupportCost, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem injectiveMatrix_23 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure MatrixDetNumberFieldCondition (A : ArithmeticGaussianGeometry) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [hIntegrableOnGtRel_2 : Fintype κ₁]
  [hIntegrableOnGtRel : Fintype κ₂]
  S : A.M.Sub ι
  word : A.IsStepGenerated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] MatrixDetNumberFieldCondition.fin MatrixDetNumberFieldCondition.hIntegrableOnGtRel_2 MatrixDetNumberFieldCondition.hIntegrableOnGtRel

namespace MatrixDetNumberFieldCondition
variable (p p' : MatrixDetNumberFieldCondition A)

theorem evalDistinct_17 : A.IsStepGenerated (rationalImage p.g p.S) := subInProof_16 _ p.word
def valuationSubringInProof_27 : subsemiringDep A := idealInclusion p.S p.word
def subsemiringDep_23 : subsemiringDep A :=
  idealInclusion (firstProjection (rationalImage p.g p.S)) (subInProof_16 _ p.evalDistinct_17) + idealInclusion (flat (rationalImage p.g p.S)) (comapSubmoduleSub _ p.evalDistinct_17)
def val : ℝ := A.globalImageDefect p.g p.S + A.globalImageDefect (projLeftMatrix p.κ₁ p.κ₂) (rationalImage p.g p.S) - FiniteMassSubmoduleSystem.rank p.S * Real.log p.R - logRowSupportCost p.g

def evalIff (q : ℕ) (hq : 1 ≤ q) : MatrixDetNumberFieldCondition A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem evalIffEqSubsemiringDep (q : ℕ) (hq : 1 ≤ q) : (p.evalIff q hq).subsemiringDep_23 = p.subsemiringDep_23 := by
  have h : rationalImage ((q : ℤ) • p.g) p.S = rationalImage p.g p.S := evalDistinctIdentity_8 (by omega) _ _
  exact congrArg₂ _ (clsIdentity (congrArg _ h) _ _) (clsIdentity (congrArg _ h) _ _)

theorem evalIffIdentity_15 (q : ℕ) (hq : 1 ≤ q) : (p.evalIff q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.globalImageDefect ((q : ℤ) • p.g) p.S + A.globalImageDefect (projLeftMatrix p.κ₁ p.κ₂) (rationalImage ((q : ℤ) • p.g) p.S) -
    FiniteMassSubmoduleSystem.rank p.S * Real.log (q * p.R : ℕ) - logRowSupportCost ((q : ℤ) • p.g) = _
  rw [evalDistinctIdentity_3 hq p.inj p.word, evalDistinctIdentity_8 hq', logUnivIdentity_3 hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev mvPolynomialIffEval : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem injectiveMatrix_10 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPolynomialIffEval p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.mvPolynomialIffEval p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : MatrixDetNumberFieldCondition A where
  S := directSumSubspace p.S p'.S
  word := submoduleSystemDirectSumSubmodules p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPolynomialIffEval p').symm id
  inj := p.injectiveMatrix_10 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem evalDistinctIdentity_17 (h : p'.R = p.R) :
    rationalImage (p.add p' h).g (p.add p' h).S = reindexSubspace (p.mvPolynomialIffEval p') (directSumSubspace (rationalImage p.g p.S) (rationalImage p'.g p'.S)) :=
  (evalDistinctIdentity_7 _ _ _).trans (congrArg _ (evalDistinctIdentity_5 _ _ _ _))

theorem subsemiringDepIdentity (h : p'.R = p.R) : (p.add p' h).subsemiringDep_23 = p.subsemiringDep_23 + p'.subsemiringDep_23 := by
  rw [subsemiringDep_23, subsemiringDep_23, subsemiringDep_23, add_add_add_comm]
  refine congrArg₂ _ (clsIdentity ?_ _ _) (clsIdentity ?_ _ _)
  · rw [evalDistinctIdentity_17]; exact elimIdentity_30 _ _
  · rw [evalDistinctIdentity_17]; exact flatIdentity_7 _ _

theorem matrixIdentity_541 : projLeftMatrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (projLeftMatrix p.κ₁ p.κ₂) 0 0 (projLeftMatrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.mvPolynomialIffEval p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [projLeftMatrix]
  all_goals congr 1; simp

theorem addNePadicValRat (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.globalImageDefect (p.add p' h).g (p.add p' h).S = A.globalImageDefect p.g p.S + A.globalImageDefect p'.g p'.S := by
    rw [← matrixEqAdd_11 _ _ p.word p'.word, ← submatrixIdentity_10 (.refl _) (p.mvPolynomialIffEval p'), equivEqS]; rfl
  have h₂ : A.globalImageDefect (projLeftMatrix _ _) (rationalImage (p.add p' h).g (p.add p' h).S) =
      A.globalImageDefect (projLeftMatrix _ _) (rationalImage p.g p.S) + A.globalImageDefect (projLeftMatrix _ _) (rationalImage p'.g p'.S) := by
    rw [evalDistinctIdentity_17, ← matrixEqAdd_11 _ _ p.evalDistinct_17 p'.evalDistinct_17, ← submatrixIdentity_10 (p.mvPolynomialIffEval p') (.refl _), ← matrixIdentity_541]; rfl
  have h₃ : FiniteMassSubmoduleSystem.rank (p.add p' h).S = FiniteMassSubmoduleSystem.rank p.S + FiniteMassSubmoduleSystem.rank p'.S := FiniteMassSubmoduleSystem.rank_directSum _ _
  have h₄ : logRowSupportCost (p.add p' h).g = logRowSupportCost p.g + logRowSupportCost p'.g :=
    (logUnivIdentity _ _).trans (logUnivIdentity_5 _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end MatrixDetNumberFieldCondition

def submoduleInProof_28 (a b : subsemiringDep A) (v : ℝ) : Prop := ∃ p : MatrixDetNumberFieldCondition A, p.valuationSubringInProof_27 = a ∧ p.subsemiringDep_23 = b ∧ v ≤ p.val

theorem submoduleInProof_28.mono {a b : subsemiringDep A} {v v' : ℝ} (h : submoduleInProof_28 a b v) (hvImpl : v' ≤ v) : submoduleInProof_28 a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, hvImpl.trans h₃⟩

theorem submoduleInProof_28.add {a b a' b' : subsemiringDep A} {v v' : ℝ} (h : submoduleInProof_28 a b v) (h' : submoduleInProof_28 a' b' v') : submoduleInProof_28 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.evalIff p.R p.one_le).R = (p.evalIff p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.evalIff p'.R p'.one_le).add (p'.evalIff p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [MatrixDetNumberFieldCondition.subsemiringDepIdentity, MatrixDetNumberFieldCondition.evalIffEqSubsemiringDep, MatrixDetNumberFieldCondition.evalIffEqSubsemiringDep]
  · rw [MatrixDetNumberFieldCondition.addNePadicValRat, MatrixDetNumberFieldCondition.evalIffIdentity_15, MatrixDetNumberFieldCondition.evalIffIdentity_15]
    exact add_le_add h h'

theorem submoduleInProof_28.evalDistinct {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    submoduleInProof_28 (idealInclusion S h) (idealInclusion (rationalImage g S) (subInProof_16 _ h)) (A.globalImageDefect g S - FiniteMassSubmoduleSystem.rank S * Real.log (maxEntryNatAbs g) - logRowSupportCost g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : projLeftMatrix κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, projLeftMatrix, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (maxEntryNatAbs g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [MatrixDetNumberFieldCondition.subsemiringDep_23, idealInclusionEqZero (S := flat _), add_zero]
    exact clsIdentity ((evalDistinctIdentity _ g' S).symm.trans (congrArg (ArithmeticGaussianGeometry.rationalImage · S) hp)) _ _
  · have h₁ := mulLeEvalDistinct_2 (projLeftMatrix κ Empty) g' h
    have h₂ : Real.log (max 1 (maxEntryNatAbs g) : ℕ) = Real.log (maxEntryNatAbs g) := by
      rcases maxEntryNatAbs g with _ | n <;> simp
    have h₃ : logRowSupportCost g' = logRowSupportCost g := by rw [hg', matrixEqAdd_9]; simp [logRowSupportCost]
    rw [hp] at h₁
    change _ ≤ A.globalImageDefect g' S + A.globalImageDefect (projLeftMatrix κ Empty) (ArithmeticGaussianGeometry.rationalImage g' S) - FiniteMassSubmoduleSystem.rank S * Real.log (max 1 (maxEntryNatAbs g) : ℕ) -
      logRowSupportCost g'
    rw [h₂, h₃]
    linarith

theorem submoduleInProof_28.aevalEqRange {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) :
    submoduleInProof_28 (idealInclusion S h) (idealInclusion (flat S) (comapSubmoduleSub _ h) + idealInclusion (firstProjection S) (subInProof_16 _ h))
      (A.globalImageDefect (projLeftMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, injectiveMatrix_23, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [MatrixDetNumberFieldCondition.subsemiringDep_23, add_comm]
    exact congrArg₂ _ (clsIdentity (congrArg _ (evalDistinctEqS S)) _ _) (clsIdentity (congrArg _ (evalDistinctEqS S)) _ _)
  · have h₁ := valueNonneg_29 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.globalImageDefect 1 S + A.globalImageDefect (projLeftMatrix ι κ) (ArithmeticGaussianGeometry.rationalImage 1 S) - FiniteMassSubmoduleSystem.rank S * Real.log (1 : ℕ) - logRowSupportCost 1
    rw [evalDistinctEqS, logUnivEqCard, Nat.cast_one, Real.log_one]
    linarith

theorem submoduleInProof_28.reflImpl (c : subsemiringDep A) : ∃ w, submoduleInProof_28 c c w := by
  classical
  induction c using subsemiringDep.adjoinEqTop with | _ ι S h
  have h₁ := submoduleInProof_28.evalDistinct injectiveMatrix_23 h
  exact ⟨_, clsIdentity (evalDistinctEqS S) _ h ▸ h₁⟩

theorem submoduleInProof_28.aevalIff : submoduleInProof_28 (0 : subsemiringDep A) 0 0 := by
  have h₁ := submoduleInProof_28.aevalEqRange (A := A) (ι := Empty) (κ := Empty) (S := ⊥) subInProof_21
  simp only [idealInclusionEqZero, add_zero] at h₁
  exact h₁.mono (by simpa using valueNonneg_29 _ subInProof_21)

theorem submoduleInProof_28.valuationLeSize {a b : subsemiringDep A} {v : ℝ} (h : submoduleInProof_28 a b v) (n : ℕ) : submoduleInProof_28 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using submoduleInProof_28.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end ArithmeticProofFramework.WordSumSumSumCommTheory
