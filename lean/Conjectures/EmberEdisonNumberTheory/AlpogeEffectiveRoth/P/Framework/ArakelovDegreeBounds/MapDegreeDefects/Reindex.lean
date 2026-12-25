module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctElim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open AnalyticOnNhdBallMapsToKroneckerData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem SubNilIsEmptyNilCases.reindexImpl {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.SubNilIsEmptyNilCases ι S a 0 X y)
    (e : ι ≃ κ) (hT : ArithmeticGaussianGeometry.reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.SubNilIsEmptyNilCases κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.cardLeFactorial e
  rwa [hT, hab] at h'

theorem equivBound (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.globalImageDefectENNReal (projLeftMatrix ι κ) S ≤
      A.globalImageDefectENNReal (projLeftMatrix (ι ⊕ μ) (κ ⊕ ν)) (reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace S (directSumSubspace T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [matrixIdentity_368, submatrixIdentity_4, localImageDefectENNReal_blockDiagonal]
  exact le_self_add

theorem SubNilIsEmptyNilCases.addLeX {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.SubNilIsEmptyNilCases (κ ⊕ ν) (directSumSubspace (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.SubNilIsEmptyNilCases (ι ⊕ μ) (directSumSubspace (firstProjection S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.globalImageDefectENNReal (projLeftMatrix ι κ) S + X ≤ X'' ∧ A.SubNilIsEmptyNilCases ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (directSumSubspace S (directSumSubspace T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← flatIdentity (V := T)] at h'
  rw [← elimIdentity_33 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.primesENNRealLeX h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact equivBound S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.reindexImpl (Equiv.sumSumSumComm ι κ μ ν).symm (sIdentity_14 rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def AbsoluteValueCastCondition (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.SubNilIsEmptyNilCases ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.SubNilIsEmptyNilCases κ T b 0 X' y'

namespace AbsoluteValueCastCondition
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.AbsoluteValueCastCondition S a T b d) (hd : d' ≤ d) : A.AbsoluteValueCastCondition S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.AbsoluteValueCastCondition S a T b d) (h' : A.AbsoluteValueCastCondition T b V c d') : A.AbsoluteValueCastCondition S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', hcImpl⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, hcImpl⟩

theorem reindexImpl (e : ι ≃ κ) (hT : reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.AbsoluteValueCastCondition S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.reindexImpl e hT hb⟩

theorem elimInProof : A.AbsoluteValueCastCondition (directSumSubspace (directSumSubspace S T) V) (Sum.elim (Sum.elim a b) c)
    (directSumSubspace S (directSumSubspace T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  reindexImpl (Equiv.sumAssoc ι κ μ) equivIdentity_6 (by rintro ((i | i) | i) <;> rfl)

theorem elimInProof_69 : A.AbsoluteValueCastCondition (directSumSubspace S (directSumSubspace T V)) (Sum.elim a (Sum.elim b c))
    (directSumSubspace (directSumSubspace S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  reindexImpl (Equiv.sumAssoc ι κ μ).symm (sIdentity_14 equivIdentity_6) (by rintro (i | i | i) <;> rfl)

theorem swap : A.AbsoluteValueCastCondition (directSumSubspace S (directSumSubspace T V)) (Sum.elim a (Sum.elim b c))
    (directSumSubspace T (directSumSubspace S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  reindexImpl (toFunElim_3 ι κ μ) sIdentityInlIffEq (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) :
    A.AbsoluteValueCastCondition (directSumSubspace S V) (Sum.elim a c) (directSumSubspace T V) (Sum.elim b c) 0 :=
  reindexImpl (e.sumCongr (Equiv.refl μ)) (by rw [sumCongrIdentity, hT, equivEqS])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : reindexSubspace e S = T) (hb : ∀ i, b (e i) = a i) :
    A.AbsoluteValueCastCondition (directSumSubspace V S) (Sum.elim c a) (directSumSubspace V T) (Sum.elim c b) 0 :=
  reindexImpl ((Equiv.refl μ).sumCongr e) (by rw [sumCongrIdentity, hT, equivEqS])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.AbsoluteValueCastCondition S a S a' (α * FiniteMassSubmoduleSystem.rank S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem evalDistinctElim {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.AbsoluteValueCastCondition (directSumSubspace (rationalImage g S) V) (Sum.elim b c) (directSumSubspace (directSumSubspace S ⊥) V) (Sum.elim (Sum.elim a b) c) (-logRowSupportCost g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.evalDistinctElim hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.AbsoluteValueCastCondition (directSumSubspace (flat Q) V) (Sum.elim 0 c) (directSumSubspace Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := SubNilIsEmptyNilCases.mulGt_3 (directSumSubspace (firstProjection Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.addLeX h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.reindexImpl
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [sumCongrIdentity, equivEqS, sIdentityEq, equivIdentity_14, equivEqS_2]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem elimInProof_3 (Q : A.M.Sub (ι ⊕ κ)) : A.AbsoluteValueCastCondition (directSumSubspace (firstProjection Q) V) (Sum.elim 0 c) (directSumSubspace Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := SubNilIsEmptyNilCases.mulGt_3 (directSumSubspace (ArithmeticGaussianGeometry.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.addLeX hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.reindexImpl
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [sumCongrIdentity, equivEqS, equivEqS_2]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end AbsoluteValueCastCondition

theorem elimEqAdd_2 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.binEntropyInProof (Sum.elim U U') (Sum.elim a a') = A.binEntropyInProof U a + A.binEntropyInProof U' a' := by
  simp [binEntropyInProof, Fintype.sum_sum_type]

theorem sumCompBinEntropyEq (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.binEntropyInProof (U ∘ e) (a ∘ e) = A.binEntropyInProof U a :=
  e.sum_comp fun j => a j * FiniteMassSubmoduleSystem.rank (U j) + Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j))

theorem binEntropyEqZero_2 (a : ι → ℝ) : A.binEntropyInProof (fun _ => ⊥) a = 0 := by
  simp [binEntropyInProof, FiniteMassSubmoduleSystem.rank_bot]

theorem binEntropyEqZero [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.binEntropyInProof U a = 0 := by
  simp [binEntropyInProof]

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
