module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev mvPolynomialDvdAeval {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev wittVector_3 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem submoduleSystemIdentity_44 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥) :
    (directSumSubspace (S ⊓ SubmoduleSystem.Sub.comap t ⊥) S').map (mvPolynomialDvdAeval (-g)) = directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, arithmeticAction A.M.W t' b = arithmeticAction A.M.W t (arithmeticAction A.M.W g b) := fun b hb => by
    have := subIff_3.1 (submoduleSystemIffArithmeticAction.1 (h₂ hb))
    rwa [arithmeticActionIdentity_8, arithmeticActionIdentity, sub_eq_zero] at this
  refine aEqB fun y => ?_
  simp only [specIffTop, iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_3, arithmeticActionEqElim_2, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero,
    arithmeticActionIdentity_11, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change arithmeticAction A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + arithmeticAction A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change arithmeticAction A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem cardBound_68 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : StepLogCondition_2 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMapDegreeDefect S' t' ≤ d.rationalMapDegreeDefect S t + 2 * lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := submoduleSystemDirectSumSubmodules (submoduleSystemSub_6 hS t) hS'
  have plus := d.matrixEqSubmoduleSystem hS hS' t t' h₃.le
  have hHSIdentity_5 := fromColsEqSubmoduleSystem d hS hS' t t' h₃.ge
  have cut := matrixLeCard d (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * mvPolynomialDvdAeval (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := mulEqSub_3 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := mvPolynomialDvdAeval (-g)) fun x hx => by
    have h₀ := subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx.2)
    rw [snd, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add] at h₀
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionEqElim_2, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have evalDistinct := cardBound_107 d hK (g := mvPolynomialDvdAeval (-g)) (s := mvPolynomialDvdAeval g)
    (by simp [fromBlocks_multiply])
    (fromBlocksInProof_3 matrixInProof_246 (fun k i => by simpa using hg k i) matrixInProof_303 matrixInProof_246)
  rw [snd, fromColsEqZero d (submoduleSystemSub_6 hS t) hS', submoduleSystemIdentity_44 h₁ h₂] at mul
  rw [Fintype.card_sum] at evalDistinct
  linarith

theorem optionEquivLeftEqZero (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : StepLogCondition_2 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMapDegreeDefect S' t' ≤ d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log N +
      3 * lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, hxNImpl, hgx⟩ := valuePos_66 hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := cardBound_68 d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (fromColsInProof (matrixSmulApply hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((matrixLeS _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [smulMemMapSmulEq hx.ne'.isUnit, h₃])
  rw [d.addIdentity_31 hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' hxNImpl) (FiniteMassSubmoduleSystem.valueNonneg_5 (M := A.M) (S.map t))
  have := valueNonneg_22 (Fintype.card ι + Fintype.card ι')
  linarith

theorem triImpl (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rationalMapDegreeDefect S t₁ + d.rationalMapDegreeDefect S' t₂ - lamBinEntropy (Fintype.card ι + Fintype.card ι') ≤
      d.rationalMapDegreeDefect (directSumSubspace S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := submoduleSystemSub_6 hS' t₂
  have gEqInl : (directSumSubspace S S').map (fromBlocks t₁ t₃ 0 t₂) = directSumSubspace ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨xMemSub _, xMemSub _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ xMemSub _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arithmeticAction A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ xMemSub _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [arithmeticActionEqElim_2, arithmeticActionEqZero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, elimEqX]
  have hkerImpl : directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t₂ ⊥) :=
    aEqB fun x => by
      simp only [iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, and_assoc]
  have top : d.rationalMapDegreeDefect (directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.rationalMapDegreeDefect (directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← fromRowsIdentity_3 d (κ' := κ') (submoduleSystemDirectSumSubmodules hS hK) (fromCols t₁ t₃)]
    refine d.huSubmoduleSystemEq (submoduleSystemDirectSumSubmodules hS hK) fun x hx => ?_
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, arithmeticActionEqElim_2, arithmeticActionEqElim, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqZero,
      subIff_3.1 (submoduleSystemIffArithmeticAction.1 (directSumSubmodulesIffInl.1 hx).2.2), add_zero, sub_self]
  have mul := d.submoduleSystemEqSub_2 (submoduleSystemDirectSumSubmodules hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matrixEqSubmoduleSystem hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := fromColsLeCard d (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hkerImpl, top, gEqInl, fromColsEqZero d subInProof_24 subInProof_24, fromColsIdentity d hS hS'] at mul
  linarith

theorem submoduleSystemIdentity_47 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t (x • t')) ⊥).map (wittVector_3 ι ι' x) =
      directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * wittVector_3 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← comapEqV, comapSubmoduleIdentity_2, directSumSubmodulesIdentity_6, smulMemMapSmulEq hx.isUnit, SubmoduleSystem.Sub.matrixEqS,
    SubmoduleSystem.Sub.matrixEqS]

theorem aevalEqPolynomial_2 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t (x • t')) ≤ d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t t') +
      FiniteMassSubmoduleSystem.rank S' * Real.log |(x : ℝ)| + lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hS') (fromCols t t')
  have plus := d.matrixEqSubmoduleSystem hS hS' t t' h
  have hHSIdentity_6 := d.matrixEqSubmoduleSystem hS hS' t (x • t') ((matrixLeS _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * wittVector_3 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := mulEqSub_3 d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := wittVector_3 ι ι' x⁻¹) fun y hy => by
    have h₀ := subIff_3.1 (submoduleSystemIffArithmeticAction.1 hy.2)
    rw [snd, actIdentity, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionEqElim_2, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := submoduleSystemIdentity_47 (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have evalDistinct := cardBound_107 d hK (g := wittVector_3 ι ι' x⁻¹) (s := wittVector_3 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (fromBlocksInProof_3 matrixInProof_246 matrixInProof_303 matrixInProof_303 (fromColsInProof (matrixSmulApply matrixInProof_246 _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have logLePow : FiniteMassSubmoduleSystem.rank (M := A.M) ((directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ FiniteMassSubmoduleSystem.rank S' := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right logLePow (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.addIdentity_31 hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at evalDistinct
  linarith

theorem wittVectorEqLog [DecidableEq ι] [DecidableEq ι'] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {x : ℚ} (hx : x ≠ 0) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (wittVector_3 ι ι' x) =
      FiniteMassSubmoduleSystem.rank S' * Real.log |(x : ℝ)| := by
  rw [d.matrixEqAdd_5 hS hS', d.addIdentity_31 hS' _ hx, d.matrixEqZero_11 hS, d.matrixEqZero_11 hS', SubmoduleSystem.Sub.matrixEqS, zero_add, zero_add]

theorem matrixIdentity_171 [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t (x • t')) +
        d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t t') +
        d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteMassSubmoduleSystem.rank (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have fueterPolyaConjectureStatement := d.submoduleSystemEqSub_2 (submoduleSystemDirectSumSubmodules hS hS') (fromCols t t') (wittVector_3 ι ι' x)
  have sumEqMul := d.submoduleSystemEqSub_2 (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (wittVector_3 ι ι' x)
  have hkerImpl : (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t (x • t')) ⊥) ⊓
      SubmoduleSystem.Sub.comap (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = directSumSubspace ⊥ (S' ⊓ SubmoduleSystem.Sub.comap t' ⊥) :=
    aEqB fun y => by
      simp only [iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, add_zero, actIdentity]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at fueterPolyaConjectureStatement sumEqMul
  rw [directSumSubmodulesIdentity_6, smulMemMapSmulEq hx.isUnit, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, wittVectorEqLog d hS hS' hx] at fueterPolyaConjectureStatement
  rw [hkerImpl, submoduleSystemIdentity_47 t t' hx, wittVectorEqLog d subInProof_21 (submoduleSystemSub_6 hS' t') hx] at sumEqMul
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t' S'] at fueterPolyaConjectureStatement
  linarith

end FromColsCardSumTheory
end ArithmeticProofFramework
