module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.TX
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace WordFromColsTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ArakelovDegree A)
  {a : ℝ} {X X' : submoduleAddSubmonoid A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ}

def integralIdentity (X : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) (J : ℕ) : ℝ := d.rationalMapDegreeDefect (X.S J) (t J)

def FullImpl (X : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem MatrixFilterCondition.submoduleMembership_2 (h : MatrixFilterCondition a X' t' X t) (full : FullImpl X' t') : FullImpl X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem subEqCard (A : ArithmeticGaussianGeometry) (ρ : Type) [Fintype ρ] : FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one]

theorem MatrixFilterCondition.integralIdentityGt_2 (h : MatrixFilterCondition a X' t' X t) (full : FullImpl X' t') :
    FilterCondition_4 σ (integralIdentity d X' t') fun J => integralIdentity d X t J + Fintype.card ρ * a * σ.u J := by
  have algebraicNumbersIffAdjoin := h.submoduleMembership_2 full
  obtain ⟨g, n, h⟩ := h
  refine .aInProof (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, algebraicNumbersIffAdjoin, n ε hε, (X.cardGt_2.add X'.cardGt_2).logBound_25 hε] with J h full algebraicNumbersIffAdjoin n lamBinEntropy
  have := d.optionEquivLeftEqZero (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (comapSubmoduleIff_3.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_8, arithmeticActionIdentity, (h x hx).2, sub_self])
    (full.trans algebraicNumbersIffAdjoin.symm)
  rw [algebraicNumbersIffAdjoin, subEqCard, Real.log_exp] at this
  unfold integralIdentity
  linarith

theorem MatrixFilterCondition.limBound (h : MatrixFilterCondition a X' t' X t) (full : FullImpl X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => integralIdentity d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => integralIdentity d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.integralIdentityGt_2 d full).limBound h' (by simpa only [add_div] using h''.add (tendstoGtMul_2 σ _))

theorem MatrixFilterCondition.integralIdentity_7 (h : MatrixFilterCondition 0 X' t' X t) (full : FullImpl X' t') : FilterCondition_4 σ (integralIdentity d X' t') (integralIdentity d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.integralIdentityGt_2 d full

theorem integralIdentityGt {s : X'.matrixSymplecticGroup ρ'} (w : X'.matrixSymplecticGroup ρ) (full : FullImpl X t) (algebraicNumbersIffAdjoin : FullImpl X' s) :
    FilterCondition_4 σ (fun J => integralIdentity d X t J + integralIdentity d X' s J) (integralIdentity d (X.xGtFromCols X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, algebraicNumbersIffAdjoin, (X.cardGt_2.add X'.cardGt_2).logBound_25 hε] with J full algebraicNumbersIffAdjoin lamBinEntropy
  have := d.triImpl (X.word J) (X'.word J) (w J) full algebraicNumbersIffAdjoin
  unfold integralIdentity
  linarith

theorem submoduleSystemSubEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.IsStepGenerated S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.rationalMapDegreeDefect S' t' = d.rationalMapDegreeDefect S t := by
  have key : ∀ z : ι → A.M.W, arithmeticAction A.M.W (reindexMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) fun k i h => by simp [reindexMatrix, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = reindexSubspace e S := aEqB fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatrixIdentity_6 e (Equiv.refl ρ) hS]

theorem fullTop (φ : ℝ) : FullImpl (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixInProof_241, smulMemMapSmulEq (expPos_2 _ _).ne'.isUnit, SubmoduleSystem.Sub.matrixEqS]

theorem tendstoGtIntegralIdentity_2 (φ : ℝ) :
    Tendsto (fun J => integralIdentity d (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendstoGtLog_9 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := expPos_2 (σ.u J) (-φ)
  rw [integralIdentity, matrixInProof_241, d.addIdentity_31 subInProof_24 _ pos.ne', d.matrixEqZero_11 subInProof_24, SubmoduleSystem.Sub.matrixEqS, subEqCard, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem MatrixFilterCondition.belowMax (t : X.matrixSymplecticGroup ρ) (ϑ sumSubtypeAddSumSubtype : ℝ) :
    MatrixFilterCondition (sumSubtypeAddSumSubtype - ϑ) X (fun J => expInProof_19 (σ.u J) sumSubtypeAddSumSubtype • t J) X fun J => expInProof_19 (σ.u J) ϑ • t J :=
  .squareAlt ((expGt_9 σ sumSubtypeAddSumSubtype).mul (expGt_7 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (expPos_2 _ _).ne']

theorem topMatrix_2 (φ φ' : ℝ) : MatrixFilterCondition (φ - φ') (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ') (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) := by
  classical
  exact (MatrixFilterCondition.belowMax (X := submoduleAddSubmonoid.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem FilterExpCondition.topMatrix {c : ℝ} (h : FilterExpCondition σ c t) : MatrixFilterCondition 0 X t (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ (-c)) := by
  refine ⟨_, (h.smul (expGt_7 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [arithmeticActionIdentity_34, actIdentity, smul_smul, mul_inv_cancel₀ (expPos_2 _ _).ne', one_smul]

theorem tendstoGtIntegralIdentity_3 {φ φ' : ℝ} (h : MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) X t)
    (h' : MatrixFilterCondition 0 X t (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ')) :
    Tendsto (fun J => integralIdentity d X t J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => integralIdentity d X t J / σ.u J)) :=
  tendstoGt_20 (h.integralIdentity_7 d (fullTop φ)) (h'.integralIdentity_7 d (h.submoduleMembership_2 (fullTop φ)))
    (tendstoGtIntegralIdentity_2 d φ) (tendstoGtIntegralIdentity_2 d φ')

end WordFromColsTheory
end ArithmeticProofFramework
