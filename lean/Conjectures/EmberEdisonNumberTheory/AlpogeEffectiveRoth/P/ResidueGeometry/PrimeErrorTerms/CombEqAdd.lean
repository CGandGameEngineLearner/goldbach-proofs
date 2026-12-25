module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SpanRangeIndicatorBase
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GramEqDet

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 IsDenseHjTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, IsAdmissibleWindow p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l')
  (T : ∀ l : Λ, SubReadSurjReadData D n η l)
include h hd

omit h hd in
private def matrixNeZero [NeZero p] (h : ParDisjointSpanSpanData p η Λ) (hp : 3 ≤ p) : ExpSymSubmoduleValuationSubringData W n η Λ where
  comb := gramEqDet T
  addIdentity_7 _ a b hE := addIdentity_18 T h hE a b
  spanIdentityEq E t a _ := by
    rw [gramEqDet, gramEqDet, spanIdentity_3]
    exact spanIdentity fun α _ => spanIdentityEq T t _ _
  gram _ a b hE := matrixEqMin_5 T h hE a b
  sub _ i _ hE ha := flatMemGt T h hE i ha
  zMod_5 E a g hE := by
    rw [gramEqDet, spanIdentity_2]
    exact spanIdentity fun α _ => (eqvSpanIdentity T h _).eqv g _ ((iffCardSubmoduleIndep.1 hE).1 α)
  spanEqTop _ _ _ _ _ e := spanIdentity fun α _ => spanIdentityEqOrNeEq T _ (e α)
  mvPolynomialDvdAeval _ a _ _ β χ i e hE ha := updateIdentity T h hE a β χ i e ha
  submoduleZMod_22 E Z κ a ϱ hE ind ha := by
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    exact addIdentity_10 (eqvSpanIdentity T h _).eqv (spanUnivGt T h _ ha) hE ind κ
  mass E a hE := by rw [submoduleIdentityUnivUniqueGt, matrixEqSum_4 T hE h]
  submoduleZMod_40 E Z a hE ind := by
    have x := matrixConditionSubmoduleMatrix hE h (addMemIcc T E fun q => a ((), q))
    have prod := distIdentity_2 ind x.1 (matrixCondition hE.1) (matrixConditionSubmoduleMatrix hE h ((coneInProof_14 T hE h).box _ (addMemIcc T E _) _
      (coneInProof_10 T E))).1 x.2 (submoduleMatrix_3 hE.1) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrix_3 ind.2.1)
    rw [submoduleIdentityUnivUniqueGt, (entropyFiltration_pair_and_orthogonal_of_indep ind).1, ← matrixEqSum_4 T hE h fun q => a ((), q)]
    simpa using prod.2.1
  yMembership _ _ _ _ := GaussianGeometry.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := distIdentity_52 T h hE ind a b hy.2 hy'.2
  pos E Z a y hE hZImpl hy := by
    rw [submoduleIdentityUnivUniqueGt]
    exact matrixNonneg (eqvSpanIdentity T h _) (spanUniv_22 T h _) hE (hy.2.impMono hZImpl)
  moment _ a k hE := integrableLeDoubleFactorial T h hE hp a k
  powDivisibility_3 E E' a ϱ hE hEImpl ha := by
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    simpa using distLeAdd (eqvSpanIdentity T h _).eqv (valuationIffComap.1 (spanUnivGt T h _ ha)) hE hEImpl
  mean _ a hE := (matrixConditionGt T h hE a).1.eNNRealLeBall
  unit _ _ β hE := spanIdentity fun α _ => mulIdentity_97 T _ (β α) ((iffCardSubmoduleIndep.1 hE).1 α)

omit h hd in
private theorem distIdentity_55 [NeZero p] (h : ParDisjointSpanSpanData p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    (matrixNeZero T h hp).polynomialInProof_2 l j E₁ E₂ s = lab ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (zModInfty hE s).1
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 line
  have two : IsUniformLocal fun ω α => ![onePointZMod E₁ E₂ s, onePointZMod_2 E₁ E₂ s] α ω := by
    convert line.comp (uniqueApplySymmApply (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (matrixNeZero T h hp).polynomialInProof_2 l j E₁ E₂ s = gramEqDet T ![onePointZMod E₁ E₂ s, onePointZMod_2 E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, spanUnivIdentity_2 T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, spanEqZero,
    boxEqTop, lab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [finsuppIdentity_3 T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).valueEqZero_21, ← combEqZero T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [finsuppIdentity_3 T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem parMulNonneg [NeZero p] (h : ParDisjointSpanSpanData p η Λ) (hp : 3 ≤ p) : (matrixNeZero T h hp).SubmoduleZModCondition_2 := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have existsToAlgebraIsIntegral : 0 ≤ lo η l := mul_nonneg (by linarith [par.two_le_l]) (by linarith [par.eta_lt])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have hZeroGeIdentity := (T l).zeroGe j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.expBound_2.2.2, par.eta_lt])
  have one : normLeBoundedContinuousFunction ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [normLeBoundedContinuousFunction]
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 (zModInfty hE s).1
  have top := (T l).eqvReflSubmoduleMatrix (j + 1) j.2
  have low := (T l).eqvReflSubmoduleMatrix j j.2.le
  have norm : radius (lab ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * windowMass η := by
    rw [lab, powEqMatrix, matrixEqZero_3 ind (top.isCentered _ h₁) (top.eqv.aevalEqU h₁) (low.eqv.aevalEqU h₂),
      ((T l).matrixEqMul_2 _ j.2 _ h₁).2, ((T l).matrixEqMul_2 _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, valuationIdentity_3, mul_pow, norm, Real.coe_toNNReal _ existsToAlgebraIsIntegral, NNReal.coe_one, mul_one, smul_smul] at hZeroGeIdentity
  simp only [distIdentity_55 T h hp l j hE]
  exact ⟨hZeroGeIdentity.1.trans (by ring), hZeroGeIdentity.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem combEqAdd [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ, 𝒥.SubmoduleZModCondition_2 ∧
    ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨matrixNeZero T ⟨h, hd⟩ (by omega), parMulNonneg T _ _, fun l j E hE => ?_⟩
  simp only [matrixNeZero]
  rw [submoduleIdentityUnivUniqueGt, finsuppIdentity_3 T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end ArithmeticProofFramework.ResidueGeometry
