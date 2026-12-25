module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem pIdentity_17 (p : EuclideanPlane) : recInProof_2 (recInProof_2 p) = p := by
  ext i
  fin_cases i <;> simp [recInProof_2]

theorem finCasesEq_9 (t : ℝ) (p : EuclideanPlane) : recInProof_2 (t • p) = t • recInProof_2 p := by
  ext i
  fin_cases i <;> simp [recInProof_2]

theorem eIdentity_4 (e : mvPolynomialMatrix A) : e.matrixGeneralLinearGroup.matrixGeneralLinearGroup = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => pIdentity_17 (e.d l))

theorem evalIffIdentity_10 (e : mvPolynomialMatrix A) (t : ℝ) : (e.evalIff t).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.evalIff t :=
  congrArg (fun d => { e.evalIff t with d := d }) (funext fun l => finCasesEq_9 t (e.d l))

theorem eqvEq_2 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) : (e.mul f).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.mul f.matrixGeneralLinearGroup := by
  have hd : (e.mul f).matrixGeneralLinearGroup.d = (e.matrixGeneralLinearGroup.mul f.matrixGeneralLinearGroup).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem onePointIdentity_2 (e : mvPolynomialMatrix A) : e.up 0 = e := congrArg (fun w => { e with finsuppStrictBound := w }) (add_zero e.finsuppStrictBound)

theorem eqvInProof_2 (e : mvPolynomialMatrix A) : e.Eqv e := ⟨mvPolynomialMatrix.ZXCondition.reflImpl e, mvPolynomialMatrix.ZXCondition.reflImpl e⟩

theorem eqvInProof {e e' : mvPolynomialMatrix A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqvE {e e' e'' : mvPolynomialMatrix A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqvInProof_11 {e e' : mvPolynomialMatrix A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqvInProof_45 {e e' : mvPolynomialMatrix A} (h : e.Eqv e') : e.matrixGeneralLinearGroup.Eqv e'.matrixGeneralLinearGroup := ⟨h.1.matrixGeneralLinearGroup, h.2.matrixGeneralLinearGroup⟩

theorem eqvInProof_19 {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eqvEEqv {e : mvPolynomialMatrix A} (h : e.MvPolynomialLenData) : e.matrixGeneralLinearGroup.MvPolynomialLenData := eqvE (eqvInProof_45 h) mvPolynomialMatrix.addZeroSumConstZero

theorem leAntisymmMatrixEq (hG : 0 < G) {t t' u u' : mvPolynomialMatrix A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (evalEqZero s t u).ex F G = (evalEqZero s t' u').ex F G :=
  le_antisymm ((matrixInProof_132 ht.1 hu.1).sumLeCard F hG) ((matrixInProof_132 ht.2 hu.2).sumLeCard F hG)

theorem leAntisymmEq (hG : 0 < G) {b b' : κ → mvPolynomialMatrix A} {a a' : ι → mvPolynomialMatrix A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F G = (adjoinIdentity s b' a' m).ex F G :=
  le_antisymm ((matrixComapSubmodule (fun k => (hb k).1) (fun i => (ha i).1) m).sumLeCard F hG)
    ((matrixComapSubmodule (fun k => (hb k).2) (fun i => (ha i).2) m).sumLeCard F hG)

theorem transposeIdentityMatrixEq (hm : ExpMulCondition F F') (t u : mvPolynomialMatrix A) : (evalEqZero s t u.matrixGeneralLinearGroup).ex F G = (evalEqZero s u t.matrixGeneralLinearGroup).ex F' G := by
  rw [← adjoinIdentityIdentity, ← adjoinIdentityIdentity, transposeIdentity hm, Matrix.transpose_one]
  simp only [eIdentity_4]

theorem shiftUnfoldLe (hG : 0 < G) {τ : mvPolynomialMatrix A} (hτ : τ.mvPolynomialInProof_4 F ≤ 0) (u : mvPolynomialMatrix A) :
    (evalEqZero s τ u).ex F G ≤ (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).ex F G := by
  have hCutEqMin : ((evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold kroneckerMapTraceEnd.ex
    split_ifs with h
    · exact zero_le_one
    · rw [kroneckerMapTraceEnd.shiftEqZMod F (evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((zXConditionShift_2 s τ u).sumLeCard F hG).trans ?_
  rw [kroneckerMapTraceEnd.mulIdentity_46]
  exact mul_le_of_le_one_right (kroneckerMapTraceEnd.valueNonneg_16 F G _) hCutEqMin

theorem tendstoFilter_5 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (isHomogeneousEqMatrix 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => filterIff_3.2 (Eventually.of_forall fun _ => hp)

theorem elimDistinctLeAtTop_2 : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : CardMonoCondition C R)

theorem ackMembershipIdentity (c : C) (k : R) : r.matrixGeneralLinearGroup.ackMembership ⟨c, 0⟩ ⟨k, 0⟩ = r.ackMembership ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [PreorderMatrixColTagData.ackMembership, PreorderMatrixColTagData.tagIdentity, Matrix.transpose_one, Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero]

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
