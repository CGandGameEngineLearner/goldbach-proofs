module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FinrankBoundIffToSubring
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.SubProtected

@[expose] public section

open Finset

namespace ArithmeticProofFramework.OrderDual

open MulUnusedSectionVarsTheory (Cone DerivationConstLinOrdCases matrixInProof_26 ProjectiveVarietiesCondition_2 submoduleAddSubmonoid coneCard)

theorem mulIdentity_854 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.valuationLePow _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.mvPolynomialIffHyperfilter {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.mprInProof p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have existsSmall := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have hENNRealGt : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have hOneBound_24 := mul_le_mul_of_nonneg_left hENNRealGt (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : MemConstMaxMaxData}

noncomputable def ν (O : MemConstMaxMaxData) (B : (∀ v, Y v) → ℚ) (U : DerivationConstLinOrdCases ℚ V) : ℝ :=
  (sInf {J : ℕ | MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem dimBound_7 {U : DerivationConstLinOrdCases ℚ V} {J : ℕ} (h : MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem existsUnivSInfMem (hB : Integral B) (h0 : B ≠ 0) (U : DerivationConstLinOrdCases ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)})
    ⟨_, MemExpCondition.zXCondition_2 ((integralInProof_2 _).kroneckerMapEqTrace hB) (SpaceAnalyticAtCondition.MvPolynomialSubmoduleSubgroupData.card U.f h0)⟩⟩

theorem monoRBound (hB : Integral B) (h0 : B ≠ 0) : ProjectiveVarietiesCondition_2 (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := existsUnivSInfMem (O := O) hB h0 U
    exact e ▸ dimBound_7 (hU.inlLeRfl_2 ((integralInProof_2 _).kroneckerMapEqTrace hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := existsUnivSInfMem (O := O) hB h0 (matrixInProof_26 F)
    obtain ⟨J', e', hG⟩ := existsUnivSInfMem (O := O) hB h0 (matrixInProof_26 G)
    rw [e, e', ← Nat.cast_add]
    exact dimBound_7 (existsIntegralCondition hB h0 hF hG)
  zero A _ := le_antisymm
    ((dimBound_7 (J := 0) (MemExpCondition.zXCondition_2 ((integralInProof_2 _).kroneckerMapEqTrace hB) (longMap _).finrankBound)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem backSmul {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : MemExpCondition O S T) (h' : MemExpCondition O (tensorKroneckerProduct T U) B) : MemExpCondition O (tensorKroneckerProduct S U) B := by
  obtain ⟨q, hq, hU⟩ := cNeNatAbs U
  have back := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.kroneckerMapEqTrace _ hU).trans hB (h'.inlLeRfl_2 hB ((IsRationalTensorRestriction.reflImpl T).kroneckerMapEqTrace (IsRationalTensorRestriction.smul _ U)))).inlLeRfl_2 hB ((IsRationalTensorRestriction.reflImpl S).kroneckerMapEqTrace back)

def orderDualInProof_2 (O : MemConstMaxMaxData) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × DerivationConstLinOrdCases ℚ V × ℝ × DerivationConstLinOrdCases ℚ V) :=
  {r | ∃ S T : DerivationConstLinOrdCases ℚ V, MemExpCondition O S.f T.f ∧ r = (1, S, 1, T)}

theorem mulBoundInProof_140 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ orderDualInProof_2 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := existsUnivSInfMem (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact dimBound_7 (backSmul ((integralInProof_2 _).kroneckerMapEqTrace hB) h hU)

theorem matrixBound_168 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : DerivationConstLinOrdCases ℚ V) :
    ν O (tensorPower (m + 1) T) (matrixInProof_26 (tensorPower (m + 1) S) * (matrixInProof_26 T * W)) ≤ ν O (tensorPower m T) (matrixInProof_26 (tensorPower m S) * (matrixInProof_26 S * W)) := by
  obtain ⟨J, e, h⟩ := existsUnivSInfMem (O := O) (hT.finrankEqSubmodule m) (valueNeZero_8 h0 m) (matrixInProof_26 (tensorPower m S) * (matrixInProof_26 S * W))
  have hint := (integralInProof_2 (A := Fin J) univ).kroneckerMapEqTrace (hT.finrankEqSubmodule (m + 1))
  rw [e]
  refine dimBound_7 (((h.kroneckerMapEqTrace T hT).zXCondition_5 hint ?_).inlLeRfl_2 hint ?_)
  · exact (ofIsomorphicEquiv_4 ..).1.finrankBound.trans ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace
      (((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace (singleIdentity_10 T).2.finrankBound).trans (singleEqMul T m 1).2.finrankBound))
  · refine IsRationalTensorRestriction.sub' (S := tensorKroneckerProduct (tensorPower (m + 1) S) (tensorKroneckerProduct T W.f)) (T := tensorKroneckerProduct (tensorKroneckerProduct (tensorPower m S) (tensorKroneckerProduct S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [tensorKroneckerProduct, tensorPower, Fin.prod_univ_succ, Fin.tail]
    ring

theorem existsExpMatrix {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬MemExpCondition O S T) :
    ∃ φ : DerivationConstLinOrdCases ℚ V → ℝ, submoduleAddSubmonoid φ ∧ φ (matrixInProof_26 T) < φ (matrixInProof_26 S) ∧ ∀ S' T' : DerivationConstLinOrdCases ℚ V, MemExpCondition O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, hfarImpl⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬MemExpCondition O (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T)) := by
    by_contra! hcon
    exact h (MemExpCondition.univValueNonneg hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => monoRBound (O := O) (hT.finrankEqSubmodule m) (valueNeZero_8 h0 m)
  have hC := (coneCard (K := ℚ) (V := V)).aevalEqRange (orderDualInProof_2 O V)
  obtain ⟨f, hf, f1, hR⟩ := mulIdentity_854 hC (matrixInProof_26 S) (matrixInProof_26 T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (tensorPower m T) (matrixInProof_26 (tensorPower m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, mulBoundInProof_140 (hT.finrankEqSubmodule m) (valueNeZero_8 h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, hJImpl⟩ := existsUnivSInfMem (O := O) (hT.finrankEqSubmodule (m + 1)) (valueNeZero_8 h0 _) (matrixInProof_26 (tensorPower (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, coneCard.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => hfarImpl _ J m.succ_pos hc hJImpl)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (matrixBound_168 S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := ProjectiveVarietiesCondition_2.aevalIdentity_2 hf.1 f1 (insert (Real.exp η, matrixInProof_26 T, 1, matrixInProof_26 S) (orderDualInProof_2 O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.logBound_2 T t ht
  have h2 : Real.exp η * φ (matrixInProof_26 T) ≤ 1 * φ (matrixInProof_26 S) := H _ (.inl rfl)
  nlinarith

theorem logIdentity_14 {φ : DerivationConstLinOrdCases ℚ V → ℝ} (hφ : submoduleAddSubmonoid φ) (hmodImpl : ∀ S T : DerivationConstLinOrdCases ℚ V, MemExpCondition O S.f T.f → φ S ≤ φ T) :
    ∃ F : TensorValuation V, F.distLeAdd O ∧ ∀ x : LabelledTensor V, F.val x = Real.log (φ (matrixInProof_26 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensorValuation.logIdentity_8 hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.const S y fun v => isEmptyElim v, F.const T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.logBound_2 _ t ht)) (hmodImpl _ _ (h.push y))

theorem h0Push {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.distLeAdd O → F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) : MemExpCondition O S T := by
  by_contra hcon
  have h0Impl := pushNeZero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, hmodImpl⟩ := existsExpMatrix (O := O) (S := push id S) (hT.push id) h0Impl fun H =>
    hcon ((H.zXCondition_5 hT (SpaceAnalyticAtCondition.pushInProof_9 T)).inlLeRfl_2 hT (SpaceAnalyticAtCondition.pushInProof_6 S))
  obtain ⟨F, hF, hvalImpl⟩ := logIdentity_14 hφ hmodImpl
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0Impl
  have hle := h F hF
  rw [hvalImpl, hvalImpl] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.logBound_2 _ t ht)) hlt))

end ArithmeticProofFramework.OrderDual
