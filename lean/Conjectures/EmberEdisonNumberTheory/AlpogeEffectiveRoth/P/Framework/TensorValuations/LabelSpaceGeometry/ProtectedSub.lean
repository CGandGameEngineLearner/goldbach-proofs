module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedIntegral

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ProjectiveVarietiesCondition_2

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def ProtectedCondition_2 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace ProtectedCondition_2

theorem equivFinSumComp {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (hJImpl : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, MaxConditionCondition H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : ProtectedCondition_2 J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), hJImpl, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : ProtectedCondition_2 J H S T) (hJImpl : J ≤ J') (hH : H ≤ H') : ProtectedCondition_2 J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans hJImpl, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem leMulOfOneLeRightZeroLeOne (h : ProtectedCondition_2 J H S T) (h' : MaxConditionCondition H' T U) : ProtectedCondition_2 J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.logBound_2) h'.logBound_2)⟩⟩

theorem leRfl_5 (h : ProtectedCondition_2 J H S T) (h' : MaxCondition T U) : ProtectedCondition_2 J H S U := by
  simpa using h.leMulOfOneLeRightZeroLeOne (h'.onePos le_rfl)

theorem intermediateFieldGt (h : ProtectedCondition_2 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    ProtectedCondition_2 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(MaxCondition.sub' g fun _ => rfl).leMulOfOneLeRightZeroLeOne (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem integralInProof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, ProtectedCondition_2 (J i) (H i) (S i) (T i)) : ProtectedCondition_2 (∏ i, J i) (∏ i, H i) (integralInProof S) (integralInProof T) := by
  choose n R hn hS hR using h
  refine equivFinSumComp (fun t : ∀ i, Fin (n i) => integralInProof fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨MaxConditionCondition.integralInProof fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [integralInProof, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [integralInProof, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem finrankEqSubmodule (h : ProtectedCondition_2 J H S T) (n : ℕ) : ProtectedCondition_2 (J ^ n) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  simpa [integralIdentity_4] using ProtectedCondition_2.integralInProof (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem kroneckerMapEqTrace {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : ProtectedCondition_2 J H S T) (h' : ProtectedCondition_2 J' H' S' T') :
    ProtectedCondition_2 (J * J') (H * H') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine equivFinSumComp (fun t : Fin n × Fin n' => tensorKroneckerProduct (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.kroneckerMapEqTrace (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [tensorKroneckerProduct, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [tensorKroneckerProduct, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.logBound_2)

variable [Nonempty V]

theorem zXCondition_2 {A : Type} [Fintype A] [DecidableEq A] (h : IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ ProtectedCondition_2 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.existsCardPosCard
  obtain ⟨R, hS, hR⟩ := h.existsSpanUniv
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, expLeY ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => valueNonneg_35 _
  have expInProof_149 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, expLeY ((q : ℚ)⁻¹ • R a), by linarith, equivFinSumComp (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => expLeY ((q : ℚ)⁻¹ • R a)) (fun _ _ => valueNonneg_35 _) (mem_univ a)
    linarith [singleLeSumAbsNonnegLe ((q : ℚ)⁻¹ • R a) x]

theorem matrixIdentity_127 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ ProtectedCondition_2 (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine zXCondition_2 ((IsRationalTensorRestriction.mvPolynomialIdentity S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : IsRationalTensorRestriction (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := IsRationalTensorRestriction.prodGt_7 (fun _ _ => 1) hT
  exact IsRationalTensorRestriction.trans (IsRationalTensorRestriction.sub' (fun _ x => (x, ())) fun x => by simp [tensorKroneckerProduct]) ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace h1)

theorem valuationEqPow (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (hJImpl : (J : ℝ) ≤ Real.exp (η * m))
    (h : IsRationalTensorRestriction (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, ProtectedCondition_2 (K * Real.exp (η * n)) (H ^ n) (tensorPower n S) (tensorPower n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := zXCondition_2 h
  obtain ⟨H₀, memSpanPair, h₀⟩ := matrixIdentity_127 S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le memSpanPair hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := addEqMul_11 l m r S
  have hZImpl : MaxCondition (tensorKroneckerProduct (tensorPower r T) (tensorPower l (tensorPower m T))) (tensorPower (l * m + r) T) :=
    ((ofIsomorphicEquiv_5 _ _).1.trans ((ofIsomorphicEquiv T l m).2.kroneckerMapEqTrace (MaxCondition.reflImpl _))).trans (singleEqMul T _ _).2
  refine ((((h₀.finrankEqSubmodule r).kroneckerMapEqTrace (h₁.finrankEqSubmodule l)).leRfl_5 hZImpl).intermediateFieldGt (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg hJImpl l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end ProtectedCondition_2

end ArithmeticProofFramework.ProjectiveVarietiesCondition_2
