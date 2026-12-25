module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.SumLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.AsIdealEqP

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def logInProof_108 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (polynomialInProof_19 A t x).coeff k

private theorem logEqCoeff (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    logInProof_108 A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [logInProof_108, polynomialInProof_19, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem polynomialBound_41 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (labelledTensor (logInProof_108 A k t) y) ≤ F.val (labelledTensor t y) + F.g y * Real.log (N + 1) := by
  have differentiableOnEqExp : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.valueNonneg_17 y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.const _ y fun u => hV.elim u, F.const t y fun u => hV.elim u]
    simpa using differentiableOnEqExp
  by_cases h0 : logInProof_108 A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.valueNonneg_3 _) differentiableOnEqExp
  have hsum : logInProof_108 A k t = ∑ j : Fin (N + 1), (ProdIteEqNatDegreeProdLeTheory.zeroLocusNeEval j).coeff k •
      applyTensorMaps (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (ProdIteEqNatDegreeProdLeTheory.existsIdealMvPolynomial j)) t := funext fun x => by
    have hdegImpl : (polynomialInProof_19 A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [logInProof_108, ProdIteEqNatDegreeProdLeTheory.coeffIdentity_36 _ hdegImpl, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (ProdIteEqNatDegreeProdLeTheory.evalIdentity_109 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.infinitePlaceLeLogHeight _ y (s := F.val (labelledTensor t y)) (fun j _ => F.finrankBound ((IsRationalTensorRestriction.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (hG0Impl : 0 < G)
include hG hG0Impl

private theorem ExpPolynomialCondition.logInProof_108 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : ExpPolynomialCondition F ℓ G y T r) :
    ExpPolynomialCondition F ℓ G y (logInProof_108 A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map hG0Impl (FlatRealization.logInProof_108 A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.padicNormSumLe _ (logEqCoeff A k t)) fun t => ?_).mono hG0Impl (by simp)
  · simp only [logEqCoeff, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (polynomialBound_41 A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem ExpPolynomialCondition.rBound_12 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CastRingHomCondition A e S T) (h0 : S ≠ 0)
    (h : ExpPolynomialCondition F ℓ G y T r) : isAlgClosedIsLocalRing F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine aLeB_8 (C := G) (n := D) fun n _ => ExpPolynomialCondition.mulLeR hG0Impl ?_ h0
  have hn := (h.finrankEqSubmodule hG0Impl n).logInProof_108 hG hG0Impl (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.finrankEqSubmodule n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG hG0Impl in
theorem CastRingHomCondition.existsPolynomial_3 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CastRingHomCondition A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, CastRingHomCondition B e (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, polynomialIff_2.2 fun x => ?_⟩
  obtain ⟨q, hq, hq0Impl⟩ := polynomialIff_2.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [hq0Impl, tensorKroneckerProduct]⟩
  rw [← mul_assoc, ← hq, polynomialInProof_19, polynomialInProof_19, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, hvImpl⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [hvImpl]), zero_mul]
  · simp [tensorKroneckerProduct, mul_assoc]

end ArithmeticProofFramework.FlatRealization
