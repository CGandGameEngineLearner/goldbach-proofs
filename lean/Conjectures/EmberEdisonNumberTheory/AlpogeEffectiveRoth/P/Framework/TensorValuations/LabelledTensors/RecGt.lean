module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.AsIdealEqP
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.MatrixEqAeval

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem PolynomialCoeffCondition.sumIdentity_141 (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, PolynomialCoeffCondition A e S T → tensorPower n S = ∑ j, applyTensorMaps (B j) (tensorPower n T) := by
  refine ⟨ProdIteEqNatDegreeProdLeTheory.asIdealEqP A, fun n => ⟨fun j v a b => (if v = o then (ProdIteEqNatDegreeProdLeTheory.zeroLocusNeEval j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (ProdIteEqNatDegreeProdLeTheory.existsIdealMvPolynomial j), fun j v hvImpl a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right hvImpl, ha, Polynomial.eval_C, one_mul]
  · simp only [ProdIteEqNatDegreeProdLeTheory.evalGt_10 h n x, Finset.sum_apply, ProdIteEqNatDegreeProdLeTheory.mulIdentity_307]

theorem TensorValuation.valueNonnegPolynomialLe {P : Type} (F : TensorValuation P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : PolynomialCoeffCondition A e S T) (y : V → P) : F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.const S y fun u => hV.elim u, F.const T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.valueNonneg_3 _
  obtain ⟨D, hD⟩ := PolynomialCoeffCondition.sumIdentity_141 A e o
  refine ProdIteEqNatDegreeProdLeTheory.aLeB_9 D (F.valueNonneg_17 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.infinitePlaceLeLogHeight (fun j => applyTensorMaps (B j) (tensorPower n T)) y (s := F.val (labelledTensor (tensorPower n T) y))
    (fun j _ => F.finrankBound ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ valueNeZero_8 hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def recGt {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem recGtIdentity [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        PolynomialCoeffCondition A e (recGt S q c T) (tensorKroneckerProduct T (equalityTensor (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨ProdIteEqNatDegreeProdLeTheory.prodIteMemEq (insert q S) (ProdIteEqNatDegreeProdLeTheory.matrixEqAeval _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v hvImpl a b => ite_eq_right hvImpl, fun T hT x i hi => ?_⟩
  rw [ProdIteEqNatDegreeProdLeTheory.sumMulSumOfInjective (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [recGt, h0]
  · rw [ProdIteEqNatDegreeProdLeTheory.cardEqPow_3 hq hs c x (hT _ h0) rfl hi]
    simp only [recGt, ite_mul, one_mul, zero_mul]

private def neOfMemOfNotMem {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem polynomialBound_48 {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : neOfMemOfNotMem S q c T ≠ 0) :
    F.val (labelledTensor (neOfMemOfNotMem S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (labelledTensor T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := recGtIdentity (Fintype.card M) S hS q hq fun v a => e (c v a)
  have hdegImpl := F.valueNonnegPolynomialLe (hA T fun x hx u hu v hvImpl => congrArg e (hc x hx u hu v hvImpl)) y
  have hres : IsRationalTensorRestriction (tensorKroneckerProduct (neOfMemOfNotMem S q c T) (equalityTensor (A := M) S)) (recGt S q (fun v a => e (c v a)) T) := by
    refine IsRationalTensorRestriction.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v hvImpl => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem hvImpl hq)]
    simp only [tensorKroneckerProduct, neOfMemOfNotMem, equalityTensor, recGt, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.finrankBound hres y
  have h2 := F.mulLeMax T (equalityTensor (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (neIffArbitrary S), F.logCard_2] at h1
  rw [F.logCard_2, Fintype.card_fin] at h2
  exact h1.trans (hdegImpl.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem prodIteZeroFunextIffGt_2 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : tensorPower n (neOfMemOfNotMem S q c T) z =
      neOfMemOfNotMem S q (fun v a i => c v (a i)) (tensorPower n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [neOfMemOfNotMem, tensorPower, Fintype.prod_ite_zero, funext_iff, h]

private theorem logBound_335 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem polynomialBound_27 {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : neOfMemOfNotMem S q c T ≠ 0) :
    F.val (labelledTensor (neOfMemOfNotMem S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (labelledTensor T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine ProdIteEqNatDegreeProdLeTheory.aLeB_2 (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : IsRationalTensorRestriction (tensorPower n (neOfMemOfNotMem S q c T)) (neOfMemOfNotMem S q (fun v a i => c v (a i)) (tensorPower n T)) :=
    IsRationalTensorRestriction.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (prodIteZeroFunextIffGt_2 S q c T n)
  have hcnImpl : ∀ x, tensorPower n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v hvImpl => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hvImpl
  have h1 := polynomialBound_48 F (tensorPower n T) y hS hcnImpl hq (hres.lamNeZero (valueNeZero_8 h0 n))
  have h2 := F.finrankBound hres y
  have h3 := mul_le_mul_of_nonneg_left (logBound_335 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.valueNonneg_17 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem TensorValuation.polynomialBound {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (labelledTensor (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (labelledTensor T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (labelledTensor (neOfMemOfNotMem S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.isEmptyOrNonemptyZeroDivLe fun _ ⟨v, hvImpl⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hvImpl⟩
  have hLogNonneg_2 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : neOfMemOfNotMem S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.valueNonneg_3 _) hLogNonneg_2
  by_cases hq : q ∈ S
  · refine (F.finrankBound (IsRationalTensorRestriction.intermediateFieldGt (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right hLogNonneg_2)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [neOfMemOfNotMem, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := polynomialBound_27 F T y hS hc hq h0
    linarith

end ArithmeticProofFramework
