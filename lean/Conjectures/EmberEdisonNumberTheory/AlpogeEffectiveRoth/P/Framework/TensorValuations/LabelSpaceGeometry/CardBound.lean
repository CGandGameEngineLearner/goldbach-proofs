module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedIntegral

@[expose] public section

open Finset

namespace ArithmeticProofFramework.OrderDual

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem longMap [Nonempty V] (T : (∀ v, Y v) → ℚ) : MaxCondition (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [applyTensorMaps]⟩

theorem orderDualSumIdentity {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ} {T : ι → (∀ v, Y v) → ℚ}
    (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h : ∀ i, MaxCondition (S i) (T i)) :
    MaxCondition (∑ i, S i) (∑ i, T i) := by
  refine (MaxCondition.orderDualInProof (W := fun _ => Y) h).trans
    (MaxCondition.intermediateFieldGt (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [sumIdentity_60, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have htermImpl : sigmaInProof_3 (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold sigmaInProof_3
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [htermImpl]
  by_cases h0 : T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem accGtMul {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : CardAccCondition θ acc J H S T) (φ : ι → (∀ v, X' v) → ∀ v, X v)
    (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i)) (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, MaxCondition Q T → MaxCondition (∑ i, fun x => Q (φ i x) * m i x) T') :
    CardAccCondition θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, W, hJImpl, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) (b : ℝ) (x : ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x) * m i x| ≤ b * M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x) * m i x, c, fun x => ∑ i, W (φ i x) * w i x, hJImpl,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, hMvPolynomialDivisibility, hZImpl⟩ := (hR k).1
    refine ⟨q, hq, hMvPolynomialDivisibility.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans hMvPolynomialDivisibility) hM1), ?_⟩
    convert hres _ hZImpl using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.logBound_2) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]

def expIntegral {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem addEqExpIntegral (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    tensorPower n (S + R) = ∑ s : Finset (Fin n), fun x => expIntegral s S x * expIntegral sᶜ R x := by
  funext x
  simp only [tensorPower, expIntegral, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _

theorem integralExpIntegral {n : ℕ} (s : Finset (Fin n)) {R : (∀ v, X v) → ℚ} (hR : Integral R) :
    Integral (expIntegral s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [expIntegral, hr]⟩

theorem expIntegralLeExp (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(expIntegral sᶜ R x : ℝ)| ≤ Real.exp (expLeY R * n) := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) fun i => |(R fun v => x v i : ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [expIntegral, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [singleLeSumAbsNonnegLe R fun v => x v i, Real.add_one_le_exp (expLeY R)]

def OrderDualCondition (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem OrderDualCondition.univFilter_45 {T R : (∀ v, X v) → ℚ} (h : OrderDualCondition T R) {n : ℕ} {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, MaxCondition (Q s) fun x => expIntegral s T x * expIntegral sᶜ R x) : MaxCondition (∑ s, Q s) (tensorPower n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [addEqExpIntegral]
  refine orderDualSumIdentity (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v

theorem expIntegralIdentity {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    expIntegral (univ.map a) S x = tensorPower k S fun v j => x v (a j) := prod_map ..

theorem expIntegralGt {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : MaxCondition Q (tensorPower k T)) :
    MaxCondition (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * expIntegral (univ.map a)ᶜ R x)
      fun x => expIntegral (univ.map a) T x * expIntegral (univ.map a)ᶜ R x := by
  refine (MaxCondition.sub' (T := tensorKroneckerProduct Q (expIntegral (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.kroneckerMapEqTrace (MaxCondition.reflImpl _)).trans (MaxCondition.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [expIntegralIdentity, tensorKroneckerProduct]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi

def cardBound_2 (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => expIntegral s S x * if s.card = k then expIntegral sᶜ R x else 0

theorem addEqCardBound (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    tensorPower n (S + R) x = ∑ k : Fin (n + 1), cardBound_2 n k S R x := by
  simp only [addEqExpIntegral, cardBound_2, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card < n + 1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]

theorem OrderDualCondition.accExp [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : OrderDualCondition T R) (hR : Integral R) {n k : ℕ}
    (hk : k ≤ n) {θ acc J H : ℝ} (hA : CardAccCondition θ acc J H (tensorPower k S) (tensorPower k T)) :
    CardAccCondition θ (acc * Real.exp (expLeY R * n)) J (H * Real.exp (expLeY R * n)) (cardBound_2 n k S R) (tensorPower n (T + R)) := by
  have ha : ∀ s : Finset (Fin n), ∃ a : Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs : s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := accGtMul (T' := tensorPower n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then expIntegral sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (valueNonneg_35 R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (expIntegralLeExp n R x)) fun Q hQ => h.univFilter_45 fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← expIntegralIdentity, ha s hs]
    · simp
  · split_ifs
    exacts [integralExpIntegral _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs : s.card = k
    · simpa only [ha s hs, hs, ite_true] using expIntegralGt (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact longMap _

theorem cardInProof_56 [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (k : ℕ) (θ : ℝ) : CardAccCondition θ 0 (Fintype.card (∀ v, X v)) (expLeY T ^ k) S (tensorPower k T) := by
  classical
  have honeImpl : MaxConditionCondition (expLeY T ^ k) (tensorPower 0 T) (tensorPower k T) := MaxConditionCondition.existsEqAddOfLeNeIff hT h0 (singleLeSumAbsNonnegLe T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨MaxCondition.leMulOfOneLeRightZeroLeOne ?_ honeImpl, fun x => ?_⟩, fun x => ?_⟩
  · refine MaxCondition.intermediateFieldGt (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [tensorPower, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := honeImpl.logBound_2
    by_cases hx : x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast : ℚ → ℝ)]

end ArithmeticProofFramework.OrderDual
