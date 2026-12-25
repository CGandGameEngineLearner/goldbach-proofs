module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.Approx

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : MemConstMaxMaxData} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem MemExpCondition.zXCondition_2 (hT : Integral T) (h : IsRationalTensorRestriction S T) : MemExpCondition O S T := by
  obtain ⟨H, h⟩ := h.existsCardPosCard
  have hH := zero_le_one.trans h.logBound_2
  refine MemExpCondition.depGtConstLe hT (H + expLeY S) fun η hη => (O.constLe 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + expLeY S) * n) :=
    (powLeExp_2 hH n).trans (by gcongr; linarith [valueNonneg_35 S])
  have h2 : expLeY (tensorPower n S) ≤ Real.exp ((H + expLeY S) * n) := (expBound_37 n S).trans (by gcongr; linarith)
  exact (((h.finrankEqSubmodule n).mono h1).accInProof_2 (fun x => (singleLeSumAbsNonnegLe _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem MemExpCondition.trans (hU : Integral U) (h : MemExpCondition O S T) (h' : MemExpCondition O T U) : MemExpCondition O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have hb0Impl : 0 ≤ b := Nat.cast_nonneg _
  refine MemExpCondition.depGtConstLe hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (MemConstMaxMaxData.ChainLiftValidData.mulGt_8 (MemConstMaxMaxData.ChainLiftValidData.depGt (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨shortInProof_3, h, h'⟩ θ
  obtain ⟨J, hJImpl, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [cardIdentity_26, Nat.cast_pow]
    exact powLeExp_2 hb0Impl n
  have key := CardAccCondition.accCard (S' := fun j => cardInProof_7 (A j) (tensorPower n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).cardInProof_7 (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans shortInProof_3
  have hMulEqLeMulOfOneLeLeft_25 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have existsCongr : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have hValueNonneg_21 : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right hJImpl (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact expBound_15 (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right hJImpl (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem MemExpCondition.stepCondition (h : MemExpCondition O S T) (c : ℚ) : MemExpCondition O (c • S) T := by
  refine fun η hη => MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJImpl, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, hJImpl, A, e, W, fun x => ?_⟩
  have : tensorPower n (c • S) x = c ^ n * tensorPower n S x := by simp [tensorPower, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem MemExpCondition.inlLeRfl_2 (hU : Integral U) (h : IsRationalTensorRestriction S T) (h' : MemExpCondition O T U) : MemExpCondition O S U := by
  obtain ⟨q, hq, hT⟩ := cNeNatAbs T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (MemExpCondition.zXCondition_2 hT (h.trans h1)).trans hU (h'.stepCondition q)

theorem MemExpCondition.zXCondition_5 (hU : Integral U) (h : MemExpCondition O S T) (h' : IsRationalTensorRestriction T U) : MemExpCondition O S U :=
  h.trans hU (MemExpCondition.zXCondition_2 hU h')

protected theorem MemExpCondition.kroneckerMapEqTrace (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : MemExpCondition O S T) :
    MemExpCondition O (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  have hu := valueNonneg_35 U
  refine fun η hη => (MemConstMaxMaxData.ChainLiftValidData.mulGt_8 (h η hη) (K := 1 + expLeY U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, hJImpl, hA⟩ := hn θ
  have h1 := hA.kroneckerMapEqTrace (hU.finrankEqSubmodule n) fun z => (singleLeSumAbsNonnegLe _ z).trans (expBound_37 n U)
  refine ⟨J, hJImpl, (h1.rename _ _ (equivIdentity_10 n S U) (equivIdentity_10 n T U)).mono ?_⟩
  have : expLeY U * n ≤ expLeY U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem MemExpCondition.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : MemExpCondition O S T) :
    MemExpCondition O (push f S) (push f T) := by
  refine fun η hη => MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, hJImpl, hA⟩ := hn θ
  exact ⟨J, hJImpl, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem MemExpCondition.finrankEqSubmodule (h : MemExpCondition O S T) (k : ℕ) : MemExpCondition O (tensorPower k S) (tensorPower k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact MemExpCondition.zXCondition_2 (fun _ => ⟨1, by simp [tensorPower]⟩) (IsRationalTensorRestriction.sub' (fun _ _ => Fin.elim0) fun _ => by simp [tensorPower])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (MemConstMaxMaxData.ChainLiftValidData.evalIff (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, hJImpl, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, hJImpl.trans_eq ?_, (hA.rename _ _ (mulIdentity_342 n k S) (mulIdentity_342 n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem cardAcc_2 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, CardAccCondition θ acc J H (tensorPower l (tensorPower m S)) T) (θ : ℝ) :
    CardAccCondition θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (tensorPower (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := addEqMul_11 l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := CardAccCondition.accCard (θ := θ) (acc := 0) (S := tensorPower (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * tensorPower l (tensorPower m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * tensorPower r S x₀) (fun x => ?_) fun x₀ => (h _).intermediateFieldGt (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, cardIdentity_26, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, hvImpl])]
      simp

theorem MemExpCondition.univValueNonneg (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      MemExpCondition O (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T))) : MemExpCondition O S T := by
  have ht := valueNonneg_35 T
  refine MemExpCondition.depGtConstLe hT (expLeY T) fun η hη => ?_
  have existsCongr : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, hJImpl, h⟩ := h _ existsCongr
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have inlInr : 0 ≤ N := by positivity
  refine ((MemConstMaxMaxData.ChainLiftValidData.evalIff (h _ existsCongr) (K := 4 * m) (by linarith)).depGt
    ((O.constLe N).depGt (O.constLe (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨shortInProof_3, h⟩, hNBound_4, hCardBound_15⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hmC : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have hcrImpl : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have hSumEqZero : ∀ θ, CardAccCondition θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (expLeY T * n)) (tensorPower l (tensorPower m S)) (tensorPower n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : SignTypeCardCondition θ _ J' (tensorPower l (tensorPower m S)) (tensorKroneckerProduct (equalityTensor (A := Fin l → Fin J) univ) (tensorPower l (tensorPower m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [equivIdentity_10, Equiv.apply_symm_apply, univMemUniv_2]
    have h2 : expLeY (tensorPower l (tensorPower m T)) ≤ Real.exp (expLeY T * (l * m : ℕ)) := by
      rw [powIdentity_108, powIdentity_108, ← pow_mul']
      exact powLeExp_2 ht _
    have h3 : MaxConditionCondition (expLeY T ^ r) (tensorPower l (tensorPower m T)) (tensorPower n T) := by
      simpa [hn] using (ofIsomorphicEquiv T l m).2.leMulOfOneLeRightZeroLeOne (MaxConditionCondition.existsEqAddOfLeNeIff hT h0 (singleLeSumAbsNonnegLe T) (Nat.le_add_right _ r))
    refine ((h1.univAcc (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) existsCongr.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg hJImpl l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (powLeExp_2 ht r) (Real.exp_pos _).le
  refine (cardAcc_2 hSumEqZero θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (hcrImpl.trans (hNBound_4.trans (expBound_9 _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' existsCongr] at hCardBound_15
    refine (mul_le_mul_of_nonneg_right (hcrImpl.trans (hCardBound_15.trans (expBound_9 _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem TensorValuation.distLeAdd.le {P : Type} {F : TensorValuation P} (hF : F.distLeAdd O) (hT : Integral T) (h0 : T ≠ 0) (h : MemExpCondition O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := hF S T y hS hT hS0 h0 h

end ArithmeticProofFramework
