import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework MvPolynomial

private theorem arithmeticBound (a b : ℤ) : Arithmetic.intLogHeight (a * b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b := by
  unfold Arithmetic.intLogHeight
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem prodLeSum_2 {α : Type} (t : Finset α) (x : α → ℤ) :
    Arithmetic.intLogHeight (∏ i ∈ t, x i) ≤ ∑ i ∈ t, Arithmetic.intLogHeight (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Arithmetic.intLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (arithmeticBound _ _).trans (by linarith)

private theorem totalDegreeBound_14 {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    supportSup_4 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem powIdentity_470 {n k : ℕ} :
    (explicitBounds_26 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [explicitBounds_26]

private theorem powBoundInProof_445 {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    explicitBounds_20 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [explicitBounds_20, Nat.ceil_le, powIdentity_470]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem valuePos_213 {k : ℕ} (hk : 1 ≤ k) :
    0 < explicitBounds_49 k ∧ explicitBounds_49 k ≤ 1 / 40 := by
  have h6Impl : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold explicitBounds_49; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem valuePos_285 {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (explicitBounds_26 n k : ℝ) ∧ 1 / (explicitBounds_26 n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [powIdentity_470]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem powNonneg_20 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ explicitBounds_47 n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * explicitBounds_47 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have extInProof_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * explicitBounds_47 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold explicitBounds_47 explicitBounds_49 explicitBounds_33
    rw [powIdentity_470]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold explicitBounds_47
    have := (valuePos_213 hk).1
    have := (valuePos_285 (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem cardBound_222 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (ExplicitBoundsCarrier_3 ι φ s) ≤ explicitBounds_17 k ∧
      Fintype.card (ExplicitBoundsCarrier_4 κ φ s) ≤ explicitBounds_17 k ∧
      Fintype.card φ ≤ explicitBounds_17 k ∧ n ≤ explicitBounds_17 k ∧ s ≤ explicitBounds_17 k ∧ k < explicitBounds_17 k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have pointsInProof_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [explicitBounds_17, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem evalArithmeticLe (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (hJImpl : 0 < J) (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (hM : M
        ≠ 0)
    (hMJ : Arithmetic.intLogHeight M ≤ k * J) :
    (∀ l, 0 ≤ inlInr_40 (s := s) n k τ u l ∧ inlInr_40 (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ explicitBounds_17 k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ evalInProof_19 s z u M ∧ Arithmetic.intLogHeight (eval z (u j f)) ≤ (explicitBounds_33 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ explicitBounds_37 k γ j ∧
      explicitBounds_37 k γ j + 1 / (explicitBounds_17 k : ℝ) ≤
        ∑ f, g j f * (Arithmetic.intLogHeight (eval z (u j f)) / (explicitBounds_33 k * J))) ∧
    evalInProof_19 s z u M ≠ 0 ∧
      Arithmetic.intLogHeight (evalInProof_19 s z u M) ≤ (explicitBounds_17 k : ℝ) * (explicitBounds_33 k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hscImpl : (explicitBounds_33 k : ℝ) = 4 * k := by simp [explicitBounds_33]
  have hkH : (explicitBounds_17 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [explicitBounds_17]
  obtain ⟨hT0Impl, hT⟩ := powNonneg_20 hk hnk
  obtain ⟨he0, he1⟩ := valuePos_213 hk
  obtain ⟨hr0, hr1⟩ := valuePos_285 (n := n) hk
  have hOrderBound : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have weierstrassCurve_31 : ∀ l, (explicitBounds_20 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast powBoundInProof_445 (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (explicitBounds_20 n k τ l : ℝ) * explicitBounds_47 n k ∧
        (explicitBounds_20 n k τ l : ℝ) * explicitBounds_47 n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (weierstrassCurve_31 l) hT0Impl]⟩
    · change 0 ≤ explicitBounds_47 n k ∧ explicitBounds_47 n k ≤ 1 / 4
      exact ⟨hT0Impl, by nlinarith [mul_le_mul_of_nonneg_right hN1 hT0Impl]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (explicitBounds_33 k : ℝ)) ∧ 1 / (4 * (explicitBounds_33 k : ℝ)) ≤ 1 / 4
        rw [hscImpl]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (supportSup_4 (explicitBounds_20 n k τ) (u j f) : ℝ) * explicitBounds_47 n k ∧
          (supportSup_4 (explicitBounds_20 n k τ) (u j f) : ℝ) * explicitBounds_47 n k ≤ 1 / 4
        have hE : (supportSup_4 (explicitBounds_20 n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (totalDegreeBound_14 (u j f) fun l => powBoundInProof_445 (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE hT0Impl, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + explicitBounds_49 k) / (explicitBounds_33 k : ℝ) ∧
          (1 / 4 + explicitBounds_49 k) / (explicitBounds_33 k : ℝ) ≤ 1 / 4
        rw [hscImpl, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (explicitBounds_26 n k : ℝ) + 2 * explicitBounds_49 k) / (explicitBounds_33 k : ℝ) ∧
          (1 / (explicitBounds_26 n k : ℝ) + 2 * explicitBounds_49 k) / (explicitBounds_33 k : ℝ) ≤ 1 / 4
        rw [hscImpl, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, hAevalEqPow, hValueNonneg_24, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hAevalEqPow, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold explicitBounds_17
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [hscImpl]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK hJImpl.le]
    · exact div_nonneg (add_nonneg hValueNonneg_24 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (Arithmetic.intLogHeight (eval z (u j f)) / (explicitBounds_33 k * J)) =
          (∑ f, (g j f : ℝ) * (Arithmetic.intLogHeight (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hscImpl]
        ring
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, explicitBounds_37, hscImpl, hkH]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have hprodImpl : Arithmetic.intLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc Arithmetic.intLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, Arithmetic.intLogHeight (eval z (u j
          f)) :=
            (prodLeSum_2 _ _).trans (Finset.sum_le_sum fun j _ => prodLeSum_2 _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have hCardEqMulLeMulLeft : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have hPowEqLeSelfPow_26 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [evalInProof_19, hkH, hscImpl]
    nlinarith [arithmeticBound M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right hPowEqLeSelfPow_26 hJImpl.le,
      mul_le_mul_of_nonneg_right hCardEqMulLeMulLeft (by linarith : (0 : ℝ) ≤ J / 4)]

end ExplicitBounds.IntegerPointReduction
