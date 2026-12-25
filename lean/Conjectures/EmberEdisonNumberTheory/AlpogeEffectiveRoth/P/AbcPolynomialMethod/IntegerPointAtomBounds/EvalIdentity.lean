import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial2

noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework MvPolynomial

section Height

private theorem valueEqZero_125 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : Arithmetic.intLogHeight a = 0 := by
  rw [Arithmetic.intLogHeight, max_eq_left h, Real.log_one]

private theorem addLeLog_12 (a b : ℤ) : Arithmetic.intLogHeight (a + b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem subLeLog_7 (a b : ℤ) : Arithmetic.intLogHeight (a - b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b + Real.log 2 := by
  have h : Arithmetic.intLogHeight (-b) = Arithmetic.intLogHeight b := by rw [Arithmetic.intLogHeight, Arithmetic.intLogHeight, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact addLeLog_12 a (-b)

variable {σ : Type}

private theorem mvPolynomialEqZero_45 (i j : σ) (m : σ →₀ ℕ) :
    Arithmetic.intLogHeight ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valueEqZero_125
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem mvPolynomialEqZero_59 (m : σ →₀ ℕ) : Arithmetic.intLogHeight ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valueEqZero_125
  rw [coeff_one]
  split_ifs <;> simp

private theorem coeffBound_12 (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    Arithmetic.intLogHeight ((F - X i * X j).coeff m) ≤ Arithmetic.intLogHeight (F.coeff m) + Real.log 2 := by
  have h := subLeLog_7 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvPolynomialEqZero_45, add_zero] at h
  rwa [coeff_sub]

private theorem mvPolynomialLeLog_5 (a b c d : σ) (m : σ →₀ ℕ) :
    Arithmetic.intLogHeight ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := subLeLog_7 ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := addLeLog_12 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [mvPolynomialEqZero_45, mvPolynomialEqZero_45] at h2
  rw [mvPolynomialEqZero_59] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem mvPolynomialBound_6 (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem aevalIdentity_714 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    aevalIdentity_19 (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X inrInl_7 ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem aevalIdentityIdentity_98 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : ExplicitBoundsCarrier_3 ι φ s →₀ ℕ) :
    (aevalIdentity_19 w E U).coeff m = 0 ∨ ∃ a, (aevalIdentity_19 w E U).coeff m = U.coeff a := by
  classical
  unfold aevalIdentity_19
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (inrInl_7 : ExplicitBoundsCarrier_3 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, inrInl_7, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem aevalIdentityLeTotalDegree {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (aevalIdentity_19 (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [aevalIdentity_714]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem totalDegreeBound_14 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : supportSup_4 w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem aevalIdentity_135 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aevalIdentity_38 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : ExplicitBoundsCarrier_3 ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x inrInl_7 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (aevalIdentity_19 (φ := φ) (s := s) w E U) = x inrInl_7 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x inrInl_7 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [aevalIdentity_714, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalIdentity_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aevalEqEval_11 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem powBoundInProof_445 {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    explicitBounds_20 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [explicitBounds_20, Nat.ceil_le, explicitBounds_26]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem powEqZero_56 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (valuationEqOne_12 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (valuationEqOne_12 : ℚ) -
      (valuationEqOne_12 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (valuationEqOne_12 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem powEqZero_57 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (valuationEqOne_12 : ℤ) (hu : valuationEqOne_12 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuationEqOne_12 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % valuationEqOne_12) / valuationEqOne_12 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((valuationEqOne_12 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hALeAdd : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / valuationEqOne_12 = B
  push_cast
  rw [hALeAdd]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem arithmeticInProof_273 {AevalIdentitySubmoduleSystem Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (realInProof_73 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ AevalIdentitySubmoduleSystem)
    (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (i : ExplicitBoundsCarrier_4 κ φ s) :
    Arithmetic.CharZeroCondition (explicitBounds_17 k) Q' (explicitBounds_33 k * J) (mvPolynomialInProof_147 n k τ ρ u i) := by
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hMulEqBy_106 : 3 * J ≤ (explicitBounds_33 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [explicitBounds_33]
    push_cast
    nlinarith
  have hLogEqMulLeMulOfNonnegLeft : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left differentiableOnEqExp hAevalGtElim).trans (by linarith)
  have h8Impl : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hdegImpl : k + (n + 1) * k ^ 2 * k ≤ explicitBounds_17 k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [explicitBounds_17]
    omega
  have h2 : 2 ≤ explicitBounds_17 k := by
    rw [explicitBounds_17]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, Arithmetic.CharZeroCondition k AevalIdentitySubmoduleSystem J P →
      Arithmetic.CharZeroCondition (explicitBounds_17 k) Q' J (aevalIdentity_19 (φ := φ) (s := s) (explicitBounds_20 n k τ)
        (supportSup_4 (explicitBounds_20 n k τ) P) P) := fun P hP =>
    ⟨(aevalIdentityLeTotalDegree _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (totalDegreeBound_14 _ (powBoundInProof_445 fun l => (hC.1 l).2) _ hP.1) k).trans hdegImpl,
      fun m => by
        rcases aevalIdentityIdentity_98 (explicitBounds_20 n k τ) (supportSup_4 (explicitBounds_20 n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, valueEqZero_125 (by simp), mul_zero]
          exact hAevalGtElim.trans realInProof_73
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change Arithmetic.CharZeroCondition _ _ _ (aevalIdentity_19 _ _ (u j f) - X (arithmeticAllDegreesForm_6 j f 0) * X (arithmeticAllDegreesForm_6
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvPolynomialBound_6 _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (coeffBound_12 (aevalIdentity_19 (φ := φ) (s := s)
        (explicitBounds_20 n k τ) (supportSup_4 (explicitBounds_20 n k τ) (u j f)) (u j f))
        (arithmeticAllDegreesForm_6 j f 0) (arithmeticAllDegreesForm_6 j f 1) m) hAevalGtElim
      have := hc m
      nlinarith
    · change Arithmetic.CharZeroCondition _ _ _ (X (arithmeticAllDegreesForm_6 j f 2) * X inrInl_7 +
        X (arithmeticAllDegreesForm_6 j f 3) * X (arithmeticAllDegreesForm_6 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvPolynomialBound_6 _ _).trans h2) ((mvPolynomialBound_6 _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (mvPolynomialLeLog_5
        (arithmeticAllDegreesForm_6 j f 2 : ExplicitBoundsCarrier_3 ι φ s) inrInl_7 (arithmeticAllDegreesForm_6 j f 3) (arithmeticAllDegreesForm_6 j f 0) m)
        hAevalGtElim
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem aevalEqZero_172 {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ)
    (i : ExplicitBoundsCarrier_4 κ φ s) :
    aeval (fun l => (inlInr_43 n k q J z u l : ℚ) / (q : ℚ) ^ inlLog n k q J τ z u l)
      (mvPolynomialInProof_147 n k τ ρ u i) = 0 := by
  have hq0Impl : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : ExplicitBoundsCarrier_3 ι φ s → ℚ :=
    fun l => (inlInr_43 n k q J z u l : ℚ) / (q : ℚ) ^ inlLog n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x inrInl_7 ^ explicitBounds_20 n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (logInProof_61 n k q J * explicitBounds_20 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ logInProof_61 n k q J) ^ explicitBounds_20 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aevalIdentity_38 (φ := φ) (s := s) (explicitBounds_20 n k τ)
    (supportSup_4 (explicitBounds_20 n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (aevalIdentity_19 _ _ (ρ i)) = 0
    rw [hU, aevalEqEval_11, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (aevalIdentity_19 _ _ (u j f) - X (arithmeticAllDegreesForm_6 j f 0) * X (arithmeticAllDegreesForm_6 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aevalEqEval_11]
      exact powEqZero_56 q _ _ _ hq0Impl _
    · change aeval x (X (arithmeticAllDegreesForm_6 j f 2) * X inrInl_7 +
        X (arithmeticAllDegreesForm_6 j f 3) * X (arithmeticAllDegreesForm_6 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact powEqZero_57 q _ _ hq0Impl _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem arithmeticEqZero (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {AevalIdentitySubmoduleSystem Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (hJImpl : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ AevalIdentitySubmoduleSystem) (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (hq : q.Prime)
    (realInProof_60 : (q : ℝ) ≤ 2 * (explicitBounds_33 k * J) ^ 10) (i : ExplicitBoundsCarrier_4 κ φ s) :
    Arithmetic.CharZeroCondition (explicitBounds_17 k) Q' (explicitBounds_33 k * J) (mvPolynomialInProof_147 n k τ ρ u i) ∧
      aeval (fun l => (inlInr_43 n k q J z u l : ℚ) / (q : ℚ) ^ inlLog n k q J τ z u l)
        (mvPolynomialInProof_147 n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨arithmeticInProof_273 hk hnk (le_trans (by exact_mod_cast hN) hJImpl) (by omega) hC i,
    aevalEqZero_172 hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem evalIdentity_192 {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    inlInr_43 n k q J z u (inrInl_13 s j f) = eval z (u j f) := by
  simp only [inrInl_13, hj, ↓reduceDIte]
  rfl

end ExplicitBounds.IntegerPointReduction
