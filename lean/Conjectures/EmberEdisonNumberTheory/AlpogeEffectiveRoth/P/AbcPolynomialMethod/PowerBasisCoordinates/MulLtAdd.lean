import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

private theorem valueEqZero_439 : Arithmetic.intLogHeight 0 = 0 := by simp [Arithmetic.intLogHeight]

private theorem arithmeticBound (x y : ℤ) : Arithmetic.intLogHeight (x * y) ≤ Arithmetic.intLogHeight x + Arithmetic.intLogHeight y := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private theorem unfoldLogLeLogLe_2 {x y : ℤ} (h : |x| ≤ |y|) : Arithmetic.intLogHeight x ≤ Arithmetic.intLogHeight y := by
  unfold Arithmetic.intLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

private theorem powLeMul_5 (x : ℤ) (n : ℕ) : Arithmetic.intLogHeight (x ^ n) ≤ n * Arithmetic.intLogHeight x := by
  induction n with
  | zero => simp [Arithmetic.intLogHeight]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [arithmeticBound (x ^ n) x]

private theorem unfoldCastAbsEq (x : ℤ) : Arithmetic.intLogHeight |x| = Arithmetic.intLogHeight x := by simp [Arithmetic.intLogHeight]

private theorem mulIdentity_559 (b : Prop) [Decidable b] (x : ℤ) :
    Arithmetic.intLogHeight ((if b then 1 else -1) * x) = Arithmetic.intLogHeight x := by
  split_ifs <;> simp [Arithmetic.intLogHeight]

private theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ Arithmetic.modularFormCard.logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic.modularFormCard.logDiscr
  linarith [Real.log_nonneg h]

private theorem powLeAdd_43 {d k : ℕ} (hdk : d ≤ k) :
    20 * k ^ 2 * explicitBounds_13 d ≤ explicitBounds_14 k ∧
      explicitBounds_45 d k + 1 ≤ explicitBounds_14 k ∧
      explicitBounds_50 d ≤ explicitBounds_14 k ∧
      20 * d * explicitBounds_13 d ≤ explicitBounds_14 k ∧
      2 * k + 2 ≤ explicitBounds_14 k ∧
      explicitBounds_13 d ≤ explicitBounds_14 k := by
  have hP : explicitBounds_13 d ≤ explicitBounds_13 k := by
    unfold explicitBounds_13; gcongr
  have hN : explicitBounds_50 d ≤ explicitBounds_50 k := by unfold explicitBounds_50; gcongr
  have hB : explicitBounds_45 d k ≤ explicitBounds_45 k k := by
    unfold explicitBounds_45; gcongr
  have h1 : 0 < explicitBounds_13 k := by unfold explicitBounds_13; positivity
  have hS : explicitBounds_45 k k + explicitBounds_50 k + explicitBounds_13 k ≤
      explicitBounds_14 k := Nat.le_mul_of_pos_left _ (by positivity)
  have hk : 20 * k ^ 2 * explicitBounds_13 d ≤ explicitBounds_14 k :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hd : 20 * d * explicitBounds_13 d ≤ 20 * k ^ 2 * explicitBounds_13 d := by
    gcongr; exact hdk.trans (Nat.le_self_pow two_ne_zero k)
  have h2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 * 1 := by nlinarith
  have h2' : 32 * (k + 1) ^ 2 * 1 ≤ explicitBounds_14 k := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hk, by omega, by omega, hd.trans hk, h2.trans h2', by omega⟩

private theorem castRingHomEqEval {σ R : Type} [CommRing R] (x : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval x P : ℤ) : R) = eval (fun s => (x s : R)) (map (Int.castRingHom R) P) :=
  (eval₂_comp (Int.castRingHom R) x P).trans (eval_map _ _ P).symm

private theorem mvPolynomialIdentity_23 {σ τ R : Type} [CommRing R] (x : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval x (aeval h P) = eval (fun l => eval x (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

private theorem evalIdentity_127 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R)
    (x : σ → R) (hP : P.totalDegree ≤ e) :
    eval (fun l => Δ * x l) (aevalIdentity_19 Δ e P) = Δ ^ e * eval x P := by
  unfold aevalIdentity_19
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hdegImpl : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hdegImpl]
  rw [this]
  ring

private theorem normEqFinrank {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ (Δ : 𝓞 F) = Δ ^ Module.finrank ℚ F := by
  rw [← RingOfIntegers.rank, ← Algebra.norm_algebraMap, algebraMap_int_eq, eq_intCast]

theorem mulLtAdd_2 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ)
    (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) (hdk : d ≤ k) (hn0Impl : 0 < n) (hnk : n ≤ k)
    (hTotalDegreeLeD : Nf.totalDegree ≤ d) (arithmeticCoeff_2 : ∀ a, Arithmetic.intLogHeight (Nf.coeff a) ≤ explicitBounds_50 d *
        Arithmetic.modularFormCard.logDiscr F)
    (hEvalEqNorm : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (normInProof_3 : ∀ q, (ρ' q).totalDegree ≤ k)
    (arithmeticInProof_374 : ∀ q a, Arithmetic.intLogHeight ((ρ' q).coeff a) ≤
      J / (((Q + 1) * explicitBounds_14 k : ℕ) : ℝ) + explicitBounds_45 d k *
          Arithmetic.modularFormCard.logDiscr F)
    (finiteIndexInProof_51 : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (aevalIdentity_19 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hC : Arithmetic.IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (explicitBounds_14 k) J₀ Q)
    (hJ₀ : J₀ ≤ J) (hJImpl : (((Q + 1) * explicitBounds_14 k : ℕ) : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ J)
    (hz : ∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * explicitBounds_14 k : ℕ) : ℝ) *
        Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0)
    (hu : ∀ j < s, g j ≤ k ∧ Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) / J))
    (hM : M ≠ 0) (hMJ : Arithmetic.intLogHeight M ≤ k * J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ explicitBounds_14 k < p ∧
      ArithmeticNullCondition p n s (explicitBounds_14 k) ρ' (fun q => τ q.1 + arithmeticInProof_66 k)
        (fun j => γ j + arithmeticInProof_66 k * k) (mvPolynomialInProof_414 co Nf z u) g
        (fun q => co (z q.1) q.2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hNorm_22, hrel, hnfImpl, hValuationDistinct_34, hAddLePmin, hpe⟩ := powLeAdd_43 hdk
  set B := explicitBounds_14 k
  set z' : ι × Fin d → ℤ := fun q => co (z q.1) q.2
  have hD := oneBound_5 F
  have hW : (0 : ℝ) < (((Q + 1) * B : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos Q.succ_pos (by omega))
  set x := J / (((Q + 1) * B : ℕ) : ℝ) with hx
  have hDx : Arithmetic.modularFormCard.logDiscr F ≤ x := by rw [hx, le_div_iff₀ hW]; linarith
  have hJx : Q * (B * x) + B * x = J := by
    have : (((Q + 1) * B : ℕ) : ℝ) * x = J := mul_div_cancel₀ J hW.ne'
    push_cast at this
    linear_combination this
  have hMulEqMulNonneg_26 : 0 ≤ (B : ℝ) * x := mul_nonneg B.cast_nonneg (by linarith)
  have hMulIdentity_250 : (Q : ℝ) * (B * x) ≤ J := by linarith
  have hordle : (B : ℝ) * x ≤ J := by linarith [mul_nonneg Q.cast_nonneg hMulEqMulNonneg_26]
  have hc : ∀ c : ℕ, c ≤ B → (c : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ B * x := fun c hc =>
    mul_le_mul (by exact_mod_cast hc) hDx (by linarith) (by positivity)
  have hJ0Impl : 0 ≤ J := by linarith
  have hQ : ∀ y : ℝ, y ≤ B * x → (Q : ℝ) * y ≤ J := fun y hy =>
    (mul_le_mul_of_nonneg_left hy Q.cast_nonneg).trans hMulIdentity_250
  have hws : arithmeticInProof_66 k * (20 * k ^ 2) = 1 := by unfold arithmeticInProof_66; field_simp
  have hSymIdentity_3 : 0 ≤ arithmeticInProof_66 k := by unfold arithmeticInProof_66; positivity
  have hArithmeticEqBy_10 : arithmeticInProof_66 k ≤ 1 / 20 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [this])
  have hMBound_16 : Arithmetic.intLogHeight (M * Δ) ≤ B * J := by
    have := hc _ hpe
    have hKLePow : ((k : ℝ) + 1) * J ≤ B * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ B)) hJ0Impl
    linarith [arithmeticBound M Δ, hT.hArithmeticBound]
  have hOverBound : ∀ j, eval z' (mvPolynomialInProof_414 co Nf z u j) = |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    have hEvalEqNorm_2 : eval (co (z (u j))) Nf = Δ ^ d * Algebra.norm ℤ (z (u j)) := by
      rw [hEvalEqNorm, ← hT.mulEqSupport, map_mul, normEqFinrank, hT.finrank_eq]
    rw [mvPolynomialInProof_414, map_mul, eval_C, eval_rename]
    change _ * eval (co (z (u j))) Nf = _
    rw [hEvalEqNorm_2]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  refine hC J z' ρ' (fun j _ => mvPolynomialInProof_414 co Nf z u j) (fun j _ => g j)
    (fun q => τ q.1 + arithmeticInProof_66 k) (fun j => γ j + arithmeticInProof_66 k * k) (M * Δ) hJ₀ ?_ ?_ ?_
    (mul_ne_zero hM hT.ne_zero) hMBound_16
  ·
    intro q
    have h1 : (explicitBounds_13 d : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ arithmeticInProof_66 k * J := by
      have := hc _ hNorm_22
      push_cast at this
      have e : (explicitBounds_13 d : ℝ) * Arithmetic.modularFormCard.logDiscr F =
          arithmeticInProof_66 k * (20 * k ^ 2 * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F) := by
        linear_combination (-(explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F)) * hws
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans hordle) hSymIdentity_3
    exact ⟨by linarith [hT.arithmeticLeLog_2 (z q.1) q.2, (hz q.1).1],
      by linarith [(hz q.1).2]⟩
  ·
    intro q
    refine ⟨⟨(normInProof_3 q).trans (by omega), fun m => hQ _ ?_⟩, ?_⟩
    · have h1 : (explicitBounds_45 d k : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ explicitBounds_45 d k *
        x := by
        gcongr
      have h2 : ((explicitBounds_45 d k + 1 : ℕ) : ℝ) * x ≤ B * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrel) (by linarith)
      push_cast at h2
      linarith [arithmeticInProof_374 q m]
    · obtain ⟨i, b⟩ := q
      have H := congrArg (eval fun q => (z' q : 𝓞 F)) (finiteIndexInProof_51 i)
      have hl : (fun l => eval (fun q => (z' q : 𝓞 F)) (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) =
          fun l => (Δ : 𝓞 F) * z l := by
        funext l
        simp [z', hT.mulEqSupport, mul_comm]
      rw [mvPolynomialIdentity_23, hl, evalIdentity_127 _ _ _ _ ((hρ i).1.trans k.le_succ), (hρ i).2.2,
        mul_zero, map_sum] at H
      refine Fintype.linearIndependent_iff.1 hT.linearIndependent
        (fun c => eval z' (ρ' (i, c))) (Eq.trans ?_ H) b
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, castRingHomEqEval, mul_comm]
  ·
    intro j hj
    obtain ⟨hgk, hNLeJ, hValueNonneg_24, hMatrixBound⟩ := hu j hj
    have inlInr : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, valueEqZero_439, zero_div, mul_zero] at hMatrixBound
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    have hlowImpl : Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) ≤ Arithmetic.intLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) :=
        by
      apply unfoldLogLeLogLe_2
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne_zero))
    have hupImpl : Arithmetic.intLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 : (d : ℝ) * Arithmetic.intLogHeight Δ ≤ d * (explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F) := by
        gcongr; exact hT.hArithmeticBound
      have e2 := hc _ hValuationDistinct_34
      push_cast at e2
      linarith [arithmeticBound (Δ ^ d) (Algebra.norm ℤ (z (u j))), powLeMul_5 Δ d]
    refine ⟨fun _ => ⟨⟨?_, fun m => hQ _ ?_⟩, by omega, ?_, ?_⟩,
      fun a b h => (h (Subsingleton.elim a b)).elim, by positivity, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · unfold mvPolynomialInProof_414
      rw [coeff_C_mul, mulIdentity_559]
      have hinj : Function.Injective fun a : Fin d => (u j, a) := fun a b h => congrArg Prod.snd h
      have hb : Arithmetic.intLogHeight ((rename
          (fun a => (u j, a)) Nf).coeff m) ≤ explicitBounds_50 d * Arithmetic.modularFormCard.logDiscr F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact arithmeticCoeff_2 b
        · rw [coeff_rename_eq_zero _ Nf m fun b hb => (h ⟨b, hb⟩).elim, valueEqZero_439]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact hb.trans (hc _ hnfImpl)
    · rw [hOverBound]
      exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hT.ne_zero) inlInr)
    · rw [hOverBound, unfoldCastAbsEq]
      exact hupImpl
    · rw [Fintype.sum_unique, hOverBound, unfoldCastAbsEq]
      have e1 : arithmeticInProof_66 k * k = 1 / 20 * (1 / k) := by unfold arithmeticInProof_66; field_simp
      have e2 : 1 / (B : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ B))
      have e3Impl : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) / J) ≤
          g j * (Arithmetic.intLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) := by
        gcongr
      have : (0 : ℝ) < 1 / k := by positivity
      linarith

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
