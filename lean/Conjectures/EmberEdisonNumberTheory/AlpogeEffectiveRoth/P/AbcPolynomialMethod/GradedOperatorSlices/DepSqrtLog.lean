import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Arithmetic.AbcPolynomialMethod

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr)

private def elimInrDep_10 {ι : Type} (dep : ι → ℕ) : elimInr dep ≃ Σ l, Fin (dep l) where
  toFun v := ⟨v.1.1, v.1.2, v.2⟩
  invFun s := ⟨(s.1, s.2), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cardEqDep {ι : Type} [Fintype ι] (dep : ι → ℕ) :
    Fintype.card (elimInr dep) = ∑ l, dep l := by
  rw [Fintype.card_congr (elimInrDep_10 dep), Fintype.card_sigma]
  simp

private theorem elimInrEqRange {ι : Type} [Fintype ι] (dep : ι → ℕ) (g : ℕ → ℝ) :
    ∑ β : elimInr dep, g β.1.2 = ∑ l, ∑ j ∈ Finset.range (dep l), g j := by
  refine (Fintype.sum_equiv (elimInrDep_10 dep) _ (fun s => g s.2.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_sigma]
  simp [Fin.sum_univ_eq_sum_range (fun j => g j)]

private theorem harmonicLeLog (n : ℕ) : (harmonic n : ℝ) ≤ Nat.log 2 n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : ((n : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have h3 : Real.log n < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast hn) h2
  have h4 := Real.log_two_lt_d9
  have h5 := harmonic_le_one_add_log n
  push_cast at h3
  have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

private theorem expLePow_31 (m : ℕ) : Real.exp ((m : ℝ) / 2) ≤ 2 ^ m := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have := Real.log_two_gt_d9
    calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  calc Real.exp ((m : ℝ) / 2) = Real.exp (1 / 2) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 2 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h m

private theorem powLeExp_4 (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ two_pos.le h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]

private theorem mulLeExp_12 (m b : ℕ) (hb : b ≤ m) :
    6 * (b : ℝ) ≤ Real.exp (((sqrtLog m : ℕ) - 1 : ℝ) ^ 2 / 4) := by
  set s := Nat.sqrt (Nat.log 2 (6 * m) + 1)
  have hs : Nat.log 2 (6 * m) + 1 < (s + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self s)
  have h6Impl : 6 * m < 2 ^ (Nat.log 2 (6 * m) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hpowImpl : 6 * b ≤ 2 ^ ((s + 1) ^ 2) :=
    (Nat.mul_le_mul_left 6 hb).trans (h6Impl.le.trans (Nat.pow_le_pow_right two_pos hs.le))
  have heq : (((sqrtLog m : ℕ) - 1 : ℝ) ^ 2 / 4) = (((s + 1) ^ 2 : ℕ) : ℝ) := by
    simp only [sqrtLog]
    push_cast
    ring
  rw [heq]
  calc 6 * (b : ℝ) ≤ ((2 ^ ((s + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hpowImpl
    _ ≤ _ := by
      have h := powLeExp_4 ((s + 1) ^ 2)
      push_cast at h ⊢
      exact h

theorem depSqrtLog : DepCardCondition_4 := by
  intro ι _ dep n c E a b F hNeInProof hDepPos_3 hc hE ha hb hF
  obtain ⟨l₀⟩ := hNeInProof
  set A := sqrtLog (c * n)
  set B := Fintype.card (elimInr dep) with hBdefImpl
  set L := Nat.log 2 n
  have hn : 1 ≤ n := lt_of_lt_of_le (hDepPos_3 l₀).1 (hDepPos_3 l₀).2
  have hc₁ : 1 ≤ c := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨l₀⟩) hc
  have hBEqDep : B = ∑ l, dep l := cardEqDep dep
  have hcnImpl : 1 ≤ c * n := Nat.mul_le_mul hc₁ hn
  have hB : B ≤ c * n := by
    rw [hBEqDep]
    calc ∑ l, dep l ≤ ∑ _l : ι, n := Finset.sum_le_sum fun l _ => (hDepPos_3 l).2
      _ = Fintype.card ι * n := by simp
      _ ≤ c * n := Nat.mul_le_mul_right _ hc
  have hB₁ : 1 ≤ B := by
    rw [hBEqDep]
    exact lt_of_lt_of_le (hDepPos_3 l₀).1
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
  have hA : 3 ≤ A := Nat.le_add_left 3 _
  subst ha hb hF
  refine ⟨by exact_mod_cast hA, mulLeExp_12 _ _ hB, ?_, ?_⟩
  · set X := c * (L + 2) * n ^ 2 * A ^ 2
    set Q := 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4
    have hAevalEqDerivation : logSqrtLog c n E = 4 * 2 ^ X * Q ^ (c * n) := rfl
    have hQ : 0 < Q := by
      simp only [Q]
      apply Nat.pos_of_ne_zero
      simp
      omega
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hToRealEqENNReal_2 : (0 : ℝ) < B := by exact_mod_cast hB₁
    have hToRealEqENNReal : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hEpos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
    have hB0 := hToRealEqENNReal_2.ne'
    have hA0Impl := hToRealEqENNReal.ne'
    have hn0Impl := hnpos.ne'
    have hE0 := hEpos.ne'
    set K : ℝ := ((1 / (E : ℝ) / (2 * (B : ℝ))) ^ 2 / ((n : ℝ) * (A : ℝ))) ^ 2 with hLogIdentity_4
    have hK : ∀ j : ℕ, j + 1 ≤ n → 1 / (Q : ℝ) ≤ K / (8 * ((j : ℝ) + 1)) := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have integerInProof_17 : (B : ℝ) ≤ c * n := by exact_mod_cast hB
      have hD : K / (8 * ((j : ℝ) + 1)) =
          1 / (128 * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)) := by
        rw [hLogIdentity_4]
        field_simp
        ring
      rw [hD]
      apply one_div_le_one_div_of_le
      · have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hToRealEqENNReal_2 4))
          (pow_pos hEpos 4)) (pow_pos hnpos 2)) (pow_pos hToRealEqENNReal 2)) this
      calc (128 : ℝ) * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)
          ≤ 128 * ((c : ℝ) * n) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * n := by gcongr
        _ = (Q : ℝ) := by simp only [Q]; push_cast; ring
    have hprodImpl : (1 / (Q : ℝ)) ^ (c * n) ≤ ∏ β : elimInr dep, K / (8 * ((β.1.2 : ℝ) + 1)) := by
      calc (1 / (Q : ℝ)) ^ (c * n) ≤ (1 / (Q : ℝ)) ^ B :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hQ').mpr (by exact_mod_cast hQ)) hB
        _ = ∏ _β : elimInr dep, 1 / (Q : ℝ) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β _ =>
            hK β.1.2 (by have := β.2; have := (hDepPos_3 β.1.1).2; omega)
    have hH : ∑ β : elimInr dep, 1 / ((β.1.2 : ℝ) + 1) ≤ c * (L + 2) := by
      refine (elimInrEqRange dep fun j : ℕ => 1 / ((j : ℝ) + 1)).trans_le ?_
      calc ∑ l, ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) ≤ ∑ _l : ι, ((L : ℝ) + 2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h1 : ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) = harmonic (dep l) := by
              simp [harmonic]
            rw [h1]
            refine (harmonicLeLog _).trans ?_
            have h2 : Nat.log 2 (dep l) ≤ L := Nat.log_mono_right (hDepPos_3 l).2
            have h3 : (Nat.log 2 (dep l) : ℝ) ≤ L := by exact_mod_cast h2
            linarith
        _ = Fintype.card ι * ((L : ℝ) + 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ c * (L + 2) := by
            have : (Fintype.card ι : ℝ) ≤ c := by exact_mod_cast hc
            gcongr
    have hsum : ∑ β : elimInr dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1)) =
        -(((n : ℝ) * A) ^ 2 / 2) * ∑ β : elimInr dep, 1 / ((β.1.2 : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← div_div]
      ring
    have hexpImpl : ((2 : ℝ) ^ X)⁻¹ ≤
        Real.exp (∑ β : elimInr dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) := by
      rw [hsum]
      have hX : (X : ℝ) = c * (L + 2) * n ^ 2 * A ^ 2 := by simp only [X]; push_cast; ring
      calc ((2 : ℝ) ^ X)⁻¹ ≤ (Real.exp ((X : ℝ) / 2))⁻¹ := by
            gcongr
            exact expLePow_31 X
        _ = Real.exp (-((X : ℝ) / 2)) := (Real.exp_neg _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hX]
          have hnA : 0 ≤ ((n : ℝ) * A) ^ 2 / 2 := by positivity
          nlinarith [hH]
    have hcmImpl : elimInrDep_9 dep n A (1 / E) =
        Real.exp (∑ β : elimInr dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) *
          (∏ β : elimInr dep, K / (8 * ((β.1.2 : ℝ) + 1))) / 2 := by
      unfold elimInrDep_9
      rw [← hBdefImpl, ← hLogIdentity_4, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun β _ => ?_
      ring
    rw [hcmImpl, hAevalEqDerivation]
    push_cast
    calc (2 : ℝ)
        = 4 * 2 ^ X * (Q : ℝ) ^ (c * n) * (((2 : ℝ) ^ X)⁻¹ * (1 / (Q : ℝ)) ^ (c * n) / 2) := by
          rw [one_div_pow]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have h1 : B ^ 3 ≤ (c * n) ^ 4 :=
      (Nat.pow_le_pow_left hB 3).trans (Nat.pow_le_pow_right hcnImpl (by norm_num))
    have h2 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h3 : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have h4 : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
        (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := Nat.le_self_pow (by omega) _
    have h6Impl : 1 ≤ 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) := Nat.one_le_two_pow
    have key : 320 * B ^ 3 * n * A * E ^ 2 ≤ logSqrtLog c n E := by
      calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 4 * (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) := by
            calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 512 * (c * n) ^ 4 * n ^ 3 * A ^ 2 * E ^ 4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (by norm_num) h1) h2) h3) h4
              _ = _ := by ring
        _ ≤ 4 * 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) *
              (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := by
            exact (Nat.mul_le_mul_left 4 (h5.trans (Nat.le_mul_of_pos_left _ h6Impl))).trans_eq
              (mul_assoc _ _ _).symm
    exact_mod_cast key

end Arithmetic.AbcPolynomialMethod
