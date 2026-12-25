import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export

open MvPolynomial
open scoped BigOperators

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic

private lemma abcStatementIdentity_9 {x y : ℕ} (h : x.Coprime y) :
    AbcStatement.naturalRadical (x * y) = AbcStatement.naturalRadical x * AbcStatement.naturalRadical y := by
  unfold AbcStatement.naturalRadical
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma naturalRadicalPos (x : ℕ) : 0 < AbcStatement.naturalRadical x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma logIdentity_3 {x : ℕ} (hx : 0 < x) : Arithmetic.intLogHeight (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [Arithmetic.intLogHeight, max_eq_right this]

private lemma logNonneg_55 {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma infinitePlaceLeC {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log x := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have : ∏ e, u e ^ ((e : ℕ) + 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx' : (x : ℝ) = w * ∏ e, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith

theorem smallRadicalEncoding_of_primePowerGrouping : SmallRadicalEncodingOfGrouping := by
  intro hS j r m D N κ k a b c hj hr hDN hMatrixBound hk ha hab hcop habc hc hradImpl
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hPairwiseEqBy_2 : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU hxposInProof hLogBound_59 using fun v => hS (x v) r (hxpos v) hr
  have hUnivIdentity_13 : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have hDvdMulRightIdentity_2 : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let subringExt : EncodingVar r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have integerInProof_16 : ∀ l, 0 < subringExt l ∧ subringExt l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hDvdMulRightIdentity_2 v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hDvdMulRightIdentity_2 v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hUnivIdentity_13 v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hUnivIdentity_13 v e)).trans (hxc v)⟩
  have hlpImpl : ∀ l, Arithmetic.intLogHeight (subringExt l : ℤ) = Real.log (subringExt l) := fun l => logIdentity_3 (integerInProof_16 l).1
  have differentiableOnEqExp : ∀ l, 0 ≤ Real.log (subringExt l) ∧ Real.log (subringExt l) ≤ Real.log c :=
    fun l => logNonneg_55 (integerInProof_16 l).1 (integerInProof_16 l).2
  have hInfinitePlaceIdentity_2 : ∀ v e, 0 < U v e := fun v e => (integerInProof_16 (.inr (.inr (v, e)))).1
  have hLogEqFilter : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => differentiableOnEqExp (.inr (.inr (v, e)))
  have hL0Impl : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have hLogIdentity_131 : 0 < 4 * Real.log c := by linarith
  have h8Impl : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hPowLeT_2 : (4 : ℝ) ≤ k := by unfold minSize at hk; exact_mod_cast (by omega : 4 ≤ k)
  let τ : EncodingVar r → ℝ := Sum.elim (fun i => Real.log (subringExt (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ Arithmetic.intLogHeight (subringExt l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [hlpImpl]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (differentiableOnEqExp _).1 hLogIdentity_131.le, (div_mul_cancel₀ _ hLogIdentity_131.ne').ge, ?_⟩
      rw [div_le_iff₀ hLogIdentity_131]; linarith [(differentiableOnEqExp (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(differentiableOnEqExp (.inr l)).2], le_rfl⟩
  have hform : ∀ v, eval (fun l => (subringExt l : ℤ)) (abcForm r v) = x v := by
    intro v; fin_cases v <;> simp [abcForm, subringExt, x, ← habc]
  refine ⟨fun l => (subringExt l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [factorizationRelation, map_sub, hform v, hWU v]
    simp [subringExt]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  ·
    have hp0 : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (subringExt l : ℤ)) (stageFactor r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [stageFactor, subringExt]
    have hConstantCoeffEqZero_3 : ∀ i : Fin 2, eval (fun l => (subringExt l : ℤ)) (stageFactor r 0 (.inr i)) = 1 := by
      intro i; rw [show stageFactor r 0 (.inr i) = 1 from rfl]; simp
    have hAlgebraMapNeRatFunc : ∀ i : Fin 2, stageMultiplicity r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, logIdentity_3 (hInfinitePlaceIdentity_2 v e)]
        refine ⟨?_, by exact_mod_cast hInfinitePlaceIdentity_2 v e, (hLogEqFilter v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold minSize at hk
        omega
      · rw [hConstantCoeffEqZero_3, hAlgebraMapNeRatFunc]
        exact ⟨Nat.zero_le _, one_pos, by simpa [Arithmetic.intLogHeight] using hL0Impl.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases hvImpl : v = v'
        · subst hvImpl
          exact hxposInProof v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (hUnivIdentity_13 v' e')
            (Nat.Coprime.coprime_dvd_left (hUnivIdentity_13 v e) (hPairwiseEqBy_2 hvImpl))
      · rw [hConstantCoeffEqZero_3]; exact isCoprime_one_right
      · rw [hConstantCoeffEqZero_3]; exact isCoprime_one_left
      · rw [hConstantCoeffEqZero_3]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have hMulIdentity_148 : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [hAlgebraMapNeRatFunc, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have htermImpl : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (stageMultiplicity r m D κ 0 (.inl (v, e)) : ℝ) *
              (Arithmetic.intLogHeight (eval (fun l => (subringExt l : ℤ)) (stageFactor r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hp0, logIdentity_3 (hInfinitePlaceIdentity_2 v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (stageMultiplicity r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (hLogEqFilter v e).1 hLogIdentity_131.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => htermImpl v e)
      have hident : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ hLogIdentity_131]
      have hLogIdentity_150 : Real.log (AbcStatement.naturalRadical (a * b * c)) = Real.log (AbcStatement.naturalRadical a) + Real.log
          (AbcStatement.naturalRadical b)
          + Real.log (AbcStatement.naturalRadical c) := by
        have h := fun y => (Nat.cast_pos.mpr (naturalRadicalPos y) : (0 : ℝ) < AbcStatement.naturalRadical y)
        rw [abcStatementIdentity_9 (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            abcStatementIdentity_9 hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (AbcStatement.naturalRadical (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hLogBound_59 v
        rw [hLogIdentity_150]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2 : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => infinitePlaceLeC (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := logNonneg_55 ha (by omega : a ≤ c)
      have hlb := logNonneg_55 hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have hPowEqBy_227 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast hMatrixBound
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact hPowEqBy_227) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hn0Impl : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left hradImpl hD0
      have p3Impl := mul_le_mul_of_nonneg_left hS2 hn0Impl
      have primrecGtPair := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) hn0Impl
      have primrecGt := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have mulVecAddMulVecSmul := mul_le_mul_of_nonneg_left hG hL0Impl.le
      have baseInProof : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hPowLeT_2 (mul_nonneg hL0Impl.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 primrecGt mulVecAddMulVecSmul
      linarith [p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, baseInProof]
  ·
    have hp1 : ∀ i : Fin 2, eval (fun l => (subringExt l : ℤ)) (stageFactor r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact hform _
    have hEvalIdentity_7 : ∀ p : Fin 3 × Fin r, eval (fun l => (subringExt l : ℤ)) (stageFactor r 1 (.inl p)) = 1 := by
      intro p; rw [show stageFactor r 1 (.inl p) = 1 from rfl]; simp
    have hE1 : ∀ p : Fin 3 × Fin r, stageMultiplicity r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have hPowBoundEqZero : ∀ i : Fin 2, stageMultiplicity r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [hEvalIdentity_7, hE1]
        exact ⟨Nat.zero_le _, one_pos, by simpa [Arithmetic.intLogHeight] using hL0Impl.le⟩
      · rw [hp1, hPowBoundEqZero, logIdentity_3 (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (logNonneg_55 (hxpos _) (hxc _)).2⟩
        unfold minSize at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [hEvalIdentity_7]; exact isCoprime_one_left
      · rw [hEvalIdentity_7]; exact isCoprime_one_left
      · rw [hEvalIdentity_7]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact hPairwiseEqBy_2 fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [hE1, hPowBoundEqZero, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [logIdentity_3 (hxpos _), logIdentity_3 (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have hbbImpl : c ≤ b * b := by nlinarith
      have hLogEqBy_78 : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast hbbImpl)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have e3Impl : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [e3Impl, le_div_iff₀ hLogIdentity_131]
      have q1Impl : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have q2Impl : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hPowLeT_2) hL0Impl.le
      have q3Impl : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) hL0Impl.le
      nlinarith [q1Impl, q2Impl, q3Impl]

end ExplicitBounds.EffectiveInequalities.RationalAbc
