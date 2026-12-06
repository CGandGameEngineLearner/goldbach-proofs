import OAI.NumberTheory.DirichletL.Mellin.FiniteEulerRestoration
import OAI.NumberTheory.DirichletL.Arithmetic.SquarefreeDivisors
import OAI.NumberTheory.DirichletL.PrimeRows.NormFiberExtraction

namespace GoldbachFiniteIdealMask

open OAI
open OAI.IdealMobiusDivisorSum (primeSupport)
open scoped Classical BigOperators

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis

structure IsSquarefreeWeight (w : Id → ℂ) : Prop where
  zero : w 0 = 0
  zero_of_not_squarefree : ∀ I, ¬Squarefree I → w I = 0
  mul_of_isRelPrime : ∀ I J, IsRelPrime I J → w (I*J) = w I * w J
  norm_le_one : ∀ I, ‖w I‖ ≤ 1

noncomputable def compactSum (w : Id → ℂ) (S : Finset Id) (W : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ∑' n : ℕ, FiniteSFactor.outsideCoeff S w n * W ((n : ℝ)/Y)

private theorem outsideCoeff_zero (w : Id → ℂ) (hw : IsSquarefreeWeight w) (S : Finset Id) :
    FiniteSFactor.outsideCoeff S w 0 = 0 := by
  unfold FiniteSFactor.outsideCoeff
  apply Finset.sum_eq_zero
  intro I hI
  have hz := Ideal.absNorm_eq_zero_iff.mp (FiniteSFactor.mem_fiber.mp hI)
  rw [hz, FiniteSFactor.outsideWeight]
  split_ifs
  · exact hw.zero
  · rfl

theorem compact_sum_hasSum (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (S : Finset Id) (W : ℝ → ℂ) (b Y : ℝ) (hY : 0 < Y)
    (hW : ∀ x, W x ≠ 0 → x ≤ b) (D : ℕ) (hD : b*Y ≤ D) :
    HasSum (fun n : ℕ => FiniteSFactor.outsideCoeff S w n * W ((n : ℝ)/Y))
      (∑ I ∈ OAI.ConcretePrimeRowBridge.outsideIdealsUpTo S D,
        w I * W ((Ideal.absNorm I : ℝ)/Y)) := by
  have hz (n : ℕ) (hn : n ∉ Finset.Icc 1 D) :
      FiniteSFactor.outsideCoeff S w n * W ((n : ℝ)/Y) = 0 := by
    by_cases hn0 : n = 0
    · subst n
      rw [outsideCoeff_zero w hw, zero_mul]
    · have hND : D < n := by simp only [Finset.mem_Icc] at hn; omega
      have hv : W ((n:ℝ)/Y) = 0 := by
        by_contra h
        have hu := (div_le_iff₀ hY).mp (hW _ h)
        have hh : (D:ℝ) < n := by exact_mod_cast hND
        linarith only [hu,hh,hD]
      rw [hv,mul_zero]
  have he := OAI.ConcretePrimeRowBridge.outsideIdealSum_eq_outsideCoeff_sum S D w (fun n => W ((n:ℝ)/Y))
  rw [he]
  exact hasSum_sum_of_ne_finset_zero hz

theorem compact_sum_insert (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (P : Id) (hP : Prime P) (hPS : P ∉ S)
    (W : ℝ → ℂ) (b : ℝ) (hW : ∀ x, W x ≠ 0 → x ≤ b) {Y : ℝ} (hY : 0 < Y) :
    compactSum w S W Y = compactSum w (insert P S) W Y +
      w P * compactSum w (insert P S) W (Y / (Ideal.absNorm P : ℝ)) := by
  let N := Ideal.absNorm P
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hY' : 0 < Y/(N:ℝ) := div_pos hY hNp
  have hbase := (compact_sum_hasSum w hw (insert P S) W b Y hY hW _ (Nat.le_ceil _)).summable
  have hscale := (compact_sum_hasSum w hw (insert P S) W b _ hY' hW _ (Nat.le_ceil _)).summable
  have harg (n : ℕ) : ((N*n : ℕ) : ℝ)/Y = (n:ℝ)/(Y/(N:ℝ)) := by
    rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm (N:ℝ)]
  have hshift : Summable (fun n : ℕ => FiniteSFactor.outsideCoeff (insert P S) w n * W (((N*n : ℕ) : ℝ)/Y)) := by
    simp only [harg]
    exact hscale
  have hcoeff (n : ℕ) : FiniteSFactor.outsideCoeff S w n = FiniteSFactor.outsideCoeff (insert P S) w n +
        if N ∣ n then w P * FiniteSFactor.outsideCoeff (insert P S) w (n/N) else 0 :=
    FiniteSFactor.restore_insert_prime S hS P hP hPS w
      hw.zero_of_not_squarefree hw.mul_of_isRelPrime n
  simpa only [compactSum, harg] using FiniteEulerRestoration.tsum_restore_one_prime hN
    (w P) (FiniteSFactor.outsideCoeff S w) (FiniteSFactor.outsideCoeff (insert P S) w)
    (fun n : ℕ => W ((n:ℝ)/Y)) hcoeff hbase hshift

theorem compact_sum_zero (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (S : Finset Id) (W : ℝ → ℂ) (b : ℝ) (hW : ∀ x, W x ≠ 0 → x ≤ b)
    {Y : ℝ} (hY : 0 < Y) (hsmall : b*Y < 1) : compactSum w S W Y = 0 := by
  unfold compactSum
  have hz (n : ℕ) : FiniteSFactor.outsideCoeff S w n * W ((n:ℝ)/Y) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [outsideCoeff_zero w hw, zero_mul]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hw : W ((n:ℝ)/Y) = 0 := by
      by_contra hc
      have h := (div_le_iff₀ hY).mp (hW _ hc)
      linarith only [h,hsmall,hn1]
    rw [hw, mul_zero]
  simp_rw [hz, tsum_zero]

private theorem prime_scale_rpow_le {N σ Y : ℝ} (hN : 2 ≤ N) (hσ : 1/2 ≤ σ) (hY : 0 < Y) :
    (Y/N)^σ ≤ (3/4)*Y^σ := by
  have hn : 0 < N := by linarith only [hN]
  have hs : (4/3:ℝ) ≤ (2:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hLower : (4/3:ℝ) ≤ N^σ := hs.trans <|
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ).trans
      (Real.rpow_le_rpow (by norm_num) hN (by linarith only [hσ]))
  rw [Real.div_rpow hY.le hn.le]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
  calc
    _ = ((3/4:ℝ)*Y^σ)*(4/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by positivity)

private theorem insert_bound (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (P : Id) (hP : Prime P) (hPS : P ∉ S)
    (W : ℝ → ℂ) {b C σ : ℝ} (hC : 0 ≤ C) (hσ : 1/2 ≤ σ)
    (hW : ∀ x, W x ≠ 0 → x ≤ b)
    (hbase : ∀ Y : ℝ, 0 < Y → ‖compactSum w S W Y‖ ≤ C*Y^σ) :
    ∀ Y : ℝ, 0 < Y → ‖compactSum w (insert P S) W Y‖ ≤ (4*C)*Y^σ := by
  let N : ℝ := Ideal.absNorm P
  have hN : 2 ≤ N := by
    have h0 : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 : Ideal.absNorm P ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    change 2 ≤ (Ideal.absNorm P : ℝ)
    exact_mod_cast (show 2 ≤ Ideal.absNorm P by omega)
  have hNp : 0 < N := by linarith only [hN]
  have H (d : ℕ) : ∀ Y : ℝ, 0 < Y → ⌊b*Y⌋₊ = d →
      ‖compactSum w (insert P S) W Y‖ ≤ (4*C)*Y^σ := by
    induction d using Nat.strong_induction_on with
    | ind d prev =>
      intro Y hY hd
      by_cases hs : b*Y < 1
      · rw [compact_sum_zero w hw (insert P S) W b hW hY hs, norm_zero]
        positivity
      have hdNat : 1 ≤ d := by rw [← hd]; exact (Nat.one_le_floor_iff _).mpr (le_of_not_gt hs)
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdNat
      have hlt : ⌊b*(Y/N)⌋₊ < d := by
        have hlt' := Nat.lt_floor_add_one (b*Y)
        rw [hd] at hlt'
        apply (Nat.floor_lt' (ne_of_gt (zero_lt_one.trans_le hdNat))).mpr
        rw [← mul_div_assoc, div_lt_iff₀ hNp]
        exact hlt'.trans_le (by nlinarith only [hd1, hN, mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hN)])
      have hrec := prev _ hlt (Y/N) (div_pos hY hNp) rfl
      have he := compact_sum_insert w hw S hS P hP hPS W b hW hY
      have he' : compactSum w (insert P S) W Y = compactSum w S W Y -
          w P * compactSum w (insert P S) W (Y/N) := by
        rw [he, add_sub_cancel_right]
      calc
        _ ≤ ‖compactSum w S W Y‖ + ‖w P * compactSum w (insert P S) W (Y/N)‖ := by
          rw [he']; exact norm_sub_le _ _
        _ ≤ C*Y^σ + (4*C)*(Y/N)^σ := by
          rw [norm_mul]
          exact add_le_add (hbase Y hY)
            ((mul_le_of_le_one_left (norm_nonneg _) (hw.norm_le_one P)).trans hrec)
        _ ≤ C*Y^σ + (4*C)*((3/4)*Y^σ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_scale_rpow_le hN hσ hY)
            (show 0 ≤ 4*C by positivity))
        _ = _ := by ring
  intro Y hY
  exact H _ Y hY rfl

private theorem union_bound (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (W : ℝ → ℂ) {b C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 1/2 ≤ σ) (hW : ∀ x, W x ≠ 0 → x ≤ b)
    (hbase : ∀ Y : ℝ, 0 < Y → ‖compactSum w S W Y‖ ≤ C*Y^σ) :
    ∀ T : Finset Id, (∀ P ∈ T, Prime P) → ∀ Y : ℝ, 0 < Y →
      ‖compactSum w (T∪S) W Y‖ ≤ (4:ℝ)^T.card*C*Y^σ := by
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using (fun _ : (∀ P ∈ (∅ : Finset Id), Prime P) => hbase)
  | @insert P T hnot ih =>
    intro hT Y hY
    have hpr := hT _ (Finset.mem_insert_self _ _)
    have hT' (Q : Id) (hQ : Q ∈ T) := hT Q (Finset.mem_insert_of_mem hQ)
    have hTS (Q : Id) (hQ : Q ∈ T∪S) := (Finset.mem_union.mp hQ).elim (hT' Q) (hS Q)
    have hsub := ih hT'
    rw [Finset.card_insert_of_notMem hnot, Finset.insert_union, pow_succ]
    by_cases hmem : P ∈ T∪S
    · rw [Finset.insert_eq_of_mem hmem]
      apply (hsub Y hY).trans
      have h : 0 ≤ (4:ℝ)^T.card*C*Y^σ := by positivity
      linarith only [h]
    · have h := insert_bound w hw (T∪S) hTS P hpr hmem W (by positivity) hσ hW hsub Y hY
      exact h.trans_eq (by ring)

/-- Inserting a moving ideal's prime support has a uniform, arbitrarily small norm cost. -/
theorem moving_mask_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (w : Id → ℂ), IsSquarefreeWeight w →
      ∀ (S : Finset Id), (∀ P ∈ S, Prime P) → ∀ (W : ℝ → ℂ) (b C σ : ℝ),
      0 ≤ C → 1/2 ≤ σ → (∀ x, W x ≠ 0 → x ≤ b) →
      (∀ Y : ℝ, 0 < Y → ‖compactSum w S W Y‖ ≤ C*Y^σ) →
      ∀ (M : Id), M ≠ 0 → ∀ Y : ℝ, 0 < Y →
        ‖compactSum w (primeSupport M∪S) W Y‖ ≤ D * C * (Ideal.absNorm M : ℝ)^ε * Y^σ := by
  obtain ⟨A,hA,hA'⟩ := OAI.SquarefreeDivisorBound.prime_support_subsets_bound (ε/2) (by positivity)
  refine ⟨A^2, by positivity, ?_⟩
  intro w hw S hS W b C σ hC hσ hW hbase M hM Y hY
  have hPr (P : Id) (hP : P ∈ primeSupport M) : Prime P :=
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have h := union_bound w hw S hS W hC hσ hW hbase (primeSupport M) hPr Y hY
  apply h.trans
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(primeSupport M).card) (hA' M hM) 2
  have hp : (((Ideal.absNorm M : ℝ)^(ε/2))^2) = (Ideal.absNorm M : ℝ)^ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    norm_num
  have hfour : ((2:ℝ)^(primeSupport M).card)^2 = (4:ℝ)^(primeSupport M).card := by
    rw [← pow_mul, Nat.mul_comm (primeSupport M).card 2, pow_mul]
    norm_num
  rw [hfour, mul_pow, hp] at hs
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hC)
    (Real.rpow_nonneg hY.le σ)
  exact ht.trans_eq (by ring)



#print axioms moving_mask_uniform

end GoldbachFiniteIdealMask
