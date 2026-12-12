import GbFiniteIdealMask

namespace GoldbachCompactL2MovingMask

open OAI
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachFiniteIdealMask
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def finiteL2 {ι : Type} (rows : Finset ι) (f : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i ∈ rows, ‖f i‖ ^ 2)

theorem finiteL2_nonneg {ι : Type} (rows : Finset ι) (f : ι → ℂ) : 0 ≤ finiteL2 rows f := Real.sqrt_nonneg _

theorem finiteL2_sq {ι : Type} (rows : Finset ι) (f : ι → ℂ) :
    finiteL2 rows f ^ 2 = ∑ i ∈ rows, ‖f i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem finiteL2_sub_le {ι : Type} (rows : Finset ι) (f g : ι → ℂ) :
    finiteL2 rows (fun i => f i - g i) ≤ finiteL2 rows f + finiteL2 rows g := by
  let C := ∑ i ∈ rows, ‖f i‖ * ‖g i‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hCross : C ≤ finiteL2 rows f * finiteL2 rows g := by
    apply (sq_le_sq₀ hC (mul_nonneg (finiteL2_nonneg _ _) (finiteL2_nonneg _ _))).mp
    rw [mul_pow, finiteL2_sq, finiteL2_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq rows (fun i => ‖f i‖) (fun i => ‖g i‖)
  apply (sq_le_sq₀ (finiteL2_nonneg _ _) (add_nonneg (finiteL2_nonneg _ _) (finiteL2_nonneg _ _))).mp
  rw [finiteL2_sq]
  calc
    _ ≤ ∑ i ∈ rows, (‖f i‖ + ‖g i‖) ^ 2 := Finset.sum_le_sum
      (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
    _ = finiteL2 rows f ^ 2 + finiteL2 rows g ^ 2 + 2 * C := by
      rw [finiteL2_sq, finiteL2_sq]
      simp only [C, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      have hh : (∑ i ∈ rows, 2 * ‖f i‖ * ‖g i‖) = ∑ i ∈ rows, 2 * (‖f i‖ * ‖g i‖) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hh]
      ring
    _ ≤ _ := by nlinarith only [hCross]

def compactL2 {ι : Type} (rows : Finset ι) (w : ι → Id → ℂ) (S : Finset Id)
    (W : ℝ → ℂ) (Y : ℝ) : ℝ :=
  finiteL2 rows (fun i => compactSum (w i) S W Y)

private theorem compactL2_insert_le {ι : Type} (rows : Finset ι) (w : ι → Id → ℂ)
    (hw : ∀ i ∈ rows, IsSquarefreeWeight (w i)) (S : Finset Id) (hS : ∀ P ∈ S, Prime P)
    (P : Id) (hP : Prime P) (hPS : P ∉ S) (W : ℝ → ℂ) (b Y : ℝ) (hY : 0 < Y)
    (hW : ∀ x, W x ≠ 0 → x ≤ b) :
    compactL2 rows w (insert P S) W Y ≤ compactL2 rows w S W Y + compactL2 rows w (insert P S) W (Y / N[P]) := by
  let f (i : ι) := compactSum (w i) S W Y
  let g (i : ι) := w i P * compactSum (w i) (insert P S) W (Y / N[P])
  have hTerm (i : ι) (hi : i ∈ rows) : compactSum (w i) (insert P S) W Y = f i - g i :=
    eq_sub_iff_add_eq.mpr (compact_sum_insert (w i) (hw i hi) S hS P hP hPS W b hW hY).symm
  have hExact : compactL2 rows w (insert P S) W Y = finiteL2 rows (fun i => f i - g i) :=
    congrArg Real.sqrt (Finset.sum_congr rfl (fun i hi =>
      congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) (hTerm i hi)))
  have hG : finiteL2 rows g ≤ compactL2 rows w (insert P S) W (Y / N[P]) := by
    change Real.sqrt (∑ i ∈ rows, ‖g i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ rows, ‖compactSum (w i) (insert P S) W (Y / N[P])‖ ^ 2)
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i hi
    let v := compactSum (w i) (insert P S) W (Y / N[P])
    change ‖w i P * v‖ ^ 2 ≤ ‖v‖ ^ 2
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_mul (w i P) v).le.trans (mul_le_of_le_one_left (norm_nonneg v) ((hw i hi).norm_le_one P))) 2
  exact hExact.le.trans ((finiteL2_sub_le rows f g).trans (add_le_add (le_refl (finiteL2 rows f)) hG))

private theorem prime_quarter_contract {N y : ℝ} (hN : 2 ≤ N) (hy : 0 < y) :
    (y / N) ^ (1 / 4 : ℝ) ≤ (9 / 10) * y ^ (1 / 4 : ℝ) := by
  have hn := (by norm_num : (0 : ℝ) < 2).trans_le hN
  have hNp : (10 / 9 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hn.le _) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hn.le, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact (show (10 / 9 : ℝ) ^ (4 : ℕ) ≤ 2 by norm_num).trans hN
  rw [Real.div_rpow hy.le hn.le]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
  calc
    _ = ((9 / 10 : ℝ) * y ^ (1 / 4 : ℝ)) * (10 / 9) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hNp (by positivity)

private theorem compactL2_insert_bound {ι : Type} (rows : Finset ι) (w : ι → Id → ℂ)
    (hw : ∀ i ∈ rows, IsSquarefreeWeight (w i)) (S : Finset Id) (hS : ∀ P ∈ S, Prime P)
    (P : Id) (hP : Prime P) (hPS : P ∉ S) (W : ℝ → ℂ) (b Y C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ x, W x ≠ 0 → x ≤ b)
    (hBase : ∀ y : ℝ, 0 < y → y ≤ Y → compactL2 rows w S W y ≤ C * y ^ (1 / 4 : ℝ)) :
    ∀ y : ℝ, 0 < y → y ≤ Y → compactL2 rows w (insert P S) W y ≤ (10 * C) * y ^ (1 / 4 : ℝ) := by
  let N := N[P]
  have hN : 2 ≤ N := by
    have h0 : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 : Ideal.absNorm P ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    change 2 ≤ (Ideal.absNorm P : ℝ)
    exact_mod_cast (show 2 ≤ Ideal.absNorm P by omega)
  have hNp : 0 < N := by linarith only [hN]
  have hBound (d : ℕ) : ∀ y : ℝ, 0 < y → y ≤ Y → ⌊b * y⌋₊ = d →
      compactL2 rows w (insert P S) W y ≤ (10 * C) * y ^ (1 / 4 : ℝ) := by
    induction d using Nat.strong_induction_on with
    | ind d prev =>
      intro y hy hyY hd
      by_cases hsmall : b * y < 1
      · have hZero : compactL2 rows w (insert P S) W y = 0 := by
          unfold compactL2 finiteL2
          have hsum : (∑ i ∈ rows, ‖compactSum (w i) (insert P S) W y‖ ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [compact_sum_zero (w i) (hw i hi) (insert P S) W b hW hy hsmall, norm_zero]
            norm_num
          rw [hsum, Real.sqrt_zero]
        rw [hZero]
        positivity
      have hdNat : 1 ≤ d := by rw [← hd]; exact (Nat.one_le_floor_iff _).mpr (le_of_not_gt hsmall)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdNat
      have hlt : ⌊b * (y / N)⌋₊ < d := by
        have hlt' := Nat.lt_floor_add_one (b * y)
        rw [hd] at hlt'
        apply (Nat.floor_lt' (ne_of_gt (zero_lt_one.trans_le hdNat))).mpr
        rw [← mul_div_assoc, div_lt_iff₀ hNp]
        exact hlt'.trans_le (by nlinarith only [hd1, hN, mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hN)])
      have hy' : 0 < y / N := div_pos hy hNp
      have hyY' := (div_le_self hy.le (by linarith only [hN] : 1 ≤ N)).trans hyY
      have hPrev := prev _ hlt (y / N) hy' hyY' rfl
      calc
        _ ≤ _ := compactL2_insert_le rows w hw S hS P hP hPS W b y hy hW
        _ ≤ C * y ^ (1 / 4 : ℝ) + (10 * C) * (y / N) ^ (1 / 4 : ℝ) := add_le_add (hBase y hy hyY) hPrev
        _ ≤ C * y ^ (1 / 4 : ℝ) + (10 * C) * ((9 / 10 : ℝ) * y ^ (1 / 4 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_quarter_contract hN hy) (by positivity))
        _ = _ := by ring
  exact fun y hy hyY => hBound _ y hy hyY rfl

/-- A prime mask common to a frequency block preserves any quarter-power
scale envelope for its ℓ² norm. The constant has arbitrarily small growth
in the norm of the mask. -/
theorem compactL2_moving_mask (ε : ℝ) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {ι : Type} (rows : Finset ι) (w : ι → Id → ℂ),
      (∀ i ∈ rows, IsSquarefreeWeight (w i)) → ∀ (S : Finset Id), (∀ P ∈ S, Prime P) →
      ∀ (W : ℝ → ℂ) (b Y C : ℝ), 0 ≤ C → (∀ x, W x ≠ 0 → x ≤ b) →
      (∀ y : ℝ, 0 < y → y ≤ Y → compactL2 rows w S W y ≤ C * y ^ (1 / 4 : ℝ)) →
      ∀ (M : Id), M ≠ 0 → ∀ y : ℝ, 0 < y → y ≤ Y →
        compactL2 rows w (primeSupport M ∪ S) W y ≤ C' * C * N[M] ^ ε * y ^ (1 / 4 : ℝ) := by
  obtain ⟨A, hA, hPow⟩ := OAI.SquarefreeDivisorBound.prime_support_subsets_bound (ε / 4) (by positivity)
  refine ⟨A ^ 4, by positivity, ?_⟩
  intro ι rows w hw S hS W b Y C hC hW hBase M hM y hy hyY
  have hUnion : ∀ T : Finset Id, (∀ P ∈ T, Prime P) → ∀ z : ℝ, 0 < z → z ≤ Y →
      compactL2 rows w (T ∪ S) W z ≤ (10 : ℝ) ^ T.card * C * z ^ (1 / 4 : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ z hz hzY
      simpa only [Finset.empty_union, Finset.card_empty, pow_zero, one_mul] using hBase z hz hzY
    | @insert P T hnot ih =>
      intro hT z hz hzY
      have hPr := hT P (Finset.mem_insert_self _ _)
      have hTP (Q : Id) (hQ : Q ∈ T) := hT Q (Finset.mem_insert_of_mem hQ)
      have hBoth (Q : Id) (hQ : Q ∈ T ∪ S) := (Finset.mem_union.mp hQ).elim (hTP Q) (hS Q)
      have hSmall := ih hTP
      rw [Finset.card_insert_of_notMem hnot, Finset.insert_union, pow_succ]
      by_cases hmem : P ∈ T ∪ S
      · rw [Finset.insert_eq_of_mem hmem]
        apply (hSmall z hz hzY).trans
        have hn : 0 ≤ (10 : ℝ) ^ T.card * C * z ^ (1 / 4 : ℝ) := by positivity
        linarith only [hn]
      · exact (compactL2_insert_bound rows w hw (T ∪ S) hBoth P hPr hmem W b Y
          ((10 : ℝ) ^ T.card * C) (by positivity) hW hSmall z hz hzY).trans_eq (by ring)
  have hMPr (P : Id) (hP : P ∈ primeSupport M) : Prime P :=
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have h10 : (10 : ℝ) ^ (primeSupport M).card ≤ (A ^ 4) * N[M] ^ ε := by
    have h2 := hPow M hM
    calc
      _ ≤ ((2 : ℝ) ^ 4) ^ (primeSupport M).card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2 : ℝ) ^ (primeSupport M).card) ^ 4 := by rw [← pow_mul, Nat.mul_comm 4, pow_mul]
      _ ≤ (A * N[M] ^ (ε / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), show ε / 4 * ((4 : ℕ) : ℝ) = ε by push_cast; ring]
  exact (hUnion (primeSupport M) hMPr y hy hyY).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 hC) (by positivity)).trans_eq (by ring))

#print axioms finiteL2_sub_le
#print axioms compactL2_moving_mask

end
end GoldbachCompactL2MovingMask
