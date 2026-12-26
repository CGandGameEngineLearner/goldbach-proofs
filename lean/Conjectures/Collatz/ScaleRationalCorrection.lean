import Mathlib

namespace ScaleRationalCorrectionProof

private def T (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def Tn (k x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k

private def cQ (x : ℕ) : ℚ :=
  if x % 2 = 0 then 1 else 3

private def oddCount (k x : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => Tn j x % 2 = 1)).card

private lemma Tn_zero (x : ℕ) : Tn 0 x = x := rfl

private lemma Tn_succ (k x : ℕ) : Tn (k + 1) x = T (Tn k x) := rfl

private lemma Tn_add (a b x : ℕ) : Tn (a + b) x = Tn b (Tn a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, Tn_succ, Tn_succ, ih]

private lemma Tn_succ' (k x : ℕ) : Tn (k + 1) x = Tn k (T x) := by
  have h := Tn_add 1 k x
  rw [Nat.add_comm] at h
  exact h

private lemma T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  split_ifs with h <;> omega

private lemma Tn_pos {x : ℕ} (k : ℕ) (hx : 0 < x) : 0 < Tn k x := by
  induction k with
  | zero => exact hx
  | succ k ih => exact T_pos ih

private lemma oddCount_zero (x : ℕ) : oddCount 0 x = 0 := by
  simp [oddCount]

private lemma oddCount_succ (k x : ℕ) :
    oddCount (k + 1) x = oddCount k x + (if Tn k x % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

private lemma oddCount_add (a b x : ℕ) :
    oddCount (a + b) x = oddCount a x + oddCount b (Tn a x) := by
  induction b with
  | zero => simp [oddCount_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount_succ, oddCount_succ, ih, Tn_add]
    omega

private lemma oddCount_succ' (k x : ℕ) :
    oddCount (k + 1) x = (if x % 2 = 1 then 1 else 0) + oddCount k (T x) := by
  have h := oddCount_add 1 k x
  rw [Nat.add_comm] at h
  rw [h, oddCount_succ, oddCount_zero, Tn_zero, zero_add]
  rfl

private lemma cQ_eq_three_pow (x : ℕ) :
    cQ x = (3 : ℚ) ^ (if x % 2 = 1 then 1 else 0) := by
  unfold cQ
  by_cases h : x % 2 = 0
  · have h1 : x % 2 ≠ 1 := by omega
    simp [h]
  · have h1 : x % 2 = 1 := by omega
    simp [h1]

private lemma cQ_real_eq_three_pow (x : ℕ) :
    (cQ x : ℝ) = (3 : ℝ) ^ (if x % 2 = 1 then 1 else 0) := by
  rw [cQ_eq_three_pow]
  split_ifs <;> norm_num

private lemma two_mul_T_eq (x : ℕ) :
    (2 : ℚ) * (T x : ℚ) = cQ x * (x : ℚ) + (if x % 2 = 1 then 1 else 0) := by
  by_cases h : x % 2 = 0
  · have h1 : x % 2 ≠ 1 := by omega
    have h2 : 2 * (x / 2) = x := by omega
    simp only [T, cQ, h, h1, ↓reduceIte, one_mul, add_zero]
    exact_mod_cast h2
  · have h1 : x % 2 = 1 := by omega
    have h2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    simp only [T, cQ, h, h1, ↓reduceIte]
    exact_mod_cast h2

private lemma two_mul_T_real (x : ℕ) :
    (2 : ℝ) * (T x : ℝ) = (cQ x : ℝ) * (x : ℝ) + (if x % 2 = 1 then 1 else 0) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (two_mul_T_eq x)
  by_cases hx : x % 2 = 1 <;> simpa [hx] using h

/-- Parity word of length `L` starting at `x`. -/
private def word (L x : ℕ) : Fin L → Bool :=
  fun j => decide (Tn j.1 x % 2 = 1)

private def popcount {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => w j = true)).card

private lemma popcount_word (L x : ℕ) : popcount (word L x) = oddCount L x := by
  unfold popcount word oddCount
  refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
    simp [Finset.mem_filter, Finset.mem_range, j.2, hj]
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩

private lemma word_eq_imp_mod_eq (L : ℕ) :
    ∀ x y : ℕ, word L x = word L y → x % 2 ^ L = y % 2 ^ L := by
  induction L with
  | zero =>
    intro x y _
    simp [Nat.mod_one]
  | succ L ih =>
    intro x y hxy
    have h0 : x % 2 = y % 2 := by
      have h := congrFun hxy ⟨0, Nat.succ_pos L⟩
      simp only [word, Tn_zero] at h
      by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp_all <;> omega
    have htail : word L (T x) = word L (T y) := by
      funext j
      have h := congrFun hxy j.succ
      simpa [word, Tn_succ'] using h
    have hTmod : T x % 2 ^ L = T y % 2 ^ L := ih (T x) (T y) htail
    have h2pow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    by_cases hx : x % 2 = 0
    · have hy : y % 2 = 0 := by omega
      have hTx : T x = x / 2 := by simp [T, hx]
      have hTy : T y = y / 2 := by simp [T, hy]
      rw [hTx, hTy] at hTmod
      have h1 : x = 2 * (x / 2) := by omega
      have h2 : y = 2 * (y / 2) := by omega
      rw [h2pow]
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hTmod]
    · have hx1 : x % 2 = 1 := by omega
      have hy1 : y % 2 = 1 := by omega
      have hy0 : y % 2 ≠ 0 := by omega
      have hTx : 2 * T x = 3 * x + 1 := by simp [T, hx]; omega
      have hTy : 2 * T y = 3 * y + 1 := by simp [T, hy0]; omega
      have hmul : (2 * T x) % (2 ^ (L + 1)) = (2 * T y) % (2 ^ (L + 1)) := by
        rw [h2pow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hTmod]
      rw [hTx, hTy] at hmul
      have h3x : (3 * x) % (2 ^ (L + 1)) = (3 * y) % (2 ^ (L + 1)) := by
        have hmodeq : 3 * x + 1 ≡ 3 * y + 1 [MOD 2 ^ (L + 1)] := hmul
        exact Nat.ModEq.add_right_cancel' 1 hmodeq
      have hcop : Nat.Coprime 3 (2 ^ (L + 1)) :=
        Nat.Coprime.pow_right (L + 1) (by decide)
      exact Nat.ModEq.cancel_left_of_coprime hcop.symm h3x

private lemma Tn_mul_pow_two_le (L x : ℕ) :
    Tn L x * 2 ^ L ≤ 3 ^ (oddCount L x) * (x + 2 ^ L) := by
  induction L with
  | zero => simp [Tn_zero, oddCount_zero]
  | succ L ih =>
    rw [Tn_succ, oddCount_succ]
    by_cases h : Tn L x % 2 = 0
    · have h1 : Tn L x % 2 ≠ 1 := by omega
      have hT : 2 * T (Tn L x) = Tn L x := by rw [T, if_pos h]; omega
      simp only [h1, ↓reduceIte, add_zero]
      calc T (Tn L x) * 2 ^ (L + 1)
          = (2 * T (Tn L x)) * 2 ^ L := by ring
        _ = Tn L x * 2 ^ L := by rw [hT]
        _ ≤ 3 ^ oddCount L x * (x + 2 ^ L) := ih
        _ ≤ 3 ^ oddCount L x * (x + 2 ^ (L + 1)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ L)) x)
    · have h1 : Tn L x % 2 = 1 := by omega
      have hT : 2 * T (Tn L x) = 3 * Tn L x + 1 := by
        rw [T, if_neg h]; omega
      simp only [h1, ↓reduceIte]
      have h3ge1 : 1 ≤ 3 ^ (oddCount L x + 1) := Nat.one_le_pow _ _ (by omega)
      calc T (Tn L x) * 2 ^ (L + 1)
          = (2 * T (Tn L x)) * 2 ^ L := by ring
        _ = 3 * (Tn L x * 2 ^ L) + 2 ^ L := by rw [hT]; ring
        _ ≤ 3 * (3 ^ oddCount L x * (x + 2 ^ L)) + 3 ^ (oddCount L x + 1) * 2 ^ L := by
            apply Nat.add_le_add
            · exact Nat.mul_le_mul_left 3 ih
            · exact Nat.le_mul_of_pos_left _ h3ge1
        _ = 3 ^ (oddCount L x + 1) * (x + 2 ^ (L + 1)) := by ring

private lemma sum_pow_popcount (L : ℕ) (a : ℚ) :
    ∑ w : Fin L → Bool, a ^ popcount w = (1 + a) ^ L := by
  induction L with
  | zero =>
    simp [popcount]
  | succ L ih =>
    let e : (Fin (L + 1) → Bool) ≃ Bool × (Fin L → Bool) :=
      { toFun := fun w => (w 0, fun j => w j.succ)
        invFun := fun p j => Fin.cases p.1 p.2 j
        left_inv := fun w => by funext j; cases j using Fin.cases <;> rfl
        right_inv := fun ⟨b, w⟩ => by simp }
    rw [← Equiv.sum_comp e.symm]
    have hpop : ∀ p : Bool × (Fin L → Bool),
        popcount (e.symm p) = (if p.1 = true then 1 else 0) + popcount p.2 := by
      intro ⟨b, w⟩
      unfold popcount
      rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
      have hmap :
          (Finset.univ.map ⟨Fin.succ, Fin.succ_injective L⟩).filter
            (fun j : Fin (L + 1) => e.symm (b, w) j = true) =
          (Finset.univ.filter (fun j : Fin L => w j = true)).map
            ⟨Fin.succ, Fin.succ_injective L⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨k, rfl⟩, hk⟩
          exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, rfl⟩, hk⟩
      have hnotmem : (0 : Fin (L + 1)) ∉
          (Finset.univ.map ⟨Fin.succ, Fin.succ_injective L⟩).filter
            (fun j : Fin (L + 1) => e.symm (b, w) j = true) := by
        simp [Fin.succ_ne_zero]
      have h0 : e.symm (b, w) 0 = b := rfl
      rw [h0]
      by_cases hb : b = true
      · rw [if_pos hb, if_pos hb, Finset.card_insert_of_notMem hnotmem, hmap, Finset.card_map]
        dsimp only
        omega
      · rw [if_neg hb, if_neg hb, zero_add, hmap, Finset.card_map]
    simp_rw [hpop, Fintype.sum_prod_type]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_add, pow_one, ← Finset.mul_sum, ih]
    ring

private lemma card_bad_words_le (r : ℕ) :
    ((Finset.univ.filter (fun w : Fin (40 * r) → Bool =>
      2 ^ (38 * r) ≤ 3 ^ popcount w)).card : ℚ) ≤
    (2 / 3 : ℚ) ^ r * (2 : ℚ) ^ (40 * r) := by
  let S := Finset.univ.filter (fun w : Fin (40 * r) → Bool =>
    2 ^ (38 * r) ≤ 3 ^ popcount w)
  have hterm : ∀ w ∈ S, (2 : ℚ) ^ (19 * r) ≤ (26 / 15 : ℚ) ^ popcount w := by
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hsq : ((2 : ℚ) ^ (19 * r)) ^ 2 ≤ ((26 / 15 : ℚ) ^ popcount w) ^ 2 := by
      have h1 : ((2 : ℚ) ^ (19 * r)) ^ 2 = (2 : ℚ) ^ (38 * r) := by
        rw [← pow_mul]; congr 1; ring
      have h2 : (2 : ℚ) ^ (38 * r) ≤ (3 : ℚ) ^ popcount w := by exact_mod_cast hw
      have h3 : (3 : ℚ) ^ popcount w ≤ ((26 / 15 : ℚ) ^ 2) ^ popcount w := by
        gcongr; norm_num
      have h4 : ((26 / 15 : ℚ) ^ 2) ^ popcount w = ((26 / 15 : ℚ) ^ popcount w) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      linarith
    nlinarith [pow_nonneg (show (0 : ℚ) ≤ 26 / 15 by norm_num) (popcount w),
               pow_nonneg (show (0 : ℚ) ≤ 2 by norm_num) (19 * r)]
  have hsum_le : (S.card : ℚ) * (2 : ℚ) ^ (19 * r) ≤ (41 / 15 : ℚ) ^ (40 * r) := by
    calc (S.card : ℚ) * (2 : ℚ) ^ (19 * r)
        = ∑ _w ∈ S, (2 : ℚ) ^ (19 * r) := by simp
      _ ≤ ∑ w ∈ S, (26 / 15 : ℚ) ^ popcount w := Finset.sum_le_sum hterm
      _ ≤ ∑ w : Fin (40 * r) → Bool, (26 / 15 : ℚ) ^ popcount w :=
          Finset.sum_le_univ_sum_of_nonneg (fun w => by positivity)
      _ = (1 + 26 / 15 : ℚ) ^ (40 * r) := sum_pow_popcount (40 * r) (26 / 15)
      _ = (41 / 15 : ℚ) ^ (40 * r) := by norm_num
  have hbase : ((41 / 15 : ℚ) ^ 40) ≤ (2 / 3 : ℚ) * ((2 : ℚ) ^ 40 * (2 : ℚ) ^ 19) := by
    norm_num
  have hpow : (41 / 15 : ℚ) ^ (40 * r) ≤
      (2 / 3 : ℚ) ^ r * (2 : ℚ) ^ (40 * r) * (2 : ℚ) ^ (19 * r) := by
    calc (41 / 15 : ℚ) ^ (40 * r)
        = ((41 / 15 : ℚ) ^ 40) ^ r := by rw [pow_mul]
      _ ≤ ((2 / 3 : ℚ) * ((2 : ℚ) ^ 40 * (2 : ℚ) ^ 19)) ^ r := by gcongr
      _ = (2 / 3 : ℚ) ^ r * (2 : ℚ) ^ (40 * r) * (2 : ℚ) ^ (19 * r) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (19 * r) := by positivity
  nlinarith

/-- In `[2^m, 2^(m+1))` with `L ≤ m`, at most `2^(m-L)` integers have a given residue mod `2^L`. -/
private lemma card_Ico_mod_le {m L a : ℕ} (hLm : L ≤ m) :
    ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => x % 2 ^ L = a)).card ≤
      2 ^ (m - L) := by
  have h2L : 0 < 2 ^ L := by positivity
  have hpow : 2 ^ m = 2 ^ (m - L) * 2 ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hLm]
  have hcard :
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => x % 2 ^ L = a)).card ≤
      (Finset.Ico (2 ^ (m - L)) (2 * 2 ^ (m - L))).card := by
    refine Finset.card_le_card_of_injOn (fun x => x / 2 ^ L) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
      simp only [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · exact (Nat.le_div_iff_mul_le h2L).mpr (by rw [← hpow]; exact hx.1.1)
      · exact (Nat.div_lt_iff_lt_mul h2L).mpr (by
          have : 2 * 2 ^ (m - L) * 2 ^ L = 2 ^ (m + 1) := by
            rw [mul_assoc, ← hpow]; ring
          rw [this]; exact hx.1.2)
    · intro x hx y hy hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hdiv
      have hxm := Nat.div_add_mod x (2 ^ L)
      have hym := Nat.div_add_mod y (2 ^ L)
      rw [← hxm, ← hym, hdiv, hx.2, hy.2]
  simpa [Nat.card_Ico, two_mul] using hcard

/-- Number of integers in `[2^m, 2^(m+1))` whose length-`40r` word is bad. -/
private lemma card_Ico_bad_le {m : ℕ} (hm : 80 ≤ m) :
    let r := m / 40
    let L := 40 * r
    (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
      (fun x => 2 ^ (38 * r) ≤ 3 ^ oddCount L x)).card : ℝ) ≤
      (2 / 3 : ℝ) ^ r * (2 : ℝ) ^ m := by
  intro r L
  have hLm : L ≤ m := Nat.mul_div_le m 40
  let B := Finset.univ.filter (fun w : Fin L → Bool => 2 ^ (38 * r) ≤ 3 ^ popcount w)
  let X := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => 2 ^ (38 * r) ≤ 3 ^ oddCount L x)
  have hsub : X ⊆ B.biUnion (fun w =>
      (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => word L x = w)) := by
    intro x hx
    simp only [X, B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨word L x, by rw [popcount_word]; exact hx.2, hx.1, rfl⟩
  have hcard_le : X.card ≤ B.card * 2 ^ (m - L) := by
    calc X.card
        ≤ (B.biUnion (fun w =>
            (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => word L x = w))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ B, ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => word L x = w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ B, 2 ^ (m - L) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          by_cases hne : ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => word L x = w)).Nonempty
          · obtain ⟨x₀, hx₀⟩ := hne
            simp only [Finset.mem_filter] at hx₀
            have hle : ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => word L x = w)).card ≤
                ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
                  (fun x => x % 2 ^ L = x₀ % 2 ^ L)).card := by
              refine Finset.card_le_card (fun x hx => ?_)
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, word_eq_imp_mod_eq L x x₀ (hx.2.trans hx₀.2.symm)⟩
            exact hle.trans (card_Ico_mod_le hLm)
          · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      _ = B.card * 2 ^ (m - L) := by simp
  have hQ : (X.card : ℚ) ≤ (2 / 3 : ℚ) ^ r * (2 : ℚ) ^ m := by
    have h1 : (X.card : ℚ) ≤ (B.card : ℚ) * (2 : ℚ) ^ (m - L) := by exact_mod_cast hcard_le
    have h2 := card_bad_words_le r
    have h3 : (2 : ℚ) ^ L * (2 : ℚ) ^ (m - L) = (2 : ℚ) ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hLm]
    calc (X.card : ℚ)
        ≤ (B.card : ℚ) * (2 : ℚ) ^ (m - L) := h1
      _ ≤ ((2 / 3 : ℚ) ^ r * (2 : ℚ) ^ L) * (2 : ℚ) ^ (m - L) := by gcongr
      _ = (2 / 3 : ℚ) ^ r * ((2 : ℚ) ^ L * (2 : ℚ) ^ (m - L)) := by ring
      _ = (2 / 3 : ℚ) ^ r * (2 : ℚ) ^ m := by rw [h3]
  have hR : ((X.card : ℚ) : ℝ) ≤ (((2 / 3 : ℚ) ^ r * (2 : ℚ) ^ m : ℚ) : ℝ) :=
    Rat.cast_le.mpr hQ
  simpa only [X, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hR

/-- Dyadic visit bound for any injective (cycle-free) Collatz segment of length `k`. -/
private lemma dyadic_visit_bound {x₀ k m : ℕ} (hm : 80 ≤ m)
    (hinj : ∀ i j, i < k → j < k → Tn i x₀ = Tn j x₀ → i = j) :
    (((Finset.range k).filter (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))).card : ℝ) ≤
      (m : ℝ) + 2 * (2 / 3 : ℝ) ^ (m / 40) * (2 : ℝ) ^ m := by
  let r := m / 40
  let L := 40 * r
  have hr2 : 2 ≤ r := by omega
  have hLm : L ≤ m := Nat.mul_div_le m 40
  let A := (Finset.range k).filter (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))
  let A_tail := A.filter (fun j => k ≤ j + L)
  let A_bad := A.filter (fun j => j + L < k ∧ 2 ^ (38 * r) ≤ 3 ^ oddCount L (Tn j x₀))
  let A_good := A.filter (fun j => j + L < k ∧ 3 ^ oddCount L (Tn j x₀) < 2 ^ (38 * r))
  have hcov : A ⊆ A_tail ∪ (A_bad ∪ A_good) := by
    intro j hj
    simp only [A_tail, A_bad, A_good, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : k ≤ j + L
    · exact Or.inl ⟨hj, h1⟩
    · by_cases h2 : 2 ^ (38 * r) ≤ 3 ^ oddCount L (Tn j x₀)
      · exact Or.inr (Or.inl ⟨hj, by omega, h2⟩)
      · exact Or.inr (Or.inr ⟨hj, by omega, by omega⟩)
  -- 1. Tail bound: at most L ≤ m elements
  have htail : A_tail.card ≤ m := by
    have hsub : A_tail ⊆ Finset.Ico (k - L) k := by
      intro j hj
      simp only [A_tail, A, Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    calc A_tail.card ≤ (Finset.Ico (k - L) k).card := Finset.card_le_card hsub
      _ = k - (k - L) := Nat.card_Ico _ _
      _ ≤ L := by omega
      _ ≤ m := hLm
  -- 2. Bad bound: injective map j ↦ Tn j x₀ into bad elements of Ico
  have hbad : (A_bad.card : ℝ) ≤ (2 / 3 : ℝ) ^ r * (2 : ℝ) ^ m := by
    have hle : A_bad.card ≤
        ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
          (fun x => 2 ^ (38 * r) ≤ 3 ^ oddCount L x)).card := by
      refine Finset.card_le_card_of_injOn (fun j => Tn j x₀) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, A_bad, A, Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hj.1.2, hj.2.2⟩)
      · intro i hi j hj hij
        simp only [Finset.mem_coe, A_bad, A, Finset.mem_filter, Finset.mem_range] at hi hj
        exact hinj i j hi.1.1 hj.1.1 hij
    exact (Nat.cast_le.mpr hle).trans (card_Ico_bad_le hm)
  -- 3. Good bound: injective map j ↦ Tn (j + L) x₀ into range (2 ^ (m - r))
  have hgood : A_good.card ≤ 2 ^ (m - r) := by
    have hle : A_good.card ≤ (Finset.range (2 ^ (m - r))).card := by
      refine Finset.card_le_card_of_injOn (fun j => Tn (j + L) x₀) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, A_good, A, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj
        simp only [Finset.mem_coe, Finset.mem_range]
        have hstep := Tn_mul_pow_two_le L (Tn j x₀)
        rw [← Tn_add] at hstep
        have hxlt : Tn j x₀ + 2 ^ L < 4 * 2 ^ m := by
          have h1 : 2 ^ L ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hLm
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          have h3 : Tn j x₀ < 2 ^ (m + 1) := hj.1.2.2
          omega
        have hmul : Tn (j + L) x₀ * 2 ^ L < 2 ^ (38 * r) * (4 * 2 ^ m) := by
          calc Tn (j + L) x₀ * 2 ^ L
              ≤ 3 ^ oddCount L (Tn j x₀) * (Tn j x₀ + 2 ^ L) := hstep
            _ < 2 ^ (38 * r) * (4 * 2 ^ m) := by
                exact Nat.mul_lt_mul_of_lt_of_le' hj.2.2 (Nat.le_of_lt hxlt) (by positivity)
        have hpow_eq : 2 ^ (38 * r) * (4 * 2 ^ m) = 2 ^ (m - 2 * r + 2) * 2 ^ L := by
          have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [h4]
          have he : 38 * r + (2 + m) = (m - 2 * r + 2) + 40 * r := by omega
          calc 2 ^ (38 * r) * (2 ^ 2 * 2 ^ m)
              = 2 ^ (38 * r + (2 + m)) := by rw [← pow_add, ← pow_add]
            _ = 2 ^ ((m - 2 * r + 2) + L) := by rw [he]
            _ = 2 ^ (m - 2 * r + 2) * 2 ^ L := by rw [pow_add]
        rw [hpow_eq] at hmul
        have hlt1 : Tn (j + L) x₀ < 2 ^ (m - 2 * r + 2) :=
          Nat.lt_of_mul_lt_mul_right hmul
        have hexp : m - 2 * r + 2 ≤ m - r := by omega
        exact hlt1.trans_le (Nat.pow_le_pow_right (by omega) hexp)
      · intro i hi j hj hij
        simp only [Finset.mem_coe, A_good, A, Finset.mem_filter, Finset.mem_range] at hi hj
        have h := hinj (i + L) (j + L) hi.2.1 hj.2.1 hij
        omega
    simpa using hle
  have hgoodR : (A_good.card : ℝ) ≤ (2 / 3 : ℝ) ^ r * (2 : ℝ) ^ m := by
    have h1 : (A_good.card : ℝ) ≤ (2 : ℝ) ^ (m - r) := by exact_mod_cast hgood
    have h2 : (2 : ℝ) ^ (m - r) = (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ m := by
      have hrm : r ≤ m := by omega
      have hmul : (2 : ℝ) ^ r * (2 : ℝ) ^ (m - r) = (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hrm]
      have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
      rw [one_div, inv_pow, ← div_eq_inv_mul, eq_div_iff hpos]
      linarith
    have h3 : (1 / 2 : ℝ) ^ r ≤ (2 / 3 : ℝ) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) r
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
  have htot : A.card ≤ A_tail.card + (A_bad.card + A_good.card) :=
    (Finset.card_le_card hcov).trans
      (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have htotR : (A.card : ℝ) ≤ (A_tail.card : ℝ) + ((A_bad.card : ℝ) + (A_good.card : ℝ)) := by
    exact_mod_cast htot
  have htailR : (A_tail.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast htail
  linarith

private lemma nat_div_two_pow_le (m : ℕ) : (m : ℝ) / (2 : ℝ) ^ m ≤ (2 / 3 : ℝ) ^ (m / 40) := by
  by_cases hm : m < 40
  · have hdiv0 : m / 40 = 0 := Nat.div_eq_of_lt hm
    rw [hdiv0, pow_zero, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  · have hm7 : 7 ≤ m := by omega
    have h1 : ∀ n : ℕ, 7 ≤ n → (n : ℝ) ≤ (4 / 3 : ℝ) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 7
        · have hk6 : k = 6 := by omega
          subst hk6
          norm_num
        · have ih' := ih (by omega)
          have hkR : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 7 ≤ k by omega)
          push_cast
          have hstep : (4 / 3 : ℝ) ^ (k + 1) = (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ k := by ring
          rw [hstep]
          nlinarith
    have h2 : (m : ℝ) / (2 : ℝ) ^ m ≤ (2 / 3 : ℝ) ^ m := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      calc (m : ℝ) ≤ (4 / 3 : ℝ) ^ m := h1 m hm7
        _ = (2 / 3 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    have h3 : (2 / 3 : ℝ) ^ m ≤ (2 / 3 : ℝ) ^ (m / 40) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self m 40)
    linarith

/-- Sum of `1 / (3 * Tn j x₀)` over an injective segment staying `≥ 2 ^ (40 * r₀)` with `r₀ ≥ 2`. -/
private lemma sum_inv_le_of_inj {x₀ k r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    (hge : ∀ j < k, 2 ^ (40 * r₀) ≤ Tn j x₀)
    (hinj : ∀ i j, i < k → j < k → Tn i x₀ = Tn j x₀ → i = j) :
    ∑ j ∈ Finset.range k, (if Tn j x₀ % 2 = 1 then 1 / (3 * (Tn j x₀ : ℝ)) else 0) ≤
      120 * (2 / 3 : ℝ) ^ r₀ := by
  -- Find an upper bound M on Nat.log 2 (Tn j x₀) for j < k
  let M : ℕ := (Finset.range k).sup (fun j => Nat.log 2 (Tn j x₀)) + 1
  let R : ℕ := M / 40 + 1
  have hMR : M ≤ 40 * R := by omega
  have hpart : ∀ j ∈ Finset.range k,
      ∃ m ∈ Finset.Ico (40 * r₀) (40 * R),
        Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    let m := Nat.log 2 (Tn j x₀)
    have hpos : 0 < Tn j x₀ := by
      have h1 := hge j hj
      have h2 : 0 < 2 ^ (40 * r₀) := by positivity
      omega
    have hlo : 2 ^ m ≤ Tn j x₀ := Nat.pow_log_le_self 2 (by omega)
    have hhi : Tn j x₀ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (Tn j x₀)
    have hm_ge : 40 * r₀ ≤ m := by
      have h1 := hge j hj
      have h2 : Nat.log 2 (2 ^ (40 * r₀)) ≤ m := Nat.log_mono_right h1
      rwa [Nat.log_pow (by decide)] at h2
    have hm_lt : m < 40 * R := by
      have h1 : m ≤ (Finset.range k).sup (fun j => Nat.log 2 (Tn j x₀)) :=
        Finset.le_sup (f := fun j => Nat.log 2 (Tn j x₀)) (Finset.mem_range.mpr hj)
      omega
    exact ⟨m, Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩, Finset.mem_Ico.mpr ⟨hlo, hhi⟩⟩
  have hsum1 :
      ∑ j ∈ Finset.range k, (if Tn j x₀ % 2 = 1 then 1 / (3 * (Tn j x₀ : ℝ)) else 0) ≤
      ∑ m ∈ Finset.Ico (40 * r₀) (40 * R),
        (((Finset.range k).filter
          (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))).card : ℝ) /
          (3 * (2 : ℝ) ^ m) := by
    calc ∑ j ∈ Finset.range k, (if Tn j x₀ % 2 = 1 then 1 / (3 * (Tn j x₀ : ℝ)) else 0)
        ≤ ∑ j ∈ Finset.range k, (1 / (3 * (Tn j x₀ : ℝ))) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs
          · exact le_rfl
          · positivity
      _ ≤ ∑ m ∈ Finset.Ico (40 * r₀) (40 * R),
            ∑ j ∈ (Finset.range k).filter
              (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1))),
              (1 / (3 * (Tn j x₀ : ℝ))) := by
          have hsub : Finset.range k ⊆ (Finset.Ico (40 * r₀) (40 * R)).biUnion
              (fun m => (Finset.range k).filter
                (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))) := by
            intro j hj
            obtain ⟨m, hm, hmem⟩ := hpart j hj
            exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hj, hmem⟩⟩
          have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (40 * r₀) (40 * R)) : Set ℕ)
              (fun m => (Finset.range k).filter
                (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))) := by
            intro m₁ _ m₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro j hj₁ hj₂
            simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hlt
              omega
            · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by decide) hlt
              omega
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ Finset.Ico (40 * r₀) (40 * R),
            (((Finset.range k).filter
              (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))).card : ℝ) /
              (3 * (2 : ℝ) ^ m) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          calc ∑ j ∈ (Finset.range k).filter
                (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1))),
                (1 / (3 * (Tn j x₀ : ℝ)))
              ≤ ∑ _j ∈ (Finset.range k).filter
                  (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1))),
                  (1 / (3 * (2 : ℝ) ^ m)) := by
                refine Finset.sum_le_sum (fun j hj => ?_)
                simp only [Finset.mem_filter, Finset.mem_Ico] at hj
                have h2m : (2 : ℝ) ^ m ≤ (Tn j x₀ : ℝ) := by exact_mod_cast hj.2.1
                have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ m := by positivity
                exact one_div_le_one_div_of_le hpos (by linarith)
            _ = (((Finset.range k).filter
                  (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))).card : ℝ) /
                  (3 * (2 : ℝ) ^ m) := by
                simp [div_eq_mul_inv]
  have hsum2 :
      ∑ m ∈ Finset.Ico (40 * r₀) (40 * R),
        (((Finset.range k).filter
          (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))).card : ℝ) /
          (3 * (2 : ℝ) ^ m) ≤
      ∑ m ∈ Finset.Ico (40 * r₀) (40 * R), (2 / 3 : ℝ) ^ (m / 40) := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm80 : 80 ≤ m := by
      simp only [Finset.mem_Ico] at hm
      omega
    have hbd := dyadic_visit_bound hm80 hinj
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdiv :
        (((Finset.range k).filter
          (fun j => Tn j x₀ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)))).card : ℝ) /
          (3 * (2 : ℝ) ^ m) ≤
        ((m : ℝ) / (2 : ℝ) ^ m + 2 * (2 / 3 : ℝ) ^ (m / 40)) / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : ((m : ℝ) / (2 : ℝ) ^ m + 2 * (2 / 3 : ℝ) ^ (m / 40)) * (3 * (2 : ℝ) ^ m) =
          3 * ((m : ℝ) + 2 * (2 / 3 : ℝ) ^ (m / 40) * (2 : ℝ) ^ m) := by
        field_simp [h2pos.ne']
      linarith
    have hmle := nat_div_two_pow_le m
    linarith
  have hsum3 :
      ∑ m ∈ Finset.Ico (40 * r₀) (40 * R), (2 / 3 : ℝ) ^ (m / 40) ≤
        120 * (2 / 3 : ℝ) ^ r₀ := by
    by_cases hle : r₀ ≤ R
    · have hblock : ∀ r : ℕ,
          ∑ m ∈ Finset.Ico (40 * r) (40 * (r + 1)), (2 / 3 : ℝ) ^ (m / 40) =
            40 * (2 / 3 : ℝ) ^ r := by
        intro r
        have heq : ∀ m ∈ Finset.Ico (40 * r) (40 * (r + 1)), m / 40 = r := by
          intro m hm
          simp only [Finset.mem_Ico] at hm
          omega
        calc ∑ m ∈ Finset.Ico (40 * r) (40 * (r + 1)), (2 / 3 : ℝ) ^ (m / 40)
            = ∑ _m ∈ Finset.Ico (40 * r) (40 * (r + 1)), (2 / 3 : ℝ) ^ r :=
              Finset.sum_congr rfl (fun m hm => by rw [heq m hm])
          _ = ((Finset.Ico (40 * r) (40 * (r + 1))).card : ℝ) * (2 / 3 : ℝ) ^ r := by simp
          _ = 40 * (2 / 3 : ℝ) ^ r := by
              rw [Nat.card_Ico, show 40 * (r + 1) - 40 * r = 40 by omega]; norm_num
      have hsplit : ∀ n : ℕ,
          ∑ m ∈ Finset.Ico (40 * r₀) (40 * (r₀ + n)), (2 / 3 : ℝ) ^ (m / 40) =
            40 * ∑ t ∈ Finset.range n, (2 / 3 : ℝ) ^ (r₀ + t) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hIco : Finset.Ico (40 * r₀) (40 * (r₀ + (n + 1))) =
              Finset.Ico (40 * r₀) (40 * (r₀ + n)) ∪
                Finset.Ico (40 * (r₀ + n)) (40 * (r₀ + n + 1)) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico (40 * r₀) (40 * (r₀ + n)))
              (Finset.Ico (40 * (r₀ + n)) (40 * (r₀ + n + 1))) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            simp only [Finset.mem_Ico] at hm1 hm2
            omega
          rw [hIco, Finset.sum_union hdisj, ih, hblock (r₀ + n), Finset.sum_range_succ]
          ring
      have hR : R = r₀ + (R - r₀) := by omega
      rw [hR, hsplit (R - r₀)]
      have hgeom : ∑ t ∈ Finset.range (R - r₀), (2 / 3 : ℝ) ^ (r₀ + t) ≤
          3 * (2 / 3 : ℝ) ^ r₀ := by
        have hfact : ∑ t ∈ Finset.range (R - r₀), (2 / 3 : ℝ) ^ (r₀ + t) =
            (2 / 3 : ℝ) ^ r₀ * ∑ t ∈ Finset.range (R - r₀), (2 / 3 : ℝ) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => by rw [pow_add])
        rw [hfact]
        have hg : ∑ t ∈ Finset.range (R - r₀), (2 / 3 : ℝ) ^ t ≤ 3 := by
          rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (R - r₀) := by positivity
          have heq : ((2 / 3 : ℝ) ^ (R - r₀) - 1) / (2 / 3 - 1) =
              3 - 3 * (2 / 3 : ℝ) ^ (R - r₀) := by ring
          linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) r₀]
      linarith
    · have hemp : Finset.Ico (40 * r₀) (40 * R) = ∅ :=
        Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      positivity
  linarith

/-- Normalized iterate `u k x = (2^k * Tn k x) / 3^(oddCount k x)` as a real number. -/
private noncomputable def uReal (k x : ℕ) : ℝ :=
  ((2 : ℝ) ^ k * (Tn k x : ℝ)) / (3 : ℝ) ^ (oddCount k x)

private lemma uReal_zero (x : ℕ) : uReal 0 x = (x : ℝ) := by
  simp [uReal, Tn_zero, oddCount_zero]

private lemma uReal_succ (k x : ℕ) (hx : 0 < x) :
    uReal (k + 1) x = uReal k x *
      (if Tn k x % 2 = 1 then 1 + 1 / (3 * (Tn k x : ℝ)) else 1) := by
  have hypos : 0 < Tn k x := Tn_pos k hx
  have hyR : (Tn k x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold uReal
  rw [Tn_succ, oddCount_succ]
  have hstep := two_mul_T_real (Tn k x)
  by_cases h : Tn k x % 2 = 0
  · have h1 : Tn k x % 2 ≠ 1 := by omega
    have hc : (cQ (Tn k x) : ℝ) = 1 := by simp [cQ, h]
    simp only [h1, ↓reduceIte, add_zero, hc, one_mul, mul_one] at hstep ⊢
    calc (2 : ℝ) ^ (k + 1) * (T (Tn k x) : ℝ) / (3 : ℝ) ^ oddCount k x
        = (2 : ℝ) ^ k * ((2 : ℝ) * (T (Tn k x) : ℝ)) / (3 : ℝ) ^ oddCount k x := by ring
      _ = (2 : ℝ) ^ k * (Tn k x : ℝ) / (3 : ℝ) ^ oddCount k x := by rw [hstep]
  · have h1 : Tn k x % 2 = 1 := by omega
    have hc : (cQ (Tn k x) : ℝ) = 3 := by simp [cQ, h]
    simp only [h1, ↓reduceIte, hc] at hstep ⊢
    have h3pos : (3 : ℝ) ^ oddCount k x ≠ 0 := by positivity
    calc (2 : ℝ) ^ (k + 1) * (T (Tn k x) : ℝ) / (3 : ℝ) ^ (oddCount k x + 1)
        = (2 : ℝ) ^ k * ((2 : ℝ) * (T (Tn k x) : ℝ)) / ((3 : ℝ) ^ oddCount k x * 3) := by ring
      _ = (2 : ℝ) ^ k * (3 * (Tn k x : ℝ) + 1) / ((3 : ℝ) ^ oddCount k x * 3) := by rw [hstep]
      _ = (2 : ℝ) ^ k * (Tn k x : ℝ) / (3 : ℝ) ^ oddCount k x *
            (1 + 1 / (3 * (Tn k x : ℝ))) := by field_simp [hyR, h3pos]

private lemma uReal_mono {x : ℕ} (hx : 0 < x) : Monotone (fun k => uReal k x) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  rw [uReal_succ k x hx]
  have hu : 0 ≤ uReal k x := by unfold uReal; positivity
  split_ifs
  · have hge : (1 : ℝ) ≤ 1 + 1 / (3 * (Tn k x : ℝ)) := by
      have : (0 : ℝ) ≤ 1 / (3 * (Tn k x : ℝ)) := by positivity
      linarith
    nlinarith
  · linarith

private lemma uReal_eq_mul_prod (k x : ℕ) (hx : 0 < x) :
    uReal k x = (x : ℝ) *
      ∏ j ∈ Finset.range k, (if Tn j x % 2 = 1 then 1 + 1 / (3 * (Tn j x : ℝ)) else 1) := by
  induction k with
  | zero => simp [uReal_zero]
  | succ k ih =>
    rw [uReal_succ k x hx, ih, Finset.prod_range_succ, mul_assoc]

private lemma uReal_le_of_inj {x₀ k r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    (hge : ∀ j < k, 2 ^ (40 * r₀) ≤ Tn j x₀)
    (hinj : ∀ i j, i < k → j < k → Tn i x₀ = Tn j x₀ → i = j)
    (hsmall : 120 * (2 / 3 : ℝ) ^ r₀ ≤ 1 / 2) :
    uReal k x₀ ≤ (1 + 240 * (2 / 3 : ℝ) ^ r₀) * (x₀ : ℝ) := by
  cases k with
  | zero =>
    rw [uReal_zero]
    have hnn : (0 : ℝ) ≤ 240 * (2 / 3 : ℝ) ^ r₀ := by positivity
    nlinarith
  | succ k' =>
    have hx₀ : 0 < x₀ := by
      have h1 := hge 0 (Nat.succ_pos k')
      have h2 : 0 < 2 ^ (40 * r₀) := by positivity
      rw [Tn_zero] at h1
      omega
    rw [uReal_eq_mul_prod (k' + 1) x₀ hx₀]
    set S := ∑ j ∈ Finset.range (k' + 1),
      (if Tn j x₀ % 2 = 1 then 1 / (3 * (Tn j x₀ : ℝ)) else 0)
    have hprod_le :
        ∏ j ∈ Finset.range (k' + 1),
          (if Tn j x₀ % 2 = 1 then 1 + 1 / (3 * (Tn j x₀ : ℝ)) else 1) ≤ Real.exp S := by
      have hgen : ∀ n : ℕ,
          ∏ j ∈ Finset.range n,
            (if Tn j x₀ % 2 = 1 then 1 + 1 / (3 * (Tn j x₀ : ℝ)) else 1) ≤
          Real.exp (∑ j ∈ Finset.range n,
            (if Tn j x₀ % 2 = 1 then 1 / (3 * (Tn j x₀ : ℝ)) else 0)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
          have h1 : 0 ≤ ∏ j ∈ Finset.range n,
              (if Tn j x₀ % 2 = 1 then 1 + 1 / (3 * (Tn j x₀ : ℝ)) else 1) :=
            Finset.prod_nonneg (fun j _ => by split_ifs <;> positivity)
          have h2 : (if Tn n x₀ % 2 = 1 then 1 + 1 / (3 * (Tn n x₀ : ℝ)) else 1) ≤
              Real.exp (if Tn n x₀ % 2 = 1 then 1 / (3 * (Tn n x₀ : ℝ)) else 0) := by
            split_ifs
            · linarith [Real.add_one_le_exp (1 / (3 * (Tn n x₀ : ℝ)))]
            · simp
          exact mul_le_mul ih h2 (by split_ifs <;> positivity) (Real.exp_pos _).le
      exact hgen (k' + 1)
    have hS_le : S ≤ 120 * (2 / 3 : ℝ) ^ r₀ := sum_inv_le_of_inj hr₀ hge hinj
    have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
    have hexp_le : Real.exp S ≤ 1 + 2 * S := by
      have hneg := Real.add_one_le_exp (-S)
      have hpos : 0 < 1 - S := by linarith
      have hmul : (1 - S) * Real.exp S ≤ 1 := by
        calc (1 - S) * Real.exp S
            ≤ Real.exp (-S) * Real.exp S := by
              have hexp_pos : 0 < Real.exp S := Real.exp_pos S
              nlinarith
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : (1 - S) * (1 + 2 * S) = 1 + S * (1 - 2 * S) := by ring
      have h3 : 0 ≤ S * (1 - 2 * S) := mul_nonneg hS_nn (by linarith)
      nlinarith
    have hxR : (0 : ℝ) ≤ (x₀ : ℝ) := by positivity
    nlinarith

/-- Functional equation along `k` steps staying `≥ H`. -/
private lemma V_iter_eq {H : ℕ} {V : ℕ → ℚ}
    (hV : ∀ x : ℕ, H ≤ x → H ≤ T x → 2 * V (T x) = cQ x * V x) :
    ∀ k x : ℕ, (∀ j ≤ k, H ≤ Tn j x) →
      (2 : ℚ) ^ k * V (Tn k x) = (3 : ℚ) ^ (oddCount k x) * V x := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp [Tn_zero, oddCount_zero]
  | succ k ih =>
    intro x hge
    have hk : (∀ j ≤ k, H ≤ Tn j x) := fun j hj => hge j (Nat.le_succ_of_le hj)
    have hstep := hV (Tn k x) (hge k (Nat.le_succ k)) (by rw [← Tn_succ]; exact hge (k + 1) le_rfl)
    rw [Tn_succ, oddCount_succ, pow_add (3 : ℚ), ← cQ_eq_three_pow (Tn k x)]
    calc (2 : ℚ) ^ (k + 1) * V (T (Tn k x))
        = (2 : ℚ) ^ k * (2 * V (T (Tn k x))) := by ring
      _ = (2 : ℚ) ^ k * (cQ (Tn k x) * V (Tn k x)) := by rw [hstep]
      _ = cQ (Tn k x) * ((2 : ℚ) ^ k * V (Tn k x)) := by ring
      _ = cQ (Tn k x) * ((3 : ℚ) ^ oddCount k x * V x) := by rw [ih x hk]
      _ = (3 : ℚ) ^ oddCount k x * cQ (Tn k x) * V x := by ring

/-- Direction 1: `B (fun _ _ => True) → F`. -/
private lemma B_true_imp_F
    (hB : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
      ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
        (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ True ∧
        (H ≤ T x → 2 * V (T x) = cQ x * V x)) :
    ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M := by
  classical
  obtain ⟨N, hNpos, hN⟩ := hB 1 zero_lt_one
  -- Every periodic point has some iterate < N
  have hmin_lt : ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → ∃ j < p, Tn j x < N := by
    intro x p hx hp hper
    let S := (Finset.range p).image (fun j => Tn j x)
    have hSne : S.Nonempty := ⟨Tn 0 x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
    let m := S.min' hSne
    have hm_mem : m ∈ S := Finset.min'_mem S hSne
    obtain ⟨j₀, hj₀, hmj₀⟩ := Finset.mem_image.mp hm_mem
    simp only [Finset.mem_range] at hj₀
    by_contra hnot
    push_neg at hnot
    have hm_ge_N : N ≤ m := by rw [← hmj₀]; exact hnot j₀ hj₀
    have hm_pos : 0 < m := by omega
    have hm_per : Tn p m = m := by
      rw [← hmj₀, ← Tn_add, Nat.add_comm, Tn_add, hper]
    have hm_all : ∀ k : ℕ, m ≤ Tn k m := by
      intro k
      have hmod : Tn k m = Tn ((j₀ + k) % p) x := by
        rw [← hmj₀, ← Tn_add]
        have hdiv : j₀ + k = p * ((j₀ + k) / p) + (j₀ + k) % p := (Nat.div_add_mod _ _).symm
        have hmul : ∀ q : ℕ, Tn (p * q) x = x := by
          intro q
          induction q with
          | zero => simp [Tn_zero]
          | succ q ih => rw [Nat.mul_succ, Tn_add, ih, hper]
        conv_lhs => rw [hdiv]
        rw [Tn_add, hmul]
      rw [hmod]
      exact Finset.min'_le S _ (Finset.mem_image.mpr
        ⟨(j₀ + k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)
    obtain ⟨V, hV⟩ := hN m hm_ge_N
    have hiter := V_iter_eq (fun y hy hyT => (hV y hy).2.2.2 hyT) p m (fun j _ => hm_all j)
    rw [hm_per] at hiter
    have hVm_pos : (0 : ℚ) < V m := by
      have h1 : (m : ℝ) ≤ (V m : ℝ) := (hV m le_rfl).1
      have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      exact_mod_cast (lt_of_lt_of_le h2 h1)
    have hpowQ : (2 : ℚ) ^ p = (3 : ℚ) ^ oddCount p m :=
      mul_right_cancel₀ hVm_pos.ne' hiter
    have hpowN : 2 ^ p = 3 ^ oddCount p m := by exact_mod_cast hpowQ
    have h2dvd : 2 ∣ 3 ^ oddCount p m := by
      rw [← hpowN]
      exact dvd_pow_self 2 (by omega)
    have hcop : Nat.Coprime 2 (3 ^ oddCount p m) :=
      Nat.Coprime.pow_right _ (by decide)
    have h2le1 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 2) h2dvd
      rwa [hcop.gcd_eq_one] at this
    omega
  -- For each m < N, bound its cycle if it is periodic
  let bound : ℕ → ℕ := fun m =>
    if h : ∃ p : ℕ, 0 < p ∧ Tn p m = m then
      let p := Nat.find h
      (Finset.range p).sup (fun j => Tn j m)
    else 0
  refine ⟨(Finset.range N).sup bound, ?_⟩
  intro x p hx hp hper
  obtain ⟨j₀, hj₀, hlt⟩ := hmin_lt x p hx hp hper
  let m := Tn j₀ x
  have hm_per : ∃ q : ℕ, 0 < q ∧ Tn q m = m := by
    refine ⟨p, hp, ?_⟩
    show Tn p (Tn j₀ x) = Tn j₀ x
    rw [← Tn_add, Nat.add_comm, Tn_add, hper]
  let q := Nat.find hm_per
  have hq_spec : 0 < q ∧ Tn q m = m := Nat.find_spec hm_per
  have hx_in : x = Tn ((p - j₀) % q) m := by
    have h1 : Tn (p - j₀) m = x := by
      show Tn (p - j₀) (Tn j₀ x) = x
      rw [← Tn_add]
      have : j₀ + (p - j₀) = p := by omega
      rw [this, hper]
    have hdiv : p - j₀ = q * ((p - j₀) / q) + (p - j₀) % q := (Nat.div_add_mod _ _).symm
    have hmul : ∀ t : ℕ, Tn (q * t) m = m := by
      intro t
      induction t with
      | zero => simp [Tn_zero]
      | succ t ih => rw [Nat.mul_succ, Tn_add, ih, hq_spec.2]
    rw [← h1]
    conv_lhs => rw [hdiv]
    rw [Tn_add, hmul]
  have hx_le_b : x ≤ bound m := by
    simp only [bound, dif_pos hm_per]
    rw [hx_in]
    exact Finset.le_sup (f := fun j => Tn j m)
      (Finset.mem_range.mpr (Nat.mod_lt _ hq_spec.1))
  exact hx_le_b.trans (Finset.le_sup (f := bound) (Finset.mem_range.mpr hlt))

/-- Direction 2: `B (fun _ q => Odd q.den) → R`. -/
private lemma B_odd_imp_R
    (hB : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
      ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
        (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ Odd (V x).den ∧
        (H ≤ T x → 2 * V (T x) = cQ x * V x)) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x := by
  obtain ⟨N, hNpos, hN⟩ := hB 1 zero_lt_one
  obtain ⟨V, hV⟩ := hN N le_rfl
  intro x hx
  by_contra hno
  have hinj : Function.Injective (fun k => Tn k x) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨i, j, hlt, hij⟩
    · exact hno ⟨j, i, hgt, hij.symm⟩
  have hfin : {k : ℕ | Tn k x < N}.Finite := by
    have hsub : {k : ℕ | Tn k x < N} ⊆ (fun k => Tn k x) ⁻¹' (Set.Iio N) := fun _ hk => hk
    exact ((Set.finite_Iio N).preimage hinj.injOn).subset hsub
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, N ≤ Tn k x := by
    by_cases hemp : {k : ℕ | Tn k x < N} = ∅
    · refine ⟨0, fun k _ => ?_⟩
      by_contra hlt
      push_neg at hlt
      have : k ∈ ({k : ℕ | Tn k x < N} : Set ℕ) := hlt
      rw [hemp] at this
      exact this
    · let S := hfin.toFinset
      refine ⟨S.sup id + 1, fun k hk => ?_⟩
      by_contra hlt
      push_neg at hlt
      have hmem : k ∈ S := hfin.mem_toFinset.mpr hlt
      have hle : k ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
  let y₀ := Tn K x
  have hy₀_ge : ∀ k : ℕ, N ≤ Tn k y₀ := by
    intro k
    simpa only [y₀, ← Tn_add] using hK (K + k) (Nat.le_add_right K k)
  have hVy₀_pos : (0 : ℚ) < V y₀ := by
    have h1 : (y₀ : ℝ) ≤ (V y₀ : ℝ) := (hV y₀ (hy₀_ge 0)).1
    have h2 : (0 : ℝ) < (y₀ : ℝ) := by
      have : 0 < y₀ := lt_of_lt_of_le hNpos (hy₀_ge 0)
      exact_mod_cast this
    exact_mod_cast (lt_of_lt_of_le h2 h1)
  have hnum_pos : 0 < (V y₀).num := Rat.num_pos.mpr hVy₀_pos
  have hdvd_all : ∀ k : ℕ, 2 ^ k ∣ (V y₀).num.natAbs := by
    intro k
    have hiter := V_iter_eq (fun y hy hyT => (hV y hy).2.2.2 hyT) k y₀ (fun j _ => hy₀_ge j)
    have hodd_k : Odd (V (Tn k y₀)).den := (hV (Tn k y₀) (hy₀_ge k)).2.2.1
    have hq_eq : (2 : ℚ) ^ k * ((V (Tn k y₀)).num / (V (Tn k y₀)).den) =
        (3 : ℚ) ^ oddCount k y₀ * ((V y₀).num / (V y₀).den) := by
      simpa only [Rat.num_div_den] using hiter
    have hd1 : ((V (Tn k y₀)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (V (Tn k y₀)).den_nz
    have hd2 : ((V y₀).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (V y₀).den_nz
    have hZ_q : ((2 : ℤ) ^ k * (V (Tn k y₀)).num * (V y₀).den : ℚ) =
        ((3 : ℤ) ^ oddCount k y₀ * (V y₀).num * (V (Tn k y₀)).den : ℚ) := by
      field_simp [hd1, hd2] at hq_eq
      push_cast
      linarith
    have hZ : (2 : ℤ) ^ k * (V (Tn k y₀)).num * (V y₀).den =
        (3 : ℤ) ^ oddCount k y₀ * (V y₀).num * (V (Tn k y₀)).den := by
      exact_mod_cast hZ_q
    have hN_eq : 2 ^ k * (V (Tn k y₀)).num.natAbs * (V y₀).den =
        3 ^ oddCount k y₀ * (V y₀).num.natAbs * (V (Tn k y₀)).den := by
      have h := congrArg Int.natAbs hZ
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        show Int.natAbs 2 = 2 from rfl, show Int.natAbs 3 = 3 from rfl] using h
    have hdvd1 : 2 ^ k ∣ 3 ^ oddCount k y₀ * (V (Tn k y₀)).den * (V y₀).num.natAbs := by
      refine ⟨(V (Tn k y₀)).num.natAbs * (V y₀).den, ?_⟩
      linarith
    have hcop1 : Nat.Coprime (2 ^ k) (3 ^ oddCount k y₀) :=
      Nat.Coprime.pow k (oddCount k y₀) (by decide)
    have hcop2 : Nat.Coprime (2 ^ k) (V (Tn k y₀)).den := by
      refine Nat.Coprime.pow_left k ?_
      rw [Nat.coprime_two_left]
      exact hodd_k
    exact (hcop1.mul_right hcop2).dvd_of_dvd_mul_left hdvd1
  have hbig := hdvd_all (V y₀).num.natAbs
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnum_pos.ne') hbig
  have hlt := Nat.lt_two_pow_self (n := (V y₀).num.natAbs)
  omega

/-- Helper: pick `r₀ ≥ 2` such that `240 * (2/3)^r₀ ≤ δ` for any `δ > 0`. -/
private lemma exists_r0_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ 240 * (2 / 3 : ℝ) ^ r₀ ≤ δ ∧ 120 * (2 / 3 : ℝ) ^ r₀ ≤ 1 / 2 := by
  have htend : Filter.Tendsto (fun r : ℕ => (2 / 3 : ℝ) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgoal : 0 < min (δ / 240) (1 / 240) := by positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨R, hR⟩ := htend (min (δ / 240) (1 / 240)) hgoal
  refine ⟨max R 2, le_max_right R 2, ?_, ?_⟩
  · have h := hR (max R 2) (le_max_left R 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have h1 : (2 / 3 : ℝ) ^ max R 2 < δ / 240 := lt_of_lt_of_le h (min_le_left _ _)
    linarith
  · have h := hR (max R 2) (le_max_left R 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have h1 : (2 / 3 : ℝ) ^ max R 2 < 1 / 240 := lt_of_lt_of_le h (min_le_right _ _)
    linarith

/-- If no positive periodic point is `≥ H`, then any segment staying `≥ H` is injective. -/
private lemma inj_of_no_cycle_ge {M H x₀ k : ℕ}
    (hF : ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M)
    (hHM : M < H)
    (hge : ∀ j < k, H ≤ Tn j x₀) :
    ∀ i j, i < k → j < k → Tn i x₀ = Tn j x₀ → i = j := by
  intro i j hi hj hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
  have hper : Tn (j - i) (Tn i x₀) = Tn i x₀ := by
    rw [← Tn_add, Nat.add_sub_cancel' hlt.le, hij]
  have hpos : 0 < Tn i x₀ := by have := hge i hi; omega
  have hle := hF (Tn i x₀) (j - i) hpos (by omega) hper
  have := hge i hi
  omega

/-- Direction 3: `F ∧ R → B (fun _ q => ∃ m, q.den = 3 ^ m)`. -/
private lemma F_and_R_imp_B_pow3
    (hF : ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M)
    (hR : ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
      ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
        (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ (∃ m : ℕ, (V x).den = 3 ^ m) ∧
        (H ≤ T x → 2 * V (T x) = cQ x * V x) := by
  classical
  obtain ⟨M, hM⟩ := hF
  intro ε hε
  obtain ⟨r₀, hr₀, hδ, hhalf⟩ := exists_r0_small hε
  let N := max (M + 1) (2 ^ (40 * r₀))
  refine ⟨N, by have : 0 < M + 1 := Nat.succ_pos M; omega, ?_⟩
  intro H hHN
  have hHM : M < H := by omega
  have hHpow : 2 ^ (40 * r₀) ≤ H := le_trans (le_max_right _ _) hHN
  -- Every x ≥ H eventually exits below H
  have hexit : ∀ x : ℕ, H ≤ x → ∃ k : ℕ, Tn k x < H := by
    intro x hx
    have hxpos : 0 < x := by omega
    obtain ⟨i, j, hij, hEq⟩ := hR x hxpos
    by_contra hstay
    push_neg at hstay
    have hinj := inj_of_no_cycle_ge hM hHM (x₀ := x) (k := j + 1) (fun t _ => hstay t)
    have := hinj i j (by omega) (by omega) hEq
    omega
  let exitK : ℕ → ℕ := fun x =>
    if h : H ≤ x then Nat.find (hexit x h) - 1 else 0
  let V : ℕ → ℚ := fun x =>
    ((2 : ℚ) ^ (exitK x) * (Tn (exitK x) x : ℚ)) / (3 : ℚ) ^ (oddCount (exitK x) x)
  have hexit_spec : ∀ x : ℕ, H ≤ x →
      (∀ j ≤ exitK x, H ≤ Tn j x) ∧ Tn (exitK x + 1) x < H := by
    intro x hx
    have hf := Nat.find_spec (hexit x hx)
    have hfpos : 0 < Nat.find (hexit x hx) := by
      by_contra h0
      have h0' : Nat.find (hexit x hx) = 0 := by omega
      rw [h0', Tn_zero] at hf
      omega
    have hkeq : exitK x + 1 = Nat.find (hexit x hx) := by
      simp only [exitK, dif_pos hx]
      omega
    refine ⟨fun j hj => ?_, by rwa [hkeq]⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_min (hexit x hx) (by omega) hlt
  refine ⟨V, fun x hx => ?_⟩
  have hspec := hexit_spec x hx
  have hxpos : 0 < x := by omega
  have hVreal : (V x : ℝ) = uReal (exitK x) x := by
    simp only [V, uReal]
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hVreal, ← uReal_zero x]
    exact uReal_mono hxpos (Nat.zero_le _)
  · rw [hVreal]
    have hinj := inj_of_no_cycle_ge hM hHM (x₀ := x) (k := exitK x)
      (fun j hj => hspec.1 j (Nat.le_of_lt hj))
    have hge_pow : ∀ j < exitK x, 2 ^ (40 * r₀) ≤ Tn j x :=
      fun j hj => hHpow.trans (hspec.1 j (Nat.le_of_lt hj))
    have hle := uReal_le_of_inj hr₀ hge_pow hinj hhalf
    have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
    nlinarith
  · -- Denominator divides 3 ^ oddCount, hence is a power of 3
    have hdvd : (V x).den ∣ 3 ^ oddCount (exitK x) x := by
      have hq : ((V x).num : ℚ) / ((V x).den : ℚ) =
          ((2 ^ exitK x * Tn (exitK x) x : ℕ) : ℚ) / ((3 ^ oddCount (exitK x) x : ℕ) : ℚ) := by
        rw [Rat.num_div_den]
        simp only [V]; push_cast; rfl
      have hd1 : ((V x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (V x).den_nz
      have hd2 : ((3 ^ oddCount (exitK x) x : ℕ) : ℚ) ≠ 0 := by positivity
      have hZ_q : ((V x).num * (3 ^ oddCount (exitK x) x : ℕ) : ℚ) =
          ((2 ^ exitK x * Tn (exitK x) x : ℕ) * (V x).den : ℚ) := by
        field_simp [hd1, hd2] at hq
        linarith
      have hZ : (V x).num * (3 ^ oddCount (exitK x) x : ℤ) =
          ((2 ^ exitK x * Tn (exitK x) x : ℕ) : ℤ) * ((V x).den : ℤ) := by
        exact_mod_cast hZ_q
      have hN : (V x).num.natAbs * 3 ^ oddCount (exitK x) x =
          (2 ^ exitK x * Tn (exitK x) x) * (V x).den := by
        have h := congrArg Int.natAbs hZ
        simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          show Int.natAbs 3 = 3 from rfl] using h
      have hd1' : (V x).den ∣ (V x).num.natAbs * 3 ^ oddCount (exitK x) x :=
        ⟨2 ^ exitK x * Tn (exitK x) x, by linarith⟩
      exact (V x).reduced.symm.dvd_of_dvd_mul_left hd1'
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
    exact ⟨m, hm⟩
  · intro hTx
    have hspecT := hexit_spec (T x) hTx
    have hkrel : exitK x = exitK (T x) + 1 := by
      have h1 : Tn (exitK (T x) + 2) x < H := by
        rw [show exitK (T x) + 2 = (exitK (T x) + 1) + 1 by omega, Tn_succ']
        exact hspecT.2
      have h2 : ∀ j ≤ exitK (T x) + 1, H ≤ Tn j x := by
        intro j hj
        cases j with
        | zero => simpa [Tn_zero] using hx
        | succ j' => rw [Tn_succ']; exact hspecT.1 j' (by omega)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := h2 (exitK x + 1) (by omega)
        have := hspec.2
        omega
      · have := hspec.1 (exitK (T x) + 2) (by omega)
        omega
    simp only [V, hkrel, Tn_succ', oddCount_succ', pow_add, pow_one, ← cQ_eq_three_pow x]
    have h3 : (3 : ℚ) ^ oddCount (exitK (T x)) (T x) ≠ 0 := by positivity
    have hc : cQ x ≠ 0 := by unfold cQ; split_ifs <;> norm_num
    field_simp [h3, hc]

/-- Direction 4: `F → B (fun _ _ => True)`. -/
private lemma F_imp_B_true
    (hF : ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
      ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
        (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ True ∧
        (H ≤ T x → 2 * V (T x) = cQ x * V x) := by
  classical
  obtain ⟨M, hM⟩ := hF
  intro ε hε
  let δ := min (ε / 3) 1
  have hδpos : 0 < δ := by positivity
  obtain ⟨r₀, hr₀, hδbd, hhalf⟩ := exists_r0_small hδpos
  let N := max (M + 1) (2 ^ (40 * r₀))
  refine ⟨N, by have : 0 < M + 1 := Nat.succ_pos M; omega, ?_⟩
  intro H hHN
  have hHM : M < H := by omega
  have hHpow : 2 ^ (40 * r₀) ≤ H := le_trans (le_max_right _ _) hHN
  -- Exit vs eternal partition on `{x | H ≤ x}`
  let Stays (x : ℕ) : Prop := ∀ k : ℕ, H ≤ Tn k x
  -- For eternal x, L x = iSup k (uReal k x)
  have hL_bdd : ∀ x : ℕ, Stays x → BddAbove (Set.range (fun k => uReal k x)) := by
    intro x hst
    refine ⟨(1 + δ) * (x : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hinj := inj_of_no_cycle_ge hM hHM (x₀ := x) (k := k) (fun j _ => hst j)
    have hge_pow : ∀ j < k, 2 ^ (40 * r₀) ≤ Tn j x := fun j _ => hHpow.trans (hst j)
    have hle := uReal_le_of_inj hr₀ hge_pow hinj hhalf
    have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
    nlinarith
  let L : ℕ → ℝ := fun x => ⨆ k : ℕ, uReal k x
  have hL_ge : ∀ x : ℕ, Stays x → (x : ℝ) ≤ L x := by
    intro x hst
    have h0 : uReal 0 x ≤ L x := le_ciSup (hL_bdd x hst) 0
    rwa [uReal_zero] at h0
  have hL_le : ∀ x : ℕ, Stays x → L x ≤ (1 + δ) * (x : ℝ) := by
    intro x hst
    refine ciSup_le (fun k => ?_)
    have hinj := inj_of_no_cycle_ge hM hHM (x₀ := x) (k := k) (fun j _ => hst j)
    have hge_pow : ∀ j < k, 2 ^ (40 * r₀) ≤ Tn j x := fun j _ => hHpow.trans (hst j)
    have hle := uReal_le_of_inj hr₀ hge_pow hinj hhalf
    have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
    nlinarith
  have hL_step : ∀ x : ℕ, Stays x → 2 * L (T x) = (cQ x : ℝ) * L x := by
    intro x hst
    have hstT : Stays (T x) := fun k => by rw [← Tn_succ']; exact hst (k + 1)
    have hc_pos : (0 : ℝ) < (cQ x : ℝ) := by unfold cQ; split_ifs <;> norm_num
    have hrel : ∀ k : ℕ, 2 * uReal k (T x) = (cQ x : ℝ) * uReal (k + 1) x := by
      intro k
      unfold uReal
      rw [Tn_succ', oddCount_succ', pow_add (3 : ℝ), ← cQ_real_eq_three_pow x]
      have h3 : (3 : ℝ) ^ oddCount k (T x) ≠ 0 := by positivity
      have hc : (cQ x : ℝ) ≠ 0 := hc_pos.ne'
      field_simp [h3, hc]
      ring
    have hsup_shift : (⨆ k : ℕ, uReal (k + 1) x) = L x := by
      apply le_antisymm
      · exact ciSup_le (fun k => le_ciSup (hL_bdd x hst) (k + 1))
      · refine ciSup_le (fun k => ?_)
        have hxpos : 0 < x := by have := hst 0; rw [Tn_zero] at this; omega
        have h1 : uReal k x ≤ uReal (k + 1) x := uReal_mono hxpos (Nat.le_succ k)
        exact h1.trans (le_ciSup (by
          obtain ⟨B, hB⟩ := hL_bdd x hst
          exact ⟨B, by rintro _ ⟨j, rfl⟩; exact hB ⟨j + 1, rfl⟩⟩) k)
    have hLhs : 2 * L (T x) = ⨆ k : ℕ, 2 * uReal k (T x) := by
      rw [Real.mul_iSup_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hRhs : (cQ x : ℝ) * L x = ⨆ k : ℕ, (cQ x : ℝ) * uReal (k + 1) x := by
      rw [← hsup_shift, Real.mul_iSup_of_nonneg hc_pos.le]
    rw [hLhs, hRhs]
    exact iSup_congr hrel
  have hL_iter : ∀ x : ℕ, Stays x → ∀ k : ℕ,
      (2 : ℝ) ^ k * L (Tn k x) = (3 : ℝ) ^ oddCount k x * L x := by
    intro x hst k
    induction k with
    | zero => simp [Tn_zero, oddCount_zero]
    | succ k ih =>
      have hstk : Stays (Tn k x) := fun j => by rw [← Tn_add]; exact hst (k + j)
      have hs := hL_step (Tn k x) hstk
      rw [Tn_succ, oddCount_succ, pow_add (3 : ℝ), ← cQ_real_eq_three_pow (Tn k x)]
      calc (2 : ℝ) ^ (k + 1) * L (T (Tn k x))
          = (2 : ℝ) ^ k * (2 * L (T (Tn k x))) := by ring
        _ = (2 : ℝ) ^ k * ((cQ (Tn k x) : ℝ) * L (Tn k x)) := by rw [hs]
        _ = (cQ (Tn k x) : ℝ) * ((2 : ℝ) ^ k * L (Tn k x)) := by ring
        _ = (cQ (Tn k x) : ℝ) * ((3 : ℝ) ^ oddCount k x * L x) := by rw [ih]
        _ = (3 : ℝ) ^ oddCount k x * (cQ (Tn k x) : ℝ) * L x := by ring
  -- Equivalence relation on eternal vertices: same orbit component
  let SameComp (x y : ℕ) : Prop := ∃ a b : ℕ, Tn a x = Tn b y
  have hSame_refl : ∀ x, SameComp x x := fun x => ⟨0, 0, rfl⟩
  have hSame_symm : ∀ {x y}, SameComp x y → SameComp y x := fun ⟨a, b, h⟩ => ⟨b, a, h.symm⟩
  have hSame_trans : ∀ {x y z}, SameComp x y → SameComp y z → SameComp x z := by
    rintro x y z ⟨a, b, h1⟩ ⟨c, d, h2⟩
    refine ⟨a + c, d + b, ?_⟩
    rw [Tn_add, h1, ← Tn_add, Nat.add_comm b c, Tn_add, h2, ← Tn_add]
  -- Canonical representative for each eternal vertex: smallest element in its component that stays
  have hrep_ex : ∀ x : ℕ, Stays x → ∃ r : ℕ, Stays r ∧ SameComp x r :=
    fun x hst => ⟨x, hst, hSame_refl x⟩
  let rep : ℕ → ℕ := fun x => if h : Stays x then Nat.find (hrep_ex x h) else 0
  have hrep_spec : ∀ x : ℕ, Stays x → Stays (rep x) ∧ SameComp x (rep x) := by
    intro x hst
    simpa only [rep, dif_pos hst] using Nat.find_spec (hrep_ex x hst)
  have hrep_eq : ∀ {x y : ℕ}, Stays x → Stays y → SameComp x y → rep x = rep y := by
    intro x y hx hy hxy
    simp only [rep, dif_pos hx, dif_pos hy]
    apply le_antisymm
    · exact Nat.find_min' (hrep_ex x hx)
        ⟨(Nat.find_spec (hrep_ex y hy)).1, hSame_trans hxy (Nat.find_spec (hrep_ex y hy)).2⟩
    · exact Nat.find_min' (hrep_ex y hy)
        ⟨(Nat.find_spec (hrep_ex x hx)).1, hSame_trans (hSame_symm hxy) (Nat.find_spec (hrep_ex x hx)).2⟩
  -- For each eternal basepoint r, pick a rational q₀(r) ∈ (L r, (1 + δ) * L r)
  have hq0_ex : ∀ r : ℕ, Stays r → ∃ q : ℚ, L r ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + δ) * L r := by
    intro r hr
    have hLr_pos : 0 < L r := by
      have h1 := hL_ge r hr
      have h2 : 0 < r := by have := hr 0; rw [Tn_zero] at this; omega
      have h3 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast h2
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show L r < (1 + δ) * L r by nlinarith)
    exact ⟨q, hq1.le, hq2.le⟩
  let q0 : ℕ → ℚ := fun r => if h : Stays r then Classical.choose (hq0_ex r h) else 0
  have hq0_spec : ∀ r : ℕ, Stays r → L r ≤ (q0 r : ℝ) ∧ (q0 r : ℝ) ≤ (1 + δ) * L r := by
    intro r hr
    simpa only [q0, dif_pos hr] using Classical.choose_spec (hq0_ex r hr)
  -- Exit-component function (same as F_and_R_imp_B_pow3)
  let exitK : ℕ → ℕ := fun x =>
    if h : ∃ k : ℕ, Tn k x < H then Nat.find h - 1 else 0
  let V : ℕ → ℚ := fun x =>
    if h : Stays x then
      let r := rep x
      let hs := (hrep_spec x h).2
      let a := Classical.choose hs
      let b := Classical.choose (Classical.choose_spec hs)
      ((2 : ℚ) ^ a * (3 : ℚ) ^ oddCount b r) / ((2 : ℚ) ^ b * (3 : ℚ) ^ oddCount a x) * q0 r
    else
      ((2 : ℚ) ^ (exitK x) * (Tn (exitK x) x : ℚ)) / (3 : ℚ) ^ (oddCount (exitK x) x)
  have hV_stays_real : ∀ x : ℕ, (h : Stays x) →
      (V x : ℝ) = ((q0 (rep x) : ℝ) / L (rep x)) * L x := by
    intro x hst
    simp only [V, dif_pos hst]
    set r := rep x
    have hr : Stays r := (hrep_spec x hst).1
    have hs := (hrep_spec x hst).2
    set a := Classical.choose hs
    set b := Classical.choose (Classical.choose_spec hs)
    have hab : Tn a x = Tn b r := Classical.choose_spec (Classical.choose_spec hs)
    have h1 := hL_iter x hst a
    have h2 := hL_iter r hr b
    rw [hab] at h1
    have hLr_pos : 0 < L r := by
      have hge1 := hL_ge r hr
      have hpos1 : 0 < r := by have := hr 0; rw [Tn_zero] at this; omega
      have hposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hpos1
      linarith
    have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
    have h3a : (3 : ℝ) ^ oddCount a x ≠ 0 := by positivity
    have h3b : (3 : ℝ) ^ oddCount b r ≠ 0 := by positivity
    have hcross : (2 : ℝ) ^ a * (3 : ℝ) ^ oddCount b r * L r =
        (2 : ℝ) ^ b * (3 : ℝ) ^ oddCount a x * L x := by
      linear_combination (2 : ℝ) ^ b * h1 - (2 : ℝ) ^ a * h2
    push_cast
    change ((2 : ℝ) ^ a * (3 : ℝ) ^ oddCount b r) / ((2 : ℝ) ^ b * (3 : ℝ) ^ oddCount a x) *
      (q0 r : ℝ) = ((q0 r : ℝ) / L r) * L x
    field_simp [h2a, h2b, h3a, h3b, hLr_pos.ne']
    linear_combination (q0 r : ℝ) * hcross
  refine ⟨V, fun x hx => ?_⟩
  by_cases hst : Stays x
  · -- Eternal component case
    have hVr := hV_stays_real x hst
    have hr := (hrep_spec x hst).1
    have hq := hq0_spec (rep x) hr
    have hLr_pos : 0 < L (rep x) := by
      have hge1 := hL_ge (rep x) hr
      have hpos1 : 0 < rep x := by have := hr 0; rw [Tn_zero] at this; omega
      have hposR : (0 : ℝ) < (rep x : ℝ) := by exact_mod_cast hpos1
      linarith
    have hratio_ge : 1 ≤ (q0 (rep x) : ℝ) / L (rep x) :=
      (one_le_div hLr_pos).mpr hq.1
    have hratio_le : (q0 (rep x) : ℝ) / L (rep x) ≤ 1 + δ :=
      (div_le_iff₀ hLr_pos).mpr hq.2
    have hLx_ge := hL_ge x hst
    have hLx_le := hL_le x hst
    have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
    have hLx_nn : 0 ≤ L x := le_trans hxR hLx_ge
    refine ⟨?_, ?_, trivial, ?_⟩
    · rw [hVr]; nlinarith
    · rw [hVr]
      have hsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by
        have hδ1 : δ ≤ ε / 3 := min_le_left _ _
        have hδ2 : δ ≤ 1 := min_le_right _ _
        nlinarith
      nlinarith
    · intro _
      have hstT : Stays (T x) := fun k => by rw [← Tn_succ']; exact hst (k + 1)
      have hreq : rep (T x) = rep x :=
        hrep_eq hstT hst ⟨0, 1, by simp [Tn_zero, Tn_succ]⟩
      have hVrT := hV_stays_real (T x) hstT
      rw [hreq] at hVrT
      have hstep := hL_step x hst
      have hR_eq : (2 : ℝ) * (V (T x) : ℝ) = (cQ x : ℝ) * (V x : ℝ) := by
        rw [hVrT, hVr]
        have : (2 : ℝ) * ((q0 (rep x) : ℝ) / L (rep x) * L (T x)) =
            (q0 (rep x) : ℝ) / L (rep x) * (2 * L (T x)) := by ring
        rw [this, hstep]
        ring
      exact_mod_cast hR_eq
  · -- Exiting component case
    have hex : ∃ k : ℕ, Tn k x < H := by
      simp only [Stays, not_forall, not_le] at hst
      exact hst
    have hspec : (∀ j ≤ exitK x, H ≤ Tn j x) ∧ Tn (exitK x + 1) x < H := by
      have hf := Nat.find_spec hex
      have hfpos : 0 < Nat.find hex := by
        by_contra h0
        have h0' : Nat.find hex = 0 := by omega
        rw [h0', Tn_zero] at hf
        omega
      have hkeq : exitK x + 1 = Nat.find hex := by
        simp only [exitK, dif_pos hex]
        omega
      refine ⟨fun j hj => ?_, by rwa [hkeq]⟩
      by_contra hlt
      push_neg at hlt
      exact Nat.find_min hex (by omega) hlt
    have hxpos : 0 < x := by omega
    have hVr : (V x : ℝ) = uReal (exitK x) x := by
      simp only [V, dif_neg hst, uReal]
      push_cast
      rfl
    refine ⟨?_, ?_, trivial, ?_⟩
    · rw [hVr, ← uReal_zero x]
      exact uReal_mono hxpos (Nat.zero_le _)
    · rw [hVr]
      have hinj := inj_of_no_cycle_ge hM hHM (x₀ := x) (k := exitK x)
        (fun j hj => hspec.1 j (Nat.le_of_lt hj))
      have hge_pow : ∀ j < exitK x, 2 ^ (40 * r₀) ≤ Tn j x :=
        fun j hj => hHpow.trans (hspec.1 j (Nat.le_of_lt hj))
      have hle := uReal_le_of_inj hr₀ hge_pow hinj hhalf
      have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
      have hδ1 : δ ≤ ε / 3 := min_le_left _ _
      nlinarith
    · intro hTx
      have hstT : ¬ Stays (T x) := by
        intro hT
        apply hst
        intro k
        cases k with
        | zero => simpa [Tn_zero] using hx
        | succ k' => rw [Tn_succ']; exact hT k'
      have hexT : ∃ k : ℕ, Tn k (T x) < H := by
        simp only [Stays, not_forall, not_le] at hstT
        exact hstT
      have hspecT : (∀ j ≤ exitK (T x), H ≤ Tn j (T x)) ∧ Tn (exitK (T x) + 1) (T x) < H := by
        have hf := Nat.find_spec hexT
        have hfpos : 0 < Nat.find hexT := by
          by_contra h0
          have h0' : Nat.find hexT = 0 := by omega
          rw [h0', Tn_zero] at hf
          omega
        have hkeq : exitK (T x) + 1 = Nat.find hexT := by
          simp only [exitK, dif_pos hexT]
          omega
        refine ⟨fun j hj => ?_, by rwa [hkeq]⟩
        by_contra hlt
        push_neg at hlt
        exact Nat.find_min hexT (by omega) hlt
      have hkrel : exitK x = exitK (T x) + 1 := by
        have h1 : Tn (exitK (T x) + 2) x < H := by
          rw [show exitK (T x) + 2 = (exitK (T x) + 1) + 1 by omega, Tn_succ']
          exact hspecT.2
        have h2 : ∀ j ≤ exitK (T x) + 1, H ≤ Tn j x := by
          intro j hj
          cases j with
          | zero => simpa [Tn_zero] using hx
          | succ j' => rw [Tn_succ']; exact hspecT.1 j' (by omega)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := h2 (exitK x + 1) (by omega)
          have := hspec.2
          omega
        · have := hspec.1 (exitK (T x) + 2) (by omega)
          omega
      simp only [V, dif_neg hst, dif_neg hstT, hkrel, Tn_succ', oddCount_succ', pow_add, pow_one,
        ← cQ_eq_three_pow x]
      have h3 : (3 : ℚ) ^ oddCount (exitK (T x)) (T x) ≠ 0 := by positivity
      have hc : cQ x ≠ 0 := by unfold cQ; split_ifs <;> norm_num
      field_simp [h3, hc]

end ScaleRationalCorrectionProof

theorem Conjectures.Collatz.ScaleRationalCorrection : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let c : ℕ → ℚ := fun x => if x % 2 = 0 then 1 else 3; let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M; let R : Prop := ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x; let B : (ℕ → ℚ → Prop) → Prop := fun P => ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H → ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x → (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ P x (V x) ∧ (H ≤ T x → 2 * V (T x) = c x * V x); (F ↔ B (fun _ _ => True)) ∧ ((F ∧ R) ↔ B (fun _ q => Odd q.den)) ∧ ((F ∧ R) ↔ B (fun _ q => ∃ m : ℕ, q.den = 3 ^ m)))) := by
  have h1 : (∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p →
      ScaleRationalCorrectionProof.Tn p x = x → x ≤ M) ↔
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
        ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
          (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ True ∧
          (H ≤ ScaleRationalCorrectionProof.T x →
            2 * V (ScaleRationalCorrectionProof.T x) =
              ScaleRationalCorrectionProof.cQ x * V x)) :=
    ⟨ScaleRationalCorrectionProof.F_imp_B_true, ScaleRationalCorrectionProof.B_true_imp_F⟩
  have hpow3_imp_odd :
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
        ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
          (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧
          (∃ m : ℕ, (V x).den = 3 ^ m) ∧
          (H ≤ ScaleRationalCorrectionProof.T x →
            2 * V (ScaleRationalCorrectionProof.T x) =
              ScaleRationalCorrectionProof.cQ x * V x)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
        ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
          (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ Odd (V x).den ∧
          (H ≤ ScaleRationalCorrectionProof.T x →
            2 * V (ScaleRationalCorrectionProof.T x) =
              ScaleRationalCorrectionProof.cQ x * V x)) := by
    intro hB ε hε
    obtain ⟨N, hNpos, hN⟩ := hB ε hε
    refine ⟨N, hNpos, fun H hHN => ?_⟩
    obtain ⟨V, hV⟩ := hN H hHN
    refine ⟨V, fun x hx => ?_⟩
    obtain ⟨h1, h2, ⟨m, hm⟩, h4⟩ := hV x hx
    exact ⟨h1, h2, by rw [hm]; exact Odd.pow (by decide), h4⟩
  have hodd_imp_true :
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
        ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
          (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ Odd (V x).den ∧
          (H ≤ ScaleRationalCorrectionProof.T x →
            2 * V (ScaleRationalCorrectionProof.T x) =
              ScaleRationalCorrectionProof.cQ x * V x)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, N ≤ H →
        ∃ V : ℕ → ℚ, ∀ x : ℕ, H ≤ x →
          (x : ℝ) ≤ (V x : ℝ) ∧ (V x : ℝ) ≤ (1 + ε) * (x : ℝ) ∧ True ∧
          (H ≤ ScaleRationalCorrectionProof.T x →
            2 * V (ScaleRationalCorrectionProof.T x) =
              ScaleRationalCorrectionProof.cQ x * V x)) := by
    intro hB ε hε
    obtain ⟨N, hNpos, hN⟩ := hB ε hε
    refine ⟨N, hNpos, fun H hHN => ?_⟩
    obtain ⟨V, hV⟩ := hN H hHN
    exact ⟨V, fun x hx => ⟨(hV x hx).1, (hV x hx).2.1, trivial, (hV x hx).2.2.2⟩⟩
  refine ⟨h1, ⟨fun ⟨hF, hR⟩ => hpow3_imp_odd (ScaleRationalCorrectionProof.F_and_R_imp_B_pow3 hF hR),
      fun hB => ⟨ScaleRationalCorrectionProof.B_true_imp_F (hodd_imp_true hB),
                 ScaleRationalCorrectionProof.B_odd_imp_R hB⟩⟩,
    ⟨fun ⟨hF, hR⟩ => ScaleRationalCorrectionProof.F_and_R_imp_B_pow3 hF hR,
      fun hB => ⟨ScaleRationalCorrectionProof.B_true_imp_F (hodd_imp_true (hpow3_imp_odd hB)),
                 ScaleRationalCorrectionProof.B_odd_imp_R (hpow3_imp_odd hB)⟩⟩⟩
