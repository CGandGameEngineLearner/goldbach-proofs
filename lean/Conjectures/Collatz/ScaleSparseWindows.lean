import Mathlib

namespace ScaleSparseWindowsProof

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

/-- Exact 2-adic valuation predicate `D q t`. -/
private def D (q : ℚ) (t : ℕ) : Prop :=
  (2 : ℕ) ^ t ∣ q.den ∧ ¬ ((2 : ℕ) ^ (t + 1) ∣ q.den)

/-- `L y = log(y + 1) / log 2`. -/
private noncomputable def log2p1 (y : ℕ) : ℝ :=
  Real.log ((y : ℝ) + 1) / Real.log 2

/-- `α = log 3 / log 2`. -/
private noncomputable def alpha : ℝ :=
  Real.log 3 / Real.log 2

private lemma log2_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma alpha_gt_one : 1 < alpha := by
  unfold alpha
  rw [one_lt_div log2_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma log2p1_nonneg (y : ℕ) : 0 ≤ log2p1 y := by
  unfold log2p1
  apply div_nonneg _ log2_pos.le
  apply Real.log_nonneg
  have : (0 : ℝ) ≤ (y : ℝ) := by positivity
  linarith

private lemma log2p1_mono {x y : ℕ} (h : x ≤ y) : log2p1 x ≤ log2p1 y := by
  unfold log2p1
  apply div_le_div_of_nonneg_right _ log2_pos.le
  apply Real.log_le_log (by positivity)
  have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
  linarith

private lemma log2p1_T_le (z : ℕ) : log2p1 (T z) ≤ log2p1 z + 1 := by
  have h2 : T z + 1 ≤ 2 * (z + 1) := by
    unfold T
    split_ifs <;> omega
  have h2R : ((T z : ℝ) + 1) ≤ 2 * ((z : ℝ) + 1) := by exact_mod_cast h2
  have hlog : Real.log ((T z : ℝ) + 1) ≤ Real.log 2 + Real.log ((z : ℝ) + 1) := by
    calc Real.log ((T z : ℝ) + 1)
        ≤ Real.log (2 * ((z : ℝ) + 1)) := Real.log_le_log (by positivity) h2R
      _ = Real.log 2 + Real.log ((z : ℝ) + 1) :=
          Real.log_mul (by norm_num) (by positivity)
  unfold log2p1
  rw [div_le_iff₀ log2_pos]
  have hmul : (Real.log ((z : ℝ) + 1) / Real.log 2 + 1) * Real.log 2 =
      Real.log ((z : ℝ) + 1) + Real.log 2 := by
    field_simp [log2_pos.ne']
  linarith

/-- Odd run of length `r`: `2^r ∣ (z + 1)` and `2^r * (Tn r z + 1) = 3^r * (z + 1)`. -/
private lemma odd_run_exact (r z : ℕ) (hodd : ∀ j < r, Tn j z % 2 = 1) :
    2 ^ r ∣ (z + 1) ∧ 2 ^ r * (Tn r z + 1) = 3 ^ r * (z + 1) := by
  induction r generalizing z with
  | zero =>
    simp [Tn_zero]
  | succ r ih =>
    have hz1 : z % 2 = 1 := by simpa [Tn_zero] using hodd 0 (Nat.succ_pos r)
    have hTz_eq : 2 * (T z + 1) = 3 * (z + 1) := by
      unfold T
      have hz0 : z % 2 ≠ 0 := by omega
      simp only [hz0, ↓reduceIte]
      omega
    have hodd' : ∀ j < r, Tn j (T z) % 2 = 1 := by
      intro j hj
      rw [← Tn_succ']
      exact hodd (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨hdvd', heq'⟩ := ih (T z) hodd'
    have h2dvd_z1 : 2 ∣ z + 1 := by omega
    obtain ⟨m, hm⟩ := h2dvd_z1
    have hTz1 : T z + 1 = 3 * m := by omega
    rw [hTz1] at hdvd'
    have hcop : Nat.Coprime (2 ^ r) 3 := Nat.Coprime.pow_left r (by decide)
    have hdvd_m : 2 ^ r ∣ m := hcop.dvd_of_dvd_mul_left hdvd'
    refine ⟨?_, ?_⟩
    · rw [hm, pow_succ']
      exact mul_dvd_mul_left 2 hdvd_m
    · rw [Tn_succ']
      calc 2 ^ (r + 1) * (Tn r (T z) + 1)
          = 2 * (2 ^ r * (Tn r (T z) + 1)) := by rw [pow_succ']; ring
        _ = 2 * (3 ^ r * (T z + 1)) := by rw [heq']
        _ = 3 ^ r * (2 * (T z + 1)) := by ring
        _ = 3 ^ r * (3 * (z + 1)) := by rw [hTz_eq]
        _ = 3 ^ (r + 1) * (z + 1) := by rw [pow_succ']; ring

private lemma odd_run_log2p1 (r z : ℕ) (hodd : ∀ j < r, Tn j z % 2 = 1) :
    log2p1 (Tn r z) ≤ alpha * log2p1 z := by
  obtain ⟨hdvd, heq⟩ := odd_run_exact r z hodd
  have h2le : 2 ^ r ≤ z + 1 := Nat.le_of_dvd (Nat.succ_pos z) hdvd
  have h2leR : (2 : ℝ) ^ r ≤ (z : ℝ) + 1 := by exact_mod_cast h2le
  have hr_le : (r : ℝ) ≤ log2p1 z := by
    unfold log2p1
    rw [le_div_iff₀ log2_pos]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ r) h2leR
    rwa [Real.log_pow] at hlog
  have heqR : (2 : ℝ) ^ r * ((Tn r z : ℝ) + 1) = (3 : ℝ) ^ r * ((z : ℝ) + 1) := by
    exact_mod_cast heq
  have hlog_eq : (r : ℝ) * Real.log 2 + Real.log ((Tn r z : ℝ) + 1) =
      (r : ℝ) * Real.log 3 + Real.log ((z : ℝ) + 1) := by
    have h := congrArg Real.log heqR
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h
    exact h
  have hL_eq : log2p1 (Tn r z) = (r : ℝ) * (alpha - 1) + log2p1 z := by
    unfold log2p1 alpha
    have hlog2_ne : Real.log 2 ≠ 0 := log2_pos.ne'
    field_simp [hlog2_ne]
    linarith
  have ha1 : 0 < alpha - 1 := by linarith [alpha_gt_one]
  rw [hL_eq]
  nlinarith

private lemma oddCount_le (n z : ℕ) : oddCount n z ≤ n := by
  unfold oddCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Bound `log2p1 (Tn n z) ≤ alpha ^ (n - oddCount n z + 1) * log2p1 z`. -/
private lemma log2p1_le_alpha_pow_even (n z : ℕ) :
    log2p1 (Tn n z) ≤ alpha ^ (n - oddCount n z + 1) * log2p1 z := by
  classical
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hall : ∀ j < n, Tn j z % 2 = 1
    · have hodd_eq : oddCount n z = n := by
        unfold oddCount
        have hfilt : (Finset.range n).filter (fun j => Tn j z % 2 = 1) = Finset.range n := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
          exact hall j
        rw [hfilt, Finset.card_range]
      rw [hodd_eq, Nat.sub_self, zero_add, pow_one]
      exact odd_run_log2p1 n z hall
    · have hex : ∃ j : ℕ, j < n ∧ Tn j z % 2 = 0 := by
        push Not at hall
        obtain ⟨j, hj, hne⟩ := hall
        exact ⟨j, hj, by omega⟩
      let r := Nat.find hex
      have hr_spec : r < n ∧ Tn r z % 2 = 0 := Nat.find_spec hex
      have hodd_pre : ∀ j < r, Tn j z % 2 = 1 := by
        intro j hj
        by_contra hne
        have h0 : Tn j z % 2 = 0 := by omega
        exact Nat.find_min hex hj ⟨lt_trans hj hr_spec.1, h0⟩
      have hL_r : log2p1 (Tn r z) ≤ alpha * log2p1 z := odd_run_log2p1 r z hodd_pre
      have hT_le : Tn (r + 1) z ≤ Tn r z := by
        rw [Tn_succ]
        unfold T
        simp only [hr_spec.2, ↓reduceIte]
        exact Nat.div_le_self _ 2
      have hL_r1 : log2p1 (Tn (r + 1) z) ≤ alpha * log2p1 z :=
        (log2p1_mono hT_le).trans hL_r
      have hodd_r : oddCount r z = r := by
        unfold oddCount
        have hfilt : (Finset.range r).filter (fun j => Tn j z % 2 = 1) = Finset.range r := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
          exact hodd_pre j
        rw [hfilt, Finset.card_range]
      have hodd_r1 : oddCount (r + 1) z = r := by
        rw [oddCount_succ, hodd_r]
        have hne1 : Tn r z % 2 ≠ 1 := by omega
        simp [hne1]
      set m := n - (r + 1)
      have hm_lt : m < n := by omega
      have hsplit : n = (r + 1) + m := by omega
      have hodd_split : oddCount n z = r + oddCount m (Tn (r + 1) z) := by
        conv_lhs => rw [hsplit]
        rw [oddCount_add, hodd_r1]
      have heven_eq : n - oddCount n z = (m - oddCount m (Tn (r + 1) z)) + 1 := by
        have hle1 := oddCount_le m (Tn (r + 1) z)
        omega
      have hstep := ih m hm_lt (Tn (r + 1) z)
      have hTn_eq : Tn n z = Tn m (Tn (r + 1) z) := by
        conv_lhs => rw [hsplit]
        rw [Tn_add]
      rw [hTn_eq, heven_eq]
      have hapos : 0 ≤ alpha ^ (m - oddCount m (Tn (r + 1) z) + 1) :=
        pow_nonneg (by linarith [alpha_gt_one]) _
      calc log2p1 (Tn m (Tn (r + 1) z))
          ≤ alpha ^ (m - oddCount m (Tn (r + 1) z) + 1) * log2p1 (Tn (r + 1) z) := hstep
        _ ≤ alpha ^ (m - oddCount m (Tn (r + 1) z) + 1) * (alpha * log2p1 z) :=
            mul_le_mul_of_nonneg_left hL_r1 hapos
        _ = alpha ^ (m - oddCount m (Tn (r + 1) z) + 1 + 1) * log2p1 z := by
            rw [pow_succ]; ring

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

/-- Forward direction: `F ∧ R → SparseWindows`. -/
private lemma FR_imp_SW
    (hF : ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M)
    (hR : ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x) :
    ∃ H : ℕ, 0 < H ∧ ∃ V : ℕ → ℚ,
      (∀ x : ℕ, H ≤ x → 0 < V x ∧ (H ≤ T x → 2 * V (T x) = cQ x * V x)) ∧
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∀ y : ℕ, H ≤ y → alpha ^ k ≤ log2p1 y → log2p1 y < alpha ^ k + 1 →
        ∃ t : ℕ, D (V y) t ∧ (k + 1) * (3 : ℕ) ^ t ≤ (y + 1) * 3 ^ k * 2 ^ t) := by
  classical
  obtain ⟨M, hM⟩ := hF
  let H := M + 1
  have hHpos : 0 < H := Nat.succ_pos M
  have hHM : M < H := Nat.lt_succ_self M
  have hexit : ∀ x : ℕ, H ≤ x → ∃ k : ℕ, Tn k x < H := by
    intro x hx
    have hxpos : 0 < x := by omega
    obtain ⟨i, j, hij, hEq⟩ := hR x hxpos
    by_contra hstay
    push Not at hstay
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
    push Not at hlt
    exact Nat.find_min (hexit x hx) (by omega) hlt
  refine ⟨H, hHpos, V, ?_, ?_⟩
  · intro x hx
    have hspec := hexit_spec x hx
    have hxpos : 0 < x := by omega
    have hTnpos : 0 < Tn (exitK x) x := Tn_pos (exitK x) hxpos
    refine ⟨?_, ?_⟩
    · simp only [V]
      have h1 : (0 : ℚ) < (Tn (exitK x) x : ℚ) := by exact_mod_cast hTnpos
      positivity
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
  · intro K
    refine ⟨K, le_rfl, fun y hy _ _ => ?_⟩
    have hdvd : (V y).den ∣ 3 ^ oddCount (exitK y) y := by
      have hq : ((V y).num : ℚ) / ((V y).den : ℚ) =
          ((2 ^ exitK y * Tn (exitK y) y : ℕ) : ℚ) / ((3 ^ oddCount (exitK y) y : ℕ) : ℚ) := by
        rw [Rat.num_div_den]
        simp only [V]; push_cast; rfl
      have hd1 : ((V y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (V y).den_nz
      have hd2 : ((3 ^ oddCount (exitK y) y : ℕ) : ℚ) ≠ 0 := by positivity
      have hZ_q : ((V y).num * (3 ^ oddCount (exitK y) y : ℕ) : ℚ) =
          ((2 ^ exitK y * Tn (exitK y) y : ℕ) * (V y).den : ℚ) := by
        field_simp [hd1, hd2] at hq
        linarith
      have hZ : (V y).num * (3 ^ oddCount (exitK y) y : ℤ) =
          ((2 ^ exitK y * Tn (exitK y) y : ℕ) : ℤ) * ((V y).den : ℤ) := by
        exact_mod_cast hZ_q
      have hN : (V y).num.natAbs * 3 ^ oddCount (exitK y) y =
          (2 ^ exitK y * Tn (exitK y) y) * (V y).den := by
        have h := congrArg Int.natAbs hZ
        simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          show Int.natAbs 3 = 3 from rfl] using h
      have hd1' : (V y).den ∣ (V y).num.natAbs * 3 ^ oddCount (exitK y) y :=
        ⟨2 ^ exitK y * Tn (exitK y) y, by linarith⟩
      exact (V y).reduced.symm.dvd_of_dvd_mul_left hd1'
    have hnot2 : ¬ (2 ∣ (V y).den) := by
      intro h2
      have h23 : 2 ∣ 3 ^ oddCount (exitK y) y := h2.trans hdvd
      have hcop : Nat.Coprime 2 (3 ^ oddCount (exitK y) y) :=
        Nat.Coprime.pow_right _ (by decide)
      have h21 : 2 ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl 2) h23
        rwa [hcop.gcd_eq_one] at this
      omega
    refine ⟨0, ⟨one_dvd _, by simpa using hnot2⟩, ?_⟩
    simp only [pow_zero, mul_one]
    have hKle : K + 1 ≤ 3 ^ K := by
      have hgen : ∀ n : ℕ, n + 1 ≤ 3 ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ k ih =>
          have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
          omega
      exact hgen K
    have h1y : 1 ≤ y + 1 := Nat.succ_pos y
    calc K + 1 ≤ 3 ^ K := hKle
      _ = 1 * 3 ^ K := (one_mul _).symm
      _ ≤ (y + 1) * 3 ^ K := Nat.mul_le_mul_right _ h1y

/-- Backward direction part 1: positive `V` with functional equation implies `F`. -/
private lemma SW_imp_F {H : ℕ} (_hH : 0 < H) {V : ℕ → ℚ}
    (hV : ∀ x : ℕ, H ≤ x → 0 < V x ∧ (H ≤ T x → 2 * V (T x) = cQ x * V x)) :
    ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M := by
  classical
  have hmin_lt : ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → ∃ j < p, Tn j x < H := by
    intro x p hx hp hper
    let S := (Finset.range p).image (fun j => Tn j x)
    have hSne : S.Nonempty := ⟨Tn 0 x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
    let m := S.min' hSne
    have hm_mem : m ∈ S := Finset.min'_mem S hSne
    obtain ⟨j₀, hj₀, hmj₀⟩ := Finset.mem_image.mp hm_mem
    simp only [Finset.mem_range] at hj₀
    by_contra hnot
    push Not at hnot
    have hm_ge_H : H ≤ m := by rw [← hmj₀]; exact hnot j₀ hj₀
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
    have hiter := V_iter_eq (fun y hy hyT => (hV y hy).2 hyT) p m (fun j _ => hm_ge_H.trans (hm_all j))
    rw [hm_per] at hiter
    have hVm_pos : (0 : ℚ) < V m := (hV m hm_ge_H).1
    have hpowQ : (2 : ℚ) ^ p = (3 : ℚ) ^ oddCount p m := mul_right_cancel₀ hVm_pos.ne' hiter
    have hpowN : 2 ^ p = 3 ^ oddCount p m := by exact_mod_cast hpowQ
    have h2dvd : 2 ∣ 3 ^ oddCount p m := by rw [← hpowN]; exact dvd_pow_self 2 (by omega)
    have hcop : Nat.Coprime 2 (3 ^ oddCount p m) := Nat.Coprime.pow_right _ (by decide)
    have h2le1 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 2) h2dvd
      rwa [hcop.gcd_eq_one] at this
    omega
  let bound : ℕ → ℕ := fun m =>
    if h : ∃ p : ℕ, 0 < p ∧ Tn p m = m then
      let p := Nat.find h
      (Finset.range p).sup (fun j => Tn j m)
    else 0
  refine ⟨(Finset.range H).sup bound, ?_⟩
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

/-- Backward direction part 2: SparseWindows implies `R`. -/
private lemma SW_imp_R {H : ℕ} (hH : 0 < H) {V : ℕ → ℚ}
    (hV : ∀ x : ℕ, H ≤ x → 0 < V x ∧ (H ≤ T x → 2 * V (T x) = cQ x * V x))
    (hW : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∀ y : ℕ, H ≤ y → alpha ^ k ≤ log2p1 y → log2p1 y < alpha ^ k + 1 →
      ∃ t : ℕ, D (V y) t ∧ (k + 1) * (3 : ℕ) ^ t ≤ (y + 1) * 3 ^ k * 2 ^ t) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x := by
  classical
  obtain ⟨r₀, hr₀, hδbd, hhalf⟩ := exists_r0_small (δ := 1) zero_lt_one
  let B₀ := max H (2 ^ (40 * r₀))
  intro x hx
  by_contra hno
  have hinj : Function.Injective (fun k => Tn k x) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨i, j, hlt, hij⟩
    · exact hno ⟨j, i, hgt, hij.symm⟩
  -- Orbit eventually stays ≥ B₀
  have hfin : {k : ℕ | Tn k x < B₀}.Finite := by
    have hsub : {k : ℕ | Tn k x < B₀} ⊆ (fun k => Tn k x) ⁻¹' (Set.Iio B₀) := fun _ hk => hk
    exact ((Set.finite_Iio B₀).preimage hinj.injOn).subset hsub
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, B₀ ≤ Tn k x := by
    by_cases hemp : {k : ℕ | Tn k x < B₀} = ∅
    · refine ⟨0, fun k _ => ?_⟩
      by_contra hlt
      push Not at hlt
      have : k ∈ ({k : ℕ | Tn k x < B₀} : Set ℕ) := hlt
      rw [hemp] at this
      exact this
    · let S := hfin.toFinset
      refine ⟨S.sup id + 1, fun k hk => ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : k ∈ S := hfin.mem_toFinset.mpr hlt
      have hle : k ≤ S.sup id := Finset.le_sup (f := id) hmem
      omega
  let y₀ := Tn K₀ x
  have hy₀_geB : ∀ n : ℕ, B₀ ≤ Tn n y₀ := by
    intro n
    simpa only [y₀, ← Tn_add] using hK₀ (K₀ + n) (Nat.le_add_right K₀ n)
  have hy₀_geH : ∀ n : ℕ, H ≤ Tn n y₀ := fun n => (le_max_left _ _).trans (hy₀_geB n)
  have hy₀_gePow : ∀ n : ℕ, 2 ^ (40 * r₀) ≤ Tn n y₀ := fun n => (le_max_right _ _).trans (hy₀_geB n)
  have hy₀_inj : Function.Injective (fun n => Tn n y₀) := by
    intro i j hij
    have h1 : Tn (K₀ + i) x = Tn (K₀ + j) x := by simpa only [y₀, Tn_add] using hij
    have h2 := hinj h1
    omega
  -- uReal bound for all n: 2^n * (Tn n y₀ + 1) ≤ 4 * y₀ * 3^(oddCount n y₀)
  have hu_bound : ∀ n : ℕ,
      (2 : ℝ) ^ n * ((Tn n y₀ : ℝ) + 1) ≤ 4 * (y₀ : ℝ) * (3 : ℝ) ^ oddCount n y₀ := by
    intro n
    have hle := uReal_le_of_inj hr₀ (x₀ := y₀) (k := n) (fun j _ => hy₀_gePow j)
      (fun i j _ _ hij => hy₀_inj hij) hhalf
    have h1 : uReal n y₀ ≤ 2 * (y₀ : ℝ) := by
      have hy0R : (0 : ℝ) ≤ (y₀ : ℝ) := by positivity
      nlinarith
    unfold uReal at h1
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount n y₀ := by positivity
    rw [div_le_iff₀ h3pos] at h1
    have hTn1 : (1 : ℝ) ≤ (Tn n y₀ : ℝ) := by
      have : 1 ≤ Tn n y₀ := lt_of_lt_of_le hH (hy₀_geH n)
      exact_mod_cast this
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  -- Pick c₀ such that log2p1 y₀ ≤ alpha ^ c₀
  have htend_alpha : Filter.Tendsto (fun c : ℕ => alpha ^ c) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt alpha_gt_one
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, log2p1 y₀ < alpha ^ c₀ := by
    rw [Filter.tendsto_atTop_atTop] at htend_alpha
    obtain ⟨c, hc⟩ := htend_alpha (log2p1 y₀ + 1)
    exact ⟨c, by linarith [hc c le_rfl]⟩
  -- Pick K exceeding both c₀ and the constant bound 4 * y₀ * 3^(1 + c₀) * (3/2)^a₀
  let a₀ := (V y₀).num.natAbs
  have ha₀_pos : 0 < a₀ := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hV y₀ (hy₀_geH 0)).1).ne'
  let M_const : ℝ := 4 * (y₀ : ℝ) * (3 : ℝ) ^ (1 + c₀) * (3 / 2 : ℝ) ^ a₀
  let K : ℕ := max (c₀ + 1) (Nat.ceil M_const + 1)
  obtain ⟨k, hkK, hWk⟩ := hW K
  have hkc₀ : c₀ < k := by omega
  have hLy₀_lt : log2p1 y₀ < alpha ^ k :=
    lt_of_lt_of_le hc₀ (pow_le_pow_right₀ (by linarith [alpha_gt_one]) hkc₀.le)
  -- Since Tn n y₀ is injective, it eventually exceeds any bound, hence hits log2p1 ≥ alpha^k
  have hreach : ∃ n : ℕ, alpha ^ k ≤ log2p1 (Tn n y₀) := by
    let B_hit : ℕ := Nat.ceil ((2 : ℝ) ^ (alpha ^ k))
    have hfin_hit : {n : ℕ | Tn n y₀ < B_hit}.Finite := by
      have hsub : {n : ℕ | Tn n y₀ < B_hit} ⊆ (fun n => Tn n y₀) ⁻¹' (Set.Iio B_hit) := fun _ hn => hn
      exact ((Set.finite_Iio B_hit).preimage hy₀_inj.injOn).subset hsub
    obtain ⟨n, hn⟩ : ∃ n : ℕ, B_hit ≤ Tn n y₀ := by
      by_cases hemp : {n : ℕ | Tn n y₀ < B_hit} = ∅
      · refine ⟨0, ?_⟩
        by_contra hlt
        push Not at hlt
        have : (0 : ℕ) ∈ ({n : ℕ | Tn n y₀ < B_hit} : Set ℕ) := hlt
        rw [hemp] at this
        exact this
      · let S := hfin_hit.toFinset
        refine ⟨S.sup id + 1, ?_⟩
        by_contra hlt
        push Not at hlt
        have hmem : S.sup id + 1 ∈ S := hfin_hit.mem_toFinset.mpr hlt
        have hle : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) hmem
        omega
    refine ⟨n, ?_⟩
    have h1 : (2 : ℝ) ^ (alpha ^ k) ≤ (Tn n y₀ : ℝ) + 1 := by
      have hB : (2 : ℝ) ^ (alpha ^ k) ≤ (B_hit : ℝ) := Nat.le_ceil _
      have hnR : (B_hit : ℝ) ≤ (Tn n y₀ : ℝ) := by exact_mod_cast hn
      linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h1
    rw [Real.log_rpow (by norm_num)] at hlog
    unfold log2p1
    rwa [le_div_iff₀ log2_pos]
  -- First hitting time n of [alpha^k, ∞) lands in [alpha^k, alpha^k + 1)
  let n := Nat.find hreach
  have hn_ge : alpha ^ k ≤ log2p1 (Tn n y₀) := Nat.find_spec hreach
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    rw [h0', Tn_zero] at hn_ge
    linarith
  have hn_prev : log2p1 (Tn (n - 1) y₀) < alpha ^ k := by
    have hlt := Nat.find_min hreach (show n - 1 < n by omega)
    linarith
  have hn_lt : log2p1 (Tn n y₀) < alpha ^ k + 1 := by
    have hstep : Tn n y₀ = T (Tn (n - 1) y₀) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Tn_succ]
    rw [hstep]
    linarith [log2p1_T_le (Tn (n - 1) y₀)]
  let y := Tn n y₀
  obtain ⟨t, hDt, hWin⟩ := hWk y (hy₀_geH n) hn_ge hn_lt
  -- Bound k - evenCount n y₀ ≤ 1 + c₀
  have hL_upper : log2p1 y ≤ alpha ^ (n - oddCount n y₀ + 1 + c₀) := by
    have h1 := log2p1_le_alpha_pow_even n y₀
    have hapos : 0 ≤ alpha ^ (n - oddCount n y₀ + 1) :=
      pow_nonneg (by linarith [alpha_gt_one]) _
    calc log2p1 y
        ≤ alpha ^ (n - oddCount n y₀ + 1) * log2p1 y₀ := h1
      _ ≤ alpha ^ (n - oddCount n y₀ + 1) * alpha ^ c₀ :=
          mul_le_mul_of_nonneg_left hc₀.le hapos
      _ = alpha ^ (n - oddCount n y₀ + 1 + c₀) := (pow_add alpha _ _).symm
  have hk_le_even : k ≤ n - oddCount n y₀ + 1 + c₀ := by
    by_contra hgt
    have hlt : n - oddCount n y₀ + 1 + c₀ < k := by omega
    have hpow_lt : alpha ^ (n - oddCount n y₀ + 1 + c₀) < alpha ^ k :=
      pow_lt_pow_right₀ alpha_gt_one hlt
    linarith
  have hodd_k_le : oddCount n y₀ + k ≤ n + 1 + c₀ := by
    have hle := oddCount_le n y₀
    omega
  -- Bound n ≤ a₀ + t from 2^n * V y = 3^(oddCount n y₀) * V y₀
  have hiter := V_iter_eq (fun z hz hzT => (hV z hz).2 hzT) n y₀ (fun j _ => hy₀_geH j)
  have hq_eq : (2 : ℚ) ^ n * ((V y).num / (V y).den) =
      (3 : ℚ) ^ oddCount n y₀ * ((V y₀).num / (V y₀).den) := by
    simpa only [y, Rat.num_div_den] using hiter
  have hdy : ((V y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (V y).den_nz
  have hdy0 : ((V y₀).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (V y₀).den_nz
  have hZ_q : ((2 : ℤ) ^ n * (V y).num * (V y₀).den : ℚ) =
      ((3 : ℤ) ^ oddCount n y₀ * (V y₀).num * (V y).den : ℚ) := by
    field_simp [hdy, hdy0] at hq_eq
    push_cast
    linarith
  have hZ : (2 : ℤ) ^ n * (V y).num * (V y₀).den =
      (3 : ℤ) ^ oddCount n y₀ * (V y₀).num * (V y).den := by
    exact_mod_cast hZ_q
  have hN_eq : 2 ^ n * (V y).num.natAbs * (V y₀).den =
      3 ^ oddCount n y₀ * a₀ * (V y).den := by
    have h := congrArg Int.natAbs hZ
    simpa only [a₀, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      show Int.natAbs 2 = 2 from rfl, show Int.natAbs 3 = 3 from rfl] using h
  obtain ⟨u, hu_eq⟩ := hDt.1
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨u', rfl⟩ := h2u
    apply hDt.2
    refine ⟨u', ?_⟩
    rw [hu_eq, pow_succ]
    ring
  have hdvd1 : 2 ^ n ∣ (3 ^ oddCount n y₀ * u) * (a₀ * 2 ^ t) := by
    refine ⟨(V y).num.natAbs * (V y₀).den, ?_⟩
    rw [hu_eq] at hN_eq
    calc (3 ^ oddCount n y₀ * u) * (a₀ * 2 ^ t)
        = 3 ^ oddCount n y₀ * a₀ * (2 ^ t * u) := by ring
      _ = 2 ^ n * ((V y).num.natAbs * (V y₀).den) := by linarith
  have hcop1 : Nat.Coprime (2 ^ n) (3 ^ oddCount n y₀) :=
    Nat.Coprime.pow n (oddCount n y₀) (by decide)
  have hcop2 : Nat.Coprime (2 ^ n) u := by
    refine Nat.Coprime.pow_left n ?_
    rw [Nat.coprime_two_left]
    exact hu_odd
  have hdvd2 : 2 ^ n ∣ a₀ * 2 ^ t := (hcop1.mul_right hcop2).dvd_of_dvd_mul_left hdvd1
  have h2n_le : 2 ^ n ≤ a₀ * 2 ^ t :=
    Nat.le_of_dvd (Nat.mul_pos ha₀_pos (Nat.pow_pos (by decide))) hdvd2
  have hn_le_at : n ≤ a₀ + t := by
    have h1 : 2 ^ n ≤ 2 ^ (a₀ + t) := by
      calc 2 ^ n ≤ a₀ * 2 ^ t := h2n_le
        _ ≤ 2 ^ a₀ * 2 ^ t := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := a₀)).le
        _ = 2 ^ (a₀ + t) := (pow_add 2 a₀ t).symm
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  -- Final real inequality: k + 1 ≤ M_const, contradicting K ≤ k
  have hWinR : ((k : ℝ) + 1) * (3 : ℝ) ^ t ≤ ((y : ℝ) + 1) * (3 : ℝ) ^ k * (2 : ℝ) ^ t := by
    exact_mod_cast hWin
  have hWin_div : ((k : ℝ) + 1) * (3 / 2 : ℝ) ^ t ≤ ((y : ℝ) + 1) * (3 : ℝ) ^ k := by
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [div_pow, mul_div_assoc', div_le_iff₀ h2t]
    exact hWinR
  have hu_y : ((y : ℝ) + 1) * (3 : ℝ) ^ k ≤ M_const * (3 / 2 : ℝ) ^ t := by
    have h1 := hu_bound n
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h3k_pos : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
    have h2 : (2 : ℝ) ^ n * (((y : ℝ) + 1) * (3 : ℝ) ^ k) ≤
        4 * (y₀ : ℝ) * (3 : ℝ) ^ (oddCount n y₀ + k) := by
      rw [pow_add (3 : ℝ)]
      have : (2 : ℝ) ^ n * (((y : ℝ) + 1) * (3 : ℝ) ^ k) =
          ((2 : ℝ) ^ n * ((y : ℝ) + 1)) * (3 : ℝ) ^ k := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_right h1 h3k_pos
      linarith
    have h3pow : (3 : ℝ) ^ (oddCount n y₀ + k) ≤ (3 : ℝ) ^ (n + 1 + c₀) :=
      pow_le_pow_right₀ (by norm_num) hodd_k_le
    have h3 : (2 : ℝ) ^ n * (((y : ℝ) + 1) * (3 : ℝ) ^ k) ≤
        4 * (y₀ : ℝ) * (3 : ℝ) ^ (1 + c₀) * (3 : ℝ) ^ n := by
      have hy0_nn : (0 : ℝ) ≤ 4 * (y₀ : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h3pow hy0_nn
      have hrew : (3 : ℝ) ^ (n + 1 + c₀) = (3 : ℝ) ^ (1 + c₀) * (3 : ℝ) ^ n := by
        rw [← pow_add]; congr 1; omega
      rw [hrew] at hmul
      linarith
    have h4 : ((y : ℝ) + 1) * (3 : ℝ) ^ k ≤
        4 * (y₀ : ℝ) * (3 : ℝ) ^ (1 + c₀) * (3 / 2 : ℝ) ^ n := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ h2n]
      linarith
    have h5 : (3 / 2 : ℝ) ^ n ≤ (3 / 2 : ℝ) ^ a₀ * (3 / 2 : ℝ) ^ t := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hn_le_at
    have hcoeff_nn : 0 ≤ 4 * (y₀ : ℝ) * (3 : ℝ) ^ (1 + c₀) := by positivity
    calc ((y : ℝ) + 1) * (3 : ℝ) ^ k
        ≤ 4 * (y₀ : ℝ) * (3 : ℝ) ^ (1 + c₀) * (3 / 2 : ℝ) ^ n := h4
      _ ≤ 4 * (y₀ : ℝ) * (3 : ℝ) ^ (1 + c₀) * ((3 / 2 : ℝ) ^ a₀ * (3 / 2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left h5 hcoeff_nn
      _ = M_const * (3 / 2 : ℝ) ^ t := by simp only [M_const]; ring
  have h32t_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ t := by positivity
  have hk_le_M : (k : ℝ) + 1 ≤ M_const := by
    have hle : ((k : ℝ) + 1) * (3 / 2 : ℝ) ^ t ≤ M_const * (3 / 2 : ℝ) ^ t :=
      hWin_div.trans hu_y
    exact le_of_mul_le_mul_right hle h32t_pos
  have hk_gt_M : M_const < (k : ℝ) + 1 := by
    have h1 : M_const ≤ (Nat.ceil M_const : ℝ) := Nat.le_ceil M_const
    have h2 : Nat.ceil M_const + 1 ≤ k := by omega
    have h2R : ((Nat.ceil M_const : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  linarith

end ScaleSparseWindowsProof

theorem Conjectures.Collatz.ScaleSparseWindows : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let c : ℕ → ℚ := fun x => if x % 2 = 0 then 1 else 3; let F : Prop := ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M; let R : Prop := ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x; let D : ℚ → ℕ → Prop := fun q t => (2 : ℕ) ^ t ∣ q.den ∧ ¬ ((2 : ℕ) ^ (t + 1) ∣ q.den); let L : ℕ → ℝ := fun y => Real.log ((y : ℝ) + 1) / Real.log 2; let α : ℝ := Real.log 3 / Real.log 2; ((F ∧ R) ↔ (∃ H : ℕ, 0 < H ∧ ∃ V : ℕ → ℚ, (∀ x : ℕ, H ≤ x → 0 < V x ∧ (H ≤ T x → 2 * V (T x) = c x * V x)) ∧ (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∀ y : ℕ, H ≤ y → α ^ k ≤ L y → L y < α ^ k + 1 → ∃ t : ℕ, D (V y) t ∧ (k + 1) * (3 : ℕ) ^ t ≤ (y + 1) * 3 ^ k * 2 ^ t))))) := by
  dsimp only
  refine ⟨fun ⟨hF, hR⟩ => ScaleSparseWindowsProof.FR_imp_SW hF hR, ?_⟩
  rintro ⟨H, hH, V, hV, hW⟩
  exact ⟨ScaleSparseWindowsProof.SW_imp_F hH hV, ScaleSparseWindowsProof.SW_imp_R hH hV hW⟩
