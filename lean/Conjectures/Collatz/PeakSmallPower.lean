import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colO (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => colTn i x % 2 = 1)
private def colW (t x : ℕ) : ℕ := (colO t x).card

private lemma shift_aux :
    ∀ n x a : ℕ, colO n (x + 2 ^ n * a) = colO n x ∧ colTn n (x + 2 ^ n * a) = colTn n x + 3 ^ (colW n x) * a
  | 0, x, a => by
    have h0 : ∀ y, colO 0 y = ∅ := fun y => by simp [colO]
    simp [colW, colTn, h0]
  | n + 1, x, a => by
    have hpow : x + 2 ^ (n + 1) * a = x + 2 ^ n * (2 * a) := by ring
    obtain ⟨hW, hT⟩ := shift_aux n x (2 * a)
    rw [← hpow] at hW hT
    have hT' : colTn n (x + 2 ^ (n + 1) * a) = colTn n x + 2 * (3 ^ colW n x * a) := by
      rw [hT]; ring
    have hpar : colTn n (x + 2 ^ (n + 1) * a) % 2 = colTn n x % 2 := by
      rw [hT']; omega
    have hW1 : colO (n + 1) (x + 2 ^ (n + 1) * a) = colO (n + 1) x := by
      ext i
      simp only [colO, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colO n (x + 2 ^ (n + 1) * a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [hW] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colO n x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [← hW] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn n (x + 2 ^ (n + 1) * a)) = colT (colTn n x) + 3 ^ colW (n + 1) x * a
    have hnotmem : n ∉ colO n x := by simp [colO]
    have hWsucc : colO (n + 1) x = if colTn n x % 2 = 1 then insert n (colO n x) else colO n x := by
      unfold colO
      rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hodd : ¬ (colTn n x % 2 = 1) := by omega
      have hK : colW (n + 1) x = colW n x := by unfold colW; rw [hWsucc, if_neg hodd]
      rw [hK, if_pos (by rw [hpar]; exact hev), if_pos hev, hT']
      omega
    · have hodd : colTn n x % 2 = 1 := by omega
      have hK : colW (n + 1) x = colW n x + 1 := by
        unfold colW; rw [hWsucc, if_pos hodd, Finset.card_insert_of_notMem hnotmem]
      rw [hK, if_neg (by rw [hpar]; exact hev), if_neg hev, hT', pow_succ]
      have hmul : 3 * (colTn n x + 2 * (3 ^ colW n x * a)) + 1 =
          (3 * colTn n x + 1) + 2 * (3 ^ colW n x * 3 * a) := by ring
      rw [hmul]
      omega

private lemma pow3_odd : ∀ k : ℕ, 3 ^ k % 2 = 1
  | 0 => by decide
  | k + 1 => by
    have ih := pow3_odd k
    rw [pow_succ]
    omega

private lemma pair_weight (t x : ℕ) :
    (12 / 7 : ℝ) ^ colW (t + 1) x + (12 / 7 : ℝ) ^ colW (t + 1) (x + 2 ^ t) =
      (19 / 7 : ℝ) * (12 / 7 : ℝ) ^ colW t x := by
  have hs := shift_aux t x 1
  simp only [mul_one] at hs
  obtain ⟨hO, hT⟩ := hs
  have hW_eq : colW t (x + 2 ^ t) = colW t x := congrArg Finset.card hO
  have h3 : 3 ^ colW t x % 2 = 1 := pow3_odd (colW t x)
  have hnot1 : t ∉ colO t x := by simp [colO]
  have hnot2 : t ∉ colO t (x + 2 ^ t) := by simp [colO]
  have hsucc1 : colO (t + 1) x = if colTn t x % 2 = 1 then insert t (colO t x) else colO t x := by
    unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
  have hsucc2 : colO (t + 1) (x + 2 ^ t) =
      if colTn t (x + 2 ^ t) % 2 = 1 then insert t (colO t (x + 2 ^ t)) else colO t (x + 2 ^ t) := by
    unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hp : colTn t x % 2 = 1
  · have hp2 : ¬ (colTn t (x + 2 ^ t) % 2 = 1) := by rw [hT]; omega
    have h1 : colW (t + 1) x = colW t x + 1 := by
      unfold colW; rw [hsucc1, if_pos hp, Finset.card_insert_of_notMem hnot1]
    have h2 : colW (t + 1) (x + 2 ^ t) = colW t x := by
      unfold colW; rw [hsucc2, if_neg hp2, hO]
    rw [h1, h2, pow_succ]
    ring
  · have hp2 : colTn t (x + 2 ^ t) % 2 = 1 := by rw [hT]; omega
    have h1 : colW (t + 1) x = colW t x := by
      unfold colW; rw [hsucc1, if_neg hp]
    have h2 : colW (t + 1) (x + 2 ^ t) = colW t x + 1 := by
      unfold colW; rw [hsucc2, if_pos hp2, Finset.card_insert_of_notMem hnot2]; exact congrArg (· + 1) hW_eq
    rw [h1, h2, pow_succ]
    ring

private lemma icc_double_sum (f : ℕ → ℝ) (t : ℕ) :
    (∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ (t + 1)), f x) =
      ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ t), (f x + f (x + 2 ^ t)) := by
  have h1 : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow
  have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  have hunion : Finset.Icc (1 : ℕ) (2 ^ (t + 1)) =
      Finset.Icc 1 (2 ^ t) ∪ (Finset.Icc 1 (2 ^ t)).image (· + 2 ^ t) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨hy1, hy2⟩
      by_cases hle : y ≤ 2 ^ t
      · exact Or.inl ⟨hy1, hle⟩
      · refine Or.inr ⟨y - 2 ^ t, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨hy1, hy2⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩)
      · exact ⟨hy1, by omega⟩
      · exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ t)) ((Finset.Icc 1 (2 ^ t)).image (· + 2 ^ t)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_Icc, Finset.mem_image] at hy1 hy2
    obtain ⟨x, ⟨hx1, _⟩, rfl⟩ := hy2
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega),
    Finset.sum_add_distrib]


private lemma peak_weight_sum (t : ℕ) :
    (∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ t), (12 / 7 : ℝ) ^ (colW t x)) = (19 / 7 : ℝ) ^ t := by
  induction t with
  | zero =>
    have h0 : colO 0 1 = ∅ := by simp [colO]
    change (∑ x ∈ Finset.Icc (1 : ℕ) 1, (12 / 7 : ℝ) ^ colW 0 x) = 1
    simp [colW, h0]
  | succ t ih =>
    rw [icc_double_sum]
    have hstep : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ t),
        (12 / 7 : ℝ) ^ colW (t + 1) x + (12 / 7 : ℝ) ^ colW (t + 1) (x + 2 ^ t) =
          (19 / 7 : ℝ) * (12 / 7 : ℝ) ^ colW t x := fun x _ => pair_weight t x
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih, pow_succ]
    ring

private lemma peak_tail_card (t : ℕ) :
    (((Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (colW t x))).card : ℝ) ≤
      4 * ((38637 : ℝ) / 20000) ^ t := by
  set S : Finset ℕ := (Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (colW t x))
  set r : ℝ := (38637 : ℝ) / 20000
  have hr_pos : (0 : ℝ) < r := by norm_num [r]
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := S.exists_min_image (colW t) hne
    set m : ℕ := colW t x0
    have hx0_lt : 2 ^ t < 4 * 3 ^ m := (Finset.mem_filter.mp hx0).2
    have h3_147 : 3 ^ 147 < 2 ^ 233 := by norm_num
    have hlin : 147 * t ≤ 294 + 233 * m := by
      have hpow1 : (2 ^ t) ^ 147 < (4 * 3 ^ m) ^ 147 := Nat.pow_lt_pow_left hx0_lt (by decide)
      have hpow2 : (4 * 3 ^ m) ^ 147 ≤ 2 ^ (294 + 233 * m) := by
        calc (4 * 3 ^ m) ^ 147 = 4 ^ 147 * (3 ^ 147) ^ m := by rw [mul_pow, ← pow_mul, mul_comm m, pow_mul]
          _ ≤ 4 ^ 147 * (2 ^ 233) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt h3_147) m)
          _ = 2 ^ (294 + 233 * m) := by
            rw [← pow_mul, show (4 : ℕ) ^ 147 = (2 ^ 2) ^ 147 from rfl, ← pow_mul, ← pow_add]
      have hlt2 : 2 ^ (147 * t) < 2 ^ (294 + 233 * m) := by
        rw [mul_comm 147, pow_mul]
        exact lt_of_lt_of_le hpow1 hpow2
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2)
    have hsum_le : (S.card : ℝ) * (12 / 7 : ℝ) ^ m ≤ (19 / 7 : ℝ) ^ t := by
      have h1 : (S.card : ℝ) * (12 / 7 : ℝ) ^ m = ∑ _x ∈ S, (12 / 7 : ℝ) ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ _x ∈ S, (12 / 7 : ℝ) ^ m) ≤ ∑ x ∈ S, (12 / 7 : ℝ) ^ (colW t x) := by
        apply Finset.sum_le_sum
        intro x hx
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12 / 7) (hmin x hx)
      have h3 : (∑ x ∈ S, (12 / 7 : ℝ) ^ (colW t x)) ≤
          ∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ t), (12 / 7 : ℝ) ^ (colW t x) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x _ _; positivity
      rw [h1, ← peak_weight_sum t]
      exact le_trans h2 h3
    have hpow233 : ((S.card : ℝ) * (12 / 7 : ℝ) ^ m) ^ 233 ≤ ((19 / 7 : ℝ) ^ t) ^ 233 :=
      pow_le_pow_left₀ (by positivity) hsum_le 233
    have hmul294 : (S.card : ℝ) ^ 233 * (12 / 7 : ℝ) ^ (294 + 233 * m) ≤
        (12 / 7 : ℝ) ^ 294 * ((19 / 7 : ℝ) ^ 233) ^ t := by
      have hlhs : (S.card : ℝ) ^ 233 * (12 / 7 : ℝ) ^ (294 + 233 * m) =
          (12 / 7 : ℝ) ^ 294 * ((S.card : ℝ) * (12 / 7 : ℝ) ^ m) ^ 233 := by
        rw [mul_pow, ← pow_mul, mul_comm m 233, pow_add]; ring
      have hrhs : ((19 / 7 : ℝ) ^ t) ^ 233 = ((19 / 7 : ℝ) ^ 233) ^ t := by
        rw [← pow_mul, mul_comm t 233, pow_mul]
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left hpow233 (by positivity)
    have hstep1 : (S.card : ℝ) ^ 233 * (12 / 7 : ℝ) ^ (147 * t) ≤
        (12 / 7 : ℝ) ^ 294 * ((19 / 7 : ℝ) ^ 233) ^ t := by
      calc (S.card : ℝ) ^ 233 * (12 / 7 : ℝ) ^ (147 * t)
          ≤ (S.card : ℝ) ^ 233 * (12 / 7 : ℝ) ^ (294 + 233 * m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12 / 7) hlin
        _ ≤ (12 / 7 : ℝ) ^ 294 * ((19 / 7 : ℝ) ^ 233) ^ t := hmul294
    have hc4 : (12 / 7 : ℝ) ^ 294 ≤ (4 : ℝ) ^ 233 := by
      rw [show (294 : ℕ) = 200 + 94 from rfl, pow_add]
      norm_num
    have hc3 : (19 / 7 : ℝ) ^ 233 ≤ r ^ 233 * (12 / 7 : ℝ) ^ 147 := by norm_num [r]
    have hstep2 : (12 / 7 : ℝ) ^ 294 * ((19 / 7 : ℝ) ^ 233) ^ t ≤
        (4 * r ^ t) ^ 233 * (12 / 7 : ℝ) ^ (147 * t) := by
      have hrhs_eq : (4 * r ^ t) ^ 233 * (12 / 7 : ℝ) ^ (147 * t) =
          (4 : ℝ) ^ 233 * (r ^ 233 * (12 / 7 : ℝ) ^ 147) ^ t := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm t 233]; ring
      rw [hrhs_eq]
      exact mul_le_mul hc4 (pow_le_pow_left₀ (by positivity) hc3 t) (by positivity) (by positivity)
    have hpow_le : (S.card : ℝ) ^ 233 ≤ (4 * r ^ t) ^ 233 :=
      le_of_mul_le_mul_right (le_trans hstep1 hstep2) (by positivity : (0 : ℝ) < (12 / 7 : ℝ) ^ (147 * t))
    exact le_of_pow_le_pow_left₀ (by decide : 233 ≠ 0) (by positivity) hpow_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity


private lemma peak_arc_aux (x : ℕ) (hx : 1 ≤ x) :
    ∀ t : ℕ, 2 ^ t * colTn t x ≤ 3 ^ (colW t x) * (x + 2 ^ t - 1) ∧
      3 ^ (colW t x) * x ≤ 2 ^ t * colTn t x ∧
      (0 < colW t x → 3 ^ (colW t x) * x < 2 ^ t * colTn t x)
  | 0 => by
    have h0 : colO 0 x = ∅ := by simp [colO]
    simp [colW, h0, colTn]
  | t + 1 => by
    obtain ⟨hup, hlo, hstr⟩ := peak_arc_aux x hx t
    have hnotmem : t ∉ colO t x := by simp [colO]
    have hOsucc : colO (t + 1) x = if colTn t x % 2 = 1 then insert t (colO t x) else colO t x := by
      unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
    have h2pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h3pos : 1 ≤ 3 ^ colW t x := Nat.one_le_pow _ _ (by decide)
    change 2 ^ (t + 1) * colT (colTn t x) ≤ 3 ^ colW (t + 1) x * (x + 2 ^ (t + 1) - 1) ∧
      3 ^ colW (t + 1) x * x ≤ 2 ^ (t + 1) * colT (colTn t x) ∧
      (0 < colW (t + 1) x → 3 ^ colW (t + 1) x * x < 2 ^ (t + 1) * colT (colTn t x))
    unfold colT
    by_cases hev : colTn t x % 2 = 0
    · have hodd : ¬ (colTn t x % 2 = 1) := by omega
      have hW : colW (t + 1) x = colW t x := by unfold colW; rw [hOsucc, if_neg hodd]
      rw [hW, if_pos hev]
      have hstep : 2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * colTn t x := by
        have h2 : 2 * (colTn t x / 2) = colTn t x := by omega
        calc
          2 ^ (t + 1) * (colTn t x / 2) = 2 ^ t * (2 * (colTn t x / 2)) := by ring
          _ = 2 ^ t * colTn t x := by rw [h2]
      rw [hstep]
      refine ⟨hup.trans (Nat.mul_le_mul_left _ (by
        have : 2 ^ t ≤ 2 ^ (t + 1) := by rw [pow_succ]; omega
        omega)), hlo, hstr⟩
    · have hodd : colTn t x % 2 = 1 := by omega
      have hW : colW (t + 1) x = colW t x + 1 := by
        unfold colW; rw [hOsucc, if_pos hodd, Finset.card_insert_of_notMem hnotmem]
      rw [hW, if_neg hev]
      have hstep : 2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 3 * (2 ^ t * colTn t x) + 2 ^ t := by
        have h2 : 2 * ((3 * colTn t x + 1) / 2) = 3 * colTn t x + 1 := by omega
        calc
          2 ^ (t + 1) * ((3 * colTn t x + 1) / 2) = 2 ^ t * (2 * ((3 * colTn t x + 1) / 2)) := by ring
          _ = 2 ^ t * (3 * colTn t x + 1) := by rw [h2]
          _ = 3 * (2 ^ t * colTn t x) + 2 ^ t := by ring
      rw [hstep]
      have hup1 : 3 * (2 ^ t * colTn t x) + 2 ^ t ≤ 3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by
        have h1 : 3 * (2 ^ t * colTn t x) ≤ 3 * (3 ^ colW t x * (x + 2 ^ t - 1)) :=
          Nat.mul_le_mul_left 3 hup
        have h2 : 2 ^ t ≤ 3 ^ (colW t x + 1) * 2 ^ t := by
          have : 1 ≤ 3 ^ (colW t x + 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.le_mul_of_pos_left (2 ^ t) (by omega)
        have h3 : 3 * (3 ^ colW t x * (x + 2 ^ t - 1)) + 3 ^ (colW t x + 1) * 2 ^ t =
            3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by
          have ha : x + 2 ^ t - 1 + 2 ^ t = x + 2 ^ (t + 1) - 1 := by
            have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
            omega
          calc
            3 * (3 ^ colW t x * (x + 2 ^ t - 1)) + 3 ^ (colW t x + 1) * 2 ^ t
                = 3 ^ (colW t x + 1) * ((x + 2 ^ t - 1) + 2 ^ t) := by ring
            _ = 3 ^ (colW t x + 1) * (x + 2 ^ (t + 1) - 1) := by rw [ha]
        omega
      have hstr1 : 3 ^ (colW t x + 1) * x < 3 * (2 ^ t * colTn t x) + 2 ^ t := by
        have h1 : 3 ^ (colW t x + 1) * x = 3 * (3 ^ colW t x * x) := by ring
        rw [h1]
        have h2 : 3 * (3 ^ colW t x * x) ≤ 3 * (2 ^ t * colTn t x) := Nat.mul_le_mul_left 3 hlo
        omega
      exact ⟨hup1, hstr1.le, fun _ => hstr1⟩



private lemma colTn_add (a b x : ℕ) : colTn (a + b) x = colTn b (colTn a x) := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change colT (colTn (a + m) x) = colT (colTn m (colTn a x))
    rw [ih]

private lemma colTn_mul {k x : ℕ} (hret : colTn k x = x) : ∀ m : ℕ, colTn (m * k) x = x := by
  intro m
  induction m with
  | zero => simp [colTn]
  | succ r ih =>
    rw [Nat.succ_mul, colTn_add, ih, hret]

private lemma colTn_pos {x : ℕ} (hx : 1 ≤ x) : ∀ t : ℕ, 1 ≤ colTn t x := by
  intro t
  induction t with
  | zero => exact hx
  | succ m ih =>
    change 1 ≤ colT (colTn m x)
    unfold colT
    by_cases hev : colTn m x % 2 = 0 <;> simp [hev] <;> omega

private lemma peak_per_inj (t x y : ℕ)
    (hx : ∃ k : ℕ, k > 0 ∧ colTn k x = x)
    (hy : ∃ k : ℕ, k > 0 ∧ colTn k y = y)
    (heq : colTn t x = colTn t y) : x = y := by
  obtain ⟨kx, hkx, hretx⟩ := hx
  obtain ⟨ky, hky, hrety⟩ := hy
  let K := kx * ky
  have hKpos : 0 < K := Nat.mul_pos hkx hky
  have hKx : colTn K x = x := by
    have : K = ky * kx := Nat.mul_comm kx ky
    rw [this]; exact colTn_mul hretx ky
  have hKy : colTn K y = y := colTn_mul hrety kx
  let m := t + 1
  have htm : t ≤ m * K := by
    calc t ≤ m := by omega
      _ = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * K := Nat.mul_le_mul_left m hKpos
  calc x = colTn (m * K) x := (colTn_mul hKx m).symm
    _ = colTn (t + (m * K - t)) x := by rw [Nat.add_sub_of_le htm]
    _ = colTn (m * K - t) (colTn t x) := colTn_add t _ x
    _ = colTn (m * K - t) (colTn t y) := by rw [heq]
    _ = colTn (t + (m * K - t)) y := (colTn_add t _ y).symm
    _ = colTn (m * K) y := by rw [Nat.add_sub_of_le htm]
    _ = y := colTn_mul hKy m

private theorem peak_points_local : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let per : ℕ → Prop := fun x => ∃ k : ℕ, k > 0 ∧ Tn k x = x; ∃ r c : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < c ∧ ∀ t : ℕ, ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ per x) → (s.card : ℝ) ≤ c * r ^ t)) := by
  classical
  dsimp only
  set r : ℝ := (38637 : ℝ) / 20000
  set c : ℝ := 4 * r / (r - 1)
  have hr1 : 1 < r := by norm_num [r]
  have hr20 : r ^ 20 < 2 ^ 19 := by norm_num [r]
  have hc_pos : 0 < c := by norm_num [c, r]
  have hc_ge1 : (1 : ℝ) ≤ c := by norm_num [c, r]
  have hc_rec : 4 * r + c = c * r := by norm_num [c, r]
  refine ⟨r, c, hr1, hr20, hc_pos, ?_⟩
  intro t
  induction t with
  | zero =>
    intro s hs
    have hsub : s ⊆ ({1} : Finset ℕ) := by
      intro x hx
      have h := hs x hx
      simp only [Finset.mem_singleton]
      omega
    have hcard : s.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    have hcardR : (s.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa [pow_zero] using le_trans hcardR hc_ge1
  | succ t ih =>
    intro s hs
    let sBad : Finset ℕ := s.filter (fun x => (2 : ℕ) ^ (t + 1) < 4 * 3 ^ (colW (t + 1) x))
    let sGood : Finset ℕ := s.filter (fun x => ¬ ((2 : ℕ) ^ (t + 1) < 4 * 3 ^ (colW (t + 1) x)))
    have hsplit : s.card = sBad.card + sGood.card := by
      have hunion : sBad ∪ sGood = s := by
        ext x; simp only [sBad, sGood, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint sBad sGood := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hBad_sub : sBad ⊆ (Finset.Icc (1 : ℕ) (2 ^ (t + 1))).filter
        (fun x => (2 : ℕ) ^ (t + 1) < 4 * 3 ^ (colW (t + 1) x)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxs, hcond⟩
      have hxbd := hs x hxs
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxbd.1, hxbd.2.1⟩, hcond⟩
    have hBad_card : (sBad.card : ℝ) ≤ 4 * r ^ (t + 1) := by
      calc (sBad.card : ℝ)
          ≤ (((Finset.Icc (1 : ℕ) (2 ^ (t + 1))).filter
              (fun x => (2 : ℕ) ^ (t + 1) < 4 * 3 ^ (colW (t + 1) x))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hBad_sub
        _ ≤ 4 * r ^ (t + 1) := peak_tail_card (t + 1)
    let img : Finset ℕ := sGood.image (colTn (t + 1))
    have hinj : Set.InjOn (colTn (t + 1)) (sGood : Set ℕ) := by
      intro x hx y hy hxy
      exact peak_per_inj (t + 1) x y (hs x (Finset.mem_filter.mp hx).1).2.2
        (hs y (Finset.mem_filter.mp hy).1).2.2 hxy
    have hGood_eq : sGood.card = img.card := (Finset.card_image_of_injOn hinj).symm
    have himg_ok : ∀ y ∈ img, 1 ≤ y ∧ y ≤ 2 ^ t ∧ ∃ k : ℕ, k > 0 ∧ colTn k y = y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxGood, rfl⟩
      rcases Finset.mem_filter.mp hxGood with ⟨hxs, hnotbad⟩
      rcases hs x hxs with ⟨hx1, hx2, k, hkpos, hret⟩
      have h4le : 4 * 3 ^ colW (t + 1) x ≤ 2 ^ (t + 1) := by omega
      have harc := (peak_arc_aux x hx1 (t + 1)).1
      have hyle : colTn (t + 1) x ≤ 2 ^ t := by
        have h2pow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
        have h1 : 2 ^ (t + 1) * colTn (t + 1) x ≤ 3 ^ colW (t + 1) x * (2 * 2 ^ (t + 1)) := by
          calc 2 ^ (t + 1) * colTn (t + 1) x
              ≤ 3 ^ colW (t + 1) x * (x + 2 ^ (t + 1) - 1) := harc
            _ ≤ 3 ^ colW (t + 1) x * (2 * 2 ^ (t + 1)) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 * (3 ^ colW (t + 1) x * (2 * 2 ^ (t + 1))) ≤ 2 ^ (t + 1) * (2 * 2 ^ t) := by
          calc 2 * (3 ^ colW (t + 1) x * (2 * 2 ^ (t + 1)))
              = (4 * 3 ^ colW (t + 1) x) * 2 ^ (t + 1) := by ring
            _ ≤ 2 ^ (t + 1) * 2 ^ (t + 1) := Nat.mul_le_mul_right _ h4le
            _ = 2 ^ (t + 1) * (2 * 2 ^ t) := by rw [h2pow]
        have h3 : 2 ^ (t + 1) * (2 * colTn (t + 1) x) ≤ 2 ^ (t + 1) * (2 * 2 ^ t) := by
          have : 2 ^ (t + 1) * (2 * colTn (t + 1) x) = 2 * (2 ^ (t + 1) * colTn (t + 1) x) := by ring
          rw [this]
          exact le_trans (Nat.mul_le_mul_left 2 h1) h2
        have h4 : 2 * colTn (t + 1) x ≤ 2 * 2 ^ t :=
          Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))
        omega
      refine ⟨colTn_pos hx1 (t + 1), hyle, k, hkpos, ?_⟩
      change colTn k x = x at hret
      rw [← colTn_add, Nat.add_comm (t + 1) k, colTn_add, hret]
    have hGood_card : (sGood.card : ℝ) ≤ c * r ^ t := by
      rw [hGood_eq]
      exact ih img himg_ok
    have hsplitR : (s.card : ℝ) = (sBad.card : ℝ) + (sGood.card : ℝ) := by exact_mod_cast hsplit
    calc (s.card : ℝ)
        = (sBad.card : ℝ) + (sGood.card : ℝ) := hsplitR
      _ ≤ 4 * r ^ (t + 1) + c * r ^ t := add_le_add hBad_card hGood_card
      _ = (4 * r + c) * r ^ t := by rw [pow_succ]; ring
      _ = (c * r) * r ^ t := by rw [hc_rec]
      _ = c * r ^ (t + 1) := by rw [pow_succ]; ring


private lemma pow_ge_one_add_mul {α : ℝ} (hα : 1 ≤ α) :
    ∀ t : ℕ, 1 + (t : ℝ) * (α - 1) ≤ α ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (m : ℝ) * (α - 1)) * α ≤ α ^ m * α :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 + ((m : ℝ) + 1) * (α - 1) ≤ (1 + (m : ℝ) * (α - 1)) * α := by
      have hdiff : (1 + (m : ℝ) * (α - 1)) * α - (1 + ((m : ℝ) + 1) * (α - 1)) =
          (m : ℝ) * (α - 1) ^ 2 := by ring
      have hnn : 0 ≤ (m : ℝ) * (α - 1) ^ 2 := by positivity
      linarith
    linarith

theorem Conjectures.Collatz.PeakSmallPower : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => x ≥ 1 ∧ A > 0 ∧ Tn A x = x ∧ (∀ j : ℕ, 0 < j → j < A → Tn j x ≠ x); let M : ℕ → ℕ → ℕ := fun A x => (Finset.range A).sup (fun i => Tn i x); ∀ c : ℕ, ∃ B : ℕ, ∀ x A : ℕ, C x A → (M A x) ^ 19 ≤ c * (W A x) ^ 20 → W A x ≤ B)) := by
  classical
  dsimp only
  intro c
  obtain ⟨r, c0, hr1, hr20, hc0pos, hpp⟩ := peak_points_local
  have hr20pos : 0 < r ^ 20 := pow_pos (by linarith) 20
  let α : ℝ := (2 : ℝ) ^ 19 / r ^ 20
  have hα1 : 1 < α := by
    dsimp [α]; rw [one_lt_div hr20pos]; exact hr20
  let Kconst : ℝ := (2 : ℝ) ^ 19 * (c : ℝ) * c0 ^ 20
  let T : ℕ := Nat.ceil (Kconst / (α - 1)) + 1
  let B : ℕ := Nat.ceil (c0 * r ^ T)
  refine ⟨B, ?_⟩
  intro x A hC hMpow
  rcases hC with ⟨hx1, hApos, hret, hmin⟩
  change colTn A x = x at hret
  -- The A points on the minimal cycle are pairwise distinct
  let s : Finset ℕ := (Finset.range A).image (fun i => colTn i x)
  have hinj : Set.InjOn (fun i => colTn i x) (Finset.range A : Set ℕ) := by
    intro i hi j hj heq
    have hiA : i < A := Finset.mem_range.mp hi
    have hjA : j < A := Finset.mem_range.mp hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hret_sub : colTn (j - i) x = x := by
        have h1 : colTn (A - i) (colTn i x) = colTn (A - i) (colTn j x) := congrArg (colTn (A - i)) heq
        rw [← colTn_add, Nat.add_sub_of_le (le_of_lt hiA), hret] at h1
        rw [← colTn_add, show j + (A - i) = A + (j - i) by omega, colTn_add, hret] at h1
        exact h1.symm
      exact hmin (j - i) (by omega) (by omega) hret_sub
    · have hret_sub : colTn (i - j) x = x := by
        have h1 : colTn (A - j) (colTn j x) = colTn (A - j) (colTn i x) := congrArg (colTn (A - j)) heq.symm
        rw [← colTn_add, Nat.add_sub_of_le (le_of_lt hjA), hret] at h1
        rw [← colTn_add, show i + (A - j) = A + (i - j) by omega, colTn_add, hret] at h1
        exact h1.symm
      exact hmin (i - j) (by omega) (by omega) hret_sub
  have hs_card : s.card = A := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  set Mval : ℕ := (Finset.range A).sup (fun i => colTn i x)
  have hMge1 : 1 ≤ Mval := by
    have h0 : 0 ∈ Finset.range A := Finset.mem_range.mpr hApos
    exact le_trans hx1 (Finset.le_sup (f := fun i => colTn i x) h0)
  let t : ℕ := Nat.log 2 Mval + 1
  have hMlt2t : Mval < 2 ^ t := Nat.lt_pow_succ_log_self (by decide) Mval
  have h2t_le_2M : 2 ^ t ≤ 2 * Mval := by
    have h1 : 2 ^ Nat.log 2 Mval ≤ Mval := Nat.pow_log_le_self 2 (by omega)
    dsimp [t]; rw [pow_succ']; omega
  have hs_ok : ∀ y ∈ s, 1 ≤ y ∧ y ≤ 2 ^ t ∧ ∃ k : ℕ, k > 0 ∧ colTn k y = y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    refine ⟨colTn_pos hx1 i, le_trans (Finset.le_sup (f := fun j => colTn j x) hi) (le_of_lt hMlt2t), A, hApos, ?_⟩
    rw [← colTn_add, Nat.add_comm i A, colTn_add, hret]
  have hA_le : (A : ℝ) ≤ c0 * r ^ t := by
    rw [← hs_card]
    exact hpp t s hs_ok
  have hW_le_A : colW A x ≤ A := by
    calc colW A x ≤ (Finset.range A).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = A := Finset.card_range A
  have hW_le : (colW A x : ℝ) ≤ c0 * r ^ t := le_trans (by exact_mod_cast hW_le_A) hA_le
  have ht_le_T : t ≤ T := by
    have hMpowR : (Mval : ℝ) ^ 19 ≤ (c : ℝ) * (colW A x : ℝ) ^ 20 := by exact_mod_cast hMpow
    have h2tR : ((2 : ℝ) ^ t) ^ 19 ≤ (2 : ℝ) ^ 19 * (Mval : ℝ) ^ 19 := by
      have : ((2 : ℝ) ^ t) ≤ 2 * (Mval : ℝ) := by exact_mod_cast h2t_le_2M
      have h1 := pow_le_pow_left₀ (by positivity) this 19
      rwa [mul_pow] at h1
    have hW20 : (colW A x : ℝ) ^ 20 ≤ (c0 * r ^ t) ^ 20 :=
      pow_le_pow_left₀ (by positivity) hW_le 20
    have hineq : ((2 : ℝ) ^ 19) ^ t ≤ Kconst * (r ^ 20) ^ t := by
      have h1 : ((2 : ℝ) ^ 19) ^ t = ((2 : ℝ) ^ t) ^ 19 := by rw [← pow_mul, mul_comm 19 t, pow_mul]
      have h2 : (c0 * r ^ t) ^ 20 = c0 ^ 20 * (r ^ 20) ^ t := by
        rw [mul_pow, ← pow_mul, mul_comm t 20, pow_mul]
      rw [h1]
      calc ((2 : ℝ) ^ t) ^ 19
          ≤ (2 : ℝ) ^ 19 * (Mval : ℝ) ^ 19 := h2tR
        _ ≤ (2 : ℝ) ^ 19 * ((c : ℝ) * (colW A x : ℝ) ^ 20) := mul_le_mul_of_nonneg_left hMpowR (by positivity)
        _ ≤ (2 : ℝ) ^ 19 * ((c : ℝ) * (c0 * r ^ t) ^ 20) := by
            apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW20 (by positivity)) (by positivity)
        _ = Kconst * (r ^ 20) ^ t := by dsimp [Kconst]; rw [h2]; ring
    have hαt : α ^ t ≤ Kconst := by
      dsimp [α]
      rw [div_pow, div_le_iff₀ (pow_pos hr20pos t)]
      exact hineq
    have hbern := pow_ge_one_add_mul (le_of_lt hα1) t
    have ht_real : (t : ℝ) ≤ Kconst / (α - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hceil : (t : ℝ) ≤ (Nat.ceil (Kconst / (α - 1)) : ℝ) := le_trans ht_real (Nat.le_ceil _)
    have ht_le_ceil : t ≤ Nat.ceil (Kconst / (α - 1)) := by exact_mod_cast hceil
    dsimp [T]; omega
  have hW_le_B : (colW A x : ℝ) ≤ (B : ℝ) := by
    calc (colW A x : ℝ) ≤ c0 * r ^ t := hW_le
      _ ≤ c0 * r ^ T := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hr1) ht_le_T) (le_of_lt hc0pos)
      _ ≤ (B : ℝ) := Nat.le_ceil _
  exact_mod_cast hW_le_B
