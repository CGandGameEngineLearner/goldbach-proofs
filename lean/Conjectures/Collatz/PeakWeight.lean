import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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

theorem Conjectures.Collatz.PeakWeight : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∀ t : ℕ, (∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ t), (12 / 7 : ℝ) ^ (W t x)) = (19 / 7 : ℝ) ^ t)) := by
  dsimp only
  intro t
  induction t with
  | zero =>
    have h0 : colO 0 1 = ∅ := by simp [colO]
    change (∑ x ∈ Finset.Icc (1 : ℕ) 1, (12 / 7 : ℝ) ^ colW 0 x) = 1
    simp [colW, h0]
  | succ t ih =>
    change (∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ (t + 1)), (12 / 7 : ℝ) ^ colW (t + 1) x) = (19 / 7 : ℝ) ^ (t + 1)
    rw [icc_double_sum]
    have hstep : ∀ x ∈ Finset.Icc (1 : ℕ) (2 ^ t),
        (12 / 7 : ℝ) ^ colW (t + 1) x + (12 / 7 : ℝ) ^ colW (t + 1) (x + 2 ^ t) =
          (19 / 7 : ℝ) * (12 / 7 : ℝ) ^ colW t x := fun x _ => pair_weight t x
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    change (∑ x ∈ Finset.Icc (1 : ℕ) (2 ^ t), (12 / 7 : ℝ) ^ colW t x) = (19 / 7 : ℝ) ^ t at ih
    rw [ih, pow_succ]
    ring
