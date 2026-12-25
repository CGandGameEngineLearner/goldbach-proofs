import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)
private def colK (n x : ℕ) : ℕ := (colW n x).card

private lemma shift_aux :
    ∀ n x a : ℕ, colW n (x + 2 ^ n * a) = colW n x ∧ colTn n (x + 2 ^ n * a) = colTn n x + 3 ^ (colK n x) * a
  | 0, x, a => by
    have h0 : ∀ y, colW 0 y = ∅ := fun y => by simp [colW]
    simp [colK, colTn, h0]
  | n + 1, x, a => by
    have hpow : x + 2 ^ (n + 1) * a = x + 2 ^ n * (2 * a) := by ring
    obtain ⟨hW, hT⟩ := shift_aux n x (2 * a)
    rw [← hpow] at hW hT
    have hT' : colTn n (x + 2 ^ (n + 1) * a) = colTn n x + 2 * (3 ^ colK n x * a) := by rw [hT]; ring
    have hpar : colTn n (x + 2 ^ (n + 1) * a) % 2 = colTn n x % 2 := by rw [hT']; omega
    have hW1 : colW (n + 1) (x + 2 ^ (n + 1) * a) = colW (n + 1) x := by
      ext i
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n (x + 2 ^ (n + 1) * a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [← hW] at hmem; exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn n (x + 2 ^ (n + 1) * a)) = colT (colTn n x) + 3 ^ colK (n + 1) x * a
    have hnotmem : n ∉ colW n x := by simp [colW]
    have hWsucc : colW (n + 1) x = if colTn n x % 2 = 1 then insert n (colW n x) else colW n x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hK : colK (n + 1) x = colK n x := by unfold colK; rw [hWsucc, if_neg (by omega)]
      rw [hK, if_pos (by rw [hpar]; exact hev), if_pos hev, hT']; omega
    · have hK : colK (n + 1) x = colK n x + 1 := by
        unfold colK; rw [hWsucc, if_pos (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hK, if_neg (by rw [hpar]; exact hev), if_neg hev, hT', pow_succ]
      have hmul : 3 * (colTn n x + 2 * (3 ^ colK n x * a)) + 1 =
          (3 * colTn n x + 1) + 2 * (3 ^ colK n x * 3 * a) := by ring
      rw [hmul]; omega

private lemma rem_lt : ∀ n b : ℕ, b < 2 ^ n → colTn n b < 3 ^ (colK n b)
  | 0, b, hb => by
    have hb0 : b = 0 := by omega
    subst hb0
    have h0 : colW 0 0 = ∅ := by simp [colW]
    simp [colK, h0, colTn]
  | n + 1, b, hb => by
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hbn : b / 2 ^ n ≤ 1 := by
      have : b < 2 ^ n * 2 := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (show b < 2 ^ n * 2 by omega))
    have hrem : b % 2 ^ n < 2 ^ n := Nat.mod_lt b (Nat.pow_pos (by decide))
    have hsplit : b = b % 2 ^ n + 2 ^ n * (b / 2 ^ n) := by
      have := Nat.div_add_mod b (2 ^ n); omega
    obtain ⟨hW, hT⟩ := shift_aux n (b % 2 ^ n) (b / 2 ^ n)
    rw [← hsplit] at hW hT
    have hKeq : colK n b = colK n (b % 2 ^ n) := congrArg Finset.card hW
    have hlt0 : colTn n (b % 2 ^ n) < 3 ^ (colK n b) := by
      rw [hKeq]; exact rem_lt n (b % 2 ^ n) hrem
    have hlt2 : colTn n b < 2 * 3 ^ (colK n b) := by
      rw [hT, ← hKeq]
      have hmul : 3 ^ colK n b * (b / 2 ^ n) ≤ 3 ^ colK n b * 1 := Nat.mul_le_mul_left _ hbn
      omega
    have hnotmem : n ∉ colW n b := by simp [colW]
    have hWsucc : colW (n + 1) b = if colTn n b % 2 = 1 then insert n (colW n b) else colW n b := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change colT (colTn n b) < 3 ^ colK (n + 1) b
    unfold colT
    by_cases hev : colTn n b % 2 = 0
    · have hK : colK (n + 1) b = colK n b := by unfold colK; rw [hWsucc, if_neg (by omega)]
      rw [hK, if_pos hev]; omega
    · have hK : colK (n + 1) b = colK n b + 1 := by
        unfold colK; rw [hWsucc, if_pos (by omega), Finset.card_insert_of_notMem hnotmem]
      rw [hK, if_neg hev, pow_succ]; omega

private lemma quotient_eq (n x : ℕ) : colTn n x / 3 ^ (colK n x) = x / 2 ^ n := by
  have hrem : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.pow_pos (by decide))
  have hsplit : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := by
    have := Nat.div_add_mod x (2 ^ n); omega
  obtain ⟨hW, hT⟩ := shift_aux n (x % 2 ^ n) (x / 2 ^ n)
  rw [← hsplit] at hW hT
  have hKeq : colK n x = colK n (x % 2 ^ n) := congrArg Finset.card hW
  have hlt : colTn n (x % 2 ^ n) < 3 ^ colK n x := by
    rw [hKeq]; exact rem_lt n (x % 2 ^ n) hrem
  rw [hT, ← hKeq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, zero_add]

theorem Conjectures.Collatz.ReturnQuotient : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n x : ℕ, Tn n x / 3 ^ (K n x) = x / 2 ^ n)) := by
  exact quotient_eq
