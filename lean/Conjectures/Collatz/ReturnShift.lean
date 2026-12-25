import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)
private def colK (n x : ℕ) : ℕ := (colW n x).card

private lemma return_shift_aux :
    ∀ n x a : ℕ, colW n (x + 2 ^ n * a) = colW n x ∧ colTn n (x + 2 ^ n * a) = colTn n x + 3 ^ (colK n x) * a
  | 0, x, a => by
    have h0 : ∀ y, colW 0 y = ∅ := fun y => by simp [colW]
    simp [colK, colTn, h0]
  | n + 1, x, a => by
    have hpow : x + 2 ^ (n + 1) * a = x + 2 ^ n * (2 * a) := by ring
    obtain ⟨hW, hT⟩ := return_shift_aux n x (2 * a)
    rw [← hpow] at hW hT
    have hT' : colTn n (x + 2 ^ (n + 1) * a) = colTn n x + 2 * (3 ^ colK n x * a) := by
      rw [hT]; ring
    have hpar : colTn n (x + 2 ^ (n + 1) * a) % 2 = colTn n x % 2 := by
      rw [hT']; omega
    have hW1 : colW (n + 1) (x + 2 ^ (n + 1) * a) = colW (n + 1) x := by
      ext i
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hi, hp⟩
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n (x + 2 ^ (n + 1) * a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [hW] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [← hpar]; exact hp
      · refine ⟨hi, ?_⟩
        by_cases hin : i < n
        · have hmem : i ∈ colW n x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hp⟩
          rw [← hW] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · have heq : i = n := by omega
          subst heq; rw [hpar]; exact hp
    refine ⟨hW1, ?_⟩
    change colT (colTn n (x + 2 ^ (n + 1) * a)) = colT (colTn n x) + 3 ^ colK (n + 1) x * a
    have hnotmem : n ∉ colW n x := by simp [colW]
    have hWsucc : colW (n + 1) x = if colTn n x % 2 = 1 then insert n (colW n x) else colW n x := by
      unfold colW
      rw [Finset.range_add_one, Finset.filter_insert]
    unfold colT
    by_cases hev : colTn n x % 2 = 0
    · have hodd : ¬ (colTn n x % 2 = 1) := by omega
      have hK : colK (n + 1) x = colK n x := by
        unfold colK; rw [hWsucc, if_neg hodd]
      rw [hK, if_pos (by rw [hpar]; exact hev), if_pos hev, hT']
      omega
    · have hodd : colTn n x % 2 = 1 := by omega
      have hK : colK (n + 1) x = colK n x + 1 := by
        unfold colK; rw [hWsucc, if_pos hodd, Finset.card_insert_of_notMem hnotmem]
      rw [hK, if_neg (by rw [hpar]; exact hev), if_neg hev, hT', pow_succ]
      have hmul : 3 * (colTn n x + 2 * (3 ^ colK n x * a)) + 1 =
          (3 * colTn n x + 1) + 2 * (3 ^ colK n x * 3 * a) := by ring
      rw [hmul]
      omega

theorem Conjectures.Collatz.ReturnShift : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; ∀ n x a : ℕ, W n (x + 2 ^ n * a) = W n x ∧ Tn n (x + 2 ^ n * a) = Tn n x + 3 ^ (K n x) * a)) := by
  exact return_shift_aux
