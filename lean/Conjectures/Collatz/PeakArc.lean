import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colO (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => colTn i x % 2 = 1)
private def colW (t x : ℕ) : ℕ := (colO t x).card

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

theorem Conjectures.Collatz.PeakArc : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∀ x t : ℕ, x ≥ 1 → 2 ^ t * Tn t x ≤ 3 ^ (W t x) * (x + 2 ^ t - 1) ∧ (0 < W t x → 3 ^ (W t x) * x < 2 ^ t * Tn t x))) := by
  dsimp only
  intro x t hx
  obtain ⟨h1, _, h3⟩ := peak_arc_aux x hx t
  exact ⟨h1, h3⟩
