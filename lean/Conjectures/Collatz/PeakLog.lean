import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colO (t x : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => colTn i x % 2 = 1)
private def colW (t x : ℕ) : ℕ := (colO t x).card

private lemma colT_pos {y : ℕ} (hy : 1 ≤ y) : 1 ≤ colT y := by
  unfold colT; split <;> omega

private lemma colTn_pos {x : ℕ} (hx : 1 ≤ x) : ∀ t : ℕ, 1 ≤ colTn t x
  | 0 => hx
  | t + 1 => colT_pos (colTn_pos hx t)

private lemma peak_log_aux (x : ℕ) (hx : 1 ≤ x) :
    ∀ t : ℕ, Real.log (colTn t x : ℝ) - Real.log (x : ℝ) +
      ((t : ℝ) - (Real.log 3 / Real.log 2) * (colW t x : ℝ)) * Real.log 2 =
      ∑ i ∈ colO t x, Real.log (1 + 1 / (3 * (colTn i x : ℝ)))
  | 0 => by
    have h0 : colO 0 x = ∅ := by simp [colO]
    simp [colW, h0, colTn]
  | t + 1 => by
    have ih := peak_log_aux x hx t
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hyt_pos : (0 : ℝ) < (colTn t x : ℝ) := by exact_mod_cast colTn_pos hx t
    have hyt1_pos : (0 : ℝ) < (colTn (t + 1) x : ℝ) := by exact_mod_cast colTn_pos hx (t + 1)
    have hnotmem : t ∉ colO t x := by simp [colO]
    have hOsucc : colO (t + 1) x = if colTn t x % 2 = 1 then insert t (colO t x) else colO t x := by
      unfold colO; rw [Finset.range_add_one, Finset.filter_insert]
    have hmul_log2 : (Real.log 3 / Real.log 2) * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hlog2_ne
    by_cases hev : colTn t x % 2 = 0
    · have hodd : ¬ (colTn t x % 2 = 1) := by omega
      have hOeq : colO (t + 1) x = colO t x := by rw [hOsucc, if_neg hodd]
      have hWeq : colW (t + 1) x = colW t x := congrArg Finset.card hOeq
      have h2nat : 2 * colTn (t + 1) x = colTn t x := by
        change 2 * colT (colTn t x) = colTn t x
        unfold colT; rw [if_pos hev]; omega
      have h2real : (2 : ℝ) * (colTn (t + 1) x : ℝ) = (colTn t x : ℝ) := by exact_mod_cast h2nat
      have hlog_step : Real.log (colTn (t + 1) x : ℝ) + Real.log 2 = Real.log (colTn t x : ℝ) := by
        rw [← Real.log_mul hyt1_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm, h2real]
      rw [hOeq, hWeq, Nat.cast_add, Nat.cast_one]
      linarith
    · have hodd : colTn t x % 2 = 1 := by omega
      have hOeq : colO (t + 1) x = insert t (colO t x) := by rw [hOsucc, if_pos hodd]
      have hWeq : colW (t + 1) x = colW t x + 1 := by
        unfold colW; rw [hOeq, Finset.card_insert_of_notMem hnotmem]
      have h2nat : 2 * colTn (t + 1) x = 3 * colTn t x + 1 := by
        change 2 * colT (colTn t x) = 3 * colTn t x + 1
        unfold colT; rw [if_neg hev]; omega
      have h2real : (2 : ℝ) * (colTn (t + 1) x : ℝ) = (3 * (colTn t x : ℝ)) * (1 + 1 / (3 * (colTn t x : ℝ))) := by
        have h3ne : (3 : ℝ) * (colTn t x : ℝ) ≠ 0 := by positivity
        have hcast : (2 : ℝ) * (colTn (t + 1) x : ℝ) = 3 * (colTn t x : ℝ) + 1 := by exact_mod_cast h2nat
        rw [hcast]
        field_simp [h3ne]
      have hpos_fac : (0 : ℝ) < 1 + 1 / (3 * (colTn t x : ℝ)) := by positivity
      have hlog_step : Real.log (colTn (t + 1) x : ℝ) + Real.log 2 =
          Real.log 3 + Real.log (colTn t x : ℝ) + Real.log (1 + 1 / (3 * (colTn t x : ℝ))) := by
        have hL : Real.log ((2 : ℝ) * (colTn (t + 1) x : ℝ)) = Real.log 2 + Real.log (colTn (t + 1) x : ℝ) :=
          Real.log_mul (by norm_num) hyt1_pos.ne'
        have hR : Real.log ((3 * (colTn t x : ℝ)) * (1 + 1 / (3 * (colTn t x : ℝ)))) =
            Real.log 3 + Real.log (colTn t x : ℝ) + Real.log (1 + 1 / (3 * (colTn t x : ℝ))) := by
          rw [Real.log_mul (by positivity) hpos_fac.ne', Real.log_mul (by norm_num) hyt_pos.ne']
        have hEq := congrArg Real.log h2real
        linarith
      rw [hOeq, Finset.sum_insert hnotmem, hWeq, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
      have hD : (((t : ℝ) + 1) - (Real.log 3 / Real.log 2) * ((colW t x : ℝ) + 1)) * Real.log 2 =
          ((t : ℝ) - (Real.log 3 / Real.log 2) * (colW t x : ℝ)) * Real.log 2 + Real.log 2 - Real.log 3 := by
        calc
          (((t : ℝ) + 1) - (Real.log 3 / Real.log 2) * ((colW t x : ℝ) + 1)) * Real.log 2
              = ((t : ℝ) - (Real.log 3 / Real.log 2) * (colW t x : ℝ)) * Real.log 2 + Real.log 2 -
                ((Real.log 3 / Real.log 2) * Real.log 2) := by ring
          _ = ((t : ℝ) - (Real.log 3 / Real.log 2) * (colW t x : ℝ)) * Real.log 2 + Real.log 2 - Real.log 3 := by
                rw [hmul_log2]
      linarith

theorem Conjectures.Collatz.PeakLog : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun t x => (t : ℝ) - a * (W t x : ℝ); ∀ x t : ℕ, x ≥ 1 → Real.log (Nat.cast (Tn t x) : ℝ) - Real.log (x : ℝ) + D t x * Real.log 2 = ∑ i ∈ O t x, Real.log (1 + 1 / (3 * (Nat.cast (Tn i x) : ℝ))))) := by
  dsimp only
  intro x t hx
  exact peak_log_aux x hx t
