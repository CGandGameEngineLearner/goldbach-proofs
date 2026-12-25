import Mathlib

namespace InlinePeakLog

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

theorem peak_log : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun t x => (t : ℝ) - a * (W t x : ℝ); ∀ x t : ℕ, x ≥ 1 → Real.log (Nat.cast (Tn t x) : ℝ) - Real.log (x : ℝ) + D t x * Real.log 2 = ∑ i ∈ O t x, Real.log (1 + 1 / (3 * (Nat.cast (Tn i x) : ℝ))))) := by
  dsimp only
  intro x t hx
  exact peak_log_aux x hx t

end InlinePeakLog

namespace InlinePeakHarmonic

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


private lemma peak_harmonic_aux (x A : ℕ) (hx : x ≥ 1) (hA : A > 0) (hret : colTn A x = x) :
    let a : ℝ := Real.log 3 / Real.log 2
    let D : ℝ := (A : ℝ) - a * (colW A x : ℝ)
    let R : ℝ := ∑ i ∈ colO A x, 1 / (colTn i x : ℝ)
    0 < D ∧ R / 4 ≤ D * Real.log 2 ∧ D * Real.log 2 ≤ R / 3 := by
  intro a D R
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogeq : D * Real.log 2 = ∑ i ∈ colO A x, Real.log (1 + 1 / (3 * (colTn i x : ℝ))) := by
    have h := peak_log_aux x hx A
    rw [hret] at h
    dsimp [D, a]
    linarith
  have hup : D * Real.log 2 ≤ R / 3 := by
    rw [hlogeq]
    have hdiv : R / 3 = ∑ i ∈ colO A x, (1 / (colTn i x : ℝ)) / 3 := by
      dsimp [R]; simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
    rw [hdiv]
    apply Finset.sum_le_sum
    intro i _
    have hy1 : (1 : ℝ) ≤ (colTn i x : ℝ) := by exact_mod_cast colTn_pos hx i
    have hypos : (0 : ℝ) < (colTn i x : ℝ) := by linarith
    have hpos : 0 < 1 + 1 / (3 * (colTn i x : ℝ)) := by positivity
    have h1 : Real.log (1 + 1 / (3 * (colTn i x : ℝ))) ≤ (1 + 1 / (3 * (colTn i x : ℝ))) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have h2 : (1 + 1 / (3 * (colTn i x : ℝ))) - 1 = (1 / (colTn i x : ℝ)) / 3 := by
      field_simp; ring
    linarith
  have hlo : R / 4 ≤ D * Real.log 2 := by
    rw [hlogeq]
    have hdiv : R / 4 = ∑ i ∈ colO A x, (1 / (colTn i x : ℝ)) / 4 := by
      dsimp [R]; simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
    rw [hdiv]
    apply Finset.sum_le_sum
    intro i _
    have hy1 : (1 : ℝ) ≤ (colTn i x : ℝ) := by exact_mod_cast colTn_pos hx i
    have hypos : (0 : ℝ) < (colTn i x : ℝ) := by linarith
    have hu_pos : 0 < 1 + 1 / (3 * (colTn i x : ℝ)) := by positivity
    have hinv_pos : 0 < (1 + 1 / (3 * (colTn i x : ℝ)))⁻¹ := inv_pos.mpr hu_pos
    have hlog_inv : Real.log ((1 + 1 / (3 * (colTn i x : ℝ)))⁻¹) ≤ (1 + 1 / (3 * (colTn i x : ℝ)))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hfrac : 1 - (1 + 1 / (3 * (colTn i x : ℝ)))⁻¹ = 1 / (3 * (colTn i x : ℝ) + 1) := by
      field_simp; ring
    have h4le : (1 / (colTn i x : ℝ)) / 4 ≤ 1 / (3 * (colTn i x : ℝ) + 1) := by
      have h34 : 3 * (colTn i x : ℝ) + 1 ≤ 4 * (colTn i x : ℝ) := by linarith
      have h4eq : (1 / (colTn i x : ℝ)) / 4 = 1 / (4 * (colTn i x : ℝ)) := by field_simp
      rw [h4eq]
      exact one_div_le_one_div_of_le (by linarith) h34
    linarith
  have hDpos : 0 < D := by
    by_cases hemp : colO A x = ∅
    · have hW0 : colW A x = 0 := by unfold colW; rw [hemp]; rfl
      have hD_eq : D = (A : ℝ) := by dsimp [D]; rw [hW0]; simp
      rw [hD_eq]
      exact_mod_cast hA
    · have hne : (colO A x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨i0, hi0⟩ := hne
      have hRpos : 0 < R := by
        have hterm : 0 < 1 / (colTn i0 x : ℝ) := by
          have : (1 : ℝ) ≤ (colTn i0 x : ℝ) := by exact_mod_cast colTn_pos hx i0
          positivity
        have hle : 1 / (colTn i0 x : ℝ) ≤ R := by
          dsimp [R]
          exact Finset.single_le_sum (f := fun j => 1 / (colTn j x : ℝ)) (fun j _ => by
            have : (1 : ℝ) ≤ (colTn j x : ℝ) := by exact_mod_cast colTn_pos hx j
            positivity) hi0
        linarith
      have hDlog_pos : 0 < D * Real.log 2 := by linarith
      exact pos_of_mul_pos_left hDlog_pos (le_of_lt hlog2)
  exact ⟨hDpos, hlo, hup⟩

theorem peak_harmonic : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun t x => (t : ℝ) - a * (W t x : ℝ); ∀ x A : ℕ, x ≥ 1 → A > 0 → Tn A x = x → let R := ∑ i ∈ O A x, 1 / (Nat.cast (Tn i x) : ℝ); 0 < D A x ∧ R / 4 ≤ D A x * Real.log 2 ∧ D A x * Real.log 2 ≤ R / 3)) := by
  classical
  dsimp only
  intro x A hx hA hret
  exact peak_harmonic_aux x A hx hA hret

end InlinePeakHarmonic

namespace InlinePeakPoints

open Finset

namespace Itinerary

/-- A length-n residue word in an affine process with unit slopes
determines the initial state modulo the nth power of the base.
The transition rules may change with time. -/
theorem recover {d : ℕ} (U : ℕ → ℕ → ℕ) (a b : ℕ → ℕ → ℕ)
    (unit : ∀ i r, d.Coprime (a i r))
    (step : ∀ i x, d * U (i+1) x =
      a i (U i x % d) * U i x + b i (U i x % d))
    {n x y : ℕ} (word : ∀ i < n, U i x % d = U i y % d) :
    U 0 x ≡ U 0 y [MOD d^n] := by
  suffices aux : ∀ k i : ℕ, i+k ≤ n → U i x ≡ U i y [MOD d^k] from
    aux n 0 (by omega)
  intro k
  induction k with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro i hi
    have h := (ih (i+1) (by omega)).mul_left' d
    rw [step,step,word i (by omega),← pow_succ'] at h
    exact Nat.ModEq.cancel_left_of_coprime ((unit _ _).pow_left _)
      (Nat.ModEq.add_right_cancel' _ h)

def code (U : ℕ → ℕ → ℕ) (n x : ℕ) := (range n).filter (fun i => U i x % 2 = 1)

theorem binary (U : ℕ → ℕ → ℕ) (start : ∀ x, U 0 x = x)
    (step : ∀ i x, U (i+1) x =
      if U i x % 2 = 0 then U i x / 2 else (3*U i x+1) / 2)
    (n : ℕ) {x y : ℕ} (eq : code U n x = code U n y) :
    x ≡ y [MOD 2^n] := by
  have moves (i z : ℕ) :
      2 * U (i+1) z = (if U i z % 2 = 0 then 1 else 3) * U i z + U i z % 2 := by
    rw [step]
    split <;> omega
  have word (i) (hi : i < n) : U i x % 2 = U i y % 2 := by
    have e : i ∈ code U n x ↔ i ∈ code U n y := by rw [eq]
    simp only [code,mem_filter,mem_range,hi,true_and] at e
    omega
  have h := recover U (fun _ r => if r = 0 then 1 else 3) (fun _ r => r)
    (by intro i r; split <;> decide) moves word
  rwa [start,start] at h

end Itinerary

open Real

/-- Bernoulli generating function bound for any injective binary encoding. -/
private lemma binaryMoment {s : Finset ℕ} (t : ℕ) (f : ℕ → Finset ℕ)
    (inside : ∀ x ∈ s, f x ⊆ range t) (inj : Set.InjOn f s)
    (b : ℝ) (hb : 0 ≤ b) : (∑ x ∈ s, b^(f x).card) ≤ (1+b)^t := by
  calc
    _ = ∑ v ∈ s.image f, b^v.card :=
      (sum_image (f := fun v => b^v.card) inj).symm
    _ ≤ ∑ v ∈ (range t).powerset, b^v.card := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hb _)
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_powerset.mpr (inside x hx)
    _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ => b) (range t)).symm

private lemma radicalRate :
    1 < (1 + √3) / √2 ∧ ((1 + √3) / √2)^20 < (2:ℝ)^19 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hc : √3 ≤ 17321 / 10000 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),a]
    norm_num
  constructor
  · rw [one_lt_div (by positivity)]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by nlinarith [sqrt_nonneg 3])
  · have e : ((1+√3)/√2)^2 = 2+√3 := by
      rw [div_pow,b]
      nlinarith
    rw [show 20 = 2*10 from rfl, pow_mul, e]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (add_le_add_right hc 2) 10)
    norm_num

private lemma comparePowers (t w : ℕ) (h : 2^t < 4 * 3^w) : (√2)^t ≤ 2 * (√3)^w := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
    pow_right_comm (√3),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num
  exact_mod_cast h.le

private lemma tailBound : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ t : ℕ, (((Finset.Icc (1 : ℕ) (2 ^ t)).filter (fun x : ℕ => (2 : ℕ) ^ t < 4 * 3 ^ (W t x))).card : ℝ) ≤ 4 * r ^ t)) := by
  intro T U O W
  refine ⟨(1 + √3) / √2,radicalRate.1,radicalRate.2,?_⟩
  intro t
  let S := (Icc 1 (2^t)).filter (fun x : ℕ => 2^t < 4*3^(W t x))
  have inj : Set.InjOn (O t) S := by
    intro x hx y hy he
    have h := Itinerary.binary U (fun _ => rfl) (fun _ _ => rfl) t (x := x) (y := y) he
    have a := mem_Icc.mp (mem_filter.mp hx).1
    have b := mem_Icc.mp (mem_filter.mp hy).1
    apply h.eq_of_abs_lt
    rw [abs_lt]
    constructor <;> omega
  have moment := binaryMoment t (O t) (fun _ _ => filter_subset _ _) inj (√3) (by positivity)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  change S.card * (√2)^t ≤ _
  calc
    _ = ∑ _x ∈ S, (√2)^t := by simp
    _ ≤ ∑ x ∈ S, 2 * (√3)^(O t x).card :=
      sum_le_sum fun x hx => comparePowers _ _ (mem_filter.mp hx).2
    _ = 2 * ∑ x ∈ S, (√3)^(O t x).card := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul (by norm_num) moment (by positivity) (by positivity)

open Finset

/-- Two-sided growth with rounded odd steps.  The correction in the
upper estimate is at most half the multiplicative growth minus one half. -/
private lemma trajectoryBounds (T : ℕ → ℕ) (U : ℕ → ℕ → ℕ)
    (branch : ∀ x, T x = if x % 2 = 0 then x/2 else (3*x+1)/2)
    (start : ∀ x, U 0 x = x) (step : ∀ j x, U (j+1) x = T (U j x))
    (n x : ℕ) :
    let k := ((range n).filter fun i => U i x % 2 = 1).card
    3^k * x ≤ 2^n * U n x ∧ 2^n * (2*U n x + 1) ≤ 3^k * (2*x + 2^n) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    let s := (range n).filter fun i => U i x % 2 = 1
    let m := 3^s.card
    have hm : 1 ≤ m := by unfold m; exact Nat.one_le_pow _ _ (by decide)
    have hd := Nat.mul_le_mul_left (2^n) hm
    have a : m*x ≤ 2^n*U n x := ih.1
    have b : 2^n*(2*U n x+1) ≤ m*(2*x+2^n) := ih.2
    have mem : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp h).1)
    by_cases h : U n x % 2 = 1
    · have e : 2 * T (U n x) = 3*U n x+1 := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card+1 := by
        rw [range_add_one,filter_insert,ite_eq_left h,card_insert_of_notMem mem]
      dsimp only
      rw [f,pow_succ,pow_succ,step]
      change m*3*x ≤ _ ∧ _ ≤ m*3*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e,Nat.zero_le (2^n)]
    · have e : 2 * T (U n x) = U n x := by rw [branch]; split <;> omega
      have f : ((range (n+1)).filter fun i => U i x % 2 = 1).card = s.card := by
        rw [range_add_one,filter_insert,ite_eq_right h]
      dsimp only
      rw [f,pow_succ,step]
      change m*x ≤ _ ∧ _ ≤ m*_
      constructor <;> nlinarith only [a,b,hd,congrArg (2^n * ·) e]

theorem peak_points : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let per : ℕ → Prop := fun x => ∃ k : ℕ, k > 0 ∧ Tn k x = x; ∃ r c : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < c ∧ ∀ t : ℕ, ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ per x) → (s.card : ℝ) ≤ c * r ^ t)) := by
  intro T U per
  obtain ⟨r, hr, rate, tail⟩ := tailBound
  let c := 4*r/(r-1)
  have rp : 0 < r := by linarith
  have cp : 0 < c := div_pos (by positivity) (by linarith)
  have eq : c*(r-1) = 4*r := div_mul_cancel₀ _ (by linarith)
  have it (k x) : U k x = T^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change T (U k x) = _
      rw [ih, Function.iterate_succ_apply']
  have perm (k) : Set.BijOn (U k) {x | per x} {x | per x} := by
    have e : {x | per x} = Function.periodicPts T := by
      ext x
      simp only [Set.mem_ofPred_eq,per,it,Function.mem_periodicPts,Function.IsPeriodicPt,
        Function.IsFixedPt]
    rw [e,show U k = T^[k] from funext (it k)]
    exact (Function.bijOn_periodicPts T).iterate k
  have pos (k x) (hp : 0 < x) : 0 < U k x := by
    induction k with
    | zero => exact hp
    | succ k ih =>
      change 0 < (if U k x % 2 = 0 then U k x / 2 else (3*U k x + 1)/2)
      split <;> omega
  refine ⟨r,c,hr,rate,cp,?_⟩
  intro t
  induction t with
  | zero =>
    intro s hs
    have one : s.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have a := hs x hx
      have b := hs y hy
      simp only [pow_zero] at a b
      omega
    rw [pow_zero,mul_one]
    apply le_trans (b := (1:ℝ)) (by exact_mod_cast one)
    exact (le_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  | succ n ih =>
    intro s hs
    let t := n+1
    let W x := ((range t).filter fun i => U i x % 2 = 1).card
    let bad x := 2^t < 4*3^(W x)
    let good := s.filter fun x => ¬ bad x
    have a : ((s.filter bad).card : ℝ) ≤ 4*r^t := by
      apply le_trans _ (tail t)
      norm_cast
      apply card_le_card
      intro x hx
      obtain ⟨h,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs x h).1,(hs x h).2.1⟩,hb⟩
    have b : (good.card : ℝ) ≤ c*r^n := by
      have hp : (good : Set ℕ) ⊆ {x | per x} := fun x h => (hs x (mem_filter.mp h).1).2.2
      rw [← card_image_iff.mpr ((perm t).injOn.mono hp)]
      apply ih
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hx',lo⟩ := mem_filter.mp hx
      obtain ⟨p,u,q⟩ := hs x hx'
      refine ⟨pos t x p,?_,(perm t).mapsTo q⟩
      have tr : 2^t*(2*U t x+1) ≤ 3^(W x)*(2*x+2^t) :=
        (trajectoryBounds T U (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) t x).2
      have ub : 4 * 3^(W x) ≤ 2^t := Nat.le_of_not_gt lo
      have e : 2^t*(2*U t x+1) ≤ 2^t*2^t := calc
        _ ≤ _ := tr
        _ ≤ 3^(W x)*(4*2^t) := Nat.mul_le_mul_left _ (by change x ≤ 2^t at u; omega)
        _ = 4*3^(W x)*2^t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ub
      have v := Nat.le_of_mul_le_mul_left e (by positivity)
      rw [show 2^t = 2^n * 2 from pow_succ 2 n] at v
      omega
    rw [← card_filter_add_card_filter_not (s := s) bad, Nat.cast_add]
    apply le_trans (add_le_add a b)
    unfold t
    rw [pow_succ]
    nlinarith only [congrArg (· * r^n) eq]

end InlinePeakPoints

namespace InlineRidgeMoment

private def T0 (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def X0 : ℕ → ℕ → ℕ := fun t x =>
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => T0 y) t

private def O0 : ℕ → ℕ → Finset ℕ := fun t x =>
  (Finset.range t).filter (fun i => X0 i x % 2 = 1)

private def W0 : ℕ → ℕ → ℕ := fun t x => (O0 t x).card

private def C0 : ℕ → ℕ → Prop := fun x A =>
  0 < x ∧ 0 < A ∧ X0 A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X0 j x ≠ x

private noncomputable def a0 : ℝ := Real.log 3 / Real.log 2

private noncomputable def D0 : ℕ → ℕ → ℝ := fun A x =>
  (A : ℝ) - a0 * (W0 A x : ℝ)

private def Btm0 : ℕ → ℕ → Prop := fun x A =>
  C0 x A ∧ ∀ i < A, x ≤ X0 i x

private def Cy0 : ℕ × ℕ → Prop := fun z => Btm0 z.1 z.2

private def K0 : ℕ × ℕ → ℕ := fun z => W0 z.2 z.1

private noncomputable def d0 : ℕ × ℕ → ℝ := fun z => D0 z.2 z.1

private def g0 : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K0 z)

private lemma T0_pos {y : ℕ} (hy : 0 < y) : 0 < T0 y := by
  unfold T0
  split_ifs with h
  · have h2 : 2 ≤ y := by omega
    exact Nat.div_pos (by omega) (by norm_num)
  · have h4 : 4 ≤ 3 * y + 1 := by omega
    exact Nat.div_pos (by omega) (by norm_num)

private lemma X0_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < X0 t x := by
  induction t with
  | zero => simpa [X0] using hx
  | succ t ih =>
    change 0 < T0 (X0 t x)
    exact T0_pos ih

private lemma X0_zero (x : ℕ) : X0 0 x = x := rfl

private lemma X0_succ (t x : ℕ) : X0 (t + 1) x = T0 (X0 t x) := rfl

private lemma X0_add (m n x : ℕ) : X0 (m + n) x = X0 n (X0 m x) := by
  induction n with
  | zero => simp [X0]
  | succ n ih =>
    have h : m + (n + 1) = (m + n) + 1 := by omega
    rw [h, X0_succ, ih]
    change T0 (X0 n (X0 m x)) = X0 (n + 1) (X0 m x)
    rw [X0_succ]

private lemma X0_mul_period {x A : ℕ} (h : X0 A x = x) (q : ℕ) :
    X0 (q * A) x = x := by
  induction q with
  | zero => simp [X0]
  | succ q ih =>
    have hq : (q + 1) * A = q * A + A := by ring
    rw [hq, X0_add, ih, h]

private lemma X0_shift {x A : ℕ} (h : X0 A x = x) (n : ℕ) :
    X0 (n + A) x = X0 n x := by
  induction n with
  | zero => simpa [X0] using h
  | succ n ih =>
    have hn : n + 1 + A = (n + A) + 1 := by omega
    rw [hn, X0_succ, ih, ← X0_succ]

private lemma X0_mod_period {x A : ℕ} (h : X0 A x = x) (n : ℕ) :
    X0 n x = X0 (n % A) x := by
  have hmain : ∀ q r : ℕ, X0 (q * A + r) x = X0 r x := by
    intro q r
    induction q with
    | zero => simp [X0]
    | succ q ih =>
      have hq : (q + 1) * A + r = (q * A + r) + A := by ring
      rw [hq, X0_shift h, ih]
  have hcomm : n / A * A + n % A = n := by
    have := Nat.div_add_mod n A
    have hc : n / A * A = A * (n / A) := by ring
    omega
  calc X0 n x = X0 (n / A * A + n % A) x := by rw [hcomm]
    _ = X0 (n % A) x := hmain (n / A) (n % A)

private lemma btm_ge {x A : ℕ} (h : Btm0 x A) (n : ℕ) : x ≤ X0 n x := by
  rw [X0_mod_period h.1.2.2.1 n]
  by_cases hn : n % A = 0
  · rw [hn]
    simp [X0]
  · exact h.2 (n % A) (Nat.mod_lt n h.1.2.1)

private lemma cycle_state_inj {x A : ℕ} (h : Btm0 x A) :
    Set.InjOn (fun i => X0 i x) (↑(Finset.range A) : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  change X0 i x = X0 j x at heq
  have hmin := h.1.2.2.2
  have hret := h.1.2.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : X0 (i + (A - j)) x = x := by
      have h1 : X0 (i + (A - j)) x = X0 (A - j) (X0 i x) := X0_add i (A - j) x
      have h2 : X0 (j + (A - j)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hj), hret]
      rw [h1, heq, ← X0_add]
      exact h2
    exact hmin (i + (A - j)) (by omega) (by omega) he
  · have he : X0 (j + (A - i)) x = x := by
      have h1 : X0 (j + (A - i)) x = X0 (A - i) (X0 j x) := X0_add j (A - i) x
      have h2 : X0 (i + (A - i)) x = x := by
        rw [Nat.add_sub_of_le (le_of_lt hi), hret]
      rw [h1, ← heq, ← X0_add]
      exact h2
    exact hmin (j + (A - i)) (by omega) (by omega) he

private lemma period_unique {x A A' : ℕ} (h : C0 x A) (h' : C0 x A') : A = A' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h'.2.2.2 A h.2.1 hlt h.2.2.1
  · exact h.2.2.2 A' h'.2.1 hgt h'.2.2.1

private lemma cycle_min_eq {x A x' A' : ℕ} (h : Btm0 x A) (h' : Btm0 x' A')
    {i j : ℕ} (hi : i < A) (hj : j < A') (heq : X0 i x = X0 j x') : x = x' := by
  have e1 : x' = X0 (i + (A' - j)) x := by
    have h'1 : X0 (A' - j) (X0 j x') = x' := by
      rw [← X0_add j (A' - j), Nat.add_sub_of_le (le_of_lt hj), h'.1.2.2.1]
    calc x' = X0 (A' - j) (X0 j x') := h'1.symm
      _ = X0 (A' - j) (X0 i x) := by rw [← heq]
      _ = X0 (i + (A' - j)) x := (X0_add i (A' - j) x).symm
  have e2 : x = X0 (j + (A - i)) x' := by
    have h1 : X0 (A - i) (X0 i x) = x := by
      rw [← X0_add i (A - i), Nat.add_sub_of_le (le_of_lt hi), h.1.2.2.1]
    calc x = X0 (A - i) (X0 i x) := h1.symm
      _ = X0 (A - i) (X0 j x') := by rw [heq]
      _ = X0 (j + (A - i)) x' := (X0_add j (A - i) x').symm
  have hle1 : x ≤ x' := by rw [e1]; exact btm_ge h (i + (A' - j))
  have hle2 : x' ≤ x := by rw [e2]; exact btm_ge h' (j + (A - i))
  omega

private lemma cycle_D_nonneg {x A : ℕ} (hC : C0 x A) : 0 ≤ D0 A x := by
  have hx1 : 1 ≤ x := hC.1
  have hA : 0 < A := hC.2.1
  have hXA : X0 A x = x := hC.2.2.1
  have hph := InlinePeakHarmonic.peak_harmonic
  dsimp only at hph
  have h := hph x A hx1 hA hXA
  exact le_of_lt h.1

private lemma cycle_log (x A : ℕ) (hC : C0 x A) :
    D0 A x * Real.log 2 = ∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := by
  have hx : 1 ≤ x := hC.1
  have hret : X0 A x = x := hC.2.2.1
  have hpl := InlinePeakLog.peak_log
  dsimp only at hpl
  have h0 := hpl x A hx
  have h : Real.log (X0 A x : ℝ) - Real.log (x : ℝ) + D0 A x * Real.log 2 =
      ∑ i ∈ O0 A x, Real.log (1 + 1 / (3 * (X0 i x : ℝ))) := h0
  rw [hret] at h
  have hzero : Real.log (x : ℝ) - Real.log (x : ℝ) = 0 := by ring
  rw [hzero, zero_add] at h
  exact h

private lemma rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpne : p ≠ 0) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow hpne]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsub := Real.rpow_add_le_add_rpow hfa hfs hp0 hp1
      have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      linarith

private lemma log_term_bound {y : ℕ} (hy : 0 < y) :
    Real.log (1 + 1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (y : ℝ) ^ (-(19/20) : ℝ) := by
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hpos : 0 < 1 + 1 / (3 * (y : ℝ)) := by positivity
  have hlog_le : Real.log (1 + 1 / (3 * (y : ℝ))) ≤ 1 / (3 * (y : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog_nn : 0 ≤ Real.log (1 + 1 / (3 * (y : ℝ))) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (3 * (y : ℝ)) by positivity])
  have hp0 : (0 : ℝ) ≤ 19/20 := by norm_num
  have h1 : Real.log (1 + 1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤
      (1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) :=
    Real.rpow_le_rpow hlog_nn hlog_le hp0
  have hle : 1 / (3 * (y : ℝ)) ≤ 1 / (y : ℝ) := by
    apply one_div_le_one_div_of_le hyR
    linarith
  have h2 : (1 / (3 * (y : ℝ))) ^ (19/20 : ℝ) ≤ (1 / (y : ℝ)) ^ (19/20 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle hp0
  have h3 : (1 / (y : ℝ)) ^ (19/20 : ℝ) = (y : ℝ) ^ (-(19/20) : ℝ) := by
    rw [one_div, Real.inv_rpow hyR.le, ← Real.rpow_neg hyR.le]
  linarith

private lemma cycle_moment_ineq {z : ℕ × ℕ} (hz : Cy0 z) :
    (d0 z) ^ (19/20 : ℝ) ≤ (Real.log 2) ^ (-(19/20 : ℝ)) *
      ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
  have hC : C0 z.1 z.2 := hz.1
  have hx : 0 < z.1 := hC.1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcyc := cycle_log z.1 z.2 hC
  let e : ℕ → ℝ := fun i => Real.log (1 + 1 / (3 * (X0 i z.1 : ℝ)))
  have he_nonneg : ∀ i ∈ O0 z.2 z.1, 0 ≤ e i := by
    intro i _
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (3 * (X0 i z.1 : ℝ)) := by positivity
    linarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ O0 z.2 z.1, e i := Finset.sum_nonneg he_nonneg
  have hd : d0 z = (∑ i ∈ O0 z.2 z.1, e i) / Real.log 2 := by
    have hdz : d0 z = D0 z.2 z.1 := rfl
    rw [hdz, eq_div_iff hlog2.ne']
    linarith
  have hp0 : (0 : ℝ) ≤ 19/20 := by norm_num
  have hp1 : (19/20 : ℝ) ≤ 1 := by norm_num
  have hpne : (19/20 : ℝ) ≠ 0 := by norm_num
  have hdr : (d0 z) ^ (19/20 : ℝ) =
      (∑ i ∈ O0 z.2 z.1, e i) ^ (19/20 : ℝ) * (Real.log 2) ^ (-(19/20) : ℝ) := by
    rw [hd, Real.div_rpow hsum_nonneg hlog2.le (19/20), div_eq_mul_inv,
      ← Real.rpow_neg hlog2.le (19/20)]
  rw [hdr]
  have hsub := rpow_sum_le (O0 z.2 z.1) e he_nonneg hp0 hp1 hpne
  have hstep : ∑ i ∈ O0 z.2 z.1, e i ^ (19/20 : ℝ) ≤
      ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) :=
    Finset.sum_le_sum (fun i hi => log_term_bound (X0_pos hx i))
  calc (∑ i ∈ O0 z.2 z.1, e i) ^ (19/20 : ℝ) * (Real.log 2) ^ (-(19/20) : ℝ)
      ≤ (∑ i ∈ O0 z.2 z.1, e i ^ (19/20 : ℝ)) * (Real.log 2) ^ (-(19/20) : ℝ) := by
        apply mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hlog2.le _)
    _ ≤ (∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)) * (Real.log 2) ^ (-(19/20) : ℝ) := by
        apply mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hlog2.le _)
    _ = (Real.log 2) ^ (-(19/20) : ℝ) *
          ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by ring

private lemma geom_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ) :
    ∑ t ∈ Finset.range L, q ^ t ≤ 1 / (1 - q) := by
  have h1 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t = 1 - q ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have h2 : (1 - q) * ∑ t ∈ Finset.range L, q ^ t ≤ 1 := by
    rw [h1]
    have : 0 ≤ q ^ L := pow_nonneg hq0 L
    linarith
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos]
  linarith [mul_comm (1 - q) (∑ t ∈ Finset.range L, q ^ t)]

private lemma sum_rpow_le_of_periodic :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : Finset ℕ,
      (∀ y ∈ Y, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X0 k y = y) →
      ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ C := by
  have hpp := InlinePeakPoints.peak_points
  dsimp only at hpp
  obtain ⟨r, c, hr1, hr20, hcpos, hcount⟩ := hpp
  have hcount' : ∀ t : ℕ, ∀ s : Finset ℕ,
      (∀ x ∈ s, 1 ≤ x ∧ x ≤ 2 ^ t ∧ ∃ k : ℕ, 0 < k ∧ X0 k x = x) →
      (s.card : ℝ) ≤ c * r ^ t := by
    intro t s hs
    apply hcount t s
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    exact ⟨h1, h2, h3⟩
  have hrpos : 0 < r := by linarith
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (19/20 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  let q : ℝ := r * (2 : ℝ) ^ (-(19/20 : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have h2pow : ((2 : ℝ) ^ (19/20 : ℝ)) ^ 20 = (2 : ℝ) ^ 19 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (19/20 : ℝ)) 20, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq1 : q < 1 := by
    have hpow : r ^ 20 < ((2 : ℝ) ^ (19/20 : ℝ)) ^ 20 := by
      rw [h2pow]
      exact hr20
    have hrlt : r < (2 : ℝ) ^ (19/20 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 20 h2p.le hpow
    have hqeq : q = r / (2 : ℝ) ^ (19/20 : ℝ) := by
      dsimp [q]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [hqeq, div_lt_one h2p]
    exact hrlt
  have hCpos : 0 < c * r / (1 - q) := by positivity
  refine ⟨c * r / (1 - q), hCpos, ?_⟩
  intro Y hY
  let B := Y.sup id
  let L := Nat.log2 B + 1
  let sh : ℕ → Finset ℕ := fun t => Y.filter (fun y => 2 ^ t ≤ y ∧ y < 2 ^ (t + 1))
  have hBL : B < 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
    rw [← Nat.log2_eq_log_two] at h
    simpa [L] using h
  have hYeq : Y = (Finset.range L).biUnion sh := by
    apply Finset.Subset.antisymm
    · intro y hy
      have hyB : y ≤ B := Finset.le_sup (f := id) hy
      have hypos : 0 < y := (hY y hy).1
      have hyL : y < 2 ^ L := lt_of_le_of_lt hyB hBL
      have hlow : 2 ^ (Nat.log2 y) ≤ y := Nat.log2_self_le (by omega)
      have hhigh : y < 2 ^ ((Nat.log2 y) + 1) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) y
        rwa [← Nat.log2_eq_log_two] at h
      have hltL : Nat.log2 y < L := by
        by_contra hge
        have hge' : L ≤ Nat.log2 y := by omega
        have h2 := (Nat.le_log2 (n := y) (k := L) (by omega)).mp hge'
        omega
      exact Finset.mem_biUnion.mpr ⟨Nat.log2 y, Finset.mem_range.mpr hltL,
        Finset.mem_filter.mpr ⟨hy, hlow, hhigh⟩⟩
    · intro y hy
      obtain ⟨t, _, hyt⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hyt).1
  have hdisj : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint sh := by
    intro t ht s hs hne
    show Disjoint (sh t) (sh s)
    rw [Finset.disjoint_left]
    intro y hyt hys
    simp only [Finset.mem_coe, Finset.mem_range] at ht hs
    simp only [sh, Finset.mem_filter] at hyt hys
    rcases lt_or_gt_of_ne hne with hts | hst
    · have h1 : 2 ^ (t + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h1 : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsum_eq : ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ)) =
      ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := by
    conv_lhs => rw [hYeq]
    exact Finset.sum_biUnion hdisj
  have hconv : ∀ t : ℕ, ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) = ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
    intro t
    have h1 : ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) = (2 : ℝ) ^ ((t : ℝ) * (-(19/20 : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num)]
    have h2 : ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t = (2 : ℝ) ^ ((-(19/20 : ℝ)) * (t : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(19/20 : ℝ))) t, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2]
    congr 1
    ring
  have hshell : ∀ t ∈ Finset.range L,
      ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ c * r * q ^ t := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp ht
    have hcard : ((sh t).card : ℝ) ≤ c * r ^ (t + 1) := by
      apply hcount' (t + 1) (sh t)
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
      obtain ⟨hy1, hper⟩ := hY y hyY
      refine ⟨by omega, ?_, hper⟩
      have : y < 2 ^ (t + 1) := (Finset.mem_filter.mp hy).2.2
      omega
    have hterm : ∀ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
      intro y hy
      have h2t : (2 : ℝ) ^ t ≤ (y : ℝ) := by
        have h : 2 ^ t ≤ y := (Finset.mem_filter.mp hy).2.1
        exact_mod_cast h
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hle : (y : ℝ) ^ (-(19/20 : ℝ)) ≤ ((2 : ℝ) ^ t) ^ (-(19/20 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos h2t (by norm_num)
      rwa [hconv t] at hle
    have hsum_term : ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) ≤
        ((sh t).card : ℝ) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
      have := Finset.sum_le_sum (fun y hy => hterm y hy)
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hmono : c * r ^ (t + 1) ≤ c * r ^ (t + 1) := le_refl _
    calc ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ))
        ≤ ((sh t).card : ℝ) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := hsum_term
      _ ≤ (c * r ^ (t + 1)) * ((2 : ℝ) ^ (-(19/20 : ℝ))) ^ t := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = c * r * q ^ t := by
          dsimp [q]
          rw [pow_succ, mul_pow]
          ring
  calc ∑ y ∈ Y, (y : ℝ) ^ (-(19/20 : ℝ))
      = ∑ t ∈ Finset.range L, ∑ y ∈ sh t, (y : ℝ) ^ (-(19/20 : ℝ)) := hsum_eq
    _ ≤ ∑ t ∈ Finset.range L, c * r * q ^ t := Finset.sum_le_sum hshell
    _ = c * r * ∑ t ∈ Finset.range L, q ^ t := by rw [Finset.mul_sum]
    _ ≤ c * r * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left (geom_range_le hq0 hq1 L) (by positivity)
    _ = c * r / (1 - q) := by ring

private lemma moment_bound :
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy0 z) →
      ∑ z ∈ S, (d0 z) ^ (19/20 : ℝ) ≤ V := by
  obtain ⟨Cm, hCmpos, hCm⟩ := sum_rpow_le_of_periodic
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Cm * (Real.log 2) ^ (-(19/20 : ℝ)), by positivity, ?_⟩
  intro S hS
  have hstep1 : ∑ z ∈ S, (d0 z) ^ (19/20 : ℝ) ≤
      ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) :=
    Finset.sum_le_sum (fun z hz => cycle_moment_ineq (hS z hz))
  have hstep2 : ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
        ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)
      = (Real.log 2) ^ (-(19/20) : ℝ) *
        ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
    rw [Finset.mul_sum]
  have hdouble : ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) ≤ Cm := by
    let I : Finset ((z : ℕ × ℕ) × ℕ) := S.sigma (fun z => O0 z.2 z.1)
    let phi : ((z : ℕ × ℕ) × ℕ) → ℕ := fun x => X0 x.2 x.1.1
    let psi : ℕ → ℝ := fun y => (y : ℝ) ^ (-(19/20 : ℝ))
    have hsum1 : ∑ x ∈ I, psi (phi x) =
        ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := by
      have := Finset.sum_sigma S (fun z : ℕ × ℕ => O0 z.2 z.1) (fun x => psi (phi x))
      simpa [I, psi, phi] using this
    have hinj : Set.InjOn phi ↑I := by
      intro x hx y hy heq
      obtain ⟨z, i⟩ := x
      obtain ⟨z', j⟩ := y
      simp only [Finset.mem_coe, I, Finset.mem_sigma] at hx hy
      obtain ⟨hzS, hiO⟩ := hx
      obtain ⟨hz'S, hjO⟩ := hy
      have hi : i < z.2 := Finset.mem_range.mp (Finset.mem_filter.mp hiO).1
      have hj : j < z'.2 := Finset.mem_range.mp (Finset.mem_filter.mp hjO).1
      have hBz : Btm0 z.1 z.2 := hS z hzS
      have hBz' : Btm0 z'.1 z'.2 := hS z' hz'S
      have heq' : X0 i z.1 = X0 j z'.1 := heq
      have hxeq : z.1 = z'.1 := cycle_min_eq hBz hBz' hi hj heq'
      have hAeq : z.2 = z'.2 := by
        rw [← hxeq] at hBz'
        exact period_unique hBz.1 hBz'.1
      have hzz : z = z' := by
        cases z; cases z'; simp_all
      subst hzz
      have hij : i = j := by
        apply cycle_state_inj hBz
        · simp [hi]
        · simp [hj]
        · exact heq'
      subst hij
      rfl
    have hYper : ∀ y ∈ I.image phi, 0 < y ∧ ∃ k : ℕ, 0 < k ∧ X0 k y = y := by
      intro y hy
      obtain ⟨x, hxI, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, i⟩ := x
      simp only [I, Finset.mem_sigma] at hxI
      obtain ⟨hzS, hiO⟩ := hxI
      have hBz : Btm0 z.1 z.2 := hS z hzS
      obtain ⟨hzCo, hminz⟩ := hBz
      have hx0 : 0 < z.1 := hzCo.1
      have hA0 : 0 < z.2 := hzCo.2.1
      have hret0 : X0 z.2 z.1 = z.1 := hzCo.2.2.1
      refine ⟨X0_pos hx0 i, ⟨z.2, hA0, ?_⟩⟩
      change X0 z.2 (X0 i z.1) = X0 i z.1
      have h1 : X0 z.2 (X0 i z.1) = X0 (i + z.2) z.1 := (X0_add i z.2 z.1).symm
      have h2 : X0 (i + z.2) z.1 = X0 (z.2 + i) z.1 := by rw [Nat.add_comm]
      have h3 : X0 (z.2 + i) z.1 = X0 i (X0 z.2 z.1) := X0_add z.2 i z.1
      rw [h1, h2, h3, hret0]
    calc ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ)
        = ∑ x ∈ I, psi (phi x) := hsum1.symm
      _ = ∑ y ∈ I.image phi, psi y := (Finset.sum_image hinj).symm
      _ ≤ Cm := hCm (I.image phi) hYper
  calc ∑ z ∈ S, (d0 z) ^ (19/20 : ℝ)
      ≤ ∑ z ∈ S, (Real.log 2) ^ (-(19/20 : ℝ)) *
          ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := hstep1
    _ = (Real.log 2) ^ (-(19/20 : ℝ)) *
          ∑ z ∈ S, ∑ i ∈ O0 z.2 z.1, ((X0 i z.1 : ℕ) : ℝ) ^ (-(19/20) : ℝ) := hstep2
    _ ≤ (Real.log 2) ^ (-(19/20 : ℝ)) * Cm :=
        mul_le_mul_of_nonneg_left hdouble (Real.rpow_nonneg hlog2.le _)
    _ = Cm * (Real.log 2) ^ (-(19/20 : ℝ)) := by ring

set_option maxHeartbeats 800000 in
theorem ridge_moment : (by
  classical
  exact (
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t;
    let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1);
    let W : ℕ → ℕ → ℕ := fun t x => (O t x).card;
    let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x;
    let a : ℝ := Real.log 3 / Real.log 2;
    let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ);
    let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x;
    let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2;
    let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1;
    let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1;
    let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z);
    ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) → (∑ z ∈ S, (d z) ^ (19 / 20 : ℝ)) ≤ V)) := by
  dsimp only
  change ∃ V : ℝ, 0 < V ∧ ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy0 z) →
    (∑ z ∈ S, (d0 z) ^ (19 / 20 : ℝ)) ≤ V
  exact moment_bound

end InlineRidgeMoment

namespace InlineRidgeWedge

open Finset

private lemma sectorBound {ι : Type} (S : Finset ι) (U V : ι → ℝ) (A B : ℝ)
    (ha : 0 < A) (hb : 0 < B)
    (h : ∀ x ∈ S, 0 < U x ∧ U x ≤ A ∧ 0 ≤ V x ∧ A*V x ≤ B*U x)
    (det : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      V x*U y+1 ≤ V y*U x ∨ V y*U x+1 ≤ V x*U y) :
    (S.card : ℝ) ≤ A*B+1 := by
  let f := fun x => A^2 * V x / U x
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : V x*U y+1 ≤ V y*U x) :
      ⌊f x⌋₊ < ⌊f y⌋₊ := by
    obtain ⟨px,qx,vx,_⟩ := h x hx
    obtain ⟨py,qy,_,_⟩ := h y hy
    have z : f x+1 ≤ f y := by
      dsimp [f]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg A),
        mul_le_mul qx qy py.le ha.le]
    have w := Nat.floor_le (show 0 ≤ f x from div_nonneg (mul_nonneg (sq_nonneg _) vx) px.le)
    exact_mod_cast (by linarith [Nat.lt_floor_add_one (f y)] : (⌊f x⌋₊ : ℝ) < ⌊f y⌋₊)
  have c : S.card ≤ (range (⌊A*B⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
    · intro x hx
      obtain ⟨px,_,_,b⟩ := h x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      apply (div_le_iff₀ px).mpr
      nlinarith only [mul_le_mul_of_nonneg_left b ha.le]
    · intro x hx y hy he
      by_contra ne
      rcases det x hx y hy ne with t|t
      · exact (sep x hx y hy t).ne he
      · exact (sep y hy x hx t).ne he.symm
  rw [card_range] at c
  have cc : (S.card : ℝ) ≤ ⌊A*B⌋₊ + (1:ℝ) := by exact_mod_cast c
  linarith [Nat.floor_le (mul_pos ha hb).le]

theorem ridge_wedge : (by
  classical
  exact (∀ α R t : ℝ, 0 < R → 0 < t → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ R ∧ 0 < (z.1 : ℝ) - α * (z.2 : ℝ) ∧ (z.1 : ℝ) - α * (z.2 : ℝ) ≤ t) → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1 * v.2 ≠ v.1 * u.2) → (S.card : ℝ) ≤ 2 + 2 * R * t)) := by
  intro α R t hr ht S h det
  let k := fun u : ℕ × ℕ => (u.2 : ℝ)
  let b := fun u : ℕ × ℕ => (u.1 : ℝ) - α * k u
  let P := fun u => R*b u ≤ t*k u
  have d (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne : u ≠ v) :
      b u*k v+1 ≤ b v*k u ∨ b v*k u+1 ≤ b u*k v := by
    dsimp [b,k]
    rcases lt_or_gt_of_ne (det u hu v hv ne) with f|f
    · left
      have l : (u.1:ℝ)*v.2+1 ≤ (v.1:ℝ)*u.2 := by exact_mod_cast f
      linarith
    · right
      have l : (v.1:ℝ)*u.2+1 ≤ (u.1:ℝ)*v.2 := by exact_mod_cast f
      linarith
  have a := sectorBound (S.filter P) k b R t hr ht (by
    intro u hu
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨x,y,z,_⟩ := h u hu
    exact ⟨by unfold k; positivity,y,z.le,p⟩)
    (fun u hu v hv => d u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
  have c := sectorBound (S.filter (fun u => ¬ P u)) b k t R ht hr (by
    intro u hu
    obtain ⟨hu,p⟩ := mem_filter.mp hu
    obtain ⟨_,_,z,w⟩ := h u hu
    exact ⟨z,w,by unfold k; positivity,(lt_of_not_ge p).le⟩) (by
      intro u hu v hv ne
      rw [mul_comm (k u),mul_comm (k v)]
      exact (d u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 ne).symm)
  rw [← card_filter_add_card_filter_not (s := S) P, Nat.cast_add]
  linarith

end InlineRidgeWedge

namespace RidgeDirectionsAux

open Finset

private def T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t
private def O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1)
private def W : ℕ → ℕ → ℕ := fun t x => (O t x).card
private def C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x
private noncomputable def a : ℝ := Real.log 3 / Real.log 2
private noncomputable def D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ)
private def Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x
private def Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2
private def K : ℕ × ℕ → ℕ := fun z => W z.2 z.1
private noncomputable def d : ℕ × ℕ → ℝ := fun z => D z.2 z.1
private def g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z)
private def den : ℕ × ℕ → ℕ := fun z => K z / g z
private def num : ℕ × ℕ → ℕ := fun z => z.2 / g z

private lemma X_zero (x : ℕ) : X 0 x = x := rfl

private lemma X_succ (t x : ℕ) : X (t + 1) x = T (X t x) := rfl

private lemma T_pos {y : ℕ} (hy : 0 < y) : 0 < T y := by
  unfold T
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

private lemma X_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < X t x := by
  induction t with
  | zero => simpa [X] using hx
  | succ t ih =>
      rw [X_succ]
      exact T_pos ih

private lemma X_succ_even {t x : ℕ} (h : X t x % 2 = 0) : X (t + 1) x = X t x / 2 := by
  rw [X_succ]
  unfold T
  rw [ite_eq_left h]

private lemma X_succ_odd {t x : ℕ} (h : X t x % 2 = 1) : X (t + 1) x = (3 * X t x + 1) / 2 := by
  rw [X_succ]
  unfold T
  rw [ite_eq_right (by omega)]

private lemma d_pos {z : ℕ × ℕ} (hz : Cy z) : 0 < d z := by
  have hC := hz.1
  have hx : 1 ≤ z.1 := hC.1
  have hA : 0 < z.2 := hC.2.1
  have hret : X z.2 z.1 = z.1 := hC.2.2.1
  have hph := InlinePeakHarmonic.peak_harmonic
  dsimp only at hph
  exact (hph z.1 z.2 hx hA hret).1

private lemma K_pos {z : ℕ × ℕ} (hz : Cy z) : 0 < K z := by
  by_contra h
  have hK0 : K z = 0 := by omega
  have hC := hz.1
  have hx : 0 < z.1 := hC.1
  have hA : 0 < z.2 := hC.2.1
  have hret : X z.2 z.1 = z.1 := hC.2.2.1
  have hO : O z.2 z.1 = ∅ := Finset.card_eq_zero.mp hK0
  have hnot : ¬ (z.1 % 2 = 1) := by
    intro h1
    have hmem : 0 ∈ O z.2 z.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hA, h1⟩
    rw [hO] at hmem
    exact Finset.notMem_empty 0 hmem
  have heven : z.1 % 2 = 0 := by omega
  have heven' : X 0 z.1 % 2 = 0 := by rw [X_zero]; exact heven
  have hX1 : X 1 z.1 = z.1 / 2 := by
    have h := X_succ_even (t := 0) (x := z.1) heven'
    simpa [X_zero] using h
  have hlt : z.1 / 2 < z.1 := Nat.div_lt_self hx (by norm_num)
  rcases eq_or_lt_of_le (show 1 ≤ z.2 from hA) with hAe | hAgt
  · rw [← hAe, hX1] at hret
    omega
  · have hb := hz.2 1 hAgt
    rw [hX1] at hb
    omega

private lemma g_pos {z : ℕ × ℕ} (hz : Cy z) : 0 < g z := by
  unfold g
  exact Nat.gcd_pos_of_pos_left _ hz.1.2.1

private lemma den_pos {z : ℕ × ℕ} (hz : Cy z) : 0 < den z := by
  unfold den
  exact Nat.div_pos (Nat.le_of_dvd (K_pos hz) (Nat.gcd_dvd_right _ _)) (g_pos hz)

private lemma d_eq (z : ℕ × ℕ) :
    d z = (g z : ℝ) * ((num z : ℝ) - a * (den z : ℝ)) := by
  have hA : g z * num z = z.2 := by
    unfold g num
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left z.2 (K z))
  have hK : g z * den z = K z := by
    unfold g den
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right z.2 (K z))
  have hd : d z = (z.2 : ℝ) - a * (K z : ℝ) := rfl
  rw [hd, ← hA, ← hK]
  push_cast
  ring

private lemma e_pos {z : ℕ × ℕ} (hz : Cy z) :
    0 < (num z : ℝ) - a * (den z : ℝ) := by
  have h := d_eq z
  have hd := d_pos hz
  have hg : (0 : ℝ) ≤ (g z : ℝ) := by
    have := g_pos hz
    exact_mod_cast this.le
  have hmul : 0 < (g z : ℝ) * ((num z : ℝ) - a * (den z : ℝ)) := by
    rw [← h]
    exact hd
  exact pos_of_mul_pos_right hmul hg

private lemma coprime_num_den {z : ℕ × ℕ} (hz : Cy z) : Nat.Coprime (num z) (den z) := by
  have hg : 0 < g z := g_pos hz
  have h := Nat.coprime_div_gcd_div_gcd (m := z.2) (n := K z) (by simpa [g] using hg)
  simpa [num, den, g] using h

private lemma reduced_eq {A1 K1 A2 K2 : ℕ} (h1 : Nat.Coprime A1 K1) (h2 : Nat.Coprime A2 K2)
    (hk1 : 0 < K1) (hk2 : 0 < K2) (h : A1 * K2 = A2 * K1) : A1 = A2 ∧ K1 = K2 := by
  have hdvd1 : K1 ∣ A1 * K2 := ⟨A2, by rw [h]; ring⟩
  have hK12 : K1 ∣ K2 := (h1.symm).dvd_of_dvd_mul_left hdvd1
  have hdvd2 : K2 ∣ A2 * K1 := ⟨A1, by rw [← h]; ring⟩
  have hK21 : K2 ∣ K1 := (h2.symm).dvd_of_dvd_mul_left hdvd2
  have hKeq : K1 = K2 := Nat.dvd_antisymm hK12 hK21
  have hAeq : A1 = A2 := by
    have h' : A1 * K1 = A2 * K1 := by rwa [← hKeq] at h
    exact Nat.eq_of_mul_eq_mul_right hk1 h'
  exact ⟨hAeq, hKeq⟩

private theorem main :
    ∃ V : ℝ, 0 < V ∧ ∀ R : ℕ, 0 < R → ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, Cy z) → (∀ z ∈ S, den z ≤ R) →
      ((S.image (fun z => (num z, den z))).card : ℝ) ≤ V * (R : ℝ) ^ (19 / 39 : ℝ) := by
  classical
  obtain ⟨V0, hV0pos, hV0⟩ := InlineRidgeMoment.ridge_moment
  refine ⟨V0 + 4, by linarith, ?_⟩
  intro R hR S hS hden
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set t : ℝ := (R : ℝ) ^ (-(20 / 39) : ℝ) with htdef
  have htpos : 0 < t := Real.rpow_pos_of_pos hRpos _
  have hRt : (R : ℝ) * t = (R : ℝ) ^ (19 / 39 : ℝ) := by
    rw [htdef]
    nth_rewrite 1 [← Real.rpow_one (R : ℝ)]
    rw [← Real.rpow_add hRpos]
    congr 1
    norm_num
  have htpow : t ^ (19 / 20 : ℝ) = (R : ℝ) ^ (-(19 / 39) : ℝ) := by
    rw [htdef, ← Real.rpow_mul hRpos.le]
    congr 1
    norm_num
  -- choose one representative per reduced pair
  set P : Finset (ℕ × ℕ) := S.image (fun z => (num z, den z)) with hPdef
  let rep : ℕ × ℕ → ℕ × ℕ := fun p =>
    if h : ∃ z ∈ S, (num z, den z) = p then h.choose else (0, 0)
  have hrep_mem : ∀ p ∈ P, rep p ∈ S := by
    intro p hp
    have hex : ∃ z ∈ S, (num z, den z) = p := Finset.mem_image.mp hp
    simp only [rep, dite_eq_left hex]
    exact hex.choose_spec.1
  have hrep_pair : ∀ p ∈ P, (num (rep p), den (rep p)) = p := by
    intro p hp
    have hex : ∃ z ∈ S, (num z, den z) = p := Finset.mem_image.mp hp
    simp only [rep, dite_eq_left hex]
    exact hex.choose_spec.2
  set T : Finset (ℕ × ℕ) := P.image rep with hTdef
  have hTcard : T.card = P.card := by
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 heq
    have h1 := hrep_pair p1 hp1
    have h2 := hrep_pair p2 hp2
    rw [← h1, ← h2, heq]
  have hTmem : ∀ z ∈ T, z ∈ S := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact hrep_mem p hp
  have hTcoord : ∀ z ∈ T, z = rep (num z, den z) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hpair := hrep_pair p hp
    rw [hpair]
  have hTinj : ∀ z1 ∈ T, ∀ z2 ∈ T,
      (num z1, den z1) = (num z2, den z2) → z1 = z2 := by
    intro z1 h1 z2 h2 heq
    rw [hTcoord z1 h1, hTcoord z2 h2, heq]
  have hTCy : ∀ z ∈ T, Cy z := fun z hz => hS z (hTmem z hz)
  have hTden : ∀ z ∈ T, den z ≤ R := fun z hz => hden z (hTmem z hz)
  set T1 : Finset (ℕ × ℕ) := T.filter (fun z => (num z : ℝ) - a * (den z : ℝ) ≤ t) with hT1
  set T2 : Finset (ℕ × ℕ) :=
    T.filter (fun z => ¬ ((num z : ℝ) - a * (den z : ℝ) ≤ t)) with hT2
  have hTsplit : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
  -- small directions via wedge
  set Q : Finset (ℕ × ℕ) := T1.image (fun z => (num z, den z)) with hQdef
  have hQcard : Q.card = T1.card := by
    apply Finset.card_image_of_injOn
    intro z1 hz1 z2 hz2 heq
    exact hTinj z1 (Finset.mem_filter.mp hz1).1 z2 (Finset.mem_filter.mp hz2).1 heq
  have hQbound : (Q.card : ℝ) ≤ 2 + 2 * (R : ℝ) * t := by
    have hwedge := InlineRidgeWedge.ridge_wedge a (R : ℝ) t hRpos htpos Q ?_ ?_
    · exact hwedge
    · intro p hp
      obtain ⟨z, hzT1, rfl⟩ := Finset.mem_image.mp hp
      have hzT : z ∈ T := (Finset.mem_filter.mp hzT1).1
      have hle : (num z : ℝ) - a * (den z : ℝ) ≤ t := (Finset.mem_filter.mp hzT1).2
      have hcy := hTCy z hzT
      refine ⟨?_, ?_, e_pos hcy, hle⟩
      · exact_mod_cast den_pos hcy
      · exact_mod_cast hTden z hzT
    · intro u hu v hv hne
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hv
      have hz1T : z1 ∈ T := (Finset.mem_filter.mp hz1).1
      have hz2T : z2 ∈ T := (Finset.mem_filter.mp hz2).1
      intro hprod
      have hpairs : (num z1, den z1) = (num z2, den z2) := by
        obtain ⟨ha, hk⟩ := reduced_eq (coprime_num_den (hTCy z1 hz1T))
          (coprime_num_den (hTCy z2 hz2T)) (den_pos (hTCy z1 hz1T))
          (den_pos (hTCy z2 hz2T)) hprod
        rw [ha, hk]
      exact hne (by rw [hTinj z1 hz1T z2 hz2T hpairs])
  -- large directions via moment bound
  have hT2bound : (T2.card : ℝ) ≤ V0 * (R : ℝ) ^ (19 / 39 : ℝ) := by
    have hstep : ∀ z ∈ T2, t ^ (19 / 20 : ℝ) < (d z) ^ (19 / 20 : ℝ) := by
      intro z hz
      have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
      have hgt : t < (num z : ℝ) - a * (den z : ℝ) := by
        exact not_le.mp (Finset.mem_filter.mp hz).2
      have hcy := hTCy z hzT
      have hg1 : (1 : ℝ) ≤ (g z : ℝ) := by
        have := g_pos hcy
        exact_mod_cast this
      have he0 : 0 ≤ (num z : ℝ) - a * (den z : ℝ) := (e_pos hcy).le
      have hge : (num z : ℝ) - a * (den z : ℝ) ≤
          (g z : ℝ) * ((num z : ℝ) - a * (den z : ℝ)) := by
        calc (num z : ℝ) - a * (den z : ℝ)
            = 1 * ((num z : ℝ) - a * (den z : ℝ)) := by ring
          _ ≤ (g z : ℝ) * ((num z : ℝ) - a * (den z : ℝ)) :=
              mul_le_mul_of_nonneg_right hg1 he0
      have hdz : t < d z := by
        rw [d_eq z]
        linarith
      exact Real.rpow_lt_rpow htpos.le hdz (by norm_num)
    have hsumle : ∑ z ∈ T2, t ^ (19 / 20 : ℝ) ≤ ∑ z ∈ T2, (d z) ^ (19 / 20 : ℝ) :=
      Finset.sum_le_sum (fun z hz => le_of_lt (hstep z hz))
    have hcard : (T2.card : ℝ) * t ^ (19 / 20 : ℝ) = ∑ z ∈ T2, t ^ (19 / 20 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hbigsum : ∑ z ∈ T2, (d z) ^ (19 / 20 : ℝ) ≤ ∑ z ∈ S, (d z) ^ (19 / 20 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        exact hTmem z (Finset.mem_filter.mp hz).1
      · intro z hz _
        exact Real.rpow_nonneg (le_of_lt (d_pos (hS z hz))) _
    have hmom : ∑ z ∈ S, (d z) ^ (19 / 20 : ℝ) ≤ V0 := hV0 S hS
    have hbig : (T2.card : ℝ) * t ^ (19 / 20 : ℝ) ≤ V0 := by
      rw [hcard]
      linarith
    have hmul1 : t ^ (19 / 20 : ℝ) * (R : ℝ) ^ (19 / 39 : ℝ) = 1 := by
      rw [htpow, ← Real.rpow_add hRpos]
      rw [show -(19 / 39 : ℝ) + 19 / 39 = 0 by norm_num, Real.rpow_zero]
    have h2 : (T2.card : ℝ) * t ^ (19 / 20 : ℝ) * (R : ℝ) ^ (19 / 39 : ℝ) ≤
        V0 * (R : ℝ) ^ (19 / 39 : ℝ) :=
      mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hRpos.le _)
    have h3 : (T2.card : ℝ) * t ^ (19 / 20 : ℝ) * (R : ℝ) ^ (19 / 39 : ℝ) =
        (T2.card : ℝ) := by
      rw [mul_assoc, hmul1, mul_one]
    rwa [h3] at h2
  -- assemble
  have hQ' : (Q.card : ℝ) ≤ 2 + 2 * (R : ℝ) ^ (19 / 39 : ℝ) := by
    nlinarith [hQbound, hRt]
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) ^ (19 / 39 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    exact Real.one_le_rpow h1 (by norm_num)
  have hPcard : (P.card : ℝ) = (Q.card : ℝ) + (T2.card : ℝ) := by
    have h1 : P.card = T.card := hTcard.symm
    have h2 : T.card = T1.card + T2.card := hTsplit.symm
    have h3 : Q.card = T1.card := hQcard
    rw [h1, h2, ← h3]
    push_cast
    ring
  rw [hPcard]
  nlinarith [hQ', hT2bound, hRge1]

end RidgeDirectionsAux

theorem Conjectures.Collatz.RidgeDirections : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let den : ℕ × ℕ → ℕ := fun z => K z / g z; let num : ℕ × ℕ → ℕ := fun z => z.2 / g z; ∃ V : ℝ, 0 < V ∧ ∀ R : ℕ, 0 < R → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) → (∀ z ∈ S, den z ≤ R) → (((S.image (fun z => (num z, den z))).card : ℝ)) ≤ V * (R : ℝ) ^ (19 / 39 : ℝ))) := by
  classical
  exact RidgeDirectionsAux.main
