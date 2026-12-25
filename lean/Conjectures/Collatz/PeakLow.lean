import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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

theorem Conjectures.Collatz.PeakLow : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun t x => (t : ℝ) - a * (W t x : ℝ); let L : ℕ → ℕ → Finset ℕ := fun A x => (O A x).filter (fun i => (Nat.cast (Tn i x) : ℝ) * D A x ≤ (W A x : ℝ)); ∀ x A : ℕ, x ≥ 1 → A > 0 → Tn A x = x → (3 * Real.log 2 - 1) * D A x ≤ ∑ i ∈ L A x, 1 / (Nat.cast (Tn i x) : ℝ))) := by
  classical
  dsimp only
  intro x A hx hA hret
  obtain ⟨hDpos, _, hup⟩ := peak_harmonic_aux x A hx hA hret
  set D : ℝ := (A : ℝ) - (Real.log 3 / Real.log 2) * (colW A x : ℝ)
  set R : ℝ := ∑ i ∈ colO A x, 1 / (colTn i x : ℝ)
  have hR_ge : 3 * Real.log 2 * D ≤ R := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hWpos_nat : 0 < colW A x := by
    by_contra h0
    have hW0 : colW A x = 0 := by omega
    have hemp : colO A x = ∅ := Finset.card_eq_zero.mp hW0
    have hR0 : R = 0 := by dsimp [R]; rw [hemp]; simp
    have hDlog_pos : 0 < 3 * Real.log 2 * D := by positivity
    linarith
  have hWpos : (0 : ℝ) < (colW A x : ℝ) := by exact_mod_cast hWpos_nat
  let Lset : Finset ℕ := (colO A x).filter (fun i => (colTn i x : ℝ) * D ≤ (colW A x : ℝ))
  let Hset : Finset ℕ := (colO A x).filter (fun i => ¬ ((colTn i x : ℝ) * D ≤ (colW A x : ℝ)))
  have hR_split : R = (∑ i ∈ Lset, 1 / (colTn i x : ℝ)) + (∑ i ∈ Hset, 1 / (colTn i x : ℝ)) := by
    have hunion : Lset ∪ Hset = colO A x := by
      ext i; simp only [Lset, Hset, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Lset Hset := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    dsimp [R]
    rw [← hunion, Finset.sum_union hdisj]
  have hH_le : (∑ i ∈ Hset, 1 / (colTn i x : ℝ)) ≤ D := by
    have h1 : (∑ i ∈ Hset, 1 / (colTn i x : ℝ)) ≤ ∑ _i ∈ Hset, (D / (colW A x : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hgt : (colW A x : ℝ) < (colTn i x : ℝ) * D := lt_of_not_ge (Finset.mem_filter.mp hi).2
      have hy1 : (1 : ℝ) ≤ (colTn i x : ℝ) := by exact_mod_cast colTn_pos hx i
      have hypos : (0 : ℝ) < (colTn i x : ℝ) := by linarith
      rw [div_le_div_iff₀ hypos hWpos]
      linarith
    have h2 : (∑ _i ∈ Hset, (D / (colW A x : ℝ))) = (Hset.card : ℝ) * (D / (colW A x : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (Hset.card : ℝ) ≤ (colW A x : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : (Hset.card : ℝ) * (D / (colW A x : ℝ)) ≤ (colW A x : ℝ) * (D / (colW A x : ℝ)) := by
      apply mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have h4 : (colW A x : ℝ) * (D / (colW A x : ℝ)) = D := mul_div_cancel₀ D (ne_of_gt hWpos)
    linarith
  change (3 * Real.log 2 - 1) * D ≤ ∑ i ∈ Lset, 1 / (colTn i x : ℝ)
  linarith
