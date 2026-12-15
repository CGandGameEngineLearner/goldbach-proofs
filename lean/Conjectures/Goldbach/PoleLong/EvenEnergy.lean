import Conjectures.Goldbach.PoleLong.EvenKernel

/-! A single sum of squares bounds all close pairs. Modes 0 and 1 are free. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset HeckeSparseMoments

def mode (n k : ℕ) := ∑ p ∈ central n, wave k (angle p)

def Test (n M : ℕ) : Prop :=
  ∑ k ∈ Icc 2 M, (mode n k / (central n).card)^2 ≤ 1

theorem mode_arithmetic (n k : ℕ) :
    mode n k = ∑ p ∈ central n, arithCos p (2*k) := by
  exact sum_congr rfl fun p hp => (arithCos_eq (mem_filter.mp hp).2 _).symm

theorem mode_bound (n k : ℕ) : (mode n k)^2 ≤ ((central n).card:ℝ)^2 := by
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self ((central n).card:ℝ))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s:=central n)
    (fun p _ => show |wave k (angle p)| ≤ 1 from Real.abs_cos_le_one _))

theorem modes {n M : ℕ} (ht : Test n M) :
    ∑ k ∈ range M, (mode n k)^2 ≤ 3*((central n).card:ℝ)^2 := by
  by_cases h : (central n).card = 0
  · simp [mode, card_eq_zero.mp h]
  have hp : 0 < ((central n).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold Test at ht
  simp only [div_pow, ← sum_div, div_le_iff₀ (pow_pos hp 2), one_mul] at ht
  rw [← sum_filter_add_sum_filter_not (range M) (fun k => 2 ≤ k)]
  have hs : (range M).filter (fun k => 2 ≤ k) ⊆ Icc 2 M := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨h₂,(mem_range.mp h₁).le⟩
  have hl : (range M).filter (fun k => ¬ 2 ≤ k) ⊆ range 2 := by
    intro k hk
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hk).2)
  refine (add_le_add ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ht)
    ((sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => sq_nonneg _)).trans
      (sum_le_sum (fun k _ => mode_bound n k)))).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith

theorem row {M i : ℕ} (hi : i ∈ range M) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ j ∈ range M, f (gap i j) ≤ 2 * ∑ k ∈ range M, f k := by
  have hm : ∀ j ∈ range M, gap i j ∈ range M :=
    fun _ hj => mem_range.mpr (gap_lt hi hj)
  rw [← sum_fiberwise_of_maps_to hm (fun j => f (gap i j)), mul_sum]
  refine sum_le_sum fun k _ => ?_
  let T := (range M).filter fun j => gap i j = k
  have hs : T ⊆ {i+k, i-k} := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [mem_insert, mem_singleton]
    unfold gap at h
    omega
  have hc : T.card ≤ 2 := (card_le_card hs).trans
    ((card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ _j ∈ T, f k := sum_congr rfl fun j hj => congrArg f (mem_filter.mp hj).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf _)

theorem pair_sum (n M : ℕ) :
    ∑ p ∈ central n, ∑ q ∈ central n, pair M (angle p) (angle q) =
    ∑ i ∈ range M, ∑ j ∈ range M, (mode n (gap i j))^2 := by
  have swap (f : ℕ → ℕ → ℝ) : (∑ p ∈ central n, ∑ i ∈ range M, f p i) =
      ∑ i ∈ range M, ∑ p ∈ central n, f p i := sum_comm
  simp only [pair, mode, pow_two, sum_mul_sum]
  simp_rw [swap]

theorem close_bound {n M : ℕ} (hn : 4032 ≤ n) (hM : 256*(M:ℝ)^2 ≤ cutoff n)
    (hpos : 0 < M) (ht : Test n M) :
    (M:ℝ) * closePairs n ≤ 16 * ((central n).card:ℝ)^2 := by
  have h : 3*(M:ℝ)^2/8 * closePairs n ≤
      ∑ p ∈ central n, ∑ q ∈ central n, pair M (angle p) (angle q) := by
    rw [closePairs, mul_sum]
    refine sum_le_sum fun p hp => ?_
    let A := (central n).filter fun q => |value q - value p| < 8 / cutoff n
    calc
      _ = ∑ _q ∈ A, 3*(M:ℝ)^2/8 := by simp [A, mul_comm]
      _ ≤ ∑ q ∈ A, pair M (angle p) (angle q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq',hd⟩ := mem_filter.mp hq
        exact pair_close hn hM hp hq' hd
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pair_nonneg _ _ _)
  rw [pair_sum] at h
  have hb := h.trans (sum_le_sum fun i hi =>
    (row hi (fun k => (mode n k)^2) (fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (modes ht) (by norm_num)))
  rw [sum_const, card_range, nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  linarith only [hb]

end HeckeShadow.EvenKernel
