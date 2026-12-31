import Conjectures.TriangleLogSaving.Gr07.Board

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GL05 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

open Crown

theorem keyCap (v : V) : (keys v).card ≤ 120 := by
  have a : (arms v).card ≤ 10 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp
  have b : (insert 0 (rest v)).card ≤ 15 := by
    have h : (ports v).card ≤ 4 := by
      unfold ports
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add a h)))
  have e : (extra v.k).card ≤ 8 := by
    unfold extra
    iterate 4 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 15)
    (fun _ _ => card_image_le.trans b)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ e).trans (by decide)

def rate (N : ℕ) := log N ^ 7 * √(log N) ^ 7

theorem rate_eq (N : ℕ) : rate N = log N ^ ((21:ℝ)/2) := by
  have h := log_natCast_nonneg N
  rw [rate,sqrt_eq_rpow,← Real.rpow_mul_natCast h,← Real.rpow_natCast (log N) 7, ← Real.rpow_add_of_nonneg h (by norm_num) (by positivity)]
  norm_num

private theorem bill {x : ℕ} {y k : ℝ} (hy : 0 < y) (h₁ : 8000000000*y^64 ≤ k) (h₂ : k ≤ x*y^64) : 200000 ≤ x := by
  have h := (mul_le_mul_of_nonneg_right (by norm_num : (200000:ℝ) ≤ 8000000000) (pow_nonneg hy.le 64)).trans (h₁.trans h₂)
  have hq : (200000:ℝ) ≤ x := le_of_mul_le_mul_right h (by positivity)
  exact_mod_cast hq

theorem quant (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∃ m : ℕ, 1000 ≤ m ∧ (k/8000000)*N ≤ (m:ℝ)*(rate N) ∧
     (∀ x : ℕ, k*N ≤ (x:ℝ)*(rate N) → 4000000*m ≤ x) ∧
     ∀ x : ℕ, k*N ≤ (x:ℝ)*(log N)^64 → 200000 ≤ x := by
  have tr : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b := (isLittleO_log_rpow_rpow_atTop (64:ℕ) (by norm_num : (0:ℝ)<1)).bound
    (show 0 < k/8000000000 by positivity)
  filter_upwards [tr.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually b]
    with N h a
  have hl := log_natCast_nonneg N
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg hl 64),rpow_one,
    norm_of_nonneg (Nat.cast_nonneg _)] at a
  have ep : 0 < log N := by linarith
  have b₀ : 8000000000*(log N)^64 ≤ k*N := by
    linarith
  have ra : 0 < rate N := by unfold rate; positivity
  have rn : rate N ≤ (log N)^64 := by
    rw [rate_eq,← Real.rpow_natCast (log N) 64]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  have b₁ : 8000000000*(rate N) ≤ k*N :=
    le_trans (mul_le_mul_of_nonneg_left (rn) (by norm_num)) b₀
  let y := k*N/(4000000*(rate N))
  let m := ⌊y⌋₊
  have hy : (2000:ℝ) ≤ y := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : y < (m:ℝ)+1 := Nat.lt_floor_add_one y
  have a₀ : (m:ℝ) ≤ y := Nat.floor_le (by linarith)
  have a₁ := (div_lt_iff₀ (by positivity : 0 < 4000000*(rate N))).mp e
  refine ⟨m, Nat.le_of_lt (show 1000 < m from by exact_mod_cast
    (show (1000:ℝ) < m by linarith)),by linarith [show 0 < rate N by positivity],?_,?_⟩
  · intro x hx
    have hv := (le_div_iff₀ (by positivity : 0 < 4000000*(rate N))).mp a₀
    have hq : (4000000:ℝ)*m ≤ x := le_of_mul_le_mul_right (a:=(rate N))
      (by linarith) (by positivity)
    exact_mod_cast hq
  · intro x hx
    exact bill ep b₀ hx

end OrbitH
