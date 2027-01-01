import Conjectures.TriangleLogSaving.Gl05.Board

-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open Crown

theorem keyCap (v : V) : (keys v).card ≤ 100 := by
  have a : (arms v).card ≤ 8 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp
  have b : (rest v).card ≤ 10 := by
    unfold rest
    exact (card_insert_le _ _).trans (by have := card_insert_le (-S v) (arms v); omega)
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 10)
    (fun _ _ => card_image_le.trans b)).trans ?_)
  simp

theorem quant (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∃ m : ℕ, 1000 ≤ m ∧ (k/400000)*N ≤ (m:ℝ)*(log N)^11 ∧
     (∀ x : ℕ, k*N ≤ (x:ℝ)*(log N)^11 → 200000*m ≤ x) ∧
     ∀ x : ℕ, k*N ≤ (x:ℝ)*(log N)^33 → 100000 ≤ x := by
  have tr : Tendsto (fun N : ℕ => log N) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b := (isLittleO_log_rpow_rpow_atTop (33:ℕ) (by norm_num : (0:ℝ)<1)).bound
    (show 0 < k/400000000 by positivity)
  filter_upwards [tr.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually b]
    with N h a
  have hl := log_natCast_nonneg N
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg hl 33),rpow_one,
    norm_of_nonneg (Nat.cast_nonneg _)] at a
  have ep : 0 < log N := by linarith
  have b₀ : 400000000*(log N)^33 ≤ k*N := by
    linarith
  have b₁ : 400000000*(log N)^11 ≤ k*N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (by norm_num)) b₀
  let y := k*N/(200000*(log N)^11)
  let m := ⌊y⌋₊
  have hy : (2000:ℝ) ≤ y := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : y < (m:ℝ)+1 := Nat.lt_floor_add_one y
  have a₀ : (m:ℝ) ≤ y := Nat.floor_le (by linarith)
  have a₁ := (div_lt_iff₀ (by positivity : 0 < 200000*(log N)^11)).mp e
  refine ⟨m, Nat.le_of_lt (show 1000 < m from by exact_mod_cast
    (show (1000:ℝ) < m by linarith)),by linarith [show 0 < log N ^ 11 by positivity],?_,?_⟩
  · intro x hx
    have hv := (le_div_iff₀ (by positivity : 0 < 200000*(log N)^11)).mp a₀
    have hq : (200000:ℝ)*m ≤ x := le_of_mul_le_mul_right (a:=(log N)^11)
      (by linarith) (by positivity)
    exact_mod_cast hq
  · intro x hx
    have hq : (100000:ℝ) ≤ x := le_of_mul_le_mul_right (a:=(log N)^33)
      (by linarith [show 0 < log N^33 by positivity]) (by positivity)
    exact_mod_cast hq

end PeakGL
