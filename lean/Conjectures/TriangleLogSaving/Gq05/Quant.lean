import Conjectures.TriangleLogSaving.Gq05.Harvest
import Conjectures.TriangleLogSaving.Gq05.Ban
import Conjectures.TriangleLogSaving.Gq05.Board

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace VertexQ

open scoped Topology

open Crown
open EngineQ

theorem atScale : Tendsto (fun T : ℕ => scale*T) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T (by norm_num [scale])) tendsto_id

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

theorem power14 (N : ℕ) : root N^14 = Real.log N ^ 7 := by
  unfold root level
  rw [show 14 = 2*7 by decide,pow_mul,sq_sqrt (log_natCast_nonneg _)]

theorem quant (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∃ m : ℕ, 1000 ≤ m ∧ (k/400000)*N ≤ (m:ℝ)*root N^14 ∧
     (∀ x : ℕ, k*N ≤ (x:ℝ)*root N^14 → 200000*m ≤ x) ∧
     ∀ i : Fin 7, ∀ x : ℕ, k*N ≤ (x:ℝ)*root N^(charge i) → 100000 ≤ x := by
  have tr : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have b := (isLittleO_log_rpow_rpow_atTop (20:ℕ) (by norm_num : (0:ℝ)<1)).bound
    (show 0 < k/400000000 by positivity)
  filter_upwards [tr.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually b]
    with N h a
  have hl := log_natCast_nonneg N
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg hl 20),rpow_one,
    norm_of_nonneg (Nat.cast_nonneg _)] at a
  have ep : 0 < root N := by linarith
  have b₀ : 400000000*root N^40 ≤ k*N := by
    have h1 : root N ^ 40 = Real.log N ^ 20 := by
      unfold root level
      rw [show 40 = 2*20 by decide,pow_mul,sq_sqrt hl]
    rw [h1]
    linarith
  have b₁ : 400000000*root N^14 ≤ k*N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (by norm_num)) b₀
  let y := k*N/(200000*root N^14)
  let m := ⌊y⌋₊
  have hy : (2000:ℝ) ≤ y := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : y < (m:ℝ)+1 := Nat.lt_floor_add_one y
  have a₀ : (m:ℝ) ≤ y := Nat.floor_le (by linarith)
  have a₁ := (div_lt_iff₀ (by positivity : 0 < 200000*root N^14)).mp e
  refine ⟨m, Nat.le_of_lt (show 1000 < m from by exact_mod_cast
    (show (1000:ℝ) < m by linarith)),by linarith [show 0 < root N ^ 14 by positivity],?_,?_⟩
  · intro x hx
    have hv := (le_div_iff₀ (by positivity : 0 < 200000*root N^14)).mp a₀
    have hq : (200000:ℝ)*m ≤ x := le_of_mul_le_mul_right (a:=root N^14)
      (by linarith) (by positivity)
    exact_mod_cast hq
  · intro i x hx
    have he : charge i ≤ 40 := by fin_cases i <;> decide
    have hw := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by positivity))
    have hq : (100000:ℝ) ≤ x := le_of_mul_le_mul_right (a:=root N^40)
      (by linarith [show 0 < root N^40 by positivity]) (by positivity)
    exact_mod_cast hq

end VertexQ
