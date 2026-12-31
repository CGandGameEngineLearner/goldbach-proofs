import Conjectures.TriangleLogSaving.Gr06.Board

-- Adapted from our GQ05 Quant.

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown


theorem atScale : Tendsto (fun T : ℕ => scale*T) atTop atTop :=
  tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T (by norm_num [scale])) tendsto_id

theorem keyCap (v : V) (r : ℤ) : (keys2 v r).card ≤ 100 := by
  have a : (arms v).card ≤ 8 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp
  have b : (rest v).card ≤ 10 := by
    unfold rest
    exact (card_insert_le _ _).trans (by have := card_insert_le (-S v) (arms v); omega)
  have c : (more v r).card ≤ 12 := by
    unfold more
    exact (card_insert_le _ _).trans (by have := card_insert_le (-r) (rest v); omega)
  let J : Finset ℤ := {0,D v 1,D v 1+D v 2,2*D v 3}
  have hj : J.card ≤ 4 := by
    unfold J
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have sub : keys2 v r ⊆ J.biUnion (fun a => (more v r).image fun d => a+d) := by
    intro x hx
    obtain ⟨j,_,hm⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨extra v j,by fin_cases j <;> simp [J,extra],hm⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 12)
    (fun _ _ => card_image_le.trans c)).trans ?_))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  omega

theorem power20 (N : ℕ) : root N^20 = Real.log N ^ 10 := by
  unfold root level
  rw [show 20 = 2*10 by decide,pow_mul,sq_sqrt (log_natCast_nonneg _)]

private theorem largeCount (x : ℕ) (r : ℝ) (hr : 0 < r) (j : ℕ)
    (h : 400000000*r^j ≤ (x:ℝ)*r^j) : 100000 ≤ x := by
  have hx : (400000000:ℝ) ≤ x := le_of_mul_le_mul_right h (pow_pos hr j)
  have hq : (100000:ℝ) ≤ x := le_trans (by norm_num) hx
  exact_mod_cast hq

theorem quant (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
   ∃ m : ℕ, 1000 ≤ m ∧ (k/400000)*N ≤ (m:ℝ)*root N^20 ∧
     (∀ x : ℕ, k*N ≤ (x:ℝ)*root N^20 → 200000*m ≤ x) ∧
     ∀ i : Fin 7, ∀ x : ℕ, k*N ≤ (x:ℝ)*root N^(if i.val < 4 then 20 else 78) → 100000 ≤ x := by
  have tr : Tendsto root atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have b := (isLittleO_log_rpow_rpow_atTop (39:ℕ) (by norm_num : (0:ℝ)<1)).bound
    (show 0 < k/400000000 by positivity)
  filter_upwards [tr.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually b]
    with N h a
  have hl := log_natCast_nonneg N
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg hl 39),rpow_one,
    norm_of_nonneg (Nat.cast_nonneg _)] at a
  have ep : 0 < root N := by linarith
  have b₀ : 400000000*root N^78 ≤ k*N := by
    have h1 : root N ^ 78 = Real.log N ^ 39 := by
      unfold root level
      rw [show 78 = 2*39 by decide,pow_mul,sq_sqrt hl]
    rw [h1]
    linarith
  have b₁ : 400000000*root N^20 ≤ k*N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (by norm_num)) b₀
  let y := k*N/(200000*root N^20)
  let m := ⌊y⌋₊
  have hy : (2000:ℝ) ≤ y := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e : y < (m:ℝ)+1 := Nat.lt_floor_add_one y
  have a₀ : (m:ℝ) ≤ y := Nat.floor_le (by linarith)
  have a₁ := (div_lt_iff₀ (by positivity : 0 < 200000*root N^20)).mp e
  refine ⟨m, Nat.le_of_lt (show 1000 < m from by exact_mod_cast
    (show (1000:ℝ) < m by linarith)),by linarith [show 0 < root N ^ 20 by positivity],?_,?_⟩
  · intro x hx
    have hv := (le_div_iff₀ (by positivity : 0 < 200000*root N^20)).mp a₀
    have hq : (200000:ℝ)*m ≤ x := le_of_mul_le_mul_right (a:=root N^20)
      (by linarith) (by positivity)
    exact_mod_cast hq
  · intro i x hx
    have he : (if i.val < 4 then 20 else 78) ≤ 78 := by split <;> decide
    have hw := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by positivity))
    exact largeCount x (root N) ep 78 (b₀.trans hw)

end PairV
