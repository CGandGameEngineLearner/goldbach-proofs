import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly1
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2A

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma exists_K_for_rpow {α A : ℝ} (K0 : ℕ) (hα : 0 < α) (hA : 1 ≤ A) :
    ∃ K : ℕ, K0 ≤ K ∧ A ≤ ((K ^ 2 : ℕ) : ℝ) ^ α := by
  let K : ℕ := max K0 ⌈A ^ (1 / (2 * α))⌉₊ + 1
  refine ⟨K, by omega, ?_⟩
  have h1 : A ^ (1 / (2 * α)) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈A ^ (1 / (2 * α))⌉₊ ≤ K))
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 2 * α)
  rw [← Real.rpow_mul (by linarith), show 1 / (2 * α) * (2 * α) = 1 by field_simp, Real.rpow_one] at h2
  refine h2.trans_eq ?_
  push_cast
  rw [← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg K)]
  congr 1

lemma geom_sum_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
  have h := geom_sum_eq (show r ≠ 1 by linarith) n
  rw [h, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    have h1 : r - 1 ≠ 0 := by linarith
    have h2 : 1 - r ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]; ring]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hr0 n]

lemma double_sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) (D : ℕ) :
    ∑ l ∈ Finset.Ico 1 D, ∑ j ∈ Finset.range (D - l), r ^ (l + j) ≤ 4 * r := by
  have h1 : ∑ l ∈ Finset.Ico 1 D, ∑ j ∈ Finset.range (D - l), r ^ (l + j) =
      ∑ l ∈ Finset.Ico 1 D, r ^ l * ∑ j ∈ Finset.range (D - l), r ^ j :=
    Finset.sum_congr rfl fun l _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add r l j
  rw [h1]
  have h2 : ∑ l ∈ Finset.Ico 1 D, r ^ l * ∑ j ∈ Finset.range (D - l), r ^ j ≤
      ∑ l ∈ Finset.Ico 1 D, r ^ l * 2 :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (geom_sum_tail_le hr0 (by linarith) _) (pow_nonneg hr0 l)
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  have h3 : ∑ l ∈ Finset.Ico 1 D, r ^ l ≤ 2 * r := by
    by_cases hD : D ≤ 1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; linarith
    · have hsub : Finset.Ico 1 D = (Finset.range (D - 1)).image (fun i => i + 1) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨l - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp_rw [pow_succ, ← Finset.sum_mul]
      have := geom_sum_tail_le hr0 (by linarith) (D - 1)
      nlinarith
  linarith

lemma single_pair_L1_le {f : ArithmeticFunction ℝ} {σ : ℝ} (hσ : 1 / 100 ≤ σ)
    (_hf1 : f 1 = 1) (hf : Summable (fun n : ℕ => |f n| / (n : ℝ) ^ ((1:ℝ)/100))) :
    Summable (fun n : ℕ => |f n| / (n : ℝ) ^ σ) ∧
    ∑' n : ℕ, |f n| / (n : ℝ) ^ σ ≤ ∑' n : ℕ, |f n| / (n : ℝ) ^ ((1:ℝ)/100) := by
  have hle : ∀ n : ℕ, |f n| / (n : ℝ) ^ σ ≤ |f n| / (n : ℝ) ^ ((1:ℝ)/100) := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) hσ)
  have hs := hf.of_nonneg_of_le (fun _ => by positivity) hle
  exact ⟨hs, hs.tsum_le_tsum hle hf⟩

lemma tail_eq_tsum_sub_one {f : ArithmeticFunction ℝ} (hf1 : f 1 = 1)
    (hf : Summable (fun n : ℕ => |f n| / (n : ℝ) ^ ((1:ℝ)/100))) :
    ∑' n : ℕ, (if 2 ≤ n then |f n| / (n : ℝ) ^ ((1:ℝ)/100) else 0) =
      (∑' n : ℕ, |f n| / (n : ℝ) ^ ((1:ℝ)/100)) - 1 := by
  have hsplit := hf.sum_add_tsum_nat_add 2
  have h2 : ∑ n ∈ Finset.range 2, |f n| / (n : ℝ) ^ ((1:ℝ)/100) = 1 := by
    simp [Finset.sum_range_succ, f.map_zero, hf1]
  have ht_sum : Summable (fun n : ℕ => if 2 ≤ n then |f n| / (n : ℝ) ^ ((1:ℝ)/100) else 0) :=
    hf.of_nonneg_of_le
      (fun _ => by split_ifs <;> [exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _); exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
  have hsplit2 := ht_sum.sum_add_tsum_nat_add 2
  have h2z : ∑ n ∈ Finset.range 2, (if 2 ≤ n then |f n| / (n : ℝ) ^ ((1:ℝ)/100) else 0) = 0 := by
    simp [Finset.sum_range_succ]
  have htail_eq : ∑' n : ℕ, (if 2 ≤ n + 2 then |f (n + 2)| / ((n + 2 : ℕ) : ℝ) ^ ((1:ℝ)/100) else 0) =
      ∑' n : ℕ, |f (n + 2)| / ((n + 2 : ℕ) : ℝ) ^ ((1:ℝ)/100) :=
    tsum_congr fun n => by rw [ite_eq_left (by omega)]
  linarith

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at h
  have h2 := (abs_le.mp h).2
  rw [abs_of_nonneg hx0] at h2; push_cast at h2; nlinarith

/-- Bundled arithmetic thresholds for `Bh04` block `k` (`θ = 1/100`). -/
structure BlkThresholds (K k : ℕ) (δ B1_prev : ℝ) : Prop where
  hδ_pos : 0 < δ
  hδ_eq : δ = 1 / ((k : ℝ) + 10)
  hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)
  hB1_le : B1_prev ≤ 3
  hkp_L : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ)
  hM_le : (MBlk K k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) / Real.log ((K ^ 2 : ℕ) : ℝ)
  hM_lo : ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) / (2 * Real.log ((K ^ 2 : ℕ) : ℝ)) ≤ (MBlk K k : ℝ)
  hM_ge1000 : 1000 ≤ (MBlk K k : ℝ)
  hD0_ge : 2000 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/200) ≤ (D0Blk K k : ℝ)
  hD0_le : (D0Blk K k : ℝ) ≤ 2001 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/100)
  hD0_tail : 72 * (MBlk K k : ℝ) / ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/100) ≤ (D0Blk K k : ℝ) / 4
  hD0_ge_k : k + 2000 ≤ D0Blk K k
  hconst_le_N : ∀ (c β : ℝ), 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → 1 / 1000 ≤ β → c ≤ ((K ^ 2 : ℕ) : ℝ) ^ β
  h2k_le_N : ∀ (c β : ℝ), 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → 1 / 1000 ≤ β →
    c * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ β
  hN_1000 : (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/1000)

/-- Verify all `Bh04` arithmetic thresholds from `hK_exp`, `hlog`, and `hB1_le`. -/
lemma blk_thresholds {K k : ℕ} {δ B1_prev : ℝ}
    (hδ : δ = 1 / ((k : ℝ) + 10))
    (hK_exp : Real.exp 20000 ≤ (K : ℝ))
    (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hB1_le : B1_prev ≤ 3) :
    BlkThresholds K k δ B1_prev := by
  have hb := aBox_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hL_log : (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 ≤ L := by
    refine le_trans ?_ hlog; unfold logThresholdBlk
    have hu : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
    calc (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4
        = (10 : ℝ) ^ 50 * 1 * kp ^ 52 / etaScaleBlk k ^ 4 := by
          rw [one_div, inv_pow, div_eq_mul_inv]; ring
      _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / etaScaleBlk k ^ 4 := by
          have : 0 ≤ etaScaleBlk k ^ 4 := pow_nonneg (etaScaleBlk_pos k).le 4
          gcongr
  have hkp_L : kp ≤ L := by
    have h1 : kp ≤ kp ^ 52 := le_self_pow₀ hkp1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (1 / etaScaleBlk k) ^ 4 := one_le_pow₀ he1
    exact (by nlinarith : kp ≤ (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4).trans hL_log
  have hL_le_N200 : L ≤ N ^ ((1:ℝ)/200) := by
    have hl := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1 / 400) (by norm_num)
    simp only [pow_one, Nat.cast_one] at hl
    have h400 : (400 : ℝ) ≤ N ^ ((1:ℝ)/400) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/400)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 400) = 100 by norm_num] at h
      have h2 : (400 : ℝ) ≤ Real.exp 100 := by
        calc (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
          _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
          _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      exact h2.trans h
    calc L ≤ 400 * N ^ ((1:ℝ)/400) := by linarith
      _ ≤ N ^ ((1:ℝ)/400) * N ^ ((1:ℝ)/400) := by gcongr
      _ = N ^ ((1:ℝ)/200) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hL_le_N1000 : L ≤ N ^ ((1:ℝ)/1000) := by
    have hl := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1 / 2000) (by norm_num)
    simp only [pow_one, Nat.cast_one] at hl
    have h2000 : (2000 : ℝ) ≤ N ^ ((1:ℝ)/2000) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/2000)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 2000) = 20 by norm_num] at h
      have h2 : (2000 : ℝ) ≤ Real.exp 20 := by
        calc (2000 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
          _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 11
          _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
      exact h2.trans h
    calc L ≤ 2000 * N ^ ((1:ℝ)/2000) := by linarith
      _ ≤ N ^ ((1:ℝ)/2000) * N ^ ((1:ℝ)/2000) := by gcongr
      _ = N ^ ((1:ℝ)/1000) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hB1_le3 : max 1 B1_prev ≤ 3 := max_le (by norm_num) hB1_le
  have hN_1000 : (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 ≤ N ^ ((1:ℝ)/1000) := by
    have he_eq : 1 / etaScaleBlk k = 400 * (2 : ℝ) ^ (k + 2) := by unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
    have he_ge : 3 * (2 : ℝ) ^ (k + 8) ≤ (1 / etaScaleBlk k) ^ 2 := by
      rw [he_eq]
      have h1 : (2 : ℝ) ^ (k + 8) ≤ 400 * (2 : ℝ) ^ (k + 2) := by
        rw [show (2 : ℝ) ^ (k + 8) = 64 * (2 : ℝ) ^ (k + 2) by ring]; linarith [pow_pos (by norm_num : (0:ℝ) < 2) (k + 2)]
      have h2 : (3 : ℝ) ≤ 400 * (2 : ℝ) ^ (k + 2) := by
        have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      nlinarith
    have hkp_ge : ((k : ℝ) + 20) ^ 2 ≤ (1 / etaScaleBlk k) ^ 2 * kp ^ 52 := by
      have h1 : ((k : ℝ) + 20) ^ 2 ≤ 400 * kp ^ 2 := by dsimp only [kp]; push_cast; nlinarith
      have h2 : kp ^ 2 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
      have h3 : (400 : ℝ) ≤ (1 / etaScaleBlk k) ^ 2 := by
        rw [he_eq]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); nlinarith
      calc ((k : ℝ) + 20) ^ 2 ≤ 400 * kp ^ 2 := h1
        _ ≤ (1 / etaScaleBlk k) ^ 2 * kp ^ 52 := mul_le_mul h3 h2 (by positivity) (by positivity)
    calc (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2
        ≤ (10 : ℝ) ^ 50 * (3 * (2 : ℝ) ^ (k + 8)) * ((k : ℝ) + 20) ^ 2 :=
          mul_le_mul_of_nonneg_right (by have h2 := pow_pos (by norm_num : (0:ℝ) < 2) (k + 8); nlinarith only [hB1_le3, h2]) (sq_nonneg _)
      _ ≤ (10 : ℝ) ^ 50 * (1 / etaScaleBlk k) ^ 2 * ((1 / etaScaleBlk k) ^ 2 * kp ^ 52) := by gcongr
      _ = (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 := by ring
      _ ≤ L := hL_log
      _ ≤ N ^ ((1:ℝ)/1000) := hL_le_N1000
  have hM_le : (MBlk K k : ℝ) ≤ kp * N ^ ((1:ℝ)/50) / L := Nat.floor_le (by positivity)
  have hM_lo : kp * N ^ ((1:ℝ)/50) / (2 * L) ≤ (MBlk K k : ℝ) := by
    have hfl := Nat.lt_floor_add_one (kp * N ^ ((1:ℝ)/50) / L)
    have hrat : 2 ≤ kp * N ^ ((1:ℝ)/50) / L := by
      rw [le_div_iff₀ hL_pos]
      have hN100 : (2 : ℝ) ≤ N ^ ((3:ℝ)/200) := by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 3/200)
        rw [← Real.exp_mul, show (40000 : ℝ) * (3 / 200) = 600 by norm_num] at h
        exact (by linarith [Real.add_one_le_exp (600 : ℝ)] : (2:ℝ) ≤ Real.exp 600).trans h
      calc 2 * L ≤ N ^ ((3:ℝ)/200) * N ^ ((1:ℝ)/200) := by gcongr
        _ = N ^ ((1:ℝ)/50) := by rw [← Real.rpow_add hN_pos]; norm_num
        _ ≤ kp * N ^ ((1:ℝ)/50) := le_mul_of_one_le_left (by positivity) hkp1
    change kp * N ^ ((1:ℝ)/50) / L < (MBlk K k : ℝ) + 1 at hfl
    have hhalf : kp * N ^ ((1:ℝ)/50) / (2 * L) = (kp * N ^ ((1:ℝ)/50) / L) / 2 := by ring
    linarith
  have hM_ge1000 : 1000 ≤ (MBlk K k : ℝ) := by
    have h2000 : (2000 : ℝ) ≤ N ^ ((3:ℝ)/200) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 3/200)
      rw [← Real.exp_mul, show (40000 : ℝ) * (3 / 200) = 600 by norm_num] at h
      have h2 : (2000 : ℝ) ≤ Real.exp 600 := by
        calc (2000 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
          _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 11
          _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 600 := Real.exp_le_exp.mpr (by norm_num)
      exact h2.trans h
    have h1 : 1000 ≤ kp * N ^ ((1:ℝ)/50) / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]
      calc 1000 * (2 * L) = 2000 * L := by ring
        _ ≤ N ^ ((3:ℝ)/200) * N ^ ((1:ℝ)/200) := by gcongr
        _ = N ^ ((1:ℝ)/50) := by rw [← Real.rpow_add hN_pos]; norm_num
        _ ≤ kp * N ^ ((1:ℝ)/50) := le_mul_of_one_le_left (by positivity) hkp1
    exact h1.trans hM_lo
  have hD0_ge_raw : 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ (D0Blk K k : ℝ) := by
    unfold D0Blk; exact Nat.le_ceil _
  have hD0_ge : 2000 * N ^ ((1:ℝ)/200) ≤ (D0Blk K k : ℝ) := by
    have h1 : 2000 * N ^ ((1:ℝ)/200) ≤ 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ N ^ ((1:ℝ)/100) / (2 * L) := by
        rw [le_div_iff₀ (by positivity)]
        have hN200 : (4 : ℝ) ≤ N ^ ((1:ℝ)/200) := by
          have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/200)
          rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 200) = 200 by norm_num] at h
          exact (by linarith [Real.add_one_le_exp (200 : ℝ)] : (4:ℝ) ≤ Real.exp 200).trans h
        calc 2 * (2 * L) = 4 * L := by ring
          _ ≤ N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200) := mul_le_mul hN200 hL_le_N200 hL_pos.le (by positivity)
          _ = N ^ ((1:ℝ)/100) := by rw [← Real.rpow_add hN_pos]; norm_num
      have hNsp : N ^ ((1:ℝ)/50) = N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hM_lb : N ^ ((1:ℝ)/100) * (N ^ ((1:ℝ)/200)) ≤ (MBlk K k : ℝ) := by
        calc N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/200)
            ≤ N ^ ((1:ℝ)/100) * (N ^ ((1:ℝ)/100) / (2 * L)) :=
              mul_le_mul_of_nonneg_left (by
                have h2' : 2 * L ≤ N ^ ((1:ℝ)/200) := by
                  have hN400 : (2 : ℝ) ≤ N ^ ((1:ℝ)/200) := by
                    have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/200)
                    rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 200) = 200 by norm_num] at h
                    exact (by linarith [Real.add_one_le_exp (200 : ℝ)] : (2:ℝ) ≤ Real.exp 200).trans h
                  have hL1k := hL_le_N1000
                  have hN1 : (2 : ℝ) ≤ N ^ ((1:ℝ)/250) := by
                    have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/250)
                    rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 250) = 160 by norm_num] at h
                    exact (by linarith [Real.add_one_le_exp (160 : ℝ)] : (2:ℝ) ≤ Real.exp 160).trans h
                  calc 2 * L ≤ N ^ ((1:ℝ)/250) * N ^ ((1:ℝ)/1000) := mul_le_mul hN1 hL1k hL_pos.le (by positivity)
                    _ = N ^ ((1:ℝ)/200) := by rw [← Real.rpow_add hN_pos]; norm_num
                rw [le_div_iff₀ (by positivity)]
                calc N ^ ((1:ℝ)/200) * (2 * L) ≤ N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200) :=
                      mul_le_mul_of_nonneg_left h2' (by positivity)
                  _ = N ^ ((1:ℝ)/100) := by rw [← Real.rpow_add hN_pos]; norm_num) (by positivity)
          _ = 1 * N ^ ((1:ℝ)/50) / (2 * L) := by rw [one_mul, hNsp]; ring
          _ ≤ kp * N ^ ((1:ℝ)/50) / (2 * L) := by gcongr
          _ ≤ (MBlk K k : ℝ) := hM_lo
      linarith [mul_le_mul_of_nonneg_left hM_lb (by norm_num : (0:ℝ) ≤ 2000)]
    exact h1.trans hD0_ge_raw
  have hD0_le : (D0Blk K k : ℝ) ≤ 2001 * N ^ ((1:ℝ)/100) := by
    have h1 : (D0Blk K k : ℝ) < 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ N ^ ((1:ℝ)/100) := by
      rw [div_le_iff₀ (by positivity)]
      calc (MBlk K k : ℝ) ≤ kp * N ^ ((1:ℝ)/50) / L := hM_le
        _ = (kp / L) * N ^ ((1:ℝ)/50) := by ring
        _ ≤ 1 * N ^ ((1:ℝ)/50) := by gcongr; exact (div_le_one hL_pos).mpr hkp_L
        _ = N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) := by rw [one_mul, ← Real.rpow_add hN_pos]; norm_num
    have h3 : 1 ≤ N ^ ((1:ℝ)/100) := Real.one_le_rpow hN_ge1 (by norm_num)
    rw [mul_div_assoc] at h1; linarith
  have hD0_tail : 72 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ (D0Blk K k : ℝ) / 4 := by
    have hnn : 0 ≤ (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) := by positivity
    rw [mul_div_assoc] at hD0_ge_raw ⊢; linarith
  have hD0_ge_k : k + 2000 ≤ D0Blk K k := by
    have h1 : (k : ℝ) + 2000 ≤ 2000 * N ^ ((1:ℝ)/200) := by
      have hkL : (k : ℝ) ≤ N ^ ((1:ℝ)/200) := hkp_L.trans hL_le_N200
        |>.trans' (by dsimp only [kp]; push_cast; linarith)
      have h1N : 1 ≤ N ^ ((1:ℝ)/200) := Real.one_le_rpow hN_ge1 (by norm_num)
      linarith
    exact_mod_cast (h1.trans hD0_ge)
  have h2k_le_N : ∀ (c β : ℝ), 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → 1 / 1000 ≤ β →
      c * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 ≤ N ^ β := fun c β _ hc hβ => by
    calc _ ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 := by
          have : 0 ≤ max 1 B1_prev := by linarith [le_max_left (1:ℝ) B1_prev]
          gcongr
      _ ≤ N ^ ((1:ℝ)/1000) := hN_1000
      _ ≤ N ^ β := Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ
  have hconst_le_N : ∀ (c β : ℝ), 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → 1 / 1000 ≤ β → c ≤ N ^ β := fun c β hc0 hc1 hβ => by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left 1 _)) (by nlinarith)
    calc c ≤ c * ((2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2) := le_mul_of_one_le_right hc0 h1
      _ = c * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 := by ring
      _ ≤ N ^ β := h2k_le_N c β hc0 hc1 hβ
  exact ⟨hδ_pos, hδ, hlog, hB1_le, hkp_L, hM_le, hM_lo, hM_ge1000, hD0_ge, hD0_le, hD0_tail, hD0_ge_k,
    hconst_le_N, h2k_le_N, hN_1000⟩

/-- Good deterministic properties extracted from the probabilistic choice of `ω` for `Bh04`. -/
structure GoodOmegaProps (K k : ℕ) (δ : ℝ) (ω : BlkIdx K → Bool) : Prop where
  hgood1 : (MBlk K k : ℝ) / 4 < ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0
  hgood2 : |∑ e : BlkIdx K, etaE (qBlk K k) e ω| < (MBlk K k : ℝ) / 5
  hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K k) e ω| <
      (1 / 10 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/5)
  hgood4 : ∀ ij ∈ Finset.range (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ + 1) ×ˢ
      Finset.range (2 * ⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ + 1),
    ‖∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^
      (-((((1 / 100 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ : ℝ)) : ℝ) : ℂ) +
        ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤
      (1 / 2 : ℝ) ^ (k + 5)
  hgood5 : ∀ l ∈ Finset.Ico 1 (D0Blk K k), ∀ r ∈ Finset.range (D0Blk K k - l),
    |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      (((K ^ 2 : ℕ) : ℝ) ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
        (((K ^ 2 : ℕ) : ℝ) ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
        elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)) *
      ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l r
  hgood6 : ∀ l ∈ Finset.Ico 1 (D0Blk K k), ∀ r ∈ Finset.range (D0Blk K k - l),
    ∀ n ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r) + 1)⌋₊,
    |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
        R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
      ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tIntBlk k l r
  hcard_ω : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * (MBlk K k : ℝ)

end BH04
end
