import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly1
import Conjectures.TriangleLogSaving.Bn02.RHBlock2

noncomputable section
namespace BN02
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

lemma blk_moment_tail_bound {E : Type*} [Fintype E] [DecidableEq E]
    {q : E → ℝ} (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {N ε B : ℝ} {l r m : ℕ} (hN : 1 ≤ N) (_hε0 : 0 < ε) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hm_eps : 40 ≤ ε * (m : ℝ))
    (hsum_q : ∑ e : E, q e ≤ 3 * N ^ ((2:ℝ)/5 - ε))
    (hQ_ge : (m * l : ℝ) ≤ 3 * N ^ ((2:ℝ)/5 - ε))
    (hCm : (18 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2) ^ m ≤ N ^ (32 : ℕ))
    (hB_nn : 0 ≤ B)
    (hB_le : B ≤ N ^ (-(l : ℝ) / 5 - (ε / 10) * (r : ℝ)))
    {c : Finset E → ℝ} (hc : ∀ J ∈ (Finset.univ : Finset E).powersetCard l, |c J| ≤ B) :
    probE q (fun ω =>
      if N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ)) ≤
          |∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω|
      then 1 else 0) ≤ N ^ (-(6 : ℝ) * ((l + r : ℕ) : ℝ)) := by
  have hN0 : 0 < N := by linarith
  set t : ℝ := N ^ (-(ε / 40) * ((l + r : ℕ) : ℝ))
  have ht0 : 0 < t := by positivity
  have hmono : probE q (fun ω =>
      if t ≤ |∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω|
      then 1 else 0) ≤
    probE q (fun ω =>
      if t ^ (2 * m) ≤ (∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m)
      then 1 else 0) :=
    probE_mono hq fun ω => by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have hpow := pow_le_pow_left₀ ht0.le h1 (2 * m)
        rwa [show |∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω| ^ (2 * m) =
          (∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m) by
          rw [pow_mul, sq_abs, ← pow_mul]] at hpow
      · norm_num
      · exact le_rfl
  have hmk := probE_markov hq
    (f := fun ω => (∑ J ∈ (Finset.univ : Finset E).powersetCard l, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m))
    (fun ω => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
    (t := t ^ (2 * m)) (by positivity)
  have hch := chaos_moment_bound hq l m hl hm c hB_nn hc
  set Q : ℝ := 3 * N ^ ((2:ℝ)/5 - ε)
  have hQ_sum : ∑ s ∈ Finset.Icc l (m * l),
      ((∑ e : E, q e) ^ s / (s.factorial : ℝ)) * ((s.choose l : ℝ) ^ (2 * m)) ≤
      ∑ s ∈ Finset.Icc l (m * l), (Q ^ s / (s.factorial : ℝ)) * ((s.choose l : ℝ) ^ (2 * m)) :=
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hq e).1) hsum_q s)
        (by positivity)) (by positivity)
  have hcs := chaos_sum_bound hl hm hQ_ge
  have hml_1 : (1 : ℝ) ≤ (m * l : ℝ) ^ (m * l) := one_le_pow₀ (by exact_mod_cast Nat.mul_pos hm hl)
  have hQ_pow : Q ^ (m * l) = (3 : ℝ) ^ (m * l) * N ^ (((2:ℝ)/5 - ε) * ((m * l : ℕ) : ℝ)) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast (N ^ ((2:ℝ)/5 - ε)) (m * l), ← Real.rpow_mul hN0.le]
  have hcs' : ∑ s ∈ Finset.Icc l (m * l), (Q ^ s / (s.factorial : ℝ)) * ((s.choose l : ℝ) ^ (2 * m)) ≤
      N ^ (32 * l) * N ^ (((2:ℝ)/5 - ε) * ((m * l : ℕ) : ℝ)) := by
    refine hcs.trans ?_
    refine (div_le_self (by positivity) hml_1).trans ?_
    rw [hQ_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← pow_mul, ← mul_pow]
    calc (6 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2 * 3) ^ (m * l)
        = ((18 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2) ^ m) ^ l := by
            rw [← pow_mul]; congr 1; ring
      _ ≤ (N ^ (32 : ℕ)) ^ l := pow_le_pow_left₀ (by positivity) hCm l
      _ = N ^ (32 * l) := by rw [← pow_mul]
  have hB_pow : B ^ (2 * m) ≤ N ^ (-(2:ℝ)/5 * ((m * l : ℕ) : ℝ) - (ε / 5) * ((m * r : ℕ) : ℝ)) := by
    refine (pow_le_pow_left₀ hB_nn hB_le (2 * m)).trans_eq ?_
    rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have ht_pow : t ^ (2 * m) = N ^ (-(ε / 20) * ((m * (l + r) : ℕ) : ℝ)) := by
    dsimp only [t]; rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  refine (hmono.trans hmk).trans ?_
  calc _ ≤ (B ^ (2 * m) * ∑ s ∈ Finset.Icc l (m * l), (Q ^ s / (s.factorial : ℝ)) * ((s.choose l : ℝ) ^ (2 * m))) / t ^ (2 * m) :=
        div_le_div_of_nonneg_right (hch.trans (mul_le_mul_of_nonneg_left hQ_sum (by positivity))) (by positivity)
    _ ≤ (N ^ (-(2:ℝ)/5 * ((m * l : ℕ) : ℝ) - (ε / 5) * ((m * r : ℕ) : ℝ)) *
          (N ^ (32 * l) * N ^ (((2:ℝ)/5 - ε) * ((m * l : ℕ) : ℝ)))) /
        N ^ (-(ε / 20) * ((m * (l + r) : ℕ) : ℝ)) := by
        rw [ht_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul hB_pow hcs'
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    _ = N ^ (32 * (l : ℝ) - (19 / 20 : ℝ) * (ε * (m : ℝ)) * (l : ℝ) -
          (3 / 20 : ℝ) * (ε * (m : ℝ)) * (r : ℝ)) := by
        rw [show N ^ (32 * l) = N ^ ((32 * l : ℕ) : ℝ) from (Real.rpow_natCast N _).symm,
          ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
        congr 1; push_cast; ring
    _ ≤ N ^ (-(6 : ℝ) * ((l + r : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN (by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) r])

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

lemma single_pair_L1_le {f : ArithmeticFunction ℝ} {σ : ℝ} (hσ : 1 / 5 ≤ σ)
    (_hf1 : f 1 = 1) (hf : Summable (fun n : ℕ => |f n| / (n : ℝ) ^ ((1:ℝ)/5))) :
    Summable (fun n : ℕ => |f n| / (n : ℝ) ^ σ) ∧
    ∑' n : ℕ, |f n| / (n : ℝ) ^ σ ≤ ∑' n : ℕ, |f n| / (n : ℝ) ^ ((1:ℝ)/5) := by
  have hle : ∀ n : ℕ, |f n| / (n : ℝ) ^ σ ≤ |f n| / (n : ℝ) ^ ((1:ℝ)/5) := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn0) hσ)
  have hs := hf.of_nonneg_of_le (fun _ => by positivity) hle
  exact ⟨hs, hs.tsum_le_tsum hle hf⟩

lemma tail_eq_tsum_sub_one {f : ArithmeticFunction ℝ} (hf1 : f 1 = 1)
    (hf : Summable (fun n : ℕ => |f n| / (n : ℝ) ^ ((1:ℝ)/5))) :
    ∑' n : ℕ, (if 2 ≤ n then |f n| / (n : ℝ) ^ ((1:ℝ)/5) else 0) =
      (∑' n : ℕ, |f n| / (n : ℝ) ^ ((1:ℝ)/5)) - 1 := by
  have hsplit := hf.sum_add_tsum_nat_add 2
  have h2 : ∑ n ∈ Finset.range 2, |f n| / (n : ℝ) ^ ((1:ℝ)/5) = 1 := by
    simp [Finset.sum_range_succ, f.map_zero, hf1]
  have ht_sum : Summable (fun n : ℕ => if 2 ≤ n then |f n| / (n : ℝ) ^ ((1:ℝ)/5) else 0) :=
    hf.of_nonneg_of_le
      (fun _ => by split_ifs <;> [exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _); exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
  have hsplit2 := ht_sum.sum_add_tsum_nat_add 2
  have h2z : ∑ n ∈ Finset.range 2, (if 2 ≤ n then |f n| / (n : ℝ) ^ ((1:ℝ)/5) else 0) = 0 := by
    simp [Finset.sum_range_succ]
  have htail_eq : ∑' n : ℕ, (if 2 ≤ n + 2 then |f (n + 2)| / ((n + 2 : ℕ) : ℝ) ^ ((1:ℝ)/5) else 0) =
      ∑' n : ℕ, |f (n + 2)| / ((n + 2 : ℕ) : ℝ) ^ ((1:ℝ)/5) :=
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

/-- Bundled arithmetic thresholds for block `k`. -/
structure BlkThresholds (K k : ℕ) (ε δ C_ζ B1_prev : ℝ) : Prop where
  hε0 : 0 < ε
  hε1 : ε ≤ 1 / 10
  hε_le_20 : ε ≤ 1 / 20
  hδ0_pos : 0 < ε / 20
  hδ0_le : ε / 20 ≤ 1 / 4
  hδ_pos : 0 < δ
  hδ_eq : δ = 1 / ((k : ℝ) + 10)
  hε_lt_δ : ε < δ
  hm_mom_pos : 1 ≤ ⌈40 / ε⌉₊
  hm_mom_eps : 40 ≤ ε * (⌈40 / ε⌉₊ : ℝ)
  hm_mom_le : (⌈40 / ε⌉₊ : ℝ) ≤ 41 * ((k : ℝ) + 20)
  hCm_ge1 : 1 ≤ (18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊
  hCm_le : (18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊ ≤ ((K ^ 2 : ℕ) : ℝ) ^ (32 : ℕ)
  hK_eps : (10 : ℝ) ^ 29 / (ε / 20) ^ 6 * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 14 ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10)
  hK_ζ : 10 ^ 7 * C_ζ / (ε / 20) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10)
  hM_le : (MBlk K ε : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5 - ε)
  hM_lo : (1 / 2 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5 - ε) ≤ (MBlk K ε : ℝ)
  hM_ge1000 : 1000 ≤ (MBlk K ε : ℝ)
  hD0_ge : 2000 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/5 - ε) ≤ (D0Blk K ε : ℝ)
  hD0_le : (D0Blk K ε : ℝ) ≤ 2001 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/5 - ε)
  hQ_ge : ((⌈40 / ε⌉₊ : ℝ) * (D0Blk K ε : ℝ)) ≤ 3 * ((K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5 - ε)
  hD0_tail : 72 * (MBlk K ε : ℝ) / ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/5) ≤ (D0Blk K ε : ℝ) / 4
  hD0_ge_k : k + 2000 ≤ D0Blk K ε
  hN_eps_ge : 10 ^ 5 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 40)
  hconst_le_N : ∀ (c β : ℝ), 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → ε / 40 ≤ β → c ≤ ((K ^ 2 : ℕ) : ℝ) ^ β
  h2k_le_N : ∀ (c β : ℝ), 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → ε / 40 ≤ β →
    c * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ β
  hN_α : (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * C_ζ *
    (18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊ *
    (1 / (ε / 20)) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 40)

set_option maxHeartbeats 400000 in
/-- Verify all arithmetic thresholds from the single power condition `hN_α`. -/
lemma blk_thresholds {K k : ℕ} {ε δ C_ζ B1_prev : ℝ}
    (hε : ε = 1 / ((k : ℝ) + 20)) (hδ : δ = 1 / ((k : ℝ) + 10))
    (hK_exp : Real.exp 20000 ≤ (K : ℝ)) (hCζ : 1 ≤ C_ζ)
    (hN_α : (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * C_ζ *
      (18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊ *
      (1 / (ε / 20)) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 40)) :
    BlkThresholds K k ε δ C_ζ B1_prev := by
  set δ0 : ℝ := ε / 20
  set m_mom : ℕ := ⌈40 / ε⌉₊
  set C_m : ℝ := (18 * Real.exp 1 * (Real.exp 1 * (m_mom : ℝ)) ^ 2) ^ m_mom
  set α : ℝ := ε / 40
  set B1 : ℝ := max 1 B1_prev
  have hB1_ge1 : 1 ≤ B1 := le_max_left 1 B1_prev
  set A_big : ℝ := (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 10 := by rw [hε, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hε_le_20 : ε ≤ 1 / 20 := by rw [hε, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hδ0_pos : 0 < δ0 := by dsimp only [δ0]; linarith
  have hδ0_le : δ0 ≤ 1 / 4 := by dsimp only [δ0]; linarith
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hε_lt_δ : ε < δ := by rw [hε, hδ]; exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
  have hm_mom_pos : 1 ≤ m_mom := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity : (0:ℝ) < 40 / ε)).ne'
  have hm_mom_eps : 40 ≤ ε * (m_mom : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (40 / ε)) hε0.le
    rwa [mul_div_cancel₀ _ hε0.ne'] at h
  have hm_mom_le : (m_mom : ℝ) ≤ 41 * ((k : ℝ) + 20) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 40 / ε by positivity)
    have h2 : 40 / ε = 40 * ((k : ℝ) + 20) := by rw [hε]; field_simp
    change (m_mom : ℝ) < 40 / ε + 1 at h1; linarith
  have hCm_ge1 : 1 ≤ C_m := one_le_pow₀ (by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hm1 : (1 : ℝ) ≤ (m_mom : ℝ) := by exact_mod_cast hm_mom_pos
    calc (1 : ℝ) ≤ 18 * 1 * 1 ^ 2 := by norm_num
      _ ≤ 18 * Real.exp 1 * (Real.exp 1 * (m_mom : ℝ)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by norm_num))
            (pow_le_pow_left₀ zero_le_one (one_le_mul_of_one_le_of_one_le he1 hm1) 2)
            (by norm_num) (by positivity))
  have hb := aBox_bounds hK_exp
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hA_le_N : ∀ β : ℝ, α ≤ β → A_big ≤ N ^ β := fun β hβ =>
    hN_α.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ)
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) := one_le_pow₀ (by norm_num)
  have hδ0_inv_ge1 : (1 : ℝ) ≤ (1 / δ0) ^ (20 : ℕ) := one_le_pow₀ (by rw [one_le_div hδ0_pos]; linarith)
  have hk20_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith
  have hconst_le_A : ∀ c : ℝ, 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → c ≤ A_big := fun c _ hc => by
    dsimp only [A_big]
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2k_ge1 hB1_ge1) hCζ) hCm_ge1)
        hδ0_inv_ge1) hk20_ge1
    nlinarith
  have h2k_le_A : ∀ c : ℝ, 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → c * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 ≤ A_big :=
    fun c _ hc => by
      dsimp only [A_big]
      have hprod1 : (1 : ℝ) ≤ C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCζ hCm_ge1) hδ0_inv_ge1
      have : c * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 ≤
          (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 := by gcongr
      calc c * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2
          ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 * 1 := by linarith
        _ ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 * (C_ζ * C_m * (1 / δ0) ^ (20 : ℕ)) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = _ := by ring
  have hK_eps : (10 : ℝ) ^ 29 / δ0 ^ 6 * (Real.log N) ^ 14 ≤ N ^ (ε / 10) := by
    have hlp := log_pow_le_rpow hN_ge1 (k := 14) (by norm_num) (α := ε / 20) (by linarith)
    rw [Nat.cast_ofNat, show (14 : ℝ) / (ε / 20) = 14 / δ0 by dsimp only [δ0]] at hlp
    have hc : (10 : ℝ) ^ 29 / δ0 ^ 6 * (14 / δ0) ^ 14 ≤ N ^ (ε / 20) := by
      refine (le_trans ?_ (hA_le_N (ε / 20) (by dsimp only [α]; linarith)))
      have heq : (10 : ℝ) ^ 29 / δ0 ^ 6 * (14 / δ0) ^ 14 =
          (10 : ℝ) ^ 29 * (14 : ℝ) ^ 14 * (1 / δ0) ^ 20 := by
        rw [div_pow, one_div, inv_pow]; ring
      rw [heq]; dsimp only [A_big]
      have h14 : (10 : ℝ) ^ 29 * (14 : ℝ) ^ 14 ≤ (10 : ℝ) ^ 50 := by norm_num
      have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * ((k : ℝ) + 20) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le h2k_ge1 hB1_ge1) hCζ) hCm_ge1) hk20_ge1
      calc (10 : ℝ) ^ 29 * (14 : ℝ) ^ 14 * (1 / δ0) ^ 20
          ≤ (10 : ℝ) ^ 50 * (1 / δ0) ^ 20 * 1 := by nlinarith [hδ0_inv_ge1]
        _ ≤ (10 : ℝ) ^ 50 * (1 / δ0) ^ 20 * ((2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * ((k : ℝ) + 20) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = _ := by ring
    calc (10 : ℝ) ^ 29 / δ0 ^ 6 * (Real.log N) ^ 14
        ≤ (10 : ℝ) ^ 29 / δ0 ^ 6 * ((14 / δ0) ^ 14 * N ^ (ε / 20)) :=
          mul_le_mul_of_nonneg_left hlp (by positivity)
      _ = ((10 : ℝ) ^ 29 / δ0 ^ 6 * (14 / δ0) ^ 14) * N ^ (ε / 20) := by ring
      _ ≤ N ^ (ε / 20) * N ^ (ε / 20) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = N ^ (ε / 10) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hK_ζ : 10 ^ 7 * C_ζ / δ0 ≤ N ^ (ε / 10) := by
    refine le_trans ?_ (hA_le_N (ε / 10) (by dsimp only [α]; linarith))
    dsimp only [A_big]
    have h1 : 1 / δ0 ≤ (1 / δ0) ^ (20 : ℕ) := by
      simpa using pow_le_pow_right₀ (by rw [one_le_div hδ0_pos]; linarith : (1:ℝ) ≤ 1/δ0) (by norm_num : 1 ≤ 20)
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) * B1 * C_m * ((k : ℝ) + 20) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h2k_ge1 hB1_ge1) hCm_ge1) hk20_ge1
    calc 10 ^ 7 * C_ζ / δ0 = 10 ^ 7 * C_ζ * (1 / δ0) := by ring
      _ ≤ (10 : ℝ) ^ 50 * C_ζ * (1 / δ0) ^ 20 * 1 := by
          have : (10 : ℝ) ^ 7 ≤ (10 : ℝ) ^ 50 := by norm_num
          nlinarith [mul_le_mul this h1 (by positivity) (by positivity)]
      _ ≤ (10 : ℝ) ^ 50 * C_ζ * (1 / δ0) ^ 20 * ((2 : ℝ) ^ (k + 8) * B1 * C_m * ((k : ℝ) + 20) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ = _ := by ring
  have hCm_le : C_m ≤ N ^ (32 : ℕ) := by
    have h1 : C_m ≤ A_big := by
      dsimp only [A_big]
      have hprod1 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * C_ζ * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h2k_ge1) hB1_ge1) hCζ)
          hδ0_inv_ge1) hk20_ge1
      nlinarith
    have h2 : N ^ α ≤ N ^ (32 : ℕ) := by
      rw [← Real.rpow_natCast N 32]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp only [α]; linarith)
    exact (h1.trans hN_α).trans h2
  set M : ℝ := (MBlk K ε : ℝ)
  have hM_le : M ≤ N ^ ((2:ℝ)/5 - ε) := Nat.floor_le (by positivity)
  have hM_lo : (1 / 2 : ℝ) * N ^ ((2:ℝ)/5 - ε) ≤ M := by
    have h1 := Nat.lt_floor_add_one (N ^ ((2:ℝ)/5 - ε))
    have h2 : (2 : ℝ) ≤ N ^ ((2:ℝ)/5 - ε) :=
      (hconst_le_A 2 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith))
    change N ^ ((2:ℝ)/5 - ε) < M + 1 at h1; linarith
  have hM_ge1000 : 1000 ≤ M := by
    have h2 : (2000 : ℝ) ≤ N ^ ((2:ℝ)/5 - ε) :=
      (hconst_le_A 2000 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith))
    linarith
  set D0 : ℕ := D0Blk K ε
  have hD0_ge : 2000 * N ^ ((1:ℝ)/5 - ε) ≤ (D0 : ℝ) := Nat.le_ceil _
  have hD0_le : (D0 : ℝ) ≤ 2001 * N ^ ((1:ℝ)/5 - ε) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2000 * N ^ ((1:ℝ)/5 - ε) by positivity)
    have h2 : 1 ≤ N ^ ((1:ℝ)/5 - ε) := Real.one_le_rpow hN_ge1 (by linarith)
    change (D0 : ℝ) < 2000 * N ^ ((1:ℝ)/5 - ε) + 1 at h1; linarith
  have hQ_ge : (m_mom * D0 : ℝ) ≤ 3 * N ^ ((2:ℝ)/5 - ε) := by
    have h1 : (m_mom : ℝ) * (D0 : ℝ) ≤ (41 * ((k : ℝ) + 20)) * (2001 * N ^ ((1:ℝ)/5 - ε)) :=
      mul_le_mul hm_mom_le hD0_le (Nat.cast_nonneg _) (by positivity)
    have h2 : 41 * 2001 * ((k : ℝ) + 20) ≤ N ^ ((1:ℝ)/5) :=
      (by
        have h105 := h2k_le_A (10 ^ 5) (by norm_num) (by norm_num)
        have h1 : 41 * 2001 * ((k : ℝ) + 20) ≤ (10 ^ 5 : ℝ) * 1 * 1 * ((k : ℝ) + 20) ^ 2 := by
          have hk20 : (k : ℝ) + 20 ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith
          linarith
        have h2' : (10 ^ 5 : ℝ) * 1 * 1 * ((k : ℝ) + 20) ^ 2 ≤
            (10 ^ 5 : ℝ) * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left h2k_ge1 (by norm_num)) hB1_ge1 zero_le_one (by positivity))
            (sq_nonneg _)
        exact (h1.trans h2').trans h105 : 41 * 2001 * ((k : ℝ) + 20) ≤ A_big).trans
      (hA_le_N _ (by dsimp only [α]; linarith))
    refine h1.trans ?_
    calc 41 * ((k : ℝ) + 20) * (2001 * N ^ ((1:ℝ)/5 - ε))
        = (41 * 2001 * ((k : ℝ) + 20)) * N ^ ((1:ℝ)/5 - ε) := by ring
      _ ≤ N ^ ((1:ℝ)/5) * N ^ ((1:ℝ)/5 - ε) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = N ^ ((2:ℝ)/5 - ε) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ 3 * N ^ ((2:ℝ)/5 - ε) := by linarith [show 0 ≤ N ^ ((2:ℝ)/5 - ε) by positivity]
  have hD0_tail : 72 * M / N ^ ((1:ℝ)/5) ≤ (D0 : ℝ) / 4 := by
    have h1 : 72 * M / N ^ ((1:ℝ)/5) ≤ 72 * N ^ ((1:ℝ)/5 - ε) := by
      rw [div_le_iff₀ (by positivity)]
      calc 72 * M ≤ 72 * N ^ ((2:ℝ)/5 - ε) := by linarith
        _ = 72 * N ^ ((1:ℝ)/5 - ε) * N ^ ((1:ℝ)/5) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    linarith [show 0 ≤ N ^ ((1:ℝ)/5 - ε) by positivity]
  have hD0_ge_k : k + 2000 ≤ D0 := by
    have h1 : (k : ℝ) + 2000 ≤ N ^ ((1:ℝ)/5 - ε) :=
      (by
        have h100 := h2k_le_A 100 (by norm_num) (by norm_num)
        have ha : (k : ℝ) + 2000 ≤ 100 * 1 * 1 * ((k : ℝ) + 20) ^ 2 := by nlinarith
        have hb' : (100 : ℝ) * 1 * 1 * ((k : ℝ) + 20) ^ 2 ≤
            100 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left h2k_ge1 (by norm_num)) hB1_ge1 zero_le_one (by positivity))
            (sq_nonneg _)
        exact (ha.trans hb').trans h100 :
        (k : ℝ) + 2000 ≤ A_big).trans (hA_le_N _ (by dsimp only [α]; linarith))
    have : ((k + 2000 : ℕ) : ℝ) ≤ (D0 : ℝ) := by push_cast; linarith [show (0:ℝ) ≤ N ^ ((1:ℝ)/5 - ε) by positivity]
    exact_mod_cast this
  have hN_eps_ge : 10 ^ 5 * (2 : ℝ) ^ (k + 8) * B1 * ((k : ℝ) + 20) ^ 2 ≤ N ^ α :=
    (h2k_le_A (10 ^ 5) (by norm_num) (by norm_num)).trans hN_α
  exact ⟨hε0, hε1, hε_le_20, hδ0_pos, hδ0_le, hδ_pos, hδ, hε_lt_δ, hm_mom_pos, hm_mom_eps, hm_mom_le,
    hCm_ge1, hCm_le, hK_eps, hK_ζ, hM_le, hM_lo, hM_ge1000, hD0_ge, hD0_le, hQ_ge, hD0_tail,
    hD0_ge_k, hN_eps_ge, fun c β hc0 hc1 hβ => (hconst_le_A c hc0 hc1).trans (hA_le_N β hβ),
    fun c β hc0 hc1 hβ => (h2k_le_A c hc0 hc1).trans (hA_le_N β hβ), hN_α⟩

/-- Good deterministic properties extracted from the probabilistic choice of `ω`. -/
structure GoodOmegaProps (K k : ℕ) (ε δ : ℝ) (ω : BlkIdx K → Bool) : Prop where
  hgood1 : (MBlk K ε : ℝ) / 4 < ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0
  hgood2 : |∑ e : BlkIdx K, etaE (qBlk K ε) e ω| < (MBlk K ε : ℝ) / 5
  hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω| <
      (1 / 10 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/5)
  hgood4 : ∀ ij ∈ Finset.range (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ + 1) ×ˢ
      Finset.range (2 * ⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ + 1),
    ‖∑ e : BlkIdx K, ((etaE (qBlk K ε) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^
      (-((((1 / 5 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ : ℝ)) : ℝ) : ℂ) +
        ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤
      (1 / 2 : ℝ) ^ (k + 5)
  hgood5 : ∀ l ∈ Finset.Ico 1 (D0Blk K ε), ∀ r ∈ Finset.range (D0Blk K ε - l),
    |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      (((K ^ 2 : ℕ) : ℝ) ^ (-(l : ℝ) / 5) * ((∏ e ∈ J, sgnBlk K e) *
        (((K ^ 2 : ℕ) : ℝ) ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
        elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r)) *
      ∏ e ∈ J, etaE (qBlk K ε) e ω| ≤ ((K ^ 2 : ℕ) : ℝ) ^ (-(ε / 40) * ((l + r : ℕ) : ℝ))
  hgood6 : ∀ l ∈ Finset.Ico 1 (D0Blk K ε), ∀ r ∈ Finset.range (D0Blk K ε - l),
    ∀ n ∈ Finset.Icc 1 ⌊((K ^ 2 : ℕ) : ℝ) ^ (2 * (l + r))⌋₊,
    |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      ((n : ℝ) ^ (-(1:ℝ)/5) * (∏ e ∈ J, sgnBlk K e) *
        R_EJ (mBlk K) (sgnBlk K) (qBlk K ε) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
      ∏ e ∈ J, etaE (qBlk K ε) e ω| ≤ ((K ^ 2 : ℕ) : ℝ) ^ (-(ε / 40) * ((l + r : ℕ) : ℝ))
  hcard_ω : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * (MBlk K ε : ℝ)


end BN02
end
