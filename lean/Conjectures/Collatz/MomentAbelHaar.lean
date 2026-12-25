import Mathlib

namespace MomentAbelHaarAux

open Filter Topology Finset

private lemma c_pos {C : ℕ → ℝ} {L : ℝ} (hL : 1 ≤ L) (hClow : ∀ n, L ^ n ≤ C n) (n : ℕ) :
    0 < C n := by
  have h1 : (0 : ℝ) < L ^ n := pow_pos (by linarith) n
  linarith [hClow n]

private lemma summable_geom_C {C : ℕ → ℝ} {L z : ℝ}
    (hL : 1 ≤ L) (hClow : ∀ n, L ^ n ≤ C n)
    (hlog : Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) atTop (nhds (Real.log L)))
    (hz0 : 0 < z) (hzL : z < 1 / L) :
    Summable (fun s : ℕ => z ^ s * C s) := by
  have hLpos : 0 < L := by linarith
  have hzL_lt : z * L < 1 := by
    have := mul_lt_mul_of_pos_right hzL hLpos
    rwa [div_mul_cancel₀ _ hLpos.ne'] at this
  have hinv : L < 1 / z := (lt_div_iff₀ hz0).mpr (by linarith)
  set r : ℝ := (L + 1 / z) / 2
  have hLr : L < r := by dsimp [r]; linarith
  have hrpos : 0 < r := by linarith
  have hrz : z * r < 1 := by
    have hrlt : r < 1 / z := by dsimp [r]; linarith
    have := mul_lt_mul_of_pos_left hrlt hz0
    rwa [mul_div_cancel₀ _ hz0.ne'] at this
  have hlog_lt : Real.log L < Real.log r := Real.log_lt_log hLpos hLr
  have hev : ∀ᶠ n : ℕ in atTop, Real.log (C n) / (n : ℝ) < Real.log r :=
    hlog.eventually (gt_mem_nhds hlog_lt)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  set M : ℕ := max N 1
  have hbound : ∀ s : ℕ, z ^ (s + M) * C (s + M) ≤ (z * r) ^ (s + M) := by
    intro s
    have hm1 : 1 ≤ s + M := le_trans (le_max_right N 1) (Nat.le_add_left M s)
    have hmn : N ≤ s + M := le_trans (le_max_left N 1) (Nat.le_add_left M s)
    have hnpos : (0 : ℝ) < ((s + M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := hN (s + M) hmn
    have hmul : Real.log (C (s + M)) < ((s + M : ℕ) : ℝ) * Real.log r := by
      linarith [(div_lt_iff₀ hnpos).mp hlt]
    have hlog_pow : Real.log (r ^ (s + M)) = ((s + M : ℕ) : ℝ) * Real.log r :=
      Real.log_pow r (s + M)
    have hC_le : C (s + M) ≤ r ^ (s + M) := by
      have h1 : Real.log (C (s + M)) ≤ Real.log (r ^ (s + M)) := by linarith
      exact (Real.log_le_log_iff (c_pos hL hClow (s + M)) (pow_pos hrpos _)).mp h1
    calc
      z ^ (s + M) * C (s + M) ≤ z ^ (s + M) * r ^ (s + M) :=
        mul_le_mul_of_nonneg_left hC_le (pow_nonneg hz0.le _)
      _ = (z * r) ^ (s + M) := (mul_pow z r (s + M)).symm
  have hsum_geom : Summable (fun s : ℕ => (z * r) ^ (s + M)) :=
    (summable_geometric_of_lt_one (mul_nonneg hz0.le hrpos.le) hrz).comp_injective
      (add_left_injective M)
  have hsum_shift : Summable (fun s : ℕ => z ^ (s + M) * C (s + M)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (pow_nonneg hz0.le _) (c_pos hL hClow _).le)
      hbound hsum_geom
  exact (summable_nat_add_iff M).mp hsum_shift

private lemma summable_geom_CK {C : ℕ → ℝ} {f : ℕ → ℝ} {L z : ℝ}
    (hL : 1 ≤ L) (hClow : ∀ n, L ^ n ≤ C n)
    (hsumC : Summable (fun s : ℕ => z ^ s * C s))
    (hz0 : 0 < z) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    Summable (fun s : ℕ => z ^ s * C s * f s) := by
  refine Summable.of_nonneg_of_le ?_ ?_ hsumC
  · intro s
    exact mul_nonneg (mul_nonneg (pow_nonneg hz0.le _) (c_pos hL hClow s).le) (hf s).1
  · intro s
    have hnn : 0 ≤ z ^ s * C s := mul_nonneg (pow_nonneg hz0.le _) (c_pos hL hClow s).le
    calc
      z ^ s * C s * f s ≤ z ^ s * C s * 1 := mul_le_mul_of_nonneg_left (hf s).2 hnn
      _ = z ^ s * C s := mul_one _

private lemma d_ge_inv {C : ℕ → ℝ} {L z : ℝ}
    (hL : 1 ≤ L) (hClow : ∀ n, L ^ n ≤ C n)
    (hsumC : Summable (fun s : ℕ => z ^ s * C s))
    (hz0 : 0 < z) (hzL : z < 1 / L) :
    (1 - z * L)⁻¹ ≤ ∑' s : ℕ, z ^ s * C s := by
  have hLpos : 0 < L := by linarith
  have hzL_lt : z * L < 1 := by
    have := mul_lt_mul_of_pos_right hzL hLpos
    rwa [div_mul_cancel₀ _ hLpos.ne'] at this
  have hsg : Summable (fun s : ℕ => (z * L) ^ s) :=
    summable_geometric_of_lt_one (mul_nonneg hz0.le hLpos.le) hzL_lt
  rw [← tsum_geometric_of_lt_one (mul_nonneg hz0.le hLpos.le) hzL_lt]
  refine hsg.tsum_le_tsum (fun s => ?_) hsumC
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hClow s) (pow_nonneg hz0.le s)

private lemma cauchy_bound {C : ℕ → ℝ} {z : ℝ}
    (hC0 : C 0 = 1) (hCmono : Monotone C)
    (hsumC : Summable (fun s : ℕ => z ^ s * C s))
    (hz0 : 0 < z) (hz1 : z < 1) :
    Summable (fun s : ℕ => z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1))) ∧
    (∑' s : ℕ, z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1))) ≤
      Real.sqrt (1 - z) * (∑' s : ℕ, z ^ s * C s) := by
  have hCnn : ∀ n, 0 ≤ C n := fun n => by linarith [hC0, hCmono (Nat.zero_le n)]
  have hDnn : 0 ≤ ∑' s : ℕ, z ^ s * C s :=
    tsum_nonneg fun s => mul_nonneg (pow_nonneg hz0.le s) (hCnn s)
  have hsum_shift : Summable (fun s : ℕ => z ^ (s + 1) * C (s + 1)) :=
    (summable_nat_add_iff 1).mpr hsumC
  have hsum_zC : Summable (fun s : ℕ => z ^ (s + 1) * C s) := by
    have h1 : (fun s : ℕ => z ^ (s + 1) * C s) = (fun s : ℕ => z * (z ^ s * C s)) := by
      ext s; rw [pow_succ]; ring
    rw [h1]
    exact hsumC.mul_left z
  have hsum_diff : Summable (fun s : ℕ => z ^ (s + 1) * (C (s + 1) - C s)) := by
    have h1 : (fun s : ℕ => z ^ (s + 1) * (C (s + 1) - C s)) =
        (fun s : ℕ => z ^ (s + 1) * C (s + 1) - z ^ (s + 1) * C s) := by
      ext s; ring
    rw [h1]
    exact hsum_shift.sub hsum_zC
  have hsum_sqrt : Summable (fun s : ℕ => z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1))) := by
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg (pow_nonneg hz0.le _) (Real.sqrt_nonneg _))
      (fun s => ?_) hsum_shift
    have hdiff_le : C (s + 1) - C s ≤ C (s + 1) := by linarith [hCnn s]
    have hdiff_nn : 0 ≤ C (s + 1) - C s := sub_nonneg.mpr (hCmono (Nat.le_succ s))
    have hsq : (C (s + 1) - C s) * C (s + 1) ≤ C (s + 1) * C (s + 1) :=
      mul_le_mul_of_nonneg_right hdiff_le (hCnn (s + 1))
    have hrt : Real.sqrt ((C (s + 1) - C s) * C (s + 1)) ≤ C (s + 1) := by
      calc
        Real.sqrt ((C (s + 1) - C s) * C (s + 1))
            ≤ Real.sqrt (C (s + 1) * C (s + 1)) := Real.sqrt_le_sqrt hsq
        _ = C (s + 1) := Real.sqrt_mul_self (hCnn (s + 1))
    exact mul_le_mul_of_nonneg_left hrt (pow_nonneg hz0.le _)
  refine ⟨hsum_sqrt, ?_⟩
  have hshift_eq : (∑' s : ℕ, z ^ (s + 1) * C (s + 1)) = (∑' s : ℕ, z ^ s * C s) - 1 := by
    have h1 := hsumC.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, one_mul, hC0] at h1
    linarith
  have hdiff_eq : (∑' s : ℕ, z ^ (s + 1) * (C (s + 1) - C s)) =
      (1 - z) * (∑' s : ℕ, z ^ s * C s) - 1 := by
    have h1 : (fun s : ℕ => z ^ (s + 1) * (C (s + 1) - C s)) =
        (fun s : ℕ => z ^ (s + 1) * C (s + 1) - z * (z ^ s * C s)) := by
      ext s; rw [pow_succ]; ring
    rw [h1, hsum_shift.tsum_sub (hsumC.mul_left z), hshift_eq, tsum_mul_left]
    ring
  have hpartial : ∀ M : ℕ,
      (∑ s ∈ range M, z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1))) ≤
        Real.sqrt (1 - z) * (∑' s : ℕ, z ^ s * C s) := by
    intro M
    let u : ℕ → ℝ := fun s => Real.sqrt (z ^ (s + 1) * (C (s + 1) - C s))
    let v : ℕ → ℝ := fun s => Real.sqrt (z ^ (s + 1) * C (s + 1))
    have huv : ∀ s, z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1)) = u s * v s := by
      intro s
      have hzp : 0 ≤ z ^ (s + 1) := pow_nonneg hz0.le _
      have hdn : 0 ≤ C (s + 1) - C s := sub_nonneg.mpr (hCmono (Nat.le_succ s))
      dsimp [u, v]
      rw [← Real.sqrt_mul (mul_nonneg hzp hdn)]
      have heq : z ^ (s + 1) * (C (s + 1) - C s) * (z ^ (s + 1) * C (s + 1)) =
          (z ^ (s + 1) * z ^ (s + 1)) * ((C (s + 1) - C s) * C (s + 1)) := by ring
      rw [heq, Real.sqrt_mul (mul_nonneg hzp hzp), Real.sqrt_mul_self hzp]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range M) u v
    have hu2 : ∑ s ∈ range M, u s ^ 2 ≤ (1 - z) * (∑' s : ℕ, z ^ s * C s) := by
      have hterm : ∀ s, u s ^ 2 = z ^ (s + 1) * (C (s + 1) - C s) := fun s =>
        Real.sq_sqrt (mul_nonneg (pow_nonneg hz0.le _) (sub_nonneg.mpr (hCmono (Nat.le_succ s))))
      simp_rw [hterm]
      have hle := hsum_diff.sum_le_tsum (range M) (fun s _ =>
        mul_nonneg (pow_nonneg hz0.le _) (sub_nonneg.mpr (hCmono (Nat.le_succ s))))
      linarith [hdiff_eq]
    have hv2 : ∑ s ∈ range M, v s ^ 2 ≤ ∑' s : ℕ, z ^ s * C s := by
      have hterm : ∀ s, v s ^ 2 = z ^ (s + 1) * C (s + 1) := fun s =>
        Real.sq_sqrt (mul_nonneg (pow_nonneg hz0.le _) (hCnn (s + 1)))
      simp_rw [hterm]
      have hle := hsum_shift.sum_le_tsum (range M) (fun s _ =>
        mul_nonneg (pow_nonneg hz0.le _) (hCnn (s + 1)))
      linarith [hshift_eq]
    have hprod_le : (∑ s ∈ range M, u s * v s) ^ 2 ≤
        (Real.sqrt (1 - z) * (∑' s : ℕ, z ^ s * C s)) ^ 2 := by
      have h1 : (∑ s ∈ range M, u s ^ 2) * (∑ s ∈ range M, v s ^ 2) ≤
          ((1 - z) * (∑' s : ℕ, z ^ s * C s)) * (∑' s : ℕ, z ^ s * C s) :=
        mul_le_mul hu2 hv2 (Finset.sum_nonneg fun s _ => sq_nonneg (v s))
          (mul_nonneg (by linarith) hDnn)
      have h2 : ((1 - z) * (∑' s : ℕ, z ^ s * C s)) * (∑' s : ℕ, z ^ s * C s) =
          (Real.sqrt (1 - z) * (∑' s : ℕ, z ^ s * C s)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        ring
      linarith
    have hsum_nn : 0 ≤ ∑ s ∈ range M, u s * v s :=
      Finset.sum_nonneg fun s _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ Real.sqrt (1 - z) * (∑' s : ℕ, z ^ s * C s) :=
      mul_nonneg (Real.sqrt_nonneg _) hDnn
    simp_rw [huv]
    nlinarith
  exact le_of_tendsto hsum_sqrt.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)

private lemma abel_transfer_fixed_h {C x : ℕ → ℝ} {W : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {L : ℝ}
    (h : ℕ) (hh : 0 < h) (hL : 1 < L)
    (hClow : ∀ n, L ^ n ≤ C n)
    (hx : ∀ i, 0 < x i ∧ x i < 1 / L)
    (hx_lim : Tendsto x atTop (nhds (1 / L)))
    (hsumC : ∀ i, Summable (fun s : ℕ => x i ^ s * C s))
    (_hWnn : ∀ k < 3 ^ h, 0 ≤ W k)
    (hK : ∀ s k, k < 3 ^ h → 0 ≤ K s k ∧ K s k ≤ 1)
    (hK0 : ∀ s, K s 0 = 1)
    (hrec : ∀ s, C (s + h) - C (s + h - 1) ≤ C s * ∑ k ∈ range (3 ^ h), W k * K s k)
    (hzero : ∀ k, 0 < k → k < 3 ^ h →
      Tendsto (fun i => (∑' s : ℕ, x i ^ s * C s * K s k) / (∑' s : ℕ, x i ^ s * C s))
        atTop (nhds 0)) :
    (1 - 1 / L) * L ^ h ≤ W 0 := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := hL.le
  set M : ℝ := ∑ n ∈ range h, C n
  have hstep : ∀ i : ℕ,
      (1 - x i) / x i ^ h - M * (1 - x i * L) / x i ^ h ≤
        ∑ k ∈ range (3 ^ h),
          W k * ((∑' s : ℕ, x i ^ s * C s * K s k) / (∑' s : ℕ, x i ^ s * C s)) := by
    intro i
    set z : ℝ := x i
    have hz0 : 0 < z := (hx i).1
    have hzL : z < 1 / L := (hx i).2
    have hz1 : z < 1 := lt_of_lt_of_le hzL (by rw [div_le_one hLpos]; exact hL1)
    have hzL_lt : z * L < 1 := by
      have := mul_lt_mul_of_pos_right hzL hLpos
      rwa [div_mul_cancel₀ _ hLpos.ne'] at this
    set D : ℝ := ∑' s : ℕ, z ^ s * C s
    have hDge : (1 - z * L)⁻¹ ≤ D := d_ge_inv hL1 hClow (hsumC i) hz0 hzL
    have hDpos : 0 < D := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hDge
    have hsum_h : Summable (fun s : ℕ => z ^ (s + h) * C (s + h)) :=
      (summable_nat_add_iff h).mpr (hsumC i)
    have hsum_h1 : Summable (fun s : ℕ => z ^ (s + (h - 1)) * C (s + (h - 1))) :=
      (summable_nat_add_iff (h - 1)).mpr (hsumC i)
    have hsum_lhs : Summable (fun s : ℕ => z ^ (s + h) * (C (s + h) - C (s + h - 1))) := by
      have heq : (fun s : ℕ => z ^ (s + h) * (C (s + h) - C (s + h - 1))) =
          (fun s : ℕ => z ^ (s + h) * C (s + h) - z * (z ^ (s + (h - 1)) * C (s + (h - 1)))) := by
        ext s
        have hsub : s + h - 1 = s + (h - 1) := by omega
        have hp : z ^ (s + h) = z * z ^ (s + (h - 1)) := by
          rw [← pow_succ', show s + (h - 1) + 1 = s + h by omega]
        rw [hsub, mul_sub]
        congr 1
        rw [hp, mul_assoc]
      rw [heq]
      exact hsum_h.sub (hsum_h1.mul_left z)
    have hsum_k : ∀ k ∈ range (3 ^ h), Summable (fun s : ℕ => z ^ s * C s * K s k) := fun k hk =>
      summable_geom_CK hL1 hClow (hsumC i) hz0 (fun s => hK s k (mem_range.mp hk))
    have hsum_rhs : Summable (fun s : ℕ =>
        z ^ (s + h) * (C s * ∑ k ∈ range (3 ^ h), W k * K s k)) := by
      have heq : (fun s : ℕ => z ^ (s + h) * (C s * ∑ k ∈ range (3 ^ h), W k * K s k)) =
          (fun s : ℕ => ∑ k ∈ range (3 ^ h), (z ^ h * W k) * (z ^ s * C s * K s k)) := by
        ext s
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add]
        ring
      rw [heq]
      exact summable_sum fun k hk => (hsum_k k hk).mul_left (z ^ h * W k)
    have htsum_le : (∑' s : ℕ, z ^ (s + h) * (C (s + h) - C (s + h - 1))) ≤
        ∑' s : ℕ, z ^ (s + h) * (C s * ∑ k ∈ range (3 ^ h), W k * K s k) :=
      hsum_lhs.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hrec s) (pow_nonneg hz0.le _))
        hsum_rhs
    have hlhs_ge : (1 - z) * D - M ≤ ∑' s : ℕ, z ^ (s + h) * (C (s + h) - C (s + h - 1)) := by
      have heq : (fun s : ℕ => z ^ (s + h) * (C (s + h) - C (s + h - 1))) =
          (fun s : ℕ => z ^ (s + h) * C (s + h) - z * (z ^ (s + (h - 1)) * C (s + (h - 1)))) := by
        ext s
        have hsub : s + h - 1 = s + (h - 1) := by omega
        have hp : z ^ (s + h) = z * z ^ (s + (h - 1)) := by
          rw [← pow_succ', show s + (h - 1) + 1 = s + h by omega]
        rw [hsub, mul_sub]
        congr 1
        rw [hp, mul_assoc]
      rw [heq, hsum_h.tsum_sub (hsum_h1.mul_left z), tsum_mul_left]
      have h1 := (hsumC i).sum_add_tsum_nat_add h
      have h2 := (hsumC i).sum_add_tsum_nat_add (h - 1)
      have hsum_le_M : ∑ n ∈ range h, z ^ n * C n ≤ M := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hzp : z ^ n ≤ 1 := pow_le_one₀ hz0.le hz1.le
        have hcp : 0 ≤ C n := (c_pos hL1 hClow n).le
        nlinarith
      have hsum_nn : 0 ≤ ∑ n ∈ range (h - 1), z ^ n * C n :=
        Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hz0.le n) (c_pos hL1 hClow n).le
      have hzsum_nn : 0 ≤ z * ∑ n ∈ range (h - 1), z ^ n * C n := mul_nonneg hz0.le hsum_nn
      have hz2 : z * (∑ n ∈ range (h - 1), z ^ n * C n) +
          z * (∑' s : ℕ, z ^ (s + (h - 1)) * C (s + (h - 1))) = z * D := by
        rw [← mul_add]
        exact congrArg (z * ·) h2
      dsimp [D, z] at h1 hz2 hsum_le_M hzsum_nn ⊢
      linarith
    have hrhs_eq : (∑' s : ℕ, z ^ (s + h) * (C s * ∑ k ∈ range (3 ^ h), W k * K s k)) =
        z ^ h * ∑ k ∈ range (3 ^ h), W k * (∑' s : ℕ, z ^ s * C s * K s k) := by
      have heq : (fun s : ℕ => z ^ (s + h) * (C s * ∑ k ∈ range (3 ^ h), W k * K s k)) =
          (fun s : ℕ => ∑ k ∈ range (3 ^ h), (z ^ h * W k) * (z ^ s * C s * K s k)) := by
        ext s
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add]
        ring
      rw [heq, Summable.tsum_finsetSum (fun k hk => (hsum_k k hk).mul_left (z ^ h * W k)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      ring
    have hcomb : (1 - z) * D - M ≤ z ^ h * ∑ k ∈ range (3 ^ h), W k * (∑' s : ℕ, z ^ s * C s * K s k) := by
      linarith [hlhs_ge, htsum_le, hrhs_eq]
    have hzhD_pos : 0 < z ^ h * D := mul_pos (pow_pos hz0 h) hDpos
    have hdiv := div_le_div_of_nonneg_right hcomb hzhD_pos.le
    have hMnn : 0 ≤ M := Finset.sum_nonneg fun n _ => (c_pos hL1 hClow n).le
    have h1zL : 0 < 1 - z * L := by linarith
    have hinv_le : 1 / D ≤ 1 - z * L := by
      rw [one_div]
      exact (inv_le_comm₀ h1zL hDpos).mp hDge
    have hM_bound : M / (z ^ h * D) ≤ M * (1 - z * L) / z ^ h := by
      have h1 : M / (z ^ h * D) = (M / z ^ h) * (1 / D) := by ring
      have h2 : M * (1 - z * L) / z ^ h = (M / z ^ h) * (1 - z * L) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hinv_le (div_nonneg hMnn (pow_nonneg hz0.le h))
    have hlhs_simp : ((1 - z) * D - M) / (z ^ h * D) = (1 - z) / z ^ h - M / (z ^ h * D) := by
      field_simp [hDpos.ne', (pow_pos hz0 h).ne']
    have hrhs_simp : (z ^ h * ∑ k ∈ range (3 ^ h), W k * (∑' s : ℕ, z ^ s * C s * K s k)) /
        (z ^ h * D) = ∑ k ∈ range (3 ^ h), W k * ((∑' s : ℕ, z ^ s * C s * K s k) / D) := by
      rw [mul_div_mul_left _ _ (pow_pos hz0 h).ne', Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    linarith
  have hlim_lhs : Tendsto (fun i : ℕ => (1 - x i) / x i ^ h - M * (1 - x i * L) / x i ^ h)
      atTop (nhds ((1 - 1 / L) * L ^ h)) := by
    have hxh : Tendsto (fun i : ℕ => x i ^ h) atTop (nhds ((1 / L) ^ h)) :=
      hx_lim.pow h
    have hxh_ne : (1 / L) ^ h ≠ 0 := (pow_pos (div_pos one_pos hLpos) h).ne'
    have h1 : Tendsto (fun i : ℕ => (1 - x i) / x i ^ h) atTop (nhds ((1 - 1 / L) / (1 / L) ^ h)) :=
      (tendsto_const_nhds.sub hx_lim).div hxh hxh_ne
    have h2 : Tendsto (fun i : ℕ => M * (1 - x i * L) / x i ^ h) atTop
        (nhds (M * (1 - (1 / L) * L) / (1 / L) ^ h)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hx_lim.mul tendsto_const_nhds))).div hxh hxh_ne
    have hlim_eq : (1 - 1 / L) / (1 / L) ^ h - M * (1 - (1 / L) * L) / (1 / L) ^ h =
        (1 - 1 / L) * L ^ h := by
      have h1L : (1 / L) * L = 1 := div_mul_cancel₀ 1 hLpos.ne'
      rw [h1L, sub_self, mul_zero, zero_div, sub_zero, one_div, inv_pow, div_inv_eq_mul]
    rw [← hlim_eq]
    exact h1.sub h2
  have hlim_rhs : Tendsto (fun i : ℕ =>
      ∑ k ∈ range (3 ^ h),
        W k * ((∑' s : ℕ, x i ^ s * C s * K s k) / (∑' s : ℕ, x i ^ s * C s)))
      atTop (nhds (W 0)) := by
    have hterm : ∀ k ∈ range (3 ^ h),
        Tendsto (fun i : ℕ =>
          W k * ((∑' s : ℕ, x i ^ s * C s * K s k) / (∑' s : ℕ, x i ^ s * C s)))
        atTop (nhds (if k = 0 then W 0 else 0)) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        have heq : (fun i : ℕ => W 0 * ((∑' s : ℕ, x i ^ s * C s * K s 0) /
            (∑' s : ℕ, x i ^ s * C s))) = fun _ => W 0 := by
          ext i
          have hDpos : 0 < ∑' s : ℕ, x i ^ s * C s :=
            lt_of_lt_of_le (inv_pos.mpr (by
              have := mul_lt_mul_of_pos_right (hx i).2 hLpos
              rw [div_mul_cancel₀ _ hLpos.ne'] at this
              linarith)) (d_ge_inv hL1 hClow (hsumC i) (hx i).1 (hx i).2)
          simp_rw [hK0, mul_one]
          rw [div_self hDpos.ne', mul_one]
        rw [heq]
        exact tendsto_const_nhds
      · simp only [hk0, ↓reduceIte]
        have h0 := hzero k (Nat.pos_of_ne_zero hk0) (mem_range.mp hk)
        simpa using h0.const_mul (W k)
    have hsum_lim_gen : ∀ t : Finset ℕ, t ⊆ range (3 ^ h) →
        Tendsto (fun i : ℕ =>
          ∑ k ∈ t,
            W k * ((∑' s : ℕ, x i ^ s * C s * K s k) / (∑' s : ℕ, x i ^ s * C s)))
          atTop (nhds (∑ k ∈ t, if k = 0 then W 0 else 0)) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a s ha ih =>
        intro hsub
        simp only [Finset.sum_insert ha]
        exact (hterm a (hsub (mem_insert_self a s))).add
          (ih (fun k hk => hsub (mem_insert_of_mem hk)))
    have hsum_lim := hsum_lim_gen (range (3 ^ h)) Subset.rfl
    have h0mem : 0 ∈ range (3 ^ h) := mem_range.mpr (pow_pos (by norm_num) h)
    have hval : (∑ k ∈ range (3 ^ h), if k = 0 then W 0 else 0) = W 0 := by
      rw [Finset.sum_ite_eq' (range (3 ^ h)) 0 (fun _ => W 0)]
      simp [h0mem]
    rwa [hval] at hsum_lim
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)

end MomentAbelHaarAux

theorem Conjectures.Collatz.MomentAbelHaar : (by
  classical
  exact ∀ (C x : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ)
      (L σ B : ℝ), 1 ≤ L → C 0 = 1 → Monotone C → (∀ s j, C (s + j) ≤ C s * C j) →
      (∀ n, L ^ n ≤ C n) →
      Filter.Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) Filter.atTop (nhds (Real.log L)) →
      0 < σ → σ < 1 → 0 < B →
      (∀ h k : ℕ, 0 < h → k < 3 ^ h → 0 ≤ W h k ∧ W h k ≤ B * σ ^ h) →
      (∀ s h k : ℕ, k < 3 ^ h → 0 ≤ K s h k ∧ K s h k ≤ 1) →
      (∀ s h : ℕ, 0 < h → C (s + h) - C (s + h - 1) ≤
        C s * ∑ k ∈ Finset.range (3 ^ h), W h k * K s h k) →
      (∀ s h, K s h 0 = 1) →
      (∀ h k : ℕ, 0 < k → k < 3 ^ h → ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
        ∀ s, C (s + 1) * K (s + 1) h k ≤ a * C s * K s h k +
          Real.sqrt ((C (s + 1) - C s) * C (s + 1))) →
      (∀ i, 0 < x i ∧ x i < 1 / L) →
      Filter.Tendsto x Filter.atTop (nhds (1 / L)) →
      (L = 1 ↔ (∀ h k : ℕ, 0 < k → k < 3 ^ h →
        Filter.Tendsto (fun i => (∑' s : ℕ, x i ^ s * C s * K s h k) /
          (∑' s : ℕ, x i ^ s * C s)) Filter.atTop (nhds 0)))) := by
  intro C x W K L σ B hL hC0 hCmono _hCsub hClow hlog hσ0 hσ1 hB hW hK hrec hK0 htwist hx hx_lim
  have hsumC : ∀ i, Summable (fun s : ℕ => x i ^ s * C s) := fun i =>
    MomentAbelHaarAux.summable_geom_C hL hClow hlog (hx i).1 (hx i).2
  constructor
  · intro hL1 h k hk0 hkh
    subst hL1
    obtain ⟨a, ha0, ha1, hstep_a⟩ := htwist h k hk0 hkh
    have hx_lim1 : Filter.Tendsto x Filter.atTop (nhds 1) := by simpa using hx_lim
    have hlow : ∀ i : ℕ,
        0 ≤ (∑' s : ℕ, x i ^ s * C s * K s h k) / (∑' s : ℕ, x i ^ s * C s) := by
      intro i
      have hnum : 0 ≤ ∑' s : ℕ, x i ^ s * C s * K s h k :=
        tsum_nonneg fun s => mul_nonneg (mul_nonneg (pow_nonneg (hx i).1.le s)
          (MomentAbelHaarAux.c_pos hL hClow s).le) (hK s h k hkh).1
      have hden : 0 ≤ ∑' s : ℕ, x i ^ s * C s :=
        tsum_nonneg fun s => mul_nonneg (pow_nonneg (hx i).1.le s)
          (MomentAbelHaarAux.c_pos hL hClow s).le
      exact div_nonneg hnum hden
    have hhigh : ∀ i : ℕ,
        (∑' s : ℕ, x i ^ s * C s * K s h k) / (∑' s : ℕ, x i ^ s * C s) ≤
          ((1 - x i) + Real.sqrt (1 - x i)) / (1 - a) := by
      intro i
      set z : ℝ := x i
      have hz0 : 0 < z := (hx i).1
      have hz1 : z < 1 := by simpa using (hx i).2
      set D : ℝ := ∑' s : ℕ, z ^ s * C s
      set N : ℝ := ∑' s : ℕ, z ^ s * C s * K s h k
      have hDge : (1 - z)⁻¹ ≤ D := by
        simpa using MomentAbelHaarAux.d_ge_inv hL hClow (hsumC i) hz0 (hx i).2
      have hDpos : 0 < D := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hDge
      have hNnn : 0 ≤ N := tsum_nonneg fun s => mul_nonneg (mul_nonneg (pow_nonneg hz0.le s)
        (MomentAbelHaarAux.c_pos hL hClow s).le) (hK s h k hkh).1
      have hsumCK : Summable (fun s : ℕ => z ^ s * C s * K s h k) :=
        MomentAbelHaarAux.summable_geom_CK hL hClow (hsumC i) hz0 (fun s => hK s h k hkh)
      have hsumCK_shift : Summable (fun s : ℕ => z ^ (s + 1) * C (s + 1) * K (s + 1) h k) :=
        (summable_nat_add_iff 1).mpr hsumCK
      obtain ⟨hsum_rt, hrt_le⟩ := MomentAbelHaarAux.cauchy_bound hC0 hCmono (hsumC i) hz0 hz1
      have hsum_rhs : Summable (fun s : ℕ =>
          (a * z) * (z ^ s * C s * K s h k) +
            z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1))) :=
        (hsumCK.mul_left (a * z)).add hsum_rt
      have htsum := hsumCK_shift.tsum_le_tsum (fun s => by
        have h1 := mul_le_mul_of_nonneg_left (hstep_a s) (pow_nonneg hz0.le (s + 1))
        calc
          z ^ (s + 1) * C (s + 1) * K (s + 1) h k
              = z ^ (s + 1) * (C (s + 1) * K (s + 1) h k) := by ring
          _ ≤ z ^ (s + 1) * (a * C s * K s h k +
                Real.sqrt ((C (s + 1) - C s) * C (s + 1))) := h1
          _ = (a * z) * (z ^ s * C s * K s h k) +
                z ^ (s + 1) * Real.sqrt ((C (s + 1) - C s) * C (s + 1)) := by
              rw [pow_succ]; ring) hsum_rhs
      have hshift_eq : (∑' s : ℕ, z ^ (s + 1) * C (s + 1) * K (s + 1) h k) = N - K 0 h k := by
        have h1 := hsumCK.sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one, pow_zero, one_mul, hC0] at h1
        dsimp [N]
        linarith
      rw [hshift_eq, (hsumCK.mul_left (a * z)).tsum_add hsum_rt, tsum_mul_left] at htsum
      have hK0le : K 0 h k ≤ 1 := (hK 0 h k hkh).2
      have haz_le : a * z * N ≤ a * N := by
        have haz : a * z ≤ a := by nlinarith
        exact mul_le_mul_of_nonneg_right haz hNnn
      have hmain : (1 - a) * N ≤ 1 + Real.sqrt (1 - z) * D := by
        dsimp [D, N, z] at *
        linarith
      have h1a : 0 < 1 - a := by linarith
      have h1z : 0 < 1 - z := by linarith
      have hinvD : 1 / D ≤ 1 - z := by
        rw [one_div]
        exact (inv_le_comm₀ h1z hDpos).mp hDge
      have hdiv := div_le_div_of_nonneg_right hmain (mul_pos h1a hDpos).le
      have hleft : (1 - a) * N / ((1 - a) * D) = N / D := mul_div_mul_left N D h1a.ne'
      have hright : (1 + Real.sqrt (1 - z) * D) / ((1 - a) * D) =
          (1 / D + Real.sqrt (1 - z)) / (1 - a) := by
        field_simp [h1a.ne', hDpos.ne']
      rw [hleft, hright] at hdiv
      have hstep2 : (1 / D + Real.sqrt (1 - z)) / (1 - a) ≤
          ((1 - z) + Real.sqrt (1 - z)) / (1 - a) :=
        div_le_div_of_nonneg_right (by linarith) h1a.le
      exact hdiv.trans hstep2
    have htop_lim : Filter.Tendsto (fun i : ℕ => ((1 - x i) + Real.sqrt (1 - x i)) / (1 - a))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun i : ℕ => 1 - x i) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim1
      have h2 : Filter.Tendsto (fun i : ℕ => Real.sqrt (1 - x i)) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
      have h3 : Filter.Tendsto (fun i : ℕ => ((1 - x i) + Real.sqrt (1 - x i)) / (1 - a))
          Filter.atTop (nhds ((0 + 0) / (1 - a))) :=
        (h1.add h2).div_const (1 - a)
      simpa using h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim hlow hhigh
  · intro hall
    by_contra hne
    have hLgt : 1 < L := lt_of_le_of_ne hL (Ne.symm hne)
    have hLpos : 0 < L := by linarith
    have hstep_h : ∀ h : ℕ, 0 < h → 1 - 1 / L ≤ B * (σ / L) ^ h := by
      intro h hh
      have htransfer := MomentAbelHaarAux.abel_transfer_fixed_h h hh hLgt hClow hx hx_lim hsumC
        (fun k hk => (hW h k hh hk).1)
        (fun s k hk => hK s h k hk)
        (fun s => hK0 s h)
        (fun s => hrec s h hh)
        (fun k hk0 hkh => hall h k hk0 hkh)
      have hW0 : W h 0 ≤ B * σ ^ h := (hW h 0 hh (pow_pos (by norm_num) h)).2
      have hcomb : (1 - 1 / L) * L ^ h ≤ B * σ ^ h := htransfer.trans hW0
      have hLh : 0 < L ^ h := pow_pos hLpos h
      have hdiv := div_le_div_of_nonneg_right hcomb hLh.le
      rw [mul_div_cancel_right₀ _ hLh.ne', mul_div_assoc, ← div_pow] at hdiv
      exact hdiv
    have hq_nn : 0 ≤ σ / L := div_nonneg hσ0.le hLpos.le
    have hq_lt : σ / L < 1 := (div_lt_one hLpos).mpr (lt_trans hσ1 hLgt)
    have hlim0 : Filter.Tendsto (fun h : ℕ => B * (σ / L) ^ h) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul B
    have hlim_le : 1 - 1 / L ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_
      exact Filter.eventually_atTop.mpr ⟨1, fun h hh => hstep_h h hh⟩
    have hpos : 0 < 1 - 1 / L := by
      have : 1 / L < 1 := (div_lt_one hLpos).mpr hLgt
      linarith
    linarith
