import Mathlib
import Conjectures.TriangleLogSaving.Cp01.PrimeSums

namespace Conjectures.TriangleLogSaving.Cp01

open Filter Topology

/-- 2D prime-triple count over a strip `n^{A1} < p ≤ n^{A2}` with
`q ∈ (n^{g1 (log p / log n)}, n^{g2 (log p / log n)}]`. -/
noncomputable def triRegion (n : ℕ) (A1 A2 : ℝ) (g1 g2 : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primesIn ((n : ℝ) ^ A1) ((n : ℝ) ^ A2),
    ∑ q ∈ primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
                    ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ)))),
      (primeCountI n (p * q) : ℝ)

private lemma affine_bounds {u v c m a : ℝ} (hua : u ≤ a) (hav : a ≤ v) :
    min (c + m * u) (c + m * v) ≤ c + m * a ∧ c + m * a ≤ max (c + m * u) (c + m * v) := by
  by_cases hm : 0 ≤ m
  · exact ⟨(min_le_left _ _).trans (by nlinarith), (le_max_right _ _).trans' (by nlinarith)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith), (le_max_left _ _).trans' (by nlinarith)⟩

private lemma gap_affine_bound {A1 A2 c2 m2 x : ℝ} (h1 : A1 ≤ x) (h2 : x ≤ A2) :
    min (1 - A1 - (c2 + m2 * A1)) (1 - A2 - (c2 + m2 * A2)) ≤ 1 - x - (c2 + m2 * x) := by
  have h := (affine_bounds h1 h2 (c := 1 - c2) (m := -(1 + m2))).1
  have e1 : 1 - c2 + -(1 + m2) * A1 = 1 - A1 - (c2 + m2 * A1) := by ring
  have e2 : 1 - c2 + -(1 + m2) * A2 = 1 - A2 - (c2 + m2 * A2) := by ring
  have ex : 1 - c2 + -(1 + m2) * x = 1 - x - (c2 + m2 * x) := by ring
  rwa [e1, e2, ex] at h

private lemma log_ratio_lip {b_lo gap_min x1 y1 x2 y2 : ℝ}
    (hb : 0 < b_lo) (hg : 0 < gap_min)
    (hy1 : b_lo / 2 ≤ y1) (hy2 : b_lo / 2 ≤ y2)
    (hd1 : gap_min / 2 ≤ 1 - x1 - y1) (hd2 : gap_min / 2 ≤ 1 - x2 - y2) :
    |Real.log (y1 / (1 - x1 - y1)) - Real.log (y2 / (1 - x2 - y2))| ≤
      (2 / b_lo) * |y1 - y2| + (2 / gap_min) * (|x1 - x2| + |y1 - y2|) := by
  have hlog_diff : ∀ {u v c : ℝ}, 0 < c → c ≤ u → c ≤ v → |Real.log u - Real.log v| ≤ (1 / c) * |u - v| := by
    intro u v c hc hu hv
    wlog hvu : v ≤ u generalizing u v
    · rw [abs_sub_comm, abs_sub_comm u v]; exact this hv hu (le_of_not_ge hvu)
    have hu_pos : 0 < u := lt_of_lt_of_le hc hu
    have hv_pos : 0 < v := lt_of_lt_of_le hc hv
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hvu)), abs_of_nonneg (sub_nonneg.mpr hvu),
      ← Real.log_div hu_pos.ne' hv_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    have h2 : u / v - 1 = (u - v) / v := by field_simp [hv_pos.ne']
    have h3 : (u - v) / v ≤ (u - v) / c := div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) hc hv
    linarith [show (1 / c) * (u - v) = (u - v) / c by ring]
  have hy1_pos : 0 < y1 := by linarith
  have hy2_pos : 0 < y2 := by linarith
  have hd1_pos : 0 < 1 - x1 - y1 := by linarith
  have hd2_pos : 0 < 1 - x2 - y2 := by linarith
  rw [Real.log_div hy1_pos.ne' hd1_pos.ne', Real.log_div hy2_pos.ne' hd2_pos.ne']
  have hrew : (Real.log y1 - Real.log (1 - x1 - y1)) - (Real.log y2 - Real.log (1 - x2 - y2)) =
      (Real.log y1 - Real.log y2) - (Real.log (1 - x1 - y1) - Real.log (1 - x2 - y2)) := by ring
  rw [hrew]
  have h1 := hlog_diff (by positivity : 0 < b_lo / 2) hy1 hy2
  have h2 := hlog_diff (by positivity : 0 < gap_min / 2) hd1 hd2
  have h3 : |(1 - x1 - y1) - (1 - x2 - y2)| ≤ |x1 - x2| + |y1 - y2| := by
    rw [show (1 - x1 - y1) - (1 - x2 - y2) = -(x1 - x2) - (y1 - y2) by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_neg])
  have htri := abs_sub (Real.log y1 - Real.log y2) (Real.log (1 - x1 - y1) - Real.log (1 - x2 - y2))
  have hc1 : 1 / (b_lo / 2) = 2 / b_lo := by ring
  have hc2 : 1 / (gap_min / 2) = 2 / gap_min := by ring
  rw [hc1] at h1; rw [hc2] at h2
  have h2' := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  linarith

/-- Partition a prime interval `primesIn (n^u) (n^v)` into `M` uniform exponent subintervals. -/
private lemma primesIn_partition_uniform {n M : ℕ} (hn : 2 ≤ n) (hM : 1 ≤ M) {u v : ℝ} (huv : u < v) :
    let g : ℕ → ℝ := fun k => u + (k : ℝ) * ((v - u) / (M : ℝ))
    ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => primesIn ((n : ℝ) ^ (g k)) ((n : ℝ) ^ (g (k + 1)))) ∧
    (Finset.range M).biUnion (fun k => primesIn ((n : ℝ) ^ (g k)) ((n : ℝ) ^ (g (k + 1)))) =
      primesIn ((n : ℝ) ^ u) ((n : ℝ) ^ v) := by
  intro g
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg0 : g 0 = u := by simp [g]
  have hgM : g M = v := by dsimp only [g]; field_simp [hM_pos.ne']; ring
  have hg_le : ∀ k ≤ M, u ≤ g k ∧ g k ≤ v := fun k hk => by
    dsimp only [g]
    have hstep : 0 < (v - u) / (M : ℝ) := div_pos (sub_pos.mpr huv) hM_pos
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) k, hstep]
    · have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k : ℝ) ≤ (M : ℝ)) hstep.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
  constructor
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (n : ℝ) ^ (g (i + 1)) ≤ (n : ℝ) ^ (g j) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        dsimp only [g]
        have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlt
        have hstep : 0 < (v - u) / (M : ℝ) := div_pos (sub_pos.mpr huv) hM_pos
        nlinarith only [hij', hstep]
      linarith only [hpi.2.2, hpj.2.1, hle]
    · have hle : (n : ℝ) ^ (g (j + 1)) ≤ (n : ℝ) ^ (g i) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        dsimp only [g]
        have hij' : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hgt
        have hstep : 0 < (v - u) / (M : ℝ) := div_pos (sub_pos.mpr huv) hM_pos
        nlinarith only [hij', hstep]
      linarith only [hpj.2.2, hpi.2.1, hle]
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_range,
      mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)]
    constructor
    · rintro ⟨k, hk, hp, hlo, hhi⟩
      have h1 : (n : ℝ) ^ u ≤ (n : ℝ) ^ (g k) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (hg_le k (by omega)).1
      have h2 : (n : ℝ) ^ (g (k + 1)) ≤ (n : ℝ) ^ v :=
        Real.rpow_le_rpow_of_exponent_le hn1 (hg_le (k + 1) (by omega)).2
      exact ⟨hp, lt_of_le_of_lt h1 hlo, hhi.trans h2⟩
    · rintro ⟨hp, hlo, hhi⟩
      have hne : ((Finset.range M).filter (fun k => (n : ℝ) ^ (g k) < (p : ℝ))).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hg0]⟩⟩
      let k := ((Finset.range M).filter (fun k => (n : ℝ) ^ (g k) < (p : ℝ))).max' hne
      have hk_mem := Finset.max'_mem _ hne
      rw [Finset.mem_filter, Finset.mem_range] at hk_mem
      refine ⟨k, hk_mem.1, hp, hk_mem.2, ?_⟩
      by_cases hkeq : k + 1 = M
      · rw [hkeq, hgM]; exact hhi
      · by_contra hgt
        push Not at hgt
        have hsucc : k + 1 ∈ (Finset.range M).filter (fun i => (n : ℝ) ^ (g i) < (p : ℝ)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
        have hle := Finset.le_max' _ (k + 1) hsucc
        omega

/-- Upper & lower grid comparison for a single 1D `b`-integral `∫_{a}^{b} dx / (x * (1 - c - x))`. -/
private lemma inner_grid_bounds {M : ℕ} (hM : 1 ≤ M) {c b_lo gap_min u v : ℝ}
    (hb : 0 < b_lo) (hg : 0 < gap_min) (_hg1 : gap_min ≤ 1)
    (hu_ge : b_lo ≤ u) (huv : u < v) (hv_hi : gap_min / 2 ≤ 1 - c - v) (hc0 : 0 ≤ c) :
    let g : ℕ → ℝ := fun k => u + (k : ℝ) * ((v - u) / (M : ℝ))
    let I := (Real.log (v / (1 - c - v)) - Real.log (u / (1 - c - u))) / (1 - c)
    (∑ k ∈ Finset.range M, (1 / (1 - c - g (k + 1))) * Real.log (g (k + 1) / g k)) ≤
      I + (2 / (gap_min * b_lo)) / (M : ℝ) ∧
    I - (2 / (gap_min * b_lo)) / (M : ℝ) ≤
      (∑ k ∈ Finset.range M, (1 / (1 - c - g k)) * Real.log (g (k + 1) / g k)) := by
  intro g I
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg0 : g 0 = u := by simp [g]
  have hgM : g M = v := by dsimp only [g]; field_simp [hM_pos.ne']; ring
  have hu_pos : 0 < u := lt_of_lt_of_le hb hu_ge
  have hv_lt : v < 1 - c := by linarith
  have hinner : ∫ x in u..v, (1 : ℝ) / (x * (1 - c - x)) = I :=
    inner_triprime_integral hu_pos huv.le hv_lt
  have hg_props : ∀ k < M, b_lo ≤ g k ∧ g k < g (k + 1) ∧ g (k + 1) ≤ v := by
    intro k hk
    dsimp only [g]
    have hstep : 0 < (v - u) / (M : ℝ) := div_pos (sub_pos.mpr huv) hM_pos
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, hstep, hu_ge],
      by push_cast; linarith, ?_⟩
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
    have := mul_le_mul_of_nonneg_right hk1 hstep.le
    rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
  have hsp : I = ∑ k ∈ Finset.range M, ∫ x in g k..g (k + 1), (1 : ℝ) / (x * (1 - c - x)) := by
    have hrec : ∀ m ≤ M, ∑ k ∈ Finset.range m, ∫ x in g k..g (k + 1), (1 : ℝ) / (x * (1 - c - x)) =
        (Real.log (g m / (1 - c - g m)) - Real.log (u / (1 - c - u))) / (1 - c) := by
      intro m hm; induction m with
      | zero => simp [hg0]
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        obtain ⟨hr_ge, hr_inc, hr_le⟩ := hg_props r (by omega)
        rw [inner_triprime_integral (lt_of_lt_of_le hb hr_ge) hr_inc.le (lt_of_le_of_lt hr_le hv_lt)]; ring
    rw [hrec M le_rfl, hgM]
  have hsand : ∀ k ∈ Finset.range M,
      (1 / (1 - c - g k)) * Real.log (g (k + 1) / g k) ≤
        ∫ x in g k..g (k + 1), (1 : ℝ) / (x * (1 - c - x)) ∧
      ∫ x in g k..g (k + 1), (1 : ℝ) / (x * (1 - c - x)) ≤
        (1 / (1 - c - g (k + 1))) * Real.log (g (k + 1) / g k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨hk_ge, hk_inc, hk_le⟩ := hg_props k hk
    have hk0 : 0 < g k := lt_of_lt_of_le hb hk_ge
    have hk1_lt : g (k + 1) < 1 - c := lt_of_le_of_lt hk_le hv_lt
    have hint1 : ∫ x in g k..g (k + 1), (1 : ℝ) / x = Real.log (g (k + 1) / g k) :=
      integral_one_div_of_pos hk0 (lt_trans hk0 hk_inc)
    have hc1 : ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.uIcc (g k) (g (k + 1))) := by
      rw [Set.uIcc_of_le hk_inc.le]
      exact ContinuousOn.div continuousOn_const continuousOn_id fun x hx => by
        show x ≠ 0; linarith [hx.1, hk0]
    have hden : Continuous (fun x : ℝ => x * (1 - c - x)) :=
      continuous_id.mul (continuous_const.sub continuous_id)
    have hc2 : ContinuousOn (fun x : ℝ => (1 : ℝ) / (x * (1 - c - x))) (Set.uIcc (g k) (g (k + 1))) := by
      rw [Set.uIcc_of_le hk_inc.le]
      refine ContinuousOn.div continuousOn_const hden.continuousOn fun x hx => ?_
      have hx0 : 0 < x := by linarith [hx.1, hk0]
      have hx1 : 0 < 1 - c - x := by linarith [hx.2, hk1_lt]
      exact (mul_pos hx0 hx1).ne'
    constructor
    · rw [← hint1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hk_inc.le (hc1.const_mul _).intervalIntegrable hc2.intervalIntegrable ?_
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1, hk0]
      have hx1 : 0 < 1 - c - x := by linarith [hx.2, hk1_lt]
      have h1k : 0 < 1 - c - g k := by linarith [hx.1, hx1]
      have heq : (1 / (1 - c - g k)) * (1 / x) = 1 / (x * (1 - c - g k)) := by field_simp [hx0.ne', h1k.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hx0 hx1) (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hx0.le)
    · rw [← hint1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hk_inc.le hc2.intervalIntegrable (hc1.const_mul _).intervalIntegrable ?_
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1, hk0]
      have h1k1 : 0 < 1 - c - g (k + 1) := by linarith [hk1_lt]
      have heq : (1 / (1 - c - g (k + 1))) * (1 / x) = 1 / (x * (1 - c - g (k + 1))) := by field_simp [hx0.ne', h1k1.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hx0 h1k1) (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hx0.le)
  have hlo_I : ∑ k ∈ Finset.range M, (1 / (1 - c - g k)) * Real.log (g (k + 1) / g k) ≤ I := by
    rw [hsp]; exact Finset.sum_le_sum fun k hk => (hsand k hk).1
  have hI_hi : I ≤ ∑ k ∈ Finset.range M, (1 / (1 - c - g (k + 1))) * Real.log (g (k + 1) / g k) := by
    rw [hsp]; exact Finset.sum_le_sum fun k hk => (hsand k hk).2
  have hgap :
      (∑ k ∈ Finset.range M, (1 / (1 - c - g (k + 1))) * Real.log (g (k + 1) / g k)) -
      (∑ k ∈ Finset.range M, (1 / (1 - c - g k)) * Real.log (g (k + 1) / g k)) ≤
      (2 / (gap_min * b_lo)) / (M : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hstep_b : ∀ k ∈ Finset.range M, Real.log (g (k + 1) / g k) ≤ 1 / ((M : ℝ) * b_lo) := by
      intro k hk
      rw [Finset.mem_range] at hk
      obtain ⟨hk_ge, hk_inc, _⟩ := hg_props k hk
      have hk0 : 0 < g k := lt_of_lt_of_le hb hk_ge
      have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_trans hk0 hk_inc) hk0)
      have hdiff : g (k + 1) - g k = (v - u) / (M : ℝ) := by dsimp only [g]; push_cast; ring
      have h2 : g (k + 1) / g k - 1 = ((v - u) / (M : ℝ)) / g k := by rw [← hdiff]; field_simp [hk0.ne']
      have hvu_le1 : v - u ≤ 1 := by linarith [hv_hi, hu_pos, hc0]
      calc Real.log (g (k + 1) / g k) ≤ ((v - u) / (M : ℝ)) / g k := by linarith
        _ ≤ (1 / (M : ℝ)) / b_lo := div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hvu_le1 hM_pos.le) hb hk_ge
        _ = 1 / ((M : ℝ) * b_lo) := by ring
    have htele : ∑ k ∈ Finset.range M, (1 / (1 - c - g (k + 1)) - 1 / (1 - c - g k)) =
        1 / (1 - c - v) - 1 / (1 - c - u) := by
      rw [Finset.sum_range_sub (fun k => 1 / (1 - c - g k)) M, hgM, hg0]
    have hsum_le : ∑ k ∈ Finset.range M,
        ((1 / (1 - c - g (k + 1))) * Real.log (g (k + 1) / g k) -
         (1 / (1 - c - g k)) * Real.log (g (k + 1) / g k)) ≤
        (1 / ((M : ℝ) * b_lo)) * (1 / (1 - c - v) - 1 / (1 - c - u)) := by
      rw [← htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [← sub_mul, mul_comm]
      rw [Finset.mem_range] at hk
      obtain ⟨_, hk_inc, hk_le⟩ := hg_props k hk
      have hden : 0 < 1 - c - g (k + 1) := by linarith [hv_hi, hk_le]
      have hsub_nn : 0 ≤ 1 / (1 - c - g (k + 1)) - 1 / (1 - c - g k) := by
        have := div_le_div_of_nonneg_left zero_le_one hden (by linarith [hk_inc] : 1 - c - g (k + 1) ≤ 1 - c - g k)
        linarith
      exact mul_le_mul_of_nonneg_right (hstep_b k (Finset.mem_range.mpr hk)) hsub_nn
    have hdiff_le : 1 / (1 - c - v) - 1 / (1 - c - u) ≤ 2 / gap_min := by
      have h1 : 1 / (1 - c - v) ≤ 1 / (gap_min / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hv_hi
      have h2 : 0 ≤ 1 / (1 - c - u) := div_nonneg zero_le_one (by linarith [hv_hi, huv])
      linarith [show (1 : ℝ) / (gap_min / 2) = 2 / gap_min by ring]
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq (by ring))
  exact ⟨by linarith, by linarith⟩

/-- Sandwich `triRegion n A1 A2 g1 g2` between sums of `triBox` over an `M × M` grid. -/
private lemma triRegion_box_sandwich {n M : ℕ} (hn : 2 ≤ n) (hM : 1 ≤ M)
    {A1 A2 c1 m1 c2 m2 : ℝ} (hA12 : A1 < A2) :
    let h := (A2 - A1) / (M : ℝ)
    let t : ℕ → ℝ := fun j => A1 + (j : ℝ) * h
    let g1 : ℝ → ℝ := fun a => c1 + m1 * a
    let g2 : ℝ → ℝ := fun a => c2 + m2 * a
    let α1 : ℕ → ℝ := fun j => min (g1 (t j)) (g1 (t (j + 1)))
    let α2 : ℕ → ℝ := fun j => max (g1 (t j)) (g1 (t (j + 1)))
    let β1 : ℕ → ℝ := fun j => min (g2 (t j)) (g2 (t (j + 1)))
    let β2 : ℕ → ℝ := fun j => max (g2 (t j)) (g2 (t (j + 1)))
    let sGrid : ℕ → ℕ → ℝ := fun j k => α1 j + (k : ℝ) * ((β2 j - α1 j) / (M : ℝ))
    let rGrid : ℕ → ℕ → ℝ := fun j k => α2 j + (k : ℝ) * ((β1 j - α2 j) / (M : ℝ))
    (∑ j ∈ Finset.range M,
      if α2 j < β1 j then ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (rGrid j k) (rGrid j (k + 1)) else 0) ≤
      triRegion n A1 A2 g1 g2 ∧
    triRegion n A1 A2 g1 g2 ≤
    (∑ j ∈ Finset.range M,
      if α1 j < β2 j then ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (sGrid j k) (sGrid j (k + 1)) else 0) := by
  intro h t g1 g2 α1 α2 β1 β2 sGrid rGrid
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hpw_a, hunion_a⟩ := primesIn_partition_uniform hn hM hA12
  have hsplit_a : triRegion n A1 A2 g1 g2 =
      ∑ j ∈ Finset.range M, ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
        ∑ q ∈ primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
                        ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ)))),
          (primeCountI n (p * q) : ℝ) := by
    unfold triRegion
    rw [← hunion_a, Finset.sum_biUnion hpw_a]
  rw [hsplit_a]
  have hstrip_sand : ∀ j ∈ Finset.range M,
      (if α2 j < β1 j then ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (rGrid j k) (rGrid j (k + 1)) else 0) ≤
        (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
          ∑ q ∈ primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
                          ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ)))),
            (primeCountI n (p * q) : ℝ)) ∧
      (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
        ∑ q ∈ primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
                        ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ)))),
          (primeCountI n (p * q) : ℝ)) ≤
      (if α1 j < β2 j then ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (sGrid j k) (sGrid j (k + 1)) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have ht_mem : ∀ i ≤ M, t i ∈ Set.Icc A1 A2 := fun i hi => by
      dsimp only [t, h]
      have hstep : 0 < (A2 - A1) / (M : ℝ) := div_pos (sub_pos.mpr hA12) hM_pos
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) i, hstep]
      · have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ (M : ℝ)) hstep.le
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
    have hp_exp : ∀ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
        t j ≤ Real.log (p : ℝ) / Real.log (n : ℝ) ∧ Real.log (p : ℝ) / Real.log (n : ℝ) ≤ t (j + 1) := by
      intro p hp
      rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
      have h1 : t j * Real.log (n : ℝ) < Real.log (p : ℝ) := by
        have := Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hp.2.1; rwa [Real.log_rpow hn_pos] at this
      have h2 : Real.log (p : ℝ) ≤ t (j + 1) * Real.log (n : ℝ) := by
        have := Real.log_le_log hp_pos hp.2.2; rwa [Real.log_rpow hn_pos] at this
      exact ⟨(le_div_iff₀ hlogn_pos).mpr h1.le, (div_le_iff₀ hlogn_pos).mpr h2⟩
    constructor
    · split_ifs with hlt
      · obtain ⟨hpw_b, hunion_b⟩ := primesIn_partition_uniform hn hM hlt
        have hrew : ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (rGrid j k) (rGrid j (k + 1)) =
            ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
              ∑ q ∈ primesIn ((n : ℝ) ^ (α2 j)) ((n : ℝ) ^ (β1 j)), (primeCountI n (p * q) : ℝ) := by
          unfold triBox
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← hunion_b, Finset.sum_biUnion hpw_b]
        rw [hrew]
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
        intro q hq
        rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hq ⊢
        obtain ⟨hpe1, hpe2⟩ := hp_exp p hp
        have ha1 := (affine_bounds hpe1 hpe2 (c := c1) (m := m1)).2
        have hb1 := (affine_bounds hpe1 hpe2 (c := c2) (m := m2)).1
        exact ⟨hq.1, lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 ha1) hq.2.1,
          hq.2.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 hb1)⟩
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    · split_ifs with hlt
      · obtain ⟨hpw_b, hunion_b⟩ := primesIn_partition_uniform hn hM hlt
        have hrew : ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (sGrid j k) (sGrid j (k + 1)) =
            ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
              ∑ q ∈ primesIn ((n : ℝ) ^ (α1 j)) ((n : ℝ) ^ (β2 j)), (primeCountI n (p * q) : ℝ) := by
          unfold triBox
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← hunion_b, Finset.sum_biUnion hpw_b]
        rw [hrew]
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
        intro q hq
        rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hq ⊢
        obtain ⟨hpe1, hpe2⟩ := hp_exp p hp
        have ha1 := (affine_bounds hpe1 hpe2 (c := c1) (m := m1)).1
        have hb2 := (affine_bounds hpe1 hpe2 (c := c2) (m := m2)).2
        exact ⟨hq.1, lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 ha1) hq.2.1,
          hq.2.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 hb2)⟩
      · have hle : β2 j ≤ α1 j := le_of_not_gt hlt
        have hzero : ∀ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
            primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
                     ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ)))) = ∅ := by
          intro p hp
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hq
          obtain ⟨hpe1, hpe2⟩ := hp_exp p hp
          have ha1 := (affine_bounds hpe1 hpe2 (c := c1) (m := m1)).1
          have hb2 := (affine_bounds hpe1 hpe2 (c := c2) (m := m2)).2
          have hpow : (n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ))) ≤
              (n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (hb2.trans (hle.trans ha1))
          linarith [hq.2.1, hq.2.2, hpow]
        have hsum0 : (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
            ∑ q ∈ primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
                            ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ)))),
              (primeCountI n (p * q) : ℝ)) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hzero p hp, Finset.sum_empty]
        linarith
  exact ⟨Finset.sum_le_sum fun j hj => (hstrip_sand j hj).1,
    Finset.sum_le_sum fun j hj => (hstrip_sand j hj).2⟩

/-- Pointwise comparison on a single strip `[u, v] ⊆ [A1, A2]` between the integrand `H a` and
the endpoint ratios formed from `(α1, β2)` and `(α2, β1)`. -/
private lemma strip_integrand_compare {A1 A2 c1 m1 c2 m2 u v b_lo gap_min : ℝ}
    (hA1 : 0 < A1) (hA12 : A1 < A2) (hA2 : A2 < 1 / 2)
    (hg_pos : ∀ a ∈ Set.Icc A1 A2, 0 < c1 + m1 * a)
    (hg_le : ∀ a ∈ Set.Icc A1 A2, c1 + m1 * a ≤ c2 + m2 * a)
    (hg_hi : ∀ a ∈ Set.Icc A1 A2, a + (c2 + m2 * a) < 1)
    (hb_eq : b_lo = min (c1 + m1 * A1) (c1 + m1 * A2))
    (hg_eq : gap_min = min (1 - A1 - (c2 + m2 * A1)) (1 - A2 - (c2 + m2 * A2)))
    (hu_mem : u ∈ Set.Icc A1 A2) (hv_mem : v ∈ Set.Icc A1 A2) (huv : u < v)
    (hLh : (|m1| + |m2| + 1) * (v - u) < min (b_lo / 4) (gap_min / 4)) :
    let g1 : ℝ → ℝ := fun a => c1 + m1 * a
    let g2 : ℝ → ℝ := fun a => c2 + m2 * a
    let α1 := min (g1 u) (g1 v)
    let α2 := max (g1 u) (g1 v)
    let β1 := min (g2 u) (g2 v)
    let β2 := max (g2 u) (g2 v)
    let H : ℝ → ℝ := fun a =>
      (Real.log (g2 a / (1 - a - g2 a)) - Real.log (g1 a / (1 - a - g1 a))) / (a * (1 - a))
    let C1 := (2 / b_lo + 2 / gap_min) * (|m1| + |m2| + 2)
    let C2 := 4 / (A1 * (1 - A2)) * (C1 + 1 / (A1 * (1 - A2)) * (Real.log (2 / (b_lo * gap_min)) + 4))
    ∀ a ∈ Set.Icc u v,
      (Real.log (β2 / (1 - v - β2)) - Real.log (α1 / (1 - v - α1))) / (u * (1 - v)) - H a ≤ C2 * (v - u) ∧
      H a - (Real.log (β1 / (1 - u - β1)) - Real.log (α2 / (1 - u - α2))) / (v * (1 - u)) ≤ C2 * (v - u) := by
  intro g1 g2 α1 α2 β1 β2 H C1 C2 a ha
  have hg1_min : 0 < b_lo := by rw [hb_eq]; exact lt_min (hg_pos A1 ⟨le_rfl, hA12.le⟩) (hg_pos A2 ⟨hA12.le, le_rfl⟩)
  have h1ag2_min : 0 < gap_min := by
    rw [hg_eq]
    have h1 := hg_hi A1 ⟨le_rfl, hA12.le⟩; have h2 := hg_hi A2 ⟨hA12.le, le_rfl⟩
    exact lt_min (by linarith) (by linarith)
  have hh_pos : 0 < v - u := sub_pos.mpr huv
  have ha_mem : a ∈ Set.Icc A1 A2 := ⟨hu_mem.1.trans ha.1, ha.2.trans hv_mem.2⟩
  have ha0 : 0 < a := lt_of_lt_of_le hA1 ha_mem.1
  have ha1 : 0 < 1 - a := by linarith [ha_mem.2]
  have hu0 : 0 < u := lt_of_lt_of_le hA1 hu_mem.1
  have hv0 : 0 < v := lt_of_lt_of_le hA1 hv_mem.1
  have h1u : 0 < 1 - u := by linarith [hu_mem.2]
  have h1v : 0 < 1 - v := by linarith [hv_mem.2]
  have hα_diff : α2 - α1 = |m1| * (v - u) := by
    dsimp only [α1, α2, g1]
    by_cases hm : 0 ≤ m1
    · rw [abs_of_nonneg hm, max_eq_right (by nlinarith : c1 + m1 * u ≤ c1 + m1 * v),
        min_eq_left (by nlinarith : c1 + m1 * u ≤ c1 + m1 * v)]; ring
    · rw [abs_of_neg (lt_of_not_ge hm), max_eq_left (by nlinarith : c1 + m1 * v ≤ c1 + m1 * u),
        min_eq_right (by nlinarith : c1 + m1 * v ≤ c1 + m1 * u)]; ring
  have hβ_diff : β2 - β1 = |m2| * (v - u) := by
    dsimp only [β1, β2, g2]
    by_cases hm : 0 ≤ m2
    · rw [abs_of_nonneg hm, max_eq_right (by nlinarith : c2 + m2 * u ≤ c2 + m2 * v),
        min_eq_left (by nlinarith : c2 + m2 * u ≤ c2 + m2 * v)]; ring
    · rw [abs_of_neg (lt_of_not_ge hm), max_eq_left (by nlinarith : c2 + m2 * v ≤ c2 + m2 * u),
        min_eq_right (by nlinarith : c2 + m2 * v ≤ c2 + m2 * u)]; ring
  have hα1_ge : b_lo ≤ α1 := by
    rw [hb_eq]
    exact le_min (affine_bounds hu_mem.1 hu_mem.2).1 (affine_bounds hv_mem.1 hv_mem.2).1
  have hα1_le_β2 : α1 ≤ β2 := (min_le_left _ _).trans ((hg_le u hu_mem).trans (le_max_left _ _))
  have hβ1_ge : b_lo ≤ β1 := by
    rw [hb_eq]
    exact le_min ((affine_bounds hu_mem.1 hu_mem.2).1.trans (hg_le u hu_mem))
      ((affine_bounds hv_mem.1 hv_mem.2).1.trans (hg_le v hv_mem))
  have hLh_gap : (|m1| + |m2| + 1) * (v - u) < gap_min / 4 := lt_of_lt_of_le hLh (min_le_right _ _)
  have hβ2_hi : gap_min / 2 ≤ 1 - v - β2 := by
    have h2 : gap_min ≤ 1 - v - g2 v := by
      rw [hg_eq]; exact gap_affine_bound hv_mem.1 hv_mem.2
    have hβ_le : β2 ≤ g2 v + |m2| * (v - u) := by
      have : β1 ≤ g2 v := min_le_right _ _; linarith only [this, hβ_diff]
    have : |m2| * (v - u) ≤ (|m1| + |m2| + 1) * (v - u) :=
      mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m1]) hh_pos.le
    linarith only [h2, hβ_le, this, hLh_gap, h1ag2_min]
  have hα2_hi : gap_min / 2 ≤ 1 - u - α2 := by
    have h1 : gap_min ≤ 1 - u - g2 u := by
      rw [hg_eq]; exact gap_affine_bound hu_mem.1 hu_mem.2
    have hα_le : α2 ≤ g1 u + |m1| * (v - u) := by
      have : α1 ≤ g1 u := min_le_left _ _; linarith only [this, hα_diff]
    have : |m1| * (v - u) ≤ (|m1| + |m2| + 1) * (v - u) :=
      mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m2]) hh_pos.le
    linarith only [h1, hα_le, this, hLh_gap, h1ag2_min, hg_le u hu_mem]
  have hβ1_hi : gap_min / 2 ≤ 1 - u - β1 := by
    have : β1 ≤ β2 := min_le_max; linarith only [this, hβ2_hi, huv]
  have hg1a_ge : b_lo ≤ g1 a := by rw [hb_eq]; exact (affine_bounds ha_mem.1 ha_mem.2).1
  have hg2a_ge : b_lo ≤ g2 a := hg1a_ge.trans (hg_le a ha_mem)
  have h1ag2a_ge : gap_min ≤ 1 - a - g2 a := by
    rw [hg_eq]; exact gap_affine_bound ha_mem.1 ha_mem.2
  have h1ag1a_ge : gap_min ≤ 1 - a - g1 a := by linarith only [h1ag2a_ge, hg_le a ha_mem]
  have hα1a : |α1 - g1 a| ≤ |m1| * (v - u) := by
    have hb := affine_bounds ha.1 ha.2 (c := c1) (m := m1)
    rw [abs_le]; constructor <;> linarith only [hb.1, hb.2, hα_diff]
  have hα2a : |α2 - g1 a| ≤ |m1| * (v - u) := by
    have hb := affine_bounds ha.1 ha.2 (c := c1) (m := m1)
    rw [abs_le]; constructor <;> linarith only [hb.1, hb.2, hα_diff]
  have hβ1a : |β1 - g2 a| ≤ |m2| * (v - u) := by
    have hb := affine_bounds ha.1 ha.2 (c := c2) (m := m2)
    rw [abs_le]; constructor <;> linarith only [hb.1, hb.2, hβ_diff]
  have hβ2a : |β2 - g2 a| ≤ |m2| * (v - u) := by
    have hb := affine_bounds ha.1 ha.2 (c := c2) (m := m2)
    rw [abs_le]; constructor <;> linarith only [hb.1, hb.2, hβ_diff]
  have hva : |v - a| ≤ v - u := by rw [abs_le]; constructor <;> linarith only [ha.1, ha.2]
  have hua : |u - a| ≤ v - u := by rw [abs_le]; constructor <;> linarith only [ha.1, ha.2]
  set N_U := Real.log (β2 / (1 - v - β2)) - Real.log (α1 / (1 - v - α1))
  set N_L := Real.log (β1 / (1 - u - β1)) - Real.log (α2 / (1 - u - α2))
  set N_a := Real.log (g2 a / (1 - a - g2 a)) - Real.log (g1 a / (1 - a - g1 a))
  have hnum_U : |N_U - N_a| ≤ 2 * C1 * (v - u) := by
    have h1 := log_ratio_lip (x1 := v) (y1 := β2) (x2 := a) (y2 := g2 a) hg1_min h1ag2_min
      (by linarith only [hg1_min, hα1_ge, hα1_le_β2]) (by linarith only [hg1_min, hg2a_ge])
      hβ2_hi (by linarith only [h1ag2_min, h1ag2a_ge])
    have h2 := log_ratio_lip (x1 := v) (y1 := α1) (x2 := a) (y2 := g1 a) hg1_min h1ag2_min
      (by linarith only [hg1_min, hα1_ge]) (by linarith only [hg1_min, hg1a_ge])
      (by linarith only [hβ2_hi, hα1_le_β2]) (by linarith only [h1ag2_min, h1ag1a_ge])
    have hrew : N_U - N_a = (Real.log (β2 / (1 - v - β2)) - Real.log (g2 a / (1 - a - g2 a))) -
        (Real.log (α1 / (1 - v - α1)) - Real.log (g1 a / (1 - a - g1 a))) := by ring
    rw [hrew]
    have htri := abs_sub (Real.log (β2 / (1 - v - β2)) - Real.log (g2 a / (1 - a - g2 a)))
      (Real.log (α1 / (1 - v - α1)) - Real.log (g1 a / (1 - a - g1 a)))
    have hb2_pos : 0 < 2 / b_lo := div_pos (by norm_num) hg1_min
    have hg2_pos : 0 < 2 / gap_min := div_pos (by norm_num) h1ag2_min
    have h1' : (2 / b_lo) * |β2 - g2 a| + (2 / gap_min) * (|v - a| + |β2 - g2 a|) ≤ C1 * (v - u) := by
      dsimp only [C1]
      have ha : |β2 - g2 a| ≤ (|m1| + |m2| + 2) * (v - u) :=
        hβ2a.trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m1]) hh_pos.le)
      have hb : |v - a| + |β2 - g2 a| ≤ (|m1| + |m2| + 2) * (v - u) := by
        have hadd := add_le_add hva hβ2a
        have hle : (1 + |m2|) * (v - u) ≤ (|m1| + |m2| + 2) * (v - u) :=
          mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m1]) hh_pos.le
        linarith only [hadd, hle]
      have hma := mul_le_mul_of_nonneg_left ha hb2_pos.le
      have hmb := mul_le_mul_of_nonneg_left hb hg2_pos.le
      linarith only [hma, hmb]
    have h2' : (2 / b_lo) * |α1 - g1 a| + (2 / gap_min) * (|v - a| + |α1 - g1 a|) ≤ C1 * (v - u) := by
      dsimp only [C1]
      have ha : |α1 - g1 a| ≤ (|m1| + |m2| + 2) * (v - u) :=
        hα1a.trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m2]) hh_pos.le)
      have hb : |v - a| + |α1 - g1 a| ≤ (|m1| + |m2| + 2) * (v - u) := by
        have hadd := add_le_add hva hα1a
        have hle : (1 + |m1|) * (v - u) ≤ (|m1| + |m2| + 2) * (v - u) :=
          mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m2]) hh_pos.le
        linarith only [hadd, hle]
      have hma := mul_le_mul_of_nonneg_left ha hb2_pos.le
      have hmb := mul_le_mul_of_nonneg_left hb hg2_pos.le
      linarith only [hma, hmb]
    linarith only [htri, h1, h2, h1', h2']
  have hnum_L : |N_a - N_L| ≤ 2 * C1 * (v - u) := by
    have h1 := log_ratio_lip (x1 := a) (y1 := g2 a) (x2 := u) (y2 := β1) hg1_min h1ag2_min
      (by linarith only [hg1_min, hg2a_ge]) (by linarith only [hg1_min, hβ1_ge])
      (by linarith only [h1ag2_min, h1ag2a_ge]) hβ1_hi
    have h2 := log_ratio_lip (x1 := a) (y1 := g1 a) (x2 := u) (y2 := α2) hg1_min h1ag2_min
      (by linarith only [hg1_min, hg1a_ge])
      (by linarith only [hg1_min, hα1_ge, (min_le_max : α1 ≤ α2)]) (by linarith only [h1ag2_min, h1ag1a_ge]) hα2_hi
    have hrew : N_a - N_L = (Real.log (g2 a / (1 - a - g2 a)) - Real.log (β1 / (1 - u - β1))) -
        (Real.log (g1 a / (1 - a - g1 a)) - Real.log (α2 / (1 - u - α2))) := by ring
    rw [hrew]
    have htri := abs_sub (Real.log (g2 a / (1 - a - g2 a)) - Real.log (β1 / (1 - u - β1)))
      (Real.log (g1 a / (1 - a - g1 a)) - Real.log (α2 / (1 - u - α2)))
    have hb2_pos : 0 < 2 / b_lo := div_pos (by norm_num) hg1_min
    have hg2_pos : 0 < 2 / gap_min := div_pos (by norm_num) h1ag2_min
    have h1' : (2 / b_lo) * |g2 a - β1| + (2 / gap_min) * (|a - u| + |g2 a - β1|) ≤ C1 * (v - u) := by
      rw [abs_sub_comm (g2 a), abs_sub_comm a]
      dsimp only [C1]
      have ha : |β1 - g2 a| ≤ (|m1| + |m2| + 2) * (v - u) :=
        hβ1a.trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m1]) hh_pos.le)
      have hb : |u - a| + |β1 - g2 a| ≤ (|m1| + |m2| + 2) * (v - u) := by
        have hadd := add_le_add hua hβ1a
        have hle : (1 + |m2|) * (v - u) ≤ (|m1| + |m2| + 2) * (v - u) :=
          mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m1]) hh_pos.le
        linarith only [hadd, hle]
      have hma := mul_le_mul_of_nonneg_left ha hb2_pos.le
      have hmb := mul_le_mul_of_nonneg_left hb hg2_pos.le
      linarith only [hma, hmb]
    have h2' : (2 / b_lo) * |g1 a - α2| + (2 / gap_min) * (|a - u| + |g1 a - α2|) ≤ C1 * (v - u) := by
      rw [abs_sub_comm (g1 a), abs_sub_comm a]
      dsimp only [C1]
      have ha : |α2 - g1 a| ≤ (|m1| + |m2| + 2) * (v - u) :=
        hα2a.trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m2]) hh_pos.le)
      have hb : |u - a| + |α2 - g1 a| ≤ (|m1| + |m2| + 2) * (v - u) := by
        have hadd := add_le_add hua hα2a
        have hle : (1 + |m1|) * (v - u) ≤ (|m1| + |m2| + 2) * (v - u) :=
          mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m2]) hh_pos.le
        linarith only [hadd, hle]
      have hma := mul_le_mul_of_nonneg_left ha hb2_pos.le
      have hmb := mul_le_mul_of_nonneg_left hb hg2_pos.le
      linarith only [hma, hmb]
    linarith only [htri, h1, h2, h1', h2']
  have hnum_a_bd : 0 ≤ N_a ∧ N_a ≤ Real.log (2 / (b_lo * gap_min)) + 4 := by
    have h1a1_pos : 0 < 1 - a - g1 a := by linarith only [h1ag2_min, h1ag1a_ge]
    have h1a2_pos : 0 < 1 - a - g2 a := by linarith only [h1ag2_min, h1ag2a_ge]
    have hg1_pos_a : 0 < g1 a := by linarith only [hg1_min, hg1a_ge]
    have hg2_pos_a : 0 < g2 a := by linarith only [hg1_min, hg2a_ge]
    have hmono : g1 a / (1 - a - g1 a) ≤ g2 a / (1 - a - g2 a) := by
      rw [div_le_div_iff₀ h1a1_pos h1a2_pos]; nlinarith only [hg_le a ha_mem, ha1]
    have hnn := sub_nonneg.mpr (Real.log_le_log (div_pos hg1_pos_a h1a1_pos) hmono)
    have h1 : g2 a / (1 - a - g2 a) ≤ 1 / gap_min :=
      div_le_div₀ zero_le_one (by linarith only [hg_hi a ha_mem, ha0]) h1ag2_min h1ag2a_ge
    have h2 : b_lo ≤ g1 a / (1 - a - g1 a) := by
      calc b_lo = b_lo / 1 := by ring
        _ ≤ g1 a / (1 - a - g1 a) := div_le_div₀ hg1_pos_a.le hg1a_ge h1a1_pos (by linarith only [ha0, hg1_pos_a])
    have h3 : N_a ≤ Real.log (1 / (b_lo * gap_min)) := by
      dsimp only [N_a]
      rw [← Real.log_div (div_pos hg2_pos_a h1a2_pos).ne' (div_pos hg1_pos_a h1a1_pos).ne']
      refine Real.log_le_log (div_pos (div_pos hg2_pos_a h1a2_pos) (div_pos hg1_pos_a h1a1_pos)) ?_
      calc (g2 a / (1 - a - g2 a)) / (g1 a / (1 - a - g1 a))
          ≤ (1 / gap_min) / b_lo := div_le_div₀ (div_nonneg zero_le_one h1ag2_min.le) h1 hg1_min h2
        _ = 1 / (b_lo * gap_min) := by ring
    have h4 : Real.log (1 / (b_lo * gap_min)) ≤ Real.log (2 / (b_lo * gap_min)) :=
      Real.log_le_log (div_pos zero_lt_one (mul_pos hg1_min h1ag2_min))
        (div_le_div_of_nonneg_right (by norm_num) (mul_pos hg1_min h1ag2_min).le)
    exact ⟨hnn, by linarith only [h3, h4]⟩
  have hden_diff : ∀ {x y : ℝ}, x ∈ Set.Icc u v → y ∈ Set.Icc u v →
      |1 / (x * (1 - y)) - 1 / (a * (1 - a))| ≤ (2 / (A1 * (1 - A2)) ^ 2) * (v - u) := by
    intro x y hx hy
    have hx_mem : x ∈ Set.Icc A1 A2 := ⟨hu_mem.1.trans hx.1, hx.2.trans hv_mem.2⟩
    have hy_mem : y ∈ Set.Icc A1 A2 := ⟨hu_mem.1.trans hy.1, hy.2.trans hv_mem.2⟩
    have hx0 : 0 < x := lt_of_lt_of_le hA1 hx_mem.1
    have hy1 : 0 < 1 - y := by linarith only [hy_mem.2, hA2]
    have h1A2 : 0 < 1 - A2 := by linarith only [hA2]
    have hxy_ge : A1 * (1 - A2) ≤ x * (1 - y) :=
      mul_le_mul hx_mem.1 (by linarith only [hy_mem.2]) h1A2.le hx0.le
    have haa_ge : A1 * (1 - A2) ≤ a * (1 - a) :=
      mul_le_mul ha_mem.1 (by linarith only [ha_mem.2]) h1A2.le ha0.le
    have hdiff_eq : 1 / (x * (1 - y)) - 1 / (a * (1 - a)) =
        (a * (1 - a) - x * (1 - y)) / ((x * (1 - y)) * (a * (1 - a))) := by
      field_simp [(mul_pos hx0 hy1).ne', (mul_pos ha0 ha1).ne']
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos (mul_pos hx0 hy1) (mul_pos ha0 ha1))]
    have hnum_le : |a * (1 - a) - x * (1 - y)| ≤ 2 * (v - u) := by
      rw [show a * (1 - a) - x * (1 - y) = (a - x) * (1 - a) + x * (y - a) by ring]
      have hax : |a - x| ≤ v - u := by rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hx.1, hx.2]
      have hya : |y - a| ≤ v - u := by rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hy.1, hy.2]
      have h1 : |(a - x) * (1 - a)| ≤ v - u := by rw [abs_mul, abs_of_pos ha1]; nlinarith only [hax, ha0, ha1, hh_pos]
      have h2 : |x * (y - a)| ≤ v - u := by rw [abs_mul, abs_of_pos hx0]; nlinarith only [hya, hx0, hx_mem.2, hA2, hh_pos, abs_nonneg (y - a)]
      calc |(a - x) * (1 - a) + x * (y - a)| ≤ |(a - x) * (1 - a)| + |x * (y - a)| := abs_add_le _ _
        _ ≤ 2 * (v - u) := by linarith only [h1, h2]
    have hden_ge : (A1 * (1 - A2)) ^ 2 ≤ (x * (1 - y)) * (a * (1 - a)) := by
      rw [sq]; exact mul_le_mul hxy_ge haa_ge (mul_pos hA1 h1A2).le (mul_pos hx0 hy1).le
    calc |a * (1 - a) - x * (1 - y)| / ((x * (1 - y)) * (a * (1 - a)))
        ≤ (2 * (v - u)) / (A1 * (1 - A2)) ^ 2 :=
          div_le_div₀ (by linarith only [hh_pos]) hnum_le (sq_pos_of_pos (mul_pos hA1 h1A2)) hden_ge
      _ = (2 / (A1 * (1 - A2)) ^ 2) * (v - u) := by ring
  have h1A2 : 0 < 1 - A2 := by linarith only [hA2]
  have hA_pos : 0 < A1 * (1 - A2) := mul_pos hA1 h1A2
  have hC1_nn : 0 ≤ C1 := by
    dsimp only [C1]
    exact mul_nonneg (add_nonneg (div_nonneg (by norm_num) hg1_min.le) (div_nonneg (by norm_num) h1ag2_min.le))
      (by linarith only [abs_nonneg m1, abs_nonneg m2])
  have hL_nn : 0 ≤ Real.log (2 / (b_lo * gap_min)) + 4 := by linarith only [hnum_a_bd.1, hnum_a_bd.2]
  have hC2_ge : 2 * C1 / (A1 * (1 - A2)) + (Real.log (2 / (b_lo * gap_min)) + 4) * (2 / (A1 * (1 - A2)) ^ 2) ≤ C2 := by
    dsimp only [C2]
    have h1 : 2 * C1 / (A1 * (1 - A2)) ≤ 4 / (A1 * (1 - A2)) * C1 := by
      have : 4 / (A1 * (1 - A2)) * C1 - 2 * C1 / (A1 * (1 - A2)) = 2 * C1 / (A1 * (1 - A2)) := by ring
      have : 0 ≤ 2 * C1 / (A1 * (1 - A2)) := div_nonneg (by linarith only [hC1_nn]) hA_pos.le
      linarith only [‹4 / (A1 * (1 - A2)) * C1 - 2 * C1 / (A1 * (1 - A2)) = 2 * C1 / (A1 * (1 - A2))›, this]
    have h2 : (Real.log (2 / (b_lo * gap_min)) + 4) * (2 / (A1 * (1 - A2)) ^ 2) ≤
        4 / (A1 * (1 - A2)) * (1 / (A1 * (1 - A2)) * (Real.log (2 / (b_lo * gap_min)) + 4)) := by
      have heq : 4 / (A1 * (1 - A2)) * (1 / (A1 * (1 - A2)) * (Real.log (2 / (b_lo * gap_min)) + 4)) =
          (Real.log (2 / (b_lo * gap_min)) + 4) * (4 / (A1 * (1 - A2)) ^ 2) := by
        field_simp [hA_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) hL_nn
    linarith only [h1, h2]
  constructor
  · change N_U / (u * (1 - v)) - N_a / (a * (1 - a)) ≤ C2 * (v - u)
    have hrew : N_U / (u * (1 - v)) - N_a / (a * (1 - a)) =
        (N_U - N_a) / (u * (1 - v)) + N_a * (1 / (u * (1 - v)) - 1 / (a * (1 - a))) := by
      field_simp [(mul_pos hu0 h1v).ne', (mul_pos ha0 ha1).ne']; ring
    rw [hrew]
    have h1 : (N_U - N_a) / (u * (1 - v)) ≤ (2 * C1 * (v - u)) / (A1 * (1 - A2)) := by
      have hden : A1 * (1 - A2) ≤ u * (1 - v) := mul_le_mul hu_mem.1 (by linarith only [hv_mem.2]) h1A2.le hu0.le
      exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hnum_U) (mul_pos hu0 h1v).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (by linarith only [hC1_nn]) hh_pos.le) hA_pos hden)
    have h2 : N_a * (1 / (u * (1 - v)) - 1 / (a * (1 - a))) ≤
        (Real.log (2 / (b_lo * gap_min)) + 4) * ((2 / (A1 * (1 - A2)) ^ 2) * (v - u)) := by
      have hd := hden_diff ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hnum_a_bd.1).trans
        (mul_le_mul hnum_a_bd.2 hd (abs_nonneg _) hL_nn)
    have hcomb := mul_le_mul_of_nonneg_right hC2_ge hh_pos.le
    linarith only [h1, h2, hcomb, show (2 * C1 * (v - u)) / (A1 * (1 - A2)) = 2 * C1 / (A1 * (1 - A2)) * (v - u) by ring]
  · change N_a / (a * (1 - a)) - N_L / (v * (1 - u)) ≤ C2 * (v - u)
    have hrew : N_a / (a * (1 - a)) - N_L / (v * (1 - u)) =
        (N_a - N_L) / (v * (1 - u)) + N_a * (1 / (a * (1 - a)) - 1 / (v * (1 - u))) := by
      field_simp [(mul_pos hv0 h1u).ne', (mul_pos ha0 ha1).ne']; ring
    rw [hrew]
    have h1 : (N_a - N_L) / (v * (1 - u)) ≤ (2 * C1 * (v - u)) / (A1 * (1 - A2)) := by
      have hden : A1 * (1 - A2) ≤ v * (1 - u) := mul_le_mul hv_mem.1 (by linarith only [hu_mem.2]) h1A2.le hv0.le
      exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hnum_L) (mul_pos hv0 h1u).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (by linarith only [hC1_nn]) hh_pos.le) hA_pos hden)
    have h2 : N_a * (1 / (a * (1 - a)) - 1 / (v * (1 - u))) ≤
        (Real.log (2 / (b_lo * gap_min)) + 4) * ((2 / (A1 * (1 - A2)) ^ 2) * (v - u)) := by
      have hd := hden_diff ⟨huv.le, le_rfl⟩ ⟨le_rfl, huv.le⟩
      rw [abs_sub_comm] at hd
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hnum_a_bd.1).trans
        (mul_le_mul hnum_a_bd.2 hd (abs_nonneg _) hL_nn)
    have hcomb := mul_le_mul_of_nonneg_right hC2_ge hh_pos.le
    linarith only [h1, h2, hcomb, show (2 * C1 * (v - u)) / (A1 * (1 - A2)) = 2 * C1 / (A1 * (1 - A2)) * (v - u) by ring]

/-- Per-strip integral vs `U_piece`/`L_piece` error bound (factored out for low heartbeats). -/
private lemma strip_piece_error {M : ℕ} (hM : 2 ≤ M)
    {A1 A2 c1 m1 c2 m2 : ℝ}
    (hA1 : 0 < A1) (hA12 : A1 < A2) (hA2 : A2 < 1 / 2)
    (hg_pos : ∀ a ∈ Set.Icc A1 A2, 0 < c1 + m1 * a)
    (hg_le : ∀ a ∈ Set.Icc A1 A2, c1 + m1 * a ≤ c2 + m2 * a)
    (hg_hi : ∀ a ∈ Set.Icc A1 A2, a + (c2 + m2 * a) < 1)
    (hH_cont : ContinuousOn (fun a =>
      (Real.log ((c2 + m2 * a) / (1 - a - (c2 + m2 * a))) -
       Real.log ((c1 + m1 * a) / (1 - a - (c1 + m1 * a)))) / (a * (1 - a))) (Set.Icc A1 A2))
    (hLh : (|m1| + |m2| + 1) * ((A2 - A1) / (M : ℝ)) <
      min (min (c1 + m1 * A1) (c1 + m1 * A2) / 4)
          (min (1 - A1 - (c2 + m2 * A1)) (1 - A2 - (c2 + m2 * A2)) / 4))
    {j : ℕ} (hj : j < M) :
    let g1 : ℝ → ℝ := fun a => c1 + m1 * a
    let g2 : ℝ → ℝ := fun a => c2 + m2 * a
    let H : ℝ → ℝ := fun a =>
      (Real.log (g2 a / (1 - a - g2 a)) - Real.log (g1 a / (1 - a - g1 a))) / (a * (1 - a))
    let b_lo : ℝ := min (g1 A1) (g1 A2)
    let gap_min : ℝ := min (1 - A1 - g2 A1) (1 - A2 - g2 A2)
    let C1 : ℝ := (2 / b_lo + 2 / gap_min) * (|m1| + |m2| + 2)
    let C2 : ℝ := 4 / (A1 * (1 - A2)) * (C1 + 1 / (A1 * (1 - A2)) * (Real.log (2 / (b_lo * gap_min)) + 4))
    let Ctot : ℝ := (A2 - A1) * (max 0 C2 + 2 / (A1 * gap_min * b_lo) + 1)
    let h : ℝ := (A2 - A1) / (M : ℝ)
    let t : ℕ → ℝ := fun i => A1 + (i : ℝ) * h
    let α1 : ℝ := min (g1 (t j)) (g1 (t (j + 1)))
    let α2 : ℝ := max (g1 (t j)) (g1 (t (j + 1)))
    let β1 : ℝ := min (g2 (t j)) (g2 (t (j + 1)))
    let β2 : ℝ := max (g2 (t j)) (g2 (t (j + 1)))
    let sGrid : ℕ → ℝ := fun k => α1 + (k : ℝ) * ((β2 - α1) / (M : ℝ))
    let rGrid : ℕ → ℝ := fun k => α2 + (k : ℝ) * ((β1 - α2) / (M : ℝ))
    let Uj : ℝ := if α1 < β2 then
      ∑ k ∈ Finset.range M, (1 / (1 - t (j + 1) - sGrid (k + 1))) * Real.log (t (j + 1) / t j) * Real.log (sGrid (k + 1) / sGrid k) else 0
    let Lj : ℝ := if α2 < β1 then
      ∑ k ∈ Finset.range M, (1 / (1 - t j - rGrid k)) * Real.log (t (j + 1) / t j) * Real.log (rGrid (k + 1) / rGrid k) else 0
    (∫ a in t j..t (j + 1), H a) - Lj ≤ Ctot / (M : ℝ) ^ 2 ∧
    Uj - (∫ a in t j..t (j + 1), H a) ≤ Ctot / (M : ℝ) ^ 2 := by
  intro g1 g2 H b_lo gap_min C1 C2 Ctot h t α1 α2 β1 β2 sGrid rGrid Uj Lj
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := div_pos (by linarith only [hA12]) hM_pos
  have hg1_min : 0 < b_lo := lt_min (hg_pos A1 ⟨le_rfl, hA12.le⟩) (hg_pos A2 ⟨hA12.le, le_rfl⟩)
  have h1ag2_min : 0 < gap_min :=
    lt_min (by linarith only [hg_hi A1 ⟨le_rfl, hA12.le⟩]) (by linarith only [hg_hi A2 ⟨hA12.le, le_rfl⟩])
  have hgap_le1 : gap_min ≤ 1 := by
    have h1 : gap_min ≤ 1 - A1 - g2 A1 := min_le_left _ _
    have h2 : 0 < g2 A1 := lt_of_lt_of_le (hg_pos A1 ⟨le_rfl, hA12.le⟩) (hg_le A1 ⟨le_rfl, hA12.le⟩)
    linarith only [h1, h2, hA1]
  have ht_step : t (j + 1) - t j = h := by dsimp only [t]; push_cast; ring
  have ht_mono : t j < t (j + 1) := by linarith only [ht_step, hh_pos]
  have ht_mem : ∀ i ≤ M, t i ∈ Set.Icc A1 A2 := fun i hi => by
    dsimp only [t]; constructor
    · nlinarith only [Nat.cast_nonneg (α := ℝ) i, hh_pos]
    · have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ (M : ℝ)) hh_pos.le
      have hMh : (M : ℝ) * h = A2 - A1 := by dsimp only [h]; field_simp [hM_pos.ne']
      linarith only [h1, hMh]
  have hj_mem := ht_mem j (by omega)
  have hj1_mem := ht_mem (j + 1) (by omega)
  have hj0 : 0 < t j := lt_of_lt_of_le hA1 hj_mem.1
  have hj1_pos : 0 < t (j + 1) := lt_of_lt_of_le hA1 hj1_mem.1
  have h1tj_pos : 0 < 1 - t j := by linarith only [hj_mem.2, hA2]
  have h1tj1_pos : 0 < 1 - t (j + 1) := by linarith only [hj1_mem.2, hA2]
  have hα1_ge : b_lo ≤ α1 :=
    le_min (affine_bounds hj_mem.1 hj_mem.2).1 (affine_bounds hj1_mem.1 hj1_mem.2).1
  have hα1_le_β2 : α1 ≤ β2 := (min_le_left _ _).trans ((hg_le (t j) hj_mem).trans (le_max_left _ _))
  have hLh_gap : (|m1| + |m2| + 1) * h < gap_min / 4 := lt_of_lt_of_le hLh (min_le_right _ _)
  have hβ2_hi : gap_min / 2 ≤ 1 - t (j + 1) - β2 := by
    have h2 : gap_min ≤ 1 - t (j + 1) - g2 (t (j + 1)) := gap_affine_bound hj1_mem.1 hj1_mem.2
    have hβ_diff : β2 - β1 = |m2| * h := by
      dsimp only [β1, β2, g2]
      by_cases hm : 0 ≤ m2
      · rw [abs_of_nonneg hm, max_eq_right (by nlinarith only [hm, ht_mono] : c2 + m2 * t j ≤ c2 + m2 * t (j + 1)),
          min_eq_left (by nlinarith only [hm, ht_mono] : c2 + m2 * t j ≤ c2 + m2 * t (j + 1)), ← ht_step]; ring
      · rw [abs_of_neg (lt_of_not_ge hm), max_eq_left (by nlinarith only [hm, ht_mono] : c2 + m2 * t (j + 1) ≤ c2 + m2 * t j),
          min_eq_right (by nlinarith only [hm, ht_mono] : c2 + m2 * t (j + 1) ≤ c2 + m2 * t j), ← ht_step]; ring
    have hβ_le : β2 ≤ g2 (t (j + 1)) + |m2| * h := by have : β1 ≤ g2 (t (j + 1)) := min_le_right _ _; linarith only [this, hβ_diff]
    have : |m2| * h ≤ (|m1| + |m2| + 1) * h := mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m1]) hh_pos.le
    linarith only [h2, hβ_le, this, hLh_gap, h1ag2_min]
  have hlogt_le : Real.log (t (j + 1) / t j) ≤ h / t j := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj0)
    have h2 : t (j + 1) / t j - 1 = h / t j := by rw [← ht_step]; field_simp [hj0.ne']
    linarith only [h1, h2]
  have hlogt_ge : h / t (j + 1) ≤ Real.log (t (j + 1) / t j) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hj0 hj1_pos)
    rw [← neg_neg (Real.log _), ← Real.log_inv, inv_div] at h1
    have h2 : 1 - t j / t (j + 1) = h / t (j + 1) := by rw [← ht_step]; field_simp [hj1_pos.ne']
    linarith only [h1, h2]
  have hlogt_nn : 0 ≤ Real.log (t (j + 1) / t j) := Real.log_nonneg (by rw [one_le_div hj0]; exact ht_mono.le)
  have hcmp := strip_integrand_compare hA1 hA12 hA2 hg_pos hg_le hg_hi rfl rfl hj_mem hj1_mem ht_mono
    (by rw [ht_step]; exact hLh)
  have hH_int_j : IntervalIntegrable H MeasureTheory.volume (t j) (t (j + 1)) :=
    (hH_cont.mono (by rw [Set.uIcc_of_le ht_mono.le]; exact Set.Icc_subset_Icc hj_mem.1 hj1_mem.2)).intervalIntegrable
  have hconst_int : ∀ c : ℝ, ∫ _ in t j..t (j + 1), c = c * h := fun c => by
    rw [intervalIntegral.integral_const, smul_eq_mul, ht_step, mul_comm]
  have hInt_U : (Real.log (β2 / (1 - t (j + 1) - β2)) - Real.log (α1 / (1 - t (j + 1) - α1))) /
      (t j * (1 - t (j + 1))) * h - (∫ a in t j..t (j + 1), H a) ≤ C2 * h ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on ht_mono.le
      (intervalIntegrable_const.sub hH_int_j) intervalIntegrable_const fun a ha => by
        have := (hcmp a ha).1; rw [ht_step] at this; exact this
    rw [intervalIntegral.integral_sub intervalIntegrable_const hH_int_j, hconst_int, hconst_int] at h1
    linarith only [h1, show C2 * h * h = C2 * h ^ 2 by ring]
  have hInt_L : (∫ a in t j..t (j + 1), H a) -
      (Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2))) /
      (t (j + 1) * (1 - t j)) * h ≤ C2 * h ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on ht_mono.le
      (hH_int_j.sub intervalIntegrable_const) intervalIntegrable_const fun a ha => by
        have := (hcmp a ha).2; rw [ht_step] at this; exact this
    rw [intervalIntegral.integral_sub hH_int_j intervalIntegrable_const, hconst_int, hconst_int] at h1
    linarith only [h1, show C2 * h * h = C2 * h ^ 2 by ring]
  have hU_le : Uj ≤
      (Real.log (β2 / (1 - t (j + 1) - β2)) - Real.log (α1 / (1 - t (j + 1) - α1))) /
        (t j * (1 - t (j + 1))) * h + (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) := by
    dsimp only [Uj]; split_ifs with hlt
    · have hig := (inner_grid_bounds (by omega : 1 ≤ M) hg1_min h1ag2_min hgap_le1
        hα1_ge hlt hβ2_hi hj1_pos.le).1
      have hrew : ∑ k ∈ Finset.range M,
          (1 / (1 - t (j + 1) - sGrid (k + 1))) * Real.log (t (j + 1) / t j) * Real.log (sGrid (k + 1) / sGrid k) =
          Real.log (t (j + 1) / t j) * ∑ k ∈ Finset.range M,
            (1 / (1 - t (j + 1) - sGrid (k + 1))) * Real.log (sGrid (k + 1) / sGrid k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, (1 / (1 - t (j + 1) - sGrid (k + 1))) * Real.log (sGrid (k + 1) / sGrid k) := by
        refine Finset.sum_nonneg fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hs_pos : 0 < sGrid k := by dsimp only [sGrid]; have := lt_of_lt_of_le hg1_min hα1_ge; positivity
        have hs_inc : sGrid k ≤ sGrid (k + 1) := by dsimp only [sGrid]; push_cast; nlinarith only [div_pos (sub_pos.mpr hlt) hM_pos]
        have hs_le : sGrid (k + 1) ≤ β2 := by
          dsimp only [sGrid]
          have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k + 1 ≤ M) : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ))
            (div_nonneg (sub_nonneg.mpr hlt.le) hM_pos.le)
          rw [mul_div_cancel₀ _ hM_pos.ne'] at h1; linarith only [h1]
        have hden : 0 < 1 - t (j + 1) - sGrid (k + 1) := by linarith only [hβ2_hi, h1ag2_min, hs_le]
        have hl : 0 ≤ Real.log (sGrid (k + 1) / sGrid k) := Real.log_nonneg (by rw [one_le_div hs_pos]; exact hs_inc)
        exact mul_nonneg (div_nonneg zero_le_one hden.le) hl
      have h1 := mul_le_mul hlogt_le hig hsum_nn (div_nonneg hh_pos.le hj0.le)
      have h2 : (h / t j) * ((2 / (gap_min * b_lo)) / (M : ℝ)) ≤ (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) := by
        have h2a := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hh_pos.le hA1 hj_mem.1)
          (by positivity : 0 ≤ (2 / (gap_min * b_lo)) / (M : ℝ))
        have h2b : (h / A1) * ((2 / (gap_min * b_lo)) / (M : ℝ)) = (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) := by ring
        linarith only [h2a, h2b]
      have hrew_m : (h / t j) * ((Real.log (β2 / (1 - t (j + 1) - β2)) - Real.log (α1 / (1 - t (j + 1) - α1))) / (1 - t (j + 1))) =
          (Real.log (β2 / (1 - t (j + 1) - β2)) - Real.log (α1 / (1 - t (j + 1) - α1))) / (t j * (1 - t (j + 1))) * h := by
        field_simp [hj0.ne', h1tj1_pos.ne']
      rw [mul_add, hrew_m] at h1
      linarith only [h1, h2]
    · have heq : α1 = β2 := le_antisymm hα1_le_β2 (le_of_not_gt hlt)
      rw [heq, sub_self, zero_div, zero_mul, zero_add]; positivity
  have hL_ge :
      (Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2))) /
        (t (j + 1) * (1 - t j)) * h - (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) ≤ Lj := by
    dsimp only [Lj]; split_ifs with hlt
    · have hβ1_hi : gap_min / 2 ≤ 1 - t j - β1 := by
        have : β1 ≤ β2 := min_le_max; linarith only [this, hβ2_hi, ht_mono]
      have hig := (inner_grid_bounds (by omega : 1 ≤ M) hg1_min h1ag2_min hgap_le1
        (hα1_ge.trans min_le_max) hlt hβ1_hi hj0.le).2
      have hrew : ∑ k ∈ Finset.range M,
          (1 / (1 - t j - rGrid k)) * Real.log (t (j + 1) / t j) * Real.log (rGrid (k + 1) / rGrid k) =
          Real.log (t (j + 1) / t j) * ∑ k ∈ Finset.range M,
            (1 / (1 - t j - rGrid k)) * Real.log (rGrid (k + 1) / rGrid k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hig hlogt_nn
      have hinner_nn : 0 ≤ (Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2))) / (1 - t j) := by
        have hα2_pos : 0 < α2 := lt_of_lt_of_le (lt_of_lt_of_le hg1_min hα1_ge) min_le_max
        have hmono : α2 / (1 - t j - α2) ≤ β1 / (1 - t j - β1) := by
          rw [div_le_div_iff₀ (by linarith only [hβ1_hi, h1ag2_min, hlt]) (by linarith only [hβ1_hi, h1ag2_min])]
          nlinarith only [hlt, h1tj_pos]
        exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (div_pos hα2_pos (by linarith only [hβ1_hi, h1ag2_min, hlt])) hmono)) h1tj_pos.le
      have h2 := mul_le_mul_of_nonneg_right hlogt_ge hinner_nn
      have h3 : Real.log (t (j + 1) / t j) * ((2 / (gap_min * b_lo)) / (M : ℝ)) ≤ (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) := by
        have ha := hlogt_le.trans (div_le_div_of_nonneg_left hh_pos.le hA1 hj_mem.1)
        have h3a := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (2 / (gap_min * b_lo)) / (M : ℝ))
        have h3b : (h / A1) * ((2 / (gap_min * b_lo)) / (M : ℝ)) = (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) := by ring
        linarith only [h3a, h3b]
      have hrew_m : (h / t (j + 1)) * ((Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2))) / (1 - t j)) =
          (Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2))) / (t (j + 1) * (1 - t j)) * h := by
        field_simp [hj1_pos.ne', h1tj_pos.ne']
      rw [mul_sub] at h1; rw [hrew_m] at h2
      linarith only [h1, h2, h3]
    · have hle : β1 ≤ α2 := le_of_not_gt hlt
      have hβ1_pos : 0 < β1 := by
        have h1 := (affine_bounds hj_mem.1 hj_mem.2 (c := c1) (m := m1)).1.trans (hg_le (t j) hj_mem)
        have h2 := (affine_bounds hj1_mem.1 hj1_mem.2 (c := c1) (m := m1)).1.trans (hg_le (t (j + 1)) hj1_mem)
        have : b_lo ≤ β1 := le_min h1 h2; linarith only [this, hg1_min]
      have hα2_lt : α2 < 1 - t j := by
        have h1 : gap_min ≤ 1 - t j - g2 (t j) := gap_affine_bound hj_mem.1 hj_mem.2
        have hα_diff : α2 - α1 = |m1| * h := by
          dsimp only [α1, α2, g1]
          by_cases hm : 0 ≤ m1
          · rw [abs_of_nonneg hm, max_eq_right (by nlinarith only [hm, ht_mono] : c1 + m1 * t j ≤ c1 + m1 * t (j + 1)),
              min_eq_left (by nlinarith only [hm, ht_mono] : c1 + m1 * t j ≤ c1 + m1 * t (j + 1)), ← ht_step]; ring
          · rw [abs_of_neg (lt_of_not_ge hm), max_eq_left (by nlinarith only [hm, ht_mono] : c1 + m1 * t (j + 1) ≤ c1 + m1 * t j),
              min_eq_right (by nlinarith only [hm, ht_mono] : c1 + m1 * t (j + 1) ≤ c1 + m1 * t j), ← ht_step]; ring
        have h2 : α2 ≤ g1 (t j) + |m1| * h := by have : α1 ≤ g1 (t j) := min_le_left _ _; linarith only [this, hα_diff]
        have h3 : |m1| * h ≤ (|m1| + |m2| + 1) * h := mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg m2]) hh_pos.le
        linarith only [h1, h2, h3, hLh_gap, h1ag2_min, hg_le (t j) hj_mem]
      have hmono : β1 / (1 - t j - β1) ≤ α2 / (1 - t j - α2) := by
        rw [div_le_div_iff₀ (by linarith only [hle, hα2_lt]) (by linarith only [hα2_lt])]; nlinarith only [hle, h1tj_pos]
      have hnp : Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2)) ≤ 0 :=
        sub_nonpos.mpr (Real.log_le_log (div_pos hβ1_pos (by linarith only [hle, hα2_lt])) hmono)
      have hterm1 : (Real.log (β1 / (1 - t j - β1)) - Real.log (α2 / (1 - t j - α2))) /
          (t (j + 1) * (1 - t j)) * h ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnp (mul_pos hj1_pos h1tj_pos).le) hh_pos.le
      have hterm2 : 0 ≤ (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) := by positivity
      linarith only [hterm1, hterm2]
  have hbd_M2 : C2 * h ^ 2 + (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) ≤ Ctot / (M : ℝ) ^ 2 := by
    have hA21_le1 : A2 - A1 ≤ 1 := by linarith only [hA1, hA2]
    have h1 : C2 * h ^ 2 ≤ ((A2 - A1) * max 0 C2) / (M : ℝ) ^ 2 := by
      have hc : C2 ≤ max 0 C2 := le_max_right _ _
      have hsq : (A2 - A1) ^ 2 ≤ A2 - A1 := by nlinarith only [hA12, hA21_le1]
      have hm : C2 * (A2 - A1) ^ 2 ≤ (A2 - A1) * max 0 C2 := by
        nlinarith only [hc, hsq, le_max_left (0 : ℝ) C2, hA12]
      calc C2 * h ^ 2 = (C2 * (A2 - A1) ^ 2) / (M : ℝ) ^ 2 := by dsimp only [h]; ring
        _ ≤ ((A2 - A1) * max 0 C2) / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right hm (sq_nonneg _)
    have h2 : (2 / (A1 * gap_min * b_lo)) * (h / (M : ℝ)) =
        ((A2 - A1) * (2 / (A1 * gap_min * b_lo))) / (M : ℝ) ^ 2 := by dsimp only [h]; ring
    have h3 : 0 ≤ (A2 - A1) * 1 / (M : ℝ) ^ 2 := by positivity
    dsimp only [Ctot]
    linarith only [h1, h2, h3, show (A2 - A1) * (max 0 C2 + 2 / (A1 * gap_min * b_lo) + 1) / (M : ℝ) ^ 2 =
      ((A2 - A1) * max 0 C2) / (M : ℝ) ^ 2 + ((A2 - A1) * (2 / (A1 * gap_min * b_lo))) / (M : ℝ) ^ 2 +
      (A2 - A1) * 1 / (M : ℝ) ^ 2 by ring]
  exact ⟨by linarith only [hInt_L, hL_ge, hbd_M2], by linarith only [hInt_U, hU_le, hbd_M2]⟩

/-- Exact limit of `triRegion n A1 A2 g1 g2 / (n / (4 log n))` for affine `g1, g2` with `g1 ≤ g2`. -/
theorem triRegion_affine_tendsto {A1 A2 c1 m1 c2 m2 : ℝ}
    (hA1 : 0 < A1) (hA12 : A1 < A2) (hA2 : A2 < 1 / 2)
    (hg_pos : ∀ a ∈ Set.Icc A1 A2, 0 < c1 + m1 * a)
    (hg_le : ∀ a ∈ Set.Icc A1 A2, c1 + m1 * a ≤ c2 + m2 * a)
    (hg_hi : ∀ a ∈ Set.Icc A1 A2, a + (c2 + m2 * a) < 1) :
    Tendsto (fun n : ℕ =>
      triRegion n A1 A2 (fun a => c1 + m1 * a) (fun a => c2 + m2 * a) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (∫ a in A1..A2,
        (Real.log ((c2 + m2 * a) / (1 - a - (c2 + m2 * a))) -
         Real.log ((c1 + m1 * a) / (1 - a - (c1 + m1 * a)))) / (a * (1 - a)))) := by
  let g1 : ℝ → ℝ := fun a => c1 + m1 * a
  let g2 : ℝ → ℝ := fun a => c2 + m2 * a
  let H : ℝ → ℝ := fun a =>
    (Real.log (g2 a / (1 - a - g2 a)) - Real.log (g1 a / (1 - a - g1 a))) / (a * (1 - a))
  set b_lo : ℝ := min (g1 A1) (g1 A2)
  set gap_min : ℝ := min (1 - A1 - g2 A1) (1 - A2 - g2 A2)
  have hg1_min : 0 < b_lo := lt_min (hg_pos A1 ⟨le_rfl, hA12.le⟩) (hg_pos A2 ⟨hA12.le, le_rfl⟩)
  have h1ag2_min : 0 < gap_min := by
    have h1 := hg_hi A1 ⟨le_rfl, hA12.le⟩; have h2 := hg_hi A2 ⟨hA12.le, le_rfl⟩
    exact lt_min (by linarith) (by linarith)
  have hgap_le1 : gap_min ≤ 1 := by
    have h1 : gap_min ≤ 1 - A1 - g2 A1 := min_le_left _ _
    have h2 : 0 < g2 A1 := lt_of_lt_of_le (hg_pos A1 ⟨le_rfl, hA12.le⟩) (hg_le A1 ⟨le_rfl, hA12.le⟩)
    linarith
  have hH_cont : ContinuousOn H (Set.Icc A1 A2) := by
    have cg1 : Continuous g1 := continuous_const.add (continuous_const.mul continuous_id)
    have cg2 : Continuous g2 := continuous_const.add (continuous_const.mul continuous_id)
    have cd1 : Continuous (fun a => 1 - a - g1 a) := (continuous_const.sub continuous_id).sub cg1
    have cd2 : Continuous (fun a => 1 - a - g2 a) := (continuous_const.sub continuous_id).sub cg2
    have cden : Continuous (fun a : ℝ => a * (1 - a)) := continuous_id.mul (continuous_const.sub continuous_id)
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div cg2.continuousOn cd2.continuousOn fun a ha => by
          show 1 - a - g2 a ≠ 0; linarith [hg_hi a ha]) fun a ha =>
        (div_pos (lt_of_lt_of_le (hg_pos a ha) (hg_le a ha)) (by linarith [hg_hi a ha])).ne')
      (ContinuousOn.log (ContinuousOn.div cg1.continuousOn cd1.continuousOn fun a ha => by
          show 1 - a - g1 a ≠ 0; linarith [hg_le a ha, hg_hi a ha]) fun a ha =>
        (div_pos (hg_pos a ha) (by linarith [hg_le a ha, hg_hi a ha])).ne'))
      cden.continuousOn fun a ha => by
        show a * (1 - a) ≠ 0
        exact (mul_pos (lt_of_lt_of_le hA1 ha.1) (by linarith only [ha.2, hA2])).ne'
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L_lip : ℝ := |m1| + |m2| + 1
  let h_max : ℝ := min (b_lo / 4) (gap_min / 4)
  let C1 : ℝ := (2 / b_lo + 2 / gap_min) * (|m1| + |m2| + 2)
  let C2 : ℝ := 4 / (A1 * (1 - A2)) * (C1 + 1 / (A1 * (1 - A2)) * (Real.log (2 / (b_lo * gap_min)) + 4))
  let Ctot : ℝ := (A2 - A1) * (max 0 C2 + 2 / (A1 * gap_min * b_lo) + 1)
  have hCtot_pos : 0 < Ctot := by dsimp only [Ctot]; positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max 2 (2 * L_lip * (A2 - A1) / h_max)) (4 * Ctot / ε))
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM_gt
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℝ := (A2 - A1) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM_pos
  have hLh : L_lip * h < h_max := by
    have hh_max_pos : 0 < h_max := lt_min (by positivity) (by positivity)
    have h1 : 2 * L_lip * (A2 - A1) / h_max < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM_gt
    have h2 := (div_lt_iff₀ hh_max_pos).mp h1
    dsimp only [h]; rw [show L_lip * ((A2 - A1) / (M : ℝ)) = (L_lip * (A2 - A1)) / (M : ℝ) by ring, div_lt_iff₀ hM_pos]
    have hL_pos : 0 < L_lip := by dsimp only [L_lip]; positivity
    nlinarith only [h2, mul_pos hL_pos (sub_pos.mpr hA12)]
  have hCtot_small : Ctot / (M : ℝ) < ε / 4 := by
    have h1 : 4 * Ctot / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hM_pos]; linarith
  let t : ℕ → ℝ := fun j => A1 + (j : ℝ) * h
  let α1 : ℕ → ℝ := fun j => min (g1 (t j)) (g1 (t (j + 1)))
  let α2 : ℕ → ℝ := fun j => max (g1 (t j)) (g1 (t (j + 1)))
  let β1 : ℕ → ℝ := fun j => min (g2 (t j)) (g2 (t (j + 1)))
  let β2 : ℕ → ℝ := fun j => max (g2 (t j)) (g2 (t (j + 1)))
  let sGrid : ℕ → ℕ → ℝ := fun j k => α1 j + (k : ℝ) * ((β2 j - α1 j) / (M : ℝ))
  let rGrid : ℕ → ℕ → ℝ := fun j k => α2 j + (k : ℝ) * ((β1 j - α2 j) / (M : ℝ))
  let U_piece : ℕ → ℝ := fun j =>
    if α1 j < β2 j then
      ∑ k ∈ Finset.range M,
        (1 / (1 - t (j + 1) - sGrid j (k + 1))) * Real.log (t (j + 1) / t j) * Real.log (sGrid j (k + 1) / sGrid j k)
    else 0
  let L_piece : ℕ → ℝ := fun j =>
    if α2 j < β1 j then
      ∑ k ∈ Finset.range M,
        (1 / (1 - t j - rGrid j k)) * Real.log (t (j + 1) / t j) * Real.log (rGrid j (k + 1) / rGrid j k)
    else 0
  have ht0 : t 0 = A1 := by simp [t]
  have htM : t M = A2 := by dsimp only [t, h]; field_simp [hM_pos.ne']; ring
  have ht_step : ∀ j, t (j + 1) - t j = h := fun j => by dsimp only [t]; push_cast; ring
  have ht_mono : ∀ j, t j < t (j + 1) := fun j => by linarith [ht_step j, hh_pos]
  have ht_mem : ∀ j ≤ M, t j ∈ Set.Icc A1 A2 := fun j hj => by
    dsimp only [t]; constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) j, hh_pos]
    · have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j : ℝ) ≤ (M : ℝ)) hh_pos.le
      have hMh : (M : ℝ) * h = A2 - A1 := by dsimp only [h]; field_simp [hM_pos.ne']
      linarith
  have hα1_ge : ∀ j < M, b_lo ≤ α1 j := fun j hj =>
    le_min (affine_bounds (ht_mem j (by omega)).1 (ht_mem j (by omega)).2).1
      (affine_bounds (ht_mem (j + 1) (by omega)).1 (ht_mem (j + 1) (by omega)).2).1
  have hα1_le_β2 : ∀ j < M, α1 j ≤ β2 j := fun j hj =>
    (min_le_left _ _).trans ((hg_le (t j) (ht_mem j (by omega))).trans (le_max_left _ _))
  have hβ2_hi : ∀ j < M, gap_min / 2 ≤ 1 - t (j + 1) - β2 j := fun j hj => by
    have hm1 := ht_mem (j + 1) (by omega)
    have h2 : gap_min ≤ 1 - t (j + 1) - g2 (t (j + 1)) := gap_affine_bound hm1.1 hm1.2
    have hβ_diff : β2 j - β1 j = |m2| * h := by
      dsimp only [β1, β2, g2]
      by_cases hm : 0 ≤ m2
      · rw [abs_of_nonneg hm, max_eq_right (by nlinarith only [hm, ht_mono j] : c2 + m2 * t j ≤ c2 + m2 * t (j + 1)),
          min_eq_left (by nlinarith only [hm, ht_mono j] : c2 + m2 * t j ≤ c2 + m2 * t (j + 1)), ← ht_step j]; ring
      · rw [abs_of_neg (lt_of_not_ge hm), max_eq_left (by nlinarith only [hm, ht_mono j] : c2 + m2 * t (j + 1) ≤ c2 + m2 * t j),
          min_eq_right (by nlinarith only [hm, ht_mono j] : c2 + m2 * t (j + 1) ≤ c2 + m2 * t j), ← ht_step j]; ring
    have hβ_le : β2 j ≤ g2 (t (j + 1)) + |m2| * h := by
      have : β1 j ≤ g2 (t (j + 1)) := min_le_right _ _; linarith only [this, hβ_diff]
    have : |m2| * h ≤ L_lip * h := mul_le_mul_of_nonneg_right (by dsimp only [L_lip]; linarith only [abs_nonneg m1]) hh_pos.le
    have : L_lip * h < gap_min / 4 := lt_of_lt_of_le hLh (min_le_right _ _)
    linarith only [h2, hβ_le, ‹|m2| * h ≤ L_lip * h›, this, h1ag2_min]
  -- Step 1: Compare `∑ L_piece` and `∑ U_piece` with `∫ a in A1..A2, H a`:
  have hint_sand :
      (∫ a in A1..A2, H a) - (∑ j ∈ Finset.range M, L_piece j) < ε / 4 ∧
      (∑ j ∈ Finset.range M, U_piece j) - (∫ a in A1..A2, H a) < ε / 4 := by
    have hint_split : ∫ a in A1..A2, H a = ∑ j ∈ Finset.range M, ∫ a in t j..t (j + 1), H a := by
      have htele : ∀ m ≤ M, ∑ j ∈ Finset.range m, ∫ a in t j..t (j + 1), H a = ∫ a in A1..t m, H a := by
        intro m hm; induction m with
        | zero => simp [ht0]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hc1 : IntervalIntegrable H MeasureTheory.volume A1 (t k) :=
            (hH_cont.mono (by rw [Set.uIcc_of_le (ht_mem k (by omega)).1]; exact Set.Icc_subset_Icc le_rfl (ht_mem k (by omega)).2)).intervalIntegrable
          have hc2 : IntervalIntegrable H MeasureTheory.volume (t k) (t (k + 1)) :=
            (hH_cont.mono (by rw [Set.uIcc_of_le (ht_mono k).le]; exact Set.Icc_subset_Icc (ht_mem k (by omega)).1 (ht_mem (k + 1) hm).2)).intervalIntegrable
          exact intervalIntegral.integral_add_adjacent_intervals hc1 hc2
      rw [htele M le_rfl, htM]
    have hstrip : ∀ j ∈ Finset.range M,
        (∫ a in t j..t (j + 1), H a) - L_piece j ≤ Ctot / (M : ℝ) ^ 2 ∧
        U_piece j - (∫ a in t j..t (j + 1), H a) ≤ Ctot / (M : ℝ) ^ 2 := fun j hj =>
      strip_piece_error hM2 hA1 hA12 hA2 hg_pos hg_le hg_hi hH_cont hLh (Finset.mem_range.mp hj)
    rw [hint_split, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsum_const : ∑ _ ∈ Finset.range M, Ctot / (M : ℝ) ^ 2 = Ctot / (M : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    constructor
    · exact (Finset.sum_le_sum fun j hj => (hstrip j hj).1).trans_lt (by rw [hsum_const]; exact hCtot_small)
    · exact (Finset.sum_le_sum fun j hj => (hstrip j hj).2).trans_lt (by rw [hsum_const]; exact hCtot_small)
  -- Step 2: Combine `triRegion_box_sandwich` with `triBox_bounds` for each `(j, k)`!
  have hU_nn : 0 ≤ ∑ j ∈ Finset.range M, U_piece j := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp only [U_piece]; split_ifs with hlt
    · refine Finset.sum_nonneg fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hs_pos : 0 < sGrid j k := by dsimp only [sGrid]; have := lt_of_lt_of_le hg1_min (hα1_ge j hj); positivity
      have hs_inc : sGrid j k ≤ sGrid j (k + 1) := by dsimp only [sGrid]; push_cast; nlinarith [div_pos (sub_pos.mpr hlt) hM_pos]
      have hs_le : sGrid j (k + 1) ≤ β2 j := by
        dsimp only [sGrid]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k + 1 ≤ M) : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ))
          (div_nonneg (sub_nonneg.mpr hlt.le) hM_pos.le)
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
      have hden : 0 < 1 - t (j + 1) - sGrid j (k + 1) := by linarith [hβ2_hi j hj, hs_le]
      have hl1 : 0 ≤ Real.log (t (j + 1) / t j) := Real.log_nonneg (by
        rw [one_le_div (lt_of_lt_of_le hA1 (ht_mem j (by omega)).1)]; exact (ht_mono j).le)
      have hl2 : 0 ≤ Real.log (sGrid j (k + 1) / sGrid j k) := Real.log_nonneg (by rw [one_le_div hs_pos]; exact hs_inc)
      positivity
    · exact le_rfl
  have hL_nn : 0 ≤ ∑ j ∈ Finset.range M, L_piece j := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp only [L_piece]; split_ifs with hlt
    · refine Finset.sum_nonneg fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hr_pos : 0 < rGrid j k := by
        dsimp only [rGrid]
        have := lt_of_lt_of_le (lt_of_lt_of_le hg1_min (hα1_ge j hj)) min_le_max; positivity
      have hr_inc : rGrid j k ≤ rGrid j (k + 1) := by dsimp only [rGrid]; push_cast; nlinarith [div_pos (sub_pos.mpr hlt) hM_pos]
      have hr_le : rGrid j k ≤ β2 j := by
        dsimp only [rGrid]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k ≤ M) : (k : ℝ) ≤ (M : ℝ))
          (div_nonneg (sub_nonneg.mpr hlt.le) hM_pos.le)
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this
        have : β1 j ≤ β2 j := min_le_max; linarith
      have hden : 0 < 1 - t j - rGrid j k := by linarith [hβ2_hi j hj, hr_le, ht_mono j]
      have hl1 : 0 ≤ Real.log (t (j + 1) / t j) := Real.log_nonneg (by
        rw [one_le_div (lt_of_lt_of_le hA1 (ht_mem j (by omega)).1)]; exact (ht_mono j).le)
      have hl2 : 0 ≤ Real.log (rGrid j (k + 1) / rGrid j k) := Real.log_nonneg (by rw [one_le_div hr_pos]; exact hr_inc)
      positivity
    · exact le_rfl
  let δ : ℝ := min (1 / 4) (ε / (4 * ((∑ j ∈ Finset.range M, U_piece j) + (∑ j ∈ Finset.range M, L_piece j) + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le2 : δ ≤ ε / (4 * ((∑ j ∈ Finset.range M, U_piece j) + (∑ j ∈ Finset.range M, L_piece j) + 1)) := min_le_right _ _
  have hU_ev : ∀ j ∈ Finset.range M, ∀ᶠ n : ℕ in atTop,
      α1 j < β2 j → ∀ k ∈ Finset.range M,
        triBox n (t j) (t (j + 1)) (sGrid j k) (sGrid j (k + 1)) / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
          (1 + δ) * (1 / (1 - t (j + 1) - sGrid j (k + 1))) *
            Real.log (t (j + 1) / t j) * Real.log (sGrid j (k + 1) / sGrid j k) := by
    intro j hj; rw [Finset.mem_range] at hj
    by_cases hlt : α1 j < β2 j
    · have hpk : ∀ k ∈ Finset.range M, ∀ᶠ n : ℕ in atTop,
          triBox n (t j) (t (j + 1)) (sGrid j k) (sGrid j (k + 1)) / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
            (1 + δ) * (1 / (1 - t (j + 1) - sGrid j (k + 1))) *
              Real.log (t (j + 1) / t j) * Real.log (sGrid j (k + 1) / sGrid j k) := by
        intro k hk; rw [Finset.mem_range] at hk
        have ht_pos : 0 < t j := lt_of_lt_of_le hA1 (ht_mem j (by omega)).1
        have hs_pos : 0 < sGrid j k := by dsimp only [sGrid]; have := lt_of_lt_of_le hg1_min (hα1_ge j hj); positivity
        have hs_inc : sGrid j k < sGrid j (k + 1) := by dsimp only [sGrid]; push_cast; nlinarith [div_pos (sub_pos.mpr hlt) hM_pos]
        have hs_le : sGrid j (k + 1) ≤ β2 j := by
          dsimp only [sGrid]
          have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k + 1 ≤ M) : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ))
            (div_nonneg (sub_nonneg.mpr hlt.le) hM_pos.le)
          rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
        filter_upwards [triBox_bounds ht_pos (ht_mono j) hs_pos hs_inc (by linarith [hβ2_hi j hj, hs_le]) hδ_pos] with n hn
        exact hn.2
      filter_upwards [(Finset.eventually_all (Finset.range M)).mpr hpk] with n hn _ k hk; exact hn k hk
    · exact Eventually.of_forall fun _ h => absurd h hlt
  have hL_ev : ∀ j ∈ Finset.range M, ∀ᶠ n : ℕ in atTop,
      α2 j < β1 j → ∀ k ∈ Finset.range M,
        (1 - δ) * (1 / (1 - t j - rGrid j k)) *
            Real.log (t (j + 1) / t j) * Real.log (rGrid j (k + 1) / rGrid j k) ≤
          triBox n (t j) (t (j + 1)) (rGrid j k) (rGrid j (k + 1)) / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    intro j hj; rw [Finset.mem_range] at hj
    by_cases hlt : α2 j < β1 j
    · have hpk : ∀ k ∈ Finset.range M, ∀ᶠ n : ℕ in atTop,
          (1 - δ) * (1 / (1 - t j - rGrid j k)) *
              Real.log (t (j + 1) / t j) * Real.log (rGrid j (k + 1) / rGrid j k) ≤
            triBox n (t j) (t (j + 1)) (rGrid j k) (rGrid j (k + 1)) / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
        intro k hk; rw [Finset.mem_range] at hk
        have ht_pos : 0 < t j := lt_of_lt_of_le hA1 (ht_mem j (by omega)).1
        have hr_pos : 0 < rGrid j k := by
          dsimp only [rGrid]
          have := lt_of_lt_of_le (lt_of_lt_of_le hg1_min (hα1_ge j hj)) min_le_max; positivity
        have hr_inc : rGrid j k < rGrid j (k + 1) := by dsimp only [rGrid]; push_cast; nlinarith [div_pos (sub_pos.mpr hlt) hM_pos]
        have hr_le : rGrid j (k + 1) ≤ β2 j := by
          dsimp only [rGrid]
          have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : k + 1 ≤ M) : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ))
            (div_nonneg (sub_nonneg.mpr hlt.le) hM_pos.le)
          rw [mul_div_cancel₀ _ hM_pos.ne'] at this
          have : β1 j ≤ β2 j := min_le_max; linarith
        filter_upwards [triBox_bounds ht_pos (ht_mono j) hr_pos hr_inc (by linarith [hβ2_hi j hj, hr_le]) hδ_pos] with n hn
        exact hn.1
      filter_upwards [(Finset.eventually_all (Finset.range M)).mpr hpk] with n hn _ k hk; exact hn k hk
    · exact Eventually.of_forall fun _ h => absurd h hlt
  have hall := (eventually_ge_atTop 2).and (((Finset.eventually_all (Finset.range M)).mpr hU_ev).and
    ((Finset.eventually_all (Finset.range M)).mpr hL_ev))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N0, hN0⟩ := hall
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hn2, hU_n, hL_n⟩ := hN0 n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  obtain ⟨hsand_lo, hsand_hi⟩ := triRegion_box_sandwich (c1 := c1) (m1 := m1) (c2 := c2) (m2 := m2) hn2 (by omega : 1 ≤ M) hA12
  have hsand_lo' : (∑ j ∈ Finset.range M,
      if α2 j < β1 j then ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (rGrid j k) (rGrid j (k + 1)) else 0) /
      ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      triRegion n A1 A2 g1 g2 / ((n : ℝ) / (4 * Real.log (n : ℝ))) :=
    div_le_div_of_nonneg_right hsand_lo hscale_pos.le
  have hsand_hi' : triRegion n A1 A2 g1 g2 / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      (∑ j ∈ Finset.range M,
        if α1 j < β2 j then ∑ k ∈ Finset.range M, triBox n (t j) (t (j + 1)) (sGrid j k) (sGrid j (k + 1)) else 0) /
      ((n : ℝ) / (4 * Real.log (n : ℝ))) :=
    div_le_div_of_nonneg_right hsand_hi hscale_pos.le
  have hlo_bound : (1 - δ) * (∑ j ∈ Finset.range M, L_piece j) ≤
      triRegion n A1 A2 g1 g2 / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    refine le_trans ?_ hsand_lo'
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    dsimp only [L_piece]; split_ifs with hlt
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_bd := hL_n j hj hlt k hk
      simpa only [mul_assoc] using hk_bd
    · simp only [mul_zero, zero_div, le_rfl]
  have hhi_bound : triRegion n A1 A2 g1 g2 / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      (1 + δ) * (∑ j ∈ Finset.range M, U_piece j) := by
    refine hsand_hi'.trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    dsimp only [U_piece]; split_ifs with hlt
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_bd := hU_n j hj hlt k hk
      simpa only [mul_assoc] using hk_bd
    · simp only [mul_zero, zero_div, le_rfl]
  have hδS : δ * ((∑ j ∈ Finset.range M, U_piece j) + (∑ j ∈ Finset.range M, L_piece j) + 1) ≤ ε / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * ((∑ j ∈ Finset.range M, U_piece j) + (∑ j ∈ Finset.range M, L_piece j) + 1))).mp hδ_le2
    linarith only [this]
  rw [Real.dist_eq, abs_lt]
  have hδL : δ * (∑ j ∈ Finset.range M, L_piece j) ≤ ε / 4 := by
    nlinarith only [hδS, hδ_pos, hU_nn]
  have hδU : δ * (∑ j ∈ Finset.range M, U_piece j) ≤ ε / 4 := by
    nlinarith only [hδS, hδ_pos, hL_nn]
  exact ⟨by linarith only [hlo_bound, hint_sand.1, hδL, hε],
    by linarith only [hhi_bound, hint_sand.2, hδU, hε]⟩

end Conjectures.TriangleLogSaving.Cp01
