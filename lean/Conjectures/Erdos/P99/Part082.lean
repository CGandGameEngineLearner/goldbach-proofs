import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part080
import Conjectures.Erdos.P99.Part081

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Exchange.RimCount
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α φ : ℤ → ℝ} {o : R2d}
theorem IsAngles.shift (hα : IsAngles k v α) (m : ℤ) : IsAngles k v fun i => α i + 2 * π * m where
  dir i := by
    rw [show α i + 2 * π * m = α i + m * (2 * π) by ring, e_add_int_two_pi]
    exact hα.dir i
  lo i := by linarith [hα.lo i]
  hi i := by linarith [hα.hi i]
  period i := by linarith [hα.period i]
theorem IsPolar.shift (hφ : IsPolar A v α o φ) (m : ℤ) : IsPolar A v (fun i => α i + 2 * π * m) o fun i => φ i + 2 * π * m where
  polar i := by
    rw [show φ i + 2 * π * m = φ i + m * (2 * π) by ring, e_add_int_two_pi]
    exact hφ.polar i
  near i := by
    rw [show φ i + 2 * π * m - (α i + 2 * π * m - π / 2) = φ i - (α i - π / 2) by ring]
    exact hφ.near i
  near_next i := by
    rw [show φ (i + 1) + 2 * π * m - (α i + 2 * π * m - π / 2) = φ (i + 1) - (α i - π / 2) by ring]
    exact hφ.near_next i
  period i := by linarith [hφ.period i]
  step i := by
    rw [show φ (i + 1) + 2 * π * m - (φ i + 2 * π * m) = φ (i + 1) - φ i by ring]
    exact hφ.step i
namespace Exchange
noncomputable section
theorem cnt_bd_mono (hα : IsAngles k v α) (N : ℕ) : Monotone (bd α N) := fun i j hij =>
  hα.strictMono.monotone (by exact_mod_cast Nat.mul_le_mul_right N hij)
theorem bd_mem_round (hα : IsAngles k v α) {N j : ℕ} (hj : j < k / N) : α 0 ≤ bd α N j ∧ bd α N j < α 0 + 2 * π := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hj
    · exact h
  have h1 : j * N < k := by
    have h2 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hj)
    have h3 := Nat.div_mul_le_self k N
    rw [Nat.succ_mul] at h2
    omega
  refine ⟨hα.strictMono.monotone (by positivity), ?_⟩
  have h4 := hα.period 0
  rw [zero_add] at h4
  rw [← h4]
  exact hα.strictMono (by exact_mod_cast h1)
theorem cnt_sum_turn_le (hα : IsAngles k v α) (N : ℕ) : ∑ j ∈ Finset.range (k / N), (bd α N (j + 1) - bd α N j) ≤ 2 * π := by
  rw [Finset.sum_range_sub]
  have h1 : bd α N (k / N) ≤ α k := hα.strictMono.monotone (by exact_mod_cast Nat.div_mul_le_self k N)
  have h2 : bd α N 0 = α 0 := by simp [bd]
  have h3 := hα.period 0
  rw [zero_add] at h3
  linarith
theorem card_not_flat_le (hα : IsAngles k v α) (N : ℕ) {β : ℝ} (hβ : 0 < β) [DecidablePred fun j => ¬ Flat α N β j] :
    (((Finset.range (k / N)).filter fun j => ¬ Flat α N β j).card : ℝ) ≤ 2 * π / β := by
  rw [le_div_iff₀ hβ, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ (fun j => bd α N (j + 1) - bd α N j) β fun j hj => ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_).trans (cnt_sum_turn_le hα N))
  · exact (not_le.1 (Finset.mem_filter.1 hj).2).le
  · exact sub_nonneg.2 (cnt_bd_mono hα N (Nat.le_succ j))
theorem cnt_of_mem_filter {p : ℕ → Prop} {_ : DecidablePred p} {S : Finset ℕ} {j : ℕ} (hj : j ∈ S.filter p) : p j :=
  (Finset.mem_filter.1 hj).2
theorem cnt_multiples {N : ℕ} (hN : 0 < N) {m n : ℤ} (hmn : m ≤ n) (S : Finset ℕ)
    (hS : ∀ j ∈ S, m ≤ ((j * N : ℕ) : ℤ) ∧ ((j * N : ℕ) : ℤ) < n) : (S.card : ℝ) ≤ ((n : ℝ) - m) / N + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : S.card ≤ (Finset.Ico ⌈(m : ℝ) / N⌉ ⌈(n : ℝ) / N⌉).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ)) (fun j hj => ?_) (fun a _ b _ hab => Nat.cast_injective hab)
    obtain ⟨h2, h3⟩ := hS j hj
    have h2' : (m : ℝ) ≤ j * N := by exact_mod_cast h2
    have h3' : (j : ℝ) * N < n := by exact_mod_cast h3
    simp only [Finset.coe_Ico, Set.mem_Ico]
    refine ⟨Int.ceil_le.2 ?_, Int.lt_ceil.2 ?_⟩
    · rw [div_le_iff₀ hN0]
      exact_mod_cast h2'
    · rw [lt_div_iff₀ hN0]
      exact_mod_cast h3'
  rw [Int.card_Ico] at h1
  have hle : ⌈(m : ℝ) / N⌉ ≤ ⌈(n : ℝ) / N⌉ := Int.ceil_le_ceil (div_le_div_of_nonneg_right (by exact_mod_cast hmn) hN0.le)
  have h4 : (S.card : ℤ) ≤ ⌈(n : ℝ) / N⌉ - ⌈(m : ℝ) / N⌉ := by omega
  have h5 : (S.card : ℝ) ≤ (⌈(n : ℝ) / N⌉ : ℝ) - ⌈(m : ℝ) / N⌉ := by exact_mod_cast h4
  have h6 := Int.ceil_lt_add_one ((n : ℝ) / N)
  have h7 := Int.le_ceil ((m : ℝ) / N)
  rw [sub_div]
  linarith
theorem card_block_directions_le (h : Hoop A k v) (hα : IsAngles k v α) (hφ : IsPolar A v α o φ) (hD : 400 ≤ Metric.diam (A : Set R2d)) {N : ℕ}
    (hN : 0 < N) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π) [DecidablePred fun j => a ≤ bd α N j ∧ bd α N j < b] :
    (((Finset.range (k / N)).filter fun j => a ≤ bd α N j ∧ bd α N j < b).card : ℝ) ≤
      (Metric.diam (A : Set R2d) / 2 * (b - a) + 10 * (Metric.diam (A : Set R2d) / √√(Metric.diam (A : Set R2d)))) / N + 1 := by
  obtain ⟨m, n, h1, -, h3, h4⟩ := hφ.count_directions h hα hD hab hb
  refine (cnt_multiples hN h1 _ fun j hj => (h3 _).1 (cnt_of_mem_filter hj)).trans ?_
  have h5 := (abs_le.1 h4).2
  gcongr
  linarith
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Exchange.RimCover
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem cov_bf_zero (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) :
    bf v α N η j z 0 = N - inner ℝ (z - bv v N j) (e (bd α N j)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  rw [inner_eq]
  simp only [bf, fr, rot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_neg,
    Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (N : ℝ) * h
theorem cov_bf_one (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) :
    bf v α N η j z 1 = η - inner ℝ (z - bv v N j) (e (bd α N j + π / 2)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  rw [inner_eq]
  simp only [bf, fr, rot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.cos_neg,
    Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination η * h
theorem cov_below (h : Hoop A k v) (hα : IsAngles k v α) (N : ℕ) (η : ℝ) (j : ℕ) {z : R2d} (hz : z ∈ convexHull ℝ (A : Set R2d)) :
    bf v α N η j z 1 ≤ η := by
  have h1 := h.hull_left (((j * N : ℕ) : ℤ) : ZMod k) hz
  have h2 := hα.dir ((j * N : ℕ) : ℤ)
  rw [Int.cast_add, Int.cast_one] at h2
  rw [h2, ← inner_J_left, J_e, real_inner_comm] at h1
  rw [cov_bf_one]
  have h3 : 0 ≤ inner ℝ (z - bv v N j) (e (bd α N j + π / 2)) := h1
  linarith
theorem cov_norm_chord (hα : IsAngles k v α) (c : ℤ) (n : ℕ) : ‖v ((c + n : ℤ) : ZMod k) - v (c : ZMod k)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hα.dir (c + n)
    have h2 : v ((c + (n + 1 : ℕ) : ℤ) : ZMod k) - v (c : ZMod k) = e (α (c + n)) + (v ((c + n : ℤ) : ZMod k) - v (c : ZMod k)) := by
      rw [← h1, show (c + (n + 1 : ℕ) : ℤ) = c + n + 1 by push_cast; ring]
      abel
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h3 : ((n + 1 : ℕ) : ℝ) = n + 1 := Nat.cast_succ n
    rw [norm_e, h3]
    linarith
theorem cov_point (hα : IsAngles k v α) (c : ℤ) (r : ℕ) (t : ℝ) {q : R2d}
    (hq : q = v ((c + r : ℤ) : ZMod k) + t • (v ((c + r + 1 : ℤ) : ZMod k) - v ((c + r : ℤ) : ZMod k))) :
    q - v (c : ZMod k) = (v ((c + r : ℤ) : ZMod k) - v (c : ZMod k)) + t • e (α (c + r)) := by
  rw [hq, hα.dir]
  abel
theorem cov_norm (hα : IsAngles k v α) (c : ℤ) (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t) {q : R2d}
    (hq : q = v ((c + r : ℤ) : ZMod k) + t • (v ((c + r + 1 : ℤ) : ZMod k) - v ((c + r : ℤ) : ZMod k))) :
    ‖q - v (c : ZMod k)‖ ≤ r + t := by
  rw [cov_point hα c r t hq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
  linarith [cov_norm_chord hα c r]
theorem cov_inner (hα : IsAngles k v α) (u : R2d) (m : ℝ) (c : ℤ) (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (h : ∀ i, c ≤ i → i ≤ c + r → m ≤ inner ℝ (e (α i)) u) {q : R2d}
    (hq : q = v ((c + r : ℤ) : ZMod k) + t • (v ((c + r + 1 : ℤ) : ZMod k) - v ((c + r : ℤ) : ZMod k))) :
    (r + t) * m ≤ inner ℝ (q - v (c : ZMod k)) u := by
  have h1 := hα.le_inner_chord u m c r fun i h2 h3 => h i h2 h3.le
  have h2 := mul_le_mul_of_nonneg_left (h (c + r) (by omega) le_rfl) ht0
  rw [cov_point hα c r t hq, inner_add_left, real_inner_smul_left]
  linarith
theorem cov_frontier {K : Set R2d} (hK : IsClosed K) {z x : R2d} (hz : z ∈ K) (hx : x ∉ interior K) :
    ∃ q ∈ frontier K, dist z q ≤ dist z x := by
  by_cases hzi : z ∈ interior K
  · by_cases hxK : x ∈ K
    · exact ⟨x, ⟨subset_closure hxK, hx⟩, le_rfl⟩
    · obtain ⟨y, hy, hyF⟩ := exists_frontier hzi (o := x) (by rwa [hK.closure_eq])
      refine ⟨y, hyF, ?_⟩
      rw [segment_eq_image'] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm z x, dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · exact ⟨z, ⟨subset_closure hz, hzi⟩, by rw [dist_self]; exact dist_nonneg⟩
theorem cov_cover (h : Hoop A k v) (hα : IsAngles k v α) {N : ℕ} (hN : 0 < N) {η β : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ : N * β ≤ 1)
    {z x : R2d} (hz : z ∈ convexHull ℝ (A : Set R2d)) (hx : x ∉ interior (convexHull ℝ (A : Set R2d))) (hzx : dist z x ≤ 1) :
    ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
      ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2) := by
  have := h.neZero
  obtain ⟨q, hqF, hzq⟩ := cov_frontier (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hz hx
  replace hzq := hzq.trans hzx
  obtain ⟨i, hi⟩ := h.frontier_hull hqF
  have hik : i.val < k := ZMod.val_lt i
  obtain ⟨j, hj⟩ : ∃ j, j = i.val / N := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = i.val % N := ⟨_, rfl⟩
  have hrN : r < N := hr ▸ Nat.mod_lt _ hN
  have hijr : i.val = j * N + r := by
    rw [hj, hr, mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hjk : j ≤ k / N := hj ▸ Nat.div_le_div_right hik.le
  have hcast : ((((j * N : ℕ) : ℤ) + r : ℤ) : ZMod k) = i := by
    rw [show (((j * N : ℕ) : ℤ) + r : ℤ) = ((i.val : ℕ) : ℤ) by rw [hijr]; push_cast; ring, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [segment_eq_image'] at hi
  obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hi
  have hq : q = v ((((j * N : ℕ) : ℤ) + r : ℤ) : ZMod k) +
      t • (v ((((j * N : ℕ) : ℤ) + r + 1 : ℤ) : ZMod k) - v ((((j * N : ℕ) : ℤ) + r : ℤ) : ZMod k)) := by
    rw [Int.cast_add (((j * N : ℕ) : ℤ) + r : ℤ) 1, Int.cast_one, hcast]
    exact hqt.symm
  have hrt : (r : ℝ) + t ≤ N := by
    have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
    linarith
  have hrt0 : 0 ≤ (r : ℝ) + t := by positivity
  have hnorm : ‖q - bv v N j‖ ≤ N := (cov_norm hα _ r ht0 hq).trans hrt
  refine ⟨j, hjk, ?_⟩
  by_cases hcase : j < k / N ∧ Flat α N β j
  · left
    obtain ⟨hjlt, hflat⟩ := hcase
    refine ⟨hjlt, hflat, ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hβ1 : β ≤ 1 := by nlinarith
    have hpi := Real.pi_gt_three
    have hdir : ∀ s : ℤ, ((j * N : ℕ) : ℤ) ≤ s → s ≤ ((j * N : ℕ) : ℤ) + r → 0 ≤ α s - bd α N j ∧ α s - bd α N j ≤ β := by
      intro s h1 h2
      have h3 : bd α N j ≤ α s := hα.strictMono.monotone h1
      have h4 : α s ≤ bd α N (j + 1) := hα.strictMono.monotone (by push_cast at h2 ⊢; linarith [(by exact_mod_cast hrN : (r : ℤ) < N)])
      have h5 : bd α N (j + 1) - bd α N j ≤ β := hflat
      constructor <;> linarith
    have hsin : ∀ s : ℤ, inner ℝ (e (α s)) (e (bd α N j + π / 2)) = Real.sin (α s - bd α N j) := by
      intro s
      rw [inner_e_e, show α s - (bd α N j + π / 2) = (α s - bd α N j) - π / 2 by ring, Real.cos_sub_pi_div_two]
    have X0 : 0 ≤ inner ℝ (q - bv v N j) (e (bd α N j)) := by
      have := cov_inner hα (e (bd α N j)) 0 _ r ht0 (fun s h1 h2 => by
        obtain ⟨h3, h4⟩ := hdir s h1 h2
        rw [inner_e_e]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)) hq
      rw [mul_zero] at this
      exact this
    have X1 : inner ℝ (q - bv v N j) (e (bd α N j)) ≤ N := by
      have := real_inner_le_norm (q - bv v N j) (e (bd α N j))
      rw [norm_e, mul_one] at this
      exact this.trans hnorm
    have Y1 : inner ℝ (q - bv v N j) (e (bd α N j + π / 2)) ≤ 1 := by
      have h0 := cov_inner hα (-e (bd α N j + π / 2)) (-β) _ r ht0 (fun s h1 h2 => by
        obtain ⟨h3, h4⟩ := hdir s h1 h2
        rw [inner_neg_right, hsin]
        linarith [Real.sin_le h3]) hq
      rw [inner_neg_right] at h0
      have h1 : inner ℝ (q - bv v N j) (e (bd α N j + π / 2)) ≤ (r + t) * β := by
        have h2 : (r + t) * -β ≤ -inner ℝ (q - bv v N j) (e (bd α N j + π / 2)) := h0
        linarith
      exact h1.trans ((mul_le_mul_of_nonneg_right hrt hβ0).trans hβ)
    have hstep : ∀ a : ℝ, |inner ℝ (z - bv v N j) (e a) - inner ℝ (q - bv v N j) (e a)| ≤ 1 := by
      intro a
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_e, mul_one, ← dist_eq_norm]
      exact hzq
    have s0 := abs_le.1 (hstep (bd α N j))
    have s1 := abs_le.1 (hstep (bd α N j + π / 2))
    rw [cov_bf_zero, cov_bf_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [s0.1, s0.2, s1.2]
  · right
    constructor
    · by_cases h1 : j < k / N
      · exact Or.inr fun h2 => hcase ⟨h1, h2⟩
      · exact Or.inl (le_antisymm hjk (not_lt.1 h1))
    · have h1 := dist_triangle z q (bv v N j)
      rw [dist_eq_norm q] at h1
      linarith
theorem block_below : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > (0 : ℝ), ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ →
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set R2d) → ∀ j, ∀ z ∈ convexHull ℝ (A : Set R2d), bf v α N η j z 1 ≤ η :=
  fun N _ η _ _ _ _ => ⟨1, one_pos, 400, le_rfl, fun _ _ _ _ _ _ _ _ _ h hα _ _ _ j _ hz => cov_below h hα N η j hz⟩
theorem block_cover : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > (0 : ℝ), ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ →
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set R2d) →
      ∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∉ interior (convexHull ℝ (A : Set R2d)), dist z x ≤ 1 →
        ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
          ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2) := by
  intro N B η hN _ hη _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨1 / N, by positivity, 400, le_rfl, ?_⟩
  intro β hβ0 hβ A k v α o φ h hα _ _ _ z hz x hx hzx
  refine cov_cover h hα (by omega) hη hβ0.le ?_ hz hx hzx
  rw [le_div_iff₀ hN0] at hβ
  linarith
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Exchange.RimInside
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α φ : ℤ → ℝ} {o : R2d}
namespace RimBlock
theorem bf_zero (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) :
    bf v α N η j z 0 = N - inner ℝ (z - bv v N j) (e (bd α N j)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  simp only [bf, fr, rot, inner_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord,
    e_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (N : ℝ) * h
theorem bf_one (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) :
    bf v α N η j z 1 = η - inner ℝ (z - bv v N j) (e (bd α N j + π / 2)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  simp only [bf, fr, rot, inner_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord,
    e_one_coord, Real.cos_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination η * h
theorem cross_frame (γ : ℝ) (u w : R2d) :
    cross u w = inner ℝ u (e γ) * inner ℝ w (e (γ + π / 2)) - inner ℝ u (e (γ + π / 2)) * inner ℝ w (e γ) := by
  have h := Real.sin_sq_add_cos_sq γ
  simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (-(u 0 * w 1 - u 1 * w 0)) * h
theorem cross_e_frame (γ ξ : ℝ) (w : R2d) :
    cross (e (γ - π / 2 + ξ)) w = Real.cos ξ * inner ℝ w (e γ) + Real.sin ξ * inner ℝ w (e (γ + π / 2)) := by
  rw [show γ - π / 2 + ξ = γ + ξ - π / 2 by ring]
  simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  rw [Real.cos_add, Real.sin_add]
  ring
theorem cross_corner (hφ : IsPolar A v α o φ) (i : ℤ) (γ : ℝ) (z : R2d) :
    cross (e (φ i)) (z - o) = Real.cos (φ i - (γ - π / 2)) * inner ℝ (z - v (i : ZMod k)) (e γ) +
      Real.sin (φ i - (γ - π / 2)) * inner ℝ (z - v (i : ZMod k)) (e (γ + π / 2)) := by
  have h1 : cross (e (φ i)) (v (i : ZMod k) - o) = 0 := by
    rw [hφ.polar i, cross_smul_right, cross_self, mul_zero]
  rw [← cross_e_frame, show γ - π / 2 + (φ i - (γ - π / 2)) = φ i by ring,
    show z - o = (z - v (i : ZMod k)) + (v (i : ZMod k) - o) by abel, cross_add_right, h1, add_zero]
theorem succ_block (N j : ℕ) : (((j + 1) * N : ℕ) : ℤ) = ((j * N : ℕ) : ℤ) + (N : ℕ) := by
  push_cast
  ring
theorem chord (hα : IsAngles k v α) {N j : ℕ} {β : ℝ} (hf : Flat α N β j) (hβ : β ≤ 1) :
    N * (1 - β ^ 2 / 2) ≤ inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j)) ∧
      0 ≤ inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2)) ∧
      inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2)) ≤ N * β := by
  have hpi := Real.pi_gt_three
  have hm := hα.strictMono.monotone
  have hr : ∀ i, ((j * N : ℕ) : ℤ) ≤ i → i < ((j * N : ℕ) : ℤ) + (N : ℕ) → 0 ≤ α i - bd α N j ∧ α i - bd α N j ≤ β := by
    intro i h1 h2
    have h3 : bd α N j ≤ α i := hm h1
    have h4 : α i ≤ bd α N (j + 1) := by
      refine hm ?_
      rw [succ_block]
      exact h2.le
    have h5 : bd α N (j + 1) - bd α N j ≤ β := hf
    constructor <;> linarith
  have hs : ∀ i, inner ℝ (e (α i)) (e (bd α N j + π / 2)) = Real.sin (α i - bd α N j) := by
    intro i
    rw [inner_e_e, show α i - (bd α N j + π / 2) = α i - bd α N j - π / 2 by ring, Real.cos_sub_pi_div_two]
  have key := fun u m => hα.le_inner_chord u m ((j * N : ℕ) : ℤ) N
  rw [← succ_block] at key
  refine ⟨?_, ?_, ?_⟩
  · refine key _ _ fun i h1 h2 => ?_
    obtain ⟨h3, h4⟩ := hr i h1 (by rw [← succ_block]; exact h2)
    rw [inner_e_e]
    have h5 := Real.one_sub_sq_div_two_le_cos (x := α i - bd α N j)
    have h6 := pow_le_pow_left₀ h3 h4 2
    linarith
  · have := key (e (bd α N j + π / 2)) 0 fun i h1 h2 => by
      obtain ⟨h3, h4⟩ := hr i h1 (by rw [← succ_block]; exact h2)
      rw [hs]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith)
    rwa [mul_zero] at this
  · have := key (-e (bd α N j + π / 2)) (-β) fun i h1 h2 => by
      obtain ⟨h3, h4⟩ := hr i h1 (by rw [← succ_block]; exact h2)
      rw [inner_neg_right, hs]
      linarith [Real.sin_le h3]
    rw [inner_neg_right] at this
    have h5 : N * -β ≤ -inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2)) := this
    linarith
theorem exists_diam {κ : ℝ} (hκ : 0 < κ) : ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ D, D₀ ≤ D → 33 / 10 / √√D ≤ κ := by
  refine ⟨max 400 ((33 / 10 / κ) ^ 4), le_max_left _ _, fun D hD => ?_⟩
  have h0 : 0 < 33 / 10 / κ := by positivity
  have h1 : 33 / 10 / κ ≤ √√D := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (le_max_right _ _).trans hD
  rw [div_le_iff₀ (h0.trans_le h1)]
  rw [div_le_iff₀ hκ] at h1
  linarith
theorem exists_small (N : ℕ) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) : ∃ κ > 0, κ * (N + B + 20) ≤ η / 16 := by
  have h : 0 < (N : ℝ) + B + 20 := by positivity
  exact ⟨η / 16 / (N + B + 20), by positivity, (div_mul_cancel₀ _ h.ne').le⟩
theorem small_le {N : ℕ} {B η κ : ℝ} (hB : 0 ≤ B) (hη : η ≤ 1 / 8) (hκ0 : 0 < κ) (hκ : κ * (N + B + 20) ≤ η / 16) :
    κ ≤ 1 / 2560 ∧ κ * N ≤ 1 / 128 ∧ κ * N ≤ η / 16 ∧ κ * (B + 20) ≤ 1 / 128 := by
  have h1 : 0 ≤ κ * N := by positivity
  have h2 : 0 ≤ κ * B := by positivity
  have h3 : κ * (N + B + 20) = κ * N + κ * B + 20 * κ := by ring
  have h4 : κ * (B + 20) = κ * B + 20 * κ := by ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem le_turned {κ B ξ x y m : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2560) (hκB : κ * (B + 20) ≤ 1 / 128) (hξ : |ξ| ≤ 2 * κ) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (hx : m ≤ x) (hy : |y| ≤ B + 12) : m - 1 / 30 ≤ Real.cos ξ * x + Real.sin ξ * y := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := ξ)
  have h2 : ξ ^ 2 ≤ (2 * κ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
  have h3 : (2 * κ) ^ 2 ≤ 1 / 100 := by nlinarith
  have h4 : 99 / 100 ≤ Real.cos ξ := by linarith
  have h5 : |Real.sin ξ| ≤ 2 * κ := (Real.abs_sin_le_abs).trans hξ
  have h6 : |Real.sin ξ * y| ≤ 2 * κ * (B + 12) := by
    rw [abs_mul]
    exact mul_le_mul h5 hy (abs_nonneg _) (by linarith)
  have h7 := (abs_le.1 h6).1
  have h8 : 99 / 100 * m ≤ Real.cos ξ * x := mul_le_mul h4 hx hm0 (by linarith)
  have h9 : 2 * κ * (B + 12) = 2 * (κ * (B + 20)) - 16 * κ := by ring
  linarith
theorem block_sector (hα : IsAngles k v α) (hφ : IsPolar A v α o φ) {N j : ℕ} {B η κ β m : ℝ} (hB : 0 ≤ B) (hη0 : 0 < η) (hη : η ≤ 1 / 8)
    (hκ0 : 0 < κ) (hκ : κ * (N + B + 20) ≤ η / 16) (hβ0 : 0 < β) (hβ : β ≤ κ) (hD : 33 / 10 / √√(Metric.diam (A : Set R2d)) ≤ κ)
    (hf : Flat α N β j) (hm0 : 1 / 100 ≤ m) (hm1 : m ≤ 1) {z : R2d} (h1 : m ≤ bf v α N η j z 0) (h2 : bf v α N η j z 0 ≤ N - m)
    (h3 : -(B + 10) ≤ bf v α N η j z 1) (h4 : bf v α N η j z 1 ≤ 0) :
    m - 1 / 20 ≤ cross (e (φ ((j * N : ℕ) : ℤ))) (z - o) ∧ cross (e (φ (((j + 1) * N : ℕ) : ℤ))) (z - o) ≤ -(m - 1 / 20) := by
  obtain ⟨k1, k2, -, k4⟩ := small_le hB hη hκ0 hκ
  obtain ⟨c1, c2, c3⟩ := chord hα hf (by linarith)
  rw [bf_zero] at h1 h2
  rw [bf_one] at h3 h4
  have hN : (0 : ℝ) ≤ N := by positivity
  constructor
  · rw [cross_corner hφ _ (bd α N j)]
    have n1 : |φ ((j * N : ℕ) : ℤ) - (bd α N j - π / 2)| ≤ 2 * κ := by
      have := hφ.near ((j * N : ℕ) : ℤ)
      exact (this.trans hD).trans (by linarith)
    have n2 := le_turned (x := inner ℝ (z - bv v N j) (e (bd α N j))) (y := inner ℝ (z - bv v N j) (e (bd α N j + π / 2)))
      hκ0 k1 k4 n1 (by linarith) hm1 (by linarith) (by rw [abs_le]; constructor <;> linarith)
    have n3 : bv v N j = v (((j * N : ℕ) : ℤ) : ZMod k) := rfl
    rw [n3] at n2
    linarith
  · rw [cross_corner hφ _ (bd α N j)]
    have n1 : |φ (((j + 1) * N : ℕ) : ℤ) - (bd α N j - π / 2)| ≤ 2 * κ := by
      have h5 := abs_le.1 ((hφ.near (((j + 1) * N : ℕ) : ℤ)).trans hD)
      have h6 : bd α N (j + 1) - bd α N j ≤ β := hf
      have h7 : bd α N j ≤ bd α N (j + 1) := by
        refine hα.strictMono.monotone ?_
        rw [succ_block]
        omega
      have h8 : bd α N (j + 1) = α (((j + 1) * N : ℕ) : ℤ) := rfl
      rw [← h8] at h5
      rw [abs_le]
      constructor <;> linarith
    have e1 : ∀ u, inner ℝ (z - bv v N (j + 1)) u = inner ℝ (z - bv v N j) u - inner ℝ (bv v N (j + 1) - bv v N j) u := fun u => by
      rw [← inner_sub_left]
      congr 1
      abel
    have p1 : N * β ^ 2 ≤ 1 / 100 := by
      have p2 : β ^ 2 ≤ κ * 1 := by
        rw [sq]
        exact mul_le_mul hβ (by linarith) hβ0.le hκ0.le
      have := mul_le_mul_of_nonneg_left p2 hN
      linarith
    have p3 : N * β ≤ 1 / 128 := by
      have := mul_le_mul_of_nonneg_left hβ hN
      linarith
    have n2 := le_turned (m := m - 1 / 100) (x := -inner ℝ (z - bv v N (j + 1)) (e (bd α N j)))
      (y := -inner ℝ (z - bv v N (j + 1)) (e (bd α N j + π / 2))) hκ0 k1 k4 n1 (by linarith) (by linarith)
      (by rw [e1]; linarith) (by rw [abs_neg, e1, abs_le]; constructor <;> linarith)
    have n3 : bv v N (j + 1) = v ((((j + 1) * N : ℕ) : ℤ) : ZMod k) := rfl
    rw [n3] at n2
    linarith
theorem centre_mem (ho : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set R2d)) : o ∈ convexHull ℝ (A : Set R2d) := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  exact ho.inside (Metric.mem_closedBall_self (by nlinarith))
theorem corner_pos (h : Hoop A k v) (ho : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set R2d)) (i : ZMod k) : 0 < ‖v i - o‖ := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  rw [← dist_eq_norm]
  exact lt_of_lt_of_le (by nlinarith) (ho.le_dist_frontier (h.segment_subset_frontier i (left_mem_segment ℝ _ _)))
end RimBlock
open RimBlock
theorem block_inside : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β, 0 < β → β ≤ β₁ →
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set R2d) →
      (∀ j, Flat α N β j → ∀ z, 1 / 2 ≤ bf v α N η j z 0 → bf v α N η j z 0 ≤ N - 1 / 2 → -(B + 10) ≤ bf v α N η j z 1 → bf v α N η j z 1 ≤ 0 →
        z ∈ interior (convexHull ℝ (A : Set R2d))) := by
  intro N B η _ hB hη0 hη
  obtain ⟨κ, hκ0, hκ⟩ := exists_small N hB hη0
  obtain ⟨D₀, hD1, hD2⟩ := exists_diam hκ0
  refine ⟨κ, hκ0, D₀, hD1, fun β hβ0 hβ A k v α o φ h hα ho hφ hD j hf z h1 h2 h3 h4 => ?_⟩
  have hD' := hD1.trans hD
  obtain ⟨s1, s2⟩ := block_sector hα hφ hB hη0 hη hκ0 hκ hβ0 hβ (hD2 _ hD) hf (by norm_num) (by norm_num) h1 h2 h3 h4
  obtain ⟨k1, k2, k3, -⟩ := small_le hB hη hκ0 hκ
  obtain ⟨c1, c2, c3⟩ := chord hα hf (by linarith)
  have hN : (0 : ℝ) ≤ N := by positivity
  have o1 : 0 < ori (bv v N j) (bv v N (j + 1)) z := by
    rw [bf_zero] at h1 h2
    rw [bf_one] at h3 h4
    rw [ori, cross_frame (bd α N j)]
    set x := inner ℝ (z - bv v N j) (e (bd α N j))
    set y := inner ℝ (z - bv v N j) (e (bd α N j + π / 2))
    set X := inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j))
    set Y := inner ℝ (bv v N (j + 1) - bv v N j) (e (bd α N j + π / 2))
    have p1 : N * β ≤ η / 16 := by
      have := mul_le_mul_of_nonneg_left hβ hN
      linarith
    have p2 : Y * x ≤ η / 16 * N := mul_le_mul (c3.trans p1) (by linarith) (by linarith) (by linarith)
    have hN2 : (0 : ℝ) < N := by linarith
    have p3 : (N : ℝ) * (1 / 2) ≤ X := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hN) c1
      nlinarith
    have p4 : N * (1 / 2) * η ≤ X * y := mul_le_mul p3 (by linarith) hη0.le (by linarith)
    have p5 : 0 < N * η := mul_pos hN2 hη0
    linarith
  have o2 : 0 < ori o (bv v N j) z := by
    rw [ori, show bv v N j = v (((j * N : ℕ) : ℤ) : ZMod k) from rfl, hφ.polar, cross_smul_left]
    exact mul_pos (corner_pos h ho hD' _) (by linarith)
  have o3 : 0 < ori (bv v N (j + 1)) o z := by
    rw [ori_swap, ori, show bv v N (j + 1) = v ((((j + 1) * N : ℕ) : ℤ) : ZMod k) from rfl, hφ.polar, cross_smul_left, ← mul_neg]
    exact mul_pos (corner_pos h ho hD' _) (by linarith)
  have o4 : 0 < ori (bv v N j) (bv v N (j + 1)) o := by
    rw [← ori_sum _ _ _ z]
    linarith
  refine interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)) ((mem_interior_tri o4).2 ⟨o1, o3, o2⟩)
  have hm : ∀ i, v i ∈ convexHull ℝ (A : Set R2d) := fun i => subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i))
  intro w hw
  rcases hw with rfl | rfl | rfl
  · exact hm _
  · exact hm _
  · exact centre_mem ho hD'
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Wall.PackCell
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
open E99.DensityBound (cellSet nsq volume_cellSet_ge)
namespace E99Hoop.WallPack
noncomputable section
theorem abs_coord0_le (z w : R2d) : |z 0 - w 0| ≤ dist z w :=
  abs_le_of_sq_le_sq (by rw [dist_sq_eq]; nlinarith [sq_nonneg (z 1 - w 1)]) dist_nonneg
theorem abs_coord1_le (z w : R2d) : |z 1 - w 1| ≤ dist z w :=
  abs_le_of_sq_le_sq (by rw [dist_sq_eq]; nlinarith [sq_nonneg (z 0 - w 0)]) dist_nonneg
def plot (F : Finset R2d) (p : R2d) : Set R2d := {z | dist z p < 1 ∧ z 1 ≤ √3 / 4 ∧ ∀ q ∈ F, q ≠ p → dist z p < dist z q}
theorem measurableSet_plot (F : Finset R2d) (p : R2d) : MeasurableSet (plot F p) := by
  have h : plot F p = {z | dist z p < 1} ∩ ({z | z 1 ≤ √3 / 4} ∩ ⋂ q ∈ F.erase p, {z : R2d | dist z p < dist z q}) := by
    ext z
    simp only [plot, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase]
    tauto
  have c1 : Continuous fun z : R2d => z 1 := by fun_prop
  rw [h]
  exact (measurableSet_lt (by fun_prop) measurable_const).inter ((measurableSet_le c1.measurable measurable_const).inter
    (Finset.measurableSet_biInter _ fun q _ => measurableSet_lt (by fun_prop) (by fun_prop)))
theorem plot_disjoint {F : Finset R2d} {p q : R2d} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) : Disjoint (plot F p) (plot F q) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact lt_asymm (h1.2.2 q hq (Ne.symm hne)) (h2.2.2 p hp hne)
theorem plot_subset_ball (F : Finset R2d) (p : R2d) : plot F p ⊆ Metric.ball p 1 := fun _ hz => hz.1
theorem volume_plot_ne_top (F : Finset R2d) (p : R2d) : volume (plot F p) ≠ ⊤ :=
  ((measure_mono (plot_subset_ball F p)).trans_lt measure_ball_lt_top).ne
def about (p : R2d) (w : ℝ × ℝ) : R2d := p + !₂[w.1, w.2]
theorem about_zero (p : R2d) (w : ℝ × ℝ) : about p w 0 = p 0 + w.1 := by simp [about]
theorem about_one (p : R2d) (w : ℝ × ℝ) : about p w 1 = p 1 + w.2 := by simp [about]
theorem mp_about (p : R2d) : MeasurePreserving (about p) volume volume := (measurePreserving_add_left volume p).comp mp_coords
theorem dist_about_sq (p q : R2d) (w : ℝ × ℝ) : dist (about p w) q ^ 2 = (w.1 - (q 0 - p 0)) ^ 2 + (w.2 - (q 1 - p 1)) ^ 2 := by
  rw [dist_sq_eq, about_zero, about_one]
  ring
theorem about_near {p q : R2d} {w : ℝ × ℝ} (h : 2 * (w.1 * (q 0 - p 0) + w.2 * (q 1 - p 1)) < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) :
    dist (about p w) p < dist (about p w) q := by
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [dist_about_sq, dist_about_sq]
  nlinarith
theorem about_lt_one {p : R2d} {w : ℝ × ℝ} (h : w.1 ^ 2 + w.2 ^ 2 < 1) : dist (about p w) p < 1 := by
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [dist_about_sq]
  nlinarith
theorem sqrt3_bounds : 1.732 < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
theorem volume_plot_ge {F : Finset R2d} (hF : Sep (F : Set R2d)) (hy : ∀ q ∈ F, q 1 ≤ 0) {p : R2d} (hp : p ∈ F) :
    ENNReal.ofReal (√3 / 2) ≤ volume (plot F p) := by
  classical
  obtain ⟨h31, h32⟩ := sqrt3_bounds
  set d := -p 1 with hd
  have hd0 : 0 ≤ d := by linarith [hy p hp]
  set t := d + √3 / 4 with ht
  have ht0 : 0 < t := by linarith
  set v : R2d → ℝ × ℝ := fun q => (q 0 - p 0, q 1 - p 1) with hv
  set Y := (F.erase p).image v with hY
  have memY : ∀ q ∈ F, q ≠ p → v q ∈ Y := fun q hq hne => Finset.mem_image_of_mem v (Finset.mem_erase.2 ⟨hne, hq⟩)
  have sq_of : ∀ q ∈ F, ∀ q' ∈ F, q ≠ q' → 1 ≤ (q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2 := by
    intro q hq q' hq' hne
    rw [← dist_sq_eq]
    exact one_le_pow₀ (hF q hq q' hq' hne)
  have hY1 : ∀ y ∈ Y, 1 ≤ nsq y := by
    intro y hy'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy'
    exact sq_of q (Finset.mem_of_mem_erase hq) p hp (Finset.ne_of_mem_erase hq)
  have hY2 : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ nsq (y₁ - y₂) := by
    intro y₁ h1 y₂ h2 hne
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.1 h2
    have h := sq_of q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) fun h => hne (by rw [h])
    simp only [hv, nsq, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  have hY3 : ∀ y ∈ Y, y.2 ≤ d := by
    intro y hy'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy'
    have := hy q (Finset.mem_of_mem_erase hq)
    simp only [hv]
    linarith
  rw [← (mp_about p).measure_preimage (measurableSet_plot F p).nullMeasurableSet]
  rcases le_or_gt (1 / 2 - √3 / 4) d with hcase | hcase
  ·
    have g : nsq (0, 2 * t) = 4 * t ^ 2 := by simp only [nsq]; ring
    have far : ∀ y ∈ Y, 1 ≤ y.1 ^ 2 + (y.2 - 2 * t) ^ 2 := by
      intro y hy'
      have h1 := hY1 y hy'
      have h2 := hY3 y hy'
      simp only [nsq] at h1
      nlinarith [mul_nonneg ht0.le (show 0 ≤ t - y.2 by linarith)]
    refine (volume_cellSet_ge (Y := insert (0, 2 * t) Y) ?_ ?_).trans (measure_mono ?_)
    · intro y hy'
      rcases Finset.mem_insert.1 hy' with rfl | h
      · rw [g]
        nlinarith
      · exact hY1 y h
    · intro y₁ h1 y₂ h2 hne
      rcases Finset.mem_insert.1 h1 with rfl | h1 <;> rcases Finset.mem_insert.1 h2 with rfl | h2
      · exact absurd rfl hne
      · have := far y₂ h2
        simp only [nsq, Prod.fst_sub, Prod.snd_sub]
        nlinarith
      · have := far y₁ h1
        simp only [nsq, Prod.fst_sub, Prod.snd_sub]
        nlinarith
      · exact hY2 y₁ h1 y₂ h2 hne
    · rintro w ⟨h1, h2⟩
      simp only [nsq] at h1
      refine ⟨about_lt_one (by linarith), ?_, fun q hq hne => about_near ?_⟩
      · have h3 := h2 _ (Finset.mem_insert_self _ _)
        rw [g] at h3
        have h4 : w.2 < t := by
          by_contra h
          rw [not_lt] at h
          nlinarith
        rw [about_one]
        linarith
      · exact h2 _ (Finset.mem_insert_of_mem (memY q hq hne))
  ·
    have htu : t ≤ 1 / 2 := by linarith
    have htd : t * d ≤ 1 / 20 := by nlinarith
    have htd0 : 0 ≤ t * d := by positivity
    set b := 1 / 2 - t * d with hb
    set R : Set (ℝ × ℝ) := Set.Ioo (-b) b ×ˢ Set.Ico 0 t with hR
    have hRm : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ico
    have hRv : ENNReal.ofReal (√3 / 4) ≤ volume R := by
      rw [hR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : t * (t * d) ≤ 1 / 2 * (1 / 2 * d) :=
        mul_le_mul htu (mul_le_mul_of_nonneg_right htu hd0) htd0 (by norm_num)
      nlinarith
    have hdis : Disjoint (cellSet Y ∩ {z | z.2 < 0}) R := by
      rw [Set.disjoint_left]
      rintro z ⟨-, h1⟩ ⟨-, h2⟩
      exact absurd h1 (not_lt.2 h2.1)
    have hsub : (cellSet Y ∩ {z | z.2 < 0}) ∪ R ⊆ about p ⁻¹' plot F p := by
      rintro w (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · simp only [nsq] at h1
        refine ⟨about_lt_one (by linarith), ?_, fun q hq hne => about_near (h2 _ (memY q hq hne))⟩
        have h3' : w.2 < 0 := h3
        rw [about_one]
        linarith
      · obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨h2a, h2b⟩ := h2
        have hw : |w.1| < b := abs_lt.2 ⟨h1a, h1b⟩
        refine ⟨about_lt_one ?_, ?_, fun q hq hne => about_near ?_⟩
        · nlinarith [sq_abs w.1, abs_nonneg w.1]
        · rw [about_one]
          linarith
        · have k1 := hY1 _ (memY q hq hne)
          have k2 := hY3 _ (memY q hq hne)
          simp only [hv, nsq] at k1 k2
          generalize q 0 - p 0 = α at *
          generalize q 1 - p 1 = β at *
          have k3 : w.1 * α ≤ |w.1| * |α| := (le_abs_self _).trans (abs_mul _ _).le
          have k4 : w.2 * β ≤ t * d := by
            rcases le_total β 0 with h | h
            · exact (mul_nonpos_of_nonneg_of_nonpos h2a h).trans htd0
            · exact mul_le_mul h2b.le k2 h ht0.le
          rw [← sq_abs α] at k1 ⊢
          have hα := abs_nonneg α
          generalize |α| = A at *
          rcases hα.eq_or_lt with h0 | h0
          · subst h0
            nlinarith
          have k5 : |w.1| * A < b * A := mul_lt_mul_of_pos_right hw h0
          have k6 : w.1 * α + w.2 * β < 1 / 2 * A + t * d * (1 - A) := by
            rw [hb] at k5
            linarith
          rcases le_total A 1 with h | h
          · nlinarith
          · nlinarith [mul_nonneg htd0 (sub_nonneg.2 h)]
    calc ENNReal.ofReal (√3 / 2) = ENNReal.ofReal (√3 / 4) + ENNReal.ofReal (√3 / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ volume (cellSet Y ∩ {z | z.2 < 0}) + volume R := add_le_add (volume_halfCell_ge hY1 hY2) hRv
      _ = volume ((cellSet Y ∩ {z | z.2 < 0}) ∪ R) := (measure_union hdis hRm).symm
      _ ≤ _ := measure_mono hsub
theorem real_plot_ge {F : Finset R2d} (hF : Sep (F : Set R2d)) (hy : ∀ q ∈ F, q 1 ≤ 0) {p : R2d} (hp : p ∈ F) :
    √3 / 2 ≤ volume.real (plot F p) := by
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal (volume_plot_ne_top F p)]
  exact volume_plot_ge hF hy hp
def box (x₀ x₁ y₀ y₁ : ℝ) : Set R2d := {z | (x₀ ≤ z 0 ∧ z 0 ≤ x₁) ∧ y₀ ≤ z 1 ∧ z 1 ≤ y₁}
theorem measurableSet_box (x₀ x₁ y₀ y₁ : ℝ) : MeasurableSet (box x₀ x₁ y₀ y₁) := by
  have c0 : Continuous fun z : R2d => z 0 := by fun_prop
  have c1 : Continuous fun z : R2d => z 1 := by fun_prop
  exact ((measurableSet_le measurable_const c0.measurable).inter (measurableSet_le c0.measurable measurable_const)).inter
    ((measurableSet_le measurable_const c1.measurable).inter (measurableSet_le c1.measurable measurable_const))
theorem coords_preimage_box (x₀ x₁ y₀ y₁ : ℝ) :
    (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' box x₀ x₁ y₀ y₁ = Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := rfl
theorem volume_box (x₀ x₁ y₀ y₁ : ℝ) : volume (box x₀ x₁ y₀ y₁) = ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  rw [← mp_coords.measure_preimage (measurableSet_box _ _ _ _).nullMeasurableSet, coords_preimage_box, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
theorem card_le_box {F S : Finset R2d} (hF : Sep (F : Set R2d)) (hy : ∀ q ∈ F, q 1 ≤ 0) (hS : S ⊆ F) {x₀ a y₀ b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ p ∈ S, (x₀ ≤ p 0 ∧ p 0 ≤ x₀ + a) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₀ + b) : (S.card : ℝ) ≤ 2 * (a + 2) * (b + 2) := by
  have h1 : (S.card : ℝ≥0∞) * ENNReal.ofReal (√3 / 2) ≤ ENNReal.ofReal ((a + 2) * (b + 2)) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (√3 / 2) = ∑ _p ∈ S, ENNReal.ofReal (√3 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, volume (plot F p) := Finset.sum_le_sum fun p hp => volume_plot_ge hF hy (hS hp)
      _ = volume (⋃ p ∈ S, plot F p) := (measure_biUnion_finset (fun p hp q hq hne => plot_disjoint (hS hp) (hS hq) hne)
          fun p _ => measurableSet_plot F p).symm
      _ ≤ volume (box (x₀ - 1) (x₀ + a + 1) (y₀ - 1) (y₀ + b + 1)) := by
          refine measure_mono (Set.iUnion₂_subset fun p hp z hz => ?_)
          have h0 := abs_lt.1 ((abs_coord0_le z p).trans_lt hz.1)
          have h1 := abs_lt.1 ((abs_coord1_le z p).trans_lt hz.1)
          obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hin p hp
          exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1], by linarith [h1.2]⟩
      _ = ENNReal.ofReal ((a + 2) * (b + 2)) := by
          rw [volume_box, ← ENNReal.ofReal_mul (by linarith)]
          congr 1
          ring
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := sqrt3_bounds.1
  nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
end
end E99Hoop.WallPack
end

section -- E99Hoop.Exchange.Tile
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
def rotLI (t : ℝ) : R2d ≃ₗᵢ[ℝ] R2d where
  toFun := rot t
  invFun := rot (-t)
  map_add' := rot_add t
  map_smul' c v := rot_smul t c v
  left_inv z := by
    have h := rot_rot_neg (-t) z
    rwa [neg_neg] at h
  right_inv z := rot_rot_neg t z
  norm_map' := norm_rot t
@[simp] theorem rotLI_apply (t : ℝ) (z : R2d) : rotLI t z = rot t z := rfl
theorem rot_neg_rot (t : ℝ) (z : R2d) : rot (-t) (rot t z) = z := (rotLI t).left_inv z
theorem mp_rot (t : ℝ) : MeasurePreserving (rot t) volume volume := (rotLI t).measurePreserving
theorem mem_rot_image {t : ℝ} {P : Set R2d} {z : R2d} : z ∈ rot t '' P ↔ rot (-t) z ∈ P := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [rot_neg_rot]
  · intro h
    exact ⟨_, h, rot_rot_neg t z⟩
theorem rot_image_eq (t : ℝ) (P : Set R2d) : rot t '' P = rot (-t) ⁻¹' P := Set.ext fun _ => mem_rot_image
theorem volume_rot_image (t : ℝ) {P : Set R2d} (hP : NullMeasurableSet P) : volume (rot t '' P) = volume P := by
  rw [rot_image_eq, (mp_rot (-t)).measure_preimage hP]
theorem rot_mem_latVec {θ : ℝ} {v : R2d} (t : ℝ) (hv : v ∈ latVec θ) : rot t v ∈ latVec (θ + t) := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, add_right_comm θ (π / 3) t]
theorem exists_tile (θ : ℝ) : ∃ P, Tile θ P := by
  have hIcc : volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hIoo : volume (Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Ioo]
    norm_num
  refine ⟨LatK.box θ (Set.Icc (-(1 / 2)) (1 / 2)), ⟨LatK.measurableSet_box θ measurableSet_Icc, ?_, fun z hz => LatK.norm_le_of_mem_box hz,
    LatK.volume_box θ measurableSet_Icc hIcc, fun o z => ?_, ?_⟩⟩
  · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [LatK.cu_neg, LatK.cv_neg] <;> linarith
  · obtain ⟨p, hp, h⟩ := LatK.tile_Ico.exists_site θ o z
    have h1 := (h p hp).2 rfl
    exact ⟨p, hp, Set.Ico_subset_Icc_self h1.1, Set.Ico_subset_Icc_self h1.2⟩
  · rintro v ⟨a, b, rfl⟩ hv
    have hsub : LatK.box θ (Set.Ioo (-(1 / 2)) (1 / 2)) ⊆ LatK.box θ (Set.Icc (-(1 / 2)) (1 / 2)) := fun z hz =>
      ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
    have h0 : volume (LatK.box θ (Set.Icc (-(1 / 2)) (1 / 2)) \ LatK.box θ (Set.Ioo (-(1 / 2)) (1 / 2))) = 0 := by
      rw [measure_sdiff hsub (LatK.measurableSet_box θ measurableSet_Ioo).nullMeasurableSet
        (by rw [LatK.volume_box θ measurableSet_Ioo hIoo]; exact ENNReal.ofReal_ne_top), LatK.volume_box θ measurableSet_Icc hIcc,
        LatK.volume_box θ measurableSet_Ioo hIoo, tsub_self]
    refine measure_mono_null ?_ h0
    rintro z ⟨hz, hz2⟩
    refine ⟨hz, fun hz3 => hv ?_⟩
    obtain ⟨h1, h2⟩ := hz2
    obtain ⟨c1, c2⟩ := LatK.coord_comb θ a b
    rw [LatK.cu_sub, c1] at h1
    rw [LatK.cv_sub, c2] at h2
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hz3
    have key : ∀ (x : ℝ) (m : ℤ), -(1 / 2) < x → x < 1 / 2 → x - m ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → m = 0 := by
      rintro x m m1 m2 ⟨m3, m4⟩
      have n1 : (m : ℝ) < 1 := by linarith
      have n2 : (-1 : ℝ) < m := by linarith
      have n3 : m < 1 := by exact_mod_cast n1
      have n4 : -1 < m := by exact_mod_cast n2
      omega
    rw [key _ a k1 k2 h1, key _ b k3 k4 h2]
    simp
theorem Tile.rot {θ : ℝ} {P : Set R2d} (h : Tile θ P) (t : ℝ) : Tile (θ + t) (E99Hoop.rot t '' P) := by
  have back : ∀ v ∈ latVec (θ + t), E99Hoop.rot (-t) v ∈ latVec θ := fun v hv => by
    have h1 := rot_mem_latVec (-t) hv
    rwa [add_neg_cancel_right] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rot_image_eq]
    exact (mp_rot (-t)).measurable h.meas
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, h.symm x hx, ?_⟩
    have h1 := rot_smul t (-1) x
    rwa [neg_one_smul, neg_one_smul] at h1
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_rot]
    exact h.small x hx
  · rw [volume_rot_image t h.meas.nullMeasurableSet, h.vol]
  · intro o z
    obtain ⟨x, hx, hzx⟩ := h.cover (E99Hoop.rot (-t) o) (E99Hoop.rot (-t) z)
    refine ⟨E99Hoop.rot t x, ?_, ?_⟩
    · have h1 := rot_mem_unitLattice t hx
      rwa [rot_rot_neg] at h1
    · rw [mem_rot_image, rot_sub, rot_neg_rot]
      exact hzx
  · intro v hv hv0
    have h1 : E99Hoop.rot (-t) v ≠ 0 := fun h0 => hv0 (by
      rw [← norm_eq_zero, norm_rot, norm_eq_zero] at h0
      exact h0)
    have h2 := h.null _ (back v hv) h1
    have h3 : E99Hoop.rot t '' P ∩ {z | z - v ∈ E99Hoop.rot t '' P} = E99Hoop.rot (-t) ⁻¹' (P ∩ {z | z - E99Hoop.rot (-t) v ∈ P}) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, mem_rot_image, rot_sub]
    rw [h3, (mp_rot (-t)).measure_preimage]
    · exact h2
    · have c : Measurable fun z : R2d => z - E99Hoop.rot (-t) v := by fun_prop
      exact (h.meas.inter (c h.meas)).nullMeasurableSet
theorem Tile.add_int_mul {θ : ℝ} {P : Set R2d} (h : Tile θ P) (k : ℤ) : Tile (θ + k * (π / 3)) P :=
  ⟨h.meas, h.symm, h.small, h.vol, fun o z => by
    rw [unitLattice_add_int_mul]
    exact h.cover o z, fun v hv => by
    rw [latVec_add_int_mul] at hv
    exact h.null v hv⟩
theorem Tile.volume_ne_top {θ : ℝ} {P : Set R2d} (h : Tile θ P) : volume P ≠ ⊤ := by
  rw [h.vol]
  exact ENNReal.ofReal_ne_top
theorem Tile.real {θ : ℝ} {P : Set R2d} (h : Tile θ P) : volume.real P = √3 / 2 := by
  rw [measureReal_def, h.vol, ENNReal.toReal_ofReal (by positivity)]
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Wall.Near30Lat
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Near30
noncomputable section
theorem dir_two (x : ℝ) : e (π / 6 + x + π / 3) = (2 : ℝ) • e (π / 6 + x) - √3 • e x := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply ext2
  · simp only [e_zero_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show π / 6 + x + π / 3 = x + π / 2 by ring, Real.cos_add_pi_div_two, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · simp only [e_one_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show π / 6 + x + π / 3 = x + π / 2 by ring, Real.sin_add_pi_div_two, Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
theorem cross_dir (x : ℝ) : cross (e x) (e (π / 6 + x)) = 1 / 2 := by
  rw [cross_e_e, add_sub_cancel_right, Real.sin_pi_div_six]
theorem inner_dir (x : ℝ) : inner ℝ (e x) (e (π / 6 + x)) = √3 / 2 := by
  rw [inner_e_e, show x - (π / 6 + x) = -(π / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]
theorem cross_lat (x a b : ℝ) : cross (e x) (a • e (π / 6 + x) + b • e (π / 6 + x + π / 3)) = (a + 2 * b) / 2 := by
  rw [dir_two, cross_add_right, cross_smul_right, cross_smul_right, sub_eq_add_neg, cross_add_right, ← neg_smul, cross_smul_right, cross_smul_right, cross_dir,
    cross_self]
  ring
def pt (x : ℝ) (q : R2d) (c : ℕ × ℤ) : R2d := q + ((-(c.1 : ℝ)) • e (π / 6 + x) + (-(c.2 : ℝ) * √3) • e x)
theorem pt_mem (x : ℝ) (q : R2d) (c : ℕ × ℤ) : pt x q c ∈ unitLattice (π / 6 + x) q := by
  refine ⟨-(c.1 : ℤ) - 2 * c.2, c.2, ?_⟩
  rw [pt, dir_two]
  push_cast
  module
theorem cross_pt (x : ℝ) (q : R2d) (c : ℕ × ℤ) : cross (e x) (pt x q c - q) = -(c.1 : ℝ) / 2 := by
  rw [pt, add_sub_cancel_left, cross_add_right, cross_smul_right, cross_smul_right, cross_dir, cross_self]
  ring
theorem inner_pt (x : ℝ) (q : R2d) (c : ℕ × ℤ) : inner ℝ (e x) (pt x q c - q) = -(c.1 : ℝ) * (√3 / 2) - c.2 * √3 := by
  rw [pt, add_sub_cancel_left, inner_add_right, inner_smul_right, inner_smul_right, inner_dir, real_inner_self_eq_norm_sq, norm_e]
  ring
theorem pt_injective (x : ℝ) (q : R2d) : Function.Injective (pt x q) := by
  intro c c' h
  have h1 := cross_pt x q c
  have h2 := inner_pt x q c
  rw [h, cross_pt] at h1
  rw [h, inner_pt] at h2
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h4 : (c.1 : ℝ) = c'.1 := by linarith
  have h5 : (c.2 : ℝ) = c'.2 := by
    rw [h4] at h2
    have : ((c.2 : ℝ) - c'.2) * √3 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  exact Prod.ext (by exact_mod_cast h4) (by exact_mod_cast h5)
theorem exists_pt {x : ℝ} {q p : R2d} (hp : p ∈ unitLattice (π / 6 + x) q) (h : cross (e x) (p - q) ≤ 0) : ∃ c, p = pt x q c := by
  obtain ⟨a, b, rfl⟩ := hp
  rw [add_sub_cancel_left, cross_lat] at h
  have h1 : a + 2 * b ≤ 0 := by
    have : (a : ℝ) + 2 * b ≤ 0 := by linarith
    exact_mod_cast this
  refine ⟨((-(a + 2 * b)).toNat, b), ?_⟩
  have h2 : (((-(a + 2 * b)).toNat : ℕ) : ℝ) = -((a : ℝ) + 2 * b) := by
    have : (((-(a + 2 * b)).toNat : ℕ) : ℤ) = -(a + 2 * b) := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  rw [pt, dir_two]
  simp only [h2]
  module
def col (x : ℝ) (q : R2d) (c W : ℝ) (i : ℕ) : Finset ℤ :=
  Finset.Ioc ⌊(q 0 - i * Real.cos (π / 6 + x) - c - W) / (√3 * Real.cos x)⌋ ⌊(q 0 - i * Real.cos (π / 6 + x) - c) / (√3 * Real.cos x)⌋
theorem pt_zero (x : ℝ) (q : R2d) (c : ℕ × ℤ) : pt x q c 0 = q 0 - c.1 * Real.cos (π / 6 + x) - c.2 * (√3 * Real.cos x) := by
  simp only [pt, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul]
  ring
theorem mem_col {x : ℝ} (hx : 0 < Real.cos x) {q : R2d} {c W : ℝ} {i : ℕ} {b : ℤ} :
    b ∈ col x q c W i ↔ c ≤ pt x q (i, b) 0 ∧ pt x q (i, b) 0 < c + W := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < √3 * Real.cos x := by positivity
  rw [col, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hr, le_div_iff₀ hr, pt_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
theorem card_col {x : ℝ} (hx : 0 < Real.cos x) (q : R2d) (c : ℝ) {W : ℝ} (hW : 0 ≤ W) (i : ℕ) :
    W / √3 - 1 ≤ ((col x q c W i).card : ℝ) ∧ ((col x q c W i).card : ℝ) ≤ W / (√3 * Real.cos x) + 1 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < √3 * Real.cos x := by positivity
  set y := q 0 - i * Real.cos (π / 6 + x) - c with hy
  have e1 : (y - W) / (√3 * Real.cos x) = y / (√3 * Real.cos x) - W / (√3 * Real.cos x) := sub_div _ _ _
  have h0 : 0 ≤ W / (√3 * Real.cos x) := by positivity
  have h4 : W / √3 ≤ W / (√3 * Real.cos x) := div_le_div_of_nonneg_left hW hr (by nlinarith [Real.cos_le_one x])
  have a1 := Int.floor_le ((y - W) / (√3 * Real.cos x))
  have a2 := Int.lt_floor_add_one ((y - W) / (√3 * Real.cos x))
  have a3 := Int.floor_le (y / (√3 * Real.cos x))
  have a4 := Int.lt_floor_add_one (y / (√3 * Real.cos x))
  have hle : ⌊(y - W) / (√3 * Real.cos x)⌋ ≤ ⌊y / (√3 * Real.cos x)⌋ := Int.floor_le_floor (by linarith)
  have h5 : ((col x q c W i).card : ℝ) = (⌊y / (√3 * Real.cos x)⌋ : ℝ) - ⌊(y - W) / (√3 * Real.cos x)⌋ := by
    rw [col, Int.card_Ioc]
    have : (((⌊y / (√3 * Real.cos x)⌋ - ⌊(y - W) / (√3 * Real.cos x)⌋).toNat : ℕ) : ℤ) = ⌊y / (√3 * Real.cos x)⌋ - ⌊(y - W) / (√3 * Real.cos x)⌋ :=
      Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  rw [h5]
  constructor <;> linarith
def low (x : ℝ) (q : R2d) (c W : ℝ) (I : ℕ) : Finset R2d :=
  ((Finset.range I).sigma fun i => col x q c W i).map ⟨fun s => pt x q (s.1, s.2), fun s t h => by
    have := pt_injective x q h
    rw [Prod.mk.injEq] at this
    exact Sigma.ext this.1 (heq_of_eq this.2)⟩
theorem mem_low {x : ℝ} {q p : R2d} {c W : ℝ} {I : ℕ} : p ∈ low x q c W I ↔ ∃ i < I, ∃ b ∈ col x q c W i, pt x q (i, b) = p := by
  simp only [low, Finset.mem_map, Finset.mem_sigma, Finset.mem_range, Function.Embedding.coeFn_mk, Sigma.exists]
  constructor
  · rintro ⟨i, b, ⟨h1, h2⟩, h3⟩
    exact ⟨i, h1, b, h2, h3⟩
  · rintro ⟨i, h1, b, h2, h3⟩
    exact ⟨i, b, ⟨h1, h2⟩, h3⟩
theorem sum_low (x : ℝ) (q : R2d) (c W : ℝ) (I : ℕ) (f : R2d → ℝ) :
    ∑ p ∈ low x q c W I, f p = ∑ i ∈ Finset.range I, ∑ b ∈ col x q c W i, f (pt x q (i, b)) := by
  rw [low, Finset.sum_map, Finset.sum_sigma]
  rfl
theorem low_sum_ge {x : ℝ} (hx : 0 < Real.cos x) {q : R2d} {c W T K D : ℝ} {I : ℕ} (hW : 2 ≤ W) (hK : 1 ≤ K) (hD : D ≤ T) (hI : 2 * (T + K - D) < I)
    (h : ∀ i < I, ∀ b ∈ col x q c W i, -(pt x q (i, b) 1) ≤ D + i / 2) :
    (W / √3 - 1) * (2 * (T - D) + K + 1 / 2 - 1 / (16 * K)) ≤ ∑ p ∈ low x q c W I, ramp T K (-p 1) := by
  have hK0 : 0 < K := by linarith
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h0 : 0 ≤ W / √3 - 1 := by
    rw [sub_nonneg, le_div_iff₀ h3]
    linarith
  rw [sum_low]
  calc _ ≤ (W / √3 - 1) * ∑ i ∈ Finset.range I, ramp T K (D + i / 2) := mul_le_mul_of_nonneg_left (sum_ramp_ge hK hD hI) h0
    _ = ∑ i ∈ Finset.range I, (W / √3 - 1) * ramp T K (D + i / 2) := Finset.mul_sum _ _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      calc _ ≤ ((col x q c W i).card : ℝ) * ramp T K (D + i / 2) :=
            mul_le_mul_of_nonneg_right (card_col hx q c (by linarith) i).1 (ramp_nonneg _ _ _)
        _ = ∑ b ∈ col x q c W i, ramp T K (D + i / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun b hb => ramp_anti hK0 (h i (Finset.mem_range.1 hi) b hb)
theorem low_sum_le {q : R2d} {c W T K D : ℝ} (I : ℕ) (hW : 0 ≤ W) (hK : 1 ≤ K) (hT : 0 ≤ T) (hD0 : 0 ≤ D) (hD : D ≤ T + K) (hq : q 1 = -D) :
    ∑ p ∈ low 0 q c W I, ramp T K (-p 1) ≤ (W / √3 + 1) * (2 * (T - D) + K + 1 / 2 + (1 + D ^ 2) / K) := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < Real.cos 0 := by simp
  have hy : ∀ i : ℕ, ∀ b : ℤ, -(pt 0 q (i, b) 1) = D + i / 2 := by
    intro i b
    have h1 := cross_pt 0 q (i, b)
    simp only [cross, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, PiLp.sub_apply, hq] at h1
    linarith
  rw [sum_low]
  calc _ = ∑ i ∈ Finset.range I, ((col 0 q c W i).card : ℝ) * ramp T K (D + i / 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hy, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range I, (W / √3 + 1) * ramp T K (D + i / 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (ramp_nonneg _ _ _)
        have := (card_col hc q c hW i).2
        rwa [Real.cos_zero, mul_one] at this
    _ = (W / √3 + 1) * ∑ i ∈ Finset.range I, ramp T K (D + i / 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_ramp_le hK hT hD0 hD I) (by positivity)
theorem cross_latVec {x : ℝ} {v : R2d} (hv : v ∈ latVec (π / 6 + x)) : ∃ k : ℤ, cross (e x) v = k / 2 := by
  obtain ⟨a, b, rfl⟩ := hv
  exact ⟨a + 2 * b, by rw [cross_lat]; push_cast; ring⟩
theorem along_mem (x : ℝ) : √3 • e x ∈ latVec (π / 6 + x) :=
  ⟨2, -1, by rw [dir_two]; push_cast; module⟩
end
end E99Hoop.Near30
end

section -- E99Hoop.Wall.CertForms
open Real
namespace E99Hoop.Cert
noncomputable section
def CellCost (K R r0 r1 val : ℕ) : Prop :=
  ∀ τ : ℝ, GoodTilt τ → 0 < τ → τ < π / 6 → (r0 : ℝ) / R ≤ Real.tan τ / √3 → Real.tan τ / √3 ≤ (r1 : ℝ) / R →
    ∃ c ∈ wallCosts τ, c ≤ √3 / 4 - √3 / 2 * Real.cos τ * ((val : ℝ) / K)
def vecAngle (a b : ℕ) : ℝ := Real.arctan (√3 * ((b : ℝ) / (2 * a + b)))
def FamCost (a b : ℕ) (F C X : ℝ) : Prop :=
  ∀ τ : ℝ, GoodTilt τ → 0 < |τ - vecAngle a b| → |τ - vecAngle a b| ≤ X → ∃ c ∈ wallCosts τ, c ≤ F + C * |τ - vecAngle a b|
theorem FamCost.mono {a b : ℕ} {F C X F' C' X' : ℝ} (h : FamCost a b F C X) (hF : F ≤ F') (hC : C ≤ C') (hX : X' ≤ X) :
    FamCost a b F' C' X' := by
  intro τ hG h0 h1
  obtain ⟨c, hc, h2⟩ := h τ hG h0 (h1.trans hX)
  exact ⟨c, hc, h2.trans (add_le_add hF (mul_le_mul_of_nonneg_right hC (abs_nonneg _)))⟩
end
end E99Hoop.Cert
end

section -- E99Hoop.Wall.CheckerSound
open scoped EuclideanGeometry
open Real
namespace E99Hoop.WallChk
noncomputable section
def unpk (K p : ℕ) : R2d := !₂[((px p : ℝ) - 32 * K) / (2 * K), √3 / 2 * (((py p : ℝ) - 8 * K) / K)]
@[simp] theorem unpk_zero (K p : ℕ) : unpk K p 0 = ((px p : ℝ) - 32 * K) / (2 * K) := rfl
@[simp] theorem unpk_one (K p : ℕ) : unpk K p 1 = √3 / 2 * (((py p : ℝ) - 8 * K) / K) := rfl
def rowSites (z : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range ((z.2.2 - z.2.1) / 2 + 1)).image fun k : ℕ => (((z.2.1 : ℤ) - z.1 - 23) / 2 + k, (z.1 : ℤ) - 8)
def zset : List (ℕ × ℕ × ℕ) → Finset (ℤ × ℤ)
  | [] => ∅
  | z :: t => rowSites z ∪ zset t
theorem card_zset_le : ∀ Z : List (ℕ × ℕ × ℕ), (zset Z).card ≤ cnt Z
  | [] => le_rfl
  | z :: t => by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ (card_zset_le t))
    exact Finset.card_image_le.trans (Finset.card_range _).le
theorem rowSites_subset {z : ℕ × ℕ × ℕ} : ∀ {Z : List (ℕ × ℕ × ℕ)}, z ∈ Z → rowSites z ⊆ zset Z
  | [], h => absurd h List.not_mem_nil
  | a :: t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (rowSites_subset h).trans Finset.subset_union_right
theorem mem_zset {Z : List (ℕ × ℕ × ℕ)} {S J : ℕ} (h : inZ Z S J = true) {i j : ℤ} (hS : (S : ℤ) = 2 * i + j + 32) (hJ : (J : ℤ) = j + 8) :
    (i, j) ∈ zset Z := by
  obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  have h1 : z.1 = J := Nat.eq_of_beq_eq_true h.1
  have h2 : z.2.1 ≤ S := Nat.le_of_ble_eq_true h.2.1
  have h3 : S ≤ z.2.2 := Nat.le_of_ble_eq_true h.2.2
  have hr : (i, j) ∈ rowSites z := by
    refine Finset.mem_image.2 ⟨(i - ((z.2.1 : ℤ) - z.1 - 23) / 2).toNat, Finset.mem_range.2 ?_, ?_⟩
    · omega
    · ext <;> simp only <;> omega
  exact rowSites_subset hz hr
open Classical in
def toT (τ : ℝ) (K : ℕ) (w : Win) : Tmpl where
  Z := zset w.Z
  A := (w.P.map (unpk K)).toFinset
  lo := √3 / 2 * Real.cos τ * ((w.lo : ℝ) / K)
  hi := √3 / 2 * Real.cos τ * ((w.hi : ℝ) / K)
theorem mem_toT {τ : ℝ} {K : ℕ} {w : Win} {a : R2d} (h : a ∈ (toT τ K w).A) : ∃ p ∈ w.P, unpk K p = a := by
  classical
  simpa [toT] using h
theorem site0_zero (c : ℤ × ℤ) : site0 c 0 = c.1 + c.2 / 2 := by
  simp [site0, Real.cos_pi_div_three]
  ring
theorem site0_one (c : ℤ × ℤ) : site0 c 1 = √3 / 2 * c.2 := by
  simp [site0, Real.sin_pi_div_three]
  ring
theorem dist_site {K : ℕ} (hK : 0 < K) {d : R2d} {X Y : ℝ} (h0 : d 0 = X / (2 * K)) (h1 : d 1 = √3 / 2 * (Y / K)) (c : ℤ × ℤ) :
    4 * (K : ℝ) ^ 2 * dist d (site0 c) ^ 2 = (X - (2 * c.1 + c.2) * K) ^ 2 + 3 * (Y - c.2 * K) ^ 2 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq, h0, h1, site0_zero, site0_one]
  have e1 : X / (2 * K) - ((c.1 : ℝ) + c.2 / 2) = (X - (2 * c.1 + c.2) * K) / (2 * K) := by
    field_simp
  have e2 : √3 / 2 * (Y / K) - √3 / 2 * (c.2 : ℝ) = √3 * ((Y - c.2 * K) / (2 * K)) := by
    field_simp
  rw [e1, e2, mul_pow, h3]
  field_simp
  ring
theorem lt_of_dist {K : ℕ} (hK : 0 < K) {d : R2d} {X Y : ℤ} (h0 : d 0 = X / (2 * K)) (h1 : d 1 = √3 / 2 * (Y / K)) {c : ℤ × ℤ}
    (h : dist d (site0 c) < 1) : (X - (2 * c.1 + c.2) * K) ^ 2 + 3 * (Y - c.2 * K) ^ 2 < 4 * (K : ℤ) ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e := dist_site hK h0 h1 c
  have h2 : dist d (site0 c) ^ 2 < 1 := by nlinarith [dist_nonneg (x := d) (y := site0 c)]
  have h3 : 4 * (K : ℝ) ^ 2 * dist d (site0 c) ^ 2 < 4 * (K : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hK']
  rw [e] at h3
  exact_mod_cast h3
def un (τ : ℝ) (K R : ℕ) : ℝ := √3 / 2 * Real.cos τ / (K * R)
theorem ht_eq {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) {d : R2d} {X Y : ℝ} (h0 : d 0 = X / (2 * K))
    (h1 : d 1 = √3 / 2 * (Y / K)) : ht τ d = un τ K R * (R * (Real.tan τ / √3) * X + R * Y) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [ht, h0, h1, un, Real.tan_eq_sin_div_cos]
  field_simp
theorem ht_pt {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) (p : ℕ) :
    ht τ (unpk K p) = un τ K R * (R * (Real.tan τ / √3) * ((px p : ℝ) - 32 * K) + R * ((py p : ℝ) - 8 * K)) :=
  ht_eq hc hK hR rfl rfl
theorem ht_site {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) (c : ℤ × ℤ) :
    ht τ (site0 c) = un τ K R * ((R * (Real.tan τ / √3) * ((2 * c.1 + c.2 : ℤ) : ℝ) + R * (c.2 : ℤ)) * K) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  rw [ht_eq hc hK hR (X := (2 * c.1 + c.2) * K) (Y := c.2 * K) (by rw [site0_zero]; field_simp) (by rw [site0_one]; field_simp)]
  push_cast
  ring
theorem lev_un {τ : ℝ} {K R : ℕ} (hR : 0 < R) (d : ℕ) : √3 / 2 * Real.cos τ * ((d : ℝ) / K) = un τ K R * (R * d) := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  rw [un]
  field_simp
theorem one_le_dist_pt {K : ℕ} (hK : 0 < K) {p u : ℕ} (h : 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u) ^ 2 + 3 * ((py p : ℤ) - py u) ^ 2) :
    1 ≤ dist (unpk K p) (unpk K u) := by
  by_contra hlt
  have e : dist (unpk K p) (unpk K u) = dist (unpk K p - unpk K u) (site0 (0, 0)) := by
    have : site0 (0, 0) = 0 := by simp [site0]
    rw [this, dist_zero_right, dist_eq_norm]
  rw [e] at hlt
  have := lt_of_dist hK (X := (px p : ℤ) - px u) (Y := (py p : ℤ) - py u) (by simp; ring) (by simp; ring) (not_le.1 hlt)
  simp only [mul_zero, add_zero, zero_mul, sub_zero] at this
  exact absurd this (not_lt.2 h)
theorem WinGood.pairwise_dist {K R : ℕ} {ρ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : (w.P.map (unpk K)).Pairwise fun a b => 1 ≤ dist a b :=
  List.pairwise_map.2 (h.sep.imp fun hpu => one_le_dist_pt hK hpu)
theorem WinGood.card {K R : ℕ} {ρ τ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : (toT τ K w).A.card = w.P.length := by
  classical
  have hn : (w.P.map (unpk K)).Nodup := (h.pairwise_dist hK).imp fun {a b} hab he => by
    rw [he, dist_self] at hab
    exact absurd hab (by norm_num)
  have : (toT τ K w).A = (w.P.map (unpk K)).toFinset := by simp [toT]
  rw [this, List.toFinset_card_of_nodup hn, List.length_map]
theorem WinGood.gain {K R : ℕ} {ρ τ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : ((w.P.length - cnt w.Z : ℕ) : ℝ) ≤ (toT τ K w).gain := by
  rw [Tmpl.gain, h.card hK, Nat.cast_sub h.cnt_le]
  have : (((toT τ K w).Z.card : ℕ) : ℝ) ≤ cnt w.Z := by exact_mod_cast card_zset_le w.Z
  linarith
theorem WinGood.sep_toT {K R : ℕ} {ρ τ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : Sep ((toT τ K w).A : Set R2d) := by
  intro a ha b hb hab
  obtain ⟨p, hp, rfl⟩ := mem_toT (Finset.mem_coe.1 ha)
  obtain ⟨u, hu, rfl⟩ := mem_toT (Finset.mem_coe.1 hb)
  have : Std.Symm fun a b : R2d => 1 ≤ dist a b := ⟨fun a b h => by rwa [dist_comm]⟩
  exact (h.pairwise_dist hK).forall (List.mem_map_of_mem hp) (List.mem_map_of_mem hu) hab
theorem Good.apart {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) {v w : Win} {c : ℤ × ℤ}
    (h : Good K R (R * (Real.tan τ / √3)) v w (2 * c.1 + c.2) c.2) {a a' : R2d} (ha : a ∈ (toT τ K v).A) (ha' : a' ∈ (toT τ K w).A)
    (hd : dist (a - a') (site0 c) < 1) :
    (toT τ K v).hi - ht τ (site0 c) ≤ (toT τ K w).lo ∨ (toT τ K w).hi ≤ (toT τ K v).lo - ht τ (site0 c) := by
  have hu : 0 ≤ un τ K R := by unfold un; positivity
  obtain ⟨p, hp, rfl⟩ := mem_toT ha
  obtain ⟨u, hu', rfl⟩ := mem_toT ha'
  simp only [toT]
  rw [lev_un hR, lev_un hR, lev_un hR, lev_un hR, ht_site hc hK hR, ← mul_sub, ← mul_sub]
  rcases h with h | h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left h hu)
  · exact Or.inr (mul_le_mul_of_nonneg_left h hu)
  · exfalso
    have := lt_of_dist hK (X := (px p : ℤ) - px u) (Y := (py p : ℤ) - py u) (by simp; ring) (by simp; ring) hd
    exact absurd this (not_lt.2 (h p hp u hu'))
theorem checkCell_sound' {K R : ℕ} {c : Cell} (h : checkCell K R c = true) {τ : ℝ} (hc : 0 < Real.cos τ)
    (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ListValid τ (fun i : Fin c.W.length => toT τ K c.W[i]) ∧ (∀ i : Fin c.W.length, 0 ≤ (toT τ K c.W[i]).gain) ∧
      √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) ≤ ∑ i : Fin c.W.length, (toT τ K c.W[i]).gain * ((toT τ K c.W[i]).hi - (toT τ K c.W[i]).lo) := by
  unfold checkCell at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hK, hR, hv, h⟩ := h
  have hK : 0 < K := Nat.le_of_ble_eq_true hK
  have hR : 0 < R := Nat.le_of_ble_eq_true hR
  have hv : c.val ≤ value c.W := Nat.le_of_ble_eq_true hv
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hu : 0 ≤ un τ K R := by unfold un; positivity
  have h0 : (c.r0 : ℝ) ≤ R * (Real.tan τ / √3) := by rwa [div_le_iff₀' hR'] at hl
  have h1 : R * (Real.tan τ / √3) ≤ (c.r1 : ℝ) := by rwa [le_div_iff₀' hR'] at hr
  obtain ⟨g1, g2⟩ := winsOK_sound hK h0 h1 h
  have gw : ∀ i : Fin c.W.length, WinGood K R (R * (Real.tan τ / √3)) c.W[i] := fun i => (g1 _ (List.getElem_mem i.2)).1
  refine ⟨⟨fun i => (gw i).sep_toT hK, fun i => ?_, fun i => ?_, fun i a ha => ?_, fun i a ha s hs hd => ?_, fun i i' s hs a ha a' ha' hd => ?_⟩,
    fun i => (Nat.cast_nonneg _).trans ((gw i).gain hK), ?_⟩
  · simp only [toT]
    positivity
  · simp only [toT]
    have : (c.W[i].lo : ℝ) ≤ c.W[i].hi := by exact_mod_cast (gw i).lo_le
    gcongr
  · obtain ⟨p, hp, rfl⟩ := mem_toT ha
    simp only [toT]
    rw [ht_pt hc hK hR, lev_un hR]
    exact mul_le_mul_of_nonneg_left ((gw i).pt p hp).low hu
  · obtain ⟨p, hp, rfl⟩ := mem_toT ha
    have hd' := lt_of_dist hK (X := (px p : ℤ) - 32 * K) (Y := (py p : ℤ) - 8 * K) (by simp) (by simp) hd
    rcases ((gw i).pt p hp).high (2 * s.1 + s.2) s.2 (by omega) hd' with ⟨S, J, hS, hJ, hz⟩ | g
    · exact absurd (mem_zset hz hS hJ) hs
    · simp only [toT]
      rw [ht_site hc hK hR, lev_un hR]
      exact mul_le_mul_of_nonneg_left g hu
  · rcases lt_trichotomy i i' with hii | rfl | hii
    · exact (List.pairwise_iff_getElem.1 g2 i i' i.2 i'.2 hii (2 * s.1 + s.2) s.2 (by omega)).apart hc hK hR ha ha' hd
    · refine ((g1 _ (List.getElem_mem i.2)).2 (2 * s.1 + s.2) s.2 (by omega) ?_).apart hc hK hR ha ha' hd
      by_contra hn
      push Not at hn
      exact hs rfl (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))
    · have g := (List.pairwise_iff_getElem.1 g2 i' i i'.2 i.2 hii (-(2 * s.1 + s.2)) (-s.2) (by omega)).symm
      rw [neg_neg, neg_neg] at g
      exact g.apart hc hK hR ha ha' hd
  · have e : ∀ W : List Win, (∀ w ∈ W, WinGood K R (R * (Real.tan τ / √3)) w) →
        √3 / 2 * Real.cos τ * ((value W : ℝ) / K) ≤ (W.map fun w => (toT τ K w).gain * ((toT τ K w).hi - (toT τ K w).lo)).sum := by
      intro W
      induction W with
      | nil => simp [value]
      | cons w t ih =>
        intro hW
        have hw := hW w (List.mem_cons_self)
        have i1 := ih fun u hu => hW u (List.mem_cons_of_mem _ hu)
        have e1 : (value (w :: t) : ℝ) = ((w.P.length - cnt w.Z : ℕ) : ℝ) * ((w.hi : ℝ) - w.lo) + value t := by
          rw [← Nat.cast_sub hw.lo_le]
          exact_mod_cast rfl
        have e2 : (toT τ K w).hi - (toT τ K w).lo = √3 / 2 * Real.cos τ * (((w.hi : ℝ) - w.lo) / K) := by
          simp only [toT]
          ring
        have e3 : (0 : ℝ) ≤ √3 / 2 * Real.cos τ * (((w.hi : ℝ) - w.lo) / K) := by
          have : (w.lo : ℝ) ≤ w.hi := by exact_mod_cast hw.lo_le
          have : (0 : ℝ) ≤ (w.hi : ℝ) - w.lo := by linarith
          positivity
        rw [List.map_cons, List.sum_cons, e1, e2]
        have := mul_le_mul_of_nonneg_right (hw.gain (τ := τ) hK) e3
        calc _ = ((w.P.length - cnt w.Z : ℕ) : ℝ) * (√3 / 2 * Real.cos τ * (((w.hi : ℝ) - w.lo) / K)) + √3 / 2 * Real.cos τ * ((value t : ℝ) / K) := by ring
          _ ≤ _ := add_le_add this i1
    have e4 := e c.W fun w hw => (g1 w hw).1
    have e5 := Fin.sum_univ_fun_getElem c.W fun w => (toT τ K w).gain * ((toT τ K w).hi - (toT τ K w).lo)
    refine le_trans ?_ (e4.trans e5.symm.le)
    have : (c.val : ℝ) ≤ value c.W := by exact_mod_cast hv
    gcongr
theorem cos_pos_of_small {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) : 0 < Real.cos τ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
theorem checkCell_sound {K R : ℕ} {c : Cell} (h : checkCell K R c = true) {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6)
    (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ∃ (n : ℕ) (W : Fin n → Tmpl), ListValid τ W ∧ (∀ i, 0 ≤ (W i).gain) ∧
      √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) ≤ ∑ i, (W i).gain * ((W i).hi - (W i).lo) :=
  ⟨_, _, checkCell_sound' h (cos_pos_of_small h0 h6) hl hr⟩
theorem cell_bound (hB : ListBound) {K R : ℕ} {c : Cell} (h : checkCell K R c = true) {τ : ℝ} (hg : GoodTilt τ) (h0 : 0 < τ) (h6 : τ < π / 6)
    (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ∃ x ∈ wallCosts τ, x ≤ √3 / 4 - √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) := by
  obtain ⟨n, W, hv, -, hs⟩ := checkCell_sound h h0 h6 hl hr
  exact ⟨_, hB n τ W hg hv, by linarith⟩
theorem checkAll_bound (hB : ListBound) {K R : ℕ} {L : List Cell} (h : checkAll K R L = true) {c : Cell} (hc : c ∈ L) {τ : ℝ} (hg : GoodTilt τ)
    (h0 : 0 < τ) (h6 : τ < π / 6) (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ∃ x ∈ wallCosts τ, x ≤ √3 / 4 - √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) :=
  cell_bound hB (checkAll_mem h c hc) hg h0 h6 hl hr
end
end E99Hoop.WallChk
end

section -- E99Hoop.Wall.Family
open scoped EuclideanGeometry
open Real
namespace E99Hoop
namespace Fam
noncomputable section
def Lc (φ : ℝ) (p : R2d) : ℝ := p 0 * Real.sin φ + p 1 * Real.cos φ
def Mc (φ : ℝ) (p : R2d) : ℝ := p 0 * Real.cos φ - p 1 * Real.sin φ
theorem ht_eq (φ x : ℝ) (p : R2d) : ht (φ + x) p = Real.cos x * Lc φ p + Real.sin x * Mc φ p := by
  simp only [ht, Lc, Mc, Real.sin_add, Real.cos_add]
  ring
theorem Mc_sub (φ : ℝ) (p q : R2d) : Mc φ (p - q) = Mc φ p - Mc φ q := by
  simp only [Mc, PiLp.sub_apply]
  ring
theorem abs_Mc_sub_le (φ : ℝ) (p q : R2d) : |Mc φ p - Mc φ q| ≤ dist p q := by
  apply abs_le_of_sq_le_sq _ dist_nonneg
  have h := Real.sin_sq_add_cos_sq φ
  have h1 : dist p q ^ 2 - (Mc φ p - Mc φ q) ^ 2 = (Lc φ p - Lc φ q) ^ 2 := by
    rw [dist_sq_eq]
    simp only [Mc, Lc]
    linear_combination (-(p 0 - q 0) ^ 2 - (p 1 - q 1) ^ 2) * h
  nlinarith [sq_nonneg (Lc φ p - Lc φ q)]
theorem site0_zero (c : ℤ × ℤ) : site0 c 0 = c.1 + c.2 / 2 := by
  simp only [site0, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul, zero_add, Real.cos_zero, Real.cos_pi_div_three]
  ring
theorem site0_one (c : ℤ × ℤ) : site0 c 1 = c.2 * (√3 / 2) := by
  simp only [site0, PiLp.add_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul, zero_add, Real.sin_zero, Real.sin_pi_div_three]
  ring
def nrm (a b : ℤ) : ℤ := a ^ 2 + a * b + b ^ 2
structure Dir (a b : ℤ) (φ : ℝ) : Prop where
  cop : IsCoprime a b
  pos : 0 < nrm a b
  cos : √(nrm a b : ℝ) * Real.cos φ = a + b / 2
  sin : √(nrm a b : ℝ) * Real.sin φ = -(b * (√3 / 2))
section
variable {a b : ℤ} {φ : ℝ}
theorem Dir.len_pos (h : Dir a b φ) : 0 < √(nrm a b : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.pos)
theorem Dir.len_sq (h : Dir a b φ) : √(nrm a b : ℝ) ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2 := by
  rw [Real.sq_sqrt (by exact_mod_cast h.pos.le)]
  simp [nrm]
theorem Dir.Lc_site (h : Dir a b φ) (c : ℤ × ℤ) :
    Lc φ (site0 c) = √3 / 2 / √(nrm a b : ℝ) * ((a * c.2 - b * c.1 : ℤ) : ℝ) := by
  have hl := h.len_pos
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne', Lc, site0_zero, site0_one]
  push_cast
  linear_combination ((c.1 : ℝ) + c.2 / 2) * h.sin + ((c.2 : ℝ) * (√3 / 2)) * h.cos
theorem Dir.exists_mul (h : Dir a b φ) {c : ℤ × ℤ} (hc : a * c.2 - b * c.1 = 0) :
    ∃ m : ℤ, c = (m * a, m * b) ∧ Mc φ (site0 c) = m * √(nrm a b : ℝ) := by
  have hl := h.len_pos
  obtain ⟨u, w, huw⟩ := h.cop
  have h1 : c.1 = (u * c.1 + w * c.2) * a := by linear_combination (-c.1) * huw - w * hc
  have h2 : c.2 = (u * c.1 + w * c.2) * b := by linear_combination (-c.2) * huw + u * hc
  refine ⟨u * c.1 + w * c.2, Prod.ext h1 h2, ?_⟩
  generalize u * c.1 + w * c.2 = m at h1 h2
  apply mul_right_cancel₀ hl.ne'
  have h3 : (c.1 : ℝ) = m * a := by exact_mod_cast h1
  have h4 : (c.2 : ℝ) = m * b := by exact_mod_cast h2
  have h5 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [Mc, site0_zero, site0_one, h3, h4]
  linear_combination (m * a + m * b / 2 : ℝ) * h.cos - (m * b * (√3 / 2) : ℝ) * h.sin - (m : ℝ) * h.len_sq + (m * b ^ 2 / 4 : ℝ) * h5
end
theorem runs_valid {n : ℕ} {a b : ℤ} {φ x s ε : ℝ} (hD : Dir a b φ) (hx : 0 < Real.cos x) (hs : 0 ≤ s) (hε : ε = 1 ∨ ε = -1)
    (hsin : Real.sin x = ε * s) (A : Fin n → Finset R2d) (Z : Fin n → Finset (ℤ × ℤ)) (lo hi m0 m1 : Fin n → ℝ)
    (hsep : ∀ i, Sep (A i : Set R2d)) (hlow : ∀ i, ∀ p ∈ A i, Lc φ p ≤ lo i)
    (hm : ∀ i, ∀ p ∈ A i, m0 i ≤ ε * Mc φ p ∧ ε * Mc φ p ≤ m1 i)
    (hZ : ∀ i, ∀ p ∈ A i, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z i)
    (hlo : ∀ i, 0 ≤ lo i) (hlo' : ∀ i, 0 ≤ lo i + m1 i * s)
    (hroom : ∀ i, lo i + (m1 i - m0 i + √(nrm a b : ℝ) + 1) * s ≤ hi i)
    (hord : ∀ i j, i < j → hi i ≤ lo j) (hhi : ∀ i, hi i ≤ √3 / 2 / √(nrm a b : ℝ) * Real.cos x) :
    ListValid (φ + x) (fun i => (⟨Z i, A i, lo i + m1 i * s, lo i + (m1 i + √(nrm a b : ℝ)) * s⟩ : Tmpl)) := by
  have hl := hD.len_pos
  set l := √(nrm a b : ℝ) with hldef
  have hls : 0 ≤ l * s := mul_nonneg hl.le hs
  have hσ : 0 < √3 / 2 / l := by positivity
  have hσx : 0 < √3 / 2 / l * Real.cos x := mul_pos hσ hx
  have hht : ∀ p, ht (φ + x) p = Real.cos x * Lc φ p + s * (ε * Mc φ p) := by
    intro p
    rw [ht_eq, hsin]
    ring
  have hεabs : ∀ t : ℝ, |ε * t| = |t| := by
    intro t
    rcases hε with h | h <;> simp [h]
  have hnear : ∀ p q : R2d, dist p q < 1 → |ε * Mc φ p - ε * Mc φ q| < 1 := by
    intro p q h
    rw [← mul_sub, hεabs]
    exact (abs_Mc_sub_le φ p q).trans_lt h
  have hsite : ∀ c : ℤ × ℤ, ht (φ + x) (site0 c) =
      √3 / 2 / l * Real.cos x * ((a * c.2 - b * c.1 : ℤ) : ℝ) + s * (ε * Mc φ (site0 c)) := by
    intro c
    rw [hht, hD.Lc_site]
    ring
  refine ⟨hsep, hlo', fun i => ?_, fun i p hp => ?_, fun i p hp c hc hd => ?_, fun i j c hij p hp q hq hd => ?_⟩
  · show lo i + m1 i * s ≤ lo i + (m1 i + l) * s
    nlinarith
  · show ht (φ + x) p ≤ lo i + m1 i * s
    rw [hht]
    have h1 := mul_le_mul_of_nonneg_left (hm i p hp).2 hs
    have h2 := mul_le_mul_of_nonneg_left (hlow i p hp) hx.le
    have h3 := mul_le_mul_of_nonneg_right (Real.cos_le_one x) (hlo i)
    linarith
  · show lo i + (m1 i + l) * s ≤ ht (φ + x) (site0 c)
    have h1 : 1 ≤ a * c.2 - b * c.1 := by
      by_contra h
      exact hc (hZ i p hp c hd (by omega))
    have h1' : (1 : ℝ) ≤ ((a * c.2 - b * c.1 : ℤ) : ℝ) := by exact_mod_cast h1
    have h2 := (abs_lt.1 (hnear _ _ hd)).2
    have h3 := mul_le_mul_of_nonneg_left (show m0 i - 1 ≤ ε * Mc φ (site0 c) by linarith [(hm i p hp).1]) hs
    have h4 := mul_le_mul_of_nonneg_left h1' hσx.le
    rw [hsite]
    linarith [hroom i, hhi i]
  · show lo i + (m1 i + l) * s - ht (φ + x) (site0 c) ≤ lo j + m1 j * s ∨ lo j + (m1 j + l) * s ≤ lo i + m1 i * s - ht (φ + x) (site0 c)
    have hd' := abs_lt.1 (hnear _ _ hd)
    rw [Mc_sub] at hd'
    have hp' := hm i p hp
    have hq' := hm j q hq
    have e1 : ε * (Mc φ p - Mc φ q) = ε * Mc φ p - ε * Mc φ q := by ring
    rw [e1] at hd'
    rw [hsite]
    have hb1 := mul_le_mul_of_nonneg_left (show m0 i - m1 j - 1 ≤ ε * Mc φ (site0 c) by linarith) hs
    have hb2 := mul_le_mul_of_nonneg_left (show ε * Mc φ (site0 c) ≤ m1 i - m0 j + 1 by linarith) hs
    have hri := hroom i
    have hrj := hroom j
    rcases lt_trichotomy (a * c.2 - b * c.1) 0 with h | h | h
    · right
      have h1 : ((a * c.2 - b * c.1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : a * c.2 - b * c.1 ≤ -1)
      have h4 := mul_le_mul_of_nonneg_left h1 hσx.le
      linarith [hhi j, hlo i]
    · rw [h, Int.cast_zero, mul_zero, zero_add]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · left
        linarith [hord i j hlt]
      · obtain ⟨m, hm1, hm2⟩ := hD.exists_mul h
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hij heq (by rw [hm1]; ext <;> simp)
        subst heq
        rw [← hldef] at hm2
        rw [hm2]
        have key : ∃ t : ℤ, t ≠ 0 ∧ ε * (m * l) = t * l := by
          rcases hε with h' | h'
          · exact ⟨m, hm0, by rw [h']; ring⟩
          · exact ⟨-m, by omega, by rw [h']; push_cast; ring⟩
        obtain ⟨t, ht0, ht1⟩ := key
        rw [ht1]
        rcases lt_or_gt_of_ne ht0 with h' | h'
        · right
          have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast (by omega : t ≤ -1)
          have := mul_le_mul_of_nonneg_right h2 hls
          linarith
        · left
          have h2 : (1 : ℝ) ≤ t := by exact_mod_cast h'
          have := mul_le_mul_of_nonneg_right h2 hls
          linarith
      · right
        linarith [hord j i hgt]
    · left
      have h1 : (1 : ℝ) ≤ ((a * c.2 - b * c.1 : ℤ) : ℝ) := by exact_mod_cast h
      have h4 := mul_le_mul_of_nonneg_left h1 hσx.le
      linarith [hhi i, hlo j]
theorem runs_cost (hB : ListBound) {n : ℕ} {a b : ℤ} {φ x s ε : ℝ} (hD : Dir a b φ) (hG : GoodTilt (φ + x)) (hx : 0 < Real.cos x) (hs : 0 ≤ s)
    (hε : ε = 1 ∨ ε = -1) (hsin : Real.sin x = ε * s) (A : Fin n → Finset R2d) (Z : Fin n → Finset (ℤ × ℤ)) (lo hi m0 m1 : Fin n → ℝ)
    (hsep : ∀ i, Sep (A i : Set R2d)) (hlow : ∀ i, ∀ p ∈ A i, Lc φ p ≤ lo i)
    (hm : ∀ i, ∀ p ∈ A i, m0 i ≤ ε * Mc φ p ∧ ε * Mc φ p ≤ m1 i)
    (hZ : ∀ i, ∀ p ∈ A i, ∀ c : ℤ × ℤ, dist p (site0 c) < 1 → a * c.2 - b * c.1 ≤ 0 → c ∈ Z i)
    (hlo : ∀ i, 0 ≤ lo i) (hlo' : ∀ i, 0 ≤ lo i + m1 i * s)
    (hroom : ∀ i, lo i + (m1 i - m0 i + √(nrm a b : ℝ) + 1) * s ≤ hi i)
    (hord : ∀ i j, i < j → hi i ≤ lo j) (hhi : ∀ i, hi i ≤ √3 / 2 / √(nrm a b : ℝ) * Real.cos x) :
    √3 / 4 - ∑ i, (((A i).card : ℝ) - (Z i).card) * (√(nrm a b : ℝ) * s) ∈ wallCosts (φ + x) := by
  have h := hB n (φ + x) _ hG (runs_valid hD hx hs hε hsin A Z lo hi m0 m1 hsep hlow hm hZ hlo hlo' hroom hord hhi)
  convert h using 4 with i
  simp only [Tmpl.gain]
  ring
end
end Fam
end E99Hoop
end

section -- E99Hoop.Wall.LatSum
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def rect (x₀ x₁ y₀ y₁ : ℝ) : Set R2d := {z | (x₀ ≤ z 0 ∧ z 0 ≤ x₁) ∧ y₀ ≤ z 1 ∧ z 1 ≤ y₁}
theorem measurableSet_rect (x₀ x₁ y₀ y₁ : ℝ) : MeasurableSet (rect x₀ x₁ y₀ y₁) := by
  have c0 : Measurable fun z : R2d => z 0 := by fun_prop
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  exact (c0 (measurableSet_Icc (a := x₀) (b := x₁))).inter (c1 (measurableSet_Icc (a := y₀) (b := y₁)))
theorem volume_rect (x₀ x₁ y₀ y₁ : ℝ) : volume (rect x₀ x₁ y₀ y₁) = ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  have hpre : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' rect x₀ x₁ y₀ y₁ = Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := by
    ext p
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    rfl
  rw [← mp_coords.measure_preimage (measurableSet_rect _ _ _ _).nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
theorem isBounded_rect (x₀ x₁ y₀ y₁ : ℝ) : Bornology.IsBounded (rect x₀ x₁ y₀ y₁) := by
  refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := (|x₀| + |x₁|) + (|y₀| + |y₁|))).subset ?_
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h5 : |p 0| ≤ |x₀| + |x₁| := abs_le.2 ⟨by linarith [neg_abs_le x₀, abs_nonneg x₁], by linarith [le_abs_self x₁, abs_nonneg x₀]⟩
  have h6 : |p 1| ≤ |y₀| + |y₁| := abs_le.2 ⟨by linarith [neg_abs_le y₀, abs_nonneg y₁], by linarith [le_abs_self y₁, abs_nonneg y₀]⟩
  have h7 : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
    rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
  have h8 := abs_le_of_sq_le_sq' h7 (by positivity)
  linarith [h8.2]
theorem rect_finite {X : Set R2d} (hs : Sep X) (x₀ x₁ y₀ y₁ : ℝ) : (X ∩ rect x₀ x₁ y₀ y₁).Finite := hs.finite_inter (isBounded_rect _ _ _ _)
theorem card_rect_le {S : Finset R2d} (hs : Sep (S : Set R2d)) {x₀ y₀ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p ∈ S, p ∈ rect x₀ (x₀ + a) y₀ (y₀ + b)) : (S.card : ℝ) ≤ 4 / 3 * ((a + 1) * (b + 1)) := by
  have h1 : volume (⋃ p ∈ S, Metric.ball p (1 / 2)) = ∑ p ∈ S, volume (Metric.ball p (1 / 2)) :=
    measure_biUnion_finset (fun p hp q hq hne => Metric.ball_disjoint_ball (by have := hs p hp q hq hne; linarith)) fun p _ => measurableSet_ball
  have h2 : (⋃ p ∈ S, Metric.ball p (1 / 2)) ⊆ rect (x₀ - 1 / 2) (x₀ + a + 1 / 2) (y₀ - 1 / 2) (y₀ + b + 1 / 2) := by
    refine Set.iUnion₂_subset fun p hp z hz => ?_
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h p hp
    rw [Metric.mem_ball, dist_eq_norm] at hz
    obtain ⟨h3, h4⟩ := LatK.abs_coord_le (z - p)
    rw [PiLp.sub_apply] at h3 h4
    have h5 := abs_le.1 (h3.trans hz.le)
    have h6 := abs_le.1 (h4.trans hz.le)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h3 := measure_mono (μ := volume) h2
  have h4 : ∀ p : R2d, ENNReal.ofReal (3 / 4) ≤ volume (Metric.ball p (1 / 2)) := by
    intro p
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Real.pi_gt_three]
  have h5 : ENNReal.ofReal (S.card * (3 / 4)) ≤ ENNReal.ofReal ((a + 1) * (b + 1)) := by
    calc ENNReal.ofReal (S.card * (3 / 4)) = ∑ _p ∈ S, ENNReal.ofReal (3 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ∑ p ∈ S, volume (Metric.ball p (1 / 2)) := Finset.sum_le_sum fun p _ => h4 p
      _ ≤ _ := by
          rw [← h1]
          refine h3.trans (le_of_eq ?_)
          rw [volume_rect, ← ENNReal.ofReal_mul (by linarith)]
          congr 1
          ring
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  linarith
theorem ncard_rect_le {X : Set R2d} (hs : Sep X) (x₀ y₀ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((X ∩ rect x₀ (x₀ + a) y₀ (y₀ + b)).ncard : ℝ) ≤ 4 / 3 * ((a + 1) * (b + 1)) := by
  have hf := rect_finite hs x₀ (x₀ + a) y₀ (y₀ + b)
  rw [Set.ncard_eq_toFinset_card _ hf]
  refine card_rect_le (x₀ := x₀) (y₀ := y₀) (hs.mono fun p hp => ?_) ha hb fun p hp => ?_
  · exact ((hf.mem_toFinset).1 hp).1
  · exact ((hf.mem_toFinset).1 hp).2
theorem integral_stretch (φ : ℝ → ℝ) (hφ : Measurable φ) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∫ z : R2d, (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * φ (z 1) = N * ∫ y, φ y := by
  have c0 : Measurable fun z : R2d => z 0 := by fun_prop
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  have hi : Measurable ((Set.Ico s (s + N)).indicator fun _ => (1 : ℝ)) := measurable_const.indicator measurableSet_Ico
  have h := integral_map (μ := (volume : Measure (ℝ × ℝ))) mp_coords.measurable.aemeasurable
    (f := fun z : R2d => (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * φ (z 1)) ((hi.comp c0).mul (hφ.comp c1)).aestronglyMeasurable
  rw [mp_coords.map_eq] at h
  rw [h, Measure.volume_eq_prod]
  have h2 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) ((Set.Ico s (s + N)).indicator fun _ => (1 : ℝ)) φ
  have h3 : ∫ x, (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) x = N := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, measureReal_def, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hN, smul_eq_mul, mul_one]
  rw [h3] at h2
  rw [← h2]
  rfl
theorem latSum_explicit (τ : ℝ) (o : R2d) (φ : ℝ → ℝ) (L A B : ℝ) (kinks : Finset ℝ) (s N : ℝ) (hL0 : 0 ≤ L) (hAB : A ≤ B) (hN : 0 ≤ N)
    (hL : ∀ y z, |φ y - φ z| ≤ L * |y - z|) (h1 : ∀ y, |φ y| ≤ 1) (h0 : ∀ y, y ∉ Set.Icc A B → φ y = 0)
    (haff : ∀ y, (∀ k ∈ kinks, 2 < |y - k|) → ∃ a b : ℝ, ∀ z, |z - y| ≤ 2 → φ z = a * z + b) :
    |√3 / 2 * (∑ᶠ p ∈ latStretch τ o s N, φ (p 1)) - N * ∫ y, φ y| ≤ 6 * (L * kinks.card * (N + 1) + (B - A + 1)) := by
  classical
  have c0 : Measurable fun z : R2d => z 0 := by fun_prop
  have c1 : Measurable fun z : R2d => z 1 := by fun_prop
  have hφ : Continuous φ := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun y z => by
    rw [Real.dist_eq, Real.dist_eq]
    exact hL y z).continuous
  have h3 : √3 ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hfin : {p ∈ latStretch τ o s N | A - 1 ≤ p 1 ∧ p 1 ≤ B + 1}.Finite := by
    refine (rect_finite (sep_unitLattice τ o) s (s + N) (A - 1) (B + 1)).subset ?_
    rintro p ⟨⟨hp, h4, h5⟩, h6⟩
    exact ⟨hp, ⟨h4, h5.le⟩, h6⟩
  set S := hfin.toFinset with hSdef
  have hS : ∀ q, q ∈ S ↔ (q ∈ unitLattice τ o ∧ s ≤ q 0 ∧ q 0 < s + N) ∧ A - 1 ≤ q 1 ∧ q 1 ≤ B + 1 := fun q => by
    rw [hSdef, Set.Finite.mem_toFinset]
    rfl
  have hSΛ : ∀ q ∈ S, q ∈ unitLattice τ o := fun q hq => ((hS q).1 hq).1.1
  have hsum : ∑ᶠ p ∈ latStretch τ o s N, φ (p 1) = ∑ q ∈ S, φ (q 1) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext q
    simp only [Set.mem_inter_iff, Finset.mem_coe, Function.mem_support]
    refine and_congr_left fun hq => ?_
    have hq1 : q 1 ∈ Set.Icc A B := by
      by_contra hc
      exact hq (h0 _ hc)
    rw [hS]
    exact ⟨fun h => ⟨h, by linarith [hq1.1], by linarith [hq1.2]⟩, fun h => h.1⟩
  set m : R2d → ℝ := fun q => ∫ z, LatK.ker τ (z - q) * φ (z 1) with hm
  have hint : ∀ q : R2d, Integrable fun z : R2d => LatK.ker τ (z - q) * φ (z 1) := fun q =>
    ((LatK.integrable_ker τ).comp_sub_right q).mul_bdd (c := 1) (hφ.measurable.comp c1).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact h1 _)
  have hm2 : ∀ q : R2d, m q = ∫ w, LatK.ker τ w * φ (q 1 + w 1) := fun q => by
    change ∫ z, LatK.ker τ (z - q) * φ (z 1) = _
    rw [← integral_sub_right_eq_self (fun w : R2d => LatK.ker τ w * φ (q 1 + w 1)) q]
    congr 1
    funext z
    rw [PiLp.sub_apply, add_sub_cancel]
  have near : ∀ k : ℝ, ((S.filter fun q => |q 1 - k| ≤ 2).card : ℝ) ≤ 4 / 3 * ((N + 1) * (4 + 1)) := fun k => by
    refine card_rect_le (x₀ := s) (y₀ := k - 2) (((sep_unitLattice τ o)).mono fun q hq => ?_) hN (by norm_num) fun q hq => ?_
    · exact hSΛ q (Finset.mem_filter.1 hq).1
    · obtain ⟨hq, hk⟩ := Finset.mem_filter.1 hq
      obtain ⟨⟨-, h4, h5⟩, -⟩ := (hS q).1 hq
      have := abs_le.1 hk
      exact ⟨⟨h4, h5.le⟩, by linarith [this.1], by linarith [this.2]⟩
  have E1 : |∑ q ∈ S, (√3 / 2 * φ (q 1) - m q)| ≤ 6 * (L * kinks.card * (N + 1)) := by
    have hle : ∀ q ∈ S, |√3 / 2 * φ (q 1) - m q| ≤ ∑ k ∈ kinks, if |q 1 - k| ≤ 2 then √3 / 2 * L else 0 := by
      intro q _
      have hnn : ∀ k ∈ kinks, 0 ≤ if |q 1 - k| ≤ 2 then √3 / 2 * L else 0 := fun k _ => by split_ifs <;> positivity
      by_cases hk : ∃ k ∈ kinks, |q 1 - k| ≤ 2
      · obtain ⟨k, hk, hk2⟩ := hk
        refine le_trans ?_ (Finset.single_le_sum hnn hk)
        rw [if_pos hk2, hm2]
        exact LatK.abs_mean_sub_le τ hφ hL hL0 _
      · push Not at hk
        obtain ⟨a, b, hab⟩ := haff (q 1) hk
        rw [hm2, LatK.mean_eq τ hab, sub_self, abs_zero]
        exact Finset.sum_nonneg hnn
    calc |∑ q ∈ S, (√3 / 2 * φ (q 1) - m q)| ≤ ∑ q ∈ S, |√3 / 2 * φ (q 1) - m q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S, ∑ k ∈ kinks, (if |q 1 - k| ≤ 2 then √3 / 2 * L else 0) := Finset.sum_le_sum hle
      _ = ∑ k ∈ kinks, ((S.filter fun q => |q 1 - k| ≤ 2).card : ℝ) * (√3 / 2 * L) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _k ∈ kinks, 6 * (L * (N + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h4 : 0 ≤ L * (N + 1) := by positivity
          calc ((S.filter fun q => |q 1 - k| ≤ 2).card : ℝ) * (√3 / 2 * L) ≤ 4 / 3 * ((N + 1) * (4 + 1)) * (√3 / 2 * L) :=
                mul_le_mul_of_nonneg_right (near k) (by positivity)
            _ = 10 / 3 * √3 * (L * (N + 1)) := by ring
            _ ≤ 6 * (L * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) h4
      _ = 6 * (L * kinks.card * (N + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  set I : ℝ → ℝ := (Set.Ico s (s + N)).indicator fun _ => (1 : ℝ) with hI
  have hIm : Measurable I := measurable_const.indicator measurableSet_Ico
  set R₁ := rect (s - 1) (s + 1) A B with hR₁
  set R₂ := rect (s + N - 1) (s + N + 1) A B with hR₂
  have hvol : ∀ x : ℝ, volume (rect (x - 1) (x + 1) A B) = ENNReal.ofReal (2 * (B - A)) := fun x => by
    rw [volume_rect, ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  have hRi : ∀ x : ℝ, Integrable ((rect (x - 1) (x + 1) A B).indicator fun _ => (1 : ℝ)) := fun x =>
    (integrable_indicator_iff (measurableSet_rect _ _ _ _)).2 (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
  have hRint : ∀ x : ℝ, ∫ z, (rect (x - 1) (x + 1) A B).indicator (fun _ => (1 : ℝ)) z = 2 * (B - A) := fun x => by
    rw [integral_indicator (measurableSet_rect _ _ _ _), setIntegral_const, measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]
  have key : ∀ z : R2d, |(∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1)| ≤ R₁.indicator (fun _ => (1 : ℝ)) z + R₂.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    have n1 : 0 ≤ R₁.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have n2 : 0 ≤ R₂.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hz : z 1 ∈ Set.Icc A B
    swap
    · rw [h0 _ hz, mul_zero, abs_zero]
      exact add_nonneg n1 n2
    have hI01 : 0 ≤ I (z 0) ∧ I (z 0) ≤ 1 := by
      rw [hI]
      by_cases h : z 0 ∈ Set.Ico s (s + N)
      · rw [Set.indicator_of_mem h]
        norm_num
      · rw [Set.indicator_of_notMem h]
        norm_num
    have hK0 := LatK.ksum_nonneg τ S z
    have hK1 := LatK.ksum_le_one hSΛ z
    have hle : |(∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 ⟨by linarith [hI01.2], by linarith [hI01.1]⟩) (abs_nonneg _) (h1 _)
    by_cases r1 : z ∈ R₁
    · rw [Set.indicator_of_mem r1]
      linarith
    by_cases r2 : z ∈ R₂
    · rw [Set.indicator_of_mem r2]
      linarith
    have hdiff : ∑ q ∈ S, LatK.ker τ (z - q) - I (z 0) = 0 := by
      have close : ∀ q : R2d, ‖z - q‖ ≤ 1 → |z 0 - q 0| ≤ 1 ∧ |z 1 - q 1| ≤ 1 := fun q hq => by
        obtain ⟨h4, h5⟩ := LatK.abs_coord_le (z - q)
        rw [PiLp.sub_apply] at h4 h5
        exact ⟨h4.trans hq, h5.trans hq⟩
      by_cases hin : s + 1 < z 0 ∧ z 0 < s + N - 1
      · have hmem : z 0 ∈ Set.Ico s (s + N) := ⟨by linarith [hin.1], by linarith [hin.2]⟩
        rw [LatK.ksum_eq_one hSΛ fun q hq hqz => ?_, hI, Set.indicator_of_mem hmem, sub_self]
        obtain ⟨h4, h5⟩ := close q hqz
        rw [abs_le] at h4 h5
        exact (hS q).2 ⟨⟨hq, by linarith [hin.1, h4.2], by linarith [hin.2, h4.1]⟩, by linarith [hz.1, h5.2], by linarith [hz.2, h5.1]⟩
      · have hout : z 0 < s - 1 ∨ s + N + 1 < z 0 := by
          by_contra hc
          push Not at hc
          by_cases h4 : z 0 ≤ s + 1
          · exact r1 ⟨⟨hc.1, h4⟩, hz⟩
          · push Not at h4
            refine r2 ⟨⟨?_, hc.2⟩, hz⟩
            by_contra h5
            push Not at h5
            exact hin ⟨h4, h5⟩
        rw [LatK.ksum_eq_zero fun q hq => ?_, hI, Set.indicator_of_notMem, sub_self]
        · rintro ⟨h4, h5⟩
          rcases hout with h | h <;> linarith
        · by_contra hc
          push Not at hc
          have h4 := abs_le.1 (close q hc).1
          obtain ⟨⟨-, h5, h6⟩, -⟩ := (hS q).1 hq
          rcases hout with h | h
          · linarith [h4.1]
          · linarith [h4.2]
    rw [hdiff, zero_mul, abs_zero]
    exact add_nonneg n1 n2
  have hsumint : Integrable fun z : R2d => ∑ q ∈ S, LatK.ker τ (z - q) * φ (z 1) := integrable_finsetSum _ fun q _ => hint q
  have hGi : Integrable fun z : R2d => (∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1) := by
    refine ((hRi s).add (hRi (s + N))).mono' ?_ (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact key z)
    refine (((Finset.measurable_sum _ fun q _ => (LatK.measurable_ker τ).comp (measurable_id.sub_const q)).sub (hIm.comp c0)).mul
      (hφ.measurable.comp c1)).aestronglyMeasurable
  have hsplit : ∑ q ∈ S, m q - N * ∫ y, φ y = ∫ z : R2d, (∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1) := by
    have h4 : (fun z : R2d => I (z 0) * φ (z 1)) =
        fun z => ∑ q ∈ S, LatK.ker τ (z - q) * φ (z 1) - (∑ q ∈ S, LatK.ker τ (z - q) - I (z 0)) * φ (z 1) := by
      funext z
      rw [← Finset.sum_mul]
      ring
    have h5 := integral_stretch φ hφ.measurable s hN
    change ∫ z : R2d, I (z 0) * φ (z 1) = _ at h5
    rw [h4, integral_sub hsumint hGi, integral_finsetSum _ fun q _ => hint q] at h5
    rw [← h5]
    ring
  have E2 : |∑ q ∈ S, m q - N * ∫ y, φ y| ≤ 4 * (B - A) := by
    rw [hsplit, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hRi s).add (hRi (s + N))) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact key z)).trans (le_of_eq ?_)
    have h4 := integral_add (hRi s) (hRi (s + N))
    rw [hRint, hRint] at h4
    refine Eq.trans h4 ?_
    ring
  have hfinal : √3 / 2 * (∑ q ∈ S, φ (q 1)) - N * ∫ y, φ y = ∑ q ∈ S, (√3 / 2 * φ (q 1) - m q) + (∑ q ∈ S, m q - N * ∫ y, φ y) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [hsum, hfinal]
  refine (abs_add_le _ _).trans ?_
  linarith
theorem latSum : LatSum :=
  ⟨6, by norm_num, fun τ o φ L A B kinks s N hL0 hAB hN hL h1 h0 haff => latSum_explicit τ o φ L A B kinks s N hL0 hAB hN hL h1 h0 haff⟩
end
end E99Hoop
end

section -- E99Hoop.Wall.ListWall
open scoped EuclideanGeometry
open Real
namespace E99Hoop.ListWall
noncomputable section
def anchors (τ : ℝ) (t : Tmpl) : Set R2d := {p ∈ unitLattice τ 0 | t.lo < -p 1 ∧ -p 1 ≤ t.hi}
def newPts {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Set R2d := {x | ∃ i, ∃ p ∈ anchors τ (W i), ∃ a ∈ (W i).A, x = p + rot τ a}
def outPts {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Set R2d := {x | ∃ i, ∃ p ∈ anchors τ (W i), ∃ z ∈ (W i).Z, x = p + rot τ (site0 z)}
def listWall {ι : Type} (τ : ℝ) (W : ι → Tmpl) : Set R2d := {p | p ∈ unitLattice τ 0 ∧ p 1 < 0 ∧ p ∉ outPts τ W} ∪ newPts τ W
theorem rot_site0 (τ : ℝ) (c : ℤ × ℤ) : rot τ (site0 c) = (c.1 : ℝ) • e τ + (c.2 : ℝ) • e (τ + π / 3) := by
  rw [site0, rot_add, rot_smul, rot_smul, rot_e, rot_e, zero_add, zero_add, add_comm (π / 3) τ]
theorem rot_site0_mem (τ : ℝ) (c : ℤ × ℤ) : rot τ (site0 c) ∈ latVec τ := mem_latVec.2 ⟨c.1, c.2, rot_site0 τ c⟩
theorem exists_site0 {τ : ℝ} {o p q : R2d} (hp : p ∈ unitLattice τ o) (hq : q ∈ unitLattice τ o) : ∃ c : ℤ × ℤ, q = p + rot τ (site0 c) := by
  obtain ⟨a, b, h⟩ := mem_latVec.1 (sub_mem_latVec hq hp)
  refine ⟨(a, b), ?_⟩
  rw [rot_site0, ← h]
  abel
theorem add_rot_one (τ : ℝ) (p v : R2d) : (p + rot τ v) 1 = p 1 + ht τ v := by rw [PiLp.add_apply, rot_one]
variable {ι : Type} {τ : ℝ} {W : ι → Tmpl}
theorem new_neg (h : ListValid τ W) {i : ι} {p a : R2d} (hp : p ∈ anchors τ (W i)) (ha : a ∈ (W i).A) : (p + rot τ a) 1 < 0 := by
  rw [add_rot_one]
  linarith [h.low i a ha, hp.2.1]
theorem new_far_kept (h : ListValid τ W) {i : ι} {p a q : R2d} (hp : p ∈ anchors τ (W i)) (ha : a ∈ (W i).A) (hq : q ∈ unitLattice τ 0) (hq0 : q 1 < 0)
    (hqo : q ∉ outPts τ W) : 1 ≤ dist (p + rot τ a) q := by
  by_contra hd
  rw [not_le] at hd
  obtain ⟨c, rfl⟩ := exists_site0 hp.1 hq
  rw [dist_add_left, dist_rot] at hd
  have hc : c ∉ (W i).Z := fun hc => hqo ⟨i, p, hp, c, hc, rfl⟩
  have h1 := h.high i a ha c hc hd
  rw [add_rot_one] at hq0
  linarith [hp.2.2]
theorem new_far_new (h : ListValid τ W) {i j : ι} {p q a b : R2d} (hp : p ∈ anchors τ (W i)) (ha : a ∈ (W i).A) (hq : q ∈ anchors τ (W j)) (hb : b ∈ (W j).A)
    (hd : dist (p + rot τ a) (q + rot τ b) < 1) : i = j ∧ p = q ∧ a = b := by
  obtain ⟨c, hc⟩ := exists_site0 hp.1 hq.1
  have hd2 : dist (a - b) (site0 c) < 1 := by
    rw [hc, add_assoc, dist_add_left, ← rot_add, dist_rot, dist_eq_norm] at hd
    rw [dist_eq_norm]
    convert hd using 2
    abel
  by_cases h0 : i = j ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hs : site0 0 = 0 := by simp [site0]
    rw [hs, dist_zero_right, ← dist_eq_norm] at hd2
    have hr : rot τ (0 : R2d) = 0 := by simpa using rot_smul τ 0 (0 : R2d)
    rw [hs, hr, add_zero] at hc
    exact ⟨rfl, hc.symm, (h.sep i).eq_of_dist_lt ha hb hd2⟩
  · exfalso
    have h1 := h.apart i j c (fun hij hc0 => h0 ⟨hij, hc0⟩) a ha b hb hd2
    have h2 : q 1 = p 1 + ht τ (site0 c) := by rw [hc, add_rot_one]
    obtain ⟨-, hp1, hp2⟩ := hp
    obtain ⟨-, hq1, hq2⟩ := hq
    rcases h1 with h1 | h1 <;> linarith
def skin [Fintype ι] (W : ι → Tmpl) : ℝ := ∑ i, (|(W i).hi| + ∑ a ∈ (W i).A, ‖a‖ + ∑ z ∈ (W i).Z, ‖site0 z‖)
theorem term_nonneg (t : Tmpl) : 0 ≤ |t.hi| + ∑ a ∈ t.A, ‖a‖ + ∑ z ∈ t.Z, ‖site0 z‖ := by positivity
theorem skin_nonneg [Fintype ι] (W : ι → Tmpl) : 0 ≤ skin W := Finset.sum_nonneg fun i _ => term_nonneg (W i)
theorem term_le_skin [Fintype ι] (W : ι → Tmpl) (i : ι) : |(W i).hi| + ∑ a ∈ (W i).A, ‖a‖ + ∑ z ∈ (W i).Z, ‖site0 z‖ ≤ skin W :=
  Finset.single_le_sum (f := fun i => |(W i).hi| + ∑ a ∈ (W i).A, ‖a‖ + ∑ z ∈ (W i).Z, ‖site0 z‖) (fun i _ => term_nonneg (W i)) (Finset.mem_univ i)
theorem hi_add_norm_le [Fintype ι] (W : ι → Tmpl) {i : ι} {a : R2d} (ha : a ∈ (W i).A) : (W i).hi + ‖a‖ ≤ skin W := by
  have h1 := term_le_skin W i
  have h2 := Finset.single_le_sum (f := fun a : R2d => ‖a‖) (fun a _ => norm_nonneg a) ha
  have h3 : 0 ≤ ∑ z ∈ (W i).Z, ‖site0 z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := le_abs_self (W i).hi
  linarith
theorem hi_add_norm_site_le [Fintype ι] (W : ι → Tmpl) {i : ι} {z : ℤ × ℤ} (hz : z ∈ (W i).Z) : (W i).hi + ‖site0 z‖ ≤ skin W := by
  have h1 := term_le_skin W i
  have h2 := Finset.single_le_sum (f := fun z : ℤ × ℤ => ‖site0 z‖) (fun z _ => norm_nonneg _) hz
  have h3 : 0 ≤ ∑ a ∈ (W i).A, ‖a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 := le_abs_self (W i).hi
  linarith
theorem abs_coord_le (v : R2d) (k : Fin 2) : |v k| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v k
  rwa [Real.norm_eq_abs] at this
theorem depth_le {t : Tmpl} {p : R2d} (hp : p ∈ anchors τ t) (v : R2d) : -(p + rot τ v) 1 ≤ t.hi + ‖v‖ := by
  have h1 := abs_coord_le (rot τ v) 1
  rw [norm_rot] at h1
  rw [PiLp.add_apply]
  linarith [hp.2.2, neg_abs_le ((rot τ v) 1)]
theorem listWall_isWall [Fintype ι] (h : ListValid τ W) : IsWallBelow (unitLattice τ 0) (listWall τ W) (skin W) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨hx, hx0, hxo⟩ | ⟨i, p, hp, a, ha, rfl⟩) y (⟨hy, hy0, hyo⟩ | ⟨j, q, hq, b, hb, rfl⟩) hne
    · exact sep_unitLattice τ 0 x hx y hy hne
    · rw [dist_comm]
      exact new_far_kept h hq hb hx hx0 hxo
    · exact new_far_kept h hp ha hy hy0 hyo
    · by_contra hd
      obtain ⟨-, rfl, rfl⟩ := new_far_new h hp ha hq hb (not_le.1 hd)
      exact hne rfl
  · rintro x (⟨-, hx0, -⟩ | ⟨i, p, hp, a, ha, rfl⟩)
    · exact hx0.le
    · exact (new_neg h hp ha).le
  · intro x hx
    constructor
    · rintro (⟨hx1, -, -⟩ | ⟨i, p, hp, a, ha, rfl⟩)
      · exact hx1
      · exact absurd (depth_le hp a) (by linarith [hi_add_norm_le W ha])
    · intro hxL
      refine Or.inl ⟨hxL, by linarith [skin_nonneg W], ?_⟩
      rintro ⟨i, p, hp, z, hz, rfl⟩
      linarith [depth_le hp (site0 z), hi_add_norm_site_le W hz]
end
end E99Hoop.ListWall
end

section -- E99Hoop.Wall.Mirror
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace WallMir
def mir (p : R2d) : R2d := !₂[-p 0, p 1]
@[simp] theorem mir_zero_coord (p : R2d) : mir p 0 = -p 0 := rfl
@[simp] theorem mir_one_coord (p : R2d) : mir p 1 = p 1 := rfl
@[simp] theorem mir_mir (p : R2d) : mir (mir p) = p := ext2 (by simp) (by simp)
theorem mir_sub (p q : R2d) : mir (p - q) = mir p - mir q := ext2 (by simp; ring) (by simp)
theorem mir_add (p q : R2d) : mir (p + q) = mir p + mir q := ext2 (by simp; ring) (by simp)
theorem mir_smul (c : ℝ) (p : R2d) : mir (c • p) = c • mir p := ext2 (by simp) (by simp)
theorem dist_mir (p q : R2d) : dist (mir p) (mir q) = dist p q := by
  have h : dist (mir p) (mir q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [mir_zero_coord, mir_one_coord]
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h
theorem mir_e (α : ℝ) : mir (e α) = e (π - α) :=
  ext2 (by simp [Real.cos_pi_sub]) (by simp [Real.sin_pi_sub])
theorem mir_mem_latVec {τ : ℝ} {v : R2d} (h : v ∈ latVec τ) : mir v ∈ latVec (-τ) := by
  obtain ⟨a, b, rfl⟩ := mem_latVec.1 h
  have h1 : mir (e τ) ∈ latVec (-τ) := by
    have := e_mem_latVec (-τ) 3
    rw [mir_e]
    convert this using 2
    push_cast
    ring
  have h2 : mir (e (τ + π / 3)) ∈ latVec (-τ) := by
    have := e_mem_latVec (-τ) 2
    rw [mir_e]
    convert this using 2
    push_cast
    ring
  have h3 := (latVec (-τ)).add_mem ((latVec (-τ)).zsmul_mem h1 a) ((latVec (-τ)).zsmul_mem h2 b)
  rw [mir_add, mir_smul, mir_smul]
  simpa only [Int.cast_smul_eq_zsmul] using h3
theorem mir_mem_unitLattice {τ : ℝ} {o p : R2d} : mir p ∈ unitLattice (-τ) (mir o) ↔ p ∈ unitLattice τ o := by
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, ← mir_sub]
  refine ⟨fun h => ?_, mir_mem_latVec⟩
  have := mir_mem_latVec h
  rwa [mir_mir, neg_neg] at this
theorem isWall_mir {τ : ℝ} {o : R2d} {X : Set R2d} {T : ℝ} (h : IsWallBelow (unitLattice τ o) X T) :
    IsWallBelow (unitLattice (-τ) (mir o)) {p | mir p ∈ X} T := by
  refine ⟨fun p hp q hq hne => ?_, fun p hp => h.2.1 (mir p) hp, fun p hp => ?_⟩
  · rw [← dist_mir]
    exact h.1 _ hp _ hq fun h' => hne (by rw [← mir_mir p, h', mir_mir])
  · rw [Set.mem_ofPred_eq, h.2.2 (mir p) hp, ← mir_mem_unitLattice, mir_mir]
theorem exists_gap {F : Set ℝ} (hF : F.Finite) (c : ℝ) : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x ∈ F, c < x → c + ε ≤ x := by
  rw [Filter.eventually_all_finite hF]
  intro x _
  by_cases h : c < x
  · have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < x - c :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [h1] with ε hε _
    linarith
  · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
theorem exists_stretch_mir {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s N : ℝ) :
    ∃ s', stretchCost {p | mir p ∈ X} T K s' N = stretchCost X T K s N := by
  have hs' : Sep {p | mir p ∈ X} := by
    intro p hp q hq hne
    rw [← dist_mir]
    exact hs _ hp _ hq fun h' => hne (by rw [← mir_mir p, h', mir_mir])
  have hfin := ((strip_finite hs' (fun p hp => hy (mir p) hp) (-s - N) (N + 1) (T + K)).image fun p : R2d => p 0)
  have e3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have e4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨ε, ⟨h1, h2⟩, h3, h4⟩ := (((exists_gap hfin (-s - N)).and (exists_gap hfin (-s))).and (e3.and e4)).exists
  refine ⟨-s - N + ε, ?_⟩
  have key : strip {p | mir p ∈ X} (-s - N + ε) N (T + K) = mir '' strip X s N (T + K) := by
    ext q
    constructor
    · rintro ⟨hq, a, b, c⟩
      refine ⟨mir q, ⟨hq, ?_, ?_, c⟩, mir_mir q⟩
      · rw [mir_zero_coord]
        by_contra h
        have := h2 (q 0) ⟨q, ⟨hq, by linarith, by linarith, c⟩, rfl⟩ (by linarith)
        linarith
      · rw [mir_zero_coord]
        linarith
    · rintro ⟨p, ⟨hp, a, b, c⟩, rfl⟩
      have hp' : mir (mir p) ∈ X := by rwa [mir_mir]
      refine ⟨hp', ?_, ?_, c⟩
      · exact h1 (mir p 0) ⟨mir p, ⟨hp', by rw [mir_zero_coord]; linarith, by rw [mir_zero_coord]; linarith, c⟩, rfl⟩
          (by rw [mir_zero_coord]; linarith)
      · rw [mir_zero_coord]
        linarith
  rw [stretchCost, stretchCost, key, finsum_mem_image fun p _ q _ h => by rw [← mir_mir p, h, mir_mir]]
  simp only [mir_one_coord]
theorem wallCosts_subset_neg (τ : ℝ) : wallCosts τ ⊆ wallCosts (-τ) := by
  rintro c ⟨o, X, h⟩
  refine ⟨mir o, {p | mir p ∈ X}, fun δ hδ M => ?_⟩
  obtain ⟨T, K, s, N, h1, h2, h3, h4, h5, h6, h7⟩ := h δ hδ M
  obtain ⟨s', hs'⟩ := exists_stretch_mir h6.1 h6.2.1 T K s N
  exact ⟨T, K, s', N, h1, h2, h3, h4, h5, isWall_mir h6, hs'.trans_le h7⟩
theorem wallCosts_neg (τ : ℝ) : wallCosts (-τ) = wallCosts τ :=
  (by simpa using wallCosts_subset_neg (-τ) : wallCosts (-τ) ⊆ wallCosts τ).antisymm (wallCosts_subset_neg τ)
theorem w_neg (τ : ℝ) : w (-τ) = w τ := by rw [w, w, wallCosts_neg]
end WallMir
end
end E99Hoop
end

section -- E99Hoop.Wall.RepeatTools
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
namespace Rep
theorem card_le {F : Finset R2d} (hF : Sep (F : Set R2d)) {a b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ p ∈ F, a ≤ p 0 ∧ p 0 ≤ a + A ∧ b ≤ p 1 ∧ p 1 ≤ b + B) : (F.card : ℝ) ≤ 4 * (A + 1) * (B + 1) := by
  set f : R2d → ℕ × ℕ := fun p => (⌊2 * (p 0 - a)⌋₊, ⌊2 * (p 1 - b)⌋₊) with hf
  have hinj : Set.InjOn f (F : Set R2d) := by
    intro p hp q hq hpq
    obtain ⟨p1, -, p3, -⟩ := h p hp
    obtain ⟨q1, -, q3, -⟩ := h q hq
    have e1 : ⌊2 * (p 0 - a)⌋₊ = ⌊2 * (q 0 - a)⌋₊ := congrArg Prod.fst hpq
    have e2 : ⌊2 * (p 1 - b)⌋₊ = ⌊2 * (q 1 - b)⌋₊ := congrArg Prod.snd hpq
    refine hF.eq_of_dist_lt hp hq ?_
    have a1 := Nat.floor_le (show 0 ≤ 2 * (p 0 - a) by linarith)
    have a2 := Nat.lt_floor_add_one (2 * (p 0 - a))
    have a3 := Nat.floor_le (show 0 ≤ 2 * (q 0 - a) by linarith)
    have a4 := Nat.lt_floor_add_one (2 * (q 0 - a))
    have b1 := Nat.floor_le (show 0 ≤ 2 * (p 1 - b) by linarith)
    have b2 := Nat.lt_floor_add_one (2 * (p 1 - b))
    have b3 := Nat.floor_le (show 0 ≤ 2 * (q 1 - b) by linarith)
    have b4 := Nat.lt_floor_add_one (2 * (q 1 - b))
    rw [← e1] at a3 a4
    rw [← e2] at b3 b4
    have h1 : dist p q ^ 2 < 1 ^ 2 := by
      rw [dist_sq_eq]
      have c1 : (p 0 - q 0) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have c2 : (p 1 - q 1) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
  have hmap : ∀ p ∈ F, f p ∈ Finset.range (⌊2 * A⌋₊ + 1) ×ˢ Finset.range (⌊2 * B⌋₊ + 1) := by
    intro p hp
    obtain ⟨p1, p2, p3, p4⟩ := h p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)), Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))⟩
  have h1 := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ ((⌊2 * A⌋₊ : ℝ) + 1) * ((⌊2 * B⌋₊ : ℝ) + 1) := by exact_mod_cast h1
  have h3 := Nat.floor_le (show 0 ≤ 2 * A by linarith)
  have h4 := Nat.floor_le (show 0 ≤ 2 * B by linarith)
  have h5 : ((⌊2 * A⌋₊ : ℝ) + 1) * ((⌊2 * B⌋₊ : ℝ) + 1) ≤ (2 * A + 1) * (2 * B + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  nlinarith [mul_nonneg hA hB]
def rampSum (X : Set R2d) (T K s N : ℝ) : ℝ := ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1)
theorem stretchCost_eq (X : Set R2d) (T K s N : ℝ) : stretchCost X T K s N = N * (√3 / 4 + T + K / 2) - √3 / 2 * rampSum X T K s N := rfl
def pts (X : Set R2d) (s N D : ℝ) : Finset R2d := by
  classical exact if h : (strip X s N D).Finite then h.toFinset else ∅
theorem mem_pts {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {s N D : ℝ} {p : R2d} :
    p ∈ pts X s N D ↔ p ∈ X ∧ s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 := by
  rw [pts, dif_pos (strip_finite hs hy s N D), Set.Finite.mem_toFinset]
  rfl
theorem rampSum_eq {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s N : ℝ) :
    rampSum X T K s N = ∑ p ∈ pts X s N (T + K), ramp T K (-p 1) := by
  rw [rampSum, finsum_mem_eq_finite_toFinset_sum _ (strip_finite hs hy s N (T + K)), pts, dif_pos (strip_finite hs hy s N (T + K))]
theorem card_pts_le {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {s N D : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) :
    ((pts X s N D).card : ℝ) ≤ 4 * (N + 1) * (D + 1) := by
  refine card_le (a := s) (b := -D) (hs.mono fun p hp => ((mem_pts hs hy).1 hp).1) hN hD fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := (mem_pts hs hy).1 hp
  exact ⟨h2, h3.le, h4, by linarith [hy p h1]⟩
theorem rampSum_nonneg {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s N : ℝ) : 0 ≤ rampSum X T K s N := by
  rw [rampSum_eq hs hy]
  exact Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _
theorem sum_ramp_le_card (F : Finset R2d) (T K : ℝ) : ∑ p ∈ F, ramp T K (-p 1) ≤ F.card :=
  (Finset.sum_le_card_nsmul F _ 1 fun p _ => ramp_le_one _ _ _).trans (by simp)
theorem rampSum_le {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K s N : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ T + K) :
    rampSum X T K s N ≤ 4 * (N + 1) * (T + K + 1) := by
  rw [rampSum_eq hs hy]
  exact (sum_ramp_le_card _ _ _).trans (card_pts_le hs hy hN hD)
theorem sqrt3_le : √3 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num
theorem le_stretchCost {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K s N : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (hK : 0 ≤ K) :
    -(4 * (N + 1) * (T + K + 1)) ≤ stretchCost X T K s N := by
  rw [stretchCost_eq]
  have h1 := rampSum_le (s := s) hs hy hN (add_nonneg hT hK)
  have h2 := rampSum_nonneg hs hy T K s N
  have h3 := sqrt3_le
  have h4 : 0 ≤ N * (√3 / 4 + T + K / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h2]
theorem stretchCost_anti {X Y : Set R2d} (hs : Sep Y) (hy : ∀ p ∈ Y, p 1 ≤ 0) (hXY : X ⊆ Y) (T K s N : ℝ) :
    stretchCost Y T K s N ≤ stretchCost X T K s N := by
  rw [stretchCost_eq, stretchCost_eq, rampSum_eq hs hy, rampSum_eq (hs.mono hXY) fun p hp => hy p (hXY hp)]
  have h1 : ∑ p ∈ pts X s N (T + K), ramp T K (-p 1) ≤ ∑ p ∈ pts Y s N (T + K), ramp T K (-p 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ramp_nonneg _ _ _
    obtain ⟨h1, h2⟩ := (mem_pts (hs.mono hXY) fun p hp => hy p (hXY hp)).1 hp
    exact (mem_pts hs hy).2 ⟨hXY h1, h2⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √3 / 2 by positivity)
  linarith
theorem ramp_ge_sub {T K d d' u : ℝ} (hK : 0 < K) (hu : 0 ≤ u) (h : d' ≤ d + u) : ramp T K d - u / K ≤ ramp T K d' := by
  have h0 : 0 ≤ u / K := by positivity
  have h1 : (T + K - d) / K - u / K ≤ (T + K - d') / K := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  unfold ramp
  rcases le_total (min 1 ((T + K - d) / K)) 0 with h2 | h2
  · rw [max_eq_left h2]
    linarith [le_max_left 0 (min 1 ((T + K - d') / K))]
  · rw [max_eq_right h2]
    refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · linarith [min_le_left 1 ((T + K - d) / K)]
    · linarith [min_le_right 1 ((T + K - d) / K)]
end Rep
end
end E99Hoop
end
