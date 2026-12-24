import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.LoopErasedWalk

/-!
# Section 8 Lemma 8.1 Step Primitives: Posa Rotations, Traces, and Exposure Bounds

Helper module for `Conjectures.Erdos.P585.Lemma81`:
1. Numerical parameter bounds and graph-ball cardinality bounds.
2. Instance-independent degree (`degCl`), linear-forest predicate (`LinFor`),
   unified Posa rotation and join steps, and exact label-count invariants.
3. The `k`-step rotation Markov kernel (`StepState`, `runK`, `probK`) and its
   splitting identity across `k₁ + k₂` steps.
4. High-girth nonbacktracking trace uniqueness (`traceK`, `probK_completedAt_le`)
   and the final-`s`-step exposure rejection bound (`probK_reject_le_of_forb_bound`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical
open Finset SimpleGraph

/-! ## Section 1: Numerical Inequalities and Graph-Ball Cardinality Bounds -/

section NumericalAndBalls

lemma l81_gamma_bounds {d : ℕ} (hd : 2 ^ 40 ≤ d) :
    0 ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) ∧ (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℕ) ≤ d := le_trans (by norm_num) hd
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have h240_pos : (0 : ℝ) < (2 : ℝ) ^ (40 : ℝ) := by positivity
  have h240_le : (2 : ℝ) ^ (40 : ℝ) ≤ (d : ℝ) := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hd
  refine ⟨Real.rpow_nonneg hd_pos.le _, ?_⟩
  calc
    (d : ℝ) ^ (-(1 / 40 : ℝ))
        ≤ ((2 : ℝ) ^ (40 : ℝ)) ^ (-(1 / 40 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos h240_pos h240_le (by norm_num)
    _ = (2 : ℝ) ^ ((40 : ℝ) * (-(1 / 40 : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    _ = 1 / 2 := by norm_num

lemma l81_host_degree_le_two_mul_d {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {d : ℕ} (hd : 2 ^ 40 ≤ d)
    (hbip : BipartiteParts H L R)
    (hB : ConditionB H L R (d : ℝ) ((d : ℝ) ^ (-(1 / 40 : ℝ)))) (x : V) :
    H.degree x ≤ 2 * d := by
  have ⟨hγ0, hγhalf⟩ := l81_gamma_bounds hd
  have hγ1 : (d : ℝ) ^ (-(1 / 40 : ℝ)) < 1 := by linarith
  have hdeg := (hB.degree_bounds hbip hγ0 hγ1 x).2
  have hden : (1 / 2 : ℝ) ≤ 1 - (d : ℝ) ^ (-(1 / 40 : ℝ)) := by linarith
  have hbound : (H.degree x : ℝ) ≤ 2 * (d : ℝ) := by
    calc
      (H.degree x : ℝ) ≤ (d : ℝ) / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) := hdeg
      _ ≤ (d : ℝ) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) hden
      _ = 2 * (d : ℝ) := by ring
  exact_mod_cast hbound

lemma l81_mem_ballFinset_iff {V : Type} [Fintype V]
    (H : SimpleGraph V) (x y : V) (r : ℕ) :
    y ∈ Spec.ballFinset H x r ↔ H.Reachable x y ∧ H.dist x y ≤ r := by
  unfold Spec.ballFinset
  simp

lemma l81_mem_ballFinset_comm {V : Type} [Fintype V]
    (H : SimpleGraph V) (x y : V) (r : ℕ) :
    y ∈ Spec.ballFinset H x r ↔ x ∈ Spec.ballFinset H y r := by
  simp only [l81_mem_ballFinset_iff]
  constructor
  · rintro ⟨hr, hd⟩
    exact ⟨hr.symm, by rwa [SimpleGraph.dist_comm]⟩
  · rintro ⟨hr, hd⟩
    exact ⟨hr.symm, by rwa [SimpleGraph.dist_comm]⟩

lemma l81_ballFinset_card_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ x : V, H.degree x ≤ 2 * d) (y : V) :
    ∀ r : ℕ, (Spec.ballFinset H y r).card ≤ (3 * d) ^ r
  | 0 => by
    have hsub : Spec.ballFinset H y 0 ⊆ {y} := by
      intro z hz
      rw [l81_mem_ballFinset_iff] at hz
      rw [Finset.mem_singleton]
      have h0 : H.dist y z = 0 := Nat.eq_zero_of_le_zero hz.2
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
      · rfl
      · exact False.elim (hnr hz.1)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | r + 1 => by
    have ih := l81_ballFinset_card_le H hd hdeg y r
    have hsub : Spec.ballFinset H y (r + 1) ⊆
        Spec.ballFinset H y r ∪ (Spec.ballFinset H y r).biUnion (fun w => H.neighborFinset w) := by
      intro z hz
      rw [l81_mem_ballFinset_iff] at hz
      by_cases hle : H.dist y z ≤ r
      · exact Finset.mem_union_left _ ((l81_mem_ballFinset_iff H y z r).mpr ⟨hz.1, hle⟩)
      · have hdist : H.dist y z = r + 1 := by omega
        obtain ⟨p, _, hplen⟩ := hz.1.exists_path_of_dist
        have hrev_len : p.reverse.length = r + 1 := by
          rw [SimpleGraph.Walk.length_reverse, hplen, hdist]
        cases hrev : p.reverse with
        | nil =>
          rw [hrev, SimpleGraph.Walk.length_nil] at hrev_len
          omega
        | @cons _ w _ hzw q =>
          rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
          have hq_len : q.length = r := by omega
          have hwy : H.Reachable y w := q.reverse.reachable
          have hdist_yw : H.dist y w ≤ r := by
            calc
              H.dist y w ≤ q.reverse.length := SimpleGraph.dist_le q.reverse
              _ = r := by rw [SimpleGraph.Walk.length_reverse, hq_len]
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
          · exact (l81_mem_ballFinset_iff H y w r).mpr ⟨hwy, hdist_yw⟩
          · exact (SimpleGraph.mem_neighborFinset H w z).mpr hzw.symm
    have hbiu : ((Spec.ballFinset H y r).biUnion (fun w => H.neighborFinset w)).card ≤
        (Spec.ballFinset H y r).card * (2 * d) := by
      calc
        ((Spec.ballFinset H y r).biUnion (fun w => H.neighborFinset w)).card
            ≤ ∑ w ∈ Spec.ballFinset H y r, (H.neighborFinset w).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ Spec.ballFinset H y r, (2 * d) := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [H.card_neighborFinset_eq_degree]
              exact hdeg w
        _ = (Spec.ballFinset H y r).card * (2 * d) := by simp
    calc
      (Spec.ballFinset H y (r + 1)).card
          ≤ (Spec.ballFinset H y r ∪ (Spec.ballFinset H y r).biUnion (fun w => H.neighborFinset w)).card :=
            Finset.card_le_card hsub
      _ ≤ (Spec.ballFinset H y r).card + ((Spec.ballFinset H y r).biUnion (fun w => H.neighborFinset w)).card :=
            Finset.card_union_le _ _
      _ ≤ (Spec.ballFinset H y r).card + (Spec.ballFinset H y r).card * (2 * d) :=
            Nat.add_le_add_left hbiu _
      _ = (Spec.ballFinset H y r).card * (2 * d + 1) := by ring
      _ ≤ (3 * d) ^ r * (3 * d) := Nat.mul_le_mul ih (by omega)
      _ = (3 * d) ^ (r + 1) := by rw [pow_succ]

lemma l81_five_pow_ten_le {d : ℕ} (hd : 2 ^ 40 ≤ d) :
    (5 : ℝ) ^ 10 ≤ (d : ℝ) := by
  have hnat : 5 ^ 10 ≤ d := le_trans (by norm_num) hd
  exact_mod_cast hnat

lemma l81_three_pow_ten_le {d : ℕ} (hd : 2 ^ 40 ≤ d) :
    (3 : ℝ) ^ 10 ≤ (d : ℝ) := by
  have hnat : 3 ^ 10 ≤ d := le_trans (by norm_num) hd
  exact_mod_cast hnat

lemma l81_five_div_d_pow_ten_le {d : ℕ} (hd : 2 ^ 40 ≤ d) :
    (5 / (d : ℝ)) ^ 10 ≤ 1 / (d : ℝ) ^ 9 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have h5 : (5 : ℝ) ^ 10 ≤ (d : ℝ) := l81_five_pow_ten_le hd
  rw [div_pow, div_le_div_iff₀ (pow_pos hd_pos 10) (pow_pos hd_pos 9)]
  have hpow : (d : ℝ) ^ 10 = (d : ℝ) * (d : ℝ) ^ 9 := by ring
  rw [hpow, one_mul]
  exact mul_le_mul_of_nonneg_right h5 (pow_nonneg hd_pos.le 9)

lemma l81_sec6_u_bounds {d : ℕ} {T : ℝ} (hd : 2 ^ 40 ≤ d) (hT : max (d : ℝ) 100 ≤ T) :
    10000 ≤ Spec.sec6_u d T ∧
    (Spec.sec6_u d T : ℝ) ≤ 10001 * Real.log T ∧
    T ^ 10000 ≤ (Spec.sec6_K d T : ℝ) := by
  have hd_ge_3 : (3 : ℝ) ≤ (d : ℝ) := by
    have : 3 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have hd_le_T : (d : ℝ) ≤ T := le_trans (le_max_left _ _) hT
  have hlog_d_gt_one : 1 < Real.log (d : ℝ) := by
    have hlt : Real.exp 1 < (d : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hd_ge_3
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at this
  have hlog_d_pos : 0 < Real.log (d : ℝ) := by linarith
  have hlog_d_le_T : Real.log (d : ℝ) ≤ Real.log T :=
    Real.log_le_log (by linarith) hd_le_T
  have hlog_T_gt_one : 1 < Real.log T := lt_of_lt_of_le hlog_d_gt_one hlog_d_le_T
  have hratio_ge : (1 : ℝ) ≤ Real.log T / Real.log (d : ℝ) :=
    (one_le_div hlog_d_pos).mpr hlog_d_le_T
  have hratio_le : Real.log T / Real.log (d : ℝ) ≤ Real.log T := by
    rw [div_le_iff₀ hlog_d_pos]
    nlinarith
  have hu_ge_real : (10000 : ℝ) ≤ (Spec.sec6_u d T : ℝ) := by
    unfold Spec.sec6_u
    exact le_trans (by nlinarith) (Nat.le_ceil _)
  have hu_ge : 10000 ≤ Spec.sec6_u d T := by exact_mod_cast hu_ge_real
  have hu_le : (Spec.sec6_u d T : ℝ) ≤ 10001 * Real.log T := by
    unfold Spec.sec6_u
    have hceil : (Nat.ceil ((10000 : ℝ) * (Real.log T / Real.log (d : ℝ))) : ℝ) <
        (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hT_pow : T ^ 10000 ≤ (Spec.sec6_K d T : ℝ) := by
    have hT_pos : 0 < T := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hlog_ineq : (10000 : ℝ) * Real.log T ≤ (Spec.sec6_u d T : ℝ) * Real.log (d : ℝ) := by
      have hceil : (10000 : ℝ) * (Real.log T / Real.log (d : ℝ)) ≤ (Spec.sec6_u d T : ℝ) :=
        Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hceil hlog_d_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hlog_d_pos.ne'] at hmul
      exact hmul
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    have hlhs : Real.exp ((10000 : ℝ) * Real.log T) = T ^ 10000 := by
      rw [mul_comm, ← Real.rpow_def_of_pos hT_pos,
        show (10000 : ℝ) = ((10000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : Real.exp ((Spec.sec6_u d T : ℝ) * Real.log (d : ℝ)) = (Spec.sec6_K d T : ℝ) := by
      unfold Spec.sec6_K
      rw [mul_comm, ← Real.rpow_def_of_pos hd_pos, Real.rpow_natCast]
      push_cast
      rfl
    linarith
  exact ⟨hu_ge, hu_le, hT_pow⟩

lemma l81_four_mul_t2_lt_girth {d : ℕ} {T : ℝ}
    (hd : 2 ^ 40 ≤ d) (hT : max (d : ℝ) 100 ≤ T) :
    4 * Spec.sec6_t2 d T < Nat.ceil ((10 ^ 12 : ℝ) * Real.log T) := by
  have ⟨_, hu_le, _⟩ := l81_sec6_u_bounds hd hT
  have hd_ge_3 : (3 : ℝ) ≤ (d : ℝ) := by
    have : 3 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have hT_gt_e : Real.exp 1 < T :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num))
      (le_trans hd_ge_3 (le_trans (le_max_left _ _) hT))
  have hlogT_pos : 0 < Real.log T := by
    have := Real.log_lt_log (Real.exp_pos 1) hT_gt_e
    rw [Real.log_exp] at this
    linarith
  have hreal : ((4 * Spec.sec6_t2 d T : ℕ) : ℝ) < (Nat.ceil ((10 ^ 12 : ℝ) * Real.log T) : ℝ) := by
    have h1 : ((4 * Spec.sec6_t2 d T : ℕ) : ℝ) = 40000000 * (Spec.sec6_u d T : ℝ) := by
      unfold Spec.sec6_t2 Spec.sec6_t1
      push_cast
      ring
    have h2 : (10 ^ 12 : ℝ) * Real.log T ≤ (Nat.ceil ((10 ^ 12 : ℝ) * Real.log T) : ℝ) :=
      Nat.le_ceil _
    have h3 : 40000000 * (Spec.sec6_u d T : ℝ) ≤ 400040000000 * Real.log T := by
      have hm := mul_le_mul_of_nonneg_left hu_le (by norm_num : (0 : ℝ) ≤ 40000000)
      linarith
    have h4 : (400040000000 : ℝ) * Real.log T < (10 ^ 12 : ℝ) * Real.log T :=
      mul_lt_mul_of_pos_right (by norm_num) hlogT_pos
    linarith
  exact_mod_cast hreal

lemma l81_eq81_arith {d : ℕ} {T : ℝ} (hd : 2 ^ 40 ≤ d) (hT : max (d : ℝ) 100 ≤ T) :
    let u := Spec.sec6_u d T
    (d : ℝ) ^ ((Spec.sec6_t1 d T : ℝ) / 4) * (5 / (d : ℝ)) ^ (Spec.sec6_t1 d T) +
      (d : ℝ) ^ ((Spec.sec6_t2 d T : ℝ) / 4) * (5 / (d : ℝ)) ^ (Spec.sec6_t2 d T) ≤
      1 / (d : ℝ) ^ (50000 * u) := by
  intro u
  have ⟨hu_ge, _, _⟩ := l81_sec6_u_bounds hd hT
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hd_ge_2 : (2 : ℝ) ≤ (d : ℝ) := by
    have : 2 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have h510 : (5 / (d : ℝ)) ^ 10 ≤ 1 / (d : ℝ) ^ 9 := l81_five_div_d_pow_ten_le hd
  have ht1_rpow : (d : ℝ) ^ ((Spec.sec6_t1 d T : ℝ) / 4) = (d : ℝ) ^ (25000 * u) := by
    have hexp : (Spec.sec6_t1 d T : ℝ) / 4 = ((25000 * u : ℕ) : ℝ) := by
      unfold Spec.sec6_t1
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  have ht2_rpow : (d : ℝ) ^ ((Spec.sec6_t2 d T : ℝ) / 4) = (d : ℝ) ^ (2500000 * u) := by
    have hexp : (Spec.sec6_t2 d T : ℝ) / 4 = ((2500000 * u : ℕ) : ℝ) := by
      unfold Spec.sec6_t2 Spec.sec6_t1
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  have hpow1 : (5 / (d : ℝ)) ^ (Spec.sec6_t1 d T) ≤ 1 / (d : ℝ) ^ (90000 * u) := by
    have hsplit : Spec.sec6_t1 d T = 10 * (10000 * u) := by unfold Spec.sec6_t1; ring
    rw [hsplit, pow_mul]
    calc
      ((5 / (d : ℝ)) ^ 10) ^ (10000 * u)
          ≤ (1 / (d : ℝ) ^ 9) ^ (10000 * u) := pow_le_pow_left₀ (by positivity) h510 _
      _ = 1 / (d : ℝ) ^ (90000 * u) := by
          rw [div_pow, one_pow, ← pow_mul]
          congr 2; ring
  have hpow2 : (5 / (d : ℝ)) ^ (Spec.sec6_t2 d T) ≤ 1 / (d : ℝ) ^ (9000000 * u) := by
    have hsplit : Spec.sec6_t2 d T = 10 * (1000000 * u) := by
      unfold Spec.sec6_t2 Spec.sec6_t1; ring
    rw [hsplit, pow_mul]
    calc
      ((5 / (d : ℝ)) ^ 10) ^ (1000000 * u)
          ≤ (1 / (d : ℝ) ^ 9) ^ (1000000 * u) := pow_le_pow_left₀ (by positivity) h510 _
      _ = 1 / (d : ℝ) ^ (9000000 * u) := by
          rw [div_pow, one_pow, ← pow_mul]
          congr 2; ring
  have hterm1 : (d : ℝ) ^ (25000 * u) * (5 / (d : ℝ)) ^ (Spec.sec6_t1 d T) ≤
      1 / (d : ℝ) ^ (65000 * u) := by
    calc
      (d : ℝ) ^ (25000 * u) * (5 / (d : ℝ)) ^ (Spec.sec6_t1 d T)
          ≤ (d : ℝ) ^ (25000 * u) * (1 / (d : ℝ) ^ (90000 * u)) :=
            mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hd_pos.le _)
      _ = 1 / (d : ℝ) ^ (65000 * u) := by
          have hadd : 90000 * u = 25000 * u + 65000 * u := by ring
          rw [hadd, pow_add]
          field_simp [ne_of_gt (pow_pos hd_pos _)]
  have hterm2 : (d : ℝ) ^ (2500000 * u) * (5 / (d : ℝ)) ^ (Spec.sec6_t2 d T) ≤
      1 / (d : ℝ) ^ (65000 * u) := by
    calc
      (d : ℝ) ^ (2500000 * u) * (5 / (d : ℝ)) ^ (Spec.sec6_t2 d T)
          ≤ (d : ℝ) ^ (2500000 * u) * (1 / (d : ℝ) ^ (9000000 * u)) :=
            mul_le_mul_of_nonneg_left hpow2 (pow_nonneg hd_pos.le _)
      _ = 1 / (d : ℝ) ^ (6500000 * u) := by
          have hadd : 9000000 * u = 2500000 * u + 6500000 * u := by ring
          rw [hadd, pow_add]
          field_simp [ne_of_gt (pow_pos hd_pos _)]
      _ ≤ 1 / (d : ℝ) ^ (65000 * u) := by
          refine div_le_div_of_nonneg_left (by norm_num) (pow_pos hd_pos _) ?_
          exact pow_le_pow_right₀ (by linarith) (by omega)
  have htwo_le : (2 : ℝ) ≤ (d : ℝ) ^ (15000 * u) := by
    have h1 : (2 : ℝ) ^ 1 ≤ (d : ℝ) ^ (15000 * u) := by
      calc
        (2 : ℝ) ^ 1 ≤ (d : ℝ) ^ 1 := by linarith
        _ ≤ (d : ℝ) ^ (15000 * u) := pow_le_pow_right₀ (by linarith) (by omega)
    simpa using h1
  rw [ht1_rpow, ht2_rpow]
  calc
    (d : ℝ) ^ (25000 * u) * (5 / (d : ℝ)) ^ (Spec.sec6_t1 d T) +
        (d : ℝ) ^ (2500000 * u) * (5 / (d : ℝ)) ^ (Spec.sec6_t2 d T)
        ≤ 1 / (d : ℝ) ^ (65000 * u) + 1 / (d : ℝ) ^ (65000 * u) := by linarith
    _ = 2 / (d : ℝ) ^ (65000 * u) := by ring
    _ ≤ 1 / (d : ℝ) ^ (50000 * u) := by
        rw [div_le_div_iff₀ (pow_pos hd_pos _) (pow_pos hd_pos _)]
        have hadd : 65000 * u = 50000 * u + 15000 * u := by ring
        rw [hadd, pow_add, one_mul, mul_comm ((d : ℝ) ^ (50000 * u)) ((d : ℝ) ^ (15000 * u))]
        exact mul_le_mul_of_nonneg_right htwo_le (pow_nonneg hd_pos.le _)

lemma l81_alpha_K2000_le_inv_Tsq {d : ℕ} {T : ℝ}
    (hd : 2 ^ 40 ≤ d) (hT : max (d : ℝ) 100 ≤ T) :
    let u := Spec.sec6_u d T
    (5 / (d : ℝ)) ^ (10000 * u) * (((Spec.sec6_K d T) ^ 2000 : ℕ) : ℝ) ≤ 1 / T ^ 2 := by
  intro u
  have ⟨hu_ge, _, hT_pow⟩ := l81_sec6_u_bounds hd hT
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hd_ge_1 : (1 : ℝ) ≤ (d : ℝ) := by
    have : 1 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have hT_ge_1 : (1 : ℝ) ≤ T := le_trans (by norm_num) (le_trans (le_max_right _ _) hT)
  have h510 : (5 / (d : ℝ)) ^ 10 ≤ 1 / (d : ℝ) ^ 9 := l81_five_div_d_pow_ten_le hd
  have halpha : (5 / (d : ℝ)) ^ (10000 * u) ≤ 1 / (d : ℝ) ^ (9000 * u) := by
    have hsplit : 10000 * u = 10 * (1000 * u) := by ring
    rw [hsplit, pow_mul]
    calc
      ((5 / (d : ℝ)) ^ 10) ^ (1000 * u)
          ≤ (1 / (d : ℝ) ^ 9) ^ (1000 * u) := pow_le_pow_left₀ (by positivity) h510 _
      _ = 1 / (d : ℝ) ^ (9000 * u) := by
          rw [div_pow, one_pow, ← pow_mul]
          congr 2; ring
  have hK : (((Spec.sec6_K d T) ^ 2000 : ℕ) : ℝ) = (d : ℝ) ^ (2000 * u) := by
    unfold Spec.sec6_K
    push_cast
    rw [← pow_mul]
    congr 1; ring
  have hT2_le : T ^ 2 ≤ (d : ℝ) ^ (7000 * u) := by
    calc
      T ^ 2 ≤ T ^ 10000 := pow_le_pow_right₀ hT_ge_1 (by norm_num)
      _ ≤ (Spec.sec6_K d T : ℝ) := hT_pow
      _ = (d : ℝ) ^ u := by unfold Spec.sec6_K; push_cast; rfl
      _ ≤ (d : ℝ) ^ (7000 * u) := pow_le_pow_right₀ hd_ge_1 (by omega)
  rw [hK]
  calc
    (5 / (d : ℝ)) ^ (10000 * u) * (d : ℝ) ^ (2000 * u)
        ≤ (1 / (d : ℝ) ^ (9000 * u)) * (d : ℝ) ^ (2000 * u) :=
          mul_le_mul_of_nonneg_right halpha (pow_nonneg hd_pos.le _)
    _ = 1 / (d : ℝ) ^ (7000 * u) := by
        have hadd : 9000 * u = 2000 * u + 7000 * u := by ring
        rw [hadd, pow_add]
        field_simp [ne_of_gt (pow_pos hd_pos _)]
    _ ≤ 1 / T ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT2_le

lemma l81_budget_arith {d : ℕ} {T : ℝ}
    (hd : 2 ^ 40 ≤ d) (hT : max (d : ℝ) 100 ≤ T) :
    let u := Spec.sec6_u d T
    3 * ((5 / (d : ℝ)) ^ (10000 * u) * (((3 * d) ^ (2 * (10000 * u)) : ℕ) : ℝ) *
      (((Spec.sec6_K d T) ^ 2000 : ℕ) : ℝ) * (1 / (d : ℝ) ^ (50000 * u))) + 1 / 4 ≤ 1 / 3 := by
  intro u
  have ⟨hu_ge, _, _⟩ := l81_sec6_u_bounds hd hT
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hd_ge_36 : (36 : ℝ) ≤ (d : ℝ) := by
    have : 36 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have h510 : (5 / (d : ℝ)) ^ 10 ≤ 1 / (d : ℝ) ^ 9 := l81_five_div_d_pow_ten_le hd
  have h310 : (3 : ℝ) ^ 10 ≤ (d : ℝ) := l81_three_pow_ten_le hd
  have halpha : (5 / (d : ℝ)) ^ (10000 * u) ≤ 1 / (d : ℝ) ^ (9000 * u) := by
    have hsplit : 10000 * u = 10 * (1000 * u) := by ring
    rw [hsplit, pow_mul]
    calc
      ((5 / (d : ℝ)) ^ 10) ^ (1000 * u)
          ≤ (1 / (d : ℝ) ^ 9) ^ (1000 * u) := pow_le_pow_left₀ (by positivity) h510 _
      _ = 1 / (d : ℝ) ^ (9000 * u) := by
          rw [div_pow, one_pow, ← pow_mul]
          congr 2; ring
  have hball : (((3 * d) ^ (2 * (10000 * u)) : ℕ) : ℝ) ≤ (d : ℝ) ^ (22000 * u) := by
    push_cast
    rw [mul_pow]
    have h3 : (3 : ℝ) ^ (2 * (10000 * u)) ≤ (d : ℝ) ^ (2000 * u) := by
      have hsplit : 2 * (10000 * u) = 10 * (2000 * u) := by ring
      rw [hsplit, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h310 _
    have hadd : 2000 * u + 2 * (10000 * u) = 22000 * u := by ring
    calc
      (3 : ℝ) ^ (2 * (10000 * u)) * (d : ℝ) ^ (2 * (10000 * u))
          ≤ (d : ℝ) ^ (2000 * u) * (d : ℝ) ^ (2 * (10000 * u)) :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg hd_pos.le _)
      _ = (d : ℝ) ^ (22000 * u) := by rw [← pow_add, hadd]
  have hK : (((Spec.sec6_K d T) ^ 2000 : ℕ) : ℝ) = (d : ℝ) ^ (2000 * u) := by
    unfold Spec.sec6_K
    push_cast
    rw [← pow_mul]
    congr 1; ring
  have hprod :
      (5 / (d : ℝ)) ^ (10000 * u) * (((3 * d) ^ (2 * (10000 * u)) : ℕ) : ℝ) *
        (((Spec.sec6_K d T) ^ 2000 : ℕ) : ℝ) * (1 / (d : ℝ) ^ (50000 * u)) ≤
      1 / (d : ℝ) ^ (35000 * u) := by
    rw [hK]
    calc
      (5 / (d : ℝ)) ^ (10000 * u) * (((3 * d) ^ (2 * (10000 * u)) : ℕ) : ℝ) *
          (d : ℝ) ^ (2000 * u) * (1 / (d : ℝ) ^ (50000 * u))
          ≤ (1 / (d : ℝ) ^ (9000 * u)) * (d : ℝ) ^ (22000 * u) *
              (d : ℝ) ^ (2000 * u) * (1 / (d : ℝ) ^ (50000 * u)) := by
            gcongr
      _ = 1 / (d : ℝ) ^ (35000 * u) := by
          have h1 : 9000 * u + 50000 * u = (22000 * u + 2000 * u) + 35000 * u := by ring
          have hpow : (d : ℝ) ^ (9000 * u) * (d : ℝ) ^ (50000 * u) =
              ((d : ℝ) ^ (22000 * u) * (d : ℝ) ^ (2000 * u)) * (d : ℝ) ^ (35000 * u) := by
            rw [← pow_add, ← pow_add, ← pow_add, h1]
          field_simp [ne_of_gt (pow_pos hd_pos _)]
          linarith
  have hd35 : (36 : ℝ) ≤ (d : ℝ) ^ (35000 * u) := by
    calc
      (36 : ℝ) = 36 ^ 1 := by ring
      _ ≤ (d : ℝ) ^ 1 := by simpa using hd_ge_36
      _ ≤ (d : ℝ) ^ (35000 * u) := pow_le_pow_right₀ (by linarith) (by omega)
  have hinv : 1 / (d : ℝ) ^ (35000 * u) ≤ 1 / 36 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd35
  linarith

lemma l81_union_bound_arith {T : ℝ} (hT : 100 ≤ T) :
    Real.exp T * Real.exp (-(1 / 4 : ℝ) / (1 / T ^ 2)) < 1 := by
  have hT_ne : T ≠ 0 := by linarith
  have hneg : T + -(1 / 4 : ℝ) / (1 / T ^ 2) < 0 := by
    have heq : -(1 / 4 : ℝ) / (1 / T ^ 2) = -(T ^ 2 / 4) := by
      field_simp [hT_ne]
    rw [heq]
    nlinarith
  rw [← Real.exp_add]
  calc
    Real.exp (T + -(1 / 4 : ℝ) / (1 / T ^ 2)) < Real.exp 0 := Real.exp_lt_exp.mpr hneg
    _ = 1 := Real.exp_zero

end NumericalAndBalls

/-! ## Section 2: Instance-Independent Degree, Posa Rotation, Join, and Label Counts -/

section RotationStep

/-- Instance-independent classical degree of a vertex `w` in `F`. -/
noncomputable def degCl {W : Type} [Fintype W] (F : SimpleGraph W) (w : W) : ℕ :=
  (Finset.univ.filter (fun u : W => F.Adj w u)).card

/-- Instance-independent classical linear-forest predicate. -/
def LinFor {W : Type} [Fintype W] (F : SimpleGraph W) : Prop :=
  F.IsAcyclic ∧ ∀ w : W, degCl F w ≤ 2

lemma degCl_eq_degree {W : Type} [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj] (w : W) :
    degCl F w = F.degree w := by
  rw [← F.card_neighborFinset_eq_degree]
  unfold degCl
  congr 1
  ext u
  simp

lemma linFor_iff_spec {W : Type} [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj] :
    LinFor F ↔ Spec.IsLinearForest F := by
  unfold LinFor Spec.IsLinearForest
  constructor
  · rintro ⟨ha, hd⟩
    exact ⟨ha, fun w => by rw [← degCl_eq_degree F w]; exact hd w⟩
  · rintro ⟨ha, hd⟩
    exact ⟨ha, fun w => by rw [degCl_eq_degree F w]; exact hd w⟩

lemma linFor_iff_loop {W : Type} [Fintype W] (F : SimpleGraph W) [DecidableRel F.Adj] :
    LinFor F ↔ IsLinearForest F := by
  unfold LinFor IsLinearForest
  constructor
  · rintro ⟨ha, hd⟩
    exact ⟨ha, fun w => by rw [← degCl_eq_degree F w]; exact hd w⟩
  · rintro ⟨ha, hd⟩
    exact ⟨ha, fun w => by rw [degCl_eq_degree F w]; exact hd w⟩

/-- Valid pivot choices from current end `w` in `G` given current forest `F` and optional
preceding pivot `prev`: neighbors of `w` in `G` excluding `F`-neighbors of `w` and `prev`. -/
noncomputable def validChoices {W : Type} [Fintype W] [DecidableEq W]
    (G F : SimpleGraph W) (w : W) (prev : Option W) : Finset W :=
  Finset.univ.filter (fun v => G.Adj w v ∧ ¬ F.Adj w v ∧ prev ≠ some v)

lemma mem_validChoices {W : Type} [Fintype W] [DecidableEq W]
    (G F : SimpleGraph W) (w : W) (prev : Option W) (v : W) :
    v ∈ validChoices G F w prev ↔ G.Adj w v ∧ ¬ F.Adj w v ∧ prev ≠ some v := by
  simp [validChoices]

lemma validChoices_card_ge {W : Type} [Fintype W] [DecidableEq W]
    (G F : SimpleGraph W) {d : ℕ} (hd : 2 ^ 40 ≤ d)
    (w : W) (prev : Option W)
    (hG : (d : ℝ) / 2 ≤ (degCl G w : ℝ)) (hF : degCl F w ≤ 1) :
    (d : ℝ) / 5 ≤ ((validChoices G F w prev).card : ℝ) := by
  let NG : Finset W := Finset.univ.filter (fun v => G.Adj w v)
  let NF : Finset W := Finset.univ.filter (fun v => F.Adj w v)
  have hsub : NG ⊆ validChoices G F w prev ∪ NF ∪ prev.toFinset := by
    intro v hv
    have hGwv : G.Adj w v := (Finset.mem_filter.mp hv).2
    by_cases hFv : F.Adj w v
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hFv⟩))
    · by_cases hpv : prev = some v
      · refine Finset.mem_union_right _ ?_
        rw [hpv]
        simp
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact (mem_validChoices G F w prev v).mpr ⟨hGwv, hFv, hpv⟩
  have hprev_card : prev.toFinset.card ≤ 1 := by
    cases prev <;> simp
  have hnat : degCl G w ≤ (validChoices G F w prev).card + 2 := by
    change NG.card ≤ (validChoices G F w prev).card + 2
    have hNF : NF.card = degCl F w := rfl
    calc
      NG.card
          ≤ (validChoices G F w prev ∪ NF ∪ prev.toFinset).card := Finset.card_le_card hsub
      _ ≤ (validChoices G F w prev ∪ NF).card + prev.toFinset.card := Finset.card_union_le _ _
      _ ≤ (validChoices G F w prev).card + NF.card + prev.toFinset.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (validChoices G F w prev).card + 2 := by omega
  have hreal : (degCl G w : ℝ) ≤ ((validChoices G F w prev).card : ℝ) + 2 := by
    exact_mod_cast hnat
  have hd_ge : (7 : ℝ) ≤ (d : ℝ) := by
    have : 7 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  linarith

/-- Deterministic choice of deleted neighbor `w'` of pivot `v`: towards `w` if `v` lies on the
same component of `F` as `w`, and an arbitrary `F`-neighbor of `v` otherwise. -/
noncomputable def rotTarget {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (w v : W) : W :=
  if hr : F.Reachable w v then
    let p : F.Walk w v := Classical.choose hr.exists_isPath
    p.reverse.getVert 1
  else if hd : ∃ u : W, F.Adj v u then
    Classical.choose hd
  else v

/-- Forest after one rotation step from end `w` through non-isolated pivot `v`. -/
noncomputable def rotForest {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (w v : W) : SimpleGraph W :=
  (F.deleteEdges {s(v, rotTarget F w v)}) ⊔ SimpleGraph.edge w v

/-- Forest after one join step from end `w` to isolated pivot `v`. -/
noncomputable def joinForest {W : Type} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (w v : W) : SimpleGraph W :=
  F ⊔ SimpleGraph.edge w v

lemma rotTarget_spec {W : Type} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} {w v : W}
    (hF : LinFor F) (hv_ne : v ≠ w) (hnadj : ¬ F.Adj w v) (hv_pos : degCl F v ≠ 0) :
    let w' := rotTarget F w v
    F.Adj v w' ∧ w' ≠ w ∧ w' ≠ v ∧ ¬ (F.deleteEdges {s(v, w')}).Reachable w v := by
  intro w'
  by_cases hr : F.Reachable w v
  · let p : F.Walk w v := Classical.choose hr.exists_isPath
    have hp : p.IsPath := Classical.choose_spec hr.exists_isPath
    have hw'_eq : w' = p.reverse.getVert 1 := by simp [w', rotTarget, hr, p]
    have hp_rev : p.reverse.IsPath := hp.reverse
    cases hrev : p.reverse with
    | nil => exact False.elim (hv_ne rfl)
    | @cons _ u _ hvu q =>
      have hw'_u : w' = u := by
        rw [hw'_eq, hrev]
        simp
      have hvw' : F.Adj v u := hvu
      have hw'_ne_v : u ≠ v := hvw'.ne.symm
      have hw'_ne_w : u ≠ w := by
        intro heq
        rw [heq] at hvw'
        exact hnadj hvw'.symm
      have hv_not_q : v ∉ q.support := by
        rw [hrev, SimpleGraph.Walk.cons_isPath_iff] at hp_rev
        exact hp_rev.2
      have hq_edges : ∀ e ∈ q.edges, e ∈ (F.deleteEdges {s(v, u)}).edgeSet := by
        intro e he
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨q.edges_subset_edgeSet he, ?_⟩
        rw [Set.mem_singleton_iff]
        intro hEq
        rw [hEq] at he
        exact hv_not_q (SimpleGraph.Walk.fst_mem_support_of_mem_edges q he)
      have hreach_w'w : (F.deleteEdges {s(v, u)}).Reachable u w :=
        (q.transfer (F.deleteEdges {s(v, u)}) hq_edges).reachable
      have hbridge : F.IsBridge s(v, u) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hF.1 hvw'
      have hnot_vw' : ¬ (F.deleteEdges {s(v, u)}).Reachable v u :=
        SimpleGraph.isBridge_iff.mp hbridge
      have hnot_wv : ¬ (F.deleteEdges {s(v, u)}).Reachable w v := by
        intro hwv
        exact hnot_vw' (hreach_w'w.trans hwv).symm
      rw [hw'_u]
      exact ⟨hvw', hw'_ne_w, hw'_ne_v, hnot_wv⟩
  · have hex : ∃ u : W, F.Adj v u := by
      have hpos : 0 < (Finset.univ.filter (fun u : W => F.Adj v u)).card := by
        change 0 < degCl F v
        omega
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    have hvw' : F.Adj v w' := by
      have hw'_eq : w' = Classical.choose hex := by simp [w', rotTarget, hr, hex]
      rw [hw'_eq]
      exact Classical.choose_spec hex
    have hw'_ne_v : w' ≠ v := hvw'.ne.symm
    have hw'_ne_w : w' ≠ w := by
      intro heq
      rw [heq] at hvw'
      exact hnadj hvw'.symm
    have hnot_wv : ¬ (F.deleteEdges {s(v, w')}).Reachable w v := fun h =>
      hr (h.mono (F.deleteEdges_le _))
    exact ⟨hvw', hw'_ne_w, hw'_ne_v, hnot_wv⟩

lemma rotForest_spec {W : Type} [Fintype W] [DecidableEq W]
    {G F : SimpleGraph W} {w v : W} {prev : Option W}
    (hF : LinFor F) (hFG : F ≤ G) (hw : degCl F w ≤ 1)
    (hv_mem : v ∈ validChoices G F w prev) (hv_pos : degCl F v ≠ 0) :
    let w' := rotTarget F w v
    let F' := rotForest F w v
    F.Adj v w' ∧ w' ≠ w ∧ w' ≠ v ∧ w ≠ v ∧
    F' ≤ G ∧ LinFor F' ∧
    degCl F' w = degCl F w + 1 ∧
    degCl F' v = degCl F v ∧
    degCl F' w' = degCl F w' - 1 ∧
    ∀ z, z ≠ w → z ≠ v → z ≠ w' → degCl F' z = degCl F z := by
  intro w' F'
  rcases (mem_validChoices G F w prev v).mp hv_mem with ⟨hGwv, hnadj_wv, _⟩
  have hw_ne_v : w ≠ v := hGwv.ne
  obtain ⟨hvw', hw'_ne_w, hw'_ne_v, hnot_wv⟩ :=
    rotTarget_spec hF hw_ne_v.symm hnadj_wv hv_pos
  let F_del := F.deleteEdges {s(v, w')}
  have hnadj_del : ¬ F_del.Adj w v := fun h => hnot_wv h.reachable
  have hF_del_acyc : F_del.IsAcyclic := hF.1.anti (F.deleteEdges_le _)
  have hF'_acyc : F'.IsAcyclic := hF_del_acyc.sup_edge_of_not_reachable hnot_wv
  have hF'_le_G : F' ≤ G := by
    intro a b hab
    dsimp only [F', rotForest] at hab
    rw [sup_edge_adj_iff] at hab
    rcases hab with hdel | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hFG (F.deleteEdges_le _ hdel)
    · exact hGwv
    · exact hGwv.symm
  have hdeg_w : degCl F' w = degCl F w + 1 := by
    change degCl (F_del ⊔ SimpleGraph.edge w v) w = degCl F w + 1
    rw [degCl_eq_degree, degree_sup_edge_left F_del hw_ne_v hnadj_del,
      ← degCl_eq_degree, degCl_eq_degree F_del w,
      degree_deleteEdge_other F hw_ne_v hw'_ne_w.symm, ← degCl_eq_degree]
  have hdeg_v : degCl F' v = degCl F v := by
    have h1 : degCl F' v = degCl F_del v + 1 := by
      change degCl (F_del ⊔ SimpleGraph.edge w v) v = degCl F_del v + 1
      rw [degCl_eq_degree, degree_sup_edge_right F_del hw_ne_v hnadj_del, ← degCl_eq_degree]
    have h2 : degCl F_del v = degCl F v - 1 := by
      rw [degCl_eq_degree, degree_deleteEdge_left F hvw', ← degCl_eq_degree]
    omega
  have hdeg_w' : degCl F' w' = degCl F w' - 1 := by
    change degCl (F_del ⊔ SimpleGraph.edge w v) w' = degCl F w' - 1
    rw [degCl_eq_degree, degree_sup_edge_other F_del hw'_ne_w hw'_ne_v,
      ← degCl_eq_degree, degCl_eq_degree F_del w',
      degree_deleteEdge_right F hvw', ← degCl_eq_degree]
  have hdeg_other : ∀ z, z ≠ w → z ≠ v → z ≠ w' → degCl F' z = degCl F z := by
    intro z hzw hzv hzw'
    change degCl (F_del ⊔ SimpleGraph.edge w v) z = degCl F z
    rw [degCl_eq_degree, degree_sup_edge_other F_del hzw hzv,
      ← degCl_eq_degree, degCl_eq_degree F_del z,
      degree_deleteEdge_other F hzv hzw', ← degCl_eq_degree]
  have hF'_lin : LinFor F' := by
    refine ⟨hF'_acyc, fun z => ?_⟩
    by_cases hzw : z = w
    · subst hzw; omega
    · by_cases hzv : z = v
      · subst hzv; rw [hdeg_v]; exact hF.2 z
      · by_cases hzw' : z = w'
        · subst hzw'; have := hF.2 w'; omega
        · rw [hdeg_other z hzw hzv hzw']; exact hF.2 z
  exact ⟨hvw', hw'_ne_w, hw'_ne_v, hw_ne_v, hF'_le_G, hF'_lin, hdeg_w, hdeg_v, hdeg_w', hdeg_other⟩

lemma joinForest_spec {W : Type} [Fintype W] [DecidableEq W]
    {G F : SimpleGraph W} {w v : W} {prev : Option W}
    (hF : LinFor F) (hFG : F ≤ G) (hw : degCl F w ≤ 1)
    (hv_mem : v ∈ validChoices G F w prev) (hv0 : degCl F v = 0) :
    let F' := joinForest F w v
    w ≠ v ∧ F' ≤ G ∧ LinFor F' ∧
    degCl F' w = degCl F w + 1 ∧
    degCl F' v = 1 ∧
    ∀ z, z ≠ w → z ≠ v → degCl F' z = degCl F z := by
  intro F'
  rcases (mem_validChoices G F w prev v).mp hv_mem with ⟨hGwv, hnadj_wv, _⟩
  have hw_ne_v : w ≠ v := hGwv.ne
  have hv0_deg : F.degree v = 0 := by rw [← degCl_eq_degree]; exact hv0
  have hw_deg : F.degree w ≤ 1 := by rw [← degCl_eq_degree]; exact hw
  have hnot_wv : ¬ F.Reachable w v := fun h =>
    not_reachable_of_degree_eq_zero hv0_deg hw_ne_v.symm h.symm
  have hF'_le_G : F' ≤ G := by
    intro a b hab
    dsimp only [F', joinForest] at hab
    rw [sup_edge_adj_iff] at hab
    rcases hab with hF_ab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hFG hF_ab
    · exact hGwv
    · exact hGwv.symm
  have hF'_lin : LinFor F' := by
    change LinFor (F ⊔ SimpleGraph.edge w v)
    rw [linFor_iff_loop]
    exact isLinearForest_sup_edge_of_not_reachable ((linFor_iff_loop F).mp hF) hw_deg (by omega) hnot_wv
  have hdeg_w : degCl F' w = degCl F w + 1 := by
    change degCl (F ⊔ SimpleGraph.edge w v) w = degCl F w + 1
    rw [degCl_eq_degree, degree_sup_edge_left F hw_ne_v hnadj_wv, ← degCl_eq_degree]
  have hdeg_v : degCl F' v = 1 := by
    change degCl (F ⊔ SimpleGraph.edge w v) v = 1
    rw [degCl_eq_degree, degree_sup_edge_right F hw_ne_v hnadj_wv, hv0_deg]
  have hdeg_other : ∀ z, z ≠ w → z ≠ v → degCl F' z = degCl F z := by
    intro z hzw hzv
    change degCl (F ⊔ SimpleGraph.edge w v) z = degCl F z
    rw [degCl_eq_degree, degree_sup_edge_other F hzw hzv, ← degCl_eq_degree]
  exact ⟨hw_ne_v, hF'_le_G, hF'_lin, hdeg_w, hdeg_v, hdeg_other⟩

/-- Number of surviving end labels currently located at vertex `w`. -/
def labelCount {W : Type} [DecidableEq W] {L : ℕ} (pos : Fin L → Option W) (w : W) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => pos j = some w)).card

/-- Label position map after rotating active label `j` to `w'`. -/
def rotPos {W : Type} {L : ℕ}
    (pos : Fin L → Option W) (j : Fin L) (w' : W) : Fin L → Option W :=
  Function.update pos j (some w')

/-- Deterministic choice of one surviving label at isolated vertex `v` to consume in a join. -/
noncomputable def joinPartner {W : Type} {L : ℕ}
    (pos : Fin L → Option W) (v : W) (j_fallback : Fin L) : Fin L :=
  if h : ∃ i : Fin L, pos i = some v then Classical.choose h else j_fallback

/-- Label position map after joining active label `j` to isolated vertex `v`. -/
noncomputable def joinPos {W : Type} {L : ℕ}
    (pos : Fin L → Option W) (j : Fin L) (v : W) : Fin L → Option W :=
  Function.update (Function.update pos j none) (joinPartner pos v j) none

lemma labelCount_update_none {W : Type} [DecidableEq W] {L : ℕ}
    (pos : Fin L → Option W) (j : Fin L) (w : W) (hj : pos j = some w) :
    labelCount (Function.update pos j none) w + 1 = labelCount pos w ∧
    ∀ z, z ≠ w → labelCount (Function.update pos j none) z = labelCount pos z := by
  have hsub_w :
      Finset.univ.filter (fun i : Fin L => Function.update pos j none i = some w) =
      (Finset.univ.filter (fun i : Fin L => pos i = some w)).erase j := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hj_mem : j ∈ Finset.univ.filter (fun i : Fin L => pos i = some w) := by simp [hj]
  refine ⟨?_, ?_⟩
  · unfold labelCount
    rw [hsub_w]
    exact Finset.card_erase_add_one hj_mem
  · intro z hzw
    unfold labelCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hij : i = j
    · subst hij; simp [hj, hzw.symm]
    · simp [hij]

lemma labelCount_rotPos {W : Type} [DecidableEq W] {L : ℕ}
    (pos : Fin L → Option W) (j : Fin L) (w w' : W)
    (hj : pos j = some w) (hne : w ≠ w') :
    labelCount (rotPos pos j w') w + 1 = labelCount pos w ∧
    labelCount (rotPos pos j w') w' = labelCount pos w' + 1 ∧
    ∀ z, z ≠ w → z ≠ w' → labelCount (rotPos pos j w') z = labelCount pos z := by
  have hw_set :
      Finset.univ.filter (fun i : Fin L => rotPos pos j w' i = some w) =
      (Finset.univ.filter (fun i : Fin L => pos i = some w)).erase j := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rotPos]
    by_cases hij : i = j
    · subst hij; simp [hne.symm]
    · simp [hij]
  have hw'_set :
      Finset.univ.filter (fun i : Fin L => rotPos pos j w' i = some w') =
      insert j (Finset.univ.filter (fun i : Fin L => pos i = some w')) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rotPos]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hj_mem_w : j ∈ Finset.univ.filter (fun i : Fin L => pos i = some w) := by simp [hj]
  have hj_nmem_w' : j ∉ Finset.univ.filter (fun i : Fin L => pos i = some w') := by
    simp [hj, hne]
  refine ⟨?_, ?_, ?_⟩
  · unfold labelCount
    rw [hw_set]
    exact Finset.card_erase_add_one hj_mem_w
  · unfold labelCount
    rw [hw'_set, Finset.card_insert_of_notMem hj_nmem_w']
  · intro z hzw hzw'
    unfold labelCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rotPos]
    by_cases hij : i = j
    · subst hij; simp [hj, hzw.symm, hzw'.symm]
    · simp [hij]

lemma labelCount_joinPos {W : Type} [DecidableEq W] {L : ℕ}
    (pos : Fin L → Option W) (j : Fin L) (w v : W)
    (hj : pos j = some w) (hne : w ≠ v) (hv_pos : 0 < labelCount pos v) :
    joinPartner pos v j ≠ j ∧
    pos (joinPartner pos v j) = some v ∧
    labelCount (joinPos pos j v) w + 1 = labelCount pos w ∧
    labelCount (joinPos pos j v) v + 1 = labelCount pos v ∧
    ∀ z, z ≠ w → z ≠ v → labelCount (joinPos pos j v) z = labelCount pos z := by
  have hex : ∃ i : Fin L, pos i = some v := by
    rcases Finset.card_pos.mp hv_pos with ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hjp_eq : joinPartner pos v j = Classical.choose hex := by
    simp [joinPartner, hex]
  have hjp_pos : pos (joinPartner pos v j) = some v := by
    rw [hjp_eq]
    exact Classical.choose_spec hex
  have hjp_ne : joinPartner pos v j ≠ j := by
    intro heq
    rw [heq, hj] at hjp_pos
    exact hne (Option.some.inj hjp_pos)
  let pos₁ := Function.update pos j none
  have h1 := labelCount_update_none pos j w hj
  have hjp_pos1 : pos₁ (joinPartner pos v j) = some v := by
    simp [pos₁, Function.update_of_ne hjp_ne, hjp_pos]
  have h2 := labelCount_update_none pos₁ (joinPartner pos v j) v hjp_pos1
  refine ⟨hjp_ne, hjp_pos, ?_, ?_, ?_⟩
  · change labelCount (Function.update pos₁ (joinPartner pos v j) none) w + 1 = labelCount pos w
    rw [h2.2 w hne, h1.1]
  · change labelCount (Function.update pos₁ (joinPartner pos v j) none) v + 1 = labelCount pos v
    rw [h2.1, h1.2 v hne.symm]
  · intro z hzw hzv
    change labelCount (Function.update pos₁ (joinPartner pos v j) none) z = labelCount pos z
    rw [h2.2 z hzv, h1.2 z hzw]

end RotationStep

/-! ## Section 3: The `k`-Step Rotation Procedure (`StepState`, `runK`, `probK`) -/

section KStepProcess

/-- Internal state during a single trial processing one active end label. -/
inductive StepState (W : Type) (L : ℕ)
  | done (F : SimpleGraph W) (pos : Fin L → Option W)
  | active (F : SimpleGraph W) (pos : Fin L → Option W) (j : Fin L) (w : W) (prev : Option W)

def StepState.forest {W : Type} {L : ℕ} : StepState W L → SimpleGraph W
  | .done F _ => F
  | .active F _ _ _ _ => F

def StepState.pos {W : Type} {L : ℕ} : StepState W L → (Fin L → Option W)
  | .done _ pos => pos
  | .active _ pos _ _ _ => pos

def StepState.completedAt {W : Type} {L : ℕ} : StepState W L → Option W
  | .done _ _ => none
  | .active _ _ _ w _ => some w

/-- One-step transition of `StepState` upon choosing pivot `v : W`. -/
noncomputable def stepNext {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (st : StepState W L) (v : W) : StepState W L :=
  match st with
  | .done F pos => .done F pos
  | .active F pos j w prev =>
      if v ∈ validChoices G F w prev then
        if degCl F v = 0 then
          .done (joinForest F w v) (joinPos pos j v)
        else
          .active (rotForest F w v) (rotPos pos j (rotTarget F w v)) j (rotTarget F w v) (some v)
      else
        .done F pos

/-- One-step transition probability for pivot `v : W` (Dirac at `w_def` once done). -/
noncomputable def stepProb {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) (st : StepState W L) (v : W) : ℝ :=
  match st with
  | .done _ _ => if v = w_def then 1 else 0
  | .active F _ _ w prev =>
      if v ∈ validChoices G F w prev then
        (1 : ℝ) / ((validChoices G F w prev).card : ℝ)
      else 0

/-- State invariant for a trial processing active label `j : Fin L`. -/
def StepStateInv {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (j : Fin L) : StepState W L → Prop
  | .done F pos =>
      F ≤ G ∧ LinFor F ∧ (∀ z : W, degCl F z + labelCount pos z = 2) ∧ pos j = none
  | .active F pos j' w _ =>
      j' = j ∧ F ≤ G ∧ LinFor F ∧ (∀ z : W, degCl F z + labelCount pos z = 2) ∧
        pos j = some w

lemma stepProb_nonneg {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) (st : StepState W L) (v : W) :
    0 ≤ stepProb G w_def st v := by
  cases st with
  | done F pos =>
    dsimp only [stepProb]
    split_ifs <;> norm_num
  | active F pos j w prev =>
    dsimp only [stepProb]
    split_ifs <;> positivity

lemma stepProb_sum_eq_one {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {d : ℕ} (hd : 2 ^ 40 ≤ d)
    (hG : ∀ w : W, (d : ℝ) / 2 ≤ (degCl G w : ℝ))
    {j : Fin L} {st : StepState W L} (hinv : StepStateInv G j st) :
    ∑ v : W, stepProb G w_def st v = 1 := by
  cases st with
  | done F pos =>
    simp [stepProb]
  | active F pos j' w prev =>
    rcases hinv with ⟨hj_eq, _, _, hdeg_lbl, hj⟩
    subst hj_eq
    have hw_lbl : 1 ≤ labelCount pos w := by
      unfold labelCount
      exact Finset.card_pos.mpr ⟨j', by simp [hj]⟩
    have hw_deg : degCl F w ≤ 1 := by
      have := hdeg_lbl w
      omega
    have hcard_ge : (d : ℝ) / 5 ≤ ((validChoices G F w prev).card : ℝ) :=
      validChoices_card_ge G F hd w prev (hG w) hw_deg
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := le_trans (by norm_num) hd
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hcard_pos : (0 : ℝ) < ((validChoices G F w prev).card : ℝ) := by linarith
    dsimp only [stepProb]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hcard_pos]

lemma stepProb_le_five_div_d {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {d : ℕ} (hd : 2 ^ 40 ≤ d)
    (hG : ∀ w : W, (d : ℝ) / 2 ≤ (degCl G w : ℝ))
    {j : Fin L} {F : SimpleGraph W} {pos : Fin L → Option W} {j' : Fin L} {w : W} {prev : Option W}
    (hinv : StepStateInv G j (.active F pos j' w prev)) (v : W) :
    stepProb G w_def (.active F pos j' w prev) v ≤ 5 / (d : ℝ) := by
  rcases hinv with ⟨hj_eq, _, _, hdeg_lbl, hj⟩
  subst hj_eq
  have hw_lbl : 1 ≤ labelCount pos w := by
    unfold labelCount
    exact Finset.card_pos.mpr ⟨j', by simp [hj]⟩
  have hw_deg : degCl F w ≤ 1 := by
    have := hdeg_lbl w
    omega
  have hcard_ge : (d : ℝ) / 5 ≤ ((validChoices G F w prev).card : ℝ) :=
    validChoices_card_ge G F hd w prev (hG w) hw_deg
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  dsimp only [stepProb]
  split_ifs with hv
  · calc
      (1 : ℝ) / ((validChoices G F w prev).card : ℝ)
          ≤ (1 : ℝ) / ((d : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hcard_ge
      _ = 5 / (d : ℝ) := by ring
  · positivity

lemma stepNext_preserves_inv {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {j : Fin L} {st : StepState W L} {v : W}
    (hinv : StepStateInv G j st) (hpos : 0 < stepProb G w_def st v) :
    StepStateInv G j (stepNext G st v) ∧
    ∀ i : Fin L, i ≠ j → (stepNext G st v).pos i = st.pos i ∨ (stepNext G st v).pos i = none := by
  cases st with
  | done F pos =>
    exact ⟨hinv, fun _ _ => Or.inl rfl⟩
  | active F pos j' w prev =>
    rcases hinv with ⟨hj_eq, hFG, hFlin, hdeg_lbl, hj⟩
    subst hj_eq
    have hv_mem : v ∈ validChoices G F w prev := by
      dsimp only [stepProb] at hpos
      by_contra hnv
      simp [hnv] at hpos
    have hw_lbl : 1 ≤ labelCount pos w := by
      unfold labelCount
      exact Finset.card_pos.mpr ⟨j', by simp [hj]⟩
    have hw_deg : degCl F w ≤ 1 := by
      have := hdeg_lbl w
      omega
    by_cases hv0 : degCl F v = 0
    · have hst' : stepNext G (.active F pos j' w prev) v =
          .done (joinForest F w v) (joinPos pos j' v) := by
        simp [stepNext, hv_mem, hv0]
      rw [hst']
      obtain ⟨hw_ne_v, hF'_le, hF'_lin, hdw, hdv, hdo⟩ :=
        joinForest_spec hFlin hFG hw_deg hv_mem hv0
      have hv_lbl : 0 < labelCount pos v := by
        have := hdeg_lbl v
        omega
      obtain ⟨hjp_ne, _, hlw, hlv, hlo⟩ :=
        labelCount_joinPos pos j' w v hj hw_ne_v hv_lbl
      refine ⟨⟨hF'_le, hF'_lin, ?_, ?_⟩, ?_⟩
      · intro z
        by_cases hzw : z = w
        · subst hzw; have := hdeg_lbl z; omega
        · by_cases hzv : z = v
          · subst hzv; have := hdeg_lbl z; omega
          · rw [hdo z hzw hzv, hlo z hzw hzv]; exact hdeg_lbl z
      · simp [joinPos, Function.update_of_ne hjp_ne.symm]
      · intro i hij
        simp only [StepState.pos, joinPos]
        by_cases hip : i = joinPartner pos v j'
        · subst hip; right; simp
        · left; simp [Function.update_of_ne hip, Function.update_of_ne hij]
    · have hst' : stepNext G (.active F pos j' w prev) v =
          .active (rotForest F w v) (rotPos pos j' (rotTarget F w v)) j' (rotTarget F w v) (some v) := by
        simp [stepNext, hv_mem, hv0]
      rw [hst']
      obtain ⟨hvw', hw'_ne_w, hw'_ne_v, hw_ne_v, hF'_le, hF'_lin, hdw, hdv, hdw', hdo⟩ :=
        rotForest_spec hFlin hFG hw_deg hv_mem hv0
      obtain ⟨hlw, hlw', hlo⟩ := labelCount_rotPos pos j' w (rotTarget F w v) hj hw'_ne_w.symm
      have hw'_deg_ge : 1 ≤ degCl F (rotTarget F w v) := by
        unfold degCl
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvw'.symm⟩⟩
      refine ⟨⟨rfl, hF'_le, hF'_lin, ?_, ?_⟩, ?_⟩
      · intro z
        by_cases hzw : z = w
        · subst hzw; have := hdeg_lbl z; omega
        · by_cases hzv : z = v
          · subst hzv; rw [hdv, hlo z hw_ne_v.symm hw'_ne_v.symm]; exact hdeg_lbl z
          · by_cases hzw' : z = rotTarget F w v
            · subst hzw'; have := hdeg_lbl (rotTarget F w v); omega
            · rw [hdo z hzw hzv hzw', hlo z hzw hzw']; exact hdeg_lbl z
      · simp [rotPos]
      · intro i hij
        left
        simp [StepState.pos, rotPos, Function.update_of_ne hij]

/-- Execute `k` rotation steps peeling from the right (`Fin.init` then `Fin.last`). -/
noncomputable def runK {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) : ∀ k : ℕ, StepState W L → (Fin k → W) → StepState W L
  | 0, st, _ => st
  | k + 1, st, a => stepNext G (runK G k st (Fin.init a)) (a (Fin.last k))

/-- Joint probability of a `k`-step pivot vector `a : Fin k → W`. -/
noncomputable def probK {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) : ∀ k : ℕ, StepState W L → (Fin k → W) → ℝ
  | 0, _, _ => 1
  | k + 1, st, a =>
      probK G w_def k st (Fin.init a) *
        stepProb G w_def (runK G k st (Fin.init a)) (a (Fin.last k))

lemma runK_done {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (F : SimpleGraph W) (pos : Fin L → Option W) :
    ∀ (k : ℕ) (a : Fin k → W), runK G k (.done F pos) a = .done F pos
  | 0, _ => rfl
  | k + 1, a => by
    dsimp only [runK]
    rw [runK_done G F pos k (Fin.init a)]
    rfl

lemma runK_snoc {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (k : ℕ) (st : StepState W L) (h : Fin k → W) (v : W) :
    runK G (k + 1) st (snocVec h v) = stepNext G (runK G k st h) v := by
  dsimp only [runK]
  have hinit : Fin.init (snocVec h v) = h := by
    ext i
    exact snocVec_castSucc h v i
  rw [hinit, snocVec_last]

lemma probK_snoc {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) (k : ℕ) (st : StepState W L) (h : Fin k → W) (v : W) :
    probK G w_def (k + 1) st (snocVec h v) =
      probK G w_def k st h * stepProb G w_def (runK G k st h) v := by
  dsimp only [probK]
  have hinit : Fin.init (snocVec h v) = h := by
    ext i
    exact snocVec_castSucc h v i
  rw [hinit, snocVec_last]

lemma probK_nonneg {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) :
    ∀ (k : ℕ) (st : StepState W L) (a : Fin k → W), 0 ≤ probK G w_def k st a
  | 0, _, _ => by simp [probK]
  | k + 1, st, a =>
    mul_nonneg (probK_nonneg G w_def k st (Fin.init a)) (stepProb_nonneg G w_def _ _)

lemma runK_preserves_inv {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {j : Fin L} :
    ∀ (k : ℕ) (st : StepState W L) (a : Fin k → W),
      StepStateInv G j st → 0 < probK G w_def k st a →
      StepStateInv G j (runK G k st a) ∧
      ∀ i : Fin L, i ≠ j → (runK G k st a).pos i = st.pos i ∨ (runK G k st a).pos i = none
  | 0, st, _, hinv, _ => ⟨hinv, fun _ _ => Or.inl rfl⟩
  | k + 1, st, a, hinv, hpos => by
    dsimp only [probK] at hpos
    have hnn1 : 0 ≤ probK G w_def k st (Fin.init a) := probK_nonneg G w_def k st (Fin.init a)
    have hnn2 : 0 ≤ stepProb G w_def (runK G k st (Fin.init a)) (a (Fin.last k)) :=
      stepProb_nonneg G w_def _ _
    have hpos1 : 0 < probK G w_def k st (Fin.init a) := by
      rcases eq_or_lt_of_le hnn1 with h0 | hlt
      · rw [← h0, zero_mul] at hpos; linarith
      · exact hlt
    have hpos2 : 0 < stepProb G w_def (runK G k st (Fin.init a)) (a (Fin.last k)) := by
      rcases eq_or_lt_of_le hnn2 with h0 | hlt
      · rw [← h0, mul_zero] at hpos; linarith
      · exact hlt
    obtain ⟨hinv_k, hpos_k⟩ := runK_preserves_inv G w_def k st (Fin.init a) hinv hpos1
    obtain ⟨hinv_next, hpos_next⟩ := stepNext_preserves_inv G w_def hinv_k hpos2
    refine ⟨hinv_next, fun i hij => ?_⟩
    dsimp only [runK]
    rcases hpos_next i hij with heq | hnone
    · rw [heq]; exact hpos_k i hij
    · exact Or.inr hnone

lemma probK_sum_eq_one {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {d : ℕ} (hd : 2 ^ 40 ≤ d)
    (hG : ∀ w : W, (d : ℝ) / 2 ≤ (degCl G w : ℝ))
    {j : Fin L} :
    ∀ (k : ℕ) (st : StepState W L), StepStateInv G j st →
      ∑ a : Fin k → W, probK G w_def k st a = 1
  | 0, _, _ => by simp [probK]
  | k + 1, st, hinv => by
    rw [sum_fin_succ_eq_sum_snoc]
    simp_rw [probK_snoc, ← Finset.mul_sum]
    have hinner : ∀ h : Fin k → W,
        probK G w_def k st h * ∑ v : W, stepProb G w_def (runK G k st h) v =
          probK G w_def k st h := by
      intro h
      rcases eq_or_lt_of_le (probK_nonneg G w_def k st h) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hinv_k := (runK_preserves_inv G w_def k st h hinv hpos).1
        rw [stepProb_sum_eq_one G w_def hd hG hinv_k, mul_one]
    simp_rw [hinner]
    exact probK_sum_eq_one G w_def hd hG k st hinv

/-- Concatenation of two pivot vectors `Fin k₁ → W` and `Fin k₂ → W`. -/
def appendVec {W : Type*} {k₁ k₂ : ℕ} (a₁ : Fin k₁ → W) (a₂ : Fin k₂ → W) : Fin (k₁ + k₂) → W :=
  fun i => if hi : i.1 < k₁ then a₁ ⟨i.1, hi⟩ else a₂ ⟨i.1 - k₁, by omega⟩

/-- Equivalence `((Fin k₁ → W) × (Fin k₂ → W)) ≃ (Fin (k₁ + k₂) → W)`. -/
def appendEquiv (W : Type*) (k₁ k₂ : ℕ) :
    ((Fin k₁ → W) × (Fin k₂ → W)) ≃ (Fin (k₁ + k₂) → W) where
  toFun p := appendVec p.1 p.2
  invFun a := (fun i => a ⟨i.1, by omega⟩, fun i => a ⟨k₁ + i.1, by omega⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; simp [appendVec, i.2]
    · ext i
      have hnot : ¬ (k₁ + i.1 < k₁) := by omega
      simp [appendVec, hnot]
  right_inv a := by
    ext i
    dsimp only [appendVec]
    split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega

lemma appendVec_zero {W : Type*} {k₁ : ℕ} (a₁ : Fin k₁ → W) (a₂ : Fin 0 → W) :
    appendVec a₁ a₂ = a₁ := by
  ext i
  simp [appendVec]

lemma appendVec_snoc {W : Type*} {k₁ k₂ : ℕ}
    (a₁ : Fin k₁ → W) (a₂ : Fin k₂ → W) (v : W) :
    appendVec a₁ (snocVec a₂ v) = snocVec (appendVec a₁ a₂) v := by
  ext i
  dsimp only [appendVec, snocVec]
  split_ifs <;> first | rfl | omega

lemma runK_append {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (k₁ : ℕ) :
    ∀ (k₂ : ℕ) (st : StepState W L) (a₁ : Fin k₁ → W) (a₂ : Fin k₂ → W),
      runK G (k₁ + k₂) st (appendVec a₁ a₂) = runK G k₂ (runK G k₁ st a₁) a₂
  | 0, st, a₁, a₂ => by
    rw [appendVec_zero]
    rfl
  | k₂ + 1, st, a₁, a₂ => by
    have ha₂ : a₂ = snocVec (Fin.init a₂) (a₂ (Fin.last k₂)) :=
      ((finSnocEquiv W k₂).right_inv a₂).symm
    rw [ha₂, appendVec_snoc]
    change runK G ((k₁ + k₂) + 1) st (snocVec (appendVec a₁ (Fin.init a₂)) (a₂ (Fin.last k₂))) = _
    rw [runK_snoc, runK_snoc, runK_append G k₁ k₂ st a₁ (Fin.init a₂)]

lemma probK_append {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) (k₁ : ℕ) :
    ∀ (k₂ : ℕ) (st : StepState W L) (a₁ : Fin k₁ → W) (a₂ : Fin k₂ → W),
      probK G w_def (k₁ + k₂) st (appendVec a₁ a₂) =
        probK G w_def k₁ st a₁ * probK G w_def k₂ (runK G k₁ st a₁) a₂
  | 0, st, a₁, a₂ => by
    rw [appendVec_zero]
    simp [probK]
  | k₂ + 1, st, a₁, a₂ => by
    have ha₂ : a₂ = snocVec (Fin.init a₂) (a₂ (Fin.last k₂)) :=
      ((finSnocEquiv W k₂).right_inv a₂).symm
    rw [ha₂, appendVec_snoc]
    change probK G w_def ((k₁ + k₂) + 1) st (snocVec (appendVec a₁ (Fin.init a₂)) (a₂ (Fin.last k₂))) = _
    rw [probK_snoc, probK_snoc,
      probK_append G w_def k₁ k₂ st a₁ (Fin.init a₂),
      runK_append G k₁ k₂ st a₁ (Fin.init a₂)]
    ring

lemma sum_probK_split {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) (k₁ k₂ : ℕ) (st : StepState W L)
    (f : StepState W L → ℝ) :
    ∑ a : Fin (k₁ + k₂) → W, probK G w_def (k₁ + k₂) st a * f (runK G (k₁ + k₂) st a) =
      ∑ a₁ : Fin k₁ → W, probK G w_def k₁ st a₁ *
        ∑ a₂ : Fin k₂ → W, probK G w_def k₂ (runK G k₁ st a₁) a₂ *
          f (runK G k₂ (runK G k₁ st a₁) a₂) := by
  rw [← Fintype.sum_equiv (appendEquiv W k₁ k₂)
    (fun p => probK G w_def (k₁ + k₂) st (appendVec p.1 p.2) *
      f (runK G (k₁ + k₂) st (appendVec p.1 p.2)))
    (fun a => probK G w_def (k₁ + k₂) st a * f (runK G (k₁ + k₂) st a))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [probK_append, runK_append]
  ring

end KStepProcess

/-! ## Section 4: High-Girth Trace Uniqueness and Exposure Rejection Bound -/

section TraceUniqueness

/-- Take the length-`r` initial of a length-`k` vector (`r ≤ k`). -/
def takePrefix {W : Type*} {k : ℕ} (r : ℕ) (hr : r ≤ k) (a : Fin k → W) : Fin r → W :=
  fun i => a ⟨i.1, lt_of_lt_of_le i.2 hr⟩

lemma takePrefix_self {W : Type*} {k : ℕ} (a : Fin k → W) :
    takePrefix k le_rfl a = a := by
  ext i; rfl

lemma init_takePrefix_succ {W : Type*} {k r : ℕ} (hr : r + 1 ≤ k) (a : Fin k → W) :
    Fin.init (takePrefix (r + 1) hr a) = takePrefix r (Nat.le_of_succ_le hr) a := by
  ext i; rfl

lemma takePrefix_init {W : Type*} {k r : ℕ} (hr : r ≤ k) (a : Fin (k + 1) → W) :
    takePrefix r hr (Fin.init a) = takePrefix r (Nat.le_succ_of_le hr) a := by
  ext i; rfl

lemma runK_prefix_active {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) :
    ∀ (k : ℕ) (st : StepState W L) (a : Fin k → W) (r : ℕ) (hr : r ≤ k),
      (runK G k st a).completedAt.isSome →
      (runK G r st (takePrefix r hr a)).completedAt.isSome
  | 0, st, a, r, hr, hact => by
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simpa [runK] using hact
  | k + 1, st, a, r, hr, hact => by
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · simpa [takePrefix_self] using hact
    · have hrk : r ≤ k := Nat.lt_succ_iff.mp hlt
      have hk_act : (runK G k st (Fin.init a)).completedAt.isSome := by
        cases hst : runK G k st (Fin.init a) with
        | done F pos =>
          dsimp only [runK] at hact
          rw [hst] at hact
          simp [stepNext, StepState.completedAt] at hact
        | active F pos j w prev =>
          simp [StepState.completedAt]
      have hih := runK_prefix_active G k st (Fin.init a) r hrk hk_act
      rwa [takePrefix_init hrk a] at hih

lemma probK_prefix_pos {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) :
    ∀ (k : ℕ) (st : StepState W L) (a : Fin k → W) (r : ℕ) (hr : r ≤ k),
      0 < probK G w_def k st a →
      0 < probK G w_def r st (takePrefix r hr a)
  | 0, st, a, r, hr, hpos => by
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp [probK]
  | k + 1, st, a, r, hr, hpos => by
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · simpa [takePrefix_self] using hpos
    · have hrk : r ≤ k := Nat.lt_succ_iff.mp hlt
      dsimp only [probK] at hpos
      have hpos_init : 0 < probK G w_def k st (Fin.init a) := by
        rcases eq_or_lt_of_le (probK_nonneg G w_def k st (Fin.init a)) with h0 | hlt'
        · rw [← h0, zero_mul] at hpos; linarith
        · exact hlt'
      have hih := probK_prefix_pos G w_def k st (Fin.init a) r hrk hpos_init
      rwa [takePrefix_init hrk a] at hih

lemma stepProb_at_prefix_pos {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {k : ℕ} (st : StepState W L) (a : Fin k → W)
    {r : ℕ} (hr : r < k) (hpos : 0 < probK G w_def k st a) :
    0 < stepProb G w_def (runK G r st (takePrefix r (le_of_lt hr) a)) (a ⟨r, hr⟩) := by
  have hpos_succ := probK_prefix_pos G w_def k st a (r + 1) hr hpos
  dsimp only [probK] at hpos_succ
  rw [init_takePrefix_succ hr a] at hpos_succ
  have hlast : takePrefix (r + 1) hr a (Fin.last r) = a ⟨r, hr⟩ := rfl
  rw [hlast] at hpos_succ
  rcases eq_or_lt_of_le
      (stepProb_nonneg G w_def (runK G r st (takePrefix r (le_of_lt hr) a)) (a ⟨r, hr⟩)) with h0 | hlt
  · rw [← h0, mul_zero] at hpos_succ; linarith
  · exact hlt

lemma probK_le_pow_of_active {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {d : ℕ} (hd : 2 ^ 40 ≤ d)
    (hG : ∀ w : W, (d : ℝ) / 2 ≤ (degCl G w : ℝ)) {j : Fin L} :
    ∀ (k : ℕ) (st : StepState W L) (a : Fin k → W),
      StepStateInv G j st → 0 < probK G w_def k st a →
      (runK G k st a).completedAt.isSome →
      probK G w_def k st a ≤ (5 / (d : ℝ)) ^ k
  | 0, _, _, _, _, _ => by simp [probK]
  | k + 1, st, a, hinv, hpos, hact => by
    dsimp only [probK] at hpos ⊢
    have hpos_init : 0 < probK G w_def k st (Fin.init a) := by
      rcases eq_or_lt_of_le (probK_nonneg G w_def k st (Fin.init a)) with h0 | hlt
      · rw [← h0, zero_mul] at hpos; linarith
      · exact hlt
    have hk_act : (runK G k st (Fin.init a)).completedAt.isSome := by
      cases hst : runK G k st (Fin.init a) with
      | done F pos =>
        dsimp only [runK] at hact
        rw [hst] at hact
        simp [stepNext, StepState.completedAt] at hact
      | active F pos j' w prev =>
        simp [StepState.completedAt]
    have hih := probK_le_pow_of_active G w_def hd hG k st (Fin.init a) hinv hpos_init hk_act
    have hinv_k := (runK_preserves_inv G w_def k st (Fin.init a) hinv hpos_init).1
    have hstep_le : stepProb G w_def (runK G k st (Fin.init a)) (a (Fin.last k)) ≤ 5 / (d : ℝ) := by
      cases hst : runK G k st (Fin.init a) with
      | done F pos =>
        rw [hst] at hk_act
        simp [StepState.completedAt] at hk_act
      | active F pos j' w prev =>
        rw [hst] at hinv_k
        exact stepProb_le_five_div_d G w_def hd hG hinv_k (a (Fin.last k))
    rw [pow_succ]
    exact mul_le_mul hih hstep_le (stepProb_nonneg G w_def _ _) (by positivity)

/-- Extract the active vertex of a `StepState`, defaulting to `w_def` when `done`. -/
def activeVertOr {W : Type} {L : ℕ} (w_def : W) : StepState W L → W
  | .done _ _ => w_def
  | .active _ _ _ w _ => w

/-- The length-`2k` nonbacktracking vertex trace `w₀, v₀, w₁, v₁, ..., v_{k-1}, w_k` in `H`
generated by `k` rotation steps starting from `st` with pivot vector `a : Fin k → W`. -/
noncomputable def traceK {V : Type} [Fintype V] [DecidableEq V] {W : Finset V} {L : ℕ}
    (H : SimpleGraph V) (w_def : W) (k : ℕ) (st : StepState W L) (a : Fin k → W) :
    Fin (2 * k + 1) → V :=
  fun m =>
    if _hm : m.1 % 2 = 0 then
      (activeVertOr w_def (runK (Spec.induceFinset H W) (m.1 / 2) st
        (takePrefix (m.1 / 2) (by omega) a))).1
    else
      (a ⟨m.1 / 2, by omega⟩).1

lemma traceK_injective {V : Type} [Fintype V] [DecidableEq V] {W : Finset V} {L : ℕ}
    (H : SimpleGraph V) (w_def : W) (k : ℕ) (st : StepState W L) :
    Function.Injective (traceK H w_def k st) := by
  intro a₁ a₂ heq
  ext r
  have h := congrFun heq ⟨2 * r.1 + 1, by omega⟩
  have hmod : (2 * r.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * r.1 + 1) / 2 = r.1 := by omega
  simp only [traceK, hmod, ↓reduceDIte] at h
  have hfin : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin k) = r := Fin.ext hdiv
  rw [hfin] at h
  exact h

lemma step_active_details {W : Type} [Fintype W] [DecidableEq W] {L : ℕ}
    (G : SimpleGraph W) (w_def : W) {j : Fin L}
    {F : SimpleGraph W} {pos : Fin L → Option W} {j' : Fin L} {w : W} {prev : Option W} {v : W}
    (hinv : StepStateInv G j (.active F pos j' w prev))
    (hpos : 0 < stepProb G w_def (.active F pos j' w prev) v)
    (hact : (stepNext G (.active F pos j' w prev) v).completedAt.isSome) :
    v ∈ validChoices G F w prev ∧
    degCl F v ≠ 0 ∧
    stepNext G (.active F pos j' w prev) v =
      .active (rotForest F w v) (rotPos pos j' (rotTarget F w v)) j' (rotTarget F w v) (some v) ∧
    G.Adj w v ∧
    F.Adj v (rotTarget F w v) ∧
    G.Adj v (rotTarget F w v) ∧
    w ≠ rotTarget F w v := by
  rcases hinv with ⟨hj_eq, hFG, hFlin, hdeg_lbl, hj⟩
  subst hj_eq
  have hv_mem : v ∈ validChoices G F w prev := by
    dsimp only [stepProb] at hpos
    by_contra hnv
    simp [hnv] at hpos
  have hv_pos : degCl F v ≠ 0 := by
    intro hv0
    have hdone : stepNext G (.active F pos j' w prev) v =
        .done (joinForest F w v) (joinPos pos j' v) := by
      simp [stepNext, hv_mem, hv0]
    rw [hdone] at hact
    simp [StepState.completedAt] at hact
  have hnext : stepNext G (.active F pos j' w prev) v =
      .active (rotForest F w v) (rotPos pos j' (rotTarget F w v)) j' (rotTarget F w v) (some v) := by
    simp [stepNext, hv_mem, hv_pos]
  have hw_lbl : 1 ≤ labelCount pos w := by
    unfold labelCount
    exact Finset.card_pos.mpr ⟨j', by simp [hj]⟩
  have hw_deg : degCl F w ≤ 1 := by
    have := hdeg_lbl w
    omega
  obtain ⟨hvw', hw'_ne_w, _, _, _, _, _, _, _, _⟩ :=
    rotForest_spec hFlin hFG hw_deg hv_mem hv_pos
  have hGwv : G.Adj w v := ((mem_validChoices G F w prev v).mp hv_mem).1
  exact ⟨hv_mem, hv_pos, hnext, hGwv, hvw', hFG hvw', hw'_ne_w.symm⟩

lemma traceK_mem_nbTrajectories {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {W : Finset V} {L : ℕ}
    (w_def : W) {k : ℕ}
    {F : SimpleGraph W} {pos : Fin L → Option W} {j : Fin L} {w : W} {prev : Option W}
    {a : Fin k → W} {z : W}
    (hinv : StepStateInv (Spec.induceFinset H W) j (.active F pos j w prev))
    (hpos : 0 < probK (Spec.induceFinset H W) w_def k (.active F pos j w prev) a)
    (hcomp : (runK (Spec.induceFinset H W) k (.active F pos j w prev) a).completedAt = some z) :
    traceK H w_def k (.active F pos j w prev) a ∈ nbTrajectories H (2 * k) w.1 z.1 := by
  let G := Spec.induceFinset H W
  have hact_k : (runK G k (.active F pos j w prev) a).completedAt.isSome := by rw [hcomp]; rfl
  have hst_r_eq : ∀ (r : ℕ) (hr : r < k),
      runK G (r + 1) (.active F pos j w prev) (takePrefix (r + 1) hr a) =
        stepNext G (runK G r (.active F pos j w prev) (takePrefix r (le_of_lt hr) a)) (a ⟨r, hr⟩) := by
    intro r hr
    dsimp only [runK]
    rw [init_takePrefix_succ hr a]
    rfl
  have hγ_even : ∀ (r : ℕ) (hr : r ≤ k),
      traceK H w_def k (.active F pos j w prev) a ⟨2 * r, by omega⟩ =
        (activeVertOr w_def (runK G r (.active F pos j w prev) (takePrefix r hr a))).1 := by
    intro r hr
    have hmod : (2 * r) % 2 = 0 := by omega
    have hdiv : (2 * r) / 2 = r := by omega
    dsimp only [traceK]
    simp only [hmod, ↓reduceDIte]
    generalize_proofs hle
    revert hle
    rw [hdiv]
    intro hle
    rfl
  have hγ_odd : ∀ (r : ℕ) (hr : r < k),
      traceK H w_def k (.active F pos j w prev) a ⟨2 * r + 1, by omega⟩ = (a ⟨r, hr⟩).1 := by
    intro r hr
    have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    dsimp only [traceK]
    simp only [hmod, ↓reduceDIte]
    have hfin : (⟨(2 * r + 1) / 2, by omega⟩ : Fin k) = ⟨r, hr⟩ := Fin.ext hdiv
    rw [hfin]
  have hstep_r : ∀ (r : ℕ) (hr : r < k),
      ∃ F_r pos_r w_r prev_r,
        runK G r (.active F pos j w prev) (takePrefix r (le_of_lt hr) a) = .active F_r pos_r j w_r prev_r ∧
        a ⟨r, hr⟩ ∈ validChoices G F_r w_r prev_r ∧
        runK G (r + 1) (.active F pos j w prev) (takePrefix (r + 1) hr a) =
          .active (rotForest F_r w_r (a ⟨r, hr⟩))
            (rotPos pos_r j (rotTarget F_r w_r (a ⟨r, hr⟩)))
            j (rotTarget F_r w_r (a ⟨r, hr⟩)) (some (a ⟨r, hr⟩)) ∧
        H.Adj w_r.1 (a ⟨r, hr⟩).1 ∧
        H.Adj (a ⟨r, hr⟩).1 (rotTarget F_r w_r (a ⟨r, hr⟩)).1 ∧
        w_r.1 ≠ (rotTarget F_r w_r (a ⟨r, hr⟩)).1 := by
    intro r hr
    have hpos_r := probK_prefix_pos G w_def k (.active F pos j w prev) a r (le_of_lt hr) hpos
    have hinv_r := (runK_preserves_inv G w_def r (.active F pos j w prev)
      (takePrefix r (le_of_lt hr) a) hinv hpos_r).1
    have hact_r := runK_prefix_active G k (.active F pos j w prev) a r (le_of_lt hr) hact_k
    have hact_r1 := runK_prefix_active G k (.active F pos j w prev) a (r + 1) hr hact_k
    have hsp_r := stepProb_at_prefix_pos G w_def (.active F pos j w prev) a hr hpos
    cases hst_r : runK G r (.active F pos j w prev) (takePrefix r (le_of_lt hr) a) with
    | done F_r pos_r =>
      rw [hst_r] at hact_r
      simp [StepState.completedAt] at hact_r
    | active F_r pos_r j_r w_r prev_r =>
      rw [hst_r] at hinv_r hsp_r
      have hj_eq : j_r = j := hinv_r.1
      subst hj_eq
      rw [hst_r_eq r hr, hst_r] at hact_r1
      obtain ⟨hv_mem, _, hnext, hGwv, _, hGvw', hw_ne⟩ :=
        step_active_details G w_def hinv_r hsp_r hact_r1
      refine ⟨F_r, pos_r, w_r, prev_r, rfl, hv_mem, ?_, hGwv, hGvw', ?_⟩
      · rw [hst_r_eq r hr, hst_r, hnext]
      · exact fun heq => hw_ne (Subtype.ext heq)
  rw [nbTrajectories, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · have h0 := hγ_even 0 (Nat.zero_le k)
    simpa [runK, activeVertOr] using h0
  · have hlast : Fin.last (2 * k) = ⟨2 * k, by omega⟩ := rfl
    rw [hlast, hγ_even k le_rfl, takePrefix_self]
    cases hst_k : runK G k (.active F pos j w prev) a with
    | done _ _ =>
      rw [hst_k] at hcomp; simp [StepState.completedAt] at hcomp
    | active _ _ _ w_k _ =>
      rw [hst_k] at hcomp
      have hzk : w_k = z := Option.some.inj hcomp
      simp [activeVertOr, hzk]
  · intro i
    set r := i.1 / 2
    have hr : r < k := by omega
    obtain ⟨F_r, pos_r, w_r, prev_r, hst_r, _, hst_r1, hAdj1, hAdj2, _⟩ := hstep_r r hr
    by_cases heven : i.1 % 2 = 0
    · have hi0 : i.castSucc = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have hi1 : i.succ = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hi0, hi1, hγ_even r (le_of_lt hr), hγ_odd r hr, hst_r]
      exact hAdj1
    · have hi0 : i.castSucc = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have hi1 : i.succ = ⟨2 * (r + 1), by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hi0, hi1, hγ_odd r hr, hγ_even (r + 1) hr, hst_r1]
      exact hAdj2
  · intro i
    set r := i.1 / 2
    by_cases heven : i.1 % 2 = 0
    · have hr : r < k := by omega
      obtain ⟨F_r, pos_r, w_r, prev_r, hst_r, _, hst_r1, _, _, hne_w⟩ := hstep_r r hr
      have hi0 : (⟨i.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * r, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hi2 : (⟨i.1 + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (r + 1), by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hi0, hi2, hγ_even r (le_of_lt hr), hγ_even (r + 1) hr, hst_r, hst_r1]
      exact hne_w
    · have hr1 : r + 1 < k := by omega
      have hr : r < k := by omega
      obtain ⟨F_r, pos_r, w_r, prev_r, _, _, hst_r1, _, _, _⟩ := hstep_r r hr
      obtain ⟨F_r1, pos_r1, w_r1, prev_r1, hst_r1', hv_mem1, _, _, _, _⟩ := hstep_r (r + 1) hr1
      rw [hst_r1] at hst_r1'
      have hprev : prev_r1 = some (a ⟨r, hr⟩) := by
        injection hst_r1' with _ _ _ _ hprev'
        exact hprev'.symm
      have hv_ne : a ⟨r, hr⟩ ≠ a ⟨r + 1, hr1⟩ := by
        have hne_opt : prev_r1 ≠ some (a ⟨r + 1, hr1⟩) :=
          ((mem_validChoices G F_r1 w_r1 prev_r1 (a ⟨r + 1, hr1⟩)).mp hv_mem1).2.2
        rw [hprev] at hne_opt
        exact fun h => hne_opt (congrArg some h)
      have hi0 : (⟨i.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * r + 1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      have hi2 : (⟨i.1 + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (r + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [hi0, hi2, hγ_odd r hr, hγ_odd (r + 1) hr1]
      exact fun heq => hv_ne (Subtype.ext heq)

lemma mem_ballFinset_of_mem_nbTrajectories {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {l : ℕ} {u v : V}
    {γ : Fin (l + 1) → V} (hγ : γ ∈ nbTrajectories H l u v) :
    v ∈ Spec.ballFinset H u l := by
  simp only [nbTrajectories, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rcases hγ with ⟨hu, hv, hadj, _⟩
  let p : H.Walk u v := (walkOfTrajectory γ hadj).copy hu hv
  rw [l81_mem_ballFinset_iff]
  refine ⟨p.reachable, ?_⟩
  calc
    H.dist u v ≤ p.length := SimpleGraph.dist_le p
    _ = l := by simp [p, walkOfTrajectory_length]

lemma probK_completedAt_le {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {W : Finset V} {L : ℕ}
    (w_def : W) {d k : ℕ} (hd : 2 ^ 40 ≤ d)
    (hG : ∀ w : W, (d : ℝ) / 2 ≤ (degCl (Spec.induceFinset H W) w : ℝ))
    (hgirth : ∀ (x : V) (c : H.Walk x x), c.IsCycle → 2 * (2 * k) < c.length)
    {F : SimpleGraph W} {pos : Fin L → Option W} {j : Fin L} {w : W} {prev : Option W}
    (hinv : StepStateInv (Spec.induceFinset H W) j (.active F pos j w prev)) (z : W) :
    ∑ a : Fin k → W,
      (if (runK (Spec.induceFinset H W) k (.active F pos j w prev) a).completedAt = some z
        then probK (Spec.induceFinset H W) w_def k (.active F pos j w prev) a else 0) ≤
      if z.1 ∈ Spec.ballFinset H w.1 (2 * k) then (5 / (d : ℝ)) ^ k else 0 := by
  let G := Spec.induceFinset H W
  let st : StepState W L := .active F pos j w prev
  let S : Finset (Fin k → W) :=
    Finset.univ.filter (fun a => 0 < probK G w_def k st a ∧ (runK G k st a).completedAt = some z)
  have hlhs_eq :
      ∑ a : Fin k → W,
        (if (runK G k st a).completedAt = some z then probK G w_def k st a else 0) =
        ∑ a ∈ S, probK G w_def k st a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : (runK G k st a).completedAt = some z
    · by_cases hp : 0 < probK G w_def k st a
      · simp [hc, hp]
      · have h0 : probK G w_def k st a = 0 :=
          le_antisymm (not_lt.mp hp) (probK_nonneg G w_def k st a)
        simp [hc, h0]
    · simp [hc]
  rw [hlhs_eq]
  rcases S.eq_empty_or_nonempty with hS_emp | ⟨a₀, ha₀⟩
  · rw [hS_emp, Finset.sum_empty]
    split_ifs <;> positivity
  · have ha₀' := (Finset.mem_filter.mp ha₀).2
    have hγ₀ := traceK_mem_nbTrajectories H w_def hinv ha₀'.1 ha₀'.2
    have hz_ball : z.1 ∈ Spec.ballFinset H w.1 (2 * k) :=
      mem_ballFinset_of_mem_nbTrajectories H hγ₀
    simp only [hz_ball, ↓reduceIte]
    have hcard_le : S.card ≤ 1 := by
      have hmaps : S.image (traceK H w_def k st) ⊆ nbTrajectories H (2 * k) w.1 z.1 := by
        intro γ hγ
        rcases Finset.mem_image.mp hγ with ⟨a, ha, rfl⟩
        have ha' := (Finset.mem_filter.mp ha).2
        exact traceK_mem_nbTrajectories H w_def hinv ha'.1 ha'.2
      have hinj_card : S.card = (S.image (traceK H w_def k st)).card :=
        (Finset.card_image_of_injective S (traceK_injective H w_def k st)).symm
      rw [hinj_card]
      exact le_trans (Finset.card_le_card hmaps) (nbTrajectories_card_le_one H hgirth w.1 z.1)
    calc
      ∑ a ∈ S, probK G w_def k st a
          ≤ ∑ _a ∈ S, (5 / (d : ℝ)) ^ k := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha' := (Finset.mem_filter.mp ha).2
            have hact : (runK G k st a).completedAt.isSome := by rw [ha'.2]; rfl
            exact probK_le_pow_of_active G w_def hd hG k st a hinv ha'.1 hact
      _ = (S.card : ℝ) * (5 / (d : ℝ)) ^ k := by simp
      _ ≤ 1 * (5 / (d : ℝ)) ^ k := by
            have hcr : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = (5 / (d : ℝ)) ^ k := one_mul _

/-- Rejection indicator of a final `StepState`: `1` if completed inside `forb`, `0` otherwise. -/
noncomputable def rejectInd {V : Type} {W : Finset V} {L : ℕ}
    (forb : Finset V) (st : StepState W L) : ℝ :=
  match st.completedAt with
  | none => 0
  | some z => if z.1 ∈ forb then 1 else 0

lemma probK_reject_le_of_forb_bound {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {W : Finset V} {L : ℕ}
    (w_def : W) {d s k : ℕ} (hd : 2 ^ 40 ≤ d) (hsk : s ≤ k)
    (hG : ∀ w : W, (d : ℝ) / 2 ≤ (degCl (Spec.induceFinset H W) w : ℝ))
    (hgirth : ∀ (x : V) (c : H.Walk x x), c.IsCycle → 2 * (2 * s) < c.length)
    (forb : Finset V)
    (hforb : ∀ y : V, (5 / (d : ℝ)) ^ s * ((forb ∩ Spec.ballFinset H y (2 * s)).card : ℝ) ≤ 1 / 3)
    {j : Fin L} {st : StepState W L}
    (hinv : StepStateInv (Spec.induceFinset H W) j st) :
    ∑ a : Fin k → W,
      probK (Spec.induceFinset H W) w_def k st a *
        rejectInd forb (runK (Spec.induceFinset H W) k st a) ≤ 1 / 3 := by
  rcases Nat.exists_eq_add_of_le' hsk with ⟨k₁, rfl⟩
  let G := Spec.induceFinset H W
  rw [sum_probK_split G w_def k₁ s st (rejectInd forb)]
  have hinner_le : ∀ a₁ : Fin k₁ → W,
      probK G w_def k₁ st a₁ *
        (∑ a₂ : Fin s → W, probK G w_def s (runK G k₁ st a₁) a₂ *
          rejectInd forb (runK G s (runK G k₁ st a₁) a₂)) ≤
        probK G w_def k₁ st a₁ * (1 / 3 : ℝ) := by
    intro a₁
    rcases eq_or_lt_of_le (probK_nonneg G w_def k₁ st a₁) with h0 | hpos1
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos1)
      have hinv₁ := (runK_preserves_inv G w_def k₁ st a₁ hinv hpos1).1
      cases hst₁ : runK G k₁ st a₁ with
      | done F₁ pos₁ =>
        have hzero : ∑ a₂ : Fin s → W,
            probK G w_def s (.done F₁ pos₁) a₂ *
              rejectInd forb (runK G s (.done F₁ pos₁) a₂) = 0 := by
          refine Finset.sum_eq_zero fun a₂ _ => ?_
          rw [runK_done]
          simp [rejectInd, StepState.completedAt]
        rw [hzero]
        norm_num
      | active F₁ pos₁ j₁ y prev₁ =>
        rw [hst₁] at hinv₁
        have hj_eq : j₁ = j := hinv₁.1
        subst hj_eq
        have hrew_z : ∀ a₂ : Fin s → W,
            probK G w_def s (.active F₁ pos₁ j₁ y prev₁) a₂ *
              rejectInd forb (runK G s (.active F₁ pos₁ j₁ y prev₁) a₂) =
            ∑ z : W, if z.1 ∈ forb then
              (if (runK G s (.active F₁ pos₁ j₁ y prev₁) a₂).completedAt = some z
                then probK G w_def s (.active F₁ pos₁ j₁ y prev₁) a₂ else 0)
            else 0 := by
          intro a₂
          cases hca : (runK G s (.active F₁ pos₁ j₁ y prev₁) a₂).completedAt with
          | none =>
            simp [rejectInd, hca]
          | some z₀ =>
            simp only [rejectInd, hca]
            rw [Finset.sum_eq_single z₀]
            · by_cases hz : z₀.1 ∈ forb <;> simp [hz]
            · intro z _ hne
              simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ z₀)).elim
        simp_rw [hrew_z]
        rw [Finset.sum_comm]
        have hsum_z :
            ∑ z : W, ∑ a₂ : Fin s → W,
              (if z.1 ∈ forb then
                if (runK G s (.active F₁ pos₁ j₁ y prev₁) a₂).completedAt = some z
                  then probK G w_def s (.active F₁ pos₁ j₁ y prev₁) a₂ else 0
              else 0) ≤
            ∑ z : W, if z.1 ∈ forb ∩ Spec.ballFinset H y.1 (2 * s) then (5 / (d : ℝ)) ^ s else 0 := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hzf : z.1 ∈ forb
          · simp only [hzf, ↓reduceIte, Finset.mem_inter, true_and]
            exact probK_completedAt_le H w_def hd hG hgirth hinv₁ z
          · simp [hzf]
        have hcard_W :
            (Finset.univ.filter (fun z : W => z.1 ∈ forb ∩ Spec.ballFinset H y.1 (2 * s))).card ≤
              (forb ∩ Spec.ballFinset H y.1 (2 * s)).card := by
          have himg :
              (Finset.univ.filter (fun z : W => z.1 ∈ forb ∩ Spec.ballFinset H y.1 (2 * s))).image Subtype.val ⊆
                forb ∩ Spec.ballFinset H y.1 (2 * s) := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
            exact (Finset.mem_filter.mp hz).2
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          exact Finset.card_le_card himg
        calc
          ∑ z : W, ∑ a₂ : Fin s → W,
              (if z.1 ∈ forb then
                if (runK G s (.active F₁ pos₁ j₁ y prev₁) a₂).completedAt = some z
                  then probK G w_def s (.active F₁ pos₁ j₁ y prev₁) a₂ else 0
              else 0)
              ≤ ∑ z : W, if z.1 ∈ forb ∩ Spec.ballFinset H y.1 (2 * s) then (5 / (d : ℝ)) ^ s else 0 := hsum_z
          _ = ((Finset.univ.filter (fun z : W => z.1 ∈ forb ∩ Spec.ballFinset H y.1 (2 * s))).card : ℝ) *
                (5 / (d : ℝ)) ^ s := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((forb ∩ Spec.ballFinset H y.1 (2 * s)).card : ℝ) * (5 / (d : ℝ)) ^ s := by
              have hcr : ((Finset.univ.filter (fun z : W => z.1 ∈ forb ∩ Spec.ballFinset H y.1 (2 * s))).card : ℝ) ≤
                  ((forb ∩ Spec.ballFinset H y.1 (2 * s)).card : ℝ) := by exact_mod_cast hcard_W
              exact mul_le_mul_of_nonneg_right hcr (by positivity)
          _ = (5 / (d : ℝ)) ^ s * ((forb ∩ Spec.ballFinset H y.1 (2 * s)).card : ℝ) := by ring
          _ ≤ 1 / 3 := hforb y.1
  calc
    ∑ a₁ : Fin k₁ → W, probK G w_def k₁ st a₁ *
        ∑ a₂ : Fin s → W, probK G w_def s (runK G k₁ st a₁) a₂ *
          rejectInd forb (runK G s (runK G k₁ st a₁) a₂)
        ≤ ∑ a₁ : Fin k₁ → W, probK G w_def k₁ st a₁ * (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun a₁ _ => hinner_le a₁
    _ = (∑ a₁ : Fin k₁ → W, probK G w_def k₁ st a₁) * (1 / 3 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 1 * (1 / 3 : ℝ) := by rw [probK_sum_eq_one G w_def hd hG k₁ st hinv]
    _ = 1 / 3 := one_mul _

lemma sum_tailConst_eq {W : Type} [Fintype W] [DecidableEq W]
    {k m : ℕ} (hk : k ≤ m) (w_def : W) (f : (Fin k → W) → ℝ) :
    ∑ a : Fin m → W,
      (if ∀ i : Fin m, k ≤ i.1 → a i = w_def then f (takePrefix k hk a) else 0) =
      ∑ a₁ : Fin k → W, f a₁ := by
  let emb : (Fin k → W) → (Fin m → W) :=
    fun a₁ i => if hi : i.1 < k then a₁ ⟨i.1, hi⟩ else w_def
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
  · intro a₁ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hnot : ¬ (i.1 < k) := by omega
    simp [emb, hnot]
  · intro a₁ _ a₂ _ heq
    ext i
    have h := congrFun heq ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    simp [emb, i.2] at h
    exact h
  · intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    refine ⟨takePrefix k hk a, Finset.mem_univ _, ?_⟩
    ext i
    dsimp only [emb, takePrefix]
    split_ifs with hi
    · rfl
    · exact (ha' i (by omega)).symm
  · intro a₁ _
    congr 1
    ext i
    simp [takePrefix, emb, i.2]

end TraceUniqueness

end Conjectures.Erdos.P585
