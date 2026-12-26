import Mathlib
import Conjectures.Erdos.P99.Part025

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

section -- Reduction.Core03#s1
section LocalCapacity
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
open Fin.NatCast Fin.CommRing
structure UnitPolygon (k : ℕ) [NeZero k] where
  P : Fin k → Plane
  unit_edge : ∀ i, ‖P (i + 1) - P i‖ = 1
  sep : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j)
namespace UnitPolygon
variable {k : ℕ} [NeZero k] (Q : UnitPolygon k)
def edge (i : Fin k) : Plane := Q.P (i + 1) - Q.P i
lemma norm_edge (i : Fin k) : ‖Q.edge i‖ = 1 := Q.unit_edge i
lemma sum_edge : ∑ i, Q.edge i = 0 := by
  simp only [edge, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
lemma inner_edge_ge (i : Fin k) {e : Plane} (he : ‖e‖ = 1) : -1 ≤ inner ℝ (Q.edge i) e := by
  have := abs_real_inner_le_norm (Q.edge i) e
  rw [Q.norm_edge, he, one_mul] at this
  linarith [neg_abs_le (inner ℝ (Q.edge i) e)]
lemma sum_inner_edge (e : Plane) : ∑ i, inner ℝ (Q.edge i) e = 0 := by
  rw [← sum_inner, Q.sum_edge, inner_zero_left]
theorem projection_bound {e : Plane} (he : ‖e‖ = 1) {c : ℝ} {M : Finset (Fin k)}
    (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : (M.card : ℝ) * (1 + c) ≤ k := by
  have hsum := Q.sum_inner_edge e
  rw [← Finset.sum_add_sum_compl M] at hsum
  have h1 : (M.card : ℝ) * c ≤ ∑ i ∈ M, inner ℝ (Q.edge i) e := by
    have := Finset.card_nsmul_le_sum M (fun i => inner ℝ (Q.edge i) e) c hM
    rwa [nsmul_eq_mul] at this
  have h2 : -(Mᶜ.card : ℝ) ≤ ∑ i ∈ Mᶜ, inner ℝ (Q.edge i) e := by
    have := Finset.card_nsmul_le_sum Mᶜ (fun i => inner ℝ (Q.edge i) e) (-1)
      (fun i _ => Q.inner_edge_ge i he)
    rw [nsmul_eq_mul] at this; linarith
  have h3 : (Mᶜ.card : ℝ) = k - M.card := by
    have : M.card ≤ k := by simpa using Finset.card_le_univ M
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub this]
  linarith
theorem capacity_ge_nine (hk : 9 ≤ k) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 9 / 10 ≤ c)
    {M : Finset (Fin k)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) :
    (M.card : ℝ) ≤ (k - 4) - (k - 8) / 4 := by
  have h := Q.projection_bound he hM
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (M.card : ℝ) * (19 / 10) ≤ k := by
    have : (M.card : ℝ) * (19 / 10) ≤ M.card * (1 + c) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  linarith
lemma exists_mem_succ_not_mem {M : Finset (Fin k)} (hne : M.Nonempty) (hnu : M ≠ Finset.univ) :
    ∃ i ∈ M, i + 1 ∉ M := by
  by_contra h
  push_neg at h
  obtain ⟨i0, hi0⟩ := hne
  have hall : ∀ n : ℕ, i0 + (n : Fin k) ∈ M := by
    intro n
    induction n with
    | zero => simpa using hi0
    | succ n ih =>
      have := h _ ih
      rwa [Nat.cast_succ, ← add_assoc]
  apply hnu
  ext j
  simp only [Finset.mem_univ, iff_true]
  have := hall (j - i0).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
lemma two_step_ge_one (hk : 3 ≤ k) (i : Fin k) : 1 ≤ ‖Q.edge i + Q.edge (i + 1)‖ := by
  have hne : i + 1 + 1 ≠ i := by
    intro h
    have h2 : ((2 : ℕ) : Fin k) = 0 := by
      have : i + ((2 : ℕ) : Fin k) = i + 0 := by
        rw [add_zero]; nth_rewrite 2 [← h]; push_cast; ring
      exact add_left_cancel this
    rw [Fin.natCast_eq_zero] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have := Q.sep _ _ hne
  rw [dist_eq_norm] at this
  convert this using 2 <;> first | (simp only [edge]; abel) | rfl
theorem half_marked_false (hk : 3 ≤ k) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c)
    {M : Finset (Fin k)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e)
    (hhalf : 2 * M.card = k) (h4 : M.card ≤ 4) : False := by
  have hMne : M.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hMu : M ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hhalf; omega
  obtain ⟨i, hi, hi1⟩ := exists_mem_succ_not_mem hMne hMu
  set m : ℝ := (M.card : ℝ) with hm
  have hm4 : m ≤ 4 := by simp only [hm]; exact_mod_cast h4
  have hkm : (k : ℝ) = 2 * m := by simp only [hm]; exact_mod_cast hhalf.symm
  have hsum := Q.sum_inner_edge e
  rw [← Finset.sum_add_sum_compl M] at hsum
  have h1 : m * c ≤ ∑ j ∈ M, inner ℝ (Q.edge j) e := by
    have := Finset.card_nsmul_le_sum M (fun j => inner ℝ (Q.edge j) e) c hM
    rwa [nsmul_eq_mul] at this
  have hi1' : i + 1 ∈ Mᶜ := Finset.mem_compl.2 hi1
  have h2 : ∑ j ∈ Mᶜ, inner ℝ (Q.edge j) e =
      inner ℝ (Q.edge (i + 1)) e + ∑ j ∈ Mᶜ.erase (i + 1), inner ℝ (Q.edge j) e :=
    (Finset.add_sum_erase _ _ hi1').symm
  have h3 : -((Mᶜ.erase (i + 1)).card : ℝ) ≤ ∑ j ∈ Mᶜ.erase (i + 1), inner ℝ (Q.edge j) e := by
    have := Finset.card_nsmul_le_sum (Mᶜ.erase (i + 1)) (fun j => inner ℝ (Q.edge j) e) (-1)
      (fun j _ => Q.inner_edge_ge j he)
    rw [nsmul_eq_mul] at this; linarith
  have h4' : ((Mᶜ.erase (i + 1)).card : ℝ) = m - 1 := by
    rw [Finset.card_erase_of_mem hi1', Finset.card_compl, Fintype.card_fin]
    have : 1 ≤ k - M.card := by omega
    rw [Nat.cast_sub this, Nat.cast_sub (by omega)]
    push_cast; linarith
  have hx : inner ℝ (Q.edge (i + 1)) e ≤ -1 + m * (1 - c) := by linarith
  have hn1 : ‖Q.edge i - e‖ ^ 2 ≤ 2 * (1 - c) := by
    rw [norm_sub_sq_real, Q.norm_edge, he]; linarith [hM i hi]
  have hn2 : ‖Q.edge (i + 1) + e‖ ^ 2 ≤ 2 * m * (1 - c) := by
    rw [norm_add_sq_real, Q.norm_edge, he]; linarith
  have hsplit : Q.edge i + Q.edge (i + 1) = (Q.edge i - e) + (Q.edge (i + 1) + e) := by abel
  have htri := norm_add_le (Q.edge i - e) (Q.edge (i + 1) + e)
  rw [← hsplit] at htri
  have hge := Q.two_step_ge_one hk i
  set x := ‖Q.edge i - e‖
  set y := ‖Q.edge (i + 1) + e‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hx2 : x ^ 2 ≤ 1 / 10 := by nlinarith
  have hy2 : y ^ 2 ≤ 4 / 10 := by nlinarith
  have hxy : x * y ≤ 1 / 5 := by nlinarith [sq_nonneg (x * y), mul_self_nonneg (x * y - 1 / 5)]
  nlinarith
theorem capacity_five (Q : UnitPolygon 5) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 2 / 3 < c)
    {M : Finset (Fin 5)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : M.card ≤ 2 := by
  have h := Q.projection_bound he hM
  by_contra hcon
  have : (3 : ℝ) ≤ M.card := by exact_mod_cast (show 3 ≤ M.card by omega)
  push_cast at h
  nlinarith
theorem capacity_seven (Q : UnitPolygon 7) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 3 / 4 < c)
    {M : Finset (Fin 7)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : M.card ≤ 3 := by
  have h := Q.projection_bound he hM
  by_contra hcon
  have : (4 : ℝ) ≤ M.card := by exact_mod_cast (show 4 ≤ M.card by omega)
  push_cast at h
  nlinarith
theorem capacity_six (Q : UnitPolygon 6) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c)
    {M : Finset (Fin 6)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) :
    M.card ≤ 2 := by
  by_contra hcon
  by_cases h3 : M.card = 3
  · exact Q.half_marked_false (by norm_num) he hc hM (by omega) (by omega)
  · have h := Q.projection_bound he hM
    have : (4 : ℝ) ≤ M.card := by exact_mod_cast (show 4 ≤ M.card by omega)
    push_cast at h
    nlinarith
theorem capacity_eight (Q : UnitPolygon 8) {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c)
    {M : Finset (Fin 8)} (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) :
    M.card ≤ 3 := by
  by_contra hcon
  by_cases h4 : M.card = 4
  · exact Q.half_marked_false (by norm_num) he hc hM (by omega) (by omega)
  · have h := Q.projection_bound he hM
    have : (5 : ℝ) ≤ M.card := by exact_mod_cast (show 5 ≤ M.card by omega)
    push_cast at h
    nlinarith
end UnitPolygon
namespace LocalCapacity
lemma inner_ge_of_close {u e : Plane} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {δ : ℝ}
    (h : ‖u - e‖ ≤ δ) : 1 - δ ^ 2 / 2 ≤ inner ℝ u e := by
  have e1 := norm_sub_sq_real u e
  rw [hu, he] at e1
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith
lemma inner_close {u e w : Plane} {δ : ℝ} (h : ‖u - e‖ ≤ δ) :
    |inner ℝ w u - inner ℝ w e| ≤ ‖w‖ * δ := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm w (u - e)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg w))
lemma inner_ge_of_sep {a u : Plane} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (h : 1 ≤ ‖a + u‖) :
    -1 / 2 ≤ inner ℝ a u := by
  have e1 := norm_add_sq_real a u
  rw [ha, hu] at e1
  have := pow_le_pow_left₀ zero_le_one h 2
  linarith
theorem return_chord_bound {j : ℕ} {P : ℕ → Plane} (hunit : ∀ i < j, ‖P (i + 1) - P i‖ = 1)
    {c : Plane} (hc : ‖c‖ = 1) (hchord : 1 ≤ inner ℝ (P j - P 0) c) {d : ℝ} {N : Finset ℕ}
    (hNj : N ⊆ Finset.range j) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) :
    (1 : ℝ) ≤ j - N.card - d * N.card := by
  have htel : inner ℝ (P j - P 0) c = ∑ i ∈ Finset.range j, inner ℝ (P (i + 1) - P i) c := by
    rw [← sum_inner, Finset.sum_range_sub]
  rw [htel, ← Finset.sum_sdiff hNj] at hchord
  have h1 : ∑ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ N.card * (-d) := by
    have := Finset.sum_le_card_nsmul N _ (-d) hN
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ i ∈ Finset.range j \ N, inner ℝ (P (i + 1) - P i) c ≤ ((Finset.range j \ N).card : ℝ) := by
    have := Finset.sum_le_card_nsmul (Finset.range j \ N) (fun i => inner ℝ (P (i + 1) - P i) c) 1
      (fun i hi => by
        have hi' := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
        have := real_inner_le_norm (P (i + 1) - P i) c
        rw [hunit i hi', hc, one_mul] at this; exact this)
    rwa [nsmul_eq_mul, mul_one] at this
  have h3 : ((Finset.range j \ N).card : ℝ) = j - N.card := by
    rw [Finset.card_sdiff_of_subset hNj, Finset.card_range,
      Nat.cast_sub (by simpa using Finset.card_le_card hNj)]
  linarith
theorem return_capacity_le_two {j : ℕ} (hj : j ≤ 2) {P : ℕ → Plane}
    (hunit : ∀ i < j, ‖P (i + 1) - P i‖ = 1) {c : Plane} (hc : ‖c‖ = 1)
    (hchord : 1 ≤ inner ℝ (P j - P 0) c) {d : ℝ} (hd : 0 < d) {N : Finset ℕ}
    (hNj : N ⊆ Finset.range j) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) : N = ∅ := by
  have h := return_chord_bound hunit hc hchord hNj hN
  rw [← Finset.card_eq_zero]
  by_contra hne
  have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  nlinarith
lemma pair_cancel {a b c : Plane} (ha : ‖a - c‖ ^ 2 ≤ 1 / 5) (hb : ‖b + c‖ ^ 2 ≤ 1 / 5) :
    ‖a + b‖ < 1 := by
  have t := norm_add_le (a - c) (b + c)
  rw [show a - c + (b + c) = a + b by abel] at t
  set x := ‖a - c‖
  set y := ‖b + c‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have h2 : (x + y) ^ 2 ≤ 4 / 5 := by nlinarith [sq_nonneg (x - y)]
  have h3 : x + y < 1 := by nlinarith
  linarith
theorem return_capacity_three {P : ℕ → Plane} (hunit : ∀ i < 3, ‖P (i + 1) - P i‖ = 1)
    (hsep : ∀ a b, a ≤ 3 → b ≤ 3 → a ≠ b → 1 ≤ ‖P a - P b‖) {c : Plane} (hc : ‖c‖ = 1)
    (hchord : 1 ≤ inner ℝ (P 3 - P 0) c) {d : ℝ} (hd : 9 / 10 ≤ d) {N : Finset ℕ}
    (hNj : N ⊆ Finset.range 3) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) : N = ∅ := by
  have h := return_chord_bound hunit hc hchord hNj hN
  by_contra hne
  have hcard : N.card = 1 := by
    have h1 : 1 ≤ N.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    by_contra h2
    have : (2 : ℝ) ≤ N.card := by exact_mod_cast (show 2 ≤ N.card by omega)
    push_cast at h; nlinarith
  obtain ⟨m, rfl⟩ := Finset.card_eq_one.1 hcard
  have hm : m < 3 := Finset.mem_range.1 (hNj (Finset.mem_singleton_self m))
  have hneg := hN m (Finset.mem_singleton_self m)
  have hle1 : ∀ i < 3, inner ℝ (P (i + 1) - P i) c ≤ 1 := fun i hi => by
    have := real_inner_le_norm (P (i + 1) - P i) c; rw [hunit i hi, hc, one_mul] at this
    exact this
  have hsum : inner ℝ (P 3 - P 0) c = inner ℝ (P (0 + 1) - P 0) c +
      inner ℝ (P (1 + 1) - P 1) c + inner ℝ (P (2 + 1) - P 2) c := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; simp only [Nat.reduceAdd, zero_add]; abel
  have h0 := hle1 0 (by norm_num)
  have h1 := hle1 1 (by norm_num)
  have h2 := hle1 2 (by norm_num)
  have hpos : ∀ i < 3, i ≠ m → d ≤ inner ℝ (P (i + 1) - P i) c := by
    intro i hi him
    interval_cases m <;> interval_cases i <;> first | exact absurd rfl him | linarith
  have close_pos : ∀ i < 3, d ≤ inner ℝ (P (i + 1) - P i) c →
      ‖(P (i + 1) - P i) - c‖ ^ 2 ≤ 1 / 5 := fun i hi h' => by
    rw [norm_sub_sq_real, hunit i hi, hc]; linarith
  have close_neg : ‖(P (m + 1) - P m) + c‖ ^ 2 ≤ 1 / 5 := by
    rw [norm_add_sq_real, hunit m hm, hc]; linarith
  have s02 : P 2 - P 0 = (P (0 + 1) - P 0) + (P (1 + 1) - P 1) := by
    simp only [Nat.reduceAdd, zero_add]; abel
  have s13 : P 3 - P 1 = (P (1 + 1) - P 1) + (P (2 + 1) - P 2) := by
    simp only [Nat.reduceAdd]; abel
  have hs02 := hsep 2 0 (by norm_num) (by norm_num) (by norm_num)
  have hs13 := hsep 3 1 (by norm_num) (by norm_num) (by norm_num)
  rw [s02] at hs02
  rw [s13] at hs13
  interval_cases m
  · rw [add_comm] at hs02
    exact absurd hs02 (not_le.2 (pair_cancel (close_pos 1 (by norm_num)
      (hpos 1 (by norm_num) (by norm_num))) close_neg))
  · exact absurd hs02 (not_le.2 (pair_cancel (close_pos 0 (by norm_num)
      (hpos 0 (by norm_num) (by norm_num))) close_neg))
  · exact absurd hs13 (not_le.2 (pair_cancel (close_pos 1 (by norm_num)
      (hpos 1 (by norm_num) (by norm_num))) close_neg))
theorem return_capacity {j : ℕ} (hj : 4 ≤ j) {P : ℕ → Plane}
    (hunit : ∀ i < j, ‖P (i + 1) - P i‖ = 1) {c : Plane} (hc : ‖c‖ = 1)
    (hchord : 1 ≤ inner ℝ (P j - P 0) c) {d : ℝ} (hd : 9 / 10 ≤ d) {N : Finset ℕ}
    (hNj : N ⊆ Finset.range j) (hN : ∀ i ∈ N, inner ℝ (P (i + 1) - P i) c ≤ -d) :
    (N.card : ℝ) ≤ 2 * (j - 2) / 3 := by
  have h := return_chord_bound hunit hc hchord hNj hN
  have hr : (N.card : ℝ) * (19 / 10) ≤ j - 1 := by
    have : (N.card : ℝ) * (19 / 10) ≤ N.card * (1 + d) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  rcases (show j = 4 ∨ j = 5 ∨ 6 ≤ j by omega) with rfl | rfl | h6
  · have : N.card ≤ 1 := by
      by_contra hc'
      have : (2 : ℝ) ≤ N.card := by exact_mod_cast (show 2 ≤ N.card by omega)
      push_cast at hr; linarith
    have : (N.card : ℝ) ≤ 1 := by exact_mod_cast this
    push_cast; linarith
  · have : N.card ≤ 2 := by
      by_contra hc'
      have : (3 : ℝ) ≤ N.card := by exact_mod_cast (show 3 ≤ N.card by omega)
      push_cast at hr; linarith
    have : (N.card : ℝ) ≤ 2 := by exact_mod_cast this
    push_cast; linarith
  · have : (6 : ℝ) ≤ j := by exact_mod_cast h6
    linarith
end LocalCapacity
end Erdos99
end
end LocalCapacity
section FinitePropagation
open scoped BigOperators Real
open Filter Topology EstablishedExternalResults
noncomputable section
open Classical
namespace Erdos99
open Propagation
def highExcess (X : Finset Plane) : ℕ := ∑ᶠ F ∈ exceptionalFaces X, (faceSize X F - 8)
def highIncidence (X : Finset Plane) : ℕ :=
  ∑ᶠ F ∈ {F ∈ contactFaces X | 7 ≤ faceSize X F}, faceSize X F
def stabilityDefect (X : Finset Plane) : ℝ :=
  (lockingDefect X : ℝ) + (returnExcess X : ℝ) / 3 + faceCount X 7 + faceCount X 8 +
    (highExcess X : ℝ) / 4
section Bookkeeping
variable {X : Finset Plane}
lemma contactFaces_finite (hX : IsSeparated X) : (contactFaces X).Finite :=
  (faces_finite (cUnitEdges_isPlaneGraph hX)).subset (fun _ hF => hF.1)
lemma exceptionalFaces_finite (hX : IsSeparated X) : (exceptionalFaces X).Finite :=
  (contactFaces_finite hX).subset (fun _ hF => hF.1)
lemma faceCount_eq_card_filter (hfin : (exceptionalFaces X).Finite) {k : ℕ} (hk : 5 ≤ k) :
    faceCount X k = (hfin.toFinset.filter (fun F => faceSize X F = k)).card := by
  unfold faceCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext F
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, exceptionalFaces]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hk⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
lemma faceExcess_eq_sum (hfin : (exceptionalFaces X).Finite) :
    faceExcess X = ∑ F ∈ hfin.toFinset, (faceSize X F - 4) := by
  unfold faceExcess; exact finsum_mem_eq_finite_toFinset_sum _ hfin
lemma highExcess_eq_sum (hfin : (exceptionalFaces X).Finite) :
    highExcess X = ∑ F ∈ hfin.toFinset, (faceSize X F - 8) := by
  unfold highExcess; exact finsum_mem_eq_finite_toFinset_sum _ hfin
lemma highIncidence_eq_sum (hfin : (exceptionalFaces X).Finite) :
    highIncidence X = ∑ F ∈ hfin.toFinset.filter (fun F => 7 ≤ faceSize X F), faceSize X F := by
  have hfin' : {F ∈ contactFaces X | 7 ≤ faceSize X F}.Finite :=
    hfin.subset (fun F hF => ⟨hF.1, by have := hF.2; omega⟩)
  unfold highIncidence
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin']
  congr 1
  ext F
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, exceptionalFaces]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
theorem sum_faceNetCap_eq (hfin : (exceptionalFaces X).Finite) :
    ∑ F ∈ hfin.toFinset, faceNetCap (faceSize X F) =
      (faceExcess X : ℝ) - faceCount X 7 - faceCount X 8 - (highExcess X : ℝ) / 4 := by
  rw [sum_faceNetCap hfin.toFinset (faceSize X)
    (fun F hF => ((Set.Finite.mem_toFinset hfin).1 hF).2), faceExcess_eq_sum hfin,
    highExcess_eq_sum hfin, faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 7),
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 8)]
  push_cast
  ring
theorem highIncidence_le (hX : IsSeparated X) :
    (highIncidence X : ℝ) ≤ 7 * faceCount X 7 + 8 * faceCount X 8 + 9 * highExcess X := by
  have hfin := exceptionalFaces_finite hX
  rw [highIncidence_eq_sum hfin, highExcess_eq_sum hfin,
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 7),
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 8)]
  push_cast
  exact sum_highIncidence_le hfin.toFinset (faceSize X)
theorem pentagons_add_heptagons_le_faceExcess (hX : IsSeparated X) :
    numPentagons X + faceCount X 7 ≤ faceExcess X := by
  have hfin := exceptionalFaces_finite hX
  unfold numPentagons
  rw [faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 5),
    faceCount_eq_card_filter hfin (by norm_num : 5 ≤ 7), faceExcess_eq_sum hfin,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 (fun F _ h5 h7 => by omega))]
  calc (Finset.filter (fun F => faceSize X F = 5) hfin.toFinset ∪
        Finset.filter (fun F => faceSize X F = 7) hfin.toFinset).card
      ≤ hfin.toFinset.card := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    _ = ∑ F ∈ hfin.toFinset, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun F hF => by
        have := ((Set.Finite.mem_toFinset hfin).1 hF).2; omega)
lemma numUnitHullSides_le (X : Finset Plane) :
    numUnitHullSides X ≤ (hullVertices X).card :=
  (Finset.card_filter_le _ _).trans (card_ccwHullSides_le X)
theorem pentagons_add_heptagons_le_pi_mul_diam (hX : IsSeparated X) (h2 : 2 ≤ X.card)
    (hΔ : 0 ≤ lockingDefect X) :
    ((numPentagons X + faceCount X 7 : ℕ) : ℝ) ≤ π * diam X := by
  have h1 := pentagons_add_heptagons_le_faceExcess hX
  have h3 := numUnitHullSides_le X
  have h4 := hullVertices_card_le_pi_mul_diam hX h2
  unfold lockingDefect at hΔ
  have : (faceExcess X : ℤ) ≤ numUnitHullSides X := by
    have : (0 : ℤ) ≤ returnExcess X := by positivity
    linarith
  have h5 : faceExcess X ≤ (hullVertices X).card := by omega
  calc ((numPentagons X + faceCount X 7 : ℕ) : ℝ) ≤ (hullVertices X).card := by
        exact_mod_cast h1.trans h5
    _ ≤ _ := h4
end Bookkeeping
theorem UnitPolygon.marked_card_le_markedCap {k : ℕ} [NeZero k] (Q : UnitPolygon k) (hk : 5 ≤ k)
    {e : Plane} (he : ‖e‖ = 1) {c : ℝ} (hc : 19 / 20 ≤ c) {M : Finset (Fin k)}
    (hM : ∀ i ∈ M, c ≤ inner ℝ (Q.edge i) e) : (M.card : ℝ) ≤ markedCap k := by
  unfold markedCap
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k by omega) with rfl | rfl | rfl | rfl | h9
  · have := Q.capacity_five he (by linarith) hM
    norm_num; exact_mod_cast this
  · have := Q.capacity_six he hc hM
    norm_num; exact_mod_cast this
  · have := Q.capacity_seven he (by linarith) hM
    norm_num; exact_mod_cast this
  · have := Q.capacity_eight he hc hM
    norm_num; exact_mod_cast this
  · rw [if_neg (by omega), if_neg (by omega)]
    exact Q.capacity_ge_nine h9 he (by linarith) hM
structure TokenLedger (X : Finset Plane) (K : ℕ) (B : ℝ) where
  fin : (exceptionalFaces X).Finite
  arr : ℕ → Set ℂ → ℕ
  arr_zero : ∀ F, arr 0 F = 0
  arr_mono : ∀ j F, arr j F ≤ arr (j + 1) F
  arr_cap : ∀ F ∈ exceptionalFaces X, (arr K F : ℝ) ≤ markedCap (faceSize X F)
  capAbs : ℕ → ℝ
  cap_le : ∀ j ≤ K, capAbs j ≤ 2 * (returnExcess X : ℝ) / 3 + B
  lost : ℕ → ℝ
  lost_le : ∀ j ≤ K, lost j ≤ B
  conservation : ∀ j ∈ Finset.Icc 1 K,
    (numUnitHullSides X : ℝ) - B ≤
      (∑ F ∈ fin.toFinset, netAbsorbed (faceSize X F) (arr j F)) + capAbs j + lost j +
        ∑ F ∈ fin.toFinset,
          ((emitted (faceSize X F) (arr j F) : ℝ) - emitted (faceSize X F) (arr (j - 1) F))
namespace TokenLedger
variable {X : Finset Plane} {K : ℕ} {B : ℝ} (T : TokenLedger X K B)
lemma arr_mono' {i j : ℕ} (h : i ≤ j) (F : Set ℂ) : T.arr i F ≤ T.arr j F := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T.arr_mono _ F)
lemma emitted_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : emitted k a ≤ emitted k b := by
  unfold emitted; split_ifs <;> omega
def frontier (j : ℕ) : ℝ :=
  ∑ F ∈ T.fin.toFinset,
    ((emitted (faceSize X F) (T.arr j F) : ℝ) - emitted (faceSize X F) (T.arr (j - 1) F))
lemma faceAbs_le {j : ℕ} (hj : j ≤ K) :
    ∑ F ∈ T.fin.toFinset, netAbsorbed (faceSize X F) (T.arr j F) ≤
      (faceExcess X : ℝ) - faceCount X 7 - faceCount X 8 - (highExcess X : ℝ) / 4 := by
  rw [← sum_faceNetCap_eq T.fin]
  refine Finset.sum_le_sum (fun F hF => ?_)
  have hF' := (Set.Finite.mem_toFinset T.fin).1 hF
  refine netAbsorbed_le_faceNetCap hF'.2 ?_
  exact le_trans (by exact_mod_cast T.arr_mono' hj F) (T.arr_cap F hF')
lemma sum_Icc_sub_pred (g : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, (g j - g (j - 1)) = g K - g 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [add_tsub_cancel_right]; ring
lemma emitted_le_indicator (k a : ℕ) :
    (emitted k a : ℝ) ≤ (if k = 5 then 1 else 0) + (if k = 7 then 1 else 0) := by
  unfold emitted
  split_ifs <;> first | omega | norm_num
lemma sum_frontier_le :
    ∑ j ∈ Finset.Icc 1 K, T.frontier j ≤ ((numPentagons X + faceCount X 7 : ℕ) : ℝ) := by
  unfold frontier
  rw [Finset.sum_comm]
  simp_rw [sum_Icc_sub_pred (fun j => (emitted (faceSize X _) (T.arr j _) : ℝ)), T.arr_zero]
  have h0 : ∀ k, emitted k 0 = 0 := fun k => by unfold emitted; split_ifs <;> omega
  simp only [h0, Nat.cast_zero, sub_zero]
  unfold numPentagons
  rw [faceCount_eq_card_filter T.fin (by norm_num : 5 ≤ 5),
    faceCount_eq_card_filter T.fin (by norm_num : 5 ≤ 7), Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun F _ => emitted_le_indicator _ _)
include T in
theorem S1 : (K : ℝ) * stabilityDefect X ≤ ((numPentagons X + faceCount X 7 : ℕ) : ℝ) + K * (3 * B) := by
  refine conservation_S1 K T.frontier (fun j hj => ?_) T.sum_frontier_le
  have hjK : j ≤ K := (Finset.mem_Icc.1 hj).2
  have h := frontier_ge_of_ledger (u := numUnitHullSides X) (σ := faceExcess X)
    (ρ := returnExcess X) (Δ := lockingDefect X) (f₇ := faceCount X 7) (f₈ := faceCount X 8)
    (Q₉ := highExcess X) (Bsrc := B) (B₁ := 0) (B₂ := B) (B₃ := B)
    (by unfold lockingDefect; push_cast; ring) (T.conservation j hj)
    (by linarith [T.faceAbs_le hjK]) (T.cap_le j hjK) (T.lost_le j hjK)
  unfold stabilityDefect frontier
  linarith
end TokenLedger
end Erdos99
end
end FinitePropagation
section TokenProcess
open scoped BigOperators Real
open Filter Topology
noncomputable section
open Classical
namespace Erdos99
open Propagation
inductive TokenDest
  | face (F : Set ℂ)
  | cap
  | lost
structure TokenProcess (X : Finset Plane) where
  fin : (exceptionalFaces X).Finite
  start : Plane × Plane → TokenDest
  out : Set ℂ → TokenDest
namespace TokenProcess
variable {X : Finset Plane} (P : TokenProcess X)
def toFace (d : TokenDest) (F : Set ℂ) : ℕ := if d = .face F then 1 else 0
def toCap (d : TokenDest) : ℕ := if d = .cap then 1 else 0
def toLost (S : Finset (Set ℂ)) : TokenDest → ℕ
  | .face F => if F ∈ S then 0 else 1
  | .cap => 0
  | .lost => 1
lemma toFace_sum_add (S : Finset (Set ℂ)) (d : TokenDest) :
    ∑ F ∈ S, toFace d F + toCap d + toLost S d = 1 := by
  cases d with
  | face G =>
    by_cases hG : G ∈ S
    · rw [Finset.sum_eq_single_of_mem G hG (fun F _ hF => by
        simp [toFace, Ne.symm hF])]
      simp [toFace, toCap, toLost, hG]
    · rw [Finset.sum_eq_zero (fun F hF => by
        have : G ≠ F := fun h => hG (h ▸ hF)
        simp [toFace, this])]
      simp [toCap, toLost, hG]
  | cap => simp [toFace, toCap, toLost]
  | lost => simp [toFace, toCap, toLost]
def faceArr : ℕ → Set ℂ → ℕ
  | 0, _ => 0
  | j + 1, F => ∑ p ∈ unitHullSides X, toFace (P.start p) F +
      ∑ G ∈ P.fin.toFinset, toFace (P.out G) F * emitted (faceSize X G) (faceArr j G)
def capArr : ℕ → ℕ
  | 0 => 0
  | j + 1 => ∑ p ∈ unitHullSides X, toCap (P.start p) +
      ∑ G ∈ P.fin.toFinset, toCap (P.out G) * emitted (faceSize X G) (P.faceArr j G)
def lostArr : ℕ → ℕ
  | 0 => 0
  | j + 1 => ∑ p ∈ unitHullSides X, toLost P.fin.toFinset (P.start p) +
      ∑ G ∈ P.fin.toFinset, toLost P.fin.toFinset (P.out G) * emitted (faceSize X G) (P.faceArr j G)
lemma faceArr_zero (F : Set ℂ) : P.faceArr 0 F = 0 := rfl
lemma faceArr_mono (j : ℕ) (F : Set ℂ) : P.faceArr j F ≤ P.faceArr (j + 1) F := by
  induction j generalizing F with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    show _ + _ ≤ _ + _
    gcongr with G
    exact TokenLedger.emitted_mono _ (ih G)
lemma faceArr_mono' {i j : ℕ} (h : i ≤ j) (F : Set ℂ) : P.faceArr i F ≤ P.faceArr j F := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P.faceArr_mono _ F)
lemma capArr_mono (j : ℕ) : P.capArr j ≤ P.capArr (j + 1) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    show _ + _ ≤ _ + _
    gcongr with G
    exact TokenLedger.emitted_mono _ (P.faceArr_mono j G)
lemma lostArr_mono (j : ℕ) : P.lostArr j ≤ P.lostArr (j + 1) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    show _ + _ ≤ _ + _
    gcongr with G
    exact TokenLedger.emitted_mono _ (P.faceArr_mono j G)
lemma capArr_mono' {i j : ℕ} (h : i ≤ j) : P.capArr i ≤ P.capArr j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P.capArr_mono _)
lemma lostArr_mono' {i j : ℕ} (h : i ≤ j) : P.lostArr i ≤ P.lostArr j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P.lostArr_mono _)
lemma total_arrivals (j : ℕ) :
    ∑ F ∈ P.fin.toFinset, P.faceArr (j + 1) F + P.capArr (j + 1) + P.lostArr (j + 1) =
      numUnitHullSides X + ∑ G ∈ P.fin.toFinset, emitted (faceSize X G) (P.faceArr j G) := by
  set S := P.fin.toFinset
  have hsrc : ∑ F ∈ S, ∑ p ∈ unitHullSides X, toFace (P.start p) F +
      ∑ p ∈ unitHullSides X, toCap (P.start p) + ∑ p ∈ unitHullSides X, toLost S (P.start p) =
        numUnitHullSides X := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [toFace_sum_add, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have hem : ∑ F ∈ S, ∑ G ∈ S, toFace (P.out G) F * emitted (faceSize X G) (P.faceArr j G) +
      ∑ G ∈ S, toCap (P.out G) * emitted (faceSize X G) (P.faceArr j G) +
      ∑ G ∈ S, toLost S (P.out G) * emitted (faceSize X G) (P.faceArr j G) =
        ∑ G ∈ S, emitted (faceSize X G) (P.faceArr j G) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [← Finset.sum_mul, ← add_mul, ← add_mul, toFace_sum_add, one_mul]
  simp only [faceArr, capArr, lostArr, Finset.sum_add_distrib]
  rw [← hsrc, ← hem]
  ring
theorem conservation (j : ℕ) :
    (∑ F ∈ P.fin.toFinset, netAbsorbed (faceSize X F) (P.faceArr (j + 1) F)) +
        (P.capArr (j + 1) : ℝ) + P.lostArr (j + 1) +
        ∑ F ∈ P.fin.toFinset, ((emitted (faceSize X F) (P.faceArr (j + 1) F) : ℝ) -
          emitted (faceSize X F) (P.faceArr j F)) = numUnitHullSides X := by
  have h := P.total_arrivals j
  have hn : ∀ F, netAbsorbed (faceSize X F) (P.faceArr (j + 1) F) =
      (P.faceArr (j + 1) F : ℝ) - emitted (faceSize X F) (P.faceArr (j + 1) F) := fun F => by
    rw [← netAbsorbed_add_emitted (faceSize X F) (P.faceArr (j + 1) F)]; ring
  simp only [hn, Finset.sum_sub_distrib]
  have h' : (∑ F ∈ P.fin.toFinset, (P.faceArr (j + 1) F : ℝ)) + P.capArr (j + 1) +
      P.lostArr (j + 1) = numUnitHullSides X +
        ∑ G ∈ P.fin.toFinset, (emitted (faceSize X G) (P.faceArr j G) : ℝ) := by
    exact_mod_cast h
  linarith
def toLedger (K : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hface : ∀ F ∈ exceptionalFaces X, (P.faceArr K F : ℝ) ≤ markedCap (faceSize X F))
    (hcap : (P.capArr K : ℝ) ≤ 2 * (returnExcess X : ℝ) / 3 + B)
    (hlost : (P.lostArr K : ℝ) ≤ B) : TokenLedger X K B where
  fin := P.fin
  arr := P.faceArr
  arr_zero := P.faceArr_zero
  arr_mono := P.faceArr_mono
  arr_cap := hface
  capAbs j := P.capArr j
  cap_le j hj := le_trans (by exact_mod_cast P.capArr_mono' hj) hcap
  lost j := P.lostArr j
  lost_le j hj := le_trans (by exact_mod_cast P.lostArr_mono' hj) hlost
  conservation j hj := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    have := P.conservation i
    simp only [add_tsub_cancel_right]
    linarith
end TokenProcess
lemma markedCap_nonneg (k : ℕ) : 0 ≤ markedCap k := by
  unfold markedCap
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have : (9 : ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
    linarith
theorem exists_littleO_of_forall_eventually {α : Type*} (P : ℕ → α → Prop) (d : ℕ → ℝ)
    (Q : α → ℝ → Prop)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, P n x → Q x (η * d n)) :
    ∃ B : ℝ → ℝ, Tendsto (fun D => B D / D) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x, P n x → Q x (B (d n)) := by
  have h' : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ x, P n x → Q x (1 / ((m : ℝ) + 1) * d n) :=
    fun m => eventually_atTop.1 (h _ (by positivity))
  choose N hN using h'
  set good : ℝ → ℕ → Prop := fun D m => ∀ n < N m, d n < D
  set M : ℝ → ℕ := fun D => Nat.findGreatest (good D) ⌊D⌋₊
  refine ⟨fun D => 1 / ((M D : ℝ) + 1) * D, ?_, ?_⟩
  ·
    have hM : Tendsto M atTop atTop := by
      refine tendsto_atTop.2 (fun m => ?_)
      set C := ∑ n ∈ Finset.range (N m), |d n|
      filter_upwards [eventually_gt_atTop C, eventually_ge_atTop (m : ℝ)] with D hC hm
      refine Nat.le_findGreatest (Nat.le_floor hm) (fun n hn => ?_)
      have : |d n| ≤ C := Finset.single_le_sum (f := fun n => |d n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
      exact lt_of_le_of_lt ((le_abs_self _).trans this) hC
    have h1 : Tendsto (fun D => 1 / ((M D : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hM
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    field_simp
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn x hx
    by_cases h0 : M (d n) = 0
    · have := hN 0 n hn x hx
      simp only [h0]; simpa using this
    · have hg : good (d n) (M (d n)) := Nat.findGreatest_of_ne_zero rfl h0
      have hnN : N (M (d n)) ≤ n := by
        by_contra hlt
        exact lt_irrefl _ (hg n (by omega))
      exact hN _ n hnN x hx
end Erdos99
end
end TokenProcess
section FaceConvexity
open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology
noncomputable section
open Classical
namespace Erdos99
def FanCondition (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Prop :=
  ∀ y ∈ V, y ∉ extremePoints ℝ (convexHull ℝ (V : Set ℂ)) → ∀ ν : ℂ, ν ≠ 0 →
    ∃ y', s(y, y') ∈ E ∧ 0 < ((y' - y) / ν).im
lemma wc_affine (z w y p : ℂ) (l : ℝ) :
    wc z w (y + (l : ℂ) * (p - y)) = wc z w y + (l : ℂ) * (wc z w p - wc z w y) := by
  simp only [wc]; ring
lemma continuousAt_wc {z w : ℂ} (hzw : z ≠ w) (x : ℂ) :
    ContinuousAt (fun w' => wc z w' x) w := by
  unfold wc
  have hden : ContinuousAt (fun w' : ℂ => w' - z) w := continuousAt_id.sub continuousAt_const
  exact (continuousAt_const.mul (hden.inv₀ (sub_ne_zero.2 hzw.symm))).congr
    (Filter.Eventually.of_forall fun w' => (div_eq_mul_inv (x - z) (w' - z)).symm)
lemma mem_segment_of_wc {z w c : ℂ} (hzw : z ≠ w) (him : (wc z w c).im = 0)
    (h0 : 0 ≤ (wc z w c).re) (h1 : (wc z w c).re ≤ 1) : c ∈ segment ℝ z w := by
  rw [segment_eq_image']
  refine ⟨(wc z w c).re, ⟨h0, h1⟩, ?_⟩
  have e := eq_param hzw c
  have hr : wc z w c = ((wc z w c).re : ℂ) := Complex.ext (by simp) (by simp [him])
  show z + (wc z w c).re • (w - z) = c
  rw [Complex.real_smul]
  conv_rhs => rw [e, hr]
  ring
lemma cross_stable {z w y a b : ℂ} (hzw : z ≠ w) (hy : y ∈ openSegment ℝ z w)
    (ha : 0 < (wc z w a).im) (hb : (wc z w b).im < 0) :
    ∀ᶠ w' in 𝓝 w, (segment ℝ z w' ∩ (segment ℝ y a ∪ segment ℝ y b)).Nonempty := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hy
  have hyw : wc z w (s • z + r • w) = (r : ℂ) := by
    have : s • z + r • w = z + (w - z) * (r : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul, show (s : ℂ) = 1 - r by
        rw [← ofReal_one, ← hsr]; push_cast; ring]
      ring
    rw [this, wc_param hzw]
  set y := s • z + r • w with hydef
  set G : ℂ → ℂ → ℂ := fun w' x => wc z w' x
  have hG : ∀ x, ContinuousAt (fun w' => G w' x) w := fun x => continuousAt_wc hzw x
  set l1 : ℂ → ℝ := fun w' => (G w' y).im / ((G w' y).im - (G w' b).im)
  set l2 : ℂ → ℝ := fun w' => (G w' y).im / ((G w' y).im - (G w' a).im)
  set c1 : ℂ → ℂ := fun w' => y + (l1 w' : ℂ) * (b - y)
  set c2 : ℂ → ℂ := fun w' => y + (l2 w' : ℂ) * (a - y)
  have hGy : (G w y).im = 0 := by simp [G, hyw]
  have hGyre : (G w y).re = r := by simp [G, hyw]
  have hd1 : (G w y).im - (G w b).im ≠ 0 := by rw [hGy]; simp only [G]; linarith
  have hd2 : (G w y).im - (G w a).im ≠ 0 := by rw [hGy]; simp only [G]; linarith
  have hcl1 : ContinuousAt l1 w :=
    (continuous_im.continuousAt.comp (hG y)).div
      ((continuous_im.continuousAt.comp (hG y)).sub (continuous_im.continuousAt.comp (hG b))) hd1
  have hcl2 : ContinuousAt l2 w :=
    (continuous_im.continuousAt.comp (hG y)).div
      ((continuous_im.continuousAt.comp (hG y)).sub (continuous_im.continuousAt.comp (hG a))) hd2
  have hl1w : l1 w = 0 := by simp only [l1]; rw [hGy, zero_div]
  have hl2w : l2 w = 0 := by simp only [l2]; rw [hGy, zero_div]
  set m1 : ℂ → ℝ := fun w' => ((G w' y) + (l1 w' : ℂ) * (G w' b - G w' y)).re
  set m2 : ℂ → ℝ := fun w' => ((G w' y) + (l2 w' : ℂ) * (G w' a - G w' y)).re
  have hcm1 : ContinuousAt m1 w := by
    refine continuous_re.continuousAt.comp ?_
    exact (hG y).add ((continuous_ofReal.continuousAt.comp hcl1).mul ((hG b).sub (hG y)))
  have hcm2 : ContinuousAt m2 w := by
    refine continuous_re.continuousAt.comp ?_
    exact (hG y).add ((continuous_ofReal.continuousAt.comp hcl2).mul ((hG a).sub (hG y)))
  have hm1w : m1 w = r := by simp only [m1]; rw [hl1w]; simp [hGyre]
  have hm2w : m2 w = r := by simp only [m2]; rw [hl2w]; simp [hGyre]
  have hr1 : r < 1 := by linarith
  have e1 : ∀ᶠ w' in 𝓝 w, 0 < (G w' a).im :=
    (continuous_im.continuousAt.comp (hG a)).eventually (lt_mem_nhds ha)
  have e2 : ∀ᶠ w' in 𝓝 w, (G w' b).im < 0 :=
    (continuous_im.continuousAt.comp (hG b)).eventually (gt_mem_nhds hb)
  have e3 : ∀ᶠ w' in 𝓝 w, 0 < m1 w' ∧ m1 w' < 1 := by
    have := hcm1.eventually (Ioo_mem_nhds (show 0 < m1 w by rw [hm1w]; exact hr)
      (show m1 w < 1 by rw [hm1w]; exact hr1))
    exact this.mono fun _ h => h
  have e4 : ∀ᶠ w' in 𝓝 w, 0 < m2 w' ∧ m2 w' < 1 := by
    have := hcm2.eventually (Ioo_mem_nhds (show 0 < m2 w by rw [hm2w]; exact hr)
      (show m2 w < 1 by rw [hm2w]; exact hr1))
    exact this.mono fun _ h => h
  have e5 : ∀ᶠ w' in 𝓝 w, w' ≠ z := (continuousAt_id.eventually_ne hzw.symm)
  filter_upwards [e1, e2, e3, e4, e5] with w' h1 h2 h3 h4 h5
  have hzw' : z ≠ w' := h5.symm
  rcases le_or_gt 0 (G w' y).im with hN | hN
  ·
    refine ⟨c1 w', ?_, Or.inr ?_⟩
    · have hwc : wc z w' (c1 w') = G w' y + (l1 w' : ℂ) * (G w' b - G w' y) := wc_affine _ _ _ _ _
      have hden : 0 < (G w' y).im - (G w' b).im := by linarith
      refine mem_segment_of_wc hzw' ?_ ?_ ?_
      · rw [hwc]
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im, l1]
        have := hden.ne'
        field_simp
        ring
      · rw [hwc]; exact h3.1.le
      · rw [hwc]; exact h3.2.le
    · have hden : 0 < (G w' y).im - (G w' b).im := by linarith
      have hl0 : 0 ≤ l1 w' := div_nonneg hN hden.le
      have hl1 : l1 w' ≤ 1 := by
        rw [div_le_one hden]; linarith
      rw [segment_eq_image']
      exact ⟨l1 w', ⟨hl0, hl1⟩, by simp only [c1, Complex.real_smul]⟩
  ·
    refine ⟨c2 w', ?_, Or.inl ?_⟩
    · have hwc : wc z w' (c2 w') = G w' y + (l2 w' : ℂ) * (G w' a - G w' y) := wc_affine _ _ _ _ _
      have hden : (G w' y).im - (G w' a).im < 0 := by linarith
      refine mem_segment_of_wc hzw' ?_ ?_ ?_
      · rw [hwc]
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im, l2]
        have := hden.ne
        field_simp
        ring
      · rw [hwc]; exact h4.1.le
      · rw [hwc]; exact h4.2.le
    · have hden : (G w' y).im - (G w' a).im < 0 := by linarith
      have hl0 : 0 ≤ l2 w' := div_nonneg_of_nonpos hN.le hden.le
      have hl1 : l2 w' ≤ 1 := by
        rw [div_le_one_of_neg hden]; linarith
      rw [segment_eq_image']
      exact ⟨l2 w', ⟨hl0, hl1⟩, by simp only [c2, Complex.real_smul]⟩
lemma clm_C (f : ℂ →L[ℝ] ℝ) (z : ℂ) : f z = z.re * f 1 + z.im * f I := by
  have e : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
section Vis
variable {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
lemma drawing_subset_hull (hP : IsPlaneGraph V E) :
    drawing V E ⊆ convexHull ℝ (V : Set ℂ) := by
  rintro z (hz | hz)
  · exact subset_convexHull ℝ _ hz
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    induction e using Sym2.ind with
    | _ p q =>
    rw [edgeSeg_mk] at hze
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (hP.mem_V _ he p (Sym2.mem_mk_left _ _)))
      (subset_convexHull ℝ _ (hP.mem_V _ he q (Sym2.mem_mk_right _ _))) hze
lemma face_eq_component {F : Set ℂ} (hF : F ∈ faces V E) {z : ℂ} (hz : z ∈ F) :
    F = connectedComponentIn (drawing V E)ᶜ z := by
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hF
  exact (connectedComponentIn_eq hz)
lemma face_subset_compl {F : Set ℂ} (hF : F ∈ faces V E) : F ⊆ (drawing V E)ᶜ := by
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hF
  exact connectedComponentIn_subset _ _
lemma subset_face {F : Set ℂ} (hF : F ∈ faces V E) {S : Set ℂ} (hS : IsPreconnected S)
    (hSD : S ⊆ (drawing V E)ᶜ) {z : ℂ} (hzS : z ∈ S) (hzF : z ∈ F) : S ⊆ F := by
  rw [face_eq_component hF hzF]
  exact hS.subset_connectedComponentIn hzS hSD
lemma closure_face_diff {F : Set ℂ} (hF : F ∈ faces V E) {z : ℂ} (hz : z ∈ closure F)
    (hzF : z ∉ F) : z ∈ drawing V E := by
  by_contra hD
  obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hF
  exact hzF (mem_face_of_mem_closure (isClosed_drawing V E).isOpen_compl hz hD)
lemma boundedFace_subset_hull (hP : IsPlaneGraph V E) {F : Set ℂ} (hF : F ∈ faces V E)
    (hb : Bornology.IsBounded F) : F ⊆ convexHull ℝ (V : Set ℂ) := by
  intro z hzF
  by_contra hzK
  obtain ⟨f, u, hfz, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (V.finite_toSet.isClosed_convexHull ℝ) hzK
  set d : ℂ := -((f 1 : ℂ) + (f I : ℂ) * I)
  have hfd : f d = -((f 1) ^ 2 + (f I) ^ 2) := by
    rw [clm_C f d]; simp [d]; ring
  have hray : ∀ t : ℝ, 0 ≤ t → z + t • d ∉ convexHull ℝ (V : Set ℂ) := by
    intro t ht hK
    have h1 := hfK _ hK
    rw [map_add, map_smul, hfd, smul_eq_mul] at h1
    nlinarith [sq_nonneg (f 1), sq_nonneg (f I)]
  have hS : IsPreconnected ((fun t : ℝ => z + t • d) '' Set.Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hsub := subset_face hF hS (by
      rintro _ ⟨t, ht, rfl⟩ hD
      exact hray t ht (drawing_subset_hull hP hD)) ⟨0, Set.self_mem_Ici, by simp⟩ hzF
  have hd : d ≠ 0 := by
    intro h0
    have : f d = 0 := by rw [h0, map_zero]
    rw [hfd] at this
    have h1 : f 1 = 0 := by nlinarith [sq_nonneg (f 1), sq_nonneg (f I)]
    have h2 : f I = 0 := by nlinarith [sq_nonneg (f 1), sq_nonneg (f I)]
    have hf0 : ∀ x, f x = 0 := fun x => by rw [clm_C f x, h1, h2]; ring
    rcases (convexHull ℝ (V : Set ℂ)).eq_empty_or_nonempty with hne | ⟨v, hv⟩
    · have hDe : drawing V E = ∅ := Set.subset_eq_empty (drawing_subset_hull hP) hne
      have hFu : F = Set.univ := by
        rw [face_eq_component hF hzF, hDe, Set.compl_empty, connectedComponentIn_univ,
          PreconnectedSpace.connectedComponent_eq_univ]
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have := hR (hFu ▸ Set.mem_univ ((|R| + 1 : ℝ) : ℂ))
      rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at this
      linarith [le_abs_self R]
    · have := hfK v hv
      rw [hf0 v] at this
      rw [hf0 z] at hfz
      linarith
  obtain ⟨R, hR⟩ := hb.subset_closedBall z
  have hmem := hsub ⟨(|R| + 1) / ‖d‖, Set.mem_Ici.2 (by positivity), rfl⟩
  have := hR hmem
  rw [Metric.mem_closedBall, dist_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd)] at this
  linarith [le_abs_self R]
end Vis
section Vis2
variable {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
lemma mem_openSegment_of_ne' {a b z : ℂ} (hz : z ∈ segment ℝ a b) (ha : z ≠ a) (hb : z ≠ b) :
    z ∈ openSegment ℝ a b := by
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with h1 | h1 | h1
  · exact absurd h1 ha
  · exact absurd h1 hb
  · exact h1
lemma mem_segment_line (z d : ℂ) {a b t : ℝ} (ht : t ∈ Set.uIcc a b) :
    z + t • d ∈ segment ℝ (z + a • d) (z + b • d) := by
  have h := image_segment ℝ (AffineMap.lineMap z (z + d) : ℝ →ᵃ[ℝ] ℂ) a b
  have e : ∀ τ : ℝ, (AffineMap.lineMap z (z + d) : ℝ →ᵃ[ℝ] ℂ) τ = z + τ • d := by
    intro τ; rw [AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add]; ring
  rw [e, e] at h
  rw [← h, segment_eq_uIcc]
  exact ⟨t, ht, e t⟩
lemma im_wc_of_real {z w y a : ℂ} (hy : (wc z w y).im = 0) :
    (wc z w a).im = ((a - y) / (w - z)).im := by
  have := wc_sub (a := z) (b := w) a y
  rw [← this, sub_im, hy, sub_zero]
lemma isOpen_vis (z : ℂ) : IsOpen {w' : ℂ | Disjoint (segment ℝ z w') (drawing V E)} := by
  have hc : Continuous fun p : ℂ × ℝ => z + p.2 • (p.1 - z) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hopen : IsOpen ((fun p : ℂ × ℝ => z + p.2 • (p.1 - z)) ⁻¹' (drawing V E)ᶜ) :=
    (isClosed_drawing V E).isOpen_compl.preimage hc
  rw [isOpen_iff_eventually]
  intro w hw
  have hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ p : ℂ × ℝ in 𝓝 (w, t),
      (fun (w' : ℂ) (s : ℝ) => z + s • (w' - z) ∉ drawing V E) p.1 p.2 := by
    intro t ht
    have hmem : (w, t) ∈ (fun p : ℂ × ℝ => z + p.2 • (p.1 - z)) ⁻¹' (drawing V E)ᶜ := by
      intro hD
      refine Set.disjoint_left.1 hw ?_ hD
      rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
    exact hopen.mem_nhds hmem
  filter_upwards [(isCompact_Icc (a := (0:ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun (w' : ℂ) (s : ℝ) => z + s • (w' - z) ∉ drawing V E) hP] with w' hw'
  rw [Set.disjoint_left]
  intro p hp hpD
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  exact hw' t ht hpD
lemma vis_closed (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {z w : ℂ}
    (hz : z ∉ drawing V E) (hw : w ∉ drawing V E) (hzK : z ∈ convexHull ℝ (V : Set ℂ))
    (hwK : w ∈ convexHull ℝ (V : Set ℂ))
    (hcl : w ∈ closure {w' : ℂ | Disjoint (segment ℝ z w') (drawing V E)}) :
    Disjoint (segment ℝ z w) (drawing V E) := by
  by_contra hmeet
  have hzw : z ≠ w := by
    rintro rfl; apply hmeet; rw [segment_same, Set.disjoint_singleton_left]; exact hz
  set D := drawing V E with hDdef
  set T := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ z + t • (w - z) ∈ D}
  have hTne : T.Nonempty := by
    rw [Set.not_disjoint_iff] at hmeet
    obtain ⟨p, hp, hpD⟩ := hmeet
    rw [segment_eq_image'] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨t, ht, hpD⟩
  have hTc : IsClosed T :=
    isClosed_Icc.inter ((isClosed_drawing V E).preimage (by fun_prop))
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set t0 := sInf T
  have ht0 : t0 ∈ T := hTc.csInf_mem hTne hTb
  have hmin : ∀ t : ℝ, 0 ≤ t → t < t0 → z + t • (w - z) ∉ D := fun t h0 hlt hD =>
    (not_le.2 hlt) (csInf_le hTb ⟨⟨h0, by linarith [ht0.1.2]⟩, hD⟩)
  set y := z + t0 • (w - z) with hydef
  have hyD : y ∈ D := ht0.2
  have ht00 : t0 ≠ 0 := by
    intro h; apply hz; have := hyD; rw [hydef, h, zero_smul, add_zero] at this; exact this
  have ht01 : t0 ≠ 1 := by
    intro h; apply hw; have := hyD; rw [hydef, h, one_smul, add_sub_cancel] at this; exact this
  have hy : y ∈ openSegment ℝ z w := by
    rw [openSegment_eq_image']
    exact ⟨t0, ⟨lt_of_le_of_ne ht0.1.1 (Ne.symm ht00), lt_of_le_of_ne ht0.1.2 ht01⟩, rfl⟩
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
  have hwcy : wc z w y = t0 := by
    rw [hydef, wc, Complex.real_smul, add_sub_cancel_left, mul_div_assoc, div_self hwz, mul_one]
  have hwcy0 : (wc z w y).im = 0 := by rw [hwcy]; simp
  have hseg : ∀ e ∈ E, edgeSeg e ⊆ D := fun e he x hx => Or.inr (Set.mem_iUnion₂.2 ⟨e, he, hx⟩)
  have key : ∃ a b : ℂ, 0 < (wc z w a).im ∧ (wc z w b).im < 0 ∧ segment ℝ y a ⊆ D ∧
      segment ℝ y b ⊆ D := by
    by_cases hyV : y ∈ V
    · by_cases hext : y ∈ extremePoints ℝ (convexHull ℝ (V : Set ℂ))
      · exfalso
        have := ((mem_extremePoints.1 hext).2 z hzK w hwK hy).1
        exact hz (this ▸ hyD)
      · obtain ⟨y1, he1, h1⟩ := hfan y hyV hext (w - z) hwz
        obtain ⟨y2, he2, h2⟩ := hfan y hyV hext (-(w - z)) (neg_ne_zero.2 hwz)
        refine ⟨y1, y2, ?_, ?_, hseg _ he1, hseg _ he2⟩
        · rw [im_wc_of_real hwcy0]; exact h1
        · rw [im_wc_of_real hwcy0]
          rw [div_neg, neg_im] at h2
          linarith
    · have hyE : y ∈ ⋃ e ∈ E, edgeSeg e := by
        rcases hyD with h | h
        · exact absurd h hyV
        · exact h
      obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
      induction e using Sym2.ind with
      | _ p q =>
      have hp := hP.mem_V _ he p (Sym2.mem_mk_left _ _)
      have hq := hP.mem_V _ he q (Sym2.mem_mk_right _ _)
      rw [edgeSeg_mk] at hye
      have hyo : y ∈ openSegment ℝ p q :=
        mem_openSegment_of_ne' hye (fun h => hyV (h ▸ hp)) (fun h => hyV (h ▸ hq))
      obtain ⟨s, r, hs, hr, hsr, hyeq⟩ := hyo
      have hcomb := wc_combo (a := z) (b := w) p q s r hsr
      replace hwcy0 : (wc z w (s • p + r • q)).im = 0 := by rw [hyeq]; exact hwcy0
      rw [hcomb] at hwcy0
      simp only [add_im, im_ofReal_mul] at hwcy0
      have hpq : segment ℝ y p ⊆ D := fun x hx => hseg _ he
        ((convex_segment p q).segment_subset hye (left_mem_segment ℝ p q) hx)
      have hqq : segment ℝ y q ⊆ D := fun x hx => hseg _ he
        ((convex_segment p q).segment_subset hye (right_mem_segment ℝ p q) hx)
      rcases lt_trichotomy (wc z w p).im 0 with hA | hA | hA
      · refine ⟨q, p, ?_, hA, hqq, hpq⟩
        nlinarith
      · exfalso
        have hB : (wc z w q).im = 0 := by
          rw [hA, mul_zero, zero_add] at hwcy0
          rcases mul_eq_zero.1 hwcy0 with h | h
          · linarith
          · exact h
        set tp := (wc z w p).re
        set tq := (wc z w q).re
        have hpe : p = z + tp • (w - z) := by
          have e1 := eq_param hzw p
          have hr' : wc z w p = (tp : ℂ) := Complex.ext (by simp [tp]) (by simp [hA])
          rw [Complex.real_smul]; conv_lhs => rw [e1, hr']
          ring
        have hqe : q = z + tq • (w - z) := by
          have e1 := eq_param hzw q
          have hr' : wc z w q = (tq : ℂ) := Complex.ext (by simp [tq]) (by simp [hB])
          rw [Complex.real_smul]; conv_lhs => rw [e1, hr']
          ring
        have ht0e : t0 = s * tp + r * tq := by
          have := congrArg Complex.re (hcomb.symm.trans (congrArg (wc z w) hyeq))
          rw [hwcy] at this
          simp only [add_re, re_ofReal_mul, ofReal_re] at this
          linarith
        have hne : tp ≠ tq := by
          intro h
          have : p = q := by rw [hpe, hqe, h]
          rw [this, segment_same] at hye
          exact hyV (hye ▸ hq)
        have hsp : s * tp + r * tp = tp := by rw [← add_mul, hsr, one_mul]
        have hsq : s * tq + r * tq = tq := by rw [← add_mul, hsr, one_mul]
        have hmn : min tp tq < t0 := by
          rcases lt_or_gt_of_ne hne with h | h
          · rw [min_eq_left h.le]; nlinarith [mul_pos hr (sub_pos.2 h)]
          · rw [min_eq_right h.le]; nlinarith [mul_pos hs (sub_pos.2 h)]
        have hmx : t0 < max tp tq := by
          rcases lt_or_gt_of_ne hne with h | h
          · rw [max_eq_right h.le]; nlinarith [mul_pos hs (sub_pos.2 h)]
          · rw [max_eq_left h.le]; nlinarith [mul_pos hr (sub_pos.2 h)]
        have ht0pos : 0 < t0 := lt_of_le_of_ne ht0.1.1 (Ne.symm ht00)
        set t := max (min tp tq) (t0 / 2)
        have ht1 : 0 ≤ t := le_trans (by linarith) (le_max_right _ _)
        have ht2 : t < t0 := max_lt hmn (by linarith)
        have ht3 : t ∈ Set.uIcc tp tq := by
          rw [Set.uIcc, Set.mem_Icc]
          exact ⟨le_max_left _ _, (ht2.trans hmx).le⟩
        refine hmin t ht1 ht2 (hseg _ he ?_)
        rw [edgeSeg_mk, hpe, hqe]
        exact mem_segment_line z (w - z) ht3
      · refine ⟨p, q, hA, ?_, hpq, hqq⟩
        nlinarith
  obtain ⟨a, b, ha, hb, hya, hyb⟩ := key
  have hev := cross_stable hzw hy ha hb
  obtain ⟨w', hw'1, hw'2⟩ := mem_closure_iff_nhds.1 hcl _ hev
  obtain ⟨c, hc1, hc2⟩ := hw'1
  exact Set.disjoint_left.1 hw'2 hc1 (hc2.elim (fun h => hya h) (fun h => hyb h))
theorem boundedFace_convex (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {F : Set ℂ}
    (hF : F ∈ faces V E) (hb : Bornology.IsBounded F) : Convex ℝ F := by
  rw [convex_iff_segment_subset]
  intro z hzF w hwF
  have hFD := face_subset_compl hF
  have hFK := boundedFace_subset_hull hP hF hb
  set Vis := {w' : ℂ | Disjoint (segment ℝ z w') (drawing V E)}
  have hsub : F ⊆ Vis := by
    refine (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_vis z)
      ?_ ?_ : connectedComponentIn (drawing V E)ᶜ z ⊆ Vis) |>.trans' ?_
    · refine ⟨z, mem_connectedComponentIn (hFD hzF), ?_⟩
      show Disjoint (segment ℝ z z) _
      rw [segment_same, Set.disjoint_singleton_left]; exact hFD hzF
    · rintro x ⟨hx1, hx2⟩
      exact vis_closed hP hfan (hFD hzF) (connectedComponentIn_subset _ _ hx2) (hFK hzF)
        (hFK ((face_eq_component hF hzF).symm ▸ hx2)) hx1
    · rw [← face_eq_component hF hzF]
  have hvis : Disjoint (segment ℝ z w) (drawing V E) := hsub hwF
  exact subset_face hF (convex_segment z w).isPreconnected
    (fun x hx hxD => Set.disjoint_left.1 hvis hx hxD) (left_mem_segment ℝ z w) hzF
end Vis2
end Erdos99
end
end FaceConvexity
section FacePolygon
open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology
noncomputable section
open Classical
namespace Erdos99
def IsCSide (S : Finset ℂ) (a b : ℂ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∀ c ∈ S, 0 ≤ (wc a b c).im
def cSides (S : Finset ℂ) : Finset (Sym2 ℂ) :=
  ((S ×ˢ S).filter (fun p => IsCSide S p.1 p.2)).image (fun p => s(p.1, p.2))
lemma mem_openSegment_wc {a b m : ℂ} (hab : a ≠ b) (hm : m ∈ openSegment ℝ a b) :
    (wc a b m).im = 0 ∧ 0 < (wc a b m).re ∧ (wc a b m).re < 1 := by
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hm
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h1 : wc a b a = 0 := by simp [wc]
  have h2 : wc a b b = 1 := by simp [wc, div_self hne]
  rw [wc_combo a b s r hsr, h1, h2]
  refine ⟨by simp, by simp [hr], by simp; linarith⟩
lemma wc_ne_of_im_pos {a b c : ℂ} (h : 0 < (wc a b c).im) : a ≠ b := by
  rintro rfl
  simp [wc] at h
lemma continuous_wc (a b : ℂ) : Continuous (wc a b) := by
  unfold wc
  exact (continuous_id.sub continuous_const).div_const _
lemma convex_wc_im_nonneg (a b : ℂ) : Convex ℝ {z : ℂ | 0 ≤ (wc a b z).im} := by
  intro x hx y hy s t hs ht hst
  show 0 ≤ (wc a b (s • x + t • y)).im
  rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul]
  have hx' : 0 ≤ (wc a b x).im := hx
  have hy' : 0 ≤ (wc a b y).im := hy
  positivity
lemma halfdisc {F : Set ℂ} (hFc : Convex ℝ F) (hFo : IsOpen F) {a b c m : ℂ}
    (ha : a ∈ closure F) (hb : b ∈ closure F) (hc : c ∈ F) (hm : m ∈ openSegment ℝ a b)
    (hcpos : 0 < (wc a b c).im) : ∀ᶠ z in 𝓝 m, 0 < (wc a b z).im → z ∈ F := by
  have hab := wc_ne_of_im_pos hcpos
  obtain ⟨hm0, hm1, hm2⟩ := mem_openSegment_wc hab hm
  set γ := wc a b c with hγdef
  have hcont := continuous_wc a b
  set t : ℂ → ℝ := fun z => (wc a b z).im / γ.im with htdef
  set ω : ℂ → ℝ := fun z => ((wc a b z).re - t z * γ.re) / (1 - t z) with hωdef
  have ht : Continuous t := (continuous_im.comp hcont).div_const _
  have htm : t m = 0 := by simp [t, hm0]
  have hωc : ContinuousAt ω m := by
    have hnum : ContinuousAt (fun z => (wc a b z).re - t z * γ.re) m :=
      ((continuous_re.comp hcont).sub (ht.mul continuous_const)).continuousAt
    have hden : ContinuousAt (fun z => 1 - t z) m := (continuous_const.sub ht).continuousAt
    have hne : 1 - t m ≠ 0 := by rw [htm]; norm_num
    exact (hnum.mul (hden.inv₀ hne)).congr
      (Filter.Eventually.of_forall fun z => (div_eq_mul_inv _ _).symm)
  have hωm : ω m = (wc a b m).re := by simp [ω, htm]
  have h1 : ∀ᶠ z in 𝓝 m, t z < 1 :=
    ht.continuousAt.eventually (gt_mem_nhds (by rw [htm]; norm_num))
  have h2 : ∀ᶠ z in 𝓝 m, ω z ∈ Ioo (0 : ℝ) 1 :=
    hωc.eventually (Ioo_mem_nhds (by rw [hωm]; exact hm1) (by rw [hωm]; exact hm2))
  filter_upwards [h1, h2] with z hz1 hz2 hzpos
  have htpos : 0 < t z := div_pos hzpos hcpos
  set w := a + (ω z : ℂ) * (b - a) with hwdef
  have hw : w ∈ closure F := by
    have hseg : segment ℝ a b ⊆ closure F := hFc.closure.segment_subset ha hb
    apply hseg
    rw [segment_eq_image']
    exact ⟨ω z, Ioo_subset_Icc_self hz2, by beta_reduce; rw [hwdef, Complex.real_smul]⟩
  have h1t : (1 - t z) ≠ 0 := by linarith
  have hwz : wc a b z = (t z : ℂ) * γ + ((1 - t z : ℝ) : ℂ) * (ω z : ℂ) := by
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hωdef]
      field_simp
      ring
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero, htdef]
      field_simp
  have hz : z = (t z) • c + (1 - t z) • w := by
    have e1 := eq_param hab z
    have e2 := eq_param hab c
    rw [← hγdef] at e2
    calc z = a + (b - a) * wc a b z := e1
      _ = a + (b - a) * ((t z : ℂ) * γ + ((1 - t z : ℝ) : ℂ) * (ω z : ℂ)) := by rw [hwz]
      _ = t z • c + (1 - t z) • w := by
        rw [Complex.real_smul, Complex.real_smul, hwdef, e2]; push_cast; ring
  rw [hz]
  have hcI : c ∈ interior F := by rwa [hFo.interior_eq]
  have := hFc.combo_interior_closure_mem_interior hcI hw htpos (sub_nonneg.2 hz1.le)
    (add_sub_cancel _ _)
  rwa [hFo.interior_eq] at this
lemma exists_off_line {F : Set ℂ} (hFo : IsOpen F) (hFne : F.Nonempty) {a b : ℂ} (hab : a ≠ b) :
    ∃ c ∈ F, (wc a b c).im ≠ 0 := by
  obtain ⟨c0, hc0⟩ := hFne
  by_cases h : (wc a b c0).im = 0
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFo c0 hc0
    have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hne
    set δ : ℝ := ε / (2 * ‖b - a‖)
    have hδ : 0 < δ := by positivity
    refine ⟨c0 + (δ : ℂ) * I * (b - a), hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have : δ * ‖b - a‖ = ε / 2 := by simp only [δ]; field_simp
      rw [this]; linarith
    · have : wc a b (c0 + (δ : ℂ) * I * (b - a)) = wc a b c0 + (δ : ℂ) * I := by
        simp only [wc]; field_simp; ring
      rw [this, add_im, h]
      simp [hδ.ne']
  · exact ⟨c0, hc0, h⟩
lemma side_pos {S : Finset ℂ} {a b : ℂ} (hs : IsCSide S a b) {c : ℂ}
    (hc : c ∈ interior (convexHull ℝ (S : Set ℂ))) : 0 < (wc a b c).im := by
  have hab := hs.2.2.1
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ {z : ℂ | 0 ≤ (wc a b z).im} :=
    convexHull_min (fun z hz => hs.2.2.2 z hz) (convex_wc_im_nonneg a b)
  have h0 : 0 ≤ (wc a b c).im := hsub (interior_subset hc)
  rcases h0.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hne
  set δ : ℝ := ε / (2 * ‖b - a‖)
  have hδ : 0 < δ := by positivity
  have hmem : c - (δ : ℂ) * I * (b - a) ∈ interior (convexHull ℝ (S : Set ℂ)) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have : δ * ‖b - a‖ = ε / 2 := by simp only [δ]; field_simp
    rw [this]; linarith
  have := hsub (interior_subset hmem)
  have e : wc a b (c - (δ : ℂ) * I * (b - a)) = wc a b c - (δ : ℂ) * I := by
    simp only [wc]; field_simp; ring
  simp only [Set.mem_setOf_eq, e, sub_im, ← h] at this
  simp at this
  linarith
lemma exists_side_of_frontier {S : Finset ℂ} (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    {m : ℂ} (hm : m ∈ convexHull ℝ (S : Set ℂ)) (hmi : m ∉ interior (convexHull ℝ (S : Set ℂ)))
    (hmS : m ∉ S) : ∃ a b, IsCSide S a b ∧ m ∈ openSegment ℝ a b := by
  set K := convexHull ℝ (S : Set ℂ) with hKdef
  have hKcl : IsClosed K := S.finite_toSet.isCompact_convexHull ℝ |>.isClosed
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hmi
  have hKsub : K ⊆ closure (interior K) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint,
      hKcl.closure_eq]
  have hle : ∀ z ∈ K, f z ≤ f m := by
    intro z hz
    have : z ∈ closure {y | f y ≤ f m} := closure_mono (fun y hy => (hf y hy).le) (hKsub hz)
    rwa [(isClosed_le f.continuous continuous_const).closure_eq] at this
  obtain ⟨g, hg⟩ := hint
  have hfg := hf g hg
  set u : ℂ := ⟨f 1, f I⟩ with hudef
  have hfu : ∀ z, f z = ((starRingEnd ℂ) u * z).re := by
    intro z; rw [clm_C]; simp [u]; ring
  have hu : u ≠ 0 := by
    intro h; rw [hfu, hfu, h] at hfg; simp at hfg
  set d := I * u with hddef
  have hd : d ≠ 0 := mul_ne_zero I_ne_zero hu
  have hnu : 0 < normSq u := normSq_pos.2 hu
  have hdiv : ∀ z, (z / d).im = -(f z) / normSq u := by
    intro z
    rw [hfu, div_im, hddef]
    simp only [normSq_mul, normSq_I, one_mul, mul_re, mul_im, I_re, I_im, conj_re, conj_im]
    ring
  obtain ⟨w, hw0, hw1, hwm⟩ := Finset.mem_convexHull'.1 hm
  have hfS : ∀ y ∈ S, f y ≤ f m := fun y hy => hle y (subset_convexHull ℝ _ hy)
  have hfm : f m = ∑ y ∈ S, w y * f y := by
    rw [← hwm, map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
  have hsum0 : ∑ y ∈ S, w y * (f m - f y) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hfm, sub_self]
  have hwz : ∀ y ∈ S, f y ≠ f m → w y = 0 := by
    intro y hy hne
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => mul_nonneg (hw0 y hy)
      (sub_nonneg.2 (hfS y hy)))).1 hsum0 y hy
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (by linarith) hne
  set T := S.filter (fun y => f y = f m) with hTdef
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ y ∈ S, w y = 0 := Finset.sum_eq_zero (fun y hy => hwz y hy (fun he => by
      have : y ∈ T := Finset.mem_filter.2 ⟨hy, he⟩
      rw [h] at this; simp at this))
    linarith
  set σ : ℂ → ℝ := fun y => ((y - m) / d).re with hσdef
  obtain ⟨a, haT, hamin⟩ := T.exists_min_image σ hTne
  obtain ⟨b, hbT, hbmax⟩ := T.exists_max_image σ hTne
  have hsumσ : ∑ y ∈ S, w y * σ y = 0 := by
    have h1 : ∑ y ∈ S, w y • ((y - m) / d) = 0 := by
      have : ∑ y ∈ S, w y • ((y - m) / d) = (∑ y ∈ S, w y • y - (∑ y ∈ S, w y) • m) / d := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← smul_sub, smul_div_assoc]
      rw [this, hwm, hw1, one_smul, sub_self, zero_div]
    have h2 := congrArg Complex.re h1
    simpa [σ, Complex.real_smul, Complex.re_sum] using h2
  have hσa : σ a ≤ 0 := by
    have h := Finset.sum_nonneg (s := S) (f := fun y => w y * (σ y - σ a)) (fun y hy => by
      by_cases hyT : f y = f m
      · exact mul_nonneg (hw0 y hy) (sub_nonneg.2 (hamin y (Finset.mem_filter.2 ⟨hy, hyT⟩)))
      · rw [hwz y hy hyT, zero_mul])
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hsumσ] at h
    linarith
  have hσb : 0 ≤ σ b := by
    have h := Finset.sum_nonneg (s := S) (f := fun y => w y * (σ b - σ y)) (fun y hy => by
      by_cases hyT : f y = f m
      · exact mul_nonneg (hw0 y hy) (sub_nonneg.2 (hbmax y (Finset.mem_filter.2 ⟨hy, hyT⟩)))
      · rw [hwz y hy hyT, zero_mul])
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hsumσ] at h
    linarith
  have hline : ∀ y ∈ T, y = m + (σ y : ℂ) * d := by
    intro y hy
    have hfy : f y = f m := (Finset.mem_filter.1 hy).2
    have him : ((y - m) / d).im = 0 := by
      rw [hdiv, map_sub, hfy, sub_self, neg_zero, zero_div]
    have : (y - m) / d = (σ y : ℂ) := Complex.ext (by simp [σ]) (by simp [him])
    rw [← this]; field_simp; ring
  have haS := (Finset.mem_filter.1 haT).1
  have hbS := (Finset.mem_filter.1 hbT).1
  have hfa : f a = f m := (Finset.mem_filter.1 haT).2
  have ea := hline a haT
  have eb := hline b hbT
  generalize σ a = α at ea hσa
  generalize σ b = β at eb hσb
  have hα : α < 0 := by
    rcases hσa.lt_or_eq with h | h
    · exact h
    · exfalso; apply hmS; rw [h] at ea; simp at ea; rw [← ea]; exact haS
  have hβ : 0 < β := by
    rcases hσb.lt_or_eq with h | h
    · exact h
    · exfalso; apply hmS; rw [← h] at eb; simp at eb; rw [← eb]; exact hbS
  have hfd : f d = 0 := by
    rw [hfu, hddef]; simp [mul_re, mul_im, conj_re, conj_im]; ring
  have hβα' : β - α ≠ 0 := by linarith
  have hβα : ((β - α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβα'
  refine ⟨a, b, ⟨haS, hbS, ?_, ?_⟩, ?_⟩
  · intro h
    rw [ea, eb] at h
    have : (α : ℂ) = β := mul_right_cancel₀ hd (add_left_cancel h)
    have : α = β := by exact_mod_cast this
    linarith
  · intro c hc
    have hba : b - a = ((β - α : ℝ) : ℂ) * d := by rw [ea, eb]; push_cast; ring
    rw [wc, hba, div_mul_eq_div_div_swap, Complex.div_ofReal_im, hdiv, map_sub, hfa]
    apply div_nonneg (div_nonneg _ hnu.le) (by linarith)
    linarith [hfS c hc]
  · refine ⟨β / (β - α), -α / (β - α), div_pos hβ (by linarith),
      div_pos (by linarith) (by linarith), by field_simp; ring, ?_⟩
    rw [Complex.real_smul, Complex.real_smul, ea, eb]
    have : ((β - α : ℝ) : ℂ) = (β : ℂ) - α := by push_cast; ring
    rw [this] at hβα
    push_cast
    field_simp
    ring
lemma wc_im_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) : (wc a b z).im = 0 := by
  by_cases hab : a = b
  · subst hab; simp [wc]
  obtain ⟨s, r, hs, hr, hsr, rfl⟩ := hz
  have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  rw [wc_combo a b s r hsr]
  simp [wc, div_self hne]
lemma convex_wc_im_mul_pos (a b : ℂ) (k : ℝ) : Convex ℝ {z : ℂ | 0 < (wc a b z).im * k} := by
  intro x hx y hy s t hs ht hst
  show 0 < (wc a b (s • x + t • y)).im * k
  rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul]
  have hx' : 0 < (wc a b x).im * k := hx
  have hy' : 0 < (wc a b y).im * k := hy
  rcases hs.eq_or_lt with h | h
  · subst h
    rw [zero_add] at hst
    subst hst
    simpa using hy'
  · nlinarith [mul_pos h hx', mul_nonneg ht hy'.le]
section Poly
variable {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
lemma no_segment_into {F : Set ℂ} (hF : F ∈ faces V E) (hFc : Convex ℝ F) {a b c x y : ℂ}
    (ha : a ∈ closure F) (hb : b ∈ closure F) (hc : c ∈ F) (hcpos : 0 < (wc a b c).im)
    (hx : x ∈ openSegment ℝ a b) (hy : 0 < (wc a b y).im) (hxy : segment ℝ x y ⊆ drawing V E) :
    False := by
  have hab := wc_ne_of_im_pos hcpos
  have hx0 := (mem_openSegment_wc hab hx).1
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1
    (halfdisc hFc (isOpen_face hF) ha hb hc hx hcpos)
  set s : ℝ := min (1 / 2) (ε / (2 * (‖y - x‖ + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set z := x + (s : ℂ) * (y - x)
  have hzseg : z ∈ segment ℝ x y := by
    rw [segment_eq_image']; exact ⟨s, ⟨hs0.le, hs1⟩, by simp [z, Complex.real_smul]⟩
  have hzd : dist z x < ε := by
    rw [dist_eq_norm, show z - x = (s : ℂ) * (y - x) by simp [z], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    have h1 : s ≤ ε / (2 * (‖y - x‖ + 1)) := min_le_right _ _
    have h2 : 0 ≤ ‖y - x‖ := norm_nonneg _
    calc s * ‖y - x‖ ≤ ε / (2 * (‖y - x‖ + 1)) * ‖y - x‖ := by gcongr
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hzpos : 0 < (wc a b z).im := by
    rw [wc_affine, add_im, hx0, zero_add, im_ofReal_mul, sub_im, hx0, sub_zero]
    exact mul_pos hs0 hy
  exact face_subset_compl hF (hP hzd hzpos) (hxy hzseg)
lemma extremePoints_closure_face_subset (hP : IsPlaneGraph V E) {F : Set ℂ} (hF : F ∈ faces V E)
    (hFc : Convex ℝ F) {p : ℂ} (hp : p ∈ extremePoints ℝ (closure F)) : p ∈ V := by
  have hFo := isOpen_face hF
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hpK := hp.1
  have hext := (mem_extremePoints.1 hp).2
  have hmid : ∀ d : ℂ, d ≠ 0 → p + d ∈ closure F → p - d ∈ closure F → False := by
    intro d hd h1 h2
    have hseg : p ∈ openSegment ℝ (p + d) (p - d) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
    have := (hext _ h1 _ h2 hseg).1
    exact hd (by linear_combination this)
  have hpF : p ∉ F := by
    intro hpF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFo p hpF
    have hd : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ε / 2 ≠ 0)
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    refine hmid _ hd (subset_closure (hball ?_)) (subset_closure (hball ?_))
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hn
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hn
  have hpD := closure_face_diff hF hpK hpF
  by_contra hpV
  have hpE : p ∈ ⋃ e ∈ E, edgeSeg e := hpD.resolve_left hpV
  obtain ⟨e, he, hpe⟩ := Set.mem_iUnion₂.1 hpE
  set U := ((V : Set ℂ) ∪ ⋃ e' ∈ E.erase e, edgeSeg e')ᶜ with hUdef
  have hUo : IsOpen U := (V.finite_toSet.isClosed.union
    (((E.erase e).finite_toSet).isClosed_biUnion fun e' _ => isClosed_edgeSeg e')).isOpen_compl
  have hpU : p ∈ U := by
    rintro (h | h)
    · exact hpV h
    · obtain ⟨e', he', hpe'⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨hne, he'E⟩ := Finset.mem_erase.1 he'
      exact hpV (hP.mem_V _ he p (hP.inter e he e' he'E (Ne.symm hne) p hpe hpe'))
  have hUD : ∀ z ∈ U, z ∈ drawing V E → z ∈ edgeSeg e := by
    intro z hzU hzD
    rcases hzD with h | h
    · exact absurd (Or.inl h) hzU
    · obtain ⟨e', he', hze'⟩ := Set.mem_iUnion₂.1 h
      by_cases hee : e' = e
      · rw [← hee]; exact hze'
      · exact absurd (Or.inr (Set.mem_iUnion₂.2 ⟨e', Finset.mem_erase.2 ⟨hee, he'⟩, hze'⟩)) hzU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo p hpU
  induction e using Sym2.ind with
  | _ a b =>
  rw [edgeSeg_mk] at hpe
  have hab : a ≠ b := fun h => hP.not_diag _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
  have hpo : p ∈ openSegment ℝ a b := mem_openSegment_of_ne' hpe
    (fun h => hpV (h ▸ hP.mem_V _ he a (Sym2.mem_mk_left _ _)))
    (fun h => hpV (h ▸ hP.mem_V _ he b (Sym2.mem_mk_right _ _)))
  have hp0 := (mem_openSegment_wc hab hpo).1
  obtain ⟨c, hcF, hc0⟩ := exists_off_line hFo hFne hab
  set k := (wc a b c).im with hkdef
  have hk2 : 0 < k ^ 2 := by positivity
  set B := Metric.ball p r ∩ {z : ℂ | 0 < (wc a b z).im * k} with hBdef
  have hBD : B ⊆ (drawing V E)ᶜ := by
    rintro z ⟨hz1, hz2⟩ hzD
    have h0 := wc_im_of_mem_segment (hUD z (hball hz1) hzD)
    simp only [Set.mem_setOf_eq, h0, zero_mul, lt_irrefl] at hz2
  have him : ∀ q : ℂ, ∀ η : ℝ, (wc a b q).im = 0 →
      (wc a b (q + (η : ℂ) * (c - p))).im * k = η * k ^ 2 := by
    intro q η hq
    have e_aff : wc a b (q + (η : ℂ) * (c - p)) = wc a b q + η * (wc a b c - wc a b p) := by
      simp only [wc]; ring
    rw [e_aff, add_im, hq, im_ofReal_mul, sub_im, hp0, ← hkdef]; ring
  have hsmall : ∀ q : ℂ, dist q p < r → (wc a b q).im = 0 → ∀ ε > 0, ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      q + (η : ℂ) * (c - p) ∈ B ∧ dist (q + (η : ℂ) * (c - p)) q < ε := by
    intro q hq hq0 ε hε
    have hm : 0 < min ε (r - dist q p) := lt_min hε (sub_pos.2 hq)
    set η := min (1 / 2) (min ε (r - dist q p) / (2 * (‖c - p‖ + 1))) with hηdef
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hd : dist (q + (η : ℂ) * (c - p)) q = η * ‖c - p‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hη.le]
    have hlt : η * ‖c - p‖ < min ε (r - dist q p) := by
      have h0 : 0 ≤ ‖c - p‖ := norm_nonneg _
      have h1 : η ≤ min ε (r - dist q p) / (2 * (‖c - p‖ + 1)) := min_le_right _ _
      calc η * ‖c - p‖ ≤ min ε (r - dist q p) / (2 * (‖c - p‖ + 1)) * ‖c - p‖ := by gcongr
        _ < min ε (r - dist q p) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    refine ⟨η, hη, hη1, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball]
      calc _ ≤ dist (q + (η : ℂ) * (c - p)) q + dist q p := dist_triangle _ _ _
        _ < r := by rw [hd]; linarith [min_le_right ε (r - dist q p)]
    · show 0 < (wc a b (q + (η : ℂ) * (c - p))).im * k
      rw [him q η hq0]; positivity
    · rw [hd]; linarith [min_le_left ε (r - dist q p)]
  have hBF : B ⊆ F := by
    obtain ⟨η, hη, hη1, hB, -⟩ := hsmall p (by simp [hr]) hp0 1 one_pos
    have hcI : c ∈ interior F := by rwa [hFo.interior_eq]
    have hzF : p + (η : ℂ) * (c - p) ∈ F := by
      have hmem : p + (η : ℂ) * (c - p) ∈ openSegment ℝ c p :=
        ⟨η, 1 - η, hη, by linarith, by ring, by
          rw [Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
      have := hFc.openSegment_interior_closure_subset_interior hcI hpK hmem
      rw [hFo.interior_eq] at this
      exact this
    exact subset_face hF ((convex_ball p r).inter (convex_wc_im_mul_pos a b k)).isPreconnected
      hBD hB hzF
  have hcl : ∀ q : ℂ, dist q p < r → (wc a b q).im = 0 → q ∈ closure F := by
    intro q hq hq0
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨η, -, -, hB, hd⟩ := hsmall q hq hq0 ε hε
    exact ⟨_, hBF hB, by rw [dist_comm]; exact hd⟩
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hne
  set δ : ℝ := r / (2 * ‖b - a‖) with hδdef
  have hδ : 0 < δ := by positivity
  have hdn : ‖(δ : ℂ) * (b - a)‖ < r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have : δ * ‖b - a‖ = r / 2 := by rw [hδdef]; field_simp
    rw [this]; linarith
  refine hmid ((δ : ℂ) * (b - a)) (mul_ne_zero (by exact_mod_cast hδ.ne') hne) ?_ ?_
  · refine hcl _ (by rw [dist_eq_norm, add_sub_cancel_left]; exact hdn) ?_
    have : wc a b (p + (δ : ℂ) * (b - a)) = wc a b p + δ := by
      simp only [wc]; field_simp; ring
    rw [this, add_im, hp0]; simp
  · refine hcl _ (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hdn) ?_
    have : wc a b (p - (δ : ℂ) * (b - a)) = wc a b p - δ := by
      simp only [wc]; field_simp; ring
    rw [this, sub_im, hp0]; simp
lemma side_edge (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {F : Set ℂ}
    (hF : F ∈ faces V E) (hFc : Convex ℝ F) {S : Finset ℂ} (hSV : S ⊆ V)
    (hS : closure F = convexHull ℝ (S : Set ℂ)) {a b : ℂ} (hs : IsCSide S a b) :
    (∀ x ∈ openSegment ℝ a b, x ∉ V) ∧
    (∀ x ∈ openSegment ℝ a b, ∀ e ∈ E, x ∈ edgeOpenSeg e → e = s(a, b)) ∧ s(a, b) ∈ E := by
  have hFo := isOpen_face hF
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hab := hs.2.2.1
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hFint : F = interior (convexHull ℝ (S : Set ℂ)) := by
    rw [← hS, hFc.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hFo.interior_eq]; exact hFne), hFo.interior_eq]
  obtain ⟨c, hcF⟩ := hFne
  have hcpos : 0 < (wc a b c).im := side_pos hs (hFint ▸ hcF)
  have haK : a ∈ closure F := hS ▸ subset_convexHull ℝ _ hs.1
  have hbK : b ∈ closure F := hS ▸ subset_convexHull ℝ _ hs.2.1
  have haV : a ∈ V := hSV hs.1
  have hbV : b ∈ V := hSV hs.2.1
  have hseg : ∀ e ∈ E, edgeSeg e ⊆ drawing V E := fun e he x hx =>
    Or.inr (Set.mem_iUnion₂.2 ⟨e, he, hx⟩)
  have hpar : ∀ y, (wc a b y).im = 0 → y = a + (wc a b y).re • (b - a) := by
    intro y hy
    have e1 := eq_param hab y
    have e2 : wc a b y = ((wc a b y).re : ℂ) := Complex.ext (by simp) (by simp [hy])
    rw [Complex.real_smul]
    conv_lhs => rw [e1, e2]
    ring
  have hwa : wc a b a = 0 := by simp [wc]
  have hwb : wc a b b = 1 := by simp [wc, div_self hne]
  have hV : ∀ x ∈ openSegment ℝ a b, x ∉ V := by
    intro x hx hxV
    have hxa : x ≠ a := fun h => hab (left_mem_openSegment_iff.1 (h ▸ hx))
    have hext : x ∉ extremePoints ℝ (convexHull ℝ (V : Set ℂ)) := fun h =>
      hxa ((mem_extremePoints.1 h).2 a (subset_convexHull ℝ _ haV) b
        (subset_convexHull ℝ _ hbV) hx).1.symm
    obtain ⟨y', hE, hpos⟩ := hfan x hxV hext (b - a) hne
    have hx0 := (mem_openSegment_wc hab hx).1
    have hy' : 0 < (wc a b y').im := by
      have := wc_sub (a := a) (b := b) y' x
      rw [← this, sub_im, hx0, sub_zero] at hpos
      exact hpos
    exact no_segment_into hF hFc haK hbK hcF hcpos hx hy' (hseg _ hE)
  have hE : ∀ x ∈ openSegment ℝ a b, ∀ e ∈ E, x ∈ edgeOpenSeg e → e = s(a, b) := by
    intro x hx e he hxe
    induction e using Sym2.ind with
    | _ p q =>
    rw [edgeOpenSeg_mk] at hxe
    have hpV := hP.mem_V _ he p (Sym2.mem_mk_left _ _)
    have hqV := hP.mem_V _ he q (Sym2.mem_mk_right _ _)
    have hxs := openSegment_subset_segment ℝ p q hxe
    have hp0 : (wc a b p).im ≤ 0 := by
      by_contra h
      push_neg at h
      exact no_segment_into hF hFc haK hbK hcF hcpos hx h (fun z hz => hseg _ he
        ((convex_segment p q).segment_subset hxs (left_mem_segment ℝ p q) hz))
    have hq0 : (wc a b q).im ≤ 0 := by
      by_contra h
      push_neg at h
      exact no_segment_into hF hFc haK hbK hcF hcpos hx h (fun z hz => hseg _ he
        ((convex_segment p q).segment_subset hxs (right_mem_segment ℝ p q) hz))
    obtain ⟨hx0, hx1, hx2⟩ := mem_openSegment_wc hab hx
    obtain ⟨s, r, hs0, hr0, hsr, hxeq⟩ := hxe
    have hcomb := wc_combo (a := a) (b := b) p q s r hsr
    rw [hxeq] at hcomb
    have him := congrArg Complex.im hcomb
    have hre := congrArg Complex.re hcomb
    simp only [add_im, im_ofReal_mul, add_re, re_ofReal_mul] at him hre
    have hpi : (wc a b p).im = 0 := by nlinarith
    have hqi : (wc a b q).im = 0 := by nlinarith
    set tp := (wc a b p).re
    set tq := (wc a b q).re
    have hpe := hpar p hpi
    have hqe := hpar q hqi
    have hnot : ∀ y ∈ V, (wc a b y).im = 0 → (wc a b y).re ≤ 0 ∨ 1 ≤ (wc a b y).re := by
      intro y hyV hy0
      by_contra h
      push_neg at h
      apply hV y _ hyV
      refine ⟨1 - (wc a b y).re, (wc a b y).re, by linarith, h.1, by ring, ?_⟩
      conv_rhs => rw [hpar y hy0]
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hmemV : ∀ y ∈ V, y ∈ segment ℝ p q → y = p ∨ y = q := fun y hyV hy =>
      Sym2.mem_iff.1 (hP.vertex_mem _ he y hyV hy)
    rcases hnot p hpV hpi with hp | hp <;> rcases hnot q hqV hqi with hq | hq
    · nlinarith
    · have haS : a ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 0) (Set.mem_uIcc.2 (Or.inl ⟨hp, by linarith⟩))
        rw [← hpe, ← hqe, zero_smul, add_zero] at h
        exact h
      have hbS : b ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 1) (Set.mem_uIcc.2 (Or.inl ⟨by linarith, hq⟩))
        rw [← hpe, ← hqe, one_smul, add_sub_cancel] at h
        exact h
      have h1 : a = p := by
        rcases hmemV a haV haS with h | h
        · exact h
        · exfalso; have : tq = 0 := by simp only [tq, ← h, hwa, zero_re]
          linarith
      have h2 : b = q := by
        rcases hmemV b hbV hbS with h | h
        · exfalso; have : tp = 1 := by simp only [tp, ← h, hwb, one_re]
          linarith
        · exact h
      rw [h1, h2]
    · have haS : a ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 0) (Set.mem_uIcc.2 (Or.inr ⟨hq, by linarith⟩))
        rw [← hpe, ← hqe, zero_smul, add_zero] at h
        exact h
      have hbS : b ∈ segment ℝ p q := by
        have h := mem_segment_line a (b - a) (a := tp) (b := tq) (t := 1) (Set.mem_uIcc.2 (Or.inr ⟨by linarith, hp⟩))
        rw [← hpe, ← hqe, one_smul, add_sub_cancel] at h
        exact h
      have h1 : a = q := by
        rcases hmemV a haV haS with h | h
        · exfalso; have : tp = 0 := by simp only [tp, ← h, hwa, zero_re]
          linarith
        · exact h
      have h2 : b = p := by
        rcases hmemV b hbV hbS with h | h
        · exact h
        · exfalso; have : tq = 1 := by simp only [tq, ← h, hwb, one_re]
          linarith
      rw [h1, h2, Sym2.eq_swap]
    · nlinarith
  refine ⟨hV, hE, ?_⟩
  set m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b with hmdef
  have hm : m ∈ openSegment ℝ a b := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmK : m ∈ closure F := hFc.closure.segment_subset haK hbK (openSegment_subset_segment ℝ a b hm)
  have hmF : m ∉ F := by
    intro h
    have := side_pos hs (hFint ▸ h)
    rw [(mem_openSegment_wc hab hm).1] at this
    exact lt_irrefl _ this
  have hmD := closure_face_diff hF hmK hmF
  have hmV := hV m hm
  obtain ⟨e, he, hme⟩ := Set.mem_iUnion₂.1 (hmD.resolve_left hmV)
  have := hE m hm e he (by
    induction e using Sym2.ind with
    | _ p q =>
    rw [edgeSeg_mk] at hme
    rw [edgeOpenSeg_mk]
    exact mem_openSegment_of_ne' hme
      (fun h => hmV (h ▸ hP.mem_V _ he p (Sym2.mem_mk_left _ _)))
      (fun h => hmV (h ▸ hP.mem_V _ he q (Sym2.mem_mk_right _ _))))
  rw [← this]; exact he
theorem boundedFace_polygon (hP : IsPlaneGraph V E) (hfan : FanCondition V E) {F : Set ℂ}
    (hF : F ∈ faces V E) (hb : Bornology.IsBounded F) :
    ∃ S : Finset ℂ, S ⊆ V ∧ (∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      F = interior (convexHull ℝ (S : Set ℂ)) ∧ bdryEdges E F = cSides S := by
  have hFo := isOpen_face hF
  have hFc := boundedFace_convex hP hfan hF hb
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF
    exact ⟨x, mem_connectedComponentIn hx⟩
  set K := closure F with hKdef
  have hKc : IsCompact K := hb.isCompact_closure
  have hKconv : Convex ℝ K := hFc.closure
  set S := V.filter (fun x => x ∈ extremePoints ℝ K) with hSdef
  have hSe : (S : Set ℂ) = extremePoints ℝ K := by
    ext x
    simp only [hSdef, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_closure_face_subset hP hF hFc h, h⟩⟩
  have hKS : K = convexHull ℝ (S : Set ℂ) := by
    have h1 := closure_convexHull_extremePoints hKc hKconv
    rw [← hSe, (S.finite_toSet.isCompact_convexHull ℝ |>.isClosed).closure_eq] at h1
    exact h1.symm
  have hFint : F = interior (convexHull ℝ (S : Set ℂ)) := by
    rw [← hKS, hKdef, hFc.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hFo.interior_eq]; exact hFne), hFo.interior_eq]
  refine ⟨S, Finset.filter_subset _ _, ?_, hFint, ?_⟩
  · intro x hx
    rw [← hKS, ← hSe]; exact hx
  ext e
  simp only [bdryEdges, Finset.mem_filter]
  constructor
  · rintro ⟨heE, m, hm1, hm2⟩
    induction e using Sym2.ind with
    | _ p q =>
    have hpq : p ≠ q := fun h => hP.not_diag _ heE (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rw [edgeOpenSeg_mk] at hm1
    have hmD : m ∈ drawing V E :=
      Or.inr (Set.mem_iUnion₂.2 ⟨s(p, q), heE, openSegment_subset_segment ℝ p q hm1⟩)
    have hmF : m ∉ F := fun h => face_subset_compl hF h hmD
    have hmS : m ∉ S := by
      intro h
      have hmV : m ∈ V := Finset.mem_of_mem_filter _ h
      have := hP.vertex_mem _ heE m hmV (openSegment_subset_segment ℝ p q hm1)
      rcases Sym2.mem_iff.1 this with rfl | rfl
      · exact hpq (left_mem_openSegment_iff.1 hm1)
      · exact hpq (right_mem_openSegment_iff.1 hm1)
    obtain ⟨a, b, hs, hmab⟩ := exists_side_of_frontier (hFint ▸ hFne) (hKS ▸ hm2)
      (hFint ▸ hmF) hmS
    have := (side_edge hP hfan hF hFc (Finset.filter_subset _ _) hKS hs).2.1 m hmab _ heE hm1
    rw [this]
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs.1, hs.2.1⟩, hs⟩,
      rfl⟩
  · intro he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
    have hs : IsCSide S a b := (Finset.mem_filter.1 hab).2
    refine ⟨(side_edge hP hfan hF hFc (Finset.filter_subset _ _) hKS hs).2.2, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b, ?_, ?_⟩
    · rw [edgeOpenSeg_mk]; exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    · show _ ∈ K
      rw [hKS]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hs.1) (subset_convexHull ℝ _ hs.2.1)
        (by norm_num) (by norm_num) (by norm_num)
end Poly
end Erdos99
end
end FacePolygon
section ContactFan
open scoped BigOperators Real
open EstablishedExternalResults Set Complex Filter Topology
noncomputable section
open Classical
namespace Erdos99
lemma inner_I_mul_eq (d ν : ℂ) : inner ℝ d (I * ν) = (d * (starRingEnd ℂ) ν).im := by
  rw [Complex.inner]
  simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring
lemma div_im_pos_iff {d ν : ℂ} (hν : ν ≠ 0) :
    0 < (d / ν).im ↔ 0 < (d * (starRingEnd ℂ) ν).im := by
  have hn : 0 < normSq ν := normSq_pos.2 hν
  rw [div_im]
  simp only [mul_im, conj_re, conj_im]
  constructor
  · intro h
    have : 0 < (d.im * ν.re - d.re * ν.im) / normSq ν := by
      rw [sub_div]; linarith
    have := (div_pos_iff_of_pos_right hn).1 this
    linarith
  · intro h
    have : 0 < (d.im * ν.re - d.re * ν.im) / normSq ν := div_pos (by linarith) hn
    rw [sub_div] at this; linarith
lemma mem_hullVertices_of_isHV {X : Finset Plane} {x : Plane} (hx : x ∈ X)
    (h : toC x ∈ extremePoints ℝ (convexHull ℝ ((cVerts X : Finset ℂ) : Set ℂ))) :
    x ∈ hullVertices X := by
  refine Finset.mem_filter.2 ⟨hx, ?_⟩
  have e : toC.symm '' convexHull ℝ (toC '' (X : Set Plane)) =
      convexHull ℝ (toC.symm '' (toC '' (X : Set Plane))) :=
    LinearMap.image_convexHull toC.symm.toLinearEquiv.toLinearMap _
  have h1 : toC.symm (toC x) ∈ toC.symm '' extremePoints ℝ
      (convexHull ℝ (toC '' (X : Set Plane))) := ⟨toC x, by
        rw [cVerts, Finset.coe_image] at h; exact h, rfl⟩
  rw [image_extremePoints, e, Set.image_image] at h1
  simpa using h1
theorem cUnitEdges_fan {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤) {X : Finset Plane}
    (hX : IsOptimal n X) : FanCondition (cVerts X) (cUnitEdges X) := by
  intro y hy hext ν hν
  by_contra hno
  push_neg at hno
  have hyX : toC.symm y ∈ X := mem_cVerts.1 hy
  set x := toC.symm y with hxdef
  have hyx : toC x = y := by simp [hxdef]
  have hxH : x ∉ hullVertices X := fun h => hext (hyx ▸ isHV_toC h)
  set w : Plane := toC.symm (I * ν)
  have hw : w ≠ 0 := by
    simp only [w, ne_eq, LinearIsometryEquiv.map_eq_zero_iff, mul_eq_zero, I_ne_zero, false_or]
    exact hν
  have key : ∀ q ∈ X, dist x q = 1 → 0 ≤ inner ℝ (x - q) w := by
    intro q hq hd
    have hE : s(y, toC q) ∈ cUnitEdges X := by
      rw [cUnitEdges, mem_unitPairs]
      refine ⟨hy, Finset.mem_image_of_mem _ hq, ?_⟩
      rw [← hyx, dist_toC]; exact hd
    have h1 := hno (toC q) hE
    have h2 : ¬ 0 < ((toC q - y) * (starRingEnd ℂ) ν).im := fun h =>
      (not_lt.2 h1) ((div_im_pos_iff hν).2 h)
    have h3 : inner ℝ (q - x) w = inner ℝ (toC q - y) (I * ν) := by
      rw [← toC.inner_map_map, map_sub, hyx]; simp [w]
    rw [inner_I_mul_eq] at h3
    rw [← neg_sub, inner_neg_left]
    linarith [not_lt.1 h2]
  obtain ⟨q, hq, hd, hpos⟩ := hX.2.1.fan x hyX hxH w hw
  have hneg := key q hq hd
  rw [← neg_sub, inner_neg_left] at hneg
  linarith
lemma FanCondition.mono {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : FanCondition V E)
    (hEE : E ⊆ E') : FanCondition V E' := by
  intro y hy hext ν hν
  obtain ⟨y', h1, h2⟩ := h y hy hext ν hν
  exact ⟨y', hEE h1, h2⟩
theorem augEdges_fan {n : ℕ} (hn : 2 ≤ n) (hfm : numOptimalClasses n < ⊤) {X : Finset Plane}
    (hX : IsOptimal n X) : FanCondition (cVerts X) (augEdges X) :=
  (cUnitEdges_fan hn hfm hX).mono Finset.subset_union_left
theorem contactFace_convex :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ contactFaces X, Convex ℝ F := by
  filter_upwards [eventually_ge_atTop 2] with n hn hfm X hX F hF
  exact boundedFace_convex (cUnitEdges_isPlaneGraph hX.1.2) (cUnitEdges_fan hn hfm hX) hF.1 hF.2
theorem augFace_convex :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ augFaces X, Convex ℝ F := by
  filter_upwards [augEdges_isPlaneGraph, eventually_ge_atTop 2] with n hP hn hfm X hX F hF
  exact boundedFace_convex (hP hfm X hX) (augEdges_fan hn hfm hX) hF.1 hF.2
lemma toC_eq (x : Plane) : toC x = (x 0 : ℂ) + (x 1 : ℂ) * I := by
  simp [toC, Complex.orthonormalBasisOneI]
lemma im_wc_toC (v w y : Plane) :
    (wc (toC v) (toC w) (toC y)).im = det2 (w - v) (y - v) / normSq (toC w - toC v) := by
  rw [wc, div_im, toC_eq, toC_eq, toC_eq]
  simp [det2, normSq_apply]
  ring
lemma wc_im_swap (a b c : ℂ) : (wc b a c).im = -(wc a b c).im := by
  by_cases h : a = b
  · subst h; simp [wc]
  have h1 : a - b ≠ 0 := sub_ne_zero.2 h
  have h2 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have : wc b a c = 1 - wc a b c := by
    simp only [wc]; field_simp; ring
  rw [this, sub_im, one_im, zero_sub]
lemma not_interior_of_line {S : Finset ℂ} {a b : ℂ} (hab : a ≠ b)
    (h : ∀ c ∈ S, (wc a b c).im = 0) : ¬ (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
  intro hne
  obtain ⟨c, hc, hc0⟩ := exists_off_line isOpen_interior hne hab
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ {z | (wc a b z).im = 0} := by
    refine convexHull_min (fun z hz => h z hz) ?_
    intro x hx y hy s t hs ht hst
    have hx' : (wc a b x).im = 0 := hx
    have hy' : (wc a b y).im = 0 := hy
    show (wc a b (s • x + t • y)).im = 0
    rw [wc_combo x y s t hst, add_im, im_ofReal_mul, im_ofReal_mul, hx', hy']
    ring
  exact hc0 (hsub (interior_subset hc))
lemma three_le_card_of_interior {S : Finset ℂ}
    (hne : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) : 3 ≤ S.card := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, b, hab, hS⟩ : ∃ a b : ℂ, a ≠ b ∧ ∀ c ∈ S, c = a ∨ c = b := by
    interval_cases h : S.card
    · rw [Finset.card_eq_zero] at h; exact ⟨0, 1, zero_ne_one, by simp [h]⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h; exact ⟨a, a + 1, by simp, by simp⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h; exact ⟨a, b, hab, by simp⟩
  refine not_interior_of_line hab (fun c hc => ?_) hne
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rcases hS c hc with h | h <;> rw [h]
  · simp [wc]
  · simp [wc, div_self hne]
lemma cVerts_image_symm (S : Finset ℂ) : cVerts (S.image toC.symm) = S := by
  rw [cVerts, Finset.image_image]
  simp [Function.comp_def]
theorem card_cSides {S : Finset ℂ}
    (hext : ∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) : (cSides S).card = S.card := by
  set P := S.image toC.symm with hPdef
  have hcP : cVerts P = S := cVerts_image_symm S
  have hPcard : P.card = S.card := Finset.card_image_of_injective _ toC.symm.injective
  have hmemP : ∀ v, v ∈ P ↔ toC v ∈ S := by
    intro v
    rw [hPdef, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro h; exact ⟨toC v, h, by simp⟩
  have hhv : hullVertices P = P := by
    apply Finset.filter_true_of_mem
    intro x hx
    have := mem_hullVertices_of_isHV hx (by rw [hcP]; exact hext _ ((hmemP x).1 hx))
    exact (Finset.mem_filter.1 this).2
  have h3 : 3 ≤ (hullVertices P).card := by
    rw [hhv, hPcard]; exact three_le_card_of_interior hint
  have hside : ∀ v w : Plane, IsCcwHullSide P v w ↔ IsCSide S (toC v) (toC w) := by
    intro v w
    unfold IsCcwHullSide IsCSide
    rw [hhv, hmemP, hmemP]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hn : 0 < normSq (toC w - toC v) :=
        normSq_pos.2 (sub_ne_zero.2 (fun h => h3 (toC.injective h).symm))
      refine ⟨h1, h2, fun h => h3 (toC.injective h), fun c hc => ?_⟩
      have hc' : toC.symm c ∈ P := (hmemP _).2 (by simpa using hc)
      have := im_wc_toC v w (toC.symm c)
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      rw [this]
      exact div_nonneg (h4 _ hc') hn.le
    · rintro ⟨h1, h2, h3, h4⟩
      have hn : 0 < normSq (toC w - toC v) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm h3))
      refine ⟨h1, h2, fun h => h3 (by rw [h]), fun y hy => ?_⟩
      have := h4 _ ((hmemP y).1 hy)
      rw [im_wc_toC] at this
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))
  set OS := (S ×ˢ S).filter (fun p => IsCSide S p.1 p.2) with hOS
  have h1 : OS.card = (ccwHullSides P).card := by
    symm
    refine Finset.card_bij (fun p _ => (toC p.1, toC p.2)) ?_ ?_ ?_
    · intro p hp
      have := (hside _ _).1 (mem_ccwHullSides.1 hp)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨this.1, this.2.1⟩, this⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (toC.injective h.1) (toC.injective h.2)
    · intro q hq
      have hq' := (Finset.mem_filter.1 hq).2
      refine ⟨(toC.symm q.1, toC.symm q.2), mem_ccwHullSides.2 ((hside _ _).2 (by simpa using hq')),
        by simp⟩
  have h2 : (cSides S).card = OS.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    have hs : IsCSide S a b := (Finset.mem_filter.1 hab).2
    have hs' : IsCSide S a' b' := (Finset.mem_filter.1 hab').2
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · exfalso
      change a = b' at e1
      change b = a' at e2
      subst e1 e2
      refine not_interior_of_line hs.2.2.1 (fun c hc => ?_) hint
      have f1 := hs.2.2.2 c hc
      have f2 := hs'.2.2.2 c hc
      rw [wc_im_swap] at f2
      linarith
  rw [h2, h1, card_ccwHullSides h3, hhv, hPcard]
theorem contactFace_polygon :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ contactFaces X, ∃ S : Finset ℂ, S ⊆ cVerts X ∧ 3 ≤ S.card ∧
        (∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
        F = interior (convexHull ℝ (S : Set ℂ)) ∧ bdryEdges (cUnitEdges X) F = cSides S ∧
        faceSize X F = S.card := by
  filter_upwards [eventually_ge_atTop 2] with n hn hfm X hX F hF
  obtain ⟨S, hSV, hext, hFint, hbd⟩ :=
    boundedFace_polygon (cUnitEdges_isPlaneGraph hX.1.2) (cUnitEdges_fan hn hfm hX) hF.1 hF.2
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF.1
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := hFint ▸ hFne
  refine ⟨S, hSV, three_le_card_of_interior hint, hext, hFint, hbd, ?_⟩
  rw [faceSize, hbd, card_cSides hext hint]
theorem augFace_polygon :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ augFaces X, ∃ S : Finset ℂ, S ⊆ cVerts X ∧ 3 ≤ S.card ∧
        (∀ s ∈ S, s ∈ extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
        F = interior (convexHull ℝ (S : Set ℂ)) ∧ bdryEdges (augEdges X) F = cSides S ∧
        (bdryEdges (augEdges X) F).card = S.card := by
  filter_upwards [augEdges_isPlaneGraph, eventually_ge_atTop 2] with n hP hn hfm X hX F hF
  obtain ⟨S, hSV, hext, hFint, hbd⟩ :=
    boundedFace_polygon (hP hfm X hX) (augEdges_fan hn hfm hX) hF.1 hF.2
  have hFne : F.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hF.1
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := hFint ▸ hFne
  refine ⟨S, hSV, three_le_card_of_interior hint, hext, hFint, hbd, ?_⟩
  rw [hbd, card_cSides hext hint]
lemma isCSide_of_ccw {X : Finset Plane} {v w : Plane} (hs : IsCcwHullSide X v w) :
    IsCSide (cVerts X) (toC v) (toC w) := by
  have hvX := mem_of_mem_hullVertices hs.1
  have hwX := mem_of_mem_hullVertices hs.2.1
  have hn : 0 < normSq (toC w - toC v) :=
    normSq_pos.2 (sub_ne_zero.2 (fun h => hs.2.2.1 (toC.injective h).symm))
  refine ⟨Finset.mem_image_of_mem _ hvX, Finset.mem_image_of_mem _ hwX,
    fun h => hs.2.2.1 (toC.injective h), fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
  rw [im_wc_toC]
  exact div_nonneg (hs.2.2.2 y hy) hn.le
lemma drawing_mono {V : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (h : E ⊆ E') :
    drawing V E ⊆ drawing V E' := by
  rintro z (hz | hz)
  · exact Or.inl hz
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    exact Or.inr (Set.mem_iUnion₂.2 ⟨e, h he, hze⟩)
lemma not_mem_hullSide_of_interior {X : Finset Plane} {e : Sym2 ℂ} (he : e ∈ hullSideEdges X)
    {z : ℂ} (hz : z ∈ interior (convexHull ℝ ((cVerts X : Finset ℂ) : Set ℂ))) :
    z ∉ edgeSeg e := by
  obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases he
  intro hze
  rw [edgeSeg_mk] at hze
  have h1 := side_pos (isCSide_of_ccw hs) hz
  rw [wc_im_of_mem_segment hze] at h1
  exact lt_irrefl _ h1
theorem contactFaces_subset_augFaces :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      contactFaces X ⊆ augFaces X := by
  filter_upwards with n _ X hX F hF
  have hP := cUnitEdges_isPlaneGraph hX.1.2
  have hFint : F ⊆ interior (convexHull ℝ ((cVerts X : Finset ℂ) : Set ℂ)) :=
    interior_maximal (boundedFace_subset_hull hP hF.1 hF.2) (isOpen_face hF.1)
  have hFaug : F ⊆ (drawing (cVerts X) (augEdges X))ᶜ := by
    intro z hz hzD
    rcases hzD with h | h
    · exact face_subset_compl hF.1 hz (Or.inl h)
    · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 h
      rcases Finset.mem_union.1 he with he | he
      · exact face_subset_compl hF.1 hz (Or.inr (Set.mem_iUnion₂.2 ⟨e, he, hze⟩))
      · exact not_mem_hullSide_of_interior he (hFint hz) hze
  obtain ⟨z0, hz0, hFeq⟩ := mem_faces_iff.1 hF.1
  have hz0F : z0 ∈ F := hFeq ▸ mem_connectedComponentIn hz0
  set G := connectedComponentIn (drawing (cVerts X) (augEdges X))ᶜ z0 with hGdef
  have hG : G ∈ faces (cVerts X) (augEdges X) := mem_faces_iff.2 ⟨z0, hFaug hz0F, rfl⟩
  have hpc : IsPreconnected F := hFeq ▸ isPreconnected_connectedComponentIn
  have hFG : F ⊆ G := hpc.subset_connectedComponentIn hz0F hFaug
  have hGF : G ⊆ F := subset_face hF.1 isPreconnected_connectedComponentIn
    (fun z hz hzD => connectedComponentIn_subset _ _ hz (drawing_mono Finset.subset_union_left hzD))
    (mem_connectedComponentIn (hFaug hz0F)) hz0F
  have hFG' : F = G := hFG.antisymm hGF
  exact ⟨hFG' ▸ hG, hF.2⟩
theorem augFace_cases :
    ∀ᶠ n in atTop, numOptimalClasses n < ⊤ → ∀ X, IsOptimal n X →
      ∀ F ∈ augFaces X, F ∈ contactFaces X ∨
        ∃ p ∈ ccwHullSides X, 1 < dist p.1 p.2 ∧ IsCap X p.1 p.2 F := by
  filter_upwards with n _ X hX F hF
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnot, hnocap⟩ := hcon
  apply hnot
  obtain ⟨z0, hz0, hFeq⟩ := mem_faces_iff.1 hF.1
  have hz0F : z0 ∈ F := hFeq ▸ mem_connectedComponentIn hz0
  have hFc : F ⊆ (drawing (cVerts X) (cUnitEdges X))ᶜ := fun z hz hzD =>
    face_subset_compl hF.1 hz (drawing_mono Finset.subset_union_left hzD)
  set G := connectedComponentIn (drawing (cVerts X) (cUnitEdges X))ᶜ z0 with hGdef
  have hG : G ∈ faces (cVerts X) (cUnitEdges X) := mem_faces_iff.2 ⟨z0, hFc hz0F, rfl⟩
  have hpc : IsPreconnected F := hFeq ▸ isPreconnected_connectedComponentIn
  have hFG : F ⊆ G := hpc.subset_connectedComponentIn hz0F hFc
  have hfr : ∀ z ∈ G, z ∈ closure F → z ∈ F := by
    intro z hzG hzcl
    by_contra hzF
    have hzD := closure_face_diff hF.1 hzcl hzF
    have hzC : z ∉ drawing (cVerts X) (cUnitEdges X) := connectedComponentIn_subset _ _ hzG
    rcases hzD with h | h
    · exact hzC (Or.inl h)
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 h
    rcases Finset.mem_union.1 he with he' | he'
    · exact hzC (Or.inr (Set.mem_iUnion₂.2 ⟨e, he', hze⟩))
    obtain ⟨v, w, hs, rfl⟩ := hullSideEdges_cases he'
    have hvX := mem_of_mem_hullVertices hs.1
    have hwX := mem_of_mem_hullVertices hs.2.1
    have hd1 : 1 ≤ dist v w := hX.1.2 v hvX w hwX hs.2.2.1
    have hdne : dist v w ≠ 1 := by
      intro h1
      refine hzC (Or.inr (Set.mem_iUnion₂.2 ⟨s(toC v, toC w), ?_, hze⟩))
      rw [cUnitEdges, mem_unitPairs]
      exact ⟨Finset.mem_image_of_mem _ hvX, Finset.mem_image_of_mem _ hwX,
        by rw [dist_toC]; exact h1⟩
    refine hnocap (v, w) (mem_ccwHullSides.2 hs) (lt_of_le_of_ne hd1 (Ne.symm hdne)) ⟨hF, ?_⟩
    refine Finset.mem_filter.2 ⟨he, z, ?_, hzcl⟩
    rw [edgeOpenSeg_mk]
    rw [edgeSeg_mk] at hze
    exact mem_openSegment_of_ne' hze
      (fun h => hzC (Or.inl (h ▸ Finset.mem_image_of_mem _ hvX)))
      (fun h => hzC (Or.inl (h ▸ Finset.mem_image_of_mem _ hwX)))
  have hGF : G ⊆ F := by
    refine IsPreconnected.subset_left_of_subset_union (isOpen_face hF.1) isClosed_closure.isOpen_compl
      (Disjoint.mono_left subset_closure disjoint_compl_right) ?_
      ⟨z0, mem_connectedComponentIn (hFc hz0F), hz0F⟩ isPreconnected_connectedComponentIn
    intro z hz
    by_cases h : z ∈ closure F
    · exact Or.inl (hfr z hz h)
    · exact Or.inr h
  have hFG' : F = G := hFG.antisymm hGF
  exact ⟨hFG' ▸ hG, hF.2⟩
end Erdos99
end
end ContactFan
end
