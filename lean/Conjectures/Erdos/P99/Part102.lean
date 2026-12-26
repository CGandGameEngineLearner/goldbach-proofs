import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part087
import Conjectures.Erdos.P99.Part088
import Conjectures.Erdos.P99.Part089
import Conjectures.Erdos.P99.Part090
import Conjectures.Erdos.P99.Part092
import Conjectures.Erdos.P99.Part093
import Conjectures.Erdos.P99.Part096
import Conjectures.Erdos.P99.Part098
import Conjectures.Erdos.P99.Part099
import Conjectures.Erdos.P99.Part100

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

section -- E99Hoop.Rim.StripLattice
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Rim
namespace St
noncomputable section
theorem chain_enum {y : ℕ → ℕ → R2d} {K : ℕ} (hK : 0 < K) {r : ℝ} (h1 : ∀ n m, n + 1 < K → m < K → dist (y n m) (y (n + 1) m) ≤ r)
    (h2 : ∀ n m, n < K → m + 1 < K → dist (y n m) (y n (m + 1)) ≤ r) {j : ℕ} (hj : j < K * K) (hj0 : 0 < j) :
    ∃ i < j, dist (y (i / K) (i % K)) (y (j / K) (j % K)) ≤ r := by
  have g1 : j / K < K := Nat.div_lt_of_lt_mul hj
  have g2 : j % K < K := Nat.mod_lt _ hK
  by_cases h : j % K = 0
  · have h3 : K ≤ j := Nat.le_of_dvd hj0 (Nat.dvd_of_mod_eq_zero h)
    have h4 : j / K = (j - K) / K + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel h3, Nat.add_div_right _ hK]
    have h5 : j % K = (j - K) % K := by
      conv_lhs => rw [← Nat.sub_add_cancel h3, Nat.add_mod_right]
    refine ⟨j - K, by omega, ?_⟩
    rw [h4] at g1
    rw [h4, h5]
    exact h1 _ _ g1 (Nat.mod_lt _ hK)
  · have h6 : j - 1 = j % K - 1 + K * (j / K) := by
      have := Nat.div_add_mod j K
      omega
    have h3 : (j - 1) / K = j / K := by
      rw [h6, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
    have h4 : (j - 1) % K = j % K - 1 := by
      conv_lhs => rw [h6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨j - 1, by omega, ?_⟩
    rw [h3, h4]
    have h5 := h2 (j / K) (j % K - 1) g1 (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h5
theorem fits_add {L Y U V : Set R2d} {σ m m' : ℝ} (h : Fits L Y V σ m) (hL : Sep L) (hY : Sep Y) (hU : Bornology.IsBounded U)
    (hc : ∀ F : Finset R2d, Sep (F : Set R2d) → (∀ p ∈ F, p ∈ U ∧ p ∉ V) → (F.card : ℝ) ≤ m') : Fits L Y U σ (m + m') := by
  classical
  have key : ∀ X : Set R2d, Sep X → ∃ F : Finset R2d, (F.card : ℝ) ≤ m' ∧ ∀ p ∈ X, p ∈ U → p ∉ F → p ∈ V := by
    intro X hX
    refine ⟨(hX.finite_inter hU).toFinset.filter fun p => p ∉ V, hc _ (hX.mono fun p hp => ?_) fun p hp => ?_, fun p h1 h2 h3 => ?_⟩
    · exact ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1).1
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact ⟨((Set.Finite.mem_toFinset _).1 h1).2, h2⟩
    · by_contra h4
      exact h3 (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩, h4⟩)
  obtain ⟨B, B', b1, b2, b3, b4⟩ := h
  obtain ⟨F, f1, f2⟩ := key Y hY
  obtain ⟨F', f3, f4⟩ := key L hL
  have hu : ∀ S T : Finset R2d, ((S ∪ T).card : ℝ) ≤ S.card + T.card := fun S T => by exact_mod_cast Finset.card_union_le S T
  refine ⟨B ∪ F, B' ∪ F', (hu _ _).trans (add_le_add b1 f1), (hu _ _).trans (add_le_add b2 f3), fun p hp hpB => ?_, fun p hp hpB => ?_⟩
  · rw [Finset.mem_union, not_or] at hpB
    exact b3 p ⟨hp.1, f2 p hp.1 hp.2 hpB.2⟩ hpB.1
  · rw [Finset.mem_union, not_or] at hpB
    exact b4 p ⟨hp.1, f4 p hp.1 hp.2 hpB.2⟩ hpB.1
variable {A : Finset R2d} (H : RimData A)
theorem mem_band_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r l h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ H.D / 40) (hr : 0 ≤ r) (h1 : 4 * r < (i : ℝ) - a)
    (h2 : 4 * r < (a : ℝ) + N - i) (hl : l ≤ 4 / 5 * s - r) (hh : s + r ≤ h) {z : R2d} (hz : z ∈ hull A) (hd : dist z (W H i s) ≤ r) :
    z ∈ H.band a N l h := by
  have hD := D_pos H
  obtain ⟨h3, h4⟩ := depth_W H i hs (by linarith [radius_lo H i])
  have h5 := depth_lip (A := A) z (W H i s)
  have h6 := depth_lip (A := A) (W H i s) z
  rw [dist_comm] at h6
  exact ⟨hz, mem_sector_W H hN hs' hr h1 h2 hd, by linarith, by linarith⟩
theorem cleanOn_W (i : ℤ) {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ H.D / 40) (hr : r ≤ 4 / 5 * s) : CleanOn H.tri (Metric.closedBall (W H i s) r) := by
  have hD := D_pos H
  refine ⟨fun T hT _ => H.adm T hT, ?_⟩
  rw [H.del.cover]
  exact (Metric.closedBall_subset_closedBall hr).trans (ball_W H i hs (by linarith [radius_lo H i]))
theorem exMeet_W {a i : ℤ} {N : ℕ} (hN : (N : ℝ) ≤ H.D / 100) {s r l h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ H.D / 40) (hr : 0 ≤ r)
    (h1 : 4 * (r + 2) < (i : ℝ) - a) (h2 : 4 * (r + 2) < (a : ℝ) + N - i) (hl : l ≤ 4 / 5 * s - (r + 2)) (hh : s + (r + 2) ≤ h) :
    exMeet H.tri (Metric.closedBall (W H i s) r) ≤ exIn H.tri (H.band a N l h) := by
  classical
  unfold exMeet exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun T hT _ => (H.adm T (Finset.mem_filter.1 hT).1).exF_nonneg)
  rw [Finset.mem_filter] at hT ⊢
  obtain ⟨hT, w, hw, hwr⟩ := hT
  have h3 := H.del.triple T hT
  have h4 := Price.centroid_mem_hull h3.2.1
  refine ⟨hT, mem_band_W H hN hs hs' (by linarith) h1 h2 hl hh (convexHull_mono (Finset.coe_subset.2 h3.1) h4) ?_⟩
  have h5 := (H.adm T hT).dist_le_two_of_mem h4 hw
  have h6 := Metric.mem_closedBall.1 hwr
  linarith [dist_triangle (centroid T) w (W H i s)]
theorem exists_W_strip {a : ℤ} {N : ℕ} {l h : ℝ} (hl : 50 ≤ l) (hh : 125 ≤ h) {z : R2d} (hz : z ∈ H.band a N l h) :
    ∃ i, a ≤ i ∧ i < a + N ∧ ∃ u : ℝ, 9 / 10 * l ≤ u ∧ u ≤ 13 / 10 * h ∧ dist z (W H i u) ≤ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨i, hi1, hi2, u, hu0, hu1, hd⟩ := exists_W H h1 h2
  obtain ⟨h5, h6⟩ := depth_W H i hu0 hu1
  have h7 := depth_lip (A := A) z (W H i u)
  have h8 := depth_lip (A := A) (W H i u) z
  rw [dist_comm] at h8
  exact ⟨i, hi1, hi2, u, by linarith, by linarith, hd⟩
theorem card_rest {a : ℤ} {N : ℕ} {F : Finset R2d} (hF : Sep (F : Set R2d)) {m U : ℝ} (hm : 11 ≤ m) (hU : 0 ≤ U) (hU' : U ≤ H.D / 40)
    (hUN : U + 4 * m + 11 ≤ N)
    (key : ∀ z ∈ F, (∃ i : ℤ, |(i : ℝ) - a| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5) ∨
      ∃ i : ℤ, |(i : ℝ) - (a + N : ℤ)| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5) : (F.card : ℝ) ≤ 40 * (m * N) := by
  classical
  have hs : ∀ P : R2d → Prop, Sep ((F.filter P : Finset R2d) : Set R2d) := fun P => hF.mono fun z hz => (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
  have hsub : F ⊆ (F.filter fun z => ∃ i : ℤ, |(i : ℝ) - a| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5) ∪
      F.filter fun z => ∃ i : ℤ, |(i : ℝ) - (a + N : ℤ)| ≤ m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ U ∧ dist z (W H i u) ≤ 5 := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact (key z hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  have c1 := card_end_le H (hs _) a (m := m) (by linarith) hU hU' fun z hz => (Finset.mem_filter.1 hz).2
  have c2 := card_end_le H (hs _) (a + N) (m := m) (by linarith) hU hU' fun z hz => (Finset.mem_filter.1 hz).2
  have h2 := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at h2
  have c4 : 4 * (4 * m + 11) ≤ 20 * m := by linarith
  have c6 := mul_le_mul c4 hUN (by linarith) (by linarith : 0 ≤ 20 * m)
  linarith
def idx (a : ℤ) (κ' : ℝ) (N K : ℕ) (n : ℕ) : ℤ := a + ⌈κ' * N + (1 - 2 * κ') * N / K * n⌉
theorem idx_bounds (a : ℤ) {κ' : ℝ} (h0 : 0 < κ') (h1 : κ' ≤ 1 / 10) (N : ℕ) {K n : ℕ} (hn : n < K) :
    κ' * N ≤ (idx a κ' N K n : ℝ) - a ∧ κ' * N - 1 ≤ (a : ℝ) + N - idx a κ' N K n := by
  have hK : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * n)
  have h3 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * n)
  have h4 : (0 : ℝ) ≤ (1 - 2 * κ') * N := mul_nonneg (by linarith) (by positivity)
  have h5 : (n : ℝ) ≤ K := by exact_mod_cast hn.le
  have h6 : (1 - 2 * κ') * N / K * n ≤ (1 - 2 * κ') * N := by
    calc (1 - 2 * κ') * N / K * n ≤ (1 - 2 * κ') * N / K * K := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := div_mul_cancel₀ _ hK.ne'
  have h7 : 0 ≤ (1 - 2 * κ') * N / K * n := by positivity
  rw [idx]
  push_cast
  constructor <;> linarith
theorem idx_step (a : ℤ) (κ' : ℝ) (N K n : ℕ) (x : ℝ) :
    |x - idx a κ' N K n| ≤ |x - a - κ' * N - (1 - 2 * κ') * N / K * n| + 1 := by
  have h2 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * n)
  have h3 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * n)
  rw [idx]
  push_cast
  have h4 := abs_le.1 (le_refl |x - a - κ' * N - (1 - 2 * κ') * N / K * n|)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2]
theorem idx_next (a : ℤ) {κ' : ℝ} (h0 : 0 < κ') (h1 : κ' ≤ 1 / 10) (N K n : ℕ) :
    |(idx a κ' N K n : ℝ) - idx a κ' N K (n + 1)| ≤ (N : ℝ) / K + 1 := by
  have h2 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * n)
  have h3 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * n)
  have h4 := Int.le_ceil (κ' * N + (1 - 2 * κ') * N / K * ((n + 1 : ℕ) : ℝ))
  have h5 := Int.ceil_lt_add_one (κ' * N + (1 - 2 * κ') * N / K * ((n + 1 : ℕ) : ℝ))
  have h6 : (1 - 2 * κ') * N / K * ((n + 1 : ℕ) : ℝ) = (1 - 2 * κ') * N / K * n + (1 - 2 * κ') * N / K := by
    push_cast
    ring
  have h7 : (1 - 2 * κ') * N / K ≤ (N : ℝ) / K := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h8 : 0 ≤ (1 - 2 * κ') * N / K := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  simp only [idx, Int.cast_add]
  rw [abs_le]
  constructor <;> linarith
theorem exists_grid_W {κ κ' lo hi : ℝ} (hκ0 : 0 < κ) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1 / 10) (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi ≤ 1 / 50)
    {K : ℕ} (hK : 8 / κ < K) (a : ℤ) (N : ℕ) (hN : 100 ≤ κ * N) (hND : (N : ℝ) ≤ H.D / 1000) : ∃ (I : ℕ → ℤ) (S : ℕ → ℝ),
    (∀ j < K * K, κ' * N ≤ (I j : ℝ) - a ∧ κ' * N - 1 ≤ (a : ℝ) + N - I j ∧ 9 / 10 * (lo * N) ≤ S j ∧ S j ≤ 13 / 10 * (hi * N)) ∧
    (∀ j < K * K, 0 < j → ∃ i < j, dist (W H (I i) (S i)) (W H (I j) (S j)) ≤ κ * N / 2) ∧
    ∀ (i : ℤ) (u : ℝ), κ' * N ≤ (i : ℝ) - a → κ' * N ≤ (a : ℝ) + N - i → 9 / 10 * (lo * N) ≤ u → u ≤ 13 / 10 * (hi * N) →
      ∃ j < K * K, dist (W H i u) (W H (I j) (S j)) ≤ κ * N / 2 := by
  have hK' : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hK'
  have hN1 : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : 0 < κ * N) hκ0.le
  have n5 : lo * N < hi * N := mul_lt_mul_of_pos_right hlh hN1
  have n6 : hi * N ≤ 1 / 50 * N := mul_le_mul_of_nonneg_right hhi hN1.le
  have n9 : 0 < lo * N := by positivity
  have n7 : (N : ℝ) / K ≤ κ * N / 8 := by
    rw [div_lt_iff₀ hκ0] at hK
    rw [div_le_iff₀ hK']
    nlinarith
  set b : ℝ := 13 / 10 * (hi * N) - 9 / 10 * (lo * N) with hb
  have hb0 : 0 < b := by linarith
  have hbN : b ≤ N := by linarith
  have hbK : b / K ≤ κ * N / 8 := (div_le_div_of_nonneg_right hbN hK'.le).trans n7
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ m, s m = 9 / 10 * (lo * N) + b / K * m := ⟨_, fun _ => rfl⟩
  have s1 : ∀ m, 9 / 10 * (lo * N) ≤ s m := fun m => by
    have : 0 ≤ b / K * m := by positivity
    linarith [hs m]
  have s2 : ∀ m < K, s m ≤ 13 / 10 * (hi * N) := fun m hm => by
    have h1 : (m : ℝ) ≤ K := by exact_mod_cast hm.le
    have h2 : b / K * m ≤ b := by
      calc b / K * m ≤ b / K * K := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = b := div_mul_cancel₀ _ hK'.ne'
    linarith [hs m]
  have s3 : ∀ m < K, s m ≤ H.D / 40 := fun m hm => by linarith [s2 m hm]
  have s0 : ∀ m, 0 ≤ s m := fun m => by linarith [s1 m]
  refine ⟨fun j => idx a κ' N K (j / K), fun j => s (j % K), fun j hj => ?_, fun j hj hj0 => ?_, fun i u h1 h2 h3 h4 => ?_⟩
  · obtain ⟨g3, g4⟩ := idx_bounds a hκ'0 hκ'1 N (Nat.div_lt_of_lt_mul hj)
    exact ⟨g3, g4, s1 _, s2 _ (Nat.mod_lt _ hK0)⟩
  · refine chain_enum (y := fun n m => W H (idx a κ' N K n) (s m)) hK0 (fun n m _ hm => ?_) (fun n m _ hm => ?_) hj hj0
    · have h1 := dist_W_W H (idx a κ' N K n) (idx a κ' N K (n + 1)) (s m) (s0 m) (s3 m hm)
      rw [sub_self, abs_zero, add_zero] at h1
      linarith [idx_next a hκ'0 hκ'1 N K n]
    · have h1 := dist_W_W H (idx a κ' N K n) (idx a κ' N K n) (s m) (s0 (m + 1)) (s3 (m + 1) hm)
      have h2 : s m - s (m + 1) = -(b / K) := by
        rw [hs, hs]
        push_cast
        ring
      rw [sub_self, abs_zero, mul_zero, zero_add, h2, abs_neg, abs_of_pos (by positivity)] at h1
      linarith
  · have e0 : κ' * N ≤ 1 / 10 * N := mul_le_mul_of_nonneg_right hκ'1 hN1.le
    have e1 : 0 < (1 - 2 * κ') * N := by linarith
    obtain ⟨n, hn, hn'⟩ := Price.Col.exists_round (b := (1 - 2 * κ') * N) (t := i - a - κ' * N) e1 hK0 (by linarith) (by linarith)
    obtain ⟨m, hm, hm'⟩ := Price.Col.exists_round (b := b) (t := u - 9 / 10 * (lo * N)) hb0 hK0 (by linarith) (by linarith)
    have e2 := idx_step a κ' N K n i
    have e3 : (1 - 2 * κ') * N / K ≤ (N : ℝ) / K := div_le_div_of_nonneg_right (by nlinarith) hK'.le
    have e4 := dist_W_W H i (idx a κ' N K n) u (s0 m) (s3 m hm)
    have e5 : u - s m = u - 9 / 10 * (lo * N) - b / K * m := by
      rw [hs]
      ring
    rw [e5] at e4
    have e6 : (K * n + m) / K = n := by
      rw [add_comm, Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt hm, zero_add]
    have e7 : (K * n + m) % K = m := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    refine ⟨K * n + m, by nlinarith, ?_⟩
    simp only [e6, e7]
    linarith
end
end St
noncomputable section
open St
theorem stripLattice : StripLattice := by
  intro lo hi hlo hlh hhi σ hσ ε hε
  obtain ⟨κ', hκ'0, hκ'1, hκ'2⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ 1 / 10 ∧ κ' ≤ ε / 100 :=
    ⟨min (1 / 10) (ε / 100), lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ' / 10 ∧ κ ≤ lo / 10 :=
    ⟨min (κ' / 10) (lo / 10), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / κ)
  obtain ⟨ϑ, hϑ, hchain⟩ := oneLatticeChain σ hσ (ε / 2) (by positivity) (1 / 2) (by norm_num) (K * K)
  refine ⟨ϑ * κ, by positivity, max (1 / ϑ / κ) (100 / κ), fun A H a N hN hND hex => ?_⟩
  have hD := D_pos H
  have n1 : 1 / ϑ ≤ κ * N := by
    have := (div_le_iff₀ hκ0).1 ((le_max_left _ _).trans hN)
    linarith
  have n2 : 100 ≤ κ * N := by
    have := (div_le_iff₀ hκ0).1 ((le_max_right _ _).trans hN)
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have n3 : 10 * (κ * N) ≤ κ' * N := by nlinarith
  have n4 : 10 * (κ * N) ≤ lo * N := by nlinarith
  have n5 : lo * N ≤ hi * N := mul_le_mul_of_nonneg_right hlh.le hN0
  have n6 : hi * N ≤ 1 / 50 * N := mul_le_mul_of_nonneg_right hhi hN0
  have n8 : κ' * N ≤ 1 / 10 * N := mul_le_mul_of_nonneg_right hκ'1 hN0
  obtain ⟨I, S, g1, g2, g3⟩ := exists_grid_W H hκ0 hκ'0 hκ'1 hlo hlh hhi hK a N n2 hND
  obtain ⟨θ, p, hfit⟩ := hchain A H.tri (fun j => W H (I j) (S j)) (fun _ => κ * N) (κ * N) n1 H.hoop.sep H.del
    (fun j _ => ⟨by linarith, le_rfl⟩)
    (fun j hj hj0 => by
      obtain ⟨i, hi, hd⟩ := g2 j hj hj0
      refine ⟨i, hi, W H (I j) (S j), Set.subset_inter (Metric.closedBall_subset_closedBall' ?_) (Metric.closedBall_subset_closedBall (by linarith))⟩
      rw [dist_comm]
      linarith)
    (fun j hj => by
      obtain ⟨h1, h2, h3, h4⟩ := g1 j hj
      refine ⟨cleanOn_W H _ (by linarith) (by linarith) (by linarith), ?_⟩
      refine (exMeet_W H (a := a) (N := N) (l := lo * N / 2) (h := 3 / 2 * hi * N) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)).trans (hex.trans (le_of_eq (by ring))))
  refine ⟨θ, p, ?_⟩
  have hbd : Bornology.IsBounded (H.band a N (lo * N) (hi * N) ∩ H.ends a N) :=
    ((Set.Finite.isCompact_convexHull ℝ A.finite_toSet).isBounded).subset fun z hz => hz.1.1
  refine (fits_add (m' := ε / 2 * (N : ℝ) ^ 2) hfit (sep_unitLattice θ p) H.hoop.sep hbd fun F hF hFU => ?_).mono subset_rfl le_rfl ?_
  · refine (card_rest H (a := a) (N := N) hF (m := κ' * N) (U := 13 / 10 * (hi * N)) (by linarith) (by linarith) (by linarith) (by linarith)
      fun z hz => ?_).trans ?_
    · obtain ⟨hzU, hzV⟩ := hFU z hz
      obtain ⟨i, i1, i2, u, u1, u2, hd⟩ := exists_W_strip H (by linarith) (by linarith) hzU.1
      have i3 : (a : ℝ) ≤ i := by exact_mod_cast i1
      have i4 : (i : ℝ) < a + N := by exact_mod_cast i2
      rcases le_or_gt ((i : ℝ) - a) (κ' * N) with h1 | h1
      · exact Or.inl ⟨i, by rwa [abs_of_nonneg (by linarith)], u, by linarith, u2, hd⟩
      rcases le_or_gt ((a : ℝ) + N - i) (κ' * N) with h2 | h2
      · refine Or.inr ⟨i, ?_, u, by linarith, u2, hd⟩
        push_cast
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact h2
      · obtain ⟨j, hj, hj'⟩ := g3 i u h1.le h2.le u1 u2
        refine absurd (Set.mem_iUnion₂.2 ⟨j, hj, Metric.mem_closedBall.2 ?_⟩) hzV
        linarith [dist_triangle z (W H i u) (W H (I j) (S j))]
    · have c7 : κ' * N * N ≤ ε / 100 * N * N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ'2 hN0) hN0
      have c8 : 0 ≤ ε * (N : ℝ) ^ 2 := by positivity
      linarith
  · have h1 : (κ * N) ^ 2 ≤ (N : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      linarith
    nlinarith
end
end Rim
end E99Hoop
end

section -- E99Hoop.ShortRun.FirstRun
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Fr
open Rim Price
noncomputable section
theorem tiltDist_sub_le (x y x' y' : ℝ) : tiltDist (x - y) (x' - y') ≤ |x - x'| + tiltDist y y' := by
  have h1 := tiltDist_triangle (x - y) (x' - y) (x' - y')
  have h2 := tiltDist_le_abs (x - y) (x' - y)
  rw [sub_sub_sub_cancel_right] at h2
  have h3 : tiltDist (x' - y) (x' - y') = tiltDist y' y := by
    rw [tiltDist, tiltDist, sub_sub_sub_cancel_left]
  rw [h3, tiltDist_comm y' y] at h1
  linarith
theorem disk_slab {α ι s : ℝ} (hι : 0 < ι) (hι1 : ι ≤ 1 / 100) (hs : 0 < s) {y : R2d} (hy : dist y ((1 - 3 / 2 * ι * s) • e α) ≤ ι * s / 10) :
    y ∈ slab (e α) (α - π / 2) (3 / 5 * s) (-(3 * ι) * s) (-(ι / 2) * s) := by
  have hιs : 0 < ι * s := mul_pos hι hs
  have hιs1 : ι * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hι1 hs.le
  have p0 : pos (e α) (α - π / 2) ((1 - 3 / 2 * ι * s) • e α) = 0 := by
    rw [pos, show (1 - 3 / 2 * ι * s) • e α - e α = (-(3 / 2 * ι * s)) • e α by module, real_inner_smul_left, inner_e_e, sub_sub_cancel,
      Real.cos_pi_div_two, mul_zero]
  have l0 : lvl (e α) (α - π / 2) ((1 - 3 / 2 * ι * s) • e α) = -(3 / 2 * ι * s) := by
    rw [lvl, show (1 - 3 / 2 * ι * s) • e α - e α = (-(3 / 2 * ι * s)) • e α by module, real_inner_smul_left, sub_add_cancel, inner_e_e, sub_self,
      Real.cos_zero, mul_one]
  have h1 := (abs_pos_sub_le (e α) (α - π / 2) y ((1 - 3 / 2 * ι * s) • e α)).trans hy
  have h2 := abs_le.1 ((abs_lvl_sub_le (e α) (α - π / 2) y ((1 - 3 / 2 * ι * s) • e α)).trans hy)
  rw [p0, sub_zero] at h1
  rw [l0] at h2
  rw [mem_slab]
  exact ⟨by linarith, by linarith, by linarith⟩
theorem mem_scaled_slab {R : ℝ} (hR : 0 < R) {o x z : R2d} {φ l a c : ℝ} (h : R⁻¹ • (z - o) ∈ slab x φ l a c) :
    z ∈ slab (o + R • x) φ (R * l) (R * a) (R * c) := by
  rw [mem_slab] at h ⊢
  rw [pos_scale hR.ne', lvl_scale hR.ne', abs_mul, abs_of_pos hR]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hR.le, mul_le_mul_of_nonneg_left h.2.1 hR.le, mul_le_mul_of_nonneg_left h.2.2 hR.le⟩
theorem run_over_arc : ∃ σ₀ > 0, ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i →
    ∀ ι σ ϑ N₀ : ℝ, 0 < ι → ι ≤ 1 / 100 → 0 < σ → σ ≤ σ₀ → 0 < ϑ →
      (∀ (A : Finset R2d) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 → H.Clean ι ϑ a N → ∃ (θ : ℝ) (p : R2d), H.FitsStrip ι σ a N θ p) →
      ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∃ (H : RimData (A n)) (a : ℤ) (N : ℕ) (θr : ℝ) (p : R2d),
        NearRun H (L.o n) α s (ι * s / 100) a N ∧ H.Clean ι ϑ a N ∧ H.FitsStrip ι σ a N θr p ∧ H.cost ι a N ≤ (L.a α * (1 + 10 * ι) + ε) * N ∧
        tiltDist θr (L.θ i) ≤ s / 10 := by
  obtain ⟨σa, hσa, Ha, C, hD5⟩ := latticeUnique
  have hcol := collar_of oneLatticeChain latticeUnique
  refine ⟨min σa (1 / 40000), by positivity, fun A hA L i => ?_⟩
  filter_upwards [L.a_lim, inner_mass_zero L.μ] with α ha hm hi ι σ ϑ N₀ hι hι1 hσ hσ0 hϑ hlat ε hε
  have hσ1 : σ ≤ σa := hσ0.trans (min_le_left _ _)
  have hσ2 : σ ≤ 1 / 40000 := hσ0.trans (min_le_right _ _)
  have hR := hA.radius_top
  have hLD := hA.limData L
  have ha0 : 0 ≤ L.a α := by
    refine ge_of_tendsto ha ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    positivity
  obtain ⟨ϑ', hϑ', hc⟩ := hcol (3 / 5) (-(3 * ι)) (-(ι / 2)) (ι / 4) (by norm_num) (by linarith) (by positivity) σa hσa (ι ^ 2 / 10000) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / 2 + 4 * ι := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by rw [hk]; linarith
  have e1 := (hm.comp (tendsto_mul_nhdsGT hk0)).eventually_lt_const (show 0 < ϑ / 8 by positivity)
  have e2 := (ha.comp (tendsto_mul_nhdsGT hk0)).eventually_lt_const (show L.a α < L.a α + ε / 4 by linarith)
  have e3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 1000 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [rim_collar_small hι (by linarith) hm hi hϑ', e1, e2, e3, self_mem_nhdsWithin] with s s1 e1 e2 e3 hs
  have hs : 0 < s := hs
  rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at e1 e2
  have hιs : 0 < ι * s := mul_pos hι hs
  have hιs1 : ι * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right hι1 hs.le
  have hks : k * s ≤ s := mul_le_of_le_one_left hs.le hk1
  obtain ⟨d, ⟨C', n1⟩, f1⟩ := hc A hA L i (e α) (α - π / 2) s hs s1.1
    (by rw [measureReal_def, ← Measure.restrict_eq_self _ s1.1, ← measureReal_def]; exact s1.2.1) s1.2.2
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = Metric.closedBall (e α) (k * s) ∩ Metric.closedBall (0 : R2d) (1 - ι * s / 4) := ⟨_, rfl⟩
  have hK₁c : IsCompact K₁ := by rw [hK₁]; exact (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall
  have hK₁m : L.μ.real K₁ ≤ ϑ * s / 4 := by
    have h1 : K₁ ⊆ Metric.ball 0 1 := by
      rw [hK₁]
      exact Set.inter_subset_right.trans (Metric.closedBall_subset_ball (by linarith))
    have h2 : L.μ.real K₁ = (L.μ.restrict (Metric.ball 0 1)).real K₁ := by
      rw [measureReal_def, measureReal_def, Measure.restrict_eq_self _ h1]
    rw [h2]
    have h3 : (L.μ.restrict (Metric.ball 0 1)).real K₁ ≤ (L.μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e α) (k * s)) :=
      measureReal_mono (by rw [hK₁]; exact Set.inter_subset_left)
    have h4 : ϑ / 8 * (2 * (k * s)) ≤ ϑ / 8 * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hθ0 : ∀ᶠ n in atTop, C * σa / (ι * s / 10 * radius (A n)) ≤ s / 30 := by
    filter_upwards [hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (C * σa / (s / 30) / (ι * s / 10))] with n h1 h2
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [exists_nearRun hA L α hs (show 0 < ι * s / 100 by positivity), exIn_compact hLD hK₁c (show 0 < ϑ * s / 4 by positivity),
    exIn_compact hLD (isCompact_closedBall (e α) (k * s)) (show 0 < ε * s / 4 by positivity), f1, n1,
    (L.dir_lim i).eventually_lt_const (show 0 < s / 30 by positivity), hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (2 * N₀ / s),
    hR.eventually_ge_atTop (320 / s), hR.eventually_ge_atTop (Ha / (ι * s / 10)), hR.eventually_ge_atTop (C' / (s / 30)), hθ0]
    with n g1 g2 g3 f1 n1 n2 r0 r1 r2 r3 r4 r5
  obtain ⟨H, hH, a, N, hN⟩ := g1
  rw [div_le_iff₀ (by positivity)] at r1 r2 r3 r4
  obtain ⟨R, hRe⟩ : ∃ R, R = radius (A n) := ⟨_, rfl⟩
  have hδ : 0 < ι * s / 100 := by positivity
  have hsR : 0 < s * R := by rw [hRe]; positivity
  have hιR : 0 < ι * s * R := by rw [hRe]; positivity
  have hιR1 : ι * s * R ≤ 1 / 100 * (s * R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hι1 hsR.le
  have len := abs_le.1 hN.len
  rw [← hRe] at len r0 r1 r2 r3 r4 r5 n1 f1 g2 g3
  have len1 : s * R - ι * s * R / 100 ≤ N := by linarith
  have len2 : (N : ℝ) ≤ s * R + ι * s * R / 100 := by linarith
  have ιN1 := mul_le_mul_of_nonneg_left len1 hι.le
  have ιN2 := mul_le_mul_of_nonneg_left len2 hι.le
  have ιιR : ι * (ι * s * R) ≤ 1 / 100 * (ι * s * R) := mul_le_mul_of_nonneg_right hι1 hιR.le
  have hDR : H.D = 2 * R := by rw [hRe, ← D_half H]; ring
  have hclean : H.Clean ι ϑ a N := by
    refine le_trans (b := (ϑ * s / 4 + ϑ * s / 4) * R) ?_ ?_
    · rw [hH]
      refine (g2 _ fun z hz => ?_).trans (mul_le_mul_of_nonneg_right (by linarith) r0.le)
      have h1 := hN.scaled (l₂ := ι * s * (2 / 5)) (h₂ := ι * s * (301 / 100) + ι * s * (1 / 50)) (by positivity) (by rw [← hRe]; linarith) (by rw [← hRe]; linarith) hz
      rw [← hRe] at h1
      rw [hK₁, hk]
      exact ⟨Metric.mem_closedBall.2 (h1.1.trans (by linarith)), by rw [Metric.mem_closedBall, dist_zero_right]; exact h1.2.trans (by linarith)⟩
    · have : ϑ * (s * R / 2) ≤ ϑ * N := mul_le_mul_of_nonneg_left (by linarith) hϑ.le
      linarith
  obtain ⟨θr, p, hfit⟩ := hlat (A n) H a N (by linarith) (by rw [hDR]; linarith [mul_le_mul_of_nonneg_right e3.le r0.le]) hclean
  refine ⟨H, a, N, θr, p, hN, hclean, hfit, ?_, ?_⟩
  ·
    refine le_trans (b := (L.μ.real (Metric.closedBall (e α) (k * s)) + ε * s / 4) * R) ?_ ?_
    · rw [RimData.cost, hH]
      refine g3 _ fun z hz => ?_
      have h1 := hN.scaled (l₂ := 0) (h₂ := ι * s * (301 / 100) + ι * s * (1 / 50)) (by positivity) (by rw [zero_mul]) (by rw [← hRe]; linarith) hz
      rw [← hRe] at h1
      rw [hk]
      exact Metric.mem_closedBall.2 (h1.1.trans (by linarith))
    · have h1 : (L.μ.real (Metric.closedBall (e α) (k * s)) + ε * s / 4) * R ≤ ((L.a α + ε / 4) * (2 * (k * s)) + ε * s / 4) * R :=
        mul_le_mul_of_nonneg_right (by linarith) r0.le
      have h2 : (L.a α * (1 + 10 * ι) + ε) * (s * R - ι * s * R / 100) ≤ (L.a α * (1 + 10 * ι) + ε) * N := mul_le_mul_of_nonneg_left len1 (by positivity)
      refine h1.trans (le_trans ?_ h2)
      have h3 : 0 ≤ L.a α * (ι * s * R) := by positivity
      have h4 : L.a α * (ι * (ι * s * R)) ≤ L.a α * (1 / 100 * (ι * s * R)) := mul_le_mul_of_nonneg_left ιιR ha0
      have h5 : ε * (ι * s * R) ≤ ε * (1 / 100 * (s * R)) := mul_le_mul_of_nonneg_left hιR1 hε.le
      have h6 : 0 < ε * (s * R) := by positivity
      have e4 : ((L.a α + ε / 4) * (2 * (k * s)) + ε * s / 4) * R =
          L.a α * (s * R) + 8 * (L.a α * (ι * s * R)) + 1 / 2 * (ε * (s * R)) + 2 * (ε * (ι * s * R)) := by rw [hk]; ring
      have e5 : (L.a α * (1 + 10 * ι) + ε) * (s * R - ι * s * R / 100) =
          L.a α * (s * R) + (10 - 1 / 100) * (L.a α * (ι * s * R)) - 1 / 10 * (L.a α * (ι * (ι * s * R))) + ε * (s * R) - 1 / 100 * (ε * (ι * s * R)) := by ring
      rw [e4, e5]
      linarith
  ·
    obtain ⟨oL, f1⟩ := f1
    have hH0 : 0 < ι * s / 10 * R := by positivity
    have t1 : tiltDist θr (d n) ≤ C * σa / (ι * s / 10 * R) := by
      refine hD5 (A n) (L.o n + R • ((1 - 3 / 2 * ι * s) • e α)) (ι * s / 10 * R) σa θr (d n) p oL (by linarith) hH0 hσa.le le_rfl (hLD.sep n) ?_ ?_
      · refine Fits.mono hfit (fun z hz => ?_) hσ1 ?_
        · have h1 : z ∈ Limit.bigDisk A L.o n ((1 - 3 / 2 * ι * s) • e α) (ι * s / 10) := by
            rw [Limit.bigDisk, ← hRe, mul_comm R]
            exact hz
          rw [Limit.mem_bigDisk (by rw [← hRe]; exact r0), Metric.mem_closedBall] at h1
          refine hN.disk (by linarith) (by linarith) (u := 3 / 2 * ι * s) (t := ι * s / 10) (by positivity) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ h1
          · rw [← hRe]; linarith
          · rw [← hRe]; linarith
          · rw [← hRe]; linarith
        · have h1 : (N : ℝ) ≤ 2 * (s * R) := by linarith
          have h2 : (N : ℝ) ^ 2 ≤ (2 * (s * R)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          have h3 : σ * ι ^ 2 * (N : ℝ) ^ 2 ≤ 1 / 40000 * ι ^ 2 * (2 * (s * R)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hσ2 (sq_nonneg _)) h2 (by positivity) (by positivity)
          exact h3.trans (le_of_eq (by ring))
      · refine Fits.mono f1 (fun z hz => ?_) le_rfl (le_of_eq (by ring))
        have h1 : z ∈ Limit.bigDisk A L.o n ((1 - 3 / 2 * ι * s) • e α) (ι * s / 10) := by
          rw [Limit.bigDisk, ← hRe, mul_comm R]
          exact hz
        rw [Limit.mem_bigDisk (by rw [← hRe]; exact r0), Metric.mem_closedBall, ← hRe] at h1
        exact mem_scaled_slab r0 (disk_slab hι hι1 hs h1)
    have t2 : tiltDist (d n) (L.dir i n) ≤ s / 30 := le_of_mul_le_mul_left (by linarith) r0
    have t3 := tiltDist_triangle θr (d n) (L.θ i)
    have t4 := tiltDist_triangle (d n) (L.dir i n) (L.θ i)
    linarith
end
end Fr
end ShortRun
end E99Hoop
noncomputable section
open E99Hoop
open E99Hoop.ShortRun
open E99Hoop.ShortRun.Fr
open Rim Price
theorem E99Hoop.ShortRun.firstRun : FirstRun := by
  obtain ⟨σ₀, hσ₀, h⟩ := E99Hoop.ShortRun.Fr.run_over_arc
  refine ⟨σ₀, hσ₀, fun A hA L i => ?_⟩
  filter_upwards [h A hA L i] with α h hi ι σ ϑ N₀ hι hι1 hσ hσ1 hϑ hlat ε hε
  obtain ⟨s₁, hs₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h hi ι σ ϑ N₀ hι hι1 hσ hσ1 hϑ hlat ε hε)
  have hs₁ : 0 < s₁ := hs₁
  refine ⟨2 / 3 * s₁, by positivity, fun ρ hρ hρ1 => ?_⟩
  have h2 : ∀ᶠ n in atTop, _ := h1 (show 3 / 2 * ρ ∈ Set.Ioc 0 s₁ from ⟨by positivity, by linarith⟩)
  filter_upwards [h2] with n ⟨H, a, N, θr, p, hN, h3, h4, h5, h6⟩
  have hR := radius_pos H
  have hRρ : 0 < ρ * radius (A n) := by positivity
  have hιρ : ι * ρ ≤ 1 / 100 * ρ := mul_le_mul_of_nonneg_right hι1 hρ.le
  have hιR : ι * ρ * radius (A n) ≤ 1 / 100 * (ρ * radius (A n)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hι1 hRρ.le
  have len := abs_le.1 hN.len
  have hDR : H.D = 2 * radius (A n) := by rw [← D_half H]; ring
  refine ⟨H, a, N, θr, p, by rw [hDR]; linarith, by rw [hDR]; linarith, h3, h4, h5, fun j hj1 hj2 => ?_⟩
  have h7 := hN.side_dir hj1 hj2
  have h8 := tiltDist_sub_le (H.α j) θr (α + π / 2) (L.θ i)
  rw [HoopLimit.tilt]
  linarith
end
namespace E99Hoop
namespace ShortRun
namespace Fr
open Rim Price
noncomputable section
end
end Fr
end ShortRun
end E99Hoop
end

section -- E99Hoop.ShortRun.StripArea
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.ShortRun
noncomputable section
namespace St
theorem sum_card_le {β : Type*} (J : Finset β) {D : β → Set R2d} (hD : (J : Set β).PairwiseDisjoint D) (B : Finset R2d) [∀ j, DecidablePred (· ∈ D j)] :
    ∑ j ∈ J, ((B.filter (· ∈ D j)).card : ℝ) ≤ B.card := by
  classical
  have h1 : (J : Set β).PairwiseDisjoint fun j => B.filter (· ∈ D j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    exact Set.disjoint_left.1 (hD hi hj hij) (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have h2 := Finset.card_biUnion h1
  have h3 : (J.biUnion fun j => B.filter (· ∈ D j)).card ≤ B.card := Finset.card_le_card fun z hz => by
    obtain ⟨j, -, h⟩ := Finset.mem_biUnion.1 hz
    exact (Finset.mem_filter.1 h).1
  rw [h2] at h3
  exact_mod_cast h3
theorem mem_scaled_ball {R : ℝ} (hR : 0 < R) {x p : R2d} {s : ℝ} : p ∈ Metric.closedBall (R • x) (R * s) ↔ R⁻¹ • p ∈ Metric.closedBall x s := by
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm]
  have h1 : p - R • x = R • (R⁻¹ • p - x) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_le_mul_iff_right₀ hR
def Far (R : ℕ → ℝ) (Y : ℕ → Finset R2d) (t : ℕ → ℝ) (σ K : ℝ) (z : R2d) (s : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) (Y n : Set R2d) (Metric.closedBall (R n • z) (R n * s)) σ (1 / 100 * (R n * s) ^ 2) ∧
    K / s < R n * tiltDist θ (t n)
theorem area_le : ∃ σa > 0, ∃ K : ℝ, ∀ {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {t : ℕ → ℝ} {U P : Set R2d} {V : ℕ → Set R2d} {m : ℝ}, Tendsto R atTop atTop →
    (∀ n, Sep (Y n : Set R2d)) → IsOpen U → P ⊆ U → (∀ n, scaled (R n) U ⊆ V n) →
    (∀ n, ∃ oL : R2d, Fits (unitLattice (t n) oL) (Y n : Set R2d) (V n) σa (m * R n ^ 2)) →
    (∀ᵐ z, z ∈ P → ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → Far R Y t σa K z s) → volume P ≤ ENNReal.ofReal (200 * π * m) := by
  classical
  obtain ⟨σa, hσa, Ha, C, hD⟩ := latticeUnique
  refine ⟨σa, hσa, C * σa, fun {R Y t U P V m} hR hsep hU hPU hV hfit hfar => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  let S' : Set R2d := {z | ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧ Far R Y t σa (C * σa) z s}
  have hSS' : volume P ≤ volume S' := by
    refine measure_mono_ae ?_
    filter_upwards [hfar] with z hz hzP
    obtain ⟨s₀, hs₀, h1⟩ := hz hzP
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hU z (hPU hzP)
    refine ⟨min s₀ δ, lt_min hs₀ hδ, fun s hs hsm => ⟨?_, ?_⟩⟩
    · exact (Metric.closedBall_subset_ball (hsm.trans_le (min_le_right _ _))).trans h2
    · exact h1 s hs (hsm.le.trans (min_le_left _ _))
  have hS'ex : ∀ z ∈ S', ∃ δ > 0, ∀ s, 0 < s → s < δ → Metric.closedBall z s ⊆ U ∧ Far R Y t σa (C * σa) z s := fun z hz => hz
  choose! δ hδ hball using hS'ex
  obtain ⟨T, r, hTc, hTS, hr, hcov, hdisj⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae (volume : Measure R2d) (fun _ => Set.univ) S'
    (fun z _ ε hε => ⟨ε / 2, Set.mem_univ _, by constructor <;> linarith⟩) δ hδ
  have hr0 : ∀ z ∈ T, 0 < r z := fun z hz => (hr z hz).2.1
  have hrδ : ∀ z ∈ T, r z < δ z := fun z hz => (hr z hz).2.2
  have : Countable T := hTc.to_subtype
  have h1 : volume S' ≤ ∑' z : T, volume (Metric.closedBall (z : R2d) (r z)) := by
    calc volume S' ≤ volume (S' \ ⋃ z ∈ T, Metric.closedBall z (r z)) + volume (⋃ z ∈ T, Metric.closedBall z (r z)) :=
          (measure_mono (by intro z hz; by_cases h : z ∈ ⋃ z ∈ T, Metric.closedBall z (r z); exacts [Or.inr h, Or.inl ⟨hz, h⟩])).trans (measure_union_le _ _)
      _ ≤ _ := by
          rw [hcov, zero_add]
          exact measure_biUnion_le _ hTc _
  have h2 := hcon.trans_le (hSS'.trans h1)
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at h2
  obtain ⟨J, hJ⟩ := h2
  have hJ' : 200 * π * m < ∑ z ∈ J, π * r z ^ 2 := by
    have h3 : ∑ z ∈ J, volume (Metric.closedBall (z : R2d) (r z)) = ENNReal.ofReal (∑ z ∈ J, π * r z ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ofReal_measureReal measure_closedBall_lt_top.ne, Dens.volume_real_closedBall _ (hr0 z z.2).le]
    rw [h3] at hJ
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hJ).1
  have hev : ∀ᶠ n in atTop, ∀ z ∈ J, (∃ (θ : ℝ) (o : R2d), Fits (unitLattice θ o) (Y n : Set R2d) (Metric.closedBall (R n • (z : R2d)) (R n * r z)) σa
      (1 / 100 * (R n * r z) ^ 2) ∧ C * σa / r z < R n * tiltDist θ (t n)) ∧ Ha / r z ≤ R n := by
    refine (Finset.eventually_all J).2 fun z _ => ?_
    exact ((hball z (hTS z.2) (r z) (hr0 z z.2) (hrδ z z.2)).2).and (hR.eventually_ge_atTop _)
  obtain ⟨n, hn, hRn⟩ := (hev.and (hR.eventually_gt_atTop 0)).exists
  obtain ⟨oL, B, B', hB, hB', hYL, hLY⟩ := hfit n
  let D : T → Set R2d := fun z => Metric.closedBall (R n • (z : R2d)) (R n * r z)
  have hDd : (J : Set T).PairwiseDisjoint D := by
    intro z _ w _ hzw
    refine Set.disjoint_left.2 fun p h1 h2 => ?_
    exact Set.disjoint_left.1 (hdisj z.2 w.2 fun h => hzw (Subtype.ext h)) ((mem_scaled_ball hRn).1 h1) ((mem_scaled_ball hRn).1 h2)
  obtain ⟨z, hz, h3, h4⟩ : ∃ z ∈ J, ((B.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100 ∧ ((B'.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100 := by
    by_contra! hno
    have h5 : ∑ z ∈ J, (R n * r z) ^ 2 / 100 ≤ ∑ z ∈ J, (((B.filter (· ∈ D z)).card : ℝ) + ((B'.filter (· ∈ D z)).card : ℝ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have h6 : (0 : ℝ) ≤ (B.filter (· ∈ D z)).card := Nat.cast_nonneg _
      have h7 : (0 : ℝ) ≤ (B'.filter (· ∈ D z)).card := Nat.cast_nonneg _
      by_cases h8 : ((B.filter (· ∈ D z)).card : ℝ) ≤ (R n * r z) ^ 2 / 100
      · linarith [hno z hz h8]
      · linarith [not_le.1 h8]
    rw [Finset.sum_add_distrib] at h5
    have h6 := sum_card_le J hDd B
    have h7 := sum_card_le J hDd B'
    have h8 : ∑ z ∈ J, (R n * r z) ^ 2 / 100 = R n ^ 2 * (∑ z ∈ J, π * r z ^ 2) / (100 * π) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      field_simp
    have h9 : R n ^ 2 * (∑ z ∈ J, π * r z ^ 2) / (100 * π) ≤ 2 * (m * R n ^ 2) := by linarith
    rw [div_le_iff₀ (by positivity)] at h9
    have h10 := mul_lt_mul_of_pos_left hJ' (show 0 < R n ^ 2 by positivity)
    linarith
  obtain ⟨⟨θ, o, h5, h6⟩, h8⟩ := hn z hz
  have hrz := hr0 z z.2
  have h7 : D z ⊆ V n := fun p hp => hV n ((hball z (hTS z.2) (r z) hrz (hrδ z z.2)).1 ((mem_scaled_ball hRn).1 hp))
  have h9 : Fits (unitLattice (t n) oL) (Y n : Set R2d) (D z) σa ((R n * r z) ^ 2 / 100) := by
    refine ⟨B.filter (· ∈ D z), B'.filter (· ∈ D z), h3, h4, fun y hy hyB => ?_, fun y hy hyB => ?_⟩
    · exact hYL y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
    · exact hLY y ⟨hy.1, h7 hy.2⟩ fun h => hyB (Finset.mem_filter.2 ⟨h, hy.2⟩)
  have h10 := hD (Y n) (R n • (z : R2d)) (R n * r z) σa θ (t n) o oL ((div_le_iff₀ hrz).1 h8) (by positivity) hσa.le le_rfl (hsep n)
    (h5.mono subset_rfl le_rfl (by linarith)) h9
  have h11 := mul_le_mul_of_nonneg_left h10 hRn.le
  have h12 : R n * (C * σa / (R n * r z)) = C * σa / r z := by field_simp
  rw [h12] at h11
  exact absurd h6 (not_lt.2 h11)
end St
end
end E99Hoop.ShortRun
end

section -- E99Hoop.Box.LemmaA
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Box
noncomputable section
namespace Mo
theorem eq_zero_of_sqrt_three {k m : ℤ} (h : √3 * k = m) : k = 0 := by
  by_contra hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine (Nat.prime_three.irrational_sqrt) ⟨(m : ℚ) / k, ?_⟩
  push_cast
  rw [← h]
  field_simp
theorem noCoincidence_pi_six : NoCoincidence (π / 6) := by
  intro q h0 h1
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_dualLat_iff.1 h0
  obtain ⟨⟨p, hp⟩, k, hk⟩ := mem_dualLat_iff.1 h1
  rw [zero_add] at hn
  rw [show π / 6 + π / 3 = π / 2 by ring] at hk
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add] at hm hn hp hk
  have hk0 : k = 0 := eq_zero_of_sqrt_three (m := 2 * n - m) (by
    push_cast
    rw [← hk, ← hn, ← hm]
    ring)
  have hm0 : m = 0 := eq_zero_of_sqrt_three (m := 2 * p - k) (by
    push_cast
    rw [← hk, ← hp, ← hm]
    ring)
  refine ext2 ?_ ?_
  · rw [hm, hm0]
    simp
  · rw [hk, hk0]
    simp
theorem isWindow_shift {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {z₀ : R2d} {φ ℓ h η τ : ℝ} (hY : Sep (Y : Set R2d)) (hd : IsDelaunay Y 𝒯)
    (hc : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10)))
    (hu : ∃ (θ : ℝ) (o : R2d), tiltDist θ 0 ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) η (η * h * ℓ ^ 2))
    (hl : ∃ (θ : ℝ) (o : R2d), tiltDist θ τ ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) η (η * h * ℓ ^ 2)) :
    IsWindow (mv (shift (-z₀)) Y) (mvT (shift (-z₀)) 𝒯) φ ℓ h η τ := by
  have hs : ∀ l a c, slab 0 φ l a c = shift (-z₀) '' slab z₀ φ l a c := fun l a c => by rw [shift_slab, neg_add_cancel]
  refine ⟨sep_mv hY, isDelaunay_mv hd, ?_, ?_, ?_⟩
  · rw [hs]
    exact cleanOn_mv hc
  · obtain ⟨θ, o, h1, h2⟩ := hu
    refine ⟨θ, -z₀ + o, h1, ?_⟩
    rw [hs, ← shift_lattice]
    exact fits_mv h2
  · obtain ⟨θ, o, h1, h2⟩ := hl
    refine ⟨θ, -z₀ + o, h1, ?_⟩
    rw [hs, ← shift_lattice]
    exact fits_mv h2
theorem windowEx_shift {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (hd : IsDelaunay Y 𝒯) (z₀ : R2d) (φ ℓ h : ℝ) :
    windowEx (mvT (shift (-z₀)) 𝒯) φ ℓ h = exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ)) := by
  rw [← exIn_mv (f := shift (-z₀)) hd, shift_slab, neg_add_cancel, windowEx]
theorem mir_zero : mir 0 = 0 := ext2 (by simp) (by simp)
theorem mirr_slab_zero (φ l a c : ℝ) : mirr '' slab 0 φ l a c = slab 0 (-φ) l a c := by rw [mirr_slab, mir_zero]
theorem isWindow_mirr {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} {φ ℓ h η : ℝ} (H : IsWindow Y 𝒯 φ ℓ h η (π / 6)) :
    IsWindow (mv mirr Y) (mvT mirr 𝒯) (-φ) ℓ h η (π / 6) where
  sep := sep_mv H.sep
  del := isDelaunay_mv H.del
  clean := by
    rw [← mirr_slab_zero]
    exact cleanOn_mv H.clean
  up := by
    obtain ⟨θ, o, h1, h2⟩ := H.up
    refine ⟨-θ, mir o, by rwa [tiltDist_neg_zero], ?_⟩
    rw [← mirr_slab_zero, ← mirr_lattice]
    exact fits_mv h2
  low := by
    obtain ⟨θ, o, h1, h2⟩ := H.low
    refine ⟨-θ, mir o, by rwa [tiltDist_neg_pi_six], ?_⟩
    rw [← mirr_slab_zero, ← mirr_lattice]
    exact fits_mv h2
theorem windowEx_mirr {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (hd : IsDelaunay Y 𝒯) (φ ℓ h : ℝ) : windowEx (mvT mirr 𝒯) (-φ) ℓ h = windowEx 𝒯 φ ℓ h := by
  rw [windowEx, windowEx, ← mirr_slab_zero, exIn_mv hd]
theorem zigzag_price (hz : ZigzagWall) : ∃ η₁ > 0, ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ ℓ₀ : ℝ, ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (φ ℓ : ℝ), 1 ≤ ℓ → ℓ₀ ≤ ℓ →
    1 / 2 ≤ Real.cos φ → IsWindow Y 𝒯 φ ℓ η η (π / 6) → Real.cos φ * (cStar - C * √η) * ℓ ≤ windowEx 𝒯 φ ℓ η := by
  obtain ⟨η₁, h1, C, hC⟩ := hz 2
  refine ⟨η₁, h1, C, fun η hη hη1 => ?_⟩
  obtain ⟨L₀, r, hr, h2⟩ := hC (π / 6) noCoincidence_pi_six η hη hη1
  refine ⟨L₀ / η, fun Y 𝒯 φ ℓ hℓ hℓ0 hφ H => ?_⟩
  have hL : L₀ ≤ η * ℓ := by
    rw [div_le_iff₀ hη] at hℓ0
    linarith
  have hc : 0 < Real.cos φ := by linarith
  have hℓp : 0 < ℓ := by linarith
  have hlam : 0 ≤ 1 / (2 * Real.cos φ) := by positivity
  have hsum : 1 / (2 * Real.cos φ) + 1 / (2 * Real.cos φ) = 1 / Real.cos φ := by
    field_simp
    norm_num
  have h3 := h2 (π / 6) η Y (mv mirr Y) 𝒯 (mvT mirr 𝒯) φ (-φ) ℓ ℓ (1 / (2 * Real.cos φ)) (1 / (2 * Real.cos φ)) (by rw [sub_self, abs_zero]; exact hr.le) hη le_rfl
    (by linarith) hℓ hℓ hL hL H (isWindow_mirr H) hlam hlam
    (by
      rw [hsum, div_le_iff₀ hc]
      linarith)
    (by
      apply ext2
      · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, Real.cos_add_pi_div_two, Real.sin_neg, Real.cos_pi_div_two, smul_eq_mul]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, e_one_coord, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_pi_div_two, smul_eq_mul]
        rw [← add_mul, hsum, one_div, inv_mul_cancel₀ hc.ne'])
  rw [windowEx_mirr H.del, ← add_mul, hsum] at h3
  have h4 : cStar - C * √η ≤ windowEx 𝒯 φ ℓ η / (Real.cos φ * ℓ) := by
    have h5 : 1 / Real.cos φ * (windowEx 𝒯 φ ℓ η / ℓ) = windowEx 𝒯 φ ℓ η / (Real.cos φ * ℓ) := by field_simp
    rw [h5] at h3
    unfold cStar
    linarith
  rw [le_div_iff₀ (by positivity)] at h4
  linarith
theorem flatAt_neg {m : Measure R2d} {x c : R2d} (h : Dens.FlatAt m x c) : Dens.FlatAt m x (-c) := by
  refine ⟨by rw [norm_neg]; exact h.dens, fun t ht => ?_⟩
  have h1 := h.off t ht
  simpa only [norm_neg, smul_neg, inner_neg_right, abs_neg] using h1
theorem tilt_le {r ρ t₁ t₂ t C η : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h : t ≤ t₁ + t₂) (h1 : r * ρ * t₁ ≤ η / 2) (h2 : r * t₂ ≤ C) (hC : C * ρ ≤ η / 2) :
    t ≤ η / (r * ρ) := by
  have h3 : 0 < r * ρ := mul_pos hr hρ
  rw [le_div_iff₀ h3]
  have h4 := mul_le_mul_of_nonneg_right h h3.le
  have h5 := mul_le_mul_of_nonneg_right h2 hρ.le
  linarith
theorem scale_price (hs : SideFits) {G : Set R2d} {R : ℕ → ℝ} {Y : ℕ → Finset R2d} {o : ℕ → R2d} {tri : ℕ → Finset (Finset R2d)} {μ : Measure R2d} [IsFiniteMeasure μ]
    (hL : Lim G R Y o tri μ) (K : Classes G R Y o μ) {P L : K.ι} {x c : R2d} (hx : x ∈ G) (hc : c ≠ 0) (hdP : Limit.Near R (K.dir P) fun _ => 0)
    (hdL : Limit.Near R (K.dir L) fun _ => π / 6) (hflat : Dens.FlatAt μ x c) (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hφ : 1 / 2 ≤ Real.cos φ) {η B ℓ₀ : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (hW : ∀ (Y : Finset R2d) (𝒯 : Finset (Finset R2d)) (φ ℓ : ℝ), 1 ≤ ℓ → ℓ₀ ≤ ℓ → 1 / 2 ≤ Real.cos φ → IsWindow Y 𝒯 φ ℓ η η (π / 6) →
      Real.cos φ * B * ℓ ≤ windowEx 𝒯 φ ℓ η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Real.cos φ * B * ρ ≤ μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) := by
  obtain ⟨CP, hCP⟩ := hdP
  obtain ⟨CL, hCL⟩ := hdL
  have hν' : ‖-c‖⁻¹ • (-c) = e (φ + π + π / 2) := by rw [norm_neg, smul_neg, hν, add_right_comm, e_add_pi]
  have s1 := hs hL K P x c φ hx hc hν hflat hfP (3 / 5) η (4 * η) η (η ^ 2) (η / 2) (by norm_num) hη (by linarith) hη (by positivity) (by positivity)
  have s2 := hs hL K L x (-c) (φ + π) hx (neg_ne_zero.2 hc) hν' (flatAt_neg hflat) hfL (3 / 5) η (4 * η) η (η ^ 2) (η / 2) (by norm_num) hη (by linarith) hη (by positivity)
    (by positivity)
  have small : ∀ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ ≤ η / 2 := fun C => by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_le_const (by positivity))
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (2 * ρ) ⊆ G := by
    obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by positivity)] with ρ hρ
    exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
  filter_upwards [s1, s2, small CP, small CL, s3, self_mem_nhdsWithin] with ρ s1 s2 s4 s5 s3 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d₁, t₁, f₁⟩ := s1
  obtain ⟨d₂, t₂, f₂⟩ := s2
  have hsub : Metric.closedBall x ((1 / 2 + 4 * η) * ρ) ⊆ Metric.closedBall x (2 * ρ) := Metric.closedBall_subset_closedBall (by nlinarith)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hex := hL.exIn_lt (y := x) (s := (1 / 2 + 4 * η) * ρ) (by positivity) hδ (hsub.trans s3)
    (U := fun n => slab (o n + R n • x) φ (R n * ρ / 2) (-(4 * η * (R n * ρ))) (4 * η * (R n * ρ)))
    (Eventually.of_forall fun n _ hz => Price.mem_ball_of_slab hz le_rfl le_rfl (le_of_eq (by ring)))
  obtain ⟨n, t₁, f₁, t₂, f₂, hP, hQ, hex, hcl, hR, hbig⟩ := (t₁.and (f₁.and (t₂.and (f₂.and (hCP.and (hCL.and (hex.and ((hL.clean x (2 * ρ) (by positivity) s3).and
    (hL.pos.and (hL.top.eventually_ge_atTop (max 100 ℓ₀ / ρ))))))))))).exists
  obtain ⟨o₁, f₁⟩ := f₁
  obtain ⟨o₂, f₂⟩ := f₂
  rw [div_le_iff₀ hρ] at hbig
  have hb1 := (le_max_left _ _).trans hbig
  have hb2 := (le_max_right _ _).trans hbig
  have g1 := tilt_le hR hρ (tiltDist_triangle (d₁ n) (K.dir P n) 0) t₁ hP s4
  have g2 := tilt_le hR hρ (tiltDist_triangle (d₂ n) (K.dir L n) (π / 6)) t₂ hQ s5
  have f₂' : Fits (unitLattice (d₂ n) o₂) (Y n : Set R2d) (slab (o n + R n • x) φ (R n * (3 / 5 * ρ)) (-(R n * (4 * η * ρ))) (-(R n * (η * ρ)))) η (η ^ 2 * (R n * ρ) ^ 2) := by
    rw [← Price.slab_flip, neg_neg, neg_neg]
    exact f₂
  have r0 : R n * (2 * ρ) = 2 * (R n * ρ) := by ring
  have r1 : R n * (3 / 5 * ρ) = 3 / 5 * (R n * ρ) := by ring
  have r2 : R n * (η * ρ) = η * (R n * ρ) := by ring
  have r3 : R n * (4 * η * ρ) = 4 * η * (R n * ρ) := by ring
  have r4 : η ^ 2 * (R n * ρ) ^ 2 = η * η * (R n * ρ) ^ 2 := by ring
  rw [r1, r2, r3, r4] at f₁ f₂'
  unfold disk at hcl
  rw [r0] at hcl
  have fin : Real.cos φ * B * (R n * ρ) ≤ exIn (tri n) (slab (o n + R n • x) φ (R n * ρ / 2) (-(4 * η * (R n * ρ))) (4 * η * (R n * ρ))) := by
    generalize R n * ρ = ℓ at *
    have hηℓ : η * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hη8 (by linarith)
    have hw := isWindow_shift (z₀ := o n + R n • x) (φ := φ) (h := η) (hL.sep n) (hL.del n)
      (cleanOn_mono hcl fun _ hz => Price.mem_ball_of_slab (k := 4 * η * ℓ + 10) hz (by linarith) le_rfl (by linarith))
      ⟨d₁ n, o₁, g1, f₁.mono (Price.slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl⟩
      ⟨d₂ n, o₂, g2, f₂'.mono (Price.slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl⟩
    have h1 := hW _ _ φ ℓ (by linarith) hb2 hφ hw
    rwa [windowEx_shift (hL.del n)] at h1
  have h2 : Real.cos φ * B * ρ * R n ≤ (μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) + δ) * R n := by
    have := fin.trans hex.le
    linarith
  exact le_of_mul_le_mul_right h2 hR
end Mo
open Mo in
theorem lemmaA_of (hz : ZigzagWall) (hw : ExistsWave 0.2044) (hs : SideFits) (hb : PairFloor 0.2044) : LemmaA := by
  intro G R Y o tri μ _ hL K P L x c hx hPL hc hdP hdL hflat hfL hfP
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hlow : 0.2044 ≤ cStar := cStarFloor_of_wave hw
  have hup : cStar ≤ (3 - √3) / 4 := cStarUpper_holds
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = γ - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (φ + π / 2) := by rw [hγ, hφ, sub_add_cancel]
  have hc1 : c 1 = ‖c‖ * Real.cos φ := by
    have h1 := congrArg (fun v : R2d => v 1) hν
    simp only [PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two] at h1
    rw [← h1, mul_inv_cancel_left₀ hc0.ne']
  rcases le_total (Real.cos φ) (1 / 2) with hsmall | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : cStar * Real.cos φ ≤ 0.2044 := by nlinarith
    rw [hc1]
    nlinarith
  · obtain ⟨η₁, hη₁, C, hC⟩ := zigzag_price hz
    have hcos := Real.cos_le_one φ
    have key : Real.cos φ * cStar ≤ 1 / ‖c‖ := by
      refine Price.density_ge (K := |C|) (k := 4) (by norm_num) hflat.dens fun h hh hh8 => ?_
      set η := min 1 η₁ * h ^ 2 with hηdef
      have hm : 0 < min 1 η₁ := lt_min one_pos hη₁
      have hh1 : h ^ 2 ≤ h := by nlinarith
      have hη : 0 < η := by positivity
      have hηh2 : η ≤ h ^ 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left 1 η₁) (sq_nonneg h)
        linarith
      have hηη : η ≤ η₁ := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 η₁) (sq_nonneg h)
        nlinarith
      have hsq : √η ≤ h := by
        rw [← Real.sqrt_sq hh.le]
        exact Real.sqrt_le_sqrt hηh2
      obtain ⟨ℓ₀, hW⟩ := hC η hη hηη
      filter_upwards [scale_price hs hL K hx hc hdP hdL hflat hfL hfP hν hbig hη (by linarith) hW, self_mem_nhdsWithin] with ρ h1 hρ
      have hρ : 0 < ρ := hρ
      have h2 : C * √η ≤ |C| * h := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg C))
      have h3 : Real.cos φ * (C * √η) ≤ |C| * h := by
        have h4 : 0 ≤ |C| * h := by positivity
        nlinarith
      calc (Real.cos φ * cStar - |C| * h) * ρ ≤ Real.cos φ * (cStar - C * √η) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
        _ ≤ _ := h1
        _ ≤ _ := measureReal_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) (measure_ne_top _ _)
    rw [le_div_iff₀ hc0] at key
    rw [hc1]
    linarith
end
end E99Hoop.Box
end

section -- E99Hoop.Exchange.Rates
open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter
namespace E99Hoop.Exchange
noncomputable section
namespace Rate
def Serve (η c τ : ℝ) (N : ℕ) (B ρ : ℝ) : Prop :=
  ∀ (τ' : ℝ) (o : R2d) (P : Set R2d), |τ' - τ| ≤ ρ → Tile τ' P →
    ∃ V : Finset R2d, Sep (V : Set R2d) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
      volume.real (blockBad τ' o P N B η V) ≤ √3 / 2 * (V.card : ℝ) + N * (c - √3 / 4)
theorem Serve.mono {η c τ B ρ ρ' : ℝ} {N : ℕ} (h : Serve η c τ N B ρ) (hρ : ρ' ≤ ρ) : Serve η c τ N B ρ' :=
  fun τ' o P h1 h2 => h τ' o P (h1.trans hρ) h2
theorem vol_blockBad_ne_top (τ : ℝ) (o : R2d) (P : Set R2d) {N B η : ℝ} (hN : 0 ≤ N) (V : Finset R2d) : volume (blockBad τ o P N B η V) ≠ ⊤ := by
  refine measure_ne_top_of_subset ?_ (Blk.vol_rect_ne_top (-3) (-(B + 3)) (a := N + 6) (η + (B + 3)) (by linarith))
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩
  exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩
theorem blockBad_subset {τ : ℝ} {o : R2d} {P : Set R2d} (hP : Tile τ P) {N B B₀ η η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hB₀ : 0 ≤ B₀) {V : Finset R2d}
    (hV : ∀ p ∈ V, -B₀ ≤ p 1) :
    blockBad τ o P N B η V ⊆ blockBad τ o P N B₀ η₀ V ∪ (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀) ∪ (Blk.bRect (N - 2) (-(B + 3)) 5 (B - B₀) ∪
      Blk.bRect (-3) 0 (N + 6) η)) := by
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩, x, hx, hzx, h5⟩
  rcases le_or_gt 0 (z 1) with h6 | h6
  · exact Or.inr (Or.inr (Or.inr ⟨⟨h1, by linarith⟩, h6, by linarith⟩))
  rcases le_or_gt (-(B₀ + 3)) (z 1) with h7 | h7
  · exact Or.inl ⟨⟨h1, h2⟩, ⟨h7, by linarith⟩, x, hx, hzx, h5⟩
  have h8 := abs_le.1 ((Rep.abs_coord_one_le (z - x)).trans (hP.small _ hzx))
  have h9 := abs_le.1 ((Rep.abs_coord_zero_le (z - x)).trans (hP.small _ hzx))
  rw [PiLp.sub_apply] at h8 h9
  rcases h5 with ⟨p, hp, hd⟩ | h5 | h5 | h5
  · exfalso
    have h10 := abs_le.1 (Rep.abs_coord_one_le (x - p))
    rw [PiLp.sub_apply, ← dist_eq_norm] at h10
    linarith [h10.1, hV p hp, h8.1]
  · linarith [h8.1]
  · exact Or.inr (Or.inl ⟨⟨h1, by linarith [h9.2]⟩, h3, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith [h9.1], by linarith⟩, h3, by linarith⟩))
theorem one {τ ε η : ℝ} (hτ : GoodTilt τ) (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ m₀ : ℕ, ∀ (N : ℕ) (B : ℝ), (m₀ : ℝ) ≤ N → (m₀ : ℝ) ≤ B → 6 * η + 10 * B ≤ ε * N → ∃ ρ > 0, Serve η (w τ + η + 2 * ε) τ N B ρ := by
  obtain ⟨N₀, B₀, hB₀, h⟩ := wallBlock finiteWall τ hτ ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max N₀ B₀)
  refine ⟨m₀, fun N B hN hB hNB => ?_⟩
  have hB1 : B₀ ≤ B := ((le_max_right _ _).trans hm₀).trans hB
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨ρ, hρ, h1⟩ := h N (((le_max_left _ _).trans hm₀).trans hN)
  refine ⟨ρ, hρ, fun τ' o P h2 hP => ?_⟩
  obtain ⟨V, hs, hV, hA⟩ := h1 τ' o P h2 hP
  refine ⟨V, hs, fun p hp => ⟨(hV p hp).1, by linarith [(hV p hp).2.1], (hV p hp).2.2⟩, ?_⟩
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hsub := blockBad_subset (o := o) hP (N := N) (B := B) (η := η) (half_pos hε).le hB₀ fun p hp => (hV p hp).2.1
  have hfin : volume (blockBad τ' o P N B₀ (ε / 2) V ∪ (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀) ∪ (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀) ∪
      Blk.bRect (-3) 0 ((N : ℝ) + 6) η))) ≠ ⊤ :=
    measure_union_ne_top (vol_blockBad_ne_top _ _ _ hN0 _) (measure_union_ne_top (Blk.vol_rect_ne_top _ _ _ h5)
      (measure_union_ne_top (Blk.vol_rect_ne_top _ _ _ h5) (Blk.vol_rect_ne_top _ _ _ (by linarith))))
  have h6 := measureReal_mono hsub hfin
  have h7 := measureReal_union_le (μ := volume) (blockBad τ' o P N B₀ (ε / 2) V) (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀) ∪
    (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀) ∪ Blk.bRect (-3) 0 ((N : ℝ) + 6) η))
  have h8 := measureReal_union_le (μ := volume) (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀))
    (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀) ∪ Blk.bRect (-3) 0 ((N : ℝ) + 6) η)
  have h9 := measureReal_union_le (μ := volume) (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀)) (Blk.bRect (-3) 0 ((N : ℝ) + 6) η)
  rw [Blk.vol_rect _ _ h5 (by linarith)] at h8 h9
  rw [Blk.vol_rect _ _ (by linarith) hη] at h9
  nlinarith
theorem exists_stage (ν : Measure ℝ) [IsFiniteMeasure ν] {s : ℕ → Set ℝ} (hs : Monotone s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ν (⋃ i, s i) ≤ ν (s n) + ENNReal.ofReal δ := by
  rcases eq_or_ne (ν (⋃ i, s i)) 0 with h0 | h0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  have h1 : ν (⋃ i, s i) - ENNReal.ofReal δ < ν (⋃ i, s i) := ENNReal.sub_lt_self (measure_ne_top _ _) h0 (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨n, hn⟩ := ((tendsto_measure_iUnion_atTop hs).eventually (lt_mem_nhds h1)).exists
  exact ⟨n, tsub_le_iff_right.1 hn.le⟩
theorem cell_rate (ν : Measure ℝ) [IsFiniteMeasure ν] {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (E : Set ℝ) {C : Set ℝ} (hC : MeasurableSet C)
    {ε e : ℝ} (hε : 0 < ε) (he0 : 0 ≤ e) (he : e ≤ 8) :
    ∃ c : ℝ, (0 ≤ c ∧ c ≤ 9) ∧ (¬ (E ∩ C).Nonempty → c = 9) ∧ ((E ∩ C).Nonempty → ∃ y ∈ E ∩ C, c = f y + e) ∧
      ∀ᵐ x ∂ν, x ∈ C → c ≤ f x + 9 * (toMeasurable ν E)ᶜ.indicator (fun _ => (1 : ℝ)) x + (e + ε) := by
  by_cases hne : (E ∩ C).Nonempty
  · have hbd : BddBelow (f '' (E ∩ C)) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact (hf0 x).1⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image f) (lt_add_of_pos_right (sInf (f '' (E ∩ C))) hε)
    refine ⟨f y + e, ⟨by linarith [(hf0 y).1], by linarith [(hf0 y).2]⟩, fun h => absurd hne h, fun _ => ⟨y, hy, rfl⟩, ?_⟩
    have hG : MeasurableSet (C ∩ {x | f x < sInf (f '' (E ∩ C))}) := hC.inter (measurableSet_lt hf measurable_const)
    have h1 : ν (toMeasurable ν E ∩ (C ∩ {x | f x < sInf (f '' (E ∩ C))})) = 0 := by
      rw [Measure.measure_toMeasurable_inter_of_sFinite hG]
      have h2 : E ∩ (C ∩ {x | f x < sInf (f '' (E ∩ C))}) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro x ⟨h3, h4, h5⟩
        exact absurd (csInf_le hbd ⟨x, ⟨h3, h4⟩, rfl⟩) (not_le.2 h5)
      rw [h2, measure_empty]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hxC
    by_cases hxF : x ∈ toMeasurable ν E
    · have h2 : sInf (f '' (E ∩ C)) ≤ f x := not_lt.1 fun h => hx ⟨hxF, hxC, h⟩
      rw [Set.indicator_of_notMem (by simpa using hxF)]
      linarith
    · rw [Set.indicator_of_mem (by simpa using hxF)]
      linarith [(hf0 x).1, (hf0 y).2]
  · refine ⟨9, ⟨by norm_num, le_rfl⟩, fun _ => rfl, fun h => absurd h hne, ?_⟩
    have h1 : ν (toMeasurable ν E ∩ C) = 0 := by
      rw [Measure.measure_toMeasurable_inter_of_sFinite hC, Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hxC
    have hxF : x ∉ toMeasurable ν E := fun h => hx ⟨h, hxC⟩
    rw [Set.indicator_of_mem (by simpa using hxF)]
    linarith [(hf0 x).1]
def cel (a δ : ℝ) (q : ℕ) : Set ℝ := Set.Ioc (a + q * δ) (a + (q + 1) * δ)
theorem vol_cel (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (q : ℕ) : volume.real (cel a δ q) = δ := by
  rw [cel, Real.volume_real_Ioc_of_le (by nlinarith)]
  ring
theorem disjoint_cel (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {p q : ℕ} (h : p ≠ q) : Disjoint (cel a δ p) (cel a δ q) := by
  wlog hpq : p < q generalizing p q
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hpq) h.symm)).symm
  rw [Set.disjoint_left]
  rintro x ⟨-, h1⟩ ⟨h2, -⟩
  have h3 : ((p : ℝ) + 1) * δ ≤ q * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) hδ
  linarith
theorem cel_sub {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 * π) (hδ : 0 ≤ δ) {Q q : ℕ} (hq : q < Q) (hQ : Q * δ = 2 * π) : cel a δ q ⊆ Set.Icc 0 (4 * π) := by
  rintro x ⟨h1, h2⟩
  have h3 : ((q : ℝ) + 1) * δ ≤ Q * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hδ
  have h4 : 0 ≤ (q : ℝ) * δ := by positivity
  exact ⟨by linarith, by linarith⟩
theorem sum_cells {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {G : Set ℝ} (hG : MeasurableSet G) {a δ e r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 * π)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) {Q : ℕ} (hQ : Q * δ = 2 * π) (hGr : (volume.restrict (Set.Icc 0 (4 * π))).real G ≤ r) {c : ℕ → ℝ}
    (hc : ∀ q, ∀ᵐ x ∂volume.restrict (Set.Icc 0 (4 * π)), x ∈ cel a δ q → c q ≤ f x + 9 * G.indicator (fun _ => (1 : ℝ)) x + e)
    {S : Finset ℕ} (hS : S ⊆ Finset.range Q) :
    ∑ q ∈ S, δ * c q ≤ ∑ q ∈ S, (∫ x in cel a δ q, f x) + (9 * r + 2 * π * e) := by
  have hsub : ∀ q ∈ S, cel a δ q ⊆ Set.Icc 0 (4 * π) := fun q hq => cel_sub ha ha' hδ (Finset.mem_range.1 (hS hq)) hQ
  have hmeas : ∀ q, MeasurableSet (cel a δ q) := fun q => measurableSet_Ioc
  have h1 : ∀ q ∈ S, δ * c q ≤ (∫ x in cel a δ q, f x) + 9 * volume.real (G ∩ cel a δ q) + δ * e := by
    intro q hq
    have : IsFiniteMeasure (volume.restrict (cel a δ q)) := by
      rw [cel]
      infer_instance
    have i1 : Integrable f (volume.restrict (cel a δ q)) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hf0 x).1]
        exact (hf0 x).2)
    have i2 : Integrable (G.indicator fun _ => (1 : ℝ)) (volume.restrict (cel a δ q)) := (integrable_const 1).indicator hG
    have i3 : Integrable (fun x => f x + 9 * G.indicator (fun _ => (1 : ℝ)) x) (volume.restrict (cel a δ q)) := i1.add (i2.const_mul 9)
    have h2 : ∀ᵐ x ∂volume.restrict (cel a δ q), c q ≤ f x + 9 * G.indicator (fun _ => (1 : ℝ)) x + e := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub q hq) (hc q), ae_restrict_mem (hmeas q)] with x h3 h4 using h3 h4
    have h3 := integral_mono_ae (integrable_const (c q)) (i3.add (integrable_const e)) h2
    simp only [Pi.add_apply] at h3
    rw [integral_add i3 (integrable_const e), integral_add i1 (i2.const_mul 9), integral_const_mul, integral_indicator hG, integral_const, integral_const,
      integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter, Set.univ_inter, measureReal_restrict_apply hG, vol_cel a hδ] at h3
    exact h3
  have h2 : ∑ q ∈ S, volume.real (G ∩ cel a δ q) ≤ r := by
    have hI : volume (G ∩ Set.Icc 0 (4 * π)) ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right measure_Icc_lt_top.ne
    rw [← measureReal_biUnion_finset (fun p _ q _ hpq => (disjoint_cel a hδ hpq).mono Set.inter_subset_right Set.inter_subset_right)
      (fun q _ => hG.inter (hmeas q)) (fun q hq => measure_ne_top_of_subset (Set.inter_subset_inter_right _ (hsub q hq)) hI)]
    refine le_trans (measureReal_mono (Set.iUnion₂_subset fun q hq => Set.inter_subset_inter_right _ (hsub q hq)) hI) ?_
    rwa [measureReal_restrict_apply hG] at hGr
  have h3 : ∑ _q ∈ S, δ * e ≤ 2 * π * e := by
    have h4 : (S.card : ℝ) ≤ Q := by
      have := Finset.card_le_card hS
      rw [Finset.card_range] at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul, ← hQ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hδ) he
  have h4 := Finset.sum_le_sum h1
  have h5 : ∑ q ∈ S, 9 * volume.real (G ∩ cel a δ q) ≤ 9 * r := by
    rw [← Finset.mul_sum]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
  linarith
def tl (θ x : ℝ) : ℝ := θ - (x + π)
theorem w_le_one (τ : ℝ) : w τ ≤ 1 := by
  have h1 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith [(wallBasics_holds.2 τ).2]
theorem exists_uniform (θ : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≪ volume) :
    ∃ (N : ℕ) (B ρ : ℝ), 4 ≤ N ∧ 0 ≤ B ∧ 0 < ρ ∧ ν Set.univ ≤ ν {x | Serve η (w (tl θ x) + (η + 2 * ε)) (tl θ x) N B ρ} + ENNReal.ofReal (2 * ε) := by
  set E₁ : ℕ → Set ℝ := fun m => {x | ∀ (N : ℕ) (B : ℝ), (m : ℝ) ≤ N → (m : ℝ) ≤ B → 6 * η + 10 * B ≤ ε * N →
    ∃ ρ > 0, Serve η (w (tl θ x) + (η + 2 * ε)) (tl θ x) N B ρ} with hE₁
  have hm₁ : Monotone E₁ := fun m m' hmm x hx N B h1 h2 h3 => by
    have h4 : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact hx N B (h4.trans h1) (h4.trans h2) h3
  have hall : ν Set.univ ≤ ν (⋃ m, E₁ m) := by
    have h0 : ν (tl θ ⁻¹' {τ | ¬ GoodTilt τ}) = 0 := by
      refine hν (Set.Countable.measure_zero (countable_not_goodTilt.preimage fun x y hxy => ?_) _)
      simp only [tl] at hxy
      linarith
    have h1 : (Set.univ : Set ℝ) ⊆ (⋃ m, E₁ m) ∪ tl θ ⁻¹' {τ | ¬ GoodTilt τ} := by
      intro x _
      by_cases hx : GoodTilt (tl θ x)
      · obtain ⟨m₀, h⟩ := one hx hε hη
        refine Or.inl (Set.mem_iUnion.2 ⟨m₀, fun N B h1 h2 h3 => ?_⟩)
        have h4 := h N B h1 h2 h3
        rwa [add_assoc] at h4
      · exact Or.inr hx
    calc ν Set.univ ≤ ν ((⋃ m, E₁ m) ∪ tl θ ⁻¹' {τ | ¬ GoodTilt τ}) := measure_mono h1
      _ ≤ ν (⋃ m, E₁ m) + ν (tl θ ⁻¹' {τ | ¬ GoodTilt τ}) := measure_union_le _ _
      _ = ν (⋃ m, E₁ m) := by rw [h0, add_zero]
  obtain ⟨m, hm⟩ := exists_stage ν hm₁ hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((6 * η + 10 * m) / ε)
  set N : ℕ := max (max m 4) N₁ with hN
  have hNm : (m : ℝ) ≤ N := by exact_mod_cast (le_max_left m 4).trans (le_max_left _ N₁)
  have hN4 : 4 ≤ N := (le_max_right m 4).trans (le_max_left _ N₁)
  have hNN : (N₁ : ℝ) ≤ N := by exact_mod_cast le_max_right _ N₁
  have hNB : 6 * η + 10 * (m : ℝ) ≤ ε * N := by
    rw [div_le_iff₀ hε] at hN₁
    nlinarith
  set E₂ : ℕ → Set ℝ := fun j => {x | Serve η (w (tl θ x) + (η + 2 * ε)) (tl θ x) N m (1 / ((j : ℝ) + 1))} with hE₂
  have hm₂ : Monotone E₂ := fun j j' hjj x hx => by
    refine Serve.mono hx (one_div_le_one_div_of_le (by positivity) ?_)
    have h4 : (j : ℝ) ≤ j' := by exact_mod_cast hjj
    linarith
  have hsub : E₁ m ⊆ ⋃ j, E₂ j := by
    intro x hx
    obtain ⟨ρ, hρ, h⟩ := hx N m hNm le_rfl hNB
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hρ
    exact Set.mem_iUnion.2 ⟨j, h.mono hj.le⟩
  obtain ⟨j, hj⟩ := exists_stage ν hm₂ hε
  refine ⟨N, m, 1 / ((j : ℝ) + 1), hN4, Nat.cast_nonneg m, by positivity, ?_⟩
  calc ν Set.univ ≤ ν (E₁ m) + ENNReal.ofReal ε := hall.trans hm
    _ ≤ (ν (E₂ j) + ENNReal.ofReal ε) + ENNReal.ofReal ε := by gcongr; exact (measure_mono hsub).trans hj
    _ = ν (E₂ j) + ENNReal.ofReal (2 * ε) := by rw [add_assoc, ← ENNReal.ofReal_add hε.le hε.le, two_mul]
end Rate
open Rate in
theorem tiltRates_eta (θ ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ) (B ρ : ℝ), 4 ≤ N ∧ 0 ≤ B ∧ 0 < ρ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 2 * π → ∀ Q : ℕ, 0 < Q → 2 * π / Q ≤ ρ →
      ∃ (c : ℕ → ℝ) (g : ℕ → Prop), (∀ q, 0 ≤ c q ∧ c q ≤ 9) ∧ (∀ q < Q, ¬ g q → c q = 9) ∧
        (∀ q < Q, g q → ∀ x : ℝ, a + q * (2 * π / Q) ≤ x → x ≤ a + (q + 1) * (2 * π / Q) → ∀ θ' : ℝ, |θ' - θ| ≤ ρ → ∀ (o : R2d) (P : Set R2d), Tile (θ' - (x + π)) P →
          ∃ V : Finset R2d, Sep (V : Set R2d) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
            volume.real (blockBad (θ' - (x + π)) o P N B η V) ≤ √3 / 2 * (V.card : ℝ) + N * (c q - √3 / 4)) ∧
        ∀ S ⊆ Finset.range Q, ∑ q ∈ S, 2 * π / Q * c q ≤
          ∑ q ∈ S, (∫ x in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), w (θ - (x + π))) + (7 * η + ε) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  set ε₁ := min ε 1 / 40 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ ≤ ε / 40 := by
    have := min_le_left ε 1
    linarith
  have hε₁2 : ε₁ ≤ 1 / 40 := by
    have := min_le_right ε 1
    linarith
  set ν := volume.restrict (Set.Icc (0 : ℝ) (4 * π)) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  obtain ⟨N, B, ρ, hN, hB, hρ, hE⟩ := exists_uniform θ hε₁0 hη ν Measure.restrict_le_self.absolutelyContinuous
  set E := {x | Serve η (w (tl θ x) + (η + 2 * ε₁)) (tl θ x) N B ρ} with hEdef
  have hF : MeasurableSet (toMeasurable ν E)ᶜ := (measurableSet_toMeasurable ν E).compl
  have hFr : ν.real (toMeasurable ν E)ᶜ ≤ 2 * ε₁ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [measure_compl (measurableSet_toMeasurable ν E) (measure_ne_top _ _), measure_toMeasurable, tsub_le_iff_left]
    exact hE
  have hw : Measurable fun x => w (tl θ x) := by
    refine wallBasics_holds.1.comp ?_
    unfold tl
    fun_prop
  have hw0 : ∀ x, 0 ≤ w (tl θ x) ∧ w (tl θ x) ≤ 1 := fun x => ⟨(wallBasics_holds.2 _).1, w_le_one _⟩
  refine ⟨N, B, ρ / 2, hN, hB, by positivity, fun a ha ha' Q hQ hQρ => ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 ≤ 2 * π / Q := by positivity
  have hcell := fun q : ℕ => cell_rate ν hw hw0 E (C := cel a (2 * π / Q) q) measurableSet_Ioc hε₁0 (by positivity : 0 ≤ η + 2 * ε₁) (by linarith)
  choose c hc9 hcn hcg hcae using hcell
  refine ⟨c, fun q => (E ∩ cel a (2 * π / Q) q).Nonempty, hc9, fun q _ h => hcn q h, fun q _ hg x hx1 hx2 θ' hθ' o P hP => ?_, fun S hS => ?_⟩
  · obtain ⟨y, ⟨hyE, hy1, hy2⟩, hcy⟩ := hcg q hg
    rw [hcy]
    refine hyE _ o P ?_ hP
    rw [add_mul, one_mul] at hx2 hy2
    have h1 : θ' - (x + π) - tl θ y = (θ' - θ) + (y - x) := by
      unfold tl
      ring
    rw [h1]
    have h2 : |y - x| ≤ ρ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [abs_add_le (θ' - θ) (y - x)]
  · have h1 := sum_cells hw hw0 hF ha ha' hδ (by positivity : 0 ≤ η + 2 * ε₁ + ε₁) (mul_div_cancel₀ _ hQ0.ne') hFr hcae hS
    refine h1.trans (add_le_add le_rfl ?_)
    have h2 : 2 * π * (η + 2 * ε₁ + ε₁) ≤ 7 * (η + 2 * ε₁ + ε₁) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
def TiltRates4 : Prop :=
  ∀ (θ ε : ℝ), 0 < ε → ∃ (N : ℕ) (B ρ : ℝ), 4 ≤ N ∧ 0 ≤ B ∧ 0 < ρ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 2 * π → ∀ Q : ℕ, 0 < Q → 2 * π / Q ≤ ρ →
    ∃ (c : ℕ → ℝ) (g : ℕ → Prop), (∀ q, 0 ≤ c q ∧ c q ≤ 9) ∧ (∀ q < Q, ¬ g q → c q = 9) ∧
      (∀ q < Q, g q → ∀ x : ℝ, a + q * (2 * π / Q) ≤ x → x ≤ a + (q + 1) * (2 * π / Q) → ∀ θ' : ℝ, |θ' - θ| ≤ ρ → ∀ (o : R2d) (P : Set R2d), Tile (θ' - (x + π)) P →
        ∃ V : Finset R2d, Sep (V : Set R2d) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
          volume.real (blockBad (θ' - (x + π)) o P N B (min ε (1 / 4) / 2) V) ≤ √3 / 2 * (V.card : ℝ) + N * (c q - √3 / 4)) ∧
      ∀ S ⊆ Finset.range Q, ∑ q ∈ S, 2 * π / Q * c q ≤
        ∑ q ∈ S, (∫ x in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), w (θ - (x + π))) + 4 * ε
theorem tiltRates4 : TiltRates4 := by
  intro θ ε hε
  have h1 := min_le_left ε (1 / 4)
  have h2 := min_le_right ε (1 / 4)
  have h3 : 0 < min ε (1 / 4) := by positivity
  obtain ⟨N, B, ρ, hN, hB, hρ, h⟩ := tiltRates_eta θ (ε / 2) (min ε (1 / 4) / 2) (by positivity) (by positivity) (by linarith)
  refine ⟨N, B, ρ, hN, hB, hρ, fun a ha ha' Q hQ hQρ => ?_⟩
  obtain ⟨c, g, hc, hn, hg, hS⟩ := h a ha ha' Q hQ hQρ
  exact ⟨c, g, hc, hn, hg, fun S hs => (hS S hs).trans (add_le_add le_rfl (by linarith))⟩
end
end E99Hoop.Exchange
end

section -- E99Hoop.ShortRun.FewCells
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
namespace ShortRun
namespace Fr
noncomputable section
theorem countable_inner_eq {q : R2d} (hq : q ≠ 0) (c : ℝ) : {τ : ℝ | (inner ℝ q (e τ) : ℝ) = c}.Countable := by
  rcases Set.eq_empty_or_nonempty {τ : ℝ | (inner ℝ q (e τ) : ℝ) = c} with h | ⟨τ₁, h1⟩
  · rw [h]
    exact Set.countable_empty
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  obtain ⟨β, -, hβ⟩ := exists_e_eq (v := ‖q‖⁻¹ • q) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  have hq2 : q = ‖q‖ • e β := by rw [← hβ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have key : ∀ τ : ℝ, (inner ℝ q (e τ) : ℝ) = ‖q‖ * Real.cos (β - τ) := fun τ => by
    conv_lhs => rw [hq2]
    rw [real_inner_smul_left, inner_e_e]
  refine ((Set.countable_range fun k : ℤ => τ₁ + 2 * k * π).union (Set.countable_range fun k : ℤ => 2 * β - τ₁ - 2 * k * π)).mono ?_
  intro τ hτ
  have h1 : (inner ℝ q (e τ₁) : ℝ) = c := h1
  have hτ : (inner ℝ q (e τ) : ℝ) = c := hτ
  rw [← h1, key, key] at hτ
  obtain ⟨k, hk | hk⟩ := (Real.cos_eq_cos_iff).1 (mul_left_cancel₀ hn hτ)
  · exact Or.inl ⟨k, by linarith⟩
  · exact Or.inr ⟨k, by linarith⟩
theorem countable_dualLat_zero : (dualLat 0 : Set R2d).Countable := by
  refine Set.countable_of_injective_of_countable_image (f := fun q : R2d => ((inner ℝ q (e 0) : ℝ), (inner ℝ q (e (0 + π / 3)) : ℝ))) ?_
    (((Set.countable_range fun m : ℤ => (m : ℝ)).prod (Set.countable_range fun m : ℤ => (m : ℝ))).mono ?_)
  · intro q _ q' _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, zero_add, Real.cos_pi_div_three, Real.sin_pi_div_three, mul_one, mul_zero, add_zero] at h1 h2
    have h3 : √3 ≠ 0 := by positivity
    refine ext2 h1 ?_
    rw [h1] at h2
    have h4 : √3 * q 1 = √3 * q' 1 := by linarith
    exact mul_left_cancel₀ h3 h4
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_dualLat_iff.1 hq
    exact ⟨⟨m, hm.symm⟩, ⟨n, hn.symm⟩⟩
theorem ae_noCoincidence : ∀ᵐ τ : ℝ, NoCoincidence τ := by
  have h1 : (⋃ q ∈ ((dualLat 0 : Set R2d) \ {0}), ⋃ m : ℤ, {τ : ℝ | (inner ℝ q (e τ) : ℝ) = m}).Countable :=
    (countable_dualLat_zero.mono Set.sdiff_subset).biUnion fun q hq => Set.countable_iUnion fun m => countable_inner_eq (fun h => hq.2 h) _
  filter_upwards [h1.ae_notMem volume] with τ hτ q hq hq'
  by_contra h0
  obtain ⟨⟨m, hm⟩, -⟩ := mem_dualLat_iff.1 hq'
  exact hτ (Set.mem_iUnion₂.2 ⟨q, ⟨hq, h0⟩, Set.mem_iUnion.2 ⟨m, hm⟩⟩)
theorem ae_density : ∀ᵐ τ₀ : ℝ, ∀ q : ℚ, (q : ℝ) ≤ w τ₀ → ∀ κ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real (Metric.closedBall τ₀ r ∩ {τ | w τ < q}) ≤ κ * r := by
  rw [ae_all_iff]
  intro q
  have hm : MeasurableSet {τ : ℝ | w τ < q} := measurableSet_lt wallBasics_holds.1 measurable_const
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hm] with τ₀ h hq κ hκ
  have hn : τ₀ ∉ {τ : ℝ | w τ < q} := fun h1 => absurd (show w τ₀ < q from h1) (not_lt.2 hq)
  rw [Set.indicator_of_notMem hn] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  filter_upwards [h2.eventually_lt_const (show 0 < κ / 2 by positivity), self_mem_nhdsWithin] with r h3 hr
  have hr : 0 < r := hr
  rw [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, Real.volume_real_closedBall hr.le, div_lt_iff₀ (by positivity),
    Set.inter_comm] at h3
  linarith
theorem cell_disjoint {h : ℝ} (hh : 0 < h) (S : Set ℤ) : S.PairwiseDisjoint fun m : ℤ => Set.Ico (m * h) ((m + 1) * h) := by
  intro m _ m' _ hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  have h1 : ∀ k : ℤ, x ∈ Set.Ico (k * h) ((k + 1) * h) → ⌊x / h⌋ = k := fun k hk => by
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    exact ⟨hk.1, hk.2⟩
  rw [← h1 m hx, h1 m' hx']
theorem card_mul_le {f : ℤ → ℝ} {V : Finset ℤ} {h c : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c)
    (hc : ∀ i ∈ V, ∀ j ∈ V, i ≤ j → f j - f i ≤ h → (j : ℝ) - i + 1 ≤ c) {G : Set ℝ} (hG : volume G ≠ ⊤)
    (hV : ∀ j ∈ V, Metric.closedBall (f j) h ⊆ G) : (V.card : ℝ) * h ≤ c * volume.real G := by
  classical
  have hcell : ∀ j, f j ∈ Set.Ico ((⌊f j / h⌋ : ℝ) * h) (((⌊f j / h⌋ : ℝ) + 1) * h) := fun j =>
    ⟨(le_div_iff₀ hh).1 (Int.floor_le _), (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = V.image fun j => ⌊f j / h⌋ := ⟨_, rfl⟩
  have h1 : (V.card : ℝ) ≤ c * S.card := by
    rw [Finset.card_eq_sum_card_image (fun j => ⌊f j / h⌋) V, ← hS]
    push_cast
    have h2 : ∀ m ∈ S, ((V.filter fun j => ⌊f j / h⌋ = m).card : ℝ) ≤ c := by
      intro m hm
      obtain ⟨W, hW⟩ : ∃ W, W = V.filter fun j => ⌊f j / h⌋ = m := ⟨_, rfl⟩
      rw [← hW]
      rcases W.eq_empty_or_nonempty with h0 | hne
      · rw [h0]
        simpa using hc0
      have hWm : ∀ x ∈ W, x ∈ V ∧ ⌊f x / h⌋ = m := fun x hx => by
        rw [hW] at hx
        exact Finset.mem_filter.1 hx
      obtain ⟨i1, i2⟩ := hWm _ (W.min'_mem hne)
      obtain ⟨j1, j2⟩ := hWm _ (W.max'_mem hne)
      have hij := W.min'_le_max' hne
      set i := W.min' hne
      set j := W.max' hne
      have h3 : W ⊆ Finset.Icc i j := fun x hx => Finset.mem_Icc.2 ⟨W.min'_le x hx, W.le_max' x hx⟩
      have h4 := Finset.card_le_card h3
      rw [Int.card_Icc] at h4
      have h5 : ((W.card : ℤ) : ℝ) ≤ ((j + 1 - i : ℤ) : ℝ) := Int.cast_le.2 (by omega)
      push_cast at h5
      have c1 := hcell i
      have c2 := hcell j
      rw [i2] at c1
      rw [j2] at c2
      have h6 := hc i i1 j j1 hij (by linarith [c1.1, c2.2])
      linarith
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : (S.card : ℝ) * h ≤ volume.real G := by
    have h3 : (⋃ m ∈ S, Set.Ico ((m : ℝ) * h) (((m : ℝ) + 1) * h)) ⊆ G := by
      refine Set.iUnion₂_subset fun m hm x hx => ?_
      rw [hS] at hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      refine hV j hj ?_
      have h4 := hcell j
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_le.2 ⟨by linarith [h4.2, hx.1], by linarith [h4.1, hx.2]⟩
    have h4 := measureReal_mono (μ := volume) h3 hG
    rw [measureReal_biUnion_finset (cell_disjoint hh _) (fun _ _ => measurableSet_Ico) fun _ _ => measure_Ico_lt_top.ne] at h4
    refine le_trans (le_of_eq ?_) h4
    have h5 : ∀ m ∈ S, volume.real (Set.Ico ((m : ℝ) * h) (((m : ℝ) + 1) * h)) = h := fun m _ => by
      rw [Real.volume_real_Ico_of_le (by linarith)]
      ring
    rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul]
  calc (V.card : ℝ) * h ≤ c * S.card * h := mul_le_mul_of_nonneg_right h1 hh.le
    _ = c * (S.card * h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc0
end
end Fr
end ShortRun
end E99Hoop
end

section -- E99Hoop.Corner.GlueSep
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition)
namespace E99Hoop.Corner.Glue
open E99Hoop.SecOne E99Hoop.Close
noncomputable section
variable {X : Finset R2d} {o : R2d} {R ε : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ}
theorem advance (w : Walk X o R ε v φ) {ψ : ℝ} (hψ1 : ψ ≤ 1) (i : ℕ) :
    ∀ n : ℕ, φ (i + n) - φ i ≤ ψ → n * Real.cos ψ ≤ inner ℝ (J (e (φ i))) (v (i + n) - v i) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h0 : φ (i + n) ≤ φ (i + (n + 1)) := w.mono (by omega)
    have h1 := ih (by linarith)
    have h2 : 0 ≤ φ (i + n) - φ i := sub_nonneg.2 (w.mono (by omega))
    have h3 : Real.cos ψ ≤ Real.cos (φ (i + n) - φ i) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h2 (by linarith [Real.pi_gt_three]) (by linarith)
    have h4 : v (i + (n + 1)) - v i = (v (i + n) - v i) + J (e (φ (i + n))) := by
      rw [← w.dir (i + n), ← add_assoc]
      abel
    rw [h4, inner_add_right, inner_J_J_e]
    push_cast
    linarith
theorem near_sep (w : Walk X o R ε v φ) {B : ℕ} {ψ : ℝ} (hψ1 : ψ ≤ 1) (hψB : ((B : ℝ) + 3) * ψ ^ 2 ≤ 10) {i i' : ℕ}
    (hi : i + B ≤ i') (hd : φ i' - φ i ≤ ψ) {c c' : ℝ × ℝ} (hc : c.1 ≤ B - 3) (h3 : 3 ≤ c'.1) (hy : 0 ≤ c'.2) :
    1 ≤ dist (pt v φ i c) (pt v φ i' c') := by
  obtain ⟨n, rfl⟩ : ∃ n, i' = i + n := ⟨i' - i, by omega⟩
  have hn : (B : ℝ) ≤ n := by exact_mod_cast (by omega : B ≤ n)
  have h1 := advance w hψ1 i n hd
  have h2 : 0 ≤ φ (i + n) - φ i := sub_nonneg.2 (w.mono (by omega))
  have h5 : Real.cos ψ ≤ Real.cos (φ (i + n) - φ i) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h2 (by linarith [Real.pi_gt_three]) (by linarith)
  have h6 : 0 ≤ Real.sin (φ (i + n) - φ i) := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith [Real.pi_gt_three])
  have h7 := Real.one_sub_sq_div_two_le_cos (x := ψ)
  have h8 : 0 ≤ Real.cos ψ := by nlinarith
  have h9 : pt v φ (i + n) c' - pt v φ i c = (v (i + n) - v i) + c'.1 • J (e (φ (i + n))) + c'.2 • e (φ (i + n)) - (pt v φ i c - v i) := by
    unfold pt
    abel
  have h10 : inner ℝ (J (e (φ i))) (pt v φ (i + n) c' - pt v φ i c) =
      inner ℝ (J (e (φ i))) (v (i + n) - v i) + c'.1 * Real.cos (φ (i + n) - φ i) + c'.2 * Real.sin (φ (i + n) - φ i) - c.1 := by
    rw [h9, inner_sub_right _ _ (pt v φ i c - v i), inner_J_pt, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_J_J_e, inner_J_e]
  have h11 : inner ℝ (J (e (φ i))) (pt v φ (i + n) c' - pt v φ i c) ≤ dist (pt v φ i c) (pt v φ (i + n) c') := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_Je, one_mul, dist_comm, dist_eq_norm]
  have h12 : 3 * Real.cos ψ ≤ c'.1 * Real.cos (φ (i + n) - φ i) := mul_le_mul h3 h5 h8 (by linarith)
  have h13 : (B : ℝ) * Real.cos ψ ≤ n * Real.cos ψ := mul_le_mul_of_nonneg_right hn h8
  have h14 := mul_nonneg hy h6
  have h15 : ((B : ℝ) + 3) * (1 - ψ ^ 2 / 2) ≤ (B + 3) * Real.cos ψ := mul_le_mul_of_nonneg_left h7 (by positivity)
  linarith
theorem far_sep (w : Walk X o R ε v φ) (hR : 0 < R) {ψ G : ℝ} (hbig : 1 + 2 * G ≤ R * (1 - Real.cos ψ - 2 * ε)) {i i' : ℕ}
    (hd : Real.cos (φ i' - φ i) ≤ Real.cos ψ) {c c' : ℝ × ℝ} (hc : |c.1| + |c.2| ≤ G) (hc' : |c'.1| + |c'.2| ≤ G) :
    1 ≤ dist (pt v φ i c) (pt v φ i' c') := by
  have h1 := norm_pt_sub_le v φ i c
  have h2 := norm_pt_sub_le v φ i' c'
  have h3 := w.pos i
  have h4 := w.pos i'
  have h5 : R * (1 - Real.cos (φ i' - φ i)) ≤ ‖R • e (φ i) - R • e (φ i')‖ := by
    have h := real_inner_le_norm (e (φ i)) (R • e (φ i) - R • e (φ i'))
    rw [norm_e, one_mul, inner_sub_right, inner_smul_right, inner_smul_right, inner_e_e, inner_e_e, sub_self, Real.cos_zero] at h
    have h' : Real.cos (φ i - φ i') = Real.cos (φ i' - φ i) := by rw [← Real.cos_neg]; congr 1; ring
    rw [h'] at h
    linarith
  have h6 : R • e (φ i) - R • e (φ i') = (pt v φ i c - pt v φ i' c') - (pt v φ i c - v i) + (pt v φ i' c' - v i') -
      (v i - o - R • e (φ i)) + (v i' - o - R • e (φ i')) := by abel
  have h7 : ‖R • e (φ i) - R • e (φ i')‖ ≤ ‖pt v φ i c - pt v φ i' c'‖ + ‖pt v φ i c - v i‖ + ‖pt v φ i' c' - v i'‖ +
      ‖v i - o - R • e (φ i)‖ + ‖v i' - o - R • e (φ i')‖ := by
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    exact norm_sub_le _ _
  have h8 : R * (1 - Real.cos ψ) ≤ R * (1 - Real.cos (φ i' - φ i)) := mul_le_mul_of_nonneg_left (by linarith) hR.le
  rw [dist_eq_norm]
  linarith
theorem pt_per (w : Walk X o R ε v φ) (i : ℕ) (c : ℝ × ℝ) : pt v φ (i + X.card) c = pt v φ i c := by
  unfold pt
  rw [w.per_v, w.per_φ, e_add_two_pi]
theorem blocks_sep (w : Walk X o R ε v φ) (hR : 0 < R) {B : ℕ} {ψ G : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hψB : ((B : ℝ) + 3) * ψ ^ 2 ≤ 10)
    (hbig : 1 + 2 * G ≤ R * (1 - Real.cos ψ - 2 * ε)) {i i' : ℕ} (hi : i + B ≤ i') (hi' : i' + B ≤ i + X.card) {c c' : ℝ × ℝ}
    (hc3 : 3 ≤ c.1) (hcB : c.1 ≤ B - 3) (hcy : 0 ≤ c.2) (hc3' : 3 ≤ c'.1) (hcB' : c'.1 ≤ B - 3) (hcy' : 0 ≤ c'.2)
    (hc : |c.1| + |c.2| ≤ G) (hc' : |c'.1| + |c'.2| ≤ G) : 1 ≤ dist (pt v φ i c) (pt v φ i' c') := by
  have h0 : φ i ≤ φ i' := w.mono (by omega)
  rcases le_or_gt (φ i' - φ i) ψ with h | h
  · exact near_sep w hψ1 hψB hi h hcB hc3' hcy'
  rcases le_or_gt (φ (i + X.card) - φ i') ψ with h1 | h1
  · rw [dist_comm, ← pt_per w i c]
    exact near_sep w hψ1 hψB hi' h1 hcB' hc3 hcy
  · rw [w.per_φ] at h1
    refine far_sep w hR hbig ?_ hc hc'
    rcases le_or_gt (φ i' - φ i) Real.pi with h2 | h2
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hψ0 h2 h.le
    · have h3 : Real.cos (φ i' - φ i) = Real.cos (2 * Real.pi - (φ i' - φ i)) := by rw [Real.cos_two_pi_sub]
      rw [h3]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hψ0 (by linarith) (by linarith)
theorem exists_newSet (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {A : Finset R2d} (hXA : X ⊆ A) (hA : Sep (A : Set R2d)) {B : ℕ} {Y ρ σ ψ : ℝ}
    (hσ : B * (B / R + ε) ≤ σ) (hσ1 : σ ≤ 1 / 20) (hσρ : σ ≤ ρ) (hρ : 0 < ρ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hψB : ((B : ℝ) + 3) * ψ ^ 2 ≤ 10)
    (hbig : 1 + 2 * (B + |Y|) ≤ R * (1 - Real.cos ψ - 2 * ε)) (T : Finset ℕ) (Q : ℕ → Finset (ℝ × ℝ)) (hT : ∀ t ∈ T, (t + 1) * B ≤ X.card)
    (hQ : ∀ t ∈ T, Pattern B Y ρ (Q t)) :
    ∃ A' : Finset R2d, A'.card = (A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d))).card + ∑ t ∈ T, (Q t).card ∧ Sep (A' : Set R2d) ∧
      ∀ x ∈ A', x ∈ convexHull ℝ (X : Set R2d) ∨ ∃ t ∈ T, ∃ c ∈ Q t, x = pt v φ (t * B) c := by
  have hs3 : 0 ≤ √3 := Real.sqrt_nonneg _
  have hbd : ∀ t ∈ T, ∀ c ∈ Q t, 0 ≤ c.2 ∧ |c.1| + |c.2| ≤ B + |Y| := by
    intro t ht c hc
    obtain ⟨h1, h2, h3, h4, -⟩ := (hQ t ht).1 c hc
    have h5 : 0 ≤ c.2 := by linarith
    refine ⟨h5, ?_⟩
    rw [abs_of_nonneg h5, abs_of_nonneg (by linarith : 0 ≤ c.1)]
    linarith [le_abs_self Y]
  have hnew : ∀ t ∈ T, ∀ c ∈ Q t, ∀ t' ∈ T, ∀ c' ∈ Q t', (t ≠ t' ∨ c ≠ c') → 1 ≤ dist (pt v φ (t * B) c) (pt v φ (t' * B) c') := by
    have hlt : ∀ t ∈ T, ∀ c ∈ Q t, ∀ t' ∈ T, ∀ c' ∈ Q t', t < t' → 1 ≤ dist (pt v φ (t * B) c) (pt v φ (t' * B) c') := by
      intro t ht c hc t' ht' c' hc' h
      obtain ⟨h1, h2, -, -, -⟩ := (hQ t ht).1 c hc
      obtain ⟨h1', h2', -, -, -⟩ := (hQ t' ht').1 c' hc'
      have h3 : (t + 1) * B ≤ t' * B := Nat.mul_le_mul_right B h
      have h4 := hT t' ht'
      rw [add_mul, one_mul] at h3 h4
      exact blocks_sep w hR hψ0 hψ1 hψB hbig h3 (by omega) h1 h2 (hbd t ht c hc).1 h1' h2' (hbd t' ht' c' hc').1 (hbd t ht c hc).2 (hbd t' ht' c' hc').2
    intro t ht c hc t' ht' c' hc' h
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · exact hlt t ht c hc t' ht' c' hc' h1
    · subst h1
      have h2 : c ≠ c' := by tauto
      have h3 := (hQ t ht).2 c hc c' hc' h2
      rw [← dist_pt_pt_sq v φ (t * B) c c'] at h3
      by_contra h4
      have h5 := dist_nonneg (x := pt v φ (t * B) c) (y := pt v φ (t * B) c')
      nlinarith [not_le.1 h4]
    · rw [dist_comm]
      exact hlt t' ht' c' hc' t ht c hc h1
  have hold : ∀ t ∈ T, ∀ c ∈ Q t, ∀ z ∈ A, z ∈ convexHull ℝ (X : Set R2d) → 1 ≤ dist (pt v φ (t * B) c) z := by
    intro t ht c hc z hz hzX
    obtain ⟨h1, h2, h3, -, h5⟩ := (hQ t ht).1 c hc
    have h6 : B ≤ X.card := le_trans (by nlinarith) (hT t ht)
    exact kept_sep w hR hε hXA hA h6 hσ hσ1 hσρ hρ (t * B) hz hzX h1 h2 h3 h5
  refine ⟨A.filter (fun x => x ∈ convexHull ℝ (X : Set R2d)) ∪ T.biUnion (fun t => (Q t).image (pt v φ (t * B))), ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
    · congr 1
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.card_image_of_injOn
      intro c hc c' hc' h
      by_contra hne
      have := hnew t ht c hc t ht c' hc' (Or.inr hne)
      rw [h, dist_self] at this
      linarith
    · intro t ht t' ht' hne
      show Disjoint ((Q t).image (pt v φ (t * B))) ((Q t').image (pt v φ (t' * B)))
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc', h⟩ := Finset.mem_image.1 hx'
      have := hnew t ht c hc t' ht' c' hc' (Or.inl hne)
      rw [h, dist_self] at this
      linarith
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨t, ht, hx'⟩ := Finset.mem_biUnion.1 hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx'
      have := hold t ht c hc _ (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      rw [dist_self] at this
      linarith
  · intro x hx y hy hne
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx <;> rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
    · exact hA x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hne
    · obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      rw [dist_comm]
      exact hold t ht c hc x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact hold t ht c hc y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨t', ht', hy⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hy
      apply hnew t ht c hc t' ht' c' hc'
      by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      exact hne (by rw [not_not.1 h1, not_not.1 h2])
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Or.inl (Finset.mem_filter.1 hx).2
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact Or.inr ⟨t, ht, c, hc, rfl⟩
end
end E99Hoop.Corner.Glue
end

section -- E99Hoop.Corner.Count
open scoped EuclideanGeometry
open scoped Classical
open MeasureTheory
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace Count
theorem sum_blocks (f : ℕ → ℕ) (B T : ℕ) : ∑ i ∈ Finset.range (T * B), f i = ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range B, f (t * B + j) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
theorem card_le_window {S : Finset ℕ} {lo hi : ℝ} (hlh : lo ≤ hi) (hS : ∀ i ∈ S, lo ≤ (i : ℝ) ∧ (i : ℝ) ≤ hi) : (S.card : ℝ) ≤ hi - lo + 1 := by
  have h1 := card_le_of_growth (S := S) (f := fun i => (i : ℝ)) (c := 1) one_pos hlh (fun i _ j _ _ => by simp) hS
  rwa [div_one] at h1
theorem exists_shift_mem {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) {z : ℝ} (hz : z ∈ Z) :
    ∃ k : ℤ, z + k * (2 * Real.pi) ∈ Z ∧ 0 ≤ z + k * (2 * Real.pi) ∧ z + k * (2 * Real.pi) < 2 * Real.pi := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z 0
  rw [zsmul_eq_mul] at hk
  exact ⟨k, (mem_add_int_mul hZper k z).1 hz, hk.1, by linarith [hk.2]⟩
theorem eta_le {Z : Set ℝ} (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) (hne : Z.Nonempty) {η δ : ℝ} (hη : 0 < η) (hδ : δ < 1)
    (h : volume.real (Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi)) ≤ δ) : η ≤ δ := by
  have hpi := Real.pi_gt_three
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨k, hz, h0, h1⟩ := exists_shift_mem hZper hz₀
  set z := z₀ + k * (2 * Real.pi)
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'2 : η' ≤ η := min_le_left _ _
  have hfin : volume (Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have key : η' ≤ δ := by
    rcases le_total z Real.pi with h2 | h2
    · have hsub : Set.Ico z (z + η') ⊆ Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi) := by
        intro x hx
        refine ⟨Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩, by linarith [hx.1], by linarith [hx.2]⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have h3 := measureReal_mono hsub hfin
      rw [Real.volume_real_Ico_of_le (by linarith)] at h3
      linarith
    · have hsub : Set.Ioc (z - η') z ⊆ Metric.thickening η Z ∩ Set.Icc 0 (2 * Real.pi) := by
        intro x hx
        refine ⟨Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩, by linarith [hx.1], by linarith [hx.2]⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have h3 := measureReal_mono hsub hfin
      rw [Real.volume_real_Ioc_of_le (by linarith)] at h3
      linarith
  rcases min_choice η 1 with h3 | h3
  · rw [← h3]
    exact key
  · rw [hη', h3] at key
    linarith
theorem finite_window {Z : Set ℝ} (hZ : (Z ∩ Set.Icc 0 (2 * Real.pi)).Finite) (hZper : ∀ θ, θ ∈ Z ↔ θ + 2 * Real.pi ∈ Z) :
    (Z ∩ Set.Icc (-1) 14).Finite := by
  have hpi := Real.pi_gt_three
  have hfin : (⋃ k ∈ Set.Icc (-3 : ℤ) 3, (fun x : ℝ => x - k * (2 * Real.pi)) '' (Z ∩ Set.Icc 0 (2 * Real.pi))).Finite :=
    (Set.finite_Icc (-3 : ℤ) 3).biUnion fun k _ => hZ.image _
  refine hfin.subset ?_
  rintro x ⟨hx, hx1, hx2⟩
  obtain ⟨k, h1, h2, h3⟩ := exists_shift_mem hZper hx
  have h4 : -3 ≤ k := by
    by_contra hc
    have h5 : (k : ℝ) ≤ -4 := by exact_mod_cast (by omega : k ≤ -4)
    nlinarith
  have h5 : k ≤ 3 := by
    by_contra hc
    have h6 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
    nlinarith
  exact Set.mem_biUnion (Set.mem_Icc.2 ⟨h4, h5⟩) ⟨x + k * (2 * Real.pi), ⟨h1, h2, h3.le⟩, by ring⟩
variable {X : Finset R2d} {o : R2d} {R ε : ℝ} {v : ℕ → R2d} {φ : ℕ → ℝ}
theorem angle_near (w : Walk X o R ε v φ) {i : ℕ} (hi : i ≤ 2 * X.card) : |φ i - φ 0 - i / R| ≤ ε := by
  have h1 := w.lin 0 i (Nat.zero_le _) (by omega)
  simpa using h1
theorem card_near (w : Walk X o R ε v φ) : |2 * Real.pi - X.card / R| ≤ ε := by
  have h1 := angle_near w (show X.card ≤ 2 * X.card by omega)
  have h2 := w.per_φ 0
  rw [zero_add] at h2
  rwa [h2, add_sub_cancel_left] at h1
theorem card_near_le (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {Z : Set ℝ} {F : Finset ℝ} (hF : ∀ z ∈ Z, -1 ≤ z → z ≤ 14 → z ∈ F)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) :
    (((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening η Z)).card : ℝ) ≤ F.card * (2 * (η + ε) * R + 1) := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsub : (Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening η Z) ⊆
      F.biUnion (fun z => (Finset.range X.card).filter (fun i => |φ i - z| < η)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨z, hz, hzi⟩ := Metric.mem_thickening_iff.1 h2
    rw [Real.dist_eq] at hzi
    have h3 := abs_lt.1 hzi
    have h4 := w.mono (Nat.zero_le i)
    have h5 := w.mono (Finset.mem_range.1 h1).le
    have h6 := w.per_φ 0
    rw [zero_add] at h6
    have h7 := w.start
    exact Finset.mem_biUnion.2 ⟨z, hF z hz (by linarith [h7.1]) (by linarith [h7.2]), Finset.mem_filter.2 ⟨h1, hzi⟩⟩
  have h1 : (((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening η Z)).card : ℝ) ≤
      ∑ z ∈ F, (((Finset.range X.card).filter (fun i => |φ i - z| < η)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have h2 := card_le_window (S := (Finset.range X.card).filter (fun i => |φ i - z| < η)) (lo := (z - φ 0 - (η + ε)) * R) (hi := (z - φ 0 + (η + ε)) * R)
    (mul_le_mul_of_nonneg_right (by linarith) hR.le) ?_
  · calc _ ≤ _ := h2
      _ = _ := by ring
  · intro i hi
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hi
    have h5 := abs_le.1 (angle_near w (show i ≤ 2 * X.card by have := Finset.mem_range.1 h3; omega))
    have h6 := abs_lt.1 h4
    constructor
    · rw [← le_div_iff₀ hR]
      linarith [h5.1, h5.2, h6.1, h6.2]
    · rw [← div_le_iff₀ hR]
      linarith [h5.1, h5.2, h6.1, h6.2]
theorem card_window_ge (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {B : ℕ} (hB : 0 < B) {θ₀ ω : ℝ} (hω : 0 < ω) (hω1 : ω < Real.pi / 4)
    (hsm : 3 * ε + B / R ≤ ω / 4) :
    ω * R / (4 * B) - 1 ≤ (((Finset.range (X.card / B)).filter
      (fun t => ∃ k : ℤ, φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω / 2) (θ₀ + ω / 2))).card : ℝ) := by
  have hpi := Real.pi_pos
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ₀ (φ 0)
  rw [zsmul_eq_mul] at hk
  obtain ⟨x, hx0, hx1, hx2, hx3⟩ : ∃ x : ℝ, 0 ≤ x ∧ x + ω / 2 ≤ 2 * Real.pi ∧ θ₀ - ω / 2 ≤ x + φ 0 - k * (2 * Real.pi) ∧
      x + ω / 2 + φ 0 - k * (2 * Real.pi) ≤ θ₀ + ω / 2 := by
    rcases le_total Real.pi (θ₀ + k * (2 * Real.pi) - φ 0) with h1 | h1
    · exact ⟨θ₀ + k * (2 * Real.pi) - φ 0 - ω / 2, by linarith, by linarith [hk.2], by linarith, by linarith⟩
    · exact ⟨θ₀ + k * (2 * Real.pi) - φ 0, by linarith [hk.1], by linarith, by linarith, by linarith⟩
  set lo := (x + ε) * R / B with hlo
  set up := (x + ω / 2 - 2 * ε - B / R) * R / B with hup
  have hBR : 0 < B / R := by positivity
  have hup0 : 0 ≤ up := by
    rw [hup]
    apply div_nonneg (mul_nonneg _ hR.le) hB0.le
    linarith
  have hsub : Finset.Icc ⌈lo⌉₊ ⌊up⌋₊ ⊆ (Finset.range (X.card / B)).filter
      (fun t => ∃ k : ℤ, φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω / 2) (θ₀ + ω / 2)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
    have h3 : lo ≤ t := (Nat.le_ceil lo).trans (by exact_mod_cast h1)
    have h4 : (t : ℝ) ≤ up := (Nat.le_floor_iff hup0).1 h2
    have h5 : x + ε ≤ (t * B : ℕ) / R := by
      rw [le_div_iff₀ hR]
      rw [hlo, div_le_iff₀ hB0] at h3
      push_cast
      exact h3
    have h6 : ((t * B : ℕ) : ℝ) / R ≤ x + ω / 2 - 2 * ε - B / R := by
      rw [div_le_iff₀ hR]
      rw [hup, le_div_iff₀ hB0] at h4
      push_cast
      exact h4
    have h7 := abs_le.1 (card_near w)
    have h8 : (t + 1) * B ≤ X.card := by
      have h9 : (((t + 1) * B : ℕ) : ℝ) / R ≤ X.card / R := by
        have h10 : (((t + 1) * B : ℕ) : ℝ) / R = ((t * B : ℕ) : ℝ) / R + B / R := by
          push_cast
          ring
        rw [h10]
        linarith [h7.2]
      have h11 := (div_le_div_iff_of_pos_right hR).1 h9
      exact_mod_cast h11
    have h9 := abs_le.1 (angle_near w (show t * B ≤ 2 * X.card by nlinarith))
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Nat.le_div_iff_mul_le hB).2 h8), -k, ?_⟩
    push_cast
    constructor
    · linarith [h9.1]
    · linarith [h9.2]
  have h1 : ((Finset.Icc ⌈lo⌉₊ ⌊up⌋₊).card : ℝ) ≤ _ := Nat.cast_le.2 (Finset.card_le_card hsub)
  refine le_trans ?_ h1
  rw [Nat.card_Icc]
  have h2 : (⌊up⌋₊ : ℝ) + 1 - ⌈lo⌉₊ ≤ ((⌊up⌋₊ + 1 - ⌈lo⌉₊ : ℕ) : ℝ) := by
    have h3 : ⌊up⌋₊ + 1 ≤ (⌊up⌋₊ + 1 - ⌈lo⌉₊) + ⌈lo⌉₊ := by omega
    have h4 : ((⌊up⌋₊ + 1 : ℕ) : ℝ) ≤ (((⌊up⌋₊ + 1 - ⌈lo⌉₊) + ⌈lo⌉₊ : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  have h3 := Nat.lt_floor_add_one up
  have h4 := Nat.ceil_lt_add_one (show 0 ≤ lo by positivity)
  have h5 : ω * R / (4 * B) ≤ up - lo := by
    have h6 : up - lo = (ω / 2 - 3 * ε - B / R) * R / B := by
      rw [hup, hlo]
      ring
    rw [h6]
    have h7 : ω * R / (4 * B) = ω / 4 * R / B := by
      field_simp
    rw [h7]
    apply div_le_div_of_nonneg_right _ hB0.le
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  linarith
end Count
end E99Hoop.Corner
end

section -- E99Hoop.Corner.StripsRev
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT supportFn)
namespace E99Hoop.Corner
open E99Hoop.SecOne E99Hoop.Close
namespace StripsRev
open StripsThick
theorem stay_high {f : ℕ → ℝ} {a b K : ℕ} {H : ℝ} (hstep : ∀ j, a ≤ j → j < b → |f (j + 1) - f j| ≤ 1) (ha : H ≤ f a)
    (hc : ((Finset.Ico a b).filter (fun j => |f j| < H)).card ≤ K) (hK : (K : ℝ) + 1 < 2 * H) :
    ∀ j, a ≤ j → j ≤ b → H - 1 - K ≤ f j := by
  have key : ∀ j, a ≤ j → j ≤ b → H - 1 - (((Finset.Ico a j).filter (fun i => |f i| < H)).card : ℝ) ≤ f j := by
    intro j haj
    induction j, haj using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      linarith
    | succ j haj ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (abs_le.1 (hstep j haj (by omega))).1
      have hle : ((Finset.Ico a j).filter (fun i => |f i| < H)).card ≤ K :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))).trans hc
      have hle' : (((Finset.Ico a j).filter (fun i => |f i| < H)).card : ℝ) ≤ K := by exact_mod_cast hle
      have hI : Finset.Ico a (j + 1) = insert j (Finset.Ico a j) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hI, Finset.filter_insert]
      split_ifs with hlow
      · rw [Finset.card_insert_of_notMem (by simp)]
        push_cast
        linarith
      · have h3 : H ≤ f j := by
          rcases le_abs.1 (not_lt.1 hlow) with h4 | h4
          · exact h4
          · linarith
        have h4 : (0 : ℝ) ≤ ((Finset.Ico a j).filter (fun i => |f i| < H)).card := Nat.cast_nonneg _
        linarith
  intro j h1 h2
  have h3 := key j h1 h2
  have hle : ((Finset.Ico a j).filter (fun i => |f i| < H)).card ≤ K :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h2))).trans hc
  have hle' : (((Finset.Ico a j).filter (fun i => |f i| < H)).card : ℝ) ≤ K := by exact_mod_cast hle
  linarith
theorem inner_split {u : R2d} (hu : ‖u‖ = 1) (x d : R2d) : inner ℝ x d = inner ℝ x u * inner ℝ u d + cross u x * cross u d := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  rw [inner_eq, inner_eq, inner_eq, cross, cross]
  linear_combination (-(x 0 * d 0) - x 1 * d 1) * h
section InRing
variable {n : ℕ} {A X : Finset R2d} {o : R2d} {R δ : ℝ} (h : Ring n A X o R δ)
include h
theorem tanB_nonneg : 0 ≤ tanB R δ := by
  unfold tanB
  have := h.round.nonneg
  positivity
theorem abs_height {p q : R2d × R2d} (hp : IsStrip (core A) p) (hq : IsStrip (core A) q) {k l : ℕ} (hk : k < hopLen (core A) p)
    (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) (hb : Bdry A X p) :
    3 / 4 * R ≤ |inner ℝ (mids (core A) q l - o) (q.2 - q.1)| := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨-, hmm, hin, -⟩ := crossing_facts hS ht hp hq hk hl he hd
  have hu := hp.norm_dir hS ht
  have hdn := hq.norm_dir hS ht
  have hc := (mids_step hS ht hk).2.2
  rw [hd] at hc
  have hc' := sqrt_three_gt.trans hc
  have h1 := h.tan_le hp hb hk.le
  have h2 := (h.mids_ring hp k).2.2
  have hτ := h.tanB_le
  have hτ0 := tanB_nonneg h
  set x := mids (core A) p k - o with hx
  set u := p.2 - p.1
  set d := q.2 - q.1
  have hsp := norm_sq_split x hu
  rw [inner_neg_J, cross_swap] at hsp
  have h3 : ‖x‖ ≤ |cross u x| + |inner ℝ x u| := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    rw [hsp, add_sq, sq_abs, sq_abs, neg_sq]
    have := mul_nonneg (abs_nonneg (cross u x)) (abs_nonneg (inner ℝ x u))
    linarith
  have h4 : 17 / 20 * |cross u x| ≤ |cross u x * cross u d| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hc'.le.trans (le_abs_self _)) (abs_nonneg _)
  have h5 : |inner ℝ x u * inner ℝ u d| ≤ tanB R δ * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul h1 hin.le (abs_nonneg _) hτ0
  have h6 : |cross u x * cross u d| ≤ |inner ℝ x d| + |inner ℝ x u * inner ℝ u d| := by
    have e : cross u x * cross u d = inner ℝ x d - inner ℝ x u * inner ℝ u d := by rw [inner_split hu x d]; ring
    rw [e]
    exact abs_sub _ _
  have h7 : |inner ℝ x d| ≤ |inner ℝ (mids (core A) q l - o) d| + 1 := by
    have e : inner ℝ x d = inner ℝ (mids (core A) q l - o) d + inner ℝ (mids (core A) p k - mids (core A) q l) d := by
      rw [← inner_add_left, hx]
      congr 1
      abel
    have h8 := abs_real_inner_le_norm (mids (core A) p k - mids (core A) q l) d
    rw [hdn, mul_one] at h8
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  linarith [h.round.small, h.round.big, h.round.nonneg]
theorem pos_high {p q : R2d × R2d} (hp : IsConn A X p) (hq : IsStrip (core A) q) {k l : ℕ} (hk : k < hopLen (core A) p)
    (hl : l < hopLen (core A) q) (he : rhombAt (core A) p k = rhombAt (core A) q l)
    (hd : mids (core A) p (k + 1) - mids (core A) p k = q.2 - q.1) : 3 / 4 * R ≤ inner ℝ (mids (core A) q l - o) (q.2 - q.1) := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨-, hmm, hin, -⟩ := crossing_facts hS ht hp.1 hq hk hl he hd
  have hu := hp.1.norm_dir hS ht
  have hdn := hq.norm_dir hS ht
  have hc := (mids_step hS ht hk).2.2
  rw [hd] at hc
  have hc' := sqrt_three_gt.trans hc
  have h1 := h.tan_le hp.1 (Or.inl (Or.inr hp.2.1)) hk.le
  have h2 := (h.cell_strip hp.1 hp.2.1 hk.le).2.1
  have hτ := h.tanB_le
  have hτ0 := tanB_nonneg h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set x := mids (core A) p k - o with hx
  set u := p.2 - p.1
  set d := q.2 - q.1
  have h4 : (R - δ) * (17 / 20) ≤ cross u x * cross u d :=
    mul_le_mul (by linarith) hc'.le (by norm_num) (by linarith [h.round.small, h.round.big, h.round.nonneg])
  have h5 : |inner ℝ x u * inner ℝ u d| ≤ tanB R δ * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul h1 hin.le (abs_nonneg _) hτ0
  have h6 := inner_split hu x d
  have h7 : inner ℝ x d ≤ inner ℝ (mids (core A) q l - o) d + 1 := by
    have e : inner ℝ x d = inner ℝ (mids (core A) q l - o) d + inner ℝ (mids (core A) p k - mids (core A) q l) d := by
      rw [← inner_add_left, hx]
      congr 1
      abel
    have h8 := real_inner_le_norm (mids (core A) p k - mids (core A) q l) d
    rw [hdn, mul_one] at h8
    linarith
  linarith [h.round.small, h.round.big, h.round.nonneg, (abs_le.1 h5).1]
theorem height_step {q : R2d × R2d} (hq : IsStrip (core A) q) {j : ℕ} (hj : j < hopLen (core A) q) :
    |inner ℝ (mids (core A) q (j + 1) - o) (q.2 - q.1) - inner ℝ (mids (core A) q j - o) (q.2 - q.1)| ≤ 1 :=
  ((h.step_facts q hq hj).1.trans (by norm_num)).le
theorem card_low_le {q : R2d × R2d} (hq : IsStrip (core A) q) : ((Finset.range (hopLen (core A) q)).filter
    (fun j => |inner ℝ (mids (core A) q j - o) (q.2 - q.1)| < 3 / 4 * R)).card ≤ (innerStrips A X).card := by
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have ex : ∀ j, j < hopLen (core A) q → ∃ s, IsStrip (core A) s ∧ ∃ i < hopLen (core A) s,
      rhombAt (core A) s i = rhombAt (core A) q j ∧ mids (core A) s (i + 1) - mids (core A) s i = q.2 - q.1 := by
    intro j hj
    obtain ⟨s, i, hs, hi, h1, h2⟩ := exists_crossing hS ht hj
    obtain ⟨h3, -, -, -⟩ := crossing_facts hS ht hq hs hj hi h1 h2
    refine ⟨_, hs.rev, hopLen (core A) s - (i + 1), ?_, ?_, ?_⟩
    · rw [hs.hopLen_rev hS ht]
      omega
    · unfold rhombAt
      rw [hs.dart_rev hS ht (by omega), hs.dart_rev hS ht (by omega), show hopLen (core A) s - (hopLen (core A) s - (i + 1)) = i + 1 by omega,
        show hopLen (core A) s - (hopLen (core A) s - (i + 1) + 1) = i by omega]
      unfold rhombAt at h1
      rw [h1]
      ext z
      simp only [revDart_fst, revDart_snd, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [hs.mids_rev hS ht (by omega), hs.mids_rev hS ht (by omega), show hopLen (core A) s - (hopLen (core A) s - (i + 1)) = i + 1 by omega,
        show hopLen (core A) s - (hopLen (core A) s - (i + 1) + 1) = i by omega, ← neg_sub, h3, neg_neg]
  choose! f hf using ex
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    obtain ⟨hj, hlow⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have hj := Finset.mem_range.1 hj
    obtain ⟨h1, i, hi, h2, h3⟩ := hf j hj
    refine Finset.mem_coe.2 (mem_innerStrips.2 ⟨h1, fun hb => ?_⟩)
    exact absurd hlow (not_lt.2 (abs_height h h1 hq hi hj h2 h3 hb))
  · intro j hj j' hj' hjj
    have hj := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1
    obtain ⟨h1, i, hi, h2, h3⟩ := hf j hj
    obtain ⟨-, i', hi', h2', -⟩ := hf j' hj'
    rw [← hjj] at hi' h2'
    exact (rhombAt_unique hS ht h1 hq (crossing_facts hS ht h1 hq hi hj h2 h3).2.2.2 hi hi' hj hj' h2 h2').2
theorem height_stays {q : R2d × R2d} (hq : IsStrip (core A) q) {K a b : ℕ} (hK : (innerStrips A X).card ≤ K) (hKR : (K : ℝ) + 1 ≤ R)
    (hb : b ≤ hopLen (core A) q) (ha : 3 / 4 * R ≤ inner ℝ (mids (core A) q a - o) (q.2 - q.1)) :
    ∀ j, a ≤ j → j ≤ b → 3 / 4 * R - 1 - K ≤ inner ℝ (mids (core A) q j - o) (q.2 - q.1) := by
  refine stay_high (f := fun j => inner ℝ (mids (core A) q j - o) (q.2 - q.1)) (fun j _ hj => height_step h hq (by omega)) ha ?_
    (by linarith [h.round.big])
  refine le_trans (Finset.card_le_card ?_) ((card_low_le h hq).trans hK)
  refine Finset.filter_subset_filter _ fun j hj => ?_
  exact Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hj).2; omega)
theorem height_stays_neg {q : R2d × R2d} (hq : IsStrip (core A) q) {K a b : ℕ} (hK : (innerStrips A X).card ≤ K) (hKR : (K : ℝ) + 1 ≤ R)
    (hb : b ≤ hopLen (core A) q) (ha : inner ℝ (mids (core A) q a - o) (q.2 - q.1) ≤ -(3 / 4 * R)) :
    ∀ j, a ≤ j → j ≤ b → 3 / 4 * R - 1 - K ≤ -inner ℝ (mids (core A) q j - o) (q.2 - q.1) := by
  refine stay_high (f := fun j => -inner ℝ (mids (core A) q j - o) (q.2 - q.1)) (fun j _ hj => ?_) (by linarith) ?_ (by linarith [h.round.big])
  · have h1 := height_step h hq (show j < hopLen (core A) q by omega)
    rw [← abs_neg] at h1
    convert h1 using 2
    ring
  · refine le_trans (Finset.card_le_card ?_) ((card_low_le h hq).trans hK)
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (Finset.mem_Ico.1 h1).2; omega), ?_⟩
    rwa [abs_neg] at h2
omit h in
theorem rev_dir (Y : Finset R2d) (q : R2d × R2d) : (revDart (hopEnd Y q)).2 - (revDart (hopEnd Y q)).1 = -(q.2 - q.1) := by
  rw [revDart_fst, revDart_snd, ← hopEnd_sub (X := Y) q, neg_sub]
theorem rev_mem_inner {q : R2d × R2d} (hq : q ∈ innerStrips A X) : revDart (hopEnd (core A) q) ∈ innerStrips A X := by
  obtain ⟨h1, h2⟩ := mem_innerStrips.1 hq
  refine mem_innerStrips.2 ⟨h1.rev, fun hb => h2 ?_⟩
  rcases hb with hb | hb
  · exact Or.inr hb
  · rw [h1.hopEnd_rev (lex_sepCore h.lex) (lex_triCore h.lex), revDart_revDart] at hb
    exact Or.inl hb
theorem not_pos_rev {K : ℕ} (hK : (innerStrips A X).card ≤ K) (hKR : (K : ℝ) + 1 ≤ R) {q p p' : R2d × R2d} (hp : PosCross A X p q) :
    ¬ PosCross A X p' (revDart (hopEnd (core A) q)) := by
  intro hp'
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  obtain ⟨c, hqi, k, hk, l, hl, he, hd⟩ := hp
  obtain ⟨c', -, k', hk', l', hl', he', hd'⟩ := hp'
  have hq := (mem_innerStrips.1 hqi).1
  have h1 := pos_high h c hq hk hl he hd
  have h2 := pos_high h c' hq.rev hk' hl' he' hd'
  rw [hq.hopLen_rev hS ht] at hl'
  rw [rev_dir, inner_neg_right, hq.mids_rev hS ht hl'.le] at h2
  have hR := h.round.big
  rcases le_total l (hopLen (core A) q - l') with hle | hle
  · have h3 := height_stays h hq hK hKR (Nat.sub_le _ _) h1 _ hle le_rfl
    linarith
  · have h3 := height_stays_neg h hq hK hKR hl.le (by linarith) _ hle le_rfl
    linarith
end InRing
end StripsRev
open StripsRev in
theorem stripRev : StripRev := by
  intro K
  refine ⟨K + 1, fun n A X o R δ h hR hK => ?_⟩
  have hS := lex_sepCore h.lex
  have ht := lex_triCore h.lex
  have hsub : posStrips A X ⊆ innerStrips A X := Finset.filter_subset _ _
  have hinj : (posStrips A X).card ≤ (innerStrips A X \ posStrips A X).card := by
    refine Finset.card_le_card_of_injOn (fun q => revDart (hopEnd (core A) q)) ?_ ?_
    · intro q hq
      obtain ⟨h1, p, hp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨rev_mem_inner h h1, fun h2 => ?_⟩)
      obtain ⟨-, p', hp'⟩ := Finset.mem_filter.1 h2
      exact not_pos_rev h hK hR hp hp'
    · intro q hq q' hq' hqq
      have h1 := (mem_innerStrips.1 (hsub (Finset.mem_coe.1 hq))).1
      have h2 := (mem_innerStrips.1 (hsub (Finset.mem_coe.1 hq'))).1
      have h3 := congrArg (fun r => revDart (hopEnd (core A) r)) hqq
      simp only at h3
      rw [h1.hopEnd_rev hS ht, h2.hopEnd_rev hS ht, revDart_revDart, revDart_revDart] at h3
      exact h3
  have h4 := Finset.card_sdiff_add_card_eq_card hsub
  omega
end E99Hoop.Corner
end

section -- E99Hoop.LargeCell.CaseA
open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne
namespace E99Hoop.LargeC
theorem ca_midpoint_inside {x y o : R2d} {R ε c : ℝ} (hR : 0 < R) (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (hεc : ε ≤ c ^ 2 / 48)
    (hx : dist x o ≤ (1 + ε) * R) (hy : dist y o ≤ (1 + ε) * R) (hxy : c * R ≤ dist x y) :
    dist (midpoint ℝ x y) o ≤ (1 - c ^ 2 / 16) * R := by
  have h1 := parallelogram_law_with_norm ℝ (x - o) (y - o)
  have e1 : x - o + (y - o) = (2 : ℝ) • (midpoint ℝ x y - o) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [e1, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm] at h1
  have h2 : dist x o ^ 2 ≤ ((1 + ε) * R) ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have h3 : dist y o ^ 2 ≤ ((1 + ε) * R) ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
  have h4 : (c * R) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ (by positivity) hxy 2
  have hcc : c ^ 2 ≤ 1 := by nlinarith
  have h5 : (1 + ε) * (1 + ε) - c ^ 2 / 4 ≤ (1 - c ^ 2 / 16) * (1 - c ^ 2 / 16) := by nlinarith [sq_nonneg (c ^ 2)]
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_pos hR hR).le
  have h7 : 0 ≤ (1 - c ^ 2 / 16) * R := mul_nonneg (by linarith) hR.le
  refine abs_le_of_sq_le_sq' ?_ h7 |>.2
  linarith
variable (S : LexSeq)
theorem ca_corners_far {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ k in U, ∀ X ∈ excCells (S.A k),
    (∀ x ∈ X, ∃ y ∈ X, c * S.R k ≤ dist y x) → ∀ x ∈ X, (1 - ε) * S.R k < dist x (S.o k) := by
  set ρ := min c (ε / 4) with hρ
  have hρ0 : 0 < ρ := lt_min hc (by positivity)
  filter_upwards [S.inner_exc (r := 1 - ε / 2) (by linarith) (ρ / 2) (by positivity), S.R_ge (2 / ε)] with k hk hR1 X hX hfar x hx
  by_contra hno
  push Not at hno
  have hR := S.R_pos k
  have hRε : 2 ≤ ε * S.R k := by rwa [div_le_iff₀ hε, mul_comm] at hR1
  have hcell := isCell_of_exc hX
  obtain ⟨y, hy, hxy⟩ := hfar x hx
  have h1 := ca_walk hcell.2.1 hcell.three_le (IsCell.card_added_le_one (S.lex k) hcell) (f := fun z => dist z x)
    (fun z w => abs_dist_sub_le z w x) hx hy (α := 0) (β := ρ * S.R k) (by simp)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le).trans hxy)
  have h2 : (((ccwSides X).filter (fun p => 0 - 1 / 2 ≤ dist (midpt p) x ∧ dist (midpt p) x ≤ ρ * S.R k + 1 / 2)).card : ℝ) ≤
      (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - ε / 2)).card : ℝ) := by
    norm_cast
    refine Finset.card_le_card_of_injOn (fun p => ⟨X, p⟩) ?_ ?_
    · intro p hp
      obtain ⟨hp1, -, hp2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨hX, hp1⟩, ?_⟩)
      show ‖place (S.o k) (S.R k) p‖ ≤ 1 - ε / 2
      rw [norm_place hR, div_le_iff₀ hR]
      have h3 := dist_triangle (midpt p) x (S.o k)
      have h4 : ρ * S.R k ≤ ε / 4 * S.R k := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
      linarith
    · intro p _ q _ he
      simpa using he
  have h5 : 0 < ρ * S.R k := by positivity
  linarith
theorem ca_perimeter_le {n : ℕ} {A X : Finset R2d} (h : IsLexMinimalOptimum n A) (hX : IsCell A X) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hs : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ ℓ) : ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ X.card + ℓ := by
  have h1 : ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ ∑ p ∈ ccwSides X, (1 + if dist p.1 p.2 ≠ 1 then ℓ else 0) := by
    refine Finset.sum_le_sum fun p hp => ?_
    split_ifs with hd
    · linarith [hs p hp]
    · push Not at hd
      linarith
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, card_ccwSides hX.2.1 hX.three_le, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]
  have h2 : ((addedSides X).card : ℝ) ≤ 1 := by exact_mod_cast IsCell.card_added_le_one h hX
  have h3 := mul_le_mul_of_nonneg_right h2 hℓ
  rw [one_mul] at h3
  exact add_le_add le_rfl h3
theorem large_or_small (hF : ShortSides S) {κ : ℝ} (hκ : 0 < κ) :
    (∀ᶠ k in U, ∃ P, LargeCell κ (S.A k) (S.o k) P) ∨ SmallCells S := by
  by_cases hsmall : SmallCells S
  · exact Or.inr hsmall
  left
  unfold SmallCells at hsmall
  simp only [not_forall] at hsmall
  obtain ⟨c, hc, hno⟩ := hsmall
  rw [not_eventually_U] at hno
  have hpi := Real.pi_pos
  set c₁ := min (c / (2 * Real.pi)) 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by positivity) one_pos
  have hc₁1 : c₁ ≤ 1 := min_le_right _ _
  set η := min (κ / 4) (c₁ ^ 2 / 16) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hηκ : η ≤ κ / 4 := min_le_left _ _
  have hηc : η ≤ c₁ ^ 2 / 16 := min_le_right _ _
  have hcc : c₁ ^ 2 ≤ 1 := by nlinarith
  set ε := η / 3 with hε
  have hε0 : 0 < ε := by positivity
  filter_upwards [hno, ca_corners_far S hc₁0 hε0, hF ε hε0, S.ball hε0, S.R_ge (1 / ε)] with k hk hfar hshort hball hR1
  push Not at hk
  obtain ⟨X, hX, hcard⟩ := hk
  have hR := S.R_pos k
  have hRε : 1 ≤ ε * S.R k := by rwa [div_le_iff₀ hε0, mul_comm] at hR1
  have hcell := isCell_of_exc hX
  have hconv := hcell.2.1
  have h3 := hcell.three_le
  have hXA : ∀ x ∈ X, x ∈ S.A k := fun x hx => Erdos99Lean.core_subset _ (hcell.1 hx)
  have hsep : ∀ p ∈ ccwSides X, 1 ≤ dist p.1 p.2 := by
    intro p hp
    have hp' := mem_ccwSides.1 hp
    exact lex_sep (S.lex k) _ (hXA _ hp'.1) _ (hXA _ hp'.2.1) hp'.2.2.1
  have hside : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ ε * S.R k := by
    intro p hp
    by_cases hd : dist p.1 p.2 = 1
    · rw [hd]; exact hRε
    · exact hshort p (mem_edgesT.2 (IsCell.added_edgeT (S.lex k) hcell (mem_ccwSides.1 hp) hd).1)
  have hfar1 : ∀ x ∈ X, ∃ y ∈ X, c₁ * S.R k ≤ dist y x := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := ca_exists_far hconv h3 hsep x
    refine ⟨y, hy, le_trans ?_ hxy⟩
    calc c₁ * S.R k ≤ c / (2 * Real.pi) * S.R k := mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le
      _ = c * S.R k / (2 * Real.pi) := by ring
      _ ≤ X.card / (2 * Real.pi) := div_le_div_of_nonneg_right hcard.le (by positivity)
  have hcor := hfar X hX hfar1
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  obtain ⟨y, hy, hxy⟩ := hfar1 x hx
  have hmid := ca_midpoint_inside hR hc₁0 hc₁1 hε0 (by linarith) (hball y (hXA y hy)) (hball x (hXA x hx)) hxy
  have hsub : Metric.closedBall (S.o k) ((1 - η) * S.R k) ⊆ convexHull ℝ (X : Set R2d) := by
    refine ca_ball_subset hconv h3 hside (fun z hz => ?_)
      ((convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)) (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)))
      (hmid.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le))
    have h4 := hcor z hz
    have h5 : η * S.R k = 3 * (ε * S.R k) := by rw [hε]; ring
    linarith
  have hper := ca_perimeter hconv h3 (mul_nonneg (by linarith) hR.le) hsub
  have hper2 := ca_perimeter_le (S.lex k) hcell (by positivity) hside
  have hq := (S.lex k).card_edgesT_le_pi_mul_diam
  have hD : Metric.diam (S.A k : Set R2d) = 2 * S.R k := S.D_eq k
  have hD2 : Metric.diam (S.A k : Set R2d) / 2 = S.R k := rfl
  refine ⟨Erdos99.cVerts X, ?_, inConvexPosition_iff.1 hconv, ?_, ?_, ?_⟩
  · rw [← cInterior_eq]
    exact hcell.2.2
  · intro z hz
    obtain ⟨w, rfl⟩ := Erdos99.toC.surjective z
    rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map, hD2] at hz
    exact (Erdos99Lean.toC_mem_convexHull_iff X w).2
      (hsub (Metric.mem_closedBall.2 (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le))))
  · intro z hz
    rw [Metric.mem_closedBall, hD2]
    exact (hball z (Finset.mem_coe.1 hz)).trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  · have h6 : (Erdos99.cVerts X).card = X.card := by
      unfold Erdos99.cVerts
      exact Finset.card_image_of_injective _ Erdos99.toC.injective
    rw [h6]
    rw [hD] at hq ⊢
    have h7 : Real.pi * (η * S.R k) ≤ 3.15 * (η * S.R k) := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity)
    have h8 : η * S.R k ≤ κ / 4 * S.R k := mul_le_mul_of_nonneg_right hηκ hR.le
    have h9 : η * S.R k = 3 * (ε * S.R k) := by rw [hε]; ring
    linarith
end E99Hoop.LargeC
end
