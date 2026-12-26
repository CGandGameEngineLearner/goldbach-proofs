import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Packet

namespace F.Cup
open Finset
namespace WCost

def point (b : Bool) : ℕ := if b then 1 else 0

def quota (i : ℕ) : ℕ := if tag i = 0 then 1 else 0

def spend (i : ℕ) : ℕ :=
  2 * (point (mt 725 i) +
     point (mt 678 i) +
     point (mt 783 i) +
     point (mt 538 i) +
     point (mt 697 i) +
     point (mt 60 i)) +
  point (tr 0 i) + point (tr 1 i) + point (tr 2 i) + 2 * point (tr 3 i)

def used (i : ℕ) : ℕ :=
  point (tr 4 i) +
  point (tr 5 i) +
  point (tr 6 i) +
  point (tr 7 i) +
  point (tr 8 i) +
  point (tr 9 i) +
  point (tr 10 i) +
  point (tr 11 i) +
  point (tr 12 i) +
  point (tr 13 i) +
  point (tr 14 i) +
  point (tr 15 i)

def check (i : ℕ) : Bool := decide (spend i ≤ 2 * quota i) && decide (used i ≤ quota i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch0 : (List.range 320).all (fun j => check (0+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch320 : (List.range 320).all (fun j => check (320+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch640 : (List.range 320).all (fun j => check (640+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch960 : (List.range 320).all (fun j => check (960+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1280 : (List.range 320).all (fun j => check (1280+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1600 : (List.range 320).all (fun j => check (1600+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch1920 : (List.range 320).all (fun j => check (1920+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2240 : (List.range 320).all (fun j => check (2240+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2560 : (List.range 320).all (fun j => check (2560+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch2880 : (List.range 320).all (fun j => check (2880+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3200 : (List.range 320).all (fun j => check (3200+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3520 : (List.range 320).all (fun j => check (3520+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch3840 : (List.range 320).all (fun j => check (3840+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch4160 : (List.range 320).all (fun j => check (4160+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 70000000 in
theorem batch4480 : (List.range 297).all (fun j => check (4480+j)) = true := by decide +kernel

theorem piece {a n i : ℕ} (h : (List.range n).all (fun j => check (a+j)) = true)
    (lo : a ≤ i) (hi : i < a+n) : check i = true := by
  simpa only [Nat.add_sub_of_le lo] using List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))

set_option maxHeartbeats 4000000 in
theorem checked (i : ℕ) (hi : i < 4777) : check i = true := by
  by_cases h0 : i < 320
  · exact piece batch0 (by omega) h0
  by_cases h320 : i < 640
  · exact piece batch320 (by omega) h320
  by_cases h640 : i < 960
  · exact piece batch640 (by omega) h640
  by_cases h960 : i < 1280
  · exact piece batch960 (by omega) h960
  by_cases h1280 : i < 1600
  · exact piece batch1280 (by omega) h1280
  by_cases h1600 : i < 1920
  · exact piece batch1600 (by omega) h1600
  by_cases h1920 : i < 2240
  · exact piece batch1920 (by omega) h1920
  by_cases h2240 : i < 2560
  · exact piece batch2240 (by omega) h2240
  by_cases h2560 : i < 2880
  · exact piece batch2560 (by omega) h2560
  by_cases h2880 : i < 3200
  · exact piece batch2880 (by omega) h2880
  by_cases h3200 : i < 3520
  · exact piece batch3200 (by omega) h3200
  by_cases h3520 : i < 3840
  · exact piece batch3520 (by omega) h3520
  by_cases h3840 : i < 4160
  · exact piece batch3840 (by omega) h3840
  by_cases h4160 : i < 4480
  · exact piece batch4160 (by omega) h4160
  exact piece batch4480 (by omega) hi

theorem sum_point (S : Finset ℕ) (f : ℕ → ℕ → Bool) (k : ℕ) :
    (∑ i ∈ S, point (f k i)) = (S.filter fun i => f k i).card := by
  unfold point
  rw [← sum_filter]
  simp

theorem sum_quota (S : Finset ℕ) :
    (∑ i ∈ S, quota i) = S.card - (nz S).card := by
  have eq : (∑ i ∈ S, quota i) + (nz S).card = S.card := by
    have e : (nz S).card = ∑ i ∈ S, if tag i ≠ 0 then 1 else 0 := by
      rw [← sum_filter]
      simp [nz]
    rw [e, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, 1 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : tag i = 0 <;> simp [quota,h]
      _ = S.card := by simp
  omega

theorem min_one {S : Finset ℕ} (r : ready S) (t : ℕ) (ht : t < 784) :
    1 ≤ (S.filter fun i => mt t i).card := by
  obtain ⟨i,hi,mi⟩ := r.2 t ht
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,mi⟩⟩

end WCost
open WCost

set_option maxHeartbeats 2000000 in
theorem weight {S : Finset ℕ} (r : ready S) :
    12 + (hits S 0).card + (hits S 1).card + (hits S 2).card + 2*(hits S 3).card ≤
      2*(S.card - (nz S).card) := by
  have z (i : ℕ) (hi : i ∈ S) : spend i ≤ 2 * quota i := by
    have w := checked i (r.1 i hi)
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at w
    exact w.1
  have le := sum_le_sum z
  simp only [spend, sum_add_distrib, ← Finset.mul_sum, sum_point, sum_quota] at le
  have h725 := min_one r 725 (by decide)
  have h678 := min_one r 678 (by decide)
  have h783 := min_one r 783 (by decide)
  have h538 := min_one r 538 (by decide)
  have h697 := min_one r 697 (by decide)
  have h60 := min_one r 60 (by decide)
  unfold hits
  omega

set_option maxHeartbeats 2000000 in
theorem erase_some {S : Finset ℕ} (r : ready S) (b : S.card - (nz S).card ≤ 8) :
    ∃ k, 4 ≤ k ∧ k < 16 ∧ hits S k = ∅ := by
  have z (i : ℕ) (hi : i ∈ S) : used i ≤ quota i := by
    have w := checked i (r.1 i hi)
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at w
    exact w.2
  have le := sum_le_sum z
  simp only [used, sum_add_distrib, sum_point, sum_quota] at le
  by_contra! h
  have cover (k : ℕ) (hl : 4 ≤ k) (hu : k < 16) : 1 ≤ (hits S k).card :=
    card_pos.mpr (h k hl hu)
  have h4 := cover 4 (by decide) (by decide)
  have h5 := cover 5 (by decide) (by decide)
  have h6 := cover 6 (by decide) (by decide)
  have h7 := cover 7 (by decide) (by decide)
  have h8 := cover 8 (by decide) (by decide)
  have h9 := cover 9 (by decide) (by decide)
  have h10 := cover 10 (by decide) (by decide)
  have h11 := cover 11 (by decide) (by decide)
  have h12 := cover 12 (by decide) (by decide)
  have h13 := cover 13 (by decide) (by decide)
  have h14 := cover 14 (by decide) (by decide)
  have h15 := cover 15 (by decide) (by decide)
  unfold hits at *
  omega

end F.Cup
