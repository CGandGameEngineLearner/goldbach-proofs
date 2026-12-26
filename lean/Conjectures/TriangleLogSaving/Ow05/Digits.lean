import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Anchor
import Conjectures.TriangleLogSaving.Ow05.V0
import Conjectures.TriangleLogSaving.Ow05.V1
import Conjectures.TriangleLogSaving.Ow05.V2
import Conjectures.TriangleLogSaving.Ow05.V3
import Conjectures.TriangleLogSaving.Ow05.V4
import Conjectures.TriangleLogSaving.Ow05.V5

/- WVC -/

namespace F.Cup
open Finset

def Tested := ∀ i < 4777, testV i = true

theorem quiet {i k : ℕ} (hi : i < 4777) (ht : Tested) (hz : tag i = 0)
    (hk : k < 21) (hc : tr k i = false) :
    ∀ j ∈ frame k, coeff (extra i) j = 0 := by
  intro j hj
  have ha := good_axis (frame_lt hj)
  have w := ht i hi
  rw [testV,if_pos hz] at w
  have b := List.all_eq_true.mp w j ha
  simp only [cleanAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  rcases b with eq|⟨h2,hm⟩
  · rw [coeff,eq,sub_self]
  have hf := (mem_filter.mp hj).2.resolve_left (Nat.not_lt.mpr h2)
  have q := dim_data.2.2.2.2 j ha k (List.mem_range.mpr hk) hf
  have t := congrArg (fun v : ℕ => v.testBit k) hm
  unfold tr at hc
  simp [Nat.testBit_and,q,hc] at t

theorem scale {i : ℕ} (hi : i < 4777) (ht : Tested) (hz : tag i ≠ 0) (hg : tag i ≠ 1)
    {j : ℕ} (hj : j < 36) (hs : selected j) :
    coeff (extra i) j = if flipFlag i then -coeff (extra (tag i)) j else coeff (extra (tag i)) j := by
  have w := ht i hi
  rw [testV,if_neg hz,if_neg hg] at w
  have b := List.all_eq_true.mp w j (good_axis hj)
  simp only [hs,Bool.not_true,Bool.false_or] at b
  unfold coeff
  by_cases u : flipFlag i = true
  · rw [if_pos u] at b ⊢
    have z' := beq_iff_eq.mp b
    omega
  rw [if_neg u] at b ⊢
  rw [beq_iff_eq.mp b]
end F.Cup

/- WVJoin -/

namespace F.Cup
set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem reviewed : Tested := by
  have he : List.range 4777 = List.range' 0 800 ++ List.range' 800 800 ++ List.range' 1600 800 ++
      List.range' 2400 800 ++ List.range' 3200 800 ++ List.range' 4000 777 := by decide +kernel
  have hv : (List.range 4777).all testV = true := by
    rw [he]
    simp only [List.all_append,seg0,seg1,seg2,seg3,seg4,seg5,Bool.and_self]
  exact fun i hi => List.all_eq_true.mp hv i (List.mem_range.mpr hi)
end F.Cup
