import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Focus

namespace F.Cup
open Finset
def skip (l : ℕ) := axes.findIdx fun j => place j == er l
def inn (T : Finset ℕ) := ∀ j ∈ T, j < 36 ∧ selected j = true
def triList : List ℕ := [0,1,2,3,16,17,18,19,20]
def t4 := List.range 4
def erList := List.range' 4 12

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem dim_data :
    (∀ k ∈ triList, (frame k).card = 5) ∧
    (∀ k ∈ t4, inn (frame k) ∧ ∀ l ∈ erList,
      (region k l).card = 6 ∧ inn (region k l)) ∧
    (∀ l ∈ erList, skip l ∈ frame l ∧ place (skip l) = er l ∧ er l ∈ (I \ L)) ∧
    (∀ j ∈ axes, j < 2 → 175 ≤ place j) ∧
    (∀ j ∈ axes, ∀ k ∈ List.range 21, place j ∈ focus k → (need j).testBit k = true) := by
  unfold inn
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem table :
    (∀ a ∈ axes, coeff (baseMask (place a)) a ≠ 0 ∧
      ∀ b ∈ axes, b ≠ a → coeff (baseMask (place a)) b = 0) ∧
    (∀ i ∈ (I \ L), ∀ j ∈ axes, i ≠ place j → coeff (code i) j = 0) ∧
    (∀ j ∈ axes, selected j = true →
      coeff (extra 443) j = coeff (extra 43) j + coeff (extra 441) j) := by decide +kernel

theorem good_axis {i : ℕ} (hi : i < 36) : i ∈ axes := List.mem_range.mpr hi
theorem good_tri {k : ℕ} (hk : isTri k) : k ∈ triList := by
  simp [triList]
  unfold isTri at hk
  omega
theorem good_er {l : ℕ} (hl : 4 ≤ l) (hl' : l < 16) : l ∈ erList := by
  exact List.mem_range'.mpr ⟨l-4,by omega,by omega⟩
theorem frame_lt {k j : ℕ} (h : j ∈ frame k) : j < 36 :=
  mem_range.mp (mem_filter.mp h).1
theorem frame_avoid {k j i : ℕ} (h : j ∈ frame k) (hi : i ∈ I \ L)
    (hm : i ∉ focus k) : coeff (code i) j = 0 := by
  have hj := good_axis (frame_lt h)
  apply table.2.1 i hi j hj
  rcases (mem_filter.mp h).2 with h|h
  · have hd := dim_data.2.2.2.1 j hj h
    have hh : i < 175 := mem_range.mp (mem_sdiff.mp hi).1
    omega
  exact fun e => hm (e.symm ▸ h)
end F.Cup
