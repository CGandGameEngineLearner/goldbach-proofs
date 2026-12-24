import Conjectures.TriangleLogSaving.Nx05.NxGridB
namespace NXF
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma grid {i j : ℕ} (ii : i ∈ I) (jj : j ∈ I) (ij : i < j) : test i j := by
  have a : i < 175 := mem_range.mp ii
  let y : Fin 175 := ⟨j,mem_range.mp jj⟩
  by_cases b : i < 4
  · exact firstgrid ⟨i,b⟩ y ij
  by_cases z0 : i < 8
  · have w := gb0 ⟨i-4,by omega⟩ y
    change i-4+4 < j → test (i-4+4) j at w
    rw [Nat.sub_add_cancel (by omega : 4 ≤ i)] at w
    exact w ij
  by_cases z1 : i < 12
  · have w := gb1 ⟨i-8,by omega⟩ y
    change i-8+8 < j → test (i-8+8) j at w
    rw [Nat.sub_add_cancel (by omega : 8 ≤ i)] at w
    exact w ij
  by_cases z2 : i < 16
  · have w := gb2 ⟨i-12,by omega⟩ y
    change i-12+12 < j → test (i-12+12) j at w
    rw [Nat.sub_add_cancel (by omega : 12 ≤ i)] at w
    exact w ij
  by_cases z3 : i < 20
  · have w := gb3 ⟨i-16,by omega⟩ y
    change i-16+16 < j → test (i-16+16) j at w
    rw [Nat.sub_add_cancel (by omega : 16 ≤ i)] at w
    exact w ij
  by_cases z4 : i < 24
  · have w := gb4 ⟨i-20,by omega⟩ y
    change i-20+20 < j → test (i-20+20) j at w
    rw [Nat.sub_add_cancel (by omega : 20 ≤ i)] at w
    exact w ij
  by_cases z5 : i < 28
  · have w := gb5 ⟨i-24,by omega⟩ y
    change i-24+24 < j → test (i-24+24) j at w
    rw [Nat.sub_add_cancel (by omega : 24 ≤ i)] at w
    exact w ij
  by_cases z6 : i < 52
  · have w := gb6 ⟨i-28,by omega⟩ y
    change i-28+28 < j → test (i-28+28) j at w
    rw [Nat.sub_add_cancel (by omega : 28 ≤ i)] at w
    exact w ij
  by_cases z7 : i < 82
  · have w := gb7 ⟨i-52,by omega⟩ y
    change i-52+52 < j → test (i-52+52) j at w
    rw [Nat.sub_add_cancel (by omega : 52 ≤ i)] at w
    exact w ij
  by_cases z8 : i < 124
  · have w := gb8 ⟨i-82,by omega⟩ y
    change i-82+82 < j → test (i-82+82) j at w
    rw [Nat.sub_add_cancel (by omega : 82 ≤ i)] at w
    exact w ij
  have w := gb9 ⟨i-124,by omega⟩ y
  change i-124+124 < j → test (i-124+124) j at w
  rw [Nat.sub_add_cancel (by omega : 124 ≤ i)] at w
  exact w ij
end NXF
