import Conjectures.TriangleLogSaving.Kt02.PairSound
import Conjectures.TriangleLogSaving.Kt02.Pair0
import Conjectures.TriangleLogSaving.Kt02.Pair1
import Conjectures.TriangleLogSaving.Kt02.Pair2
import Conjectures.TriangleLogSaving.Kt02.Pair3
import Conjectures.TriangleLogSaving.Kt02.Pair4
import Conjectures.TriangleLogSaving.Kt02.Pair5
import Conjectures.TriangleLogSaving.Kt02.Pair6
import Conjectures.TriangleLogSaving.Kt02.Pair7
import Conjectures.TriangleLogSaving.Kt02.Pair8
import Conjectures.TriangleLogSaving.Kt02.Pair9

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo
open Finset PairCert

lemma PairCert.all_pairs (x y : ℕ) (hy : y ∈ D) (hlt : x < y) : ∃ c, chk x y c = true := by
  have hen : y < 171 := mem_range.mp hy
  by_cases hb0 : x < 17
  · have h := test0 ⟨x - 0, by omega⟩
    have ex : 0 + (⟨x - 0, by omega⟩ : Fin 17).val = x := by
      change 0 + (x - 0) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb1 : x < 34
  · have h := test1 ⟨x - 17, by omega⟩
    have ex : 17 + (⟨x - 17, by omega⟩ : Fin 17).val = x := by
      change 17 + (x - 17) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb2 : x < 51
  · have h := test2 ⟨x - 34, by omega⟩
    have ex : 34 + (⟨x - 34, by omega⟩ : Fin 17).val = x := by
      change 34 + (x - 34) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb3 : x < 68
  · have h := test3 ⟨x - 51, by omega⟩
    have ex : 51 + (⟨x - 51, by omega⟩ : Fin 17).val = x := by
      change 51 + (x - 51) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb4 : x < 85
  · have h := test4 ⟨x - 68, by omega⟩
    have ex : 68 + (⟨x - 68, by omega⟩ : Fin 17).val = x := by
      change 68 + (x - 68) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb5 : x < 102
  · have h := test5 ⟨x - 85, by omega⟩
    have ex : 85 + (⟨x - 85, by omega⟩ : Fin 17).val = x := by
      change 85 + (x - 85) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb6 : x < 119
  · have h := test6 ⟨x - 102, by omega⟩
    have ex : 102 + (⟨x - 102, by omega⟩ : Fin 17).val = x := by
      change 102 + (x - 102) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb7 : x < 136
  · have h := test7 ⟨x - 119, by omega⟩
    have ex : 119 + (⟨x - 119, by omega⟩ : Fin 17).val = x := by
      change 119 + (x - 119) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  by_cases hb8 : x < 153
  · have h := test8 ⟨x - 136, by omega⟩
    have ex : 136 + (⟨x - 136, by omega⟩ : Fin 17).val = x := by
      change 136 + (x - 136) = x
      omega
    rw [ex] at h
    exact check_mono hy hlt h
  have h := test9 ⟨x - 153, by omega⟩
  have ex : 153 + (⟨x - 153, by omega⟩ : Fin 17).val = x := by
    change 153 + (x - 153) = x
    omega
  rw [ex] at h
  exact check_mono hy hlt h

lemma pairDone : pairOK := by
  intro e x _hx y hy hne T hz h
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨c,hc⟩ := all_pairs x y hy hlt
    exact chk_ok hz h hc
  · obtain ⟨c,hc⟩ := all_pairs y x _hx hgt
    have he : ({y,x} : Finset ℕ) = {x,y} := by ext; simp [or_comm]
    rw [← he]
    apply chk_ok (e:=e) hz _ hc
    unfold Admits
    rw [he]
    exact h

end KTTwo
