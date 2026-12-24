import Conjectures.TriangleLogSaving.Ks04.Test0
import Conjectures.TriangleLogSaving.Ks04.Test1
import Conjectures.TriangleLogSaving.Ks04.Test2
import Conjectures.TriangleLogSaving.Ks04.Test3
import Conjectures.TriangleLogSaving.Ks04.Test4
import Conjectures.TriangleLogSaving.Ks04.Test5
import Conjectures.TriangleLogSaving.Ks04.Test6
import Conjectures.TriangleLogSaving.Ks04.Test7
import Conjectures.TriangleLogSaving.Ks04.Test8
import Conjectures.TriangleLogSaving.Ks04.Test9
import Conjectures.TriangleLogSaving.Ks04.Test10
import Conjectures.TriangleLogSaving.Ks04.Test11
import Conjectures.TriangleLogSaving.Ks04.Test12
import Conjectures.TriangleLogSaving.Ks04.Test13
import Conjectures.TriangleLogSaving.Ks04.Test14
import Conjectures.TriangleLogSaving.Ks04.Test15
import Conjectures.TriangleLogSaving.Ks04.Test16
import Conjectures.TriangleLogSaving.Ks04.Test17
import Conjectures.TriangleLogSaving.Ks04.Test18
import Conjectures.TriangleLogSaving.Ks04.Test19
import Conjectures.TriangleLogSaving.Ks04.Test20
import Conjectures.TriangleLogSaving.Ks04.Test21
import Conjectures.TriangleLogSaving.Ks04.Test22
import Conjectures.TriangleLogSaving.Ks04.Test23
import Conjectures.TriangleLogSaving.Ks04.Test24
import Conjectures.TriangleLogSaving.Ks04.Test25
import Conjectures.TriangleLogSaving.Ks04.Test26
import Conjectures.TriangleLogSaving.Ks04.Test27
import Conjectures.TriangleLogSaving.Ks04.Test28
import Conjectures.TriangleLogSaving.Ks04.Test29
import Conjectures.TriangleLogSaving.Ks04.Test30
import Conjectures.TriangleLogSaving.Ks04.Test31

namespace KAO
open Finset
set_option maxHeartbeats 5000000 in
lemma rootOK : ∀ i ∈ I, goodRoot i = true := by
  intro i hi
  have hh : i < 176 := mem_range.mp hi
  by_cases hb0 : i < 1
  · have h : goodRoot (0 + (i - 0)) = true := root0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases hb1 : i < 2
  · have h : goodRoot (1 + (i - 1)) = true := root1 ⟨i - 1, by omega⟩
    rwa [show 1 + (i - 1) = i by omega] at h
  by_cases hb2 : i < 3
  · have h : goodRoot (2 + (i - 2)) = true := root2 ⟨i - 2, by omega⟩
    rwa [show 2 + (i - 2) = i by omega] at h
  by_cases hb3 : i < 4
  · have h : goodRoot (3 + (i - 3)) = true := root3 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases hb4 : i < 5
  · have h : goodRoot (4 + (i - 4)) = true := root4 ⟨i - 4, by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases hb5 : i < 6
  · have h : goodRoot (5 + (i - 5)) = true := root5 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases hb6 : i < 7
  · have h : goodRoot (6 + (i - 6)) = true := root6 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases hb7 : i < 8
  · have h : goodRoot (7 + (i - 7)) = true := root7 ⟨i - 7, by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases hb8 : i < 9
  · have h : goodRoot (8 + (i - 8)) = true := root8 ⟨i - 8, by omega⟩
    rwa [show 8 + (i - 8) = i by omega] at h
  by_cases hb9 : i < 10
  · have h : goodRoot (9 + (i - 9)) = true := root9 ⟨i - 9, by omega⟩
    rwa [show 9 + (i - 9) = i by omega] at h
  by_cases hb10 : i < 11
  · have h : goodRoot (10 + (i - 10)) = true := root10 ⟨i - 10, by omega⟩
    rwa [show 10 + (i - 10) = i by omega] at h
  by_cases hb11 : i < 12
  · have h : goodRoot (11 + (i - 11)) = true := root11 ⟨i - 11, by omega⟩
    rwa [show 11 + (i - 11) = i by omega] at h
  by_cases hb12 : i < 13
  · have h : goodRoot (12 + (i - 12)) = true := root12 ⟨i - 12, by omega⟩
    rwa [show 12 + (i - 12) = i by omega] at h
  by_cases hb13 : i < 14
  · have h : goodRoot (13 + (i - 13)) = true := root13 ⟨i - 13, by omega⟩
    rwa [show 13 + (i - 13) = i by omega] at h
  by_cases hb14 : i < 15
  · have h : goodRoot (14 + (i - 14)) = true := root14 ⟨i - 14, by omega⟩
    rwa [show 14 + (i - 14) = i by omega] at h
  by_cases hb15 : i < 16
  · have h : goodRoot (15 + (i - 15)) = true := root15 ⟨i - 15, by omega⟩
    rwa [show 15 + (i - 15) = i by omega] at h
  by_cases hb16 : i < 17
  · have h : goodRoot (16 + (i - 16)) = true := root16 ⟨i - 16, by omega⟩
    rwa [show 16 + (i - 16) = i by omega] at h
  by_cases hb17 : i < 18
  · have h : goodRoot (17 + (i - 17)) = true := root17 ⟨i - 17, by omega⟩
    rwa [show 17 + (i - 17) = i by omega] at h
  by_cases hb18 : i < 19
  · have h : goodRoot (18 + (i - 18)) = true := root18 ⟨i - 18, by omega⟩
    rwa [show 18 + (i - 18) = i by omega] at h
  by_cases hb19 : i < 20
  · have h : goodRoot (19 + (i - 19)) = true := root19 ⟨i - 19, by omega⟩
    rwa [show 19 + (i - 19) = i by omega] at h
  by_cases hb20 : i < 21
  · have h : goodRoot (20 + (i - 20)) = true := root20 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases hb21 : i < 22
  · have h : goodRoot (21 + (i - 21)) = true := root21 ⟨i - 21, by omega⟩
    rwa [show 21 + (i - 21) = i by omega] at h
  by_cases hb22 : i < 23
  · have h : goodRoot (22 + (i - 22)) = true := root22 ⟨i - 22, by omega⟩
    rwa [show 22 + (i - 22) = i by omega] at h
  by_cases hb23 : i < 24
  · have h : goodRoot (23 + (i - 23)) = true := root23 ⟨i - 23, by omega⟩
    rwa [show 23 + (i - 23) = i by omega] at h
  by_cases hb24 : i < 25
  · have h : goodRoot (24 + (i - 24)) = true := root24 ⟨i - 24, by omega⟩
    rwa [show 24 + (i - 24) = i by omega] at h
  by_cases hb25 : i < 26
  · have h : goodRoot (25 + (i - 25)) = true := root25 ⟨i - 25, by omega⟩
    rwa [show 25 + (i - 25) = i by omega] at h
  by_cases hb26 : i < 27
  · have h : goodRoot (26 + (i - 26)) = true := root26 ⟨i - 26, by omega⟩
    rwa [show 26 + (i - 26) = i by omega] at h
  by_cases hb27 : i < 28
  · have h : goodRoot (27 + (i - 27)) = true := root27 ⟨i - 27, by omega⟩
    rwa [show 27 + (i - 27) = i by omega] at h
  by_cases hb28 : i < 52
  · have h : goodRoot (28 + (i - 28)) = true := root28 ⟨i - 28, by omega⟩
    rwa [show 28 + (i - 28) = i by omega] at h
  by_cases hb29 : i < 88
  · have h : goodRoot (52 + (i - 52)) = true := root29 ⟨i - 52, by omega⟩
    rwa [show 52 + (i - 52) = i by omega] at h
  by_cases hb30 : i < 131
  · have h : goodRoot (88 + (i - 88)) = true := root30 ⟨i - 88, by omega⟩
    rwa [show 88 + (i - 88) = i by omega] at h
  by_cases hb31 : i < 176
  · have h : goodRoot (131 + (i - 131)) = true := root31 ⟨i - 131, by omega⟩
    rwa [show 131 + (i - 131) = i by omega] at h
  omega

set_option maxRecDepth 32768 in
lemma emptyOK : valid [] = true := by decide +kernel

end KAO
