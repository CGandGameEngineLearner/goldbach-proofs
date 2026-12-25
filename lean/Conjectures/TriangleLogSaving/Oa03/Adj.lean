import Conjectures.TriangleLogSaving.Oa03.Graph

open Finset WOa01
namespace WOa03

def alt (i : ℕ) : List (Finset ℕ) :=
  if i = 94 then S1TQL.map List.toFinset else if i = 95 then S1TQL.map (fun u => H1 \ u.toFinset) else
  if i = 138 then S2TQL.map List.toFinset else if i = 140 then S2TQL.map (fun u => H2 \ u.toFinset) else
  if i = 175 then S3TQL.map List.toFinset else if i = 176 then S3TQL.map (fun u => H3 \ u.toFinset) else [r0 i]

def mates (i j : ℕ) : Bool := (i == 94 && j == 95) || (i == 138 && j == 140) || (i == 175 && j == 176)

def rowCheck (i : ℕ) : Bool := (List.range 179).all fun j =>
  j ≤ i || mates i j || (nb i).contains j || (alt i).all fun u =>
    (alt j).all fun v => decide (Disjoint u v) || decide (u ⊆ v) || decide (v ⊆ u)

def noFour (i : ℕ) : Bool := (nb i).all fun j => (common i j).all fun k =>
  (common i j).all fun l => !(nb k).contains l

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma small : ∀ i ∈ I, ∀ u ∈ alt i, u ⊆ D ∧ u.card ≤ 26 := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma noFourCert : (List.range 179).all noFour = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert0 : ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert1 : ([8, 9, 10, 11, 12, 13, 14, 15] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert2 : ([16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert3 : ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert4 : ([32, 33, 34, 35, 36, 37, 38, 39] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert5 : ([40, 41, 42, 43, 44, 45, 46, 47] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert6 : ([48, 49, 50, 51, 52, 53, 54, 55] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert7 : ([56, 57, 58, 59, 60, 61, 62, 63] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert8 : ([64, 65, 66, 67, 68, 69, 70, 71] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert9 : ([72, 73, 74, 75, 76, 77, 78, 79] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert10 : ([80, 81, 82, 83, 84, 85, 86, 87] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert11 : ([88, 89, 90, 91, 92, 93, 94, 95] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert12 : ([96, 97, 98, 99, 100, 101, 102, 103] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert13 : ([104, 105, 106, 107, 108, 109, 110, 111] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert14 : ([112, 113, 114, 115, 116, 117, 118, 119] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert15 : ([120, 121, 122, 123, 124, 125, 126, 127] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert16 : ([128, 129, 130, 131, 132, 133, 134, 135] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert17 : ([136, 137, 138, 139, 140, 141, 142, 143] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert18 : ([144, 145, 146, 147, 148, 149, 150, 151] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert19 : ([152, 153, 154, 155, 156, 157, 158, 159] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert20 : ([160, 161, 162, 163, 164, 165, 166, 167] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert21 : ([168, 169, 170, 171, 172, 173, 174, 175] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert22 : ([176, 177, 178] : List ℕ).all rowCheck = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowCert : (List.range 179).all rowCheck = true := by
  have h : List.range 179 = [0, 1, 2, 3, 4, 5, 6, 7] ++ [8, 9, 10, 11, 12, 13, 14, 15] ++ [16, 17, 18, 19, 20, 21, 22, 23] ++ [24, 25, 26, 27, 28, 29, 30, 31] ++ [32, 33, 34, 35, 36, 37, 38, 39] ++ [40, 41, 42, 43, 44, 45, 46, 47] ++ [48, 49, 50, 51, 52, 53, 54, 55] ++ [56, 57, 58, 59, 60, 61, 62, 63] ++ [64, 65, 66, 67, 68, 69, 70, 71] ++ [72, 73, 74, 75, 76, 77, 78, 79] ++ [80, 81, 82, 83, 84, 85, 86, 87] ++ [88, 89, 90, 91, 92, 93, 94, 95] ++ [96, 97, 98, 99, 100, 101, 102, 103] ++ [104, 105, 106, 107, 108, 109, 110, 111] ++ [112, 113, 114, 115, 116, 117, 118, 119] ++ [120, 121, 122, 123, 124, 125, 126, 127] ++ [128, 129, 130, 131, 132, 133, 134, 135] ++ [136, 137, 138, 139, 140, 141, 142, 143] ++ [144, 145, 146, 147, 148, 149, 150, 151] ++ [152, 153, 154, 155, 156, 157, 158, 159] ++ [160, 161, 162, 163, 164, 165, 166, 167] ++ [168, 169, 170, 171, 172, 173, 174, 175] ++ [176, 177, 178] := by decide +kernel
  rw [h]; simp only [List.all_append,rowCert0,rowCert1,rowCert2,rowCert3,rowCert4,rowCert5,rowCert6,rowCert7,rowCert8,rowCert9,rowCert10,rowCert11,rowCert12,rowCert13,rowCert14,rowCert15,rowCert16,rowCert17,rowCert18,rowCert19,rowCert20,rowCert21,rowCert22,Bool.and_self]

end WOa03
