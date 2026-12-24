import Mathlib
/- SPDX-License-Identifier: Apache-2.0
Part of the NC05 proof; see Conjectures/TriangleLogSaving/Nc05.lean for provenance. -/
-- Base
namespace NC05Cert
open Finset
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def D := range 171
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def I := range 175
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def P := range 28
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def K := Ico 28 175
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def rows : List (List ℕ) := [[3, 5, 18, 19, 89, 94, 97, 116, 154, 155, 159], [3, 6, 18, 20, 42, 43, 91, 111, 154, 156, 158, 159], [4, 12, 49, 53, 72, 81, 83, 84, 86, 107, 108, 132, 144, 147, 148, 149, 170], [11, 13, 21, 31, 33, 45, 54, 63, 64, 67, 76, 80, 85, 112, 113, 125, 134, 136, 163], [2, 10, 14, 30, 59, 65, 75, 79, 88, 95, 96, 99, 117, 124, 145, 146, 165], [15, 38, 41, 50, 66, 68, 77, 102, 103, 109, 115, 119, 127, 128, 129, 130, 131, 152, 153], [23, 24, 25, 27, 28, 29, 39, 40, 46, 47, 55, 62, 73, 78, 82, 110, 168], [0, 1, 7, 8, 32, 34, 36, 69, 70, 90, 101, 105, 126, 137, 140, 151, 161, 162], [16, 17, 22, 26, 35, 37, 44, 48, 51, 52, 57, 58, 71, 98, 100, 121, 123, 138, 142, 143, 157, 166, 167], [9, 56, 60, 61, 74, 87, 92, 93, 104, 106, 114, 118, 120, 122, 133, 135, 139, 141, 150, 160, 164, 169], [9, 10, 55, 57, 75, 97, 98, 101, 107, 112, 166], [9, 13, 30, 36, 37, 62, 63, 98, 99, 111, 112, 148, 152], [1, 2, 19, 21, 23, 40, 41, 49, 58, 79, 89, 90, 93, 103, 106, 109, 117, 128, 130, 135, 143, 144, 149, 150, 155, 167], [16, 29, 31, 34, 35, 38, 47, 60, 73, 80, 81, 88, 94, 95, 123, 124, 132, 137, 161, 162, 163, 169], [0, 5, 25, 26, 45, 46, 48, 52, 59, 61, 66, 82, 83, 86, 87, 115, 116, 118, 121, 131, 170], [6, 15, 17, 39, 42, 44, 51, 53, 64, 70, 84, 113, 122, 133, 138, 146, 147], [7, 11, 12, 14, 20, 28, 33, 67, 69, 71, 74, 96, 100, 119, 127, 134, 139, 140, 157, 164, 165], [22, 24, 32, 43, 65, 68, 72, 76, 77, 85, 102, 104, 108, 110, 141, 156, 158, 160], [4, 8, 27, 50, 54, 56, 78, 91, 92, 105, 114, 120, 125, 126, 129, 136, 142, 145, 151, 153, 168], [29, 40, 50, 51, 59, 60, 69, 83, 85, 91, 93, 107, 110, 125, 135], [10, 55, 58, 74, 75, 97, 100, 130, 131, 134, 138, 143, 145, 147, 149, 158, 161, 164, 170], [4, 7, 34, 42, 45, 47, 57, 78, 79, 116, 117, 118, 119, 120, 166], [12, 17, 18, 21, 54, 56, 70, 71, 73, 76, 82, 92, 95, 101, 115, 129, 137, 140, 141, 157, 165], [26, 27, 30, 33, 36, 48, 67, 81, 94, 96, 99, 102, 106, 111, 113, 121, 132, 168], [3, 22, 23, 28, 31, 39, 41, 46, 61, 65, 66, 72, 80, 86, 103, 104, 105, 108, 126, 128, 151, 152, 163, 169], [1, 8, 13, 14, 19, 20, 25, 37, 38, 43, 44, 49, 63, 68, 77, 89, 122, 127, 133, 136], [5, 6, 11, 24, 52, 53, 84, 87, 88, 109, 114, 124, 148, 150, 153, 155, 156, 159, 160, 162, 167], [0, 2, 15, 16, 32, 35, 62, 64, 90, 123, 139, 142, 144, 146, 154], [3, 5], [18, 19], [89, 116, 159], [154, 155], [3, 6], [18, 20], [42, 43], [154, 156], [158, 159], [12, 84, 132, 170], [49, 53, 72, 83], [81, 86, 144, 147], [107, 108], [148, 149], [11, 13], [21, 33], [31, 63, 76, 113, 125], [54, 64, 67, 112, 163], [80, 85, 134, 136], [2, 10, 88, 99, 165], [14, 30, 95, 117], [75, 79, 96, 124], [145, 146], [38, 41], [50, 68, 115, 130], [66, 77, 109, 119], [102, 103], [152, 153], [127, 128, 129, 131], [23, 47, 82, 110, 168], [24, 46, 73, 78], [25, 27], [28, 29], [39, 40], [0, 1], [7, 90, 126, 137], [8, 140, 162], [32, 34], [69, 70], [101, 105], [151, 161], [16, 26, 57, 71, 138, 167], [17, 35, 37, 48, 100, 166], [44, 58, 98, 121, 123, 157], [51, 52], [142, 143], [56, 60, 104, 118, 150, 164], [61, 93, 120, 122, 160], [74, 87, 92, 133, 135, 169], [106, 114], [139, 141], [9, 10], [55, 57], [75, 112, 166], [97, 98], [9, 30], [13, 98, 99], [36, 37], [62, 63], [111, 112], [1, 23, 117, 130, 135, 155], [2, 19, 93, 103, 149, 167], [40, 49, 79, 90, 128, 143], [41, 58, 89, 144, 150], [106, 109], [16, 29, 34, 80, 88], [31, 60, 73, 81, 123, 162], [35, 47, 124, 132, 137, 169], [94, 95], [161, 163], [5, 48, 83, 118, 131], [25, 26], [45, 46], [52, 66, 82, 116, 170], [59, 61], [86, 87, 115, 121], [6, 64, 133, 147], [15, 17], [42, 44], [51, 84], [53, 70, 113, 122, 138, 146], [7, 20, 67, 74], [11, 14], [12, 100, 127], [33, 164, 165], [69, 71], [96, 119, 134, 157], [139, 140], [22, 24], [43, 85, 108, 141], [65, 68], [72, 76, 77, 110, 156], [102, 104], [158, 160], [4, 8], [27, 50, 54, 120, 126], [56, 105, 136, 153, 168], [78, 114, 125, 129, 151], [91, 92], [29, 83, 125, 135], [40, 50, 85], [59, 60], [91, 93], [107, 110], [10, 134, 143], [55, 58], [74, 131, 149], [75, 130, 138, 164, 170], [97, 100], [145, 147], [4, 7], [34, 78, 117, 118, 119, 166], [45, 47], [57, 79, 116, 120], [12, 21], [17, 54, 95, 140], [56, 71, 76, 115, 137], [70, 73, 141, 157], [82, 129, 165], [92, 101], [26, 36], [27, 30, 33, 121, 132], [48, 67, 81, 99, 168], [94, 96], [111, 113], [22, 23], [28, 31], [39, 41], [46, 72, 103, 169], [61, 105, 108, 128, 163], [65, 66], [80, 86, 104, 126], [151, 152], [1, 38], [8, 43, 63, 89, 127, 133], [13, 20, 44, 49, 68], [14, 19, 37, 77, 122, 136], [5, 84, 114, 156, 162, 167], [6, 52, 124, 153, 155, 160], [24, 53, 87, 88, 109, 159], [148, 150], [0, 2], [15, 16], [32, 35], [62, 64], [90, 123, 146], [142, 144]]
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def owners : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27]
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def r (i : ℕ) : Finset ℕ := (rows.getD i []).toFinset
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def owner (i : ℕ) := owners.getD i 0
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def gap (p : ℕ) := r p \ ((K.filter fun i => owner i = p).biUnion r)
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def enc (U : Finset ℕ) :=
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
instance (U : Finset ℕ) : Decidable (enc U) := by unfold enc; infer_instance
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def mask : List ℕ → ℕ
 | [] => 0
 | a::l => (2 ^ a) ||| mask l
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def rb (i : ℕ) := mask (rows.getD i [])
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma mark (l : List ℕ) (x : ℕ) : (mask l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons y l ih => simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]; tauto
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma bit (i x : ℕ) : (rb i).testBit x = true ↔ x ∈ r i := by simp [rb,mark,r]
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def traceCol (x : ℕ) := I.filter fun i => x ∈ r i
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def colsTable : List (List ℕ) := [[7, 14, 27, 62, 169], [7, 12, 25, 62, 88, 161], [4, 12, 27, 47, 89, 169], [0, 1, 24, 28, 32], [2, 18, 21, 122, 138], [0, 14, 26, 28, 98, 165], [1, 15, 26, 32, 104, 166], [7, 16, 21, 63, 109, 138], [7, 18, 25, 64, 122, 162], [9, 10, 11, 79, 83], [4, 10, 20, 47, 79, 132], [3, 16, 26, 42, 110], [2, 16, 22, 37, 111, 142], [3, 11, 25, 42, 84, 163], [4, 16, 25, 48, 110, 164], [5, 15, 27, 105, 170], [8, 13, 27, 69, 93, 170], [8, 15, 22, 70, 105, 143], [0, 1, 22, 29, 33], [0, 12, 25, 29, 89, 164], [1, 16, 25, 33, 109, 163], [3, 12, 22, 43, 142], [8, 17, 24, 116, 153], [6, 12, 24, 57, 88, 153], [6, 17, 26, 58, 116, 167], [6, 14, 25, 59, 99], [8, 14, 23, 69, 99, 148], [6, 18, 23, 59, 123, 149], [6, 16, 24, 60, 154], [6, 13, 19, 60, 93, 127], [4, 11, 23, 48, 83, 149], [3, 13, 24, 44, 94, 154], [7, 17, 27, 65, 171], [3, 16, 23, 43, 112, 149], [7, 13, 21, 65, 93, 139], [8, 13, 27, 70, 95, 171], [7, 11, 23, 85, 148], [8, 11, 25, 70, 85, 164], [5, 13, 25, 51, 161], [6, 15, 24, 61, 155], [6, 12, 19, 61, 90, 128], [5, 12, 24, 51, 91, 155], [1, 15, 21, 34, 106], [1, 17, 25, 34, 117, 162], [8, 15, 25, 71, 106, 163], [3, 14, 21, 100, 140], [6, 14, 24, 58, 100, 156], [6, 13, 21, 57, 95, 140], [8, 14, 23, 70, 98, 150], [2, 12, 25, 38, 90, 163], [5, 18, 19, 52, 123, 128], [8, 15, 19, 72, 107], [8, 14, 26, 72, 101, 166], [2, 15, 26, 38, 108, 167], [3, 18, 22, 45, 123, 143], [6, 10, 20, 80, 133], [9, 18, 22, 74, 124, 144], [8, 10, 21, 69, 80, 141], [8, 12, 20, 71, 91, 133], [4, 14, 19, 102, 129], [9, 13, 19, 74, 94, 129], [9, 14, 24, 75, 102, 157], [6, 11, 27, 86, 172], [3, 11, 25, 44, 86, 162], [3, 15, 27, 45, 104, 172], [4, 17, 24, 118, 158], [5, 14, 24, 53, 101, 158], [3, 16, 23, 45, 109, 150], [5, 17, 25, 52, 118, 163], [7, 16, 19, 66, 113], [7, 15, 22, 66, 108, 145], [8, 16, 22, 69, 113, 144], [2, 17, 24, 38, 119, 156], [6, 13, 22, 58, 94, 145], [9, 16, 20, 76, 109, 134], [4, 10, 20, 49, 81, 135], [3, 17, 22, 44, 119, 144], [5, 17, 25, 53, 119, 164], [6, 18, 21, 58, 125, 139], [4, 12, 21, 49, 90, 141], [3, 13, 24, 46, 93, 159], [2, 13, 23, 39, 94, 150], [6, 14, 22, 57, 101, 146], [2, 14, 19, 38, 98, 127], [2, 15, 26, 37, 107, 165], [3, 17, 19, 46, 117, 128], [2, 14, 24, 39, 103, 159], [9, 14, 26, 76, 103, 167], [4, 13, 26, 47, 93, 167], [0, 12, 25, 30, 91, 162], [7, 12, 27, 63, 90, 173], [1, 18, 19, 126, 130], [9, 18, 22, 76, 126, 147], [9, 12, 19, 75, 89, 130], [0, 13, 23, 96, 151], [4, 13, 22, 48, 96, 143], [4, 16, 23, 49, 114, 151], [0, 10, 20, 82, 136], [8, 10, 11, 71, 82, 84], [4, 11, 23, 47, 84, 150], [8, 16, 20, 70, 111, 136], [7, 10, 22, 67, 147], [5, 17, 23, 54, 120], [5, 12, 24, 54, 89, 156], [9, 17, 24, 74, 120, 159], [7, 18, 24, 67, 124, 157], [9, 12, 23, 77, 92], [2, 10, 19, 40, 131], [2, 17, 24, 40, 117, 157], [5, 12, 26, 53, 92, 167], [6, 17, 19, 57, 119, 131], [1, 11, 23, 87, 152], [3, 10, 11, 45, 81, 87], [3, 15, 23, 44, 108, 152], [9, 18, 26, 77, 125, 165], [5, 14, 22, 52, 103, 144], [0, 14, 21, 30, 101, 141], [4, 12, 21, 48, 88, 139], [9, 14, 21, 74, 98, 139], [5, 16, 21, 53, 114, 139], [9, 18, 21, 75, 123, 141], [8, 14, 23, 71, 103, 149], [9, 15, 25, 75, 108, 164], [8, 13, 27, 71, 94, 173], [4, 13, 26, 49, 95, 166], [3, 18, 19, 44, 125, 127], [7, 18, 24, 63, 123, 159], [5, 16, 25, 56, 111, 162], [5, 12, 24, 56, 90, 157], [5, 18, 22, 56, 125, 146], [5, 12, 20, 52, 88, 135], [5, 14, 20, 56, 98, 134], [2, 13, 23, 37, 95, 149], [9, 15, 25, 76, 104, 162], [3, 16, 20, 46, 114, 132], [9, 12, 19, 76, 88, 127], [3, 18, 25, 46, 124, 164], [7, 13, 22, 63, 95, 144], [8, 15, 20, 69, 108, 135], [9, 16, 27, 78, 115], [7, 16, 22, 64, 115, 143], [9, 17, 22, 78, 117, 145], [8, 18, 27, 73, 174], [8, 12, 20, 73, 90, 132], [2, 12, 27, 39, 91, 174], [4, 18, 20, 50, 137], [4, 15, 27, 50, 108, 173], [2, 15, 20, 39, 104, 137], [2, 11, 26, 41, 168], [2, 12, 20, 41, 89, 134], [9, 12, 26, 74, 91, 168], [7, 18, 24, 68, 125, 160], [5, 11, 24, 55, 160], [5, 18, 26, 55, 124, 166], [0, 1, 27, 31, 35], [0, 12, 26, 31, 88, 166], [1, 17, 26, 35, 119, 165], [8, 16, 22, 71, 114, 145], [1, 17, 20, 36, 121], [0, 1, 26, 30, 36, 167], [9, 17, 26, 75, 121, 166], [7, 13, 20, 68, 97], [7, 13, 26, 64, 94, 165], [3, 13, 24, 45, 97, 157], [9, 16, 20, 74, 112, 135], [4, 16, 22, 47, 112, 146], [8, 10, 21, 70, 81, 139], [8, 12, 26, 69, 89, 165], [6, 18, 23, 57, 124, 150], [9, 13, 24, 76, 95, 156], [2, 14, 20, 37, 101, 135]]
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def cols (x : ℕ) := colsTable.getD x []
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def points (x : ℕ) := (cols x).toFinset
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma tags : (I.image rb).card = I.card := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma distinct : Set.InjOn r (I : Set ℕ) := by
  intro i hi j hj he
  apply injOn_of_card_image_eq tags hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [bit,bit,he]
end NC05Cert

-- Structure
namespace NC05Cert
open Finset
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma inside : ∀ i ∈ I, r i ⊆ D := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma three : ∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3 := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma sizes : ∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2 := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma doubles : (P.filter fun p => (gap p).card = 2).card = 11 := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma children : ∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7 := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma siblings : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j) := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma leak : ∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2 := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma encoded : ∀ i ∈ I, enc (r i) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma separate_gaps : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q) := by
  decide +kernel
-- Adapted from cyrofan Jr11/Clique.lean, Apache-2.0
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
def joined (a b : ℕ) : Prop := a ≠ b ∧ rb a &&& rb b ≠ 0
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
instance (a b : ℕ) : Decidable (joined a b) := by unfold joined; infer_instance
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma noFour : ∀ a b : Fin 28, joined a b →
    ∀ c : Fin 28, joined a c → joined b c →
    ∀ d : Fin 28, joined a d → joined b d → ¬ joined c d := by decide +kernel
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 2048 in
lemma four : ∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j) := by
  intro W h
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  by_contra! hn
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp (show 3 < W.card by omega)
  have same {i j : ℕ} (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j) : joined i j := by
    refine ⟨ne, fun e => ?_⟩
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (hn i hi j hj ne)
    have ht : (rb i &&& rb j).testBit x = true := by
      rw [Nat.testBit_and,Bool.and_eq_true,bit,bit]
      exact ⟨hx,hy⟩
    simp [e] at ht
  exact noFour ⟨a,mem_range.mp (sub ha)⟩ ⟨b,mem_range.mp (sub hb)⟩ (same ha hb ab)
    ⟨c,mem_range.mp (sub hc)⟩ (same ha hc ac) (same hb hc bc)
    ⟨d,mem_range.mp (sub hd)⟩ (same ha hd ad) (same hb hd bd) (same hc hd cd)
end NC05Cert

-- Screen
namespace NC05Cert
open Finset
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def sep (U : Finset ℕ) (x y : ℕ) := x ∈ U ↔ y ∉ U
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
instance (U : Finset ℕ) (x y : ℕ) : Decidable (sep U x y) := by unfold sep; infer_instance
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def chunk (i a : ℕ) :=
  (rb i ^^^ (if (rb i).testBit a then 2^171-1 else 0)) &&& (2^171-1)
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def stripe (i a : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => chunk i a ||| (stripe i (a+1) n <<< 171)
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def grid (i : ℕ) := stripe i 0 171
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def full : ℕ := 2^29241-1
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def scan : List ℕ → ℕ × ℕ
 | [] => (full, full)
 | i::l => let s := scan l
           (s.1 &&& grid i, s.1 ||| (s.2 &&& grid i))
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def picks (x y : ℕ) :=
  ((cols x ++ cols y).filter fun i => (rb i).testBit x != (rb i).testBit y).dedup
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def target (x y : ℕ) := 2^(171*x+y) ||| 2^(171*y+x)
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def ok (x y : ℕ) := (scan (picks x y)).2 == target x y
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
def rowOK (x : ℕ) := (List.range 171).all fun y => decide (y ≤ x) || ok x y
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
lemma stripe_bit {w : ℕ} (hw : w < 171) (i a z n : ℕ) (hz : z < n) :
    (stripe i a n).testBit (171*z+w) = true ↔ sep (r i) (a+z) w := by
  induction n generalizing a z with
  | zero => omega
  | succ n ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true]
    cases z with
    | zero =>
      simp only [Nat.mul_zero,zero_add,add_zero,show ¬ w ≥ 171 by omega,decide_false,
        Bool.false_and,Bool.false_eq_true,or_false]
      unfold chunk sep
      rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
      simp only [← bit]
      cases (rb i).testBit a <;> cases (rb i).testBit w <;> simp [hw] <;> exact (Nat.testBit_two_pow_sub_one 171 w).trans (decide_eq_true hw)
    | succ z =>
      have h : 171*(z+1)+w ≥ 171 := by omega
      rw [show 171*(z+1)+w-171 = 171*z+w by omega,show a+z.succ = a+1+z by omega]
      simp only [chunk,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        show ¬ 171*(z+1)+w < 171 by omega,decide_false,Bool.and_false,
        Bool.false_eq_true,false_or,h,decide_true,Bool.true_and]
      exact ih (a+1) z (by omega)
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
lemma grid_bit {z w : ℕ} (hz : z < 171) (hw : w < 171) (i : ℕ) :
    (grid i).testBit (171*z+w) = true ↔ sep (r i) z w := by
  simpa only [grid,zero_add] using stripe_bit hw i 0 z 171 hz
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
lemma sample : ∀ i : Fin 10, rowOK i = true := by decide +kernel
end NC05Cert

-- Bridge
namespace NC05Cert
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma full_bit {z w : ℕ} (hz : z < 171) (hw : w < 171) : full.testBit (171*z+w) = true := by
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma scanAll {z w : ℕ} (hz : z < 171) (hw : w < 171) (L : List ℕ)
    (h : ∀ i ∈ L, sep (r i) z w) : (scan L).1.testBit (171*z+w) = true := by
  induction L with
  | nil => exact full_bit hz hw
  | cons a L ih =>
    simp only [scan,Nat.testBit_and,Bool.and_eq_true,grid_bit hz hw]
    exact ⟨ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),h a List.mem_cons_self⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma scanFew {z w : ℕ} (hz : z < 171) (hw : w < 171) (L : List ℕ) (nd : L.Nodup)
    (h : ∀ i ∈ L, ∀ j ∈ L, ¬ sep (r i) z w → ¬ sep (r j) z w → i = j) :
    (scan L).2.testBit (171*z+w) = true := by
  induction L with
  | nil => exact full_bit hz hw
  | cons a L ih =>
    obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
    simp only [scan,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,grid_bit hz hw]
    by_cases ha : sep (r a) z w
    · exact Or.inr ⟨ih nd' (fun i hi j hj => h i (by simp [hi]) j (by simp [hj])),ha⟩
    · left
      apply scanAll hz hw
      intro i hi
      by_contra hn
      exact na ((h i (by simp [hi]) a (by simp) hn ha) ▸ hi)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma pick_mem {x y i : ℕ} (hx : x < 171) (hy : y < 171)
    (hc : ∀ x ∈ D, traceCol x = points x) (hi : i ∈ picks x y) :
    i ∈ I ∧ sep (r i) x y := by
  rw [picks,List.mem_dedup,List.mem_filter,List.mem_append] at hi
  constructor
  · rcases hi.1 with h|h
    · have h' : i ∈ points x := List.mem_toFinset.mpr h
      rw [← hc x (mem_range.mpr hx)] at h'
      exact (mem_filter.mp h').1
    · have h' : i ∈ points y := List.mem_toFinset.mpr h
      rw [← hc y (mem_range.mpr hy)] at h'
      exact (mem_filter.mp h').1
  · unfold sep
    simp only [← bit]
    have ne := hi.2
    cases h : (rb i).testBit x <;> cases k : (rb i).testBit y <;> simp [h,k] at ne ⊢

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def cond (x y z w : ℕ) (U : Finset ℕ) := sep U x y ∧ ¬ sep U z w
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
instance (x y z w : ℕ) (U : Finset ℕ) : Decidable (cond x y z w U) := by unfold cond; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def H := I.image r
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma ordered {x y z w : ℕ} (hx : x < 171) (hy : y < 171) (hz : z < 171) (hw : w < 171)
    (hxy : x < y) (ne : ¬ (x = z ∧ y = w) ∧ ¬ (y = z ∧ x = w))
    (hc : ∀ x ∈ D, traceCol x = points x) (hr : rowOK x = true) :
    2 ≤ (H.filter (cond x y z w)).card := by
  by_contra! small
  have uniq : ∀ i ∈ picks x y, ∀ j ∈ picks x y, ¬ sep (r i) z w → ¬ sep (r j) z w → i = j := by
    intro i hi j hj ni nj
    obtain ⟨ii,si⟩ := pick_mem hx hy hc hi
    obtain ⟨ij,sj⟩ := pick_mem hx hy hc hj
    apply distinct ii ij
    exact card_le_one.mp (show (H.filter (cond x y z w)).card ≤ 1 by omega)
      (r i) (mem_filter.mpr ⟨mem_image_of_mem r ii,si,ni⟩)
      (r j) (mem_filter.mpr ⟨mem_image_of_mem r ij,sj,nj⟩)
  have h := scanFew hz hw (picks x y) (List.nodup_dedup _) uniq
  have test := List.all_eq_true.mp hr y (List.mem_range.mpr hy)
  have eq : (scan (picks x y)).2 = target x y := by
    simpa only [ok, Bool.or_eq_true,decide_eq_true_eq,not_le.mpr hxy,false_or,beq_iff_eq] using test
  rw [eq,target,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow,
      decide_eq_true_eq,decide_eq_true_eq] at h
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma cut (hc : ∀ x ∈ D, traceCol x = points x) (hr : ∀ x < 171, rowOK x = true)
    {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (hxy : x ≠ y) (ne : ¬ (x = z ∧ y = w) ∧ ¬ (y = z ∧ x = w)) :
    2 ≤ (H.filter (cond x y z w)).card := by
  simp only [D,mem_range] at hx hy hz hw
  rcases lt_or_gt_of_ne hxy with h|h
  · exact ordered hx hy hz hw h ne hc (hr x hx)
  · have e : cond x y z w = cond y x z w := by
      funext U
      unfold cond sep
      apply propext
      clear hx hy hz hw hxy ne hc hr h
      tauto
    have e' : H.filter (cond x y z w) = H.filter (cond y x z w) := by
      ext U
      simp only [mem_filter,e]
    rw [e']
    exact ordered hy hx hz hw h ne.symm hc (hr y hy)
end NC05Cert

-- Certificate
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from cyrofan Jr11/Inverse.lean 1cfbcb3fba, via Je02 and Je01 by carl-joseph-lee.
namespace NC05Cert
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma col_check : ∀ x : Fin 171, traceCol x = points x := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma point_eq {x : ℕ} (hx : x ∈ D) : traceCol x = points x :=
  col_check ⟨_,mem_range.mp hx⟩
end NC05Cert
