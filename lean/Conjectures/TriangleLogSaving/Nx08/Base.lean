import Mathlib
/- SPDX-License-Identifier: Apache-2.0
Adapted from NC05 for NX08. See Conjectures/TriangleLogSaving/Nx08.lean for provenance. -/
-- Base
namespace NX08Cert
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
def rows : List (List ℕ) := [[3, 16, 29, 46, 58, 67, 70, 120, 159, 160, 163], [3, 16, 27, 31, 41, 47, 64, 78, 159, 161, 162, 163], [4, 35, 42, 53, 59, 75, 76, 82, 84, 85, 86, 105, 112, 116, 125, 129, 132, 138, 150], [10, 15, 19, 45, 56, 62, 79, 80, 91, 99, 100, 107, 108, 111, 135, 144, 146, 147, 148, 154], [9, 11, 55, 63, 68, 69, 81, 95, 101, 123, 126, 130, 131, 133, 153], [13, 36, 40, 52, 54, 89, 90, 102, 103, 104, 114, 115, 118, 121, 124, 136, 149, 152, 169], [1, 2, 6, 7, 17, 22, 23, 26, 33, 38, 77, 92, 98, 109, 151, 167, 170], [0, 14, 18, 24, 30, 34, 37, 39, 50, 51, 73, 74, 88, 113, 137, 155, 157, 165, 166], [5, 12, 20, 25, 32, 43, 44, 48, 49, 71, 72, 87, 93, 94, 106, 127, 128, 134, 140, 143, 145, 168], [8, 21, 28, 57, 60, 61, 65, 66, 83, 96, 97, 110, 117, 119, 122, 139, 141, 142, 156, 158, 164], [8, 9, 70, 71, 73, 75, 79, 92, 93, 126, 140], [5, 8, 11, 34, 71, 78, 79, 85, 89, 91, 98, 99, 153], [1, 17, 18, 19, 44, 46, 58, 63, 72, 81, 84, 96, 113, 115, 117, 118, 128, 129, 142, 152, 160], [7, 14, 15, 21, 22, 24, 25, 36, 66, 67, 68, 82, 83, 86, 87, 106, 108, 123, 137, 146, 147, 150, 155, 165, 167], [0, 2, 23, 29, 32, 45, 49, 54, 59, 60, 95, 97, 102, 109, 112, 119, 120, 124, 138, 141, 143, 145], [13, 28, 31, 38, 41, 43, 48, 51, 55, 61, 80, 94, 100, 122, 125, 131, 132, 133, 134], [10, 12, 26, 35, 39, 40, 42, 47, 50, 52, 57, 62, 69, 104, 105, 107, 135, 156, 157, 161, 168], [6, 20, 27, 30, 53, 56, 76, 77, 101, 103, 111, 114, 116, 121, 136, 158, 162, 164], [4, 33, 37, 64, 65, 74, 88, 90, 110, 127, 130, 139, 144, 148, 149, 151, 154, 166, 169, 170], [6, 22, 48, 50, 56, 64, 66, 75, 77, 95, 96, 112, 138, 142, 154], [9, 57, 62, 70, 72, 84, 92, 94, 105, 118, 119, 126, 128, 130, 132, 145, 162, 165], [1, 4, 14, 17, 24, 39, 40, 41, 45, 60, 63, 81, 93, 104, 120, 139, 140, 151], [2, 12, 16, 19, 35, 43, 51, 52, 54, 59, 61, 65, 68, 73, 86, 108, 109, 110, 111, 123, 144, 157, 158, 168, 169], [11, 32, 33, 34, 67, 69, 78, 80, 82, 107, 114, 117, 134, 135, 143, 150, 170], [3, 7, 18, 20, 21, 26, 38, 53, 74, 76, 83, 88, 89, 97, 101, 102, 115, 116, 124, 146, 152, 166, 167], [5, 23, 27, 28, 36, 37, 42, 46, 47, 58, 91, 99, 103, 122, 133, 136, 148, 149, 160, 161], [10, 29, 31, 49, 55, 85, 87, 90, 106, 121, 131, 137, 141, 155, 163, 164], [0, 13, 15, 25, 30, 44, 98, 100, 113, 125, 127, 129, 147, 153, 156, 159], [0, 14], [0, 15], [3, 29], [3, 31], [4, 37], [4, 39], [8, 9], [8, 11], [10, 19], [10, 35], [13, 43], [13, 44], [16, 46], [16, 47], [12, 19], [6, 20], [7, 20], [23, 33], [23, 32], [22, 26], [21, 26], [24, 30], [25, 30], [5, 34], [32, 34], [36, 40], [36, 42], [17, 38], [18, 38], [27, 41], [28, 41], [2, 45], [1, 45], [48, 49], [48, 55], [92, 93], [92, 94], [95, 97], [95, 96], [98, 99], [98, 100], [101, 103], [101, 102], [50, 51], [50, 52], [64, 65], [64, 66], [67, 68], [67, 69], [70, 71], [70, 72], [73, 74], [65, 73], [114, 115], [114, 116], [117, 119], [117, 118], [75, 76], [75, 77], [78, 79], [78, 80], [156, 158], [156, 157], [127, 128], [127, 129], [130, 131], [130, 132], [85, 86], [85, 87], [89, 90], [88, 89], [159, 160], [159, 161], [162, 163], [162, 164], [165, 166], [165, 167], [58, 120, 163], [35, 82, 132, 138], [42, 59, 84, 116, 125], [53, 105, 112, 129, 150], [15, 80, 91, 144], [99, 108, 135, 154], [79, 100, 107, 111, 146], [56, 62, 147, 148], [9, 55, 69, 81, 123, 153], [11, 63, 68, 126, 133], [52, 102, 118, 121, 149], [54, 103, 152], [104, 124, 136, 169], [1, 7, 77, 109, 170], [2, 6, 151, 167], [18, 37, 155, 157], [39, 88, 113, 137], [5, 25, 43, 72, 93, 143], [44, 71, 106, 134, 145, 168], [12, 32, 87, 94, 140], [21, 28, 65, 96, 141], [57, 61, 66, 97, 139], [60, 83, 110, 122, 142, 164], [79, 126, 140], [71, 91, 153], [1, 46, 96, 113, 115, 128], [17, 72, 129, 152], [18, 44, 58, 63], [81, 84, 142, 160], [7, 66, 86, 147, 155], [14, 82, 83, 106, 108], [15, 21, 24, 87, 123, 150], [22, 25, 137, 146], [29, 54, 60, 138, 145], [49, 59, 102, 119], [109, 112, 120, 124, 141, 143], [31, 61, 100, 132, 133, 134], [51, 80, 94, 122, 125, 131], [12, 42, 57, 104, 135], [39, 62, 69, 161, 168], [40, 47, 105, 107], [27, 53, 77, 111, 121], [56, 76, 136, 158], [33, 74, 90, 139, 144], [88, 110, 149, 151, 154], [148, 166, 169, 170], [6, 138, 154], [22, 56, 112, 142], [9, 62, 84], [57, 118, 145], [105, 119, 126, 128], [14, 17, 139, 140], [24, 60, 63, 93, 104], [40, 81, 120, 151], [2, 51, 86, 168, 169], [35, 54, 68, 144, 158], [43, 59, 110, 111, 123, 157], [52, 61, 108, 109], [134, 135, 150, 170], [11, 33, 82, 107, 143], [76, 97, 146, 152, 166], [53, 115, 167], [74, 83, 116, 124], [5, 46, 103, 122, 148, 161], [27, 91, 133, 149, 160], [28, 37, 47, 58, 99, 136], [29, 55, 121, 155], [31, 49, 90, 137, 164], [106, 131, 141, 163], [113, 125, 147, 153]]
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
def owners : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 7, 27, 0, 1, 18, 21, 10, 11, 3, 16, 15, 27, 0, 1, 22, 17, 24, 6, 14, 6, 24, 7, 27, 11, 23, 5, 25, 6, 24, 1, 15, 14, 21, 8, 15, 10, 20, 14, 19, 11, 27, 17, 24, 7, 16, 18, 19, 13, 23, 10, 20, 7, 22, 5, 17, 9, 12, 2, 19, 11, 23, 9, 16, 8, 27, 4, 20, 2, 26, 5, 24, 0, 1, 1, 17, 7, 13, 0, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 9, 10, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16, 17, 17, 18, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27]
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
def colsTable : List (List ℕ) := [[7, 14, 27, 28, 29], [6, 12, 21, 60, 118, 130], [6, 14, 22, 59, 119, 159], [0, 1, 24, 30, 31], [2, 18, 21, 32, 33], [8, 11, 25, 51, 122, 168], [6, 17, 19, 43, 119, 151], [6, 13, 24, 44, 118, 134], [9, 10, 11, 34, 35], [4, 10, 20, 34, 113, 153], [3, 16, 26, 36, 37], [4, 11, 23, 35, 114, 164], [8, 16, 22, 42, 124, 143], [5, 15, 27, 38, 39], [7, 13, 21, 28, 135, 156], [3, 13, 27, 29, 109, 136], [0, 1, 22, 40, 41], [6, 12, 21, 55, 131, 156], [7, 12, 24, 56, 120, 132], [3, 12, 22, 36, 42], [8, 17, 24, 43, 44], [9, 13, 24, 48, 125, 136], [6, 13, 19, 47, 137, 152], [6, 14, 25, 45, 46], [7, 13, 21, 49, 136, 157], [8, 13, 27, 50, 122, 137], [6, 16, 24, 47, 48], [1, 17, 25, 57, 146, 169], [9, 15, 25, 58, 125, 170], [0, 14, 26, 30, 138, 171], [7, 17, 27, 49, 50], [1, 15, 26, 31, 141, 172], [8, 14, 23, 46, 52, 124], [6, 18, 23, 45, 148, 164], [7, 11, 23, 51, 52], [2, 16, 22, 37, 106, 160], [5, 13, 25, 53, 54], [7, 18, 25, 32, 120, 170], [6, 15, 24, 55, 56], [7, 16, 21, 33, 121, 144], [5, 16, 21, 53, 145, 158], [1, 15, 21, 57, 58], [2, 16, 25, 54, 107, 143], [8, 15, 22, 38, 122, 161], [8, 12, 27, 39, 123, 132], [3, 14, 21, 59, 60], [0, 12, 25, 40, 130, 168], [1, 16, 25, 41, 145, 170], [8, 15, 19, 61, 62], [8, 14, 26, 61, 139, 172], [7, 16, 19, 71, 72], [7, 15, 22, 71, 142, 159], [5, 16, 22, 72, 115, 162], [2, 17, 24, 108, 146, 166], [5, 14, 22, 116, 138, 160], [4, 15, 26, 62, 113, 171], [3, 17, 19, 112, 147, 152], [9, 16, 20, 126, 143, 154], [0, 12, 25, 105, 132, 170], [2, 14, 22, 107, 139, 161], [9, 14, 21, 127, 138, 157], [9, 15, 22, 126, 141, 162], [3, 16, 20, 112, 144, 153], [4, 12, 21, 114, 132, 157], [1, 18, 19, 73, 74], [9, 18, 22, 73, 80, 125], [9, 13, 19, 74, 126, 134], [0, 13, 23, 75, 76], [4, 13, 22, 75, 114, 160], [4, 16, 23, 76, 113, 144], [0, 10, 20, 77, 78], [8, 10, 11, 77, 123, 129], [8, 12, 20, 78, 122, 131], [7, 10, 22, 79, 80], [7, 18, 24, 79, 148, 167], [2, 10, 19, 85, 86], [2, 17, 24, 85, 147, 165], [6, 17, 19, 86, 118, 146], [1, 11, 23, 87, 88], [3, 10, 11, 87, 111, 128], [3, 15, 23, 88, 109, 142], [4, 12, 21, 113, 133, 158], [2, 13, 23, 106, 135, 164], [9, 13, 24, 127, 135, 167], [2, 12, 20, 107, 133, 153], [2, 11, 26, 95, 96], [2, 13, 22, 95, 134, 159], [8, 13, 26, 96, 124, 136], [7, 18, 24, 98, 121, 149], [5, 11, 24, 97, 98], [5, 18, 26, 97, 148, 172], [3, 11, 25, 109, 129, 169], [6, 10, 20, 63, 64], [8, 10, 21, 63, 122, 157], [8, 15, 20, 64, 124, 142], [4, 14, 19, 65, 66], [9, 12, 19, 66, 125, 130], [9, 14, 24, 65, 126, 165], [6, 11, 27, 67, 68], [3, 11, 25, 67, 110, 170], [3, 15, 27, 68, 111, 141], [4, 17, 24, 69, 70], [5, 14, 24, 70, 115, 139], [5, 17, 25, 69, 116, 168], [5, 16, 21, 117, 143, 157], [2, 16, 20, 108, 145, 155], [8, 13, 26, 123, 135, 173], [3, 16, 23, 111, 145, 164], [3, 13, 22, 110, 135, 162], [6, 14, 22, 118, 140, 162], [9, 18, 22, 127, 149, 161], [3, 17, 22, 111, 146, 161], [2, 14, 19, 108, 140, 152], [7, 12, 27, 121, 130, 174], [5, 17, 23, 81, 82], [5, 12, 24, 81, 130, 166], [2, 17, 24, 82, 107, 167], [9, 12, 23, 83, 84], [5, 12, 20, 84, 115, 154], [9, 14, 20, 83, 139, 155], [0, 14, 21, 105, 140, 158], [5, 17, 26, 115, 146, 171], [9, 15, 25, 127, 142, 168], [4, 13, 22, 113, 136, 161], [5, 14, 24, 117, 140, 167], [2, 15, 27, 107, 142, 174], [4, 10, 20, 114, 128, 155], [8, 18, 27, 91, 92], [8, 12, 20, 91, 130, 155], [2, 12, 27, 92, 108, 131], [4, 18, 20, 93, 94], [4, 15, 26, 93, 142, 173], [2, 15, 20, 94, 106, 141], [4, 15, 25, 114, 141, 169], [8, 15, 23, 123, 141, 163], [3, 16, 23, 110, 143, 163], [5, 17, 25, 117, 147, 170], [7, 13, 26, 121, 137, 172], [2, 14, 19, 106, 138, 151], [9, 18, 21, 126, 148, 156], [8, 10, 21, 124, 128, 156], [9, 14, 26, 125, 140, 173], [9, 12, 19, 127, 133, 152], [8, 14, 23, 122, 140, 164], [3, 18, 22, 109, 148, 160], [8, 14, 20, 123, 138, 154], [3, 13, 24, 111, 137, 165], [3, 13, 27, 112, 134, 174], [3, 18, 25, 112, 150, 168], [5, 18, 25, 115, 149, 169], [2, 13, 23, 108, 136, 163], [6, 18, 21, 119, 149, 158], [5, 12, 24, 116, 131, 165], [4, 11, 27, 113, 129, 174], [3, 18, 19, 110, 149, 151], [7, 13, 26, 120, 134, 171], [9, 16, 27, 89, 90], [7, 16, 22, 90, 120, 161], [9, 17, 22, 89, 147, 160], [0, 1, 27, 99, 100], [0, 12, 25, 99, 133, 169], [1, 16, 25, 100, 144, 168], [1, 17, 20, 101, 102], [0, 1, 26, 101, 105, 173], [9, 17, 26, 102, 127, 172], [7, 13, 20, 103, 104], [7, 18, 24, 103, 150, 165], [6, 13, 24, 104, 119, 166], [8, 16, 22, 123, 144, 159], [5, 18, 22, 117, 150, 159], [6, 18, 23, 118, 150, 163]]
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
end NX08Cert

-- Structure
namespace NX08Cert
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
end NX08Cert

-- Screen
namespace NX08Cert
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
end NX08Cert

-- Bridge
namespace NX08Cert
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
end NX08Cert

-- Certificate
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from cyrofan Jr11/Inverse.lean 1cfbcb3fba, via Je02 and Je01 by carl-joseph-lee.
namespace NX08Cert
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma col_check : ∀ x : Fin 171, traceCol x = points x := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma point_eq {x : ℕ} (hx : x ∈ D) : traceCol x = points x :=
  col_check ⟨_,mem_range.mp hx⟩
end NX08Cert
