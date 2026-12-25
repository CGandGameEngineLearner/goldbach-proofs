import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/- SPDX-License-Identifier: Apache-2.0
OC02 uses new partitions of the 28 parents and a new parity labeling.
The parent incidences and gap pairs are inherited up to relabeling.
The incidence and separation proofs are adapted from kagamichan,
OC03, goldbach-proofs e486e07b74, based on chorispora, NX08, 793522aa01.
NX08 credits Kt03, Kc05 by xc01, Nc05 by dududuguo, E005-TLS-KT01,
cyrofan for Jr11 and carl-joseph-lee for Je01.
-/

namespace OC02Cert
open Finset
def D := range 171
def I := range 175
def P := range 28
def K := Ico 28 175
def rows : List (List ℕ) := [[3, 16, 29, 46, 87, 103, 104, 107, 135, 140, 143], [3, 16, 27, 31, 41, 47, 103, 105, 106, 107, 137, 151], [4, 35, 42, 56, 60, 62, 63, 64, 71, 74, 83, 91, 94, 97, 131, 148, 149, 155, 159], [10, 15, 19, 45, 58, 69, 73, 78, 119, 120, 124, 130, 134, 152, 153, 157, 163, 164, 167, 169], [9, 11, 54, 59, 72, 95, 96, 115, 121, 127, 128, 133, 141, 142, 154], [13, 36, 40, 52, 53, 67, 68, 77, 80, 81, 82, 85, 89, 122, 123, 126, 132, 160, 170], [1, 2, 6, 7, 17, 22, 23, 26, 33, 38, 90, 111, 112, 118, 150, 158, 165], [0, 14, 18, 24, 30, 34, 37, 39, 50, 51, 66, 98, 101, 109, 110, 125, 146, 147, 166], [5, 12, 20, 25, 32, 43, 44, 48, 49, 65, 76, 79, 92, 93, 99, 113, 114, 144, 145, 156, 162, 168], [8, 21, 28, 55, 57, 61, 70, 75, 84, 86, 88, 100, 102, 108, 116, 117, 129, 136, 138, 139, 161], [8, 9, 76, 112, 113, 127, 143, 144, 146, 148, 152], [5, 8, 11, 34, 63, 67, 69, 118, 119, 133, 144, 151, 152], [1, 17, 18, 19, 44, 46, 59, 62, 82, 84, 85, 93, 94, 104, 116, 125, 129, 132, 135, 145, 154], [7, 14, 15, 21, 22, 24, 25, 36, 60, 61, 64, 65, 72, 98, 109, 111, 130, 131, 139, 140, 141, 156, 164, 166, 167], [0, 2, 23, 29, 32, 45, 49, 53, 56, 71, 74, 86, 87, 89, 99, 115, 117, 122, 136, 158, 161, 162], [13, 28, 31, 38, 41, 43, 48, 51, 54, 57, 88, 96, 97, 114, 120, 128, 153, 159, 168], [10, 12, 26, 35, 39, 40, 42, 47, 50, 52, 55, 58, 73, 79, 80, 100, 101, 105, 142, 155, 157], [6, 20, 27, 30, 81, 83, 91, 102, 106, 108, 121, 123, 124, 126, 134, 149, 150, 160], [4, 33, 37, 66, 68, 70, 75, 77, 78, 90, 92, 95, 110, 137, 138, 147, 163, 165, 169, 170], [6, 22, 48, 50, 71, 74, 78, 115, 116, 129, 134, 137, 139, 148, 150], [9, 55, 58, 62, 85, 86, 93, 95, 97, 99, 106, 109, 112, 114, 127, 143, 145, 155], [1, 4, 14, 17, 24, 39, 40, 41, 45, 59, 75, 76, 80, 87, 113, 136, 154, 165], [2, 12, 16, 19, 35, 43, 51, 52, 53, 56, 57, 64, 70, 72, 79, 101, 102, 124, 138, 141, 146, 158, 163, 167, 170], [11, 32, 33, 34, 60, 73, 81, 84, 90, 131, 140, 142, 151, 153, 157, 162, 168], [3, 7, 18, 20, 21, 26, 38, 61, 66, 67, 82, 83, 89, 91, 110, 111, 117, 121, 122, 130, 132, 147, 149], [5, 23, 27, 28, 36, 37, 42, 46, 47, 69, 77, 88, 104, 105, 119, 123, 128, 135, 160, 169], [10, 29, 31, 49, 54, 63, 65, 68, 96, 98, 107, 108, 126, 156, 161, 166], [0, 13, 15, 25, 30, 44, 92, 94, 100, 103, 118, 120, 125, 133, 159, 164], [0, 14], [0, 15], [3, 29], [3, 31], [4, 37], [4, 39], [8, 9], [8, 11], [10, 19], [10, 35], [13, 43], [13, 44], [16, 46], [16, 47], [12, 19], [6, 20], [7, 20], [23, 33], [23, 32], [22, 26], [21, 26], [24, 30], [25, 30], [5, 34], [32, 34], [36, 40], [36, 42], [17, 38], [18, 38], [27, 41], [28, 41], [2, 45], [1, 45], [48, 49], [48, 54], [112, 113], [112, 114], [115, 117], [115, 116], [118, 119], [118, 120], [121, 123], [121, 122], [50, 51], [50, 52], [137, 138], [137, 139], [140, 141], [140, 142], [143, 144], [143, 145], [146, 147], [138, 146], [81, 82], [81, 83], [84, 86], [84, 85], [148, 149], [148, 150], [151, 152], [151, 153], [100, 102], [100, 101], [92, 93], [92, 94], [95, 96], [95, 97], [63, 64], [63, 65], [67, 68], [66, 67], [103, 104], [103, 105], [106, 107], [106, 108], [109, 110], [109, 111], [87, 107, 135], [35, 60, 62, 71, 91, 159], [42, 74, 83, 94, 97], [56, 131, 155], [15, 58, 78, 119, 124], [73, 120, 134, 167, 169], [152, 157, 163, 164], [69, 130, 153], [9, 54, 59, 72, 133, 142], [11, 127, 128, 141, 154], [52, 77, 122, 126], [53, 80, 123, 132], [85, 89, 160, 170], [1, 6, 90, 111, 158], [2, 7, 150, 165], [18, 37, 98, 101], [39, 66, 125, 166], [5, 12, 25, 76, 114, 162], [32, 43, 65, 113, 145], [44, 79, 99, 144, 156, 168], [21, 28, 70, 116, 161], [55, 57, 75, 117, 139], [61, 88, 108, 129, 136, 138], [76, 127, 152], [69, 133, 144], [1, 82, 94, 135], [17, 93, 104, 116, 132], [18, 44, 46, 59, 62], [125, 129, 145, 154], [7, 98, 131, 139, 164], [14, 21, 156, 167], [15, 24, 60, 61, 65, 72], [22, 25, 64, 130, 166], [29, 53, 71, 136, 162], [49, 56, 86, 89], [74, 87, 99, 122, 158, 161], [31, 57, 97, 120, 128, 168], [51, 88, 96, 114, 153, 159], [12, 39, 58, 105, 142], [40, 47, 155, 157], [42, 55, 73, 79, 80], [27, 102, 126, 134, 149], [91, 124, 150, 160], [33, 75, 78, 147, 170], [66, 77, 163, 165], [68, 70, 90, 110, 169], [6, 71, 78], [22, 74, 129, 134], [9, 85, 99, 155], [55, 62], [58, 86, 93, 127], [14, 17, 75, 76], [24, 80, 87, 154, 165], [40, 59, 113, 136], [2, 51, 64, 79, 102, 170], [35, 43, 158, 167], [52, 56, 70, 124, 141], [53, 57, 72, 101, 163], [11, 33, 73, 131, 162], [60, 90, 157, 168], [91, 111, 117, 132], [61, 82, 147, 149], [83, 89, 110, 130], [5, 46, 105, 128, 160, 169], [27, 77, 88, 104, 119], [28, 37, 47, 69, 123, 135], [29, 54, 126, 156], [31, 49, 68, 98, 108], [96, 107, 161, 166], [125, 133, 159, 164]]
def owners : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 7, 27, 0, 1, 18, 21, 10, 11, 3, 16, 15, 27, 0, 1, 22, 17, 24, 6, 14, 6, 24, 7, 27, 11, 23, 5, 25, 6, 24, 1, 15, 14, 21, 8, 15, 10, 20, 14, 19, 11, 27, 17, 24, 7, 16, 18, 19, 13, 23, 10, 20, 7, 22, 5, 17, 9, 12, 2, 19, 11, 23, 9, 16, 8, 27, 4, 20, 2, 26, 5, 24, 0, 1, 1, 17, 7, 13, 0, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 9, 10, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16, 17, 17, 18, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27]
def r (i : ℕ) : Finset ℕ := (rows.getD i []).toFinset
def owner (i : ℕ) := owners.getD i 0
def gap (p : ℕ) := r p \ ((K.filter fun i => owner i = p).biUnion r)
def enc (U : Finset ℕ) :=
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
instance (U : Finset ℕ) : Decidable (enc U) := by unfold enc; infer_instance
def mask : List ℕ → ℕ
 | [] => 0
 | a::l => (2 ^ a) ||| mask l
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
def traceCol (x : ℕ) := I.filter fun i => x ∈ r i
def colsTable : List (List ℕ) := [[7, 14, 27, 28, 29], [6, 12, 21, 60, 118, 130], [6, 14, 22, 59, 119, 159], [0, 1, 24, 30, 31], [2, 18, 21, 32, 33], [8, 11, 25, 51, 122, 168], [6, 17, 19, 43, 118, 151], [6, 13, 24, 44, 119, 134], [9, 10, 11, 34, 35], [4, 10, 20, 34, 113, 153], [3, 16, 26, 36, 37], [4, 11, 23, 35, 114, 163], [8, 16, 22, 42, 122, 143], [5, 15, 27, 38, 39], [7, 13, 21, 28, 135, 156], [3, 13, 27, 29, 109, 136], [0, 1, 22, 40, 41], [6, 12, 21, 55, 131, 156], [7, 12, 24, 56, 120, 132], [3, 12, 22, 36, 42], [8, 17, 24, 43, 44], [9, 13, 24, 48, 125, 135], [6, 13, 19, 47, 137, 152], [6, 14, 25, 45, 46], [7, 13, 21, 49, 136, 157], [8, 13, 27, 50, 122, 137], [6, 16, 24, 47, 48], [1, 17, 25, 57, 146, 169], [9, 15, 25, 58, 125, 170], [0, 14, 26, 30, 138, 171], [7, 17, 27, 49, 50], [1, 15, 26, 31, 141, 172], [8, 14, 23, 46, 52, 123], [6, 18, 23, 45, 148, 163], [7, 11, 23, 51, 52], [2, 16, 22, 37, 106, 160], [5, 13, 25, 53, 54], [7, 18, 25, 32, 120, 170], [6, 15, 24, 55, 56], [7, 16, 21, 33, 121, 143], [5, 16, 21, 53, 144, 158], [1, 15, 21, 57, 58], [2, 16, 25, 54, 107, 145], [8, 15, 22, 38, 123, 160], [8, 12, 27, 39, 124, 132], [3, 14, 21, 59, 60], [0, 12, 25, 40, 132, 168], [1, 16, 25, 41, 144, 170], [8, 15, 19, 61, 62], [8, 14, 26, 61, 139, 172], [7, 16, 19, 71, 72], [7, 15, 22, 71, 142, 159], [5, 16, 22, 72, 115, 161], [5, 14, 22, 116, 138, 162], [4, 15, 26, 62, 113, 171], [9, 16, 20, 126, 145, 154], [2, 14, 22, 108, 139, 161], [9, 15, 22, 126, 141, 162], [3, 16, 20, 109, 143, 155], [4, 12, 21, 113, 132, 158], [2, 13, 23, 106, 136, 164], [9, 13, 24, 127, 136, 166], [2, 12, 20, 106, 132, 154], [2, 11, 26, 95, 96], [2, 13, 22, 95, 137, 159], [8, 13, 26, 96, 123, 136], [7, 18, 24, 98, 121, 149], [5, 11, 24, 97, 98], [5, 18, 26, 97, 150, 172], [3, 11, 25, 112, 129, 170], [9, 18, 22, 125, 150, 161], [2, 14, 19, 106, 138, 151], [4, 13, 22, 113, 136, 162], [3, 16, 23, 110, 145, 163], [2, 14, 19, 107, 140, 152], [9, 18, 21, 126, 148, 156], [8, 10, 21, 122, 128, 156], [5, 18, 25, 115, 149, 169], [3, 18, 19, 109, 148, 151], [8, 16, 22, 124, 145, 159], [5, 16, 21, 116, 145, 157], [5, 17, 23, 81, 82], [5, 12, 24, 81, 130, 166], [2, 17, 24, 82, 107, 167], [9, 12, 23, 83, 84], [5, 12, 20, 84, 117, 153], [9, 14, 20, 83, 139, 155], [0, 14, 21, 105, 140, 157], [9, 15, 25, 127, 142, 169], [5, 14, 24, 117, 139, 167], [6, 18, 23, 118, 150, 164], [2, 17, 24, 106, 147, 165], [8, 18, 27, 91, 92], [8, 12, 20, 91, 131, 155], [2, 12, 27, 92, 107, 130], [4, 18, 20, 93, 94], [4, 15, 26, 93, 142, 173], [2, 15, 20, 94, 107, 141], [7, 13, 26, 120, 134, 172], [8, 14, 20, 124, 140, 153], [9, 16, 27, 89, 90], [7, 16, 22, 90, 120, 162], [9, 17, 22, 89, 146, 159], [0, 1, 27, 99, 100], [0, 12, 25, 99, 131, 169], [1, 16, 25, 100, 143, 168], [1, 17, 20, 101, 102], [0, 1, 26, 101, 105, 173], [9, 17, 26, 102, 127, 172], [7, 13, 20, 103, 104], [7, 18, 24, 103, 150, 167], [6, 13, 24, 104, 118, 165], [6, 10, 20, 63, 64], [8, 10, 21, 63, 123, 158], [8, 15, 20, 64, 122, 142], [4, 14, 19, 65, 66], [9, 12, 19, 66, 125, 131], [9, 14, 24, 65, 126, 165], [6, 11, 27, 67, 68], [3, 11, 25, 67, 109, 169], [3, 15, 27, 68, 110, 141], [4, 17, 24, 69, 70], [5, 14, 24, 70, 115, 140], [5, 17, 25, 69, 116, 170], [3, 17, 22, 109, 147, 161], [7, 12, 27, 121, 133, 174], [5, 17, 26, 115, 146, 171], [4, 10, 20, 114, 128, 155], [4, 15, 25, 114, 141, 168], [9, 12, 19, 127, 133, 152], [3, 13, 24, 112, 137, 167], [2, 13, 23, 108, 134, 163], [5, 12, 24, 116, 131, 165], [4, 11, 27, 113, 129, 174], [3, 17, 19, 110, 146, 152], [0, 12, 25, 105, 130, 170], [9, 14, 21, 127, 138, 158], [1, 18, 19, 73, 74], [9, 18, 22, 73, 80, 127], [9, 13, 19, 74, 126, 134], [0, 13, 23, 75, 76], [4, 13, 22, 75, 114, 161], [4, 16, 23, 76, 113, 143], [0, 10, 20, 77, 78], [8, 10, 11, 77, 124, 129], [8, 12, 20, 78, 123, 133], [7, 10, 22, 79, 80], [7, 18, 24, 79, 148, 166], [2, 10, 19, 85, 86], [2, 17, 24, 85, 146, 166], [6, 17, 19, 86, 119, 147], [1, 11, 23, 87, 88], [3, 10, 11, 87, 111, 128], [3, 15, 23, 88, 112, 142], [4, 12, 21, 114, 133, 157], [2, 16, 20, 108, 144, 153], [8, 13, 26, 124, 135, 171], [3, 16, 23, 111, 144, 164], [6, 14, 22, 118, 140, 160], [2, 15, 27, 106, 142, 174], [5, 17, 25, 117, 147, 168], [9, 14, 26, 125, 140, 173], [8, 14, 23, 122, 138, 163], [3, 18, 22, 111, 149, 162], [3, 13, 27, 111, 134, 174], [6, 18, 21, 119, 149, 157], [7, 13, 26, 121, 137, 173], [3, 13, 22, 110, 135, 160], [8, 15, 23, 124, 141, 164], [3, 18, 25, 110, 150, 168], [5, 18, 22, 117, 148, 159]]
def cols (x : ℕ) := colsTable.getD x []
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
end OC02Cert

-- Structure
namespace OC02Cert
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
end OC02Cert

-- Screen
namespace OC02Cert
open Finset
def sep (U : Finset ℕ) (x y : ℕ) := x ∈ U ↔ y ∉ U
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
instance (U : Finset ℕ) (x y : ℕ) : Decidable (sep U x y) := by unfold sep; infer_instance
def chunk (i a : ℕ) :=
  (rb i ^^^ (if (rb i).testBit a then 2^171-1 else 0)) &&& (2^171-1)
def stripe (i a : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => chunk i a ||| (stripe i (a+1) n <<< 171)
-- Bit 171*z+w is set exactly when the row separates z from w.
-- Repeat its mask in every block, then complement the blocks indexed
-- by its members. Check this shortcut once against the bitwise formula.
def blocks : List ℕ → ℕ
  | [] => 0
  | x :: l => ((2^171 - 1) <<< (171*x)) ||| blocks l

def grid (i : ℕ) :=
  if i < 175 then
    (rb i * (2^29241 / (2^171 - 1))) ^^^ blocks (rows.getD i [])
  else stripe i 0 171

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
lemma grid_check : ∀ i : Fin 175, grid i = stripe i 0 171 := by decide +kernel

-- The two masks record pairs separated by all rows and by all but at most one.

def full : ℕ := 2^29241-1
def scan : List ℕ → ℕ × ℕ
 | [] => (full, full)
 | i::l => let s := scan l
           (s.1 &&& grid i, s.1 ||| (s.2 &&& grid i))
def picks (x y : ℕ) :=
  ((cols x ++ cols y).filter fun i => (rb i).testBit x != (rb i).testBit y).dedup
def target (x y : ℕ) := 2^(171*x+y) ||| 2^(171*y+x)
def ok (x y : ℕ) := (scan (picks x y)).2 == target x y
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
  have eq : grid i = stripe i 0 171 := by
    by_cases hi : i < 175
    · exact grid_check ⟨i, hi⟩
    · simp only [grid, hi, ite_false]
  simpa only [eq, zero_add] using stripe_bit hw i 0 z 171 hz
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 16384 in
lemma batch0 : ∀ i : Fin 10, rowOK i = true := by decide +kernel
end OC02Cert

-- Bridge
namespace OC02Cert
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
end OC02Cert

-- Certificate
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from cyrofan Jr11/Inverse.lean 1cfbcb3fba, via Je02 and Je01 by carl-joseph-lee.
namespace OC02Cert
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma col_check : ∀ x : Fin 171, traceCol x = points x := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma point_eq {x : ℕ} (hx : x ∈ D) : traceCol x = points x :=
  col_check ⟨_,mem_range.mp hx⟩
end OC02Cert
