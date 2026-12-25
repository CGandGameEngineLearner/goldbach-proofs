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
OC03. The parent incidences and the pairs through gap points come from
NX08, up to relabeling. The remaining children and the labels were chosen
jointly by a search over partitions with parity constraints. All the
incidence, separation and arithmetic certificates are checked here.

The first 171 packed rows give a scaled left inverse of the signed
measurement matrix. The last two rows give relations that vanish on every signal.
Every pair of columns of these two equations has nonzero determinant,
so if all but two measurements vanish, those two vanish as well.

The design and the separation and inverse checkers are adapted from
chorispora, NX08, goldbach-proofs 793522aa01, under Apache-2.0.
NX08 credits Kt03, Kc05 by xc01, Nc05 by dududuguo, E005-TLS-KT01,
cyrofan for Jr11 and carl-joseph-lee for Je01.
-/

namespace OC03Cert
open Finset
def D := range 171
def I := range 175
def P := range 28
def K := Ico 28 175
def rows : List (List ℕ) := [[3, 16, 29, 46, 58, 67, 70, 156, 124, 125, 128], [3, 16, 27, 31, 41, 47, 64, 78, 124, 126, 127, 128], [4, 35, 42, 53, 59, 75, 76, 82, 84, 85, 86, 92, 97, 152, 99, 102, 105, 109, 166], [10, 15, 19, 45, 56, 62, 79, 80, 91, 141, 142, 94, 147, 148, 106, 114, 164, 116, 165, 119], [9, 11, 55, 63, 68, 69, 81, 137, 143, 98, 160, 103, 104, 161, 168], [13, 36, 40, 52, 54, 89, 90, 144, 145, 146, 150, 151, 154, 157, 159, 107, 117, 167, 169], [1, 2, 6, 7, 17, 22, 23, 26, 33, 38, 77, 134, 140, 95, 118, 132, 170], [0, 14, 18, 24, 30, 34, 37, 39, 50, 51, 73, 74, 88, 149, 108, 120, 122, 130, 131], [5, 12, 20, 25, 32, 43, 44, 48, 49, 71, 72, 87, 135, 136, 93, 100, 101, 162, 111, 113, 115, 133], [8, 21, 28, 57, 60, 61, 65, 66, 83, 138, 139, 96, 153, 155, 158, 110, 112, 163, 121, 123, 129], [8, 9, 70, 71, 73, 75, 79, 134, 135, 160, 111], [5, 8, 11, 34, 71, 78, 79, 85, 89, 91, 140, 141, 168], [1, 17, 18, 19, 44, 46, 58, 63, 72, 81, 84, 138, 149, 151, 153, 154, 101, 102, 163, 167, 125], [7, 14, 15, 21, 22, 24, 25, 36, 66, 67, 68, 82, 83, 86, 87, 93, 147, 98, 108, 164, 116, 166, 120, 130, 132], [0, 2, 23, 29, 32, 45, 49, 54, 59, 60, 137, 139, 144, 95, 97, 155, 156, 159, 109, 112, 113, 115], [13, 28, 31, 38, 41, 43, 48, 51, 55, 61, 80, 136, 142, 158, 99, 104, 105, 161, 162], [10, 12, 26, 35, 39, 40, 42, 47, 50, 52, 57, 62, 69, 146, 92, 94, 106, 121, 122, 126, 133], [6, 20, 27, 30, 53, 56, 76, 77, 143, 145, 148, 150, 152, 157, 107, 123, 127, 129], [4, 33, 37, 64, 65, 74, 88, 90, 96, 100, 103, 110, 114, 165, 117, 118, 119, 131, 169, 170], [6, 22, 48, 50, 56, 64, 66, 75, 77, 137, 138, 97, 109, 163, 119], [9, 57, 62, 70, 72, 84, 134, 136, 92, 154, 155, 160, 101, 103, 105, 115, 127, 130], [1, 4, 14, 17, 24, 39, 40, 41, 45, 60, 63, 81, 135, 146, 156, 110, 111, 118], [2, 12, 16, 19, 35, 43, 51, 52, 54, 59, 61, 65, 68, 73, 86, 147, 95, 96, 148, 98, 114, 122, 123, 133, 169], [11, 32, 33, 34, 67, 69, 78, 80, 82, 94, 150, 153, 162, 106, 113, 166, 170], [3, 7, 18, 20, 21, 26, 38, 53, 74, 76, 83, 88, 89, 139, 143, 144, 151, 152, 159, 164, 167, 131, 132], [5, 23, 27, 28, 36, 37, 42, 46, 47, 58, 91, 141, 145, 158, 161, 107, 165, 117, 125, 126], [10, 29, 31, 49, 55, 85, 87, 90, 93, 157, 104, 108, 112, 120, 128, 129], [0, 13, 15, 25, 30, 44, 140, 142, 149, 99, 100, 102, 116, 168, 121, 124], [0, 14], [0, 15], [3, 29], [3, 31], [4, 37], [4, 39], [8, 9], [8, 11], [10, 19], [10, 35], [13, 43], [13, 44], [16, 46], [16, 47], [12, 19], [6, 20], [7, 20], [23, 33], [23, 32], [22, 26], [21, 26], [24, 30], [25, 30], [5, 34], [32, 34], [36, 40], [36, 42], [17, 38], [18, 38], [27, 41], [28, 41], [2, 45], [1, 45], [48, 49], [48, 55], [134, 135], [134, 136], [137, 139], [137, 138], [140, 141], [140, 142], [143, 145], [143, 144], [50, 51], [50, 52], [64, 65], [64, 66], [67, 68], [67, 69], [70, 71], [70, 72], [73, 74], [65, 73], [150, 151], [150, 152], [153, 155], [153, 154], [75, 76], [75, 77], [78, 79], [78, 80], [121, 123], [121, 122], [100, 101], [100, 102], [103, 104], [103, 105], [85, 86], [85, 87], [89, 90], [88, 89], [124, 125], [124, 126], [127, 128], [127, 129], [130, 131], [130, 132], [58, 156, 128], [109, 53, 92, 102, 166], [105, 42, 59, 152], [35, 82, 84, 99, 97], [141, 147, 119, 94], [62, 116, 165], [15, 80, 91, 114, 56], [106, 79, 142, 148, 164], [11, 63, 68, 160, 161], [9, 55, 69, 81, 98, 168], [54, 167, 107], [145, 146, 159, 169], [52, 144, 154, 157, 117], [2, 6, 118, 132], [1, 7, 77, 95, 170], [39, 88, 149, 120], [108, 18, 37, 122], [44, 71, 93, 162, 115, 133], [12, 32, 87, 136, 111], [5, 25, 43, 72, 135, 113], [21, 28, 65, 138, 112], [57, 61, 66, 139, 110], [60, 83, 96, 158, 163, 129], [79, 160, 111], [71, 91, 168], [138, 17, 72, 102], [149, 151, 58, 63], [46, 18, 44, 81, 84], [1, 101, 167, 163, 125], [7, 66, 120, 147], [86, 116, 14, 83, 93], [82, 22, 25, 108, 164], [15, 21, 24, 87, 98, 166], [29, 54, 60, 97, 113], [49, 59, 144, 155], [109, 115, 95, 156, 159, 112], [51, 80, 136, 158, 99, 104], [31, 61, 142, 105, 161, 162], [12, 42, 57, 146, 106], [126, 133, 39, 62, 69], [40, 92, 94, 47], [27, 53, 77, 148, 157], [56, 76, 107, 123], [118, 165, 131, 169], [33, 74, 90, 110, 114], [88, 96, 117, 119, 170], [6, 119, 97], [109, 22, 56, 163], [9, 62, 84], [92, 155, 160, 101], [57, 154, 115], [14, 17, 110, 111], [24, 60, 63, 135, 146], [40, 81, 156, 118], [68, 114, 52, 95], [86, 54, 148, 122, 61], [51, 133, 169, 123, 59, 147], [2, 35, 43, 96, 98], [162, 33, 82, 94], [106, 166, 170, 11, 113], [74, 83, 152, 159], [167, 53, 132], [76, 139, 164, 131, 151], [27, 161, 117, 125, 141], [145, 91, 28, 37, 47, 58], [5, 46, 158, 165, 126, 107], [31, 49, 90, 108, 129], [29, 55, 157, 93], [120, 104, 112, 128], [149, 99, 116, 168]]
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
def colsTable : List (List ℕ) := [[7, 14, 27, 28, 29], [6, 12, 21, 60, 119, 133], [6, 14, 22, 59, 118, 162], [0, 1, 24, 30, 31], [2, 18, 21, 32, 33], [8, 11, 25, 51, 124, 170], [6, 17, 19, 43, 118, 151], [6, 13, 24, 44, 119, 134], [9, 10, 11, 34, 35], [4, 10, 20, 34, 114, 153], [3, 16, 26, 36, 37], [4, 11, 23, 35, 113, 164], [8, 16, 22, 42, 123, 143], [5, 15, 27, 38, 39], [7, 13, 21, 28, 135, 156], [3, 13, 27, 29, 111, 137], [0, 1, 22, 40, 41], [6, 12, 21, 55, 130, 156], [7, 12, 24, 56, 121, 132], [3, 12, 22, 36, 42], [8, 17, 24, 43, 44], [9, 13, 24, 48, 125, 137], [6, 13, 19, 47, 136, 152], [6, 14, 25, 45, 46], [7, 13, 21, 49, 137, 157], [8, 13, 27, 50, 124, 136], [6, 16, 24, 47, 48], [1, 17, 25, 57, 146, 168], [9, 15, 25, 58, 125, 169], [0, 14, 26, 30, 138, 172], [7, 17, 27, 49, 50], [1, 15, 26, 31, 142, 171], [8, 14, 23, 46, 52, 123], [6, 18, 23, 45, 149, 163], [7, 11, 23, 51, 52], [2, 16, 22, 37, 108, 162], [5, 13, 25, 53, 54], [7, 18, 25, 32, 121, 169], [6, 15, 24, 55, 56], [7, 16, 21, 33, 120, 144], [5, 16, 21, 53, 145, 158], [1, 15, 21, 57, 58], [2, 16, 25, 54, 107, 143], [8, 15, 22, 38, 124, 162], [8, 12, 27, 39, 122, 132], [3, 14, 21, 59, 60], [0, 12, 25, 40, 132, 170], [1, 16, 25, 41, 145, 169], [8, 15, 19, 61, 62], [8, 14, 26, 61, 139, 171], [7, 16, 19, 71, 72], [7, 15, 22, 71, 141, 161], [5, 16, 22, 72, 117, 159], [2, 17, 24, 106, 146, 166], [5, 14, 22, 115, 138, 160], [4, 15, 26, 62, 114, 172], [3, 17, 19, 111, 147, 152], [9, 16, 20, 126, 143, 155], [0, 12, 25, 105, 131, 169], [2, 14, 22, 107, 139, 161], [9, 14, 21, 127, 138, 157], [9, 15, 22, 126, 142, 160], [3, 16, 20, 110, 144, 153], [4, 12, 21, 113, 131, 157], [1, 18, 19, 73, 74], [9, 18, 22, 73, 80, 125], [9, 13, 19, 74, 126, 134], [0, 13, 23, 75, 76], [4, 13, 22, 75, 113, 159], [4, 16, 23, 76, 114, 144], [0, 10, 20, 77, 78], [8, 10, 11, 77, 122, 129], [8, 12, 20, 78, 124, 130], [7, 10, 22, 79, 80], [7, 18, 24, 79, 149, 165], [2, 10, 19, 85, 86], [2, 17, 24, 85, 147, 167], [6, 17, 19, 86, 119, 146], [1, 11, 23, 87, 88], [3, 10, 11, 87, 112, 128], [3, 15, 23, 88, 111, 141], [4, 12, 21, 114, 132, 158], [2, 13, 23, 108, 136, 163], [9, 13, 24, 127, 135, 165], [2, 12, 20, 108, 132, 153], [2, 11, 26, 95, 96], [2, 13, 22, 95, 135, 160], [8, 13, 26, 96, 123, 137], [7, 18, 24, 98, 120, 150], [5, 11, 24, 97, 98], [5, 18, 26, 97, 149, 171], [3, 11, 25, 111, 129, 169], [2, 16, 20, 106, 145, 154], [8, 13, 26, 122, 135, 172], [3, 16, 23, 109, 145, 163], [6, 14, 22, 119, 140, 159], [9, 18, 22, 127, 150, 162], [2, 14, 19, 108, 138, 151], [4, 13, 22, 114, 137, 162], [2, 15, 27, 108, 141, 174], [8, 18, 27, 91, 92], [8, 12, 20, 91, 133, 154], [2, 12, 27, 92, 106, 130], [4, 18, 20, 93, 94], [4, 15, 26, 93, 141, 173], [2, 15, 20, 94, 107, 142], [3, 16, 23, 112, 143, 164], [5, 17, 25, 115, 147, 170], [7, 13, 26, 121, 136, 171], [2, 14, 19, 106, 140, 152], [9, 18, 21, 126, 149, 156], [8, 10, 21, 123, 128, 156], [9, 14, 26, 125, 140, 173], [8, 14, 23, 124, 138, 164], [3, 18, 22, 111, 149, 159], [8, 14, 20, 122, 140, 155], [3, 13, 27, 110, 135, 174], [5, 18, 25, 117, 150, 168], [6, 18, 21, 118, 148, 158], [3, 18, 19, 109, 150, 151], [7, 13, 26, 120, 134, 173], [9, 16, 27, 89, 90], [7, 16, 22, 90, 121, 160], [9, 17, 22, 89, 147, 161], [0, 1, 27, 99, 100], [0, 12, 25, 99, 133, 168], [1, 16, 25, 100, 144, 170], [1, 17, 20, 101, 102], [0, 1, 26, 101, 105, 173], [9, 17, 26, 102, 127, 171], [7, 13, 20, 103, 104], [7, 18, 24, 103, 148, 167], [6, 13, 24, 104, 118, 166], [8, 16, 22, 122, 144, 161], [6, 10, 20, 63, 64], [8, 10, 21, 63, 124, 157], [8, 15, 20, 64, 123, 141], [4, 14, 19, 65, 66], [9, 12, 19, 66, 125, 130], [9, 14, 24, 65, 126, 167], [6, 11, 27, 67, 68], [3, 11, 25, 67, 109, 168], [3, 15, 27, 68, 112, 142], [4, 17, 24, 69, 70], [5, 14, 24, 70, 117, 139], [5, 17, 25, 69, 116, 169], [5, 16, 21, 116, 143, 157], [3, 13, 22, 109, 134, 161], [3, 17, 22, 112, 146, 160], [7, 12, 27, 120, 131, 174], [5, 17, 23, 81, 82], [5, 12, 24, 81, 131, 167], [2, 17, 24, 82, 107, 165], [9, 12, 23, 83, 84], [5, 12, 20, 84, 117, 155], [9, 14, 20, 83, 139, 154], [0, 14, 21, 105, 140, 158], [5, 17, 26, 117, 146, 172], [9, 15, 25, 127, 141, 170], [5, 14, 24, 116, 140, 165], [4, 10, 20, 113, 128, 154], [4, 15, 25, 113, 142, 168], [8, 15, 23, 122, 142, 163], [9, 12, 19, 127, 133, 152], [3, 13, 24, 112, 136, 167], [3, 18, 25, 110, 148, 170], [2, 13, 23, 106, 137, 164], [5, 12, 24, 115, 133, 166], [4, 11, 27, 114, 129, 174], [5, 18, 22, 116, 148, 161], [6, 18, 23, 119, 150, 164]]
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
end OC03Cert

-- Structure
namespace OC03Cert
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
end OC03Cert

-- Screen
namespace OC03Cert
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
end OC03Cert

-- Bridge
namespace OC03Cert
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
end OC03Cert

-- Certificate
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from cyrofan Jr11/Inverse.lean 1cfbcb3fba, via Je02 and Je01 by carl-joseph-lee.
namespace OC03Cert
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma col_check : ∀ x : Fin 171, traceCol x = points x := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma point_eq {x : ℕ} (hx : x ∈ D) : traceCol x = points x :=
  col_check ⟨_,mem_range.mp hx⟩
end OC03Cert

namespace OC03Cert
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch10 : ∀ z : Fin 10, rowOK (10+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch20 : ∀ z : Fin 10, rowOK (20+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch30 : ∀ z : Fin 10, rowOK (30+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch40 : ∀ z : Fin 10, rowOK (40+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch50 : ∀ z : Fin 12, rowOK (50+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch62 : ∀ z : Fin 13, rowOK (62+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch75 : ∀ z : Fin 15, rowOK (75+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch90 : ∀ z : Fin 16, rowOK (90+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch106 : ∀ z : Fin 19, rowOK (106+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch125 : ∀ z : Fin 23, rowOK (125+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch148 : ∀ z : Fin 23, rowOK (148+z.val) = true := by decide +kernel
lemma passes : ∀ x < 171, rowOK x = true := by
  intro x hx
  by_cases h : x < 10
  · exact batch0 ⟨x,h⟩
  by_cases h10 : x < 20
  · have t := batch10 ⟨x-10, by omega⟩
    change rowOK (10 + (x-10)) = true at t
    rwa [show 10 + (x-10) = x by omega] at t
  by_cases h20 : x < 30
  · have t := batch20 ⟨x-20, by omega⟩
    change rowOK (20 + (x-20)) = true at t
    rwa [show 20 + (x-20) = x by omega] at t
  by_cases h30 : x < 40
  · have t := batch30 ⟨x-30, by omega⟩
    change rowOK (30 + (x-30)) = true at t
    rwa [show 30 + (x-30) = x by omega] at t
  by_cases h40 : x < 50
  · have t := batch40 ⟨x-40, by omega⟩
    change rowOK (40 + (x-40)) = true at t
    rwa [show 40 + (x-40) = x by omega] at t
  by_cases h50 : x < 62
  · have t := batch50 ⟨x-50, by omega⟩
    change rowOK (50 + (x-50)) = true at t
    rwa [show 50 + (x-50) = x by omega] at t
  by_cases h62 : x < 75
  · have t := batch62 ⟨x-62, by omega⟩
    change rowOK (62 + (x-62)) = true at t
    rwa [show 62 + (x-62) = x by omega] at t
  by_cases h75 : x < 90
  · have t := batch75 ⟨x-75, by omega⟩
    change rowOK (75 + (x-75)) = true at t
    rwa [show 75 + (x-75) = x by omega] at t
  by_cases h90 : x < 106
  · have t := batch90 ⟨x-90, by omega⟩
    change rowOK (90 + (x-90)) = true at t
    rwa [show 90 + (x-90) = x by omega] at t
  by_cases h106 : x < 125
  · have t := batch106 ⟨x-106, by omega⟩
    change rowOK (106 + (x-106)) = true at t
    rwa [show 106 + (x-106) = x by omega] at t
  by_cases h125 : x < 148
  · have t := batch125 ⟨x-125, by omega⟩
    change rowOK (125 + (x-125)) = true at t
    rwa [show 125 + (x-125) = x by omega] at t
  by_cases h148 : x < 171
  · have t := batch148 ⟨x-148, by omega⟩
    change rowOK (148 + (x-148)) = true at t
    rwa [show 148 + (x-148) = x by omega] at t
  omega
end OC03Cert

namespace OC03Cert
open Finset

-- Eleven bits per entry, biased by 1024, least significant entry first.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def packed : List ℕ :=
  0x1001ffbff7feffdffbff8010020040080100200400801002004008010020040080100200400801002004008010020040180300600400801001ffbff7feffe004008010020040080100200c018010020040080100200400801002004008010020040080300200400801002003ff8010020040080100200400801002003ff8010020040080300200400801002004008030020040080100200c008010020040080300200400800ffe0040180100200c008010020040080100200400801002003ff801002004008010020040180100600c008010020040080100200400800ffe00401801002004007ff0020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801001ffbff80100200400801002003ff7feffdffc00801002004007ff0020040080100200401801002004008010020040080100200401801002004007ff00200400801002004007ff0020040080100200400801002003ff80100200400801006003ff801001ffc0080100600400801002004008010020040080100200400801002003ff800ffdffc008010020040080100200400801002003ff801002004008030020040080300200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801001ffbff80100200400801002003ff7feffdffc00801002004007ff0020040080100200401801002004008010020040080100200401801002004007ff00200400801002004007ff0020040080100200400801002004007ff00200400801006003ff801001ffc0080100600400801002004008010020040080100200400801002003ff800ffdffc008010020040080100200400801002003ff801002004008030020040080300200400 ::
  0x1001ff3fe7fcff5febfd80300600c0080100200400801002004008010020040080100200400801002004008010020040080100200400801001ff3fe7fcffa004008010020040080100201c038010020040080100200400801002004008010020040080700200400801006003fe8010020040080100200400801002003fe80100200400807002004008010020040080700600400801002004008010020040080100200401800ff60040380100201c01800ff60040180100200400801002003fe801002004008010020040380100a01bff801002004008010020040080100200402801002004007fb0020040080100200400 ::
  0x100201c0380700a01402801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201c0380700e0040080100200400801001ff3fe801002004008010020040080100200401803006004007fd0020040080100200403803002004008010020040080100200c03801002004007fd00200400801002004007fd0020040080100200400801002004008010020040080100a003fe801001ff40080100a00400801002004008010020040380100200400801002003fe7feff1febff7feffdffbff7feffdffbff7feffdffbfc7feffdffbff802ffdffbff7feff9ffbff ::
  0x10020140280500e01c0380100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020140280500a0040080100200400801001fe3fc801002004008010020040080100200400801002004007f90020040080100200402801002004008010020040080100200402801002004007f900200400801002004007f90020040080100200400801002004008010020040080100e003fd7ff001fe40080100e00400801002004008010020040280100200400801002003fc800ff9fec008010020040080100200400801002003fe801002004008090020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c0180300600400801002003ff7feffdffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004007ff0020040080100200401801002004007ff00200400801002004007ff0020040080100200400801001ffc0080100200400801006003ff801001ffc00801006004007ff002004008010020040180100200400801002003ff800ffdffc008010020040080100200400801002003ff801002004018030020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c0180300600400801002003ff7feffdffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004007ff0020040080100200401801002004007ff00200400801002004007ff0020040080100200400801001ffc0080100200400801006003ff801001ffc00801006003ff801002004008010020040180100200400801002003ff800ffdffc008010020040080100200400801002003ff801002004018030020040080100200400 ::
  0x100201c0380700a01402801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201c0380700e0040080300600c00801001ff3fe801002004008010020040080100200400801002004007fd00200400801002004038010020040080100200c0080100200403803002004007fd00200400801002004007fd0020040080100200400801002004008010020040080100a003fe801001ff40080100a00400801002004008010020040380100200400801002003fe7feff1febff7feffdffbff7feffdffbff7feffdffbfc7feffdff3ff802ffdffbff7feffdffbff ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c01803006004007feffdffc00801001ffbff801002004008010020040080100200400801002004007ff002004008010020040180100200400801001ffc00801002004017ff002004007ff00200400801002004007ff00200400801002004008010020040080100200400801006003ff801001ffc00801006004008010020040080100200401800ffe00400801002003ff800ffdffc008010020040080100200400801002003ff80100200c008030020040080100200400 ::
  0x100200c0180300600c018010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004008010020040080100200400801002004007ff00200400801002004007ff00200400801002004008010020040080100200400801006003ff801001ffc0080100600400801002004008010020040080100200400801002003ff800ffdffc00801002004008010020040080100200400801002004008030020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c01803006004007feffdffc00801001ffbff801002004008010020040080100200400801002004007ff002004008010020040180100200400801001ffc00801002004017ff002004007ff00200400801002004007ff00200400801002004008010020040080100200400801006003ff801001ffc008010060040080100200400801002004017ff00200400801002003ff800ffdffc008010020040080100200400801002003ff80100200c008030020040080100200400 ::
  0x100200c0180300600c018010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004008010020040080100200400801002004007ff00200400801002004007ff00200400801002004008010020040080100200400801006003ff801001ffc0080100600400800ffe004008010020040180100200400801002003ff800ffdffc00801002004008010020040080100200400801002004008030020040080100200400 ::
  0x1001ffbff7feffdffbff8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff7feffe004008010020040080100200c0180100200c018030020040080100200400801002004008030020040080100200bff8010020040080100200400801002003ff80100200c00803002004008010020040080300200400801002004008010020040080100200400800ffe00c0180100200c00800ffe0040080100200400801002003ff801002004008010020040180100600c00801002004008010020040080100200401801002004007ff001ffc0080100200400 ::
  0x100200400800ff9ff3fe801002004008010020040080100200400801002004008010020040080100200400801002003ff7feffe004008010020040080100200400801002004008010020140280100200400801002004008010020040080100200400805002004008010020040080100200400801002004008010020040080100200400805002004008010020040080500200400801001ffc00801002004007ff00200400800ffa0040280100201400800ff6004008010020040080100200400801002004008010020040180100201400801002004008010020040080100600400801002004007fd0020040080100200400 ::
  0x100200400800ff9ff3fe801002004008010020040080100200400801002004008010020040080100200400801002003ff7feffe004008010020040080100200400801002004008010020140280100200400801002004008010020040080100200400805002004008010020040080100200400801002004008010020040080100200400805002004008010020040080500200400801001ffc00801002004007ff00200400800ffa0040280100201400800ff600400801002004008010020040080100200400801001ffc0280100201400801002004008010020040080100600400801002004007fd0020040080100200400 ::
  0x1001ffbff7feffdffbff8010020040080100600c01803002004008010020040080100200400801002004008010020040080100200400801001ffbff7feffe004008010020040080100200c018010020040080100200400801002004008010020040080300200400801002003ff8010020040080100200400801002003ff80100200401803002004008010020040080300200400801002004008010020040080100200400800ffe0040180100200c00800ffe0040080100600400801002003ff801002004008010020040180100600c00800ffe004008010020040080100200401801002004007ff0020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400800ffdffc008010020040080100200c018030060040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004008010020040080100200401801002004007ff00200400801002004007ff0020040080100200400800ffe00400800ffe004007ff006003ff801001ffc008010060040080100200400800ffe0040180100200400801002003ff800ffdffc008010020040080100200400803002003ff801002004008030020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400800ffdffc008010020040080100200c018030060040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004008010020040080100200401801002004007ff00200400801002004007ff0020040080100200400800ffe00400800ffe003ff801006003ff801001ffc008010060040080100200400800ffe0040180100200400801002003ff800ffdffc008010020040080100200400803002003ff801002004008030020040080100200400 ::
  0x1001fe3fc7f8ff9ff3fe8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001febfd7faff60040080100200400801002014028010020040080100200400801002004008010020040080500200400801002003fc8010020040080100200400801002003fd80100200400805002004008010020040080500200400801002004008010020040080100200400800ffa0040280100201400800ffa0040080100200400801002003fc801002004008010020040280301601c0180300600c0180300600c0180300600c0480300600c017ff00600c0180300600c01 ::
  0x100201c0380700a01402801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201c0380700e0040080100200401803005ff3fe801002004008010020040080100200400801002004007fd0020040080100200403801002004008030020040080100200403801002004007fd00200400801002004007fd002004008010020040080100200c008010020040080100a003fe801001ff40080100a00400801002004008010020040380100200400801002003fe7feff1febff7feffdffbff7feffdffbff7feffdffbfc7feffdffbfe802ffdffbff7feffdffbff ::
  0x100200400800ff9ff3fe8010020040080100200400801002004008010020040080100200400801001ffbff7ff00200400801002004008010020040080100200400801002004008010020140280100200400801002004008010020040080100200400805002004008010020040080100200400800ffe00400801002004008010020040080500200400801002003ff80500200400801002004008010020040080100200400800ffa00402801002013ff800ffa0040080100200400801001ffc00801002004008010020040280100201400801002004008010020040180100200400801002004007fd0020040080100200400 ::
  0x100200400800ff9ff3fe8010020040080100200400801002004008010020040080100200400801001ffbff7ff00200400801002004008010020040080100200400801002004008010020140280100200400801002004008010020040080100200400805002004008010020040080100200400800ffe00400801002004008010020040080500200400801002003ff80500200400801002004008010020040080100200400800ffa00402801002014007feffa0040080100200400801001ffc00801002004008010020040280100201400801002004008010020040180100200400801002004007fd0020040080100200400 ::
  0x10020040080100a014028010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200400801002004008010020040080100200400801002004007ff00200400801002004007ff0020040080100200400801002004008010020040080100a003ff801001ffc0080100600400801002004008010020040080100200400801002003ff801001ff400801002004008010020040080100200400801002004008030020040080100200400 ::
  0x100200400800ff9ff3fe80100200400801002004008010020040080100200400801002004007feffe0040080100200400801002004008010020040080100200400801002004008010020140280100200400801002004008010020040080100200400804ffe0040080100200400801002004008010020040080100200400800ffe004008050020040080100200400805001ffc00801002004008010020040080100200400800ffa0040280100200c00800ffa004007ff00200400801002004008010020040080100200402801002014008010020040080100200c0080100200400801002004007fd0020040080100200400 ::
  0x100200400800ff9ff3fe80100200400801002004008010020040080100200400801002004007feffe0040080100200400801002004008010020040080100200400801002004008010020140280100200400801002004008010020040080100200400804ffe0040080100200400801002004008010020040080100200400800ffe004008050020040080100200400805001ffc00801002004008010020040080100200400800ffa00402800ffe01400800ffa004007ff00200400801002004008010020040080100200402801002014008010020040080100200c0080100200400801002004007fd0020040080100200400 ::
  0x1001ffbff7feffdffbff801002004008010020040080100200400801002004008010020040080100200c018030020040080100200400801001ffbff7feffe004008010020040080100200c018010020040080100200400801002004008010020040080300200400801002003ff8010020040080100600400801002003ff80100200400803002004008010020040180300200400801002004008010020040080100200400800ffe0040180100200c00800ffe004008010020040080100200bff801002004008010020040180100600c0080100200400801002003ff80100200401801002004007ff0020040080100200400 ::
  0x100200c0180300600c018010020040080100200400800ffdffbff801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004008010020040080100200401801002004007ff00200400801002004007ff0020040080100200400801002003ff801001ffc00801006003ff801001ffc00801006004008010020040080100200401801001ffc00801002003ff800ffdffc0080100200c0080100200400801002003ff801002004008030020040080100200400 ::
  0x100200c0180300600c018010020040080100200400800ffdffbff801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200401801002004008010020040080100200401801002004007ff00200400801002004007ff0020040080100200400801002003ff800ffe00400801006003ff801001ffc00801006004008010020040080100200401801001ffc00801002003ff800ffdffc0080100200c0080100200400801002003ff801002004008030020040080100200400 ::
  0x100200c01803002004007feffdffc008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801002004008010020040080100200400801002004008010020040080100200400800ffe00401801002004008010020040080100200401801002004008010020040080100200400800ffe004008010020040080100200400801002003ff80100200400801002003ff801002003ff801002004008010020040180100200400800ffe00400800ffe004018010020040080100200400801002003ff801002004008010020040080100200400 ::
  0x1001ffbff7feffdffbff8010020040080100200400801002004008010020040080100200400803006004008010020040080100200400801001ffbff7feffe004008010020040080100200c018010020040080100200400801002004008010020040080300600400801002003ff8010020040080100200400801002003ff80100600400803002004008010020040080300200c00801002004008010020040080100200400800ffe0040180100200c00800ffe0040080300200400801002003ff801002004008010020040180100600c0080100200400801001ffc0080100200401801002004007ff0020040080100200400 ::
  0x100200c01803002004007feffdffc008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801002004008010020040080100200400801002004008010020040080100200400800ffe00401801002004008010020040080100200401801002004008010020040080100200400800ffe004008010020040080100200400801002003ff80100200400801002003ff801002003ff8010020040080100200401801002004007ff00200400800ffe004018010020040080100200400801002003ff801002004008010020040080100200400 ::
  0x1001febfd7faff5febfd8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001febfd7faff60040080100200400801002014028010020040080100200400801002004008010020040080500200400801002003fd8010020040080100200400801002003fd80100200400805002004008010020040080500200400801002004008010020040080100200400800ff60040280100201400800ff60040080100200400801002003fd80100200400801002004028030120240180300600c0180300600c0180300600c0480300600c017ff00600c0180300600c01 ::
  0x1001febfd7faff5febfd8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001febfd7faff60040080100200400801002014028010020040080100200400801002004008010020040080500200400801002003fd8010020040080100200400801002003fd80100200400805002004008010020040080500200400801002004008010020040080100200400800ff60040280100201400800ff9ffc0080100200400801002003fd80100200400801002004028030120240180300600c0180300600c0180300600c0480300600c017ff00600c0180300600c01 ::
  0x10020040080100a014028010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff801002004008010020040080100200400801002004007ff0020040080100200400801002004008010020040080100200400801002004007ff00200400801002004007ff0020040080100200400801002004008010020040080100a003fe801001ffc0080100a00400801002004008010020040080100200400801002003ff801001ff400801002004008010020040080100200400801002004008030020040080100200400 ::
  0x1001fe3fc7f8ff9ff3fe8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001febfd7faff60040080100200400801002014028010020040080100200400801002004008010020040080500200400801002003fc8010020040080100200400801002003fd80100200400805002004008010020040080500200400801002004008010020040080100200400800ffa0040280100201400800ffa0040080100200400801001ffbfd801002004008010020040280301601c0180300600c0180300600c0180300600c0480300600c017ff00600c0180300600c01 ::
  0x1001ffbff7feffdffbff8010020040080100200400801002004008010020040080100200400801002004008010020040080100200c01803005ffbff7feffe004008010020040080100200c018010020040080100200400801002004008010020040180300200400801002003ff8010020040080100200400801002003ff80100200400803002004008030020040080300200400801002004008010020040080100200400800ffe0040180100200c00800ffe0040080100200400801002003ff801002004008010020040180100600c008010020040080100200400801001ffc01801002004007ff0020040080100200400 ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801001ffbff8010020040080100200400801002003ff7feffe004007ff00200400801002004017ff0020040080100200400801001ffc01801002004007ff00200400801002004007ff00200400801002004008010020040080100200400801006003ff801001ffc00801006004008010020040080100200401801002003ff801002003ff800ffdffc008010020040080100200400801002003ff801002004008030020040080100600400 ::
  0x100201c0380700a0140280100200400801002004008010020040080100200400801002004008010020040080100600c008010020040080100201c0380700e0040080100200400801001ff3fe801002004008010020040080100200400801002004007fd0020040080100200403801002004008010020040080100200403801002004007fd00200400801002004007fd0020040080100200400801006004008010060040080100a003fe801001ff40080100a00400801002004008010060040380100200400801002003fe7feff1febff7feffdffbff7feffdffbff7fcffdffbfc7feffdffbff802ffdffbff7feffdffbff ::
  0x100200c0180300600c01801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200c018030060040080100200400801001ffbff8010020040080100200400801002003ff7feffe004007ff00200400801002004017ff0020040080100200400801001ffc01801002004007ff00200400801002004007ff00200400801002004008010020040080100200400801006003ff801001ffc00801006004008010020040080100200401801001ffc00801002003ff800ffdffc008010020040080100200400801002003ff801002004008030020040080100600400 ::
  0x100200400800ff9ff3fe80100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff7feffe00400801002004008010020040080100201402801002004008010020040080100200400801002003ff805002004008010020040080100200400801002004008010020040080100200400805002004007ff0020040080500200400801002004008010020040080100200400800ff9ffc0280100201400800ffa004008010020040080100200400801002004008010020040280100201400801002004008010020040080100200c00801002004007fd0020040080100200400 ::
  0x100201c0380700a01402801002004008010020040080100600c01801002004008010020040080100200400801002004008010020040080100201c0380700e0040080100200400801001ff3fe801002004008010020040080100200400801002004007fd0020040080100200403801002004008010020040080100200403801002004007fd00200400801002004007fd0020040080100200400801002004018010020040080100a003fe801001ff40080100a00400801002004008010020040380100200c00801002003fe7feff1febff7feffdff3ff7feffdffbff7feffdffbfc7feffdffbff802ffdffbff7feffdffbff ::
  0x100200400800ff9ff3fe80100200400801002004008010020040080100200400801002004008010020040080100200400801001ffbff7feffe00400801002004008010020040080100201402801002004008010020040080100200400801002003ff805002004008010020040080100200400801002004008010020040080100200400805002004007ff0020040080500200400801002004008010020040080100200400800ff60040280100201400800ffa004008010020040080100200400801002004008010020040280100201400801002004008010020040080100200c00801002004007fd0020040080100200400 ::
  0x100200400800ff9ff3fe801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201402801001ffbff7ff00200400801002004008010020040080500200400801001ffc00801002004008010020040080100200400801001ffc00805002004008010020040080500200400801002004008010020040080100200400800ff9ffc0280100201400800ffa0040080100200400800ffe00400801002004008010020040280100201400801002004008010020040080100200400801002004007fd00200c0080100200400 ::
  0x100200400800ff9ff3fe801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201402801001ffbff7ff00200400801002004008010020040080500200400801001ffc00801002004008010020040080100200400801001ffc00805002004008010020040080500200400801002004008010020040080100200400800ff9ffc0280100201400800ffa00400801002004007ff00200400801002004008010020040280100201400801002004008010020040080100200400801002004007fd00200c0080100200400 ::
  0x100201c0380700a01402801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201c0380700e0040080100200400801001ff3fe801002004008010020040180300600c00801002004007fd0020040080100200403801002004008010020040080100200403801002004007fd00200400801002004007fd0020040080100200400801002004008010020040080100a003fe801001ff40080100a00400801002004008010020040480100200400801002003fe7feff1febff7feffdffbff7feffdffbff7feffdffbfc7feffdffbff802ffdffbff7fcffdffbff ::
  0x100200400800ff9ff3fe80100200400800ffdffbff7ff00200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201402801002004008010020040080100200400801002004008050020040080100200400801002004008010020040080100200400801002003ff805002004008010020040080500200400801002004008010020040080100200400800ffa0040280100201400800ffa00400800ffe003ff80100200400801002004008010020040280100201400801006004008010020040080100200400801002004007fd0020040080100200400 ::
  0x100200400800ff9ff3fe80100200400800ffdffbff7ff00200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100201402801002004008010020040080100200400801002004008050020040080100200400801002004008010020040080100200400801002003ff805002004008010020040080500200400801002004008010020040080100200400800ffa0040280100201400800ffa00400800ffdffc0080100200400801002004008010020040280100201400801006004008010020040080100200400801002004007fd0020040080100200400 ::
  0xd664b4588deda5abba86f6d85a9b9f77b1862845080f2163f4477d5061c8be27a0d65ef3668ed0661fca094105e1746d8ad1da28c2a8b6fda1a4428a30c5f5b67788e95b843d931079e1bd076ee79eabd175f07a0b380698ec5e1c3e8470d63cc3277102a77d0e88adc1a0be8810f11e4b727b9219b83b78eaf81df3fe7270e5bc41d6d0eea0a3c89671d9f8cc771ad9a333846470e63434f71705e1143f85925279335764e0e15b54752efde93b17891998a384884f5ac0c7671ef8a2c3fc786f9a3abb2977161e43ffa7523ea3d7aa4925a255019b7205e4b657e6e4dd4be08e71e5f4b757d50a9f036f86ce315db36 ::
  0x129db5ba972526655c5a90b27e56c61886e7dd83b07f2dedc13b982cfa237c1e86129e1149a714f9de0b606c0fa5e9393754e29d7bd674b029e6bbf760f420ac9987916e483c36d0f8a1dc2e89318a15c2f8a2f89f548096913e1ebc27baf2dc3bce88cfd988af27772425fc197f10f21bc8e848dea48449717082214038daf1e443e392d119f643869ae2a07b398e3269cd47c9baf1dcc4b18eafa5ee3c17a8db1874cb89d1fdeacaa8af1061644f878e727647c77d0a93fb8a8e3079d440587b069c5c4e68aea21c3ff58cdc15ba865b8da9db2ff64adfe1bc9b81b1b62bc1f71ae1e0bc8b830f5a104917951d2a2cca ::
  0x129db73ac72b27657c5e90b27e56c61886e7dd83b07f2dedc13b982cfa237c2086529e1149a714f9de0b606c0fa5e9393754e29d7bd674b029e83c2766f4e0ac9987916e483c36d0f8a1bc2a89318a15c2f8a2f89f548096913e1ebc27baf2dc3bce884fd988af27772425fc1c7f10f21bc8e848dea4844971708a214068daf1e443e3925119f643869ae3207b398db269cd47c9baf25cc4b18eafa5ef3c17a8db1874cb89d20deaca68af1061444f878e827647c77d0a93fb8a8e3079d440887b069c5c4e68aea21c3fb58adb1592855b6da5daafe644dfa1b49a8191b22b41b718e1a0b48a836f560fc907931cea24c9 ::
  0xd6649c558d8d95a9ba46f6d85a9b9f77b1862845080f2163f4477d5061c8be079cd65ef3668ed0661fca094105e1746d8ad1da28c2a8b6fda18c3f89d0b9f5b67788e95b843d931079e3bd476ee79eabd175f07a0b380698ec5e1c3e8470d63cc3277902a77d0e88adc1a0be5810f11e4b727b9219b83b78eaf79df3fb7270e5bc41d6d8eea0a3c89671d1f8cc771ed9a333846470de3434f71705e1143f85925279335764dfe15b58752efdeb3b17891898a384884f5ac0c7671ef8a2c3f9786f9a3abb2977161e4403a7724ea657ba4b25e25d029bd209e53667e8e51d53e48e91e9f53767cf0adf0b7086ee355e337 ::
  0xd6649c558d8d95a9ba46f6d85a9b9f77b1862845080f2163f4477d5061c8be079cd65ef3668ed0661fca094105e1746d8ad1da28c2a8b6fda18c3f89d0b9f5b67788e95b843d931079e3bd476ee79eabd175f07a0b380698ec5e1c3e8470d63cc3277902a77d0e88adc1a0be5810f11e4b727b9219b83b78eaf79df3fb7270e5bc41d6d8eea0a3c89671d1f8cc5722d9a333846470de3434f71705e1143f85925279335764dfe15b58752efdeb3b17891898a384884f5ac0c7671ef8a2c3f9786f9a3abb2977161e4403a7724ea657ba4b25e25d029bd209e53667e8e51d53e48e91e9f53767cf0adf0b7086ee355e337 ::
  0xf460cc07808f85eec007d4f75f23f07e907e0c4148010660ec077fd025f6bf77faf59febe083101a0cc2985d0160942584d08a0cc1883b01e04c0d82500a06be17c6f7de5405826ffdfabf17dcf99f2be57cd03201bd3798f99f241480f05e1841d7dd01a1e44f82cfc5e6bf781f015f83db7dd095e63eb86efc9fd4027a7045e84077aefe6073fd88306a03c407b8f8e0ebe27a505e103de7b3021ff40581d0be17bd37e6fddff3d67fef99fac017db0b9e1beb806ffe31c317b4fd20dbe780cfd20fbf28770adf7c078ab0d62445488d09a0dc3b87102df3bc37d6f31e8bee7f904dfb3d67d0fe9f8bc480af21cdbaa ::
  0xd5e51c69908d65a2b8c6ded6da2b9577317e2745280f23e434537d5059c3be2794d4dec35c8f90561cca693d056134678911d227c208b2fc21fc4d8b10f9eeb617a4ebdc1443949079e2bd676ae71efbd975b0720d384690eb5e2c368470ae37c2677902276d02882d799ebed7f0ec1e6b6c7b9211bf3b78bef99d83fd74f0cdc04216d4ec2083bc9531f1f0cc172ad7a3237a6330ce3434571f0461544785122a80329754d961ab5672af05ea39f78d14986378894f42c1c66722f7a2b40b766fba3aba8963121e33fda8521ab0d8ca612722350d9c326debb77812ea5dfbe792721df6b837f5101f7383894ea967b54 ::
  0x129db5ba972526655c5a90b27e56c61886e7dd83b07f2dedc13b982cfa237c1e86129e1149a714f9de0b606c0fa5e9393754e29d7bd674b029e6bbf760f420ac9987916e483c36d0f8a1dc2e89318a15c2f8a2f89f548096913e1ebc27baf2dc3bce88cfd988af27772425fc197f10f21bc8e848dea48449717082214038daf1e443e392d119f643869ae2a07b398e3269cd47c9baf1dcc4b18eaf9def3c17a8db1874cb89d1fdeacaa8af1061644f878e727647c77d0a93fb8a8e3079d440587b069c5c4e68aea21c3ff58cdc15ba865b8da9db2ff64adfe1bc9b81b1b62bc1f71ae1e0bc8b830f5a104917951d2a2cca ::
  0xd565fc8795cd2d9ab6a6aed2592b8375f1662645681328e494697cd051babe2774d2de734a91105617cae93d0560e45d8651ca26c0e8aaf8a25c598c5149e0b517cceedcc45598d0a9dcbd4762e69fabed76706210390690ec5e9c3084b0762dc127690127bcfc87acd99cbf37c4e41e7b667cd211c93b787afb9ce3fb77f0c5c74256c4e7a033a892b221e6cb772ad22323706030a63232f73302e1e45b84920290313738d0625b486e2f2de637b7950f1813628c0f02c8c4e732f822a42f722fe23cb9a94f0b1e33eda951cabedb0a892921e5219d730df3b9184ef2df0bf3997275f8b89835171fc39f8b8f416fb80 ::
  0x123daab816c127658c8a93127e6046e888eede23ba7f8dc5c0b9f828fc63bc1987b26216c9c71cfd1eeb6f6fcfc5f73b97c0e91e0bfa77b075dcbad750eca1dc9381f0d6273b76b2f7e1dc2388115202c0d884fb1f0c5b935112133da7befa5dc3f98790019a33579d2d653c0383b1961348582ce562b43d7af0322b402856f762d3e190715dfd44d716e3219b6c8ad285d7c7e9acf85d74b08a6ff1e63af7cce6d84ccf8af2b5df4969030ba15c7d856f6a6ac8f75f0ed59bc78ad079ddbcf8c5009cbc586f6f961ac115ccea15aa895d6dbde830866ed42054507a50760640968edda05c5b7c6eae004497550767345d ::
  0xfb214c25860f8def3d97baf85ea3e77e501a03c0c8030860d41c7f9005f3bfd7e0f9dfa3e182affdffc18823009fe4027eb026033f580afce0a415829065f43e4812ffe01414851029f8bfa7ecfce064097f300604bfb7d8fe20140280eff1ff3f47e8ff210c1680af45f3c067e0f81ff3ea805039ffbf87e5011f5401813005fec077d4fa9febeb80705df6c0e7eaf7a053e87aeffe043de7f4ff608c178010221a3d87d8f4e0a3e67b2ff9fabda7fafd9ef3df82cfc21a3fa7f2ff20441d7c101a093ed816fd1fbbf4856ffa1ec47861061ffc2c8410ba04c0482f04609c0287107a00bf882d06e0340582d045f5c0c ::
  0x11edc5bb77491c63fc488cd1de4244c868ee5e33c47f4e6dd0bc7820fbe2ac1784f1fa0ec7674cfb9eab89718fc5f13b378cea9e3be677f02de9bc9780f520ac7384f0fe313d1716fa617c2386d1220dc1f878fb1f7c5d90d0f2163d67caf75d63e186cfe1a933f7a11c646c0d8030d61446b834e7e3243776705a1b400892f66303e98e30ddfa42f706ea209b728a91d5dac5e94cf6dda4868a6fc9f23cf7c4e65a4c9987b195ee48288f0ba11c41856eea57c5f79708572bb18a5061e0bfb869041d5c3e6f6f1e14c0562ee75852e4648e41e5b3f6b8e5611c697ff11a1ac1673ce860746080cf6208c6079f12272c86 ::
  0x1165c5ba571d18e37c5c8cd19e40448858f5dee3d47fce8dd6bbf81cfde27c0f85318a0fc6676cfe9f6ba3760fddfc3d57e4f19ecc007af055e6bc5788f1a16c5f807076153cf71efa615c198550d9fec03850fd1f5c358c10aa0a3ec7d6fddec401855009c03857c51ee34bfd8331260b455818ef6184257e30121e3fe826fb6193eb8af0edff435776ed213ba68711a5e7c52918fbde6474863001ed3c97e0f15afc878771cde84648b306a10c57836faa44c5f7930a597be3869049eabd588cff9dfc3c762fde10c1169ef4d9730e6a0e91f2b61704e1e00c2b7b7029ffc066fce96034367c4f09fec2678b01a44c2e ::
  0xf0e21c2f874f0dddbd278ef05dbbd57cb0860e41e8070de194237f1021e8bf67d4f05f83c285d01e08c3c871016054218290a20ec0883efe20dc21849071f7bc37e8f95ec41b881031f3bee7caf71fbbf57c702a063d677cf8df6c1281b03612c0a7c900a2bc5c82eef9dcbfd7f4f79f7bca7e90b9eb3e583afe1f04017cb045ea40d78cf82023e48730c1f8c437aef0a123ce753046123b97b300e0941d8190ba313ad7bcf0e0bbbe7a6fadf63d57d9069d33ca83cfb247c207b2fca0f40d7beff215bde87f051f53f98ed0aa41c968e50ea0c4658a70fdfabd5816fa5f7bf787f0d5fcbd580d071fe3d783cfa1cabca ::
  0xfb214c25860f8def3d97baf85ea3e77e501202c0a7ff07e0d41c7f4ffdf1bfd7e0f9dfa3e182affdffc18823001fd4027eb026043f780efd60a417829065f43e48170060241284d021f8bfa7ecfd6054077ef00604bf97d4fda0040280eff2003f47e8ff20fc1680af45f2c067e0f79ff3ea80103a00bf87e5011f5401817005fdc057d4fa1febeb80b05df6c0e7eaf7a053e87aeffe043dc7f4fee07c177fd01a1a3d67d8f4e0a3e67b2ff9fabda7fafd9ef3df828fba1a3f87eefea0441b7c1022093ed816fd1fbbf485b0021fc4986507200c308450c205c0683704e09c0487508200bfc8310760540783504df6c0e ::
  0xea23dc65900e55c4395730e65bdbb27a30aa11c3080917e29c467e1019d4bf27aae71efb9789f01a06c5f89b0220242680b0de123f984efa21d443881105e539c810fadf34328eb055eabeb7aef2e044017ad0260b3cc73cf4df6c0e82b00a10bf77acffa3e471834df9c9c087b6ea5f6bab7e50fdeebda801001dd4027f7045e8c17756efdfdbc287b13de8c5379ce5618bac6dd036193857a4ffa13c398190ce53b76786dee1ab9c736fa5f13a07d1029bab9c87af566841179cfb213c3575f01a1e3c188effdf03ec9630926ecf696b16e0cca58fd21e033e3865016083fe92d195febd8857132083eb895041c43e9 ::
  0x10b1f6c01805076103fd82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe5ff3fb7e9015f942083f0861c3fa7d4ff204c0c8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e2820fe1e2bb07d702e17c0e7dcfe20942081cf6a1ac1479104202401862fae17bfb849011fbc01782fa5f9bc2843069f141885afa5f142284cfce00bfd7e0f39eb426815016014287fb05a03bfa826f4a1c40f7f5001d03ce847019f341b7f5041f240b78af5206bf676af31e0bb7784f89f3bcc79cff20fc4083b0e619c10814fc205c3083d02e0a43d8050f633c58 ::
  0xf520a4007fef95f14057def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e01c0681aff2073e07c2f7de440682d011fabf27dcf9df33e77d302e00bd57a0fa9f441680f0621741e7dd0221dc5082afd5e8bf3825021f73e07e5099e5bec870fc1fe40079f055e8c057b4ff204bff87f05e05c3e7baf9a0f3e87a705e0f3de7b5035ffc038210ca153da7ecff5ff3d6806fa9fbc067db0c1e43f180d002304327bafea0d3e680cfc20e3f58770b1f9c088970ce1ec4987d07a0cc34865011f0bc07c6f1de6bef7ed041fabd07c8fd5f63c37fcf0dccba8 ::
  0xf520a4007fef95f14057def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e01c0681aff2073e07c2f7de440682d011fabf27dcf9df33e77d302e00bd57a0fa9f441680f0621741e7dd0221dc5082afd5e8bf3825021f73e07e5099e5bec870fc1fe40079f055e8c057b4ff204bff87f05606c3e7baf9a0f3e87a705e0f3de7b5035ffc038210ca153da7ecff5ff3d6806fa9fbc067db0c1e43f180d002304327bafea0d3e680cfc20e3f58770b1f9c088970ce1ec4987d07a0cc34865011f0bc07c6f1de6bef7ed041fabd07c8fd5f63c37fcf0dccba8 ::
  0xf52083fc7f6f8df04037def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01dffc02812fe2073e07bef75e340682d011fbbf47dcf9df33e77d302e00bd57a0fa9f441680f0621841e7e10221ec5282efd5e8bef825021f73e07e5099e4bec874fc1fe3fc79b055e8c057b8ff205bff87f05e06c3e7bef9a0f3e87a705e0f3de7b5035ffc038210ca163da7ecfedff3d8806fa9fcc067db0b9e43f180d002314347bafea0d3e280cfc20e3f587b0b9f9c0a89b0e620c4b8810820dc36869011f0bc07c6f1de6bf37ed041fbbd07c4fd5f63c37fcf0dcbba6 ::
  0x10b1f8c0580d07e113ff82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe6013ff7f1025f942084308e1d3fa7d4ff203c0a8250660d41982efd5ffc2b86105a0c3ea7f2fa1e83e281cfe1e1bae7d302e17c127dcfe20942081cf6a1bc1478d04202405866fae17bfb845011fac0177efa5f9bc283f069f141885afa5f142284cfce00bfd7e0f39ea42681501e014267fb05a02bfa826f521c40f7f5001cf3cc847019f341f7f5041f240b786f4a06bf4766f19debb5780f81f2bca798ff20fc4083b0e619c0c814fc204c3084102e0a43d8050f634c5a ::
  0x10b1f8c0580d07e113ff82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe6013ff7f1025f942084308e1d3fa7d4ff203c0a8250660d41982efd5ffc2b86105a0c3ea7f2fa1e83e281cfe1e1bae7d302e17c127dcfe20942081cf6a1bc1478d04202405866fae17bfb845011fabff782fa5f9bc283f069f141885afa5f142284cfce00bfd7e0f39ea42681501e014267fb05a02bfa826f521c40f7f5001cf3cc847019f341f7f5041f240b786f4a06bf4766f19debb5780f81f2bca798ff20fc4083b0e619c0c814fc204c3084102e0a43d8050f634c5a ::
  0x10b1f840480b07e113ff82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe600bfe7ef021f942084308e1d3fa7d4ff203c0a8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e281cfe1e1bae7d702e17c117dcfe20942081cf6a1bc1478d04202404866fae17bfb845011fac01782fa5f9bc283f069f141885afa5f142284cfce00bfd7e0f39ea42681501e014267fb05a02bfa826f521c40f7f5001cf3ce847019f341e7f5041f240b786f5206bf4766f1ddebb5780f81f2bca798ff20fc4083b0e619c0d814fc204c3084102e0a43d8050f634c58 ::
  0xf5208bfd7f8f8df04037def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e00403814fe6073e07bef75e340682d011fbbf47dcf9df33e77d302e00bd57a0fa9f441680f0621741e7e10221ec5282afd5e8bf0825021f73e07e5099e4bec874fc1fe3fd79b055e8c057b8ff204bff87f05e06c3e7bef9a0f3e87a705e0f3de7b5035ffc038210ca163da7ecfedff3d8806fa9fcc067db0b9e43f180d002314327bafea0d3e380cfc20e3f587b0b1f9c0a89b0e220c4b8810820dc36869011f0bc07c6f1de6bf27ed041fbbd07c4fd5f63c37fcf0dcbba8 ::
  0xf5208bfd7f8f8df04037def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e00403814fe6073e07bef75e340682d011fbbf47dcf9df33e77d302e00bd57a0fa9f441680f0621741e7e10221ec5282afd5e8bf0825021f73e07e5099e4bec874fc1fe3fd79b055e8c057b8fea05bff87f05e06c3e7bef9a0f3e87a705e0f3de7b5035ffc038210ca163da7ecfedff3d8806fa9fcc067db0b9e43f180d002314327bafea0d3e380cfc20e3f587b0b1f9c0a89b0e220c4b8810820dc36869011f0bc07c6f1de6bf27ed041fbbd07c4fd5f63c37fcf0dcbba8 ::
  0x10b1f6c01805076103fd82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe5ff3fb7e9015f942083f0861c3fa7d4ff204c0c8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e2820fe1e2bb07d702e17c0e7dcfe20942081cf6a1ac1479104202401862fae17bf9849011fbc01782fa5fabc2843069f141885afa5f142284cfce00bfd7e0f39eb426815016014287fb05a03bfa826f4a1c40f7f5001d03ce847019f341b7f5041f240b78af5206bf676af31e0bb7784f89f3bcc79cff20fc4083b0e619c10814fc205c3083d02e0a43d8050f633c58 ::
  0xf520a4007fef95f14057def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e01c0681aff2073e07c2f7de440682d011fabf27dcf9df33e77d302e00bd57a0fa9f441680f0621741e7dd0221dc5082afd5e8bf3825021f73e07e5099e5bec870fc1fe40079f055e8c077b0ff204bff87f05e05c3e7baf9a0f3e87a705e0f3de7b5035ffc038210ca153da7ecff5ff3d6806fa9fbc067db0c1e43f180d002304327bafea0d3e680cfc20e3f58770b1f9c088970ce1ec4987d07a0cc34865011f0bc07c6f1de6bef7ed041fabd07c8fd5f63c37fcf0dccba8 ::
  0xf5209bff7fcf95f14057def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e01405818fee073e27c2f7de440682d011fabf27dcf9df33e77d302e00bd57a0fa9f441680f0621741e7dd0221dc5082afd5e8bf2825021f73e07e5099e5bec870fc1fe3ff79f055e8c077b4ff205bff87f05e05c3e7baf9a0f3e87a705e0f3de7b9035ffc038210ca153da7ecff5ff3d6806fa9fbc067db0c1e43f180d002304327bafea0d3e580cfca0e3f58770b1f9c088970d21ec4987d07a0cc34865011f0bc07c6f1de6bf07ed039fabd07c8fd5f63c37fcf0dccba8 ::
  0x10b1f7402807076103fd82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe5ffbfc7eb019f941e83f0861c3fa7d4ff204c0c8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e2820fe1e2bb07d702e17c0f7dcfe20942081cf6a1ac1479104201402862fae17bf9849011fac01782fa5fabc2843069f141885afa5f1422848fce00bfd7e0f39eb426815016014287fb05a03bfa826f4a1c40f7f5001d03ce847019f341c7f5039f240b78af5206bf676af2de0bb7784f89f3bcc79cff20fc4083b0e619c0f814fca05c3083d02e0a43d8050f633c58 ::
  0x10b1f7402807076103fd82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe5ffbfc7eb019f941e83f0861c3fa7d4ff204c0c8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e2820fe1e2bb07d702e17c0f7dcfe20942081cf6a1ac1479103a02402862fae17bf9849011fac01782fa5fabc2843069f141885afa5f1422848fce00bfd7e0f39eb426815016014287fb05a03bfa826f4a1c40f7f5001d03ce847019f341c7f5039f240b78af5206bf676af2de0bb7784f89f3bcc79cff20fc4083b0e619c0f814fca05c3083d02e0a43d8050f633c58 ::
  0xf52093fe7faf8df04037def85f43f37e90820cc148070560c4027f9025f7bf77f8f65ff3e383302e0cc2685b0220b42685308e0c41983b01e00c04816fea073e07c2f7de440682d011fbbf47dcf9df33e77d302e00bd57a0fa9f441680f0621741e7e10221ec5282afd5e8bf1825021f73e07e5099e5bec870fc1fe3fe79f055e8c057b8ff204bff87f05e06c3e7bef9a0f3e87a705e0f3de7b5035ffc038210ca163da7ecfedff3d8806fa9fcc067db0b9e43f180d002314327bafea0d3e480cfc20e3f587b0b1f9c0a8970d61fc4987d07a0cc34865011f0bc07c6f1de6bf17ed041fabd07c4fd5f63c37fcf0dcbba8 ::
  0x10b1f7c0380907e113ff82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe6003fd7ed01df942083f0861c3fa7d4ff203c0a8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e281cfe1e1bae7d702e17c107dcfe20942081cf6a1ac1478d04202403862fae17bfb845011fbc01782fa5f9bc283f069f141885afa5f142284cfce00bfd7e0f39ea42681501e014267fb05a02bfa826f521c40f7f5001cf3ce847019f341d7f5041f240b786f5206bf476af29dfbb7784f89f3bcc79cff20fc4083b0e619c0e814fc205c3084102e0a43d8050f634c58 ::
  0x10b1f7c0380907e113ff82307e0c40d818f81f3bec7fafadf43fe808fde08c0980909e0141d7cefd5f3bda7a6fe1f53da7aef75f43e77c6fe6003fd7ed01df942083f0861c3fa7d4ff203c0a8250660d41982efd5ffc2b86105a0c3ea7f2fa1e93e281cfe1e1bae7d702e17c107dcfe20942081cf6a1ac1279104202403862fae17bfb845011fbc01782fa5f9bc283f069f141885afa5f142284cfce00bfd7e0f39ea42681501e014267fb05a02bfa826f521c40f7f5001cf3ce847019f341d7f5041f240b786f5206bf476af29dfbb7784f89f3bcc79cff20fc4083b0e619c0e814fc205c3084102e0a43d8050f634c58 ::
  0xfb21442485ef85ee3d77baf85ea3e77e501a03c0c80307e0d41c7f4ffdf2bfd7e0f9dfa3e182affdffc18823009fe4027eb026043f780efd609c14827061f43e4812ffe0141284d021f9bfc7ecfd6064097f300604bf97d4fda0040280eff2003f47ecff20fc1680af45f3c057e0f79ff3ea801039ffbf87e5011f5400813005fec077d8fa1febeb80b05df6c0e7eef7a053e87aeffe043dc7f4ff607c177fd0221a3d87d8f460b3e87b2ff9fbbda7fafd1ef3df828fc21a3fa7f2ff20441a7c101a093ed816fd1fbbf6859002204488630660042f8430be0540583104a0940487307e013fb82b07203c06833049f640d ::
  0xf8a17c27864f75ec3db7b6f6de83e37dd03a05c1080308e0f41a7f5005f0bfb7e0f75fa3db83b00e02c2283700a0040c80304e063fb81afde0c41b83506df63dc806fe5fc412855021f7bf67e4fb6024017e300603bef7bcfc1fd40480f002053fc7dd00215c26812f45ecc067e4f81fc3e27f9059fabf27fd001f34037ff01df7c077c0fa1febe982706df7c1c7daf62093e279b00e083d47e0ffe06c158090421e3ce7d4f4e093da7b6fe9f9bdc7f3011e83db830fc2244047defe2074177c500a0b3e982eff9fabf687d026264588830860443b85b0c6013f7829012043fd86f096003f382707203bfc837021ec3fb ::
  0xe6e25c23858e9dcebd6770e95d13ce7b90f61942e80912623c217e9045e2bed7cee79f7ba888904a15c5d8c503e1144988113219c22872ffe09c1b84d039ffba97a2f0dce41f8a7045f1be77a8f19eebdd79d05205bad724f41eb42a82b09e294277b902a484ab858eddc7be7822fadee3ad7d114dcf3d58aefa1f13fa76309dd440f756f7e083e98eb10a00c7e778eae1fbba70509e2139c76f04a0841f83d18643b8d7aef06093a07b6f59f5bdf7b3119babbf842fae73c53770fc21bbe97d0fb223bd68f3105efc0b9771965f4d895116218c939050f5eab957d2eb1ddbee85d0fdf83a47c1031f2b9a82ee9997b70 ::
  0x1051eb3da79f0761142784707e1641981cff1fdbf6802f85f33e480d0060dc038210660641f7d700600be87df002033fe816fddfc4097f302df5be87d6f9a0c41c7ef005ff3ee7b4fe207c0681502dfb3f9812ffdfbc0782d02a003fe7f30120040c819011f0bea7f70be0dbf982108a01416800fca00c0881cff20b3fe7eeffe02bfb82d06201c157f6fa609bf2817089fb418853005fc42480d015f8be9804fe9e642a8290b5f641a84f00a05c2680702a114217d9049e6408813019fc3e4840fe9f74137eb03204c0c7a7005e0bb779cf91ffbd07bcf41fabfa7cafb5f6bfd78cf81fec047d0f8dfb3f97ccfb609bf2 ::
  0xdba52474926da5ab3876e6d9da539777913a20c4a80f2263e4587d5045c5be7790d95eb3678e704614c9490f0420c45085b1862140f892fa621c508af121e836c7cef0dd2444945081e1bd877cea5f93eb7770560db9d6c4ee9eb42a8430722941277d01268cd886ad6daabf97d4e91eb37c7cd1c1cfbc0878fc1d740078b0a5cdc1f6f0eba03bb79071cdebc9e746d9a2b3866570962b35074d02617c4b83d1ba79338758d8e1e36271af41e9b947a30e19437b89cf32ab44674af8a24426750fe2343ab9230a9e6bf0a35182a056ca2722e1a4f598f285f439d83cf39f03ee94720df939b827129fcba889af418338b ::
  0x1249afb8f6e125e5547991b2665b469888ec9dfbb67f2dddc23a882cfbe3ac1987126e1549971afbdebb6c6f2fc1f43b07a6e7ddf3f176f05de03b3758eee184948330f62e3bc6bcf821ec2888515e0741588afadf2c6393d11a153d67bef91d73ee884ff197b2879729655c0a82917215484834e4230c4078904229403876f5e32be1911149fcc496fae3614b628bb269d547a9aaf6dd54b08b4fdde8bb57c4e49874c88a9275e249e8e70c216c6c85ef226c4857650d1553ba8b7079dc3dd8b1021cc4556def5a19c105cae715fa935d8dd1e5b0a670d7a0bc627c30c60fc0e6b8df206c647d8ed6034577650be7cc74 ::
  0x1249afb8f6e125e5547991b2665b469888ec9dfbb67f2dddc23a882cfbe3ac1987126e1549971afbdebb6c6f2fc1f43b07a6e7ddf3f176f05de03b3758eee184948330f62e3bc6bcf821ec2888515e0741588afadf2c6393d11a153d67bef91d73ee884ff197b2879729655c0882d17215484834e4230c4078904229403876f5e32be1911149fcc496fae3614b628bb269d547a9aaf6dd54b08b4fdde8bb57c4e49874c88a9275e249e8e70c216c6c85ef226c4857650d1553ba8b7079dc3dd8b1021cc4556def5a19c105cae715fa935d8dd1e5b0a670d7a0bc627c30c60fc0e6b8df206c647d8ed6034577650be7cc74 ::
  0xdba50c71920d95a93836e6d9da539777913a20c4a80f2263e4587d5045c5be7790d95eb3678e704614c9490f0420c45085b1862140f892fa62044d8a9115e736c7cef0dd2444945081e3bdc77cea5f93eb7770560db9d6c4ee9eb42a8430722941278501268cd886ad65aabf67d4e91eb37c7cd1c1cfbc0874fc1d73fd78b0a5cdc1f6f8eba03bb79071cdebc9e74ed9a2b3866530962b35074d02617c4b83d1ba79338758d7e1e366716f41ebb947a30d19437b89cf32ab44674af8a2442374cfe2343ab9230a9e6bf4a37192a2d6da292321acf6991289f4b9e83ef3df0bf294d211f9b9c82112dfd3a989cf4583b8c ::
  0x1249aeb8d6dd2565447791b2665b469888ec9dfbb67f2dddc23a882cfbe3ac1987126e1549971afbdebb6c6f2fc1f43b07a6e7ddf3f176f05ddf3b1754ee6194948330f62e3bc6bcf821fc2a88515e0741588afadf2c6393d11a153d67bef91d73ee888ff197b2879729655c0882d17215484834e4230c4078d04229401876f5e32be1915149fcc496fae3614b628bf269d547a9aef6dd54b08b4fdde8bb57c4e49874c88a926de24a08eb0c217c6c85ef1a6c4857650d1553ba8b7079dc3db8b5021cc4556def5a19c125cae7960a935d8dd1e5b0a670d7a0bc627c30c60fc106b4df206c647d4ed6034577650be7cc74 ::
  0xdba50c71920d95a93836e6d9da539777913a20c4a80f2263e4587d5045c5be7790d95eb3678e704614c9490f0420c45085b1862140f892fa62044d8a9115e736c7cef0dd2444945081e3bdc77cea5f93eb7770560db9d6c4ee9eb42a8430722941278501268cd886ad6da9bf67d4e91eb37c7cd1c1cfbc0874fc1d73fd78b0a5cdc1f6f8eba03bb79071cdebc9e74ed9a2b3866530962b35074d02617c4b83d1ba79338758d7e1e366716f41ebb947a30d19437b89cf32ab44674af8a2442374cfe2343ab9230a9e6bf4a37192a2d6da292321acf6991289f4b9e83ef3df0bf294d211f9b9c82112dfd3a989cf4583b8c ::
  0x1261c03ba74d2324dc4f8e923a4c455878e99db3b87f2e2dc8bc5826fa230c1c85725e0f48a72cf9de2b706dcfa9e9b9b75ce51db3d7759021ebbcb778f6e0748a87915a44bc96eef8e1842588716a1542d892f95f747694711e1c3c77c4f3dc7bce876fd592b067811f65641c7ed0c21a47f840e164444371d0821d4058d4f2a3f3e79070edf6c2f6b4e5e04b498c9221d1c6e98ef2dd149e8d8fa1f0bcb7aeddd944b488b1c1ee4968930ee11c41870e966ac6b78b0915138f8cf069d840c867069cc4466a4eaa193f95c8dd96b2ae5f2de5dcb1a672e4a1bc938271aa2b41c742e5a0ac84840f7e10c897a91c2974c1 ::
  0x116dd73d078914a2e4308951622fc3584af35eabd67faeddddbd8816fc61dc1183716e0a455782fcdeebaa752fcdf3bc67a6f05eabea7a101df23dd7a8f9a05c538430ca27bde75afbe104198510d60bc19856fb9f9c458c30aa10bdd7d8f89df3e684afedbeb6c7b51423340d7f50820ec4d828ede27c2877f04a11401878f8a24bf18a3095fa41e740f0204b9487d151e4c448eef85e445f87efd1f63dd7d2ebdbe46f857111f4c5c85f0920c42c842f2e3fc447bb06197bbf87b041e8402841039dfc2b734f420fc006aaec9a73316c2eb5ec375710ee60ec5480f0ea17411784efe06c4d81cfaa09c517c91065946f ::
  0x1165cc3b273d17a354508b71823a442854f45ecbd27f4eadda3c881afda24c1084d17a0dc5f76efd9f5ba7762fd5f8bd27d2f15ecbfa7a9041e93cb790f4211c5b81508217bd4730faa134168530d602c09854fd1f743a8c30ae0c3e97d8fc9e9bf984eff5c23837c71b6344018270f60c45081cefa1ac267cf0221b3fe838fa21cbeb8a50ca0042f76ceea0fba586f185e644c90cfb5e646e866fedf03d17def01b5c7d869199ec46089b06e0dc4a838f8e4245579908599bdc86d041ebbe287b009e1c3575cfbe0f40c6acf359db1f6b2eb5f1b6b70ee5e05c347d305e0640a722eb60443a7dcf320042e79704e4743b ::
  0xe9629430878eb9d23d076cea1d0bcb7b70d616c2c80b12622c287eb03de2bef7cae95f63ab87f03610c568af0360cc3a85b0fe16c18864fee0e423859069fabad7bef39d8c228a7045f03e77b0f2df4be77ab04a06bbb73ef59efc2382907a2141c7b701641c9484cec1cd3f380cf81f1bb37d9125d8bd8882fb9ef3ff789079dbc1175ef6e063e28c5101fbc6c784eb21bbbc71307e1c3a17830320a42382f146423917aaef20cba47a2f71f43d47bf0d5c0bbc846faa69c41786fc2183fe7c0fca20bd58cd0c1f0c0095513658cce93d14213c8a8ef119f13ab7f0f15e7bee87b101f93b27e3055f63ae836ef9a6b90 ::
  0x1211bd3a872120247c598ef21a4cc56872ee1e23c07f4e35cb3bb826fbe30c1985d22210c8273cfc1eab7f708fc1f1bb1794e99e13e977903de6bc1770f2e0f48084710231bc96f8f9a1a42487513a0c41d880fadf5c5f91f0fa15bd37c4f75d63e5872ff5a033179b21a4d40c80b10614c74834e623343976d05a1f40088cf62323e98f1109fac36700e7e0bb6c8af215d9468970f6dd84958b0fcdefbc57c2e5198cac88d1e1eac8a8af0c21345385aefe5f4707890a5663b28ad069debf0881039d14446e8f2e16c07604e69762c161ce09e4b29696e0e0f4687ed10217c1470ee4e07c64802f3a07c6179111679c84 ::
  0x110de2bdb7a310a2542c86f1022442a838f5df0bde7f8f25e63e0812fe218c0c82911207c3f79afd9f4bbd782fe5f8bd67c2f45f0bf27b9011f4be27befae05c3f82107a17be8784fda0b41083b09e08c13848fd9fb43489708e0d3eb7e4fb9e9bef836fedd239b7cf0f62840a80707e0a43a820f3218c1e7b302a10403844faa1bbf3875079fe41b778f4205bb38530fdeb4348b4fadeb44a85afe5f93e57e2f29cec558410f1f744484f06607c2482cf76304357c5045b3bd885d041efc0183b019e9c21774f8e0b400702f1dbb366710f11f2396750f12094377f90920dc08790f2a04c2f806f9e01c317c108a3bc44 ::
  0x1125cebaf72f16a3345c8af15a38442850f75f1bd87f8ebddd3c481aff224c0c84914a0dc5777afe9fabb1782fe5febe27faf4df1c087c1051e8bca796f2e16c537f104209bd8740fc2114108430adfbbfd844fe9f742a8a3096083f37dcff9f3c09843005cd3a57d71b62d3fc83f12608446818f320dc208070021d401804fc213bed8890da034357a0f0213bbd84f16deb4468f0fddec46684b005f13cf7eef59bac738651c1ea4528ab0460bc52824fee3945579908daabf4851041f0bd588afe9e6c3379100e0d4106dcf81a3b336d2ed5f6b7772ee3dfdc167aafe5f83ff702eae0141e7b8f01f940e782fc63040f ::
  0xef61ec27862f01dc3d6792f01dc3d67c909e0fc228090de1a4207ef021e7bf47d8ef1f8bc186702a0bc4387f01e07c2a83f0be0fc0e848ff20bc1e843055fabc17e0f89e8c1887d029f43ee7c6f65f8bef7bd02a053ce76ef7df441581d04a16c117c70162e465832f0dd93f87faf85f63c67e10d1e7be284efd9f03fd7bd059e5c0d788f8a023e58890c1fac4d7aaf06153cc74d056153b67a701e0741b8230da31bab7c0f1a0a3ba7b2f9df7bdc7d5095d03cb83cfbe4cc287a4fca11c017c6fea16bdf88d075f53fe8fd0da43c998ef0ee0dc698af0edf6bc8806f6df23f786f0d5fb3d07fd061fd3ce83af75c43bb ::
  0xec618410828f01dc3ec7a4f01e1bdf7cf0ce14c248070c619c127ef035ebbf17e6eddfc3c386303e12c4689b0360fc3c8730ee14c228610160541183500a04bc17aaf31d5c1086701df63ed7c0f55eebdd7af04a03bb9752f61ecc23821092244267cb02636c88848f59d43eb828fe9f2bc37d1105d6bde89efa9f83fb775081dac0b77efb6073f48c90c204c66794f1a19bce74b08e1a3b978704a0241182f1462f3af7cef7203bb87def71f93f47c30fdcbbd6822fda58c4978afd2163e07f0fb21abe78c50f9f3c0c91d15644c9a8f910214c6c8c3081ec3a37c4ecddebee8230a9f93b87baffdf43a681aeb1abb80 ::
  0x1161dcbdb7a313a2bc278811422a42f844f29ea3d67f6efde0be1816fca1bc1082f15e0844e788fc5eebae758fc9f1bc3798f01ea3e579d009f53e27b2fba0244e8490ca28be376afc60e41784f0d20e41d856fbdfb4468bf0a6113dd7dcf85ddbe0846fe5c1b6e7b510e324117ed0620f447828ee6284277750520f402880f82263f189b07dfac19738f1601b95879131e4c3e8e2f7de445a880fc1f8be37ceeb5c446684b0e9f745884b08e0ac21844f163dc3b7c30499b3bb87b039e940b833041e2426734f2a0e3fb6bcebdad3426d6ed5ebb7e71ef1a11c598231121c4137a2f1a07c4e82cfc60ac557d512259477 ::
  0xea224426860ed1d5bdb780ec1d63d17bd0da1642a80b1061fc1f7eb039e4bf07d2ea5f83b287903e11c528a903a0ec3d8691021641b864ffa0bc1f85104dfe3b27b8f39d7c1d89703df13e77b2f31f23e37ab046053ba742f5def42382507e22c207b701e3ec9284cef5ce3f0814fa1f13b97d511dd83d988cfb1f13ff781081da40f762f8605be78c90edfec6b784ed21bbc271f0861c3a678104207c1d83314e3c39a7b6f22093a67b6f75f4bdf7bd0f5c2bc583efba65445786fca173f67cefc21e3da8cd0d9f2403945142524be92b12e14c828e30e9eeba77deef1e43ec85f0e9f8bb27d903df5bab82cee1a7389 ::
  0xea224426860ed1d5bdb780ec1d63d17bd0da1642a80b1061fc1f7eb039e4bf07d2ea5f83b287903e11c528a903a0ec3d8691021641b864ffa0bc1f85104dfe3b27b8f39d7c1d89703df13e77b2f31f23e37ab046053ba742f5def42382507e22c207b701e3ec9284cef5ce3f0814fa1f13b77d911dd83d988cfb1f13ff781081da40f762f8605be78c90edfec6b784ed21bbc271f0861c3a678104207c1d83314e3c39a7b6f22093a67b6f75f4bdf7bd0f5c2bc583efba65445786fca173f67cefc21e3da8cd0d9f2403945142524be92b12e14c828e30e9eeba77deef1e43ec85f0e9f8bb27d903df5bab82cee1a7389 ::
  0xea22342485cec9d4bd9780ec1d63d17bd0da1642a80b1061fc1f7eb039e4bf07d2eadf93b487903e11c528a903a0ec3d8691021641b864ffa0ac1d84d045fe3b27b8f39d7c1d89703df23e97b2f31f23e37ab046053ba742f5def42382507e22c207bb01e3ec9284cef5ce3ee814fa1f13b97d911dd83d988cfb1f13fd781081da40f766f8605be78c90edffc6b788ed21bbc271f0861c3a678104207c1d83314e3c39a7b6f1a093a87b6f75f5bdf7bd0edc2bc583efba65445786fca173f47cefc21e3dc8cd0d9f240594514a534be92b12e14c828e30e1eeba77deef1e43ee85f0e9f8bb27d503df5bab82cee1a7389 ::
  0x1161ddbdd7a71422cc298811422a42f844f29ea3d67f6efde0be1816fca1bc1082f1560744c788fc5eebae758fc9f1bc3798f01ea3e579d009f63e47b6fc20244e8490ca28be376afc60d41584f0d20e41d856fbdfb4468bf0a6113dd7dcf85ddbe0842fe5c1b6e7b510e324137ed0620e447828ee6284277750520f404880f82263f189707dfac19738f1600b95875131e4c3e8e2f7de445a880fc1f8be37ceeb5c446684b0f1f745684b08e09c21844f1e3dc3b7c30499b3bb87b039e940d833041e2424734f2a0e3f96bceb5ac3426d6ed5ebb7e71ef2211c598231121c4117a2f1a07c4e830fc60ac557d512259477 ::
  0x1161ddbdd7a71422cc298811422a42f844f29ea3d67f6efde0be1816fca1bc1082f1560744c788fc5eebae758fc9f1bc3798f01ea3e579d009f63e47b6fc20244e8490ca28be376afc60d41584f0d20e41d856fbdfb4468bf0a6113dd7dcf85ddbe0842fe5c1b6e7b510e324137ed05a0f447828ee6284277750520f404880f82263f189707dfac19738f1600b95875131e4c3e8e2f7de445a880fc1f8be37ceeb5c446684b0f1f745684b08e09c21844f1e3dc3b7c30499b3bb87b039e940d833041e2424734f2a0e3f96bceb5ac3426d6ed5ebb7e71ef2211c598231121c4117a2f1a07c4e830fc60ac557d512259477 ::
  0xe5e354488b4e59c43b0742e59c33b87a50e617c348091762b43a7e7031d8bee7b8e51f2b9789b02a0fc678bf02e09c3a84b11618c1086cfd2164358750b1f2b9b7d4f49ddc2c8d1049ed3e67a6f0df7beb799042093b471af2dee41f82d06220c137ab00e4949b84ee4dc33f77eaf1df13a27d5139dbbd2866fc9e53fe7a5071d9c15744f2a043d18c9141f3c7377ee5e1e3aa6dd0761f38a77701e0e42f82b14252b75790e621239676af65f1bba7bd0adb43a5860f8678c38778fa219c0c796fe224bc78d5095ed3fa99914671cff98719615cad91f1adf7bb6822f5df13f48d316dfb3ba80d0c1fe3bc86ef5da63a3 ::
  0xf361741c844f41e53e47aef41e63e27d907e0cc1a8050a6144187f3019eebf67e4f31fabd184701a09c3186301606c2083308e0cc0e838ffa09417835041fdbd37dcf91eac10855019f83f47d6f8df8bef7c902a043d678ef95f541381904a13c0f7db00e2345182af55e23fb806fb5f83d47e50a1eabe884afd9f74007c1041eac0b7a8faa043ef871091fcc3d7bef46103da77d046103ca7bb016044138170b224bc17d0f62063ce7cefadfabe87dd075dc3d9824fd63ac247b8fd20dbfc7defea12be987106df74028c30b2334748b50ba0b4508890a1f83d17fcf81f2bf5845091fcbd97ef035fcbd3828f71cfbc2 ::
  0x12bda2b7f6b72d26548c94d2da6ac7989ee8dd9baa7f2d85b7b9c832fae43c1f8832de184b36f2fade6b526befb5f0b9e78ae2dd8bea751065daba673aec61acad84713239bb268af6e2142b89d19e0ac1d8a6f99f0c7997b1521abcd7b4f71cd3e6892fed83afc7813026640c82d19a19c9d840dee3cc4c76705a2f402898f3a3dbdd93b175fb4526c0dea16b428d92d9ccc909f6f4dcc4cd8dafd1e63ab7b6ded734ed8c32d9decb69070f21847c872eee7fc9c74f0f135ba78df091d53dd8c9031c2c636a4f221ec0c55ce1141a50574d61deade622d1a0f4797c110615c1368ad9a0847a7e6eb60546e74f10296c94 ::
  0x11edc9bbf75f1d2414488c51d23fc49862edde2bc47f6e75d0bca81efbe29c158471f60d473752fbde9b88716fc5f0bb0786ea5e2be277901decbce78af6e08c6f85310232bd4722fb61542186d1260fc2387afa9f7c5f90f0fa17bd77d0f71d43dc866fddaab4079d1aa474128010c213c6b838e7e32c3675f05a1a404894f6231be78df0d5f842c6f8ea208b6e8a51c1dac5e946f5dd94838aafc9f33d17c2e5da7497877191efc7c8870c21043a85aee658c5c79f07973bad8a7069e040585d041d5c3d6f4f0a14c0062ee55842e964ee45e53416bce6e12c6e8071321e41474ce9607c5f818f6a08c657a112e7348d ::
  0xd5a57c7592ad519fb7f6c2d419ab8e76b16a2645280d2664645d7d3055c0be1784d41e9b549010521aca793d05a11c638811d2274198acfa6214508b7119e935c7aeec1c3c4b965091e03d6768e71f43e176106e0eb89692ec1e5c3784d0a63441d7770167a503882d299e3ef7e6e95e6b687c5211c13b78a8fa1d63fb75d0c9c34216d0ea207bb6941205eccbc72ad46323766210b63433d72903e18c5184f22287b1e748d621eb5270ef11e938d78f1258536c8a4f1ec545e728f822ac1974cfca3d3a495d0f5e2bf9a91206b75a1a7529221d179d32adef382828ed9e6bed95323df7b82807121f7b8b89cecd68b62 ::
  0x12a9a6b876cf2a25ec7d93f2c265c72896e99da3ae7f4d9dba3a182efae3fc1f87d2c216cac700fb1e5b596c4fb1efb9f784e39d93e775505ddd3ac742eda174a48531423cbb569cf722242e8991920c41f8a0f95f1c7796f1421abc97b4f5dcc3e3892fed862fd77f2da6240d81b16e19c9883cdf23f4497590622a4018a4f3a3d3df939161f8c4a6c0dfe13b448df2bdce48a9e0f4dcd4c38d8fcde7baf7b6de978ce28bd291e1cb28f30f219473872ed67b49475d0e53b3a28d9089d5be38b5039c345c6a4f0e1dc0d570e0d4b25f58cd71deae962ed561147e7d512219c176aedc608c7e7f2ee208c7576513697c9e ::
  0xea223c2585eed1d5bdb780ec1d63d17bd0da1642a80b10e20c217eb039e4bf07d2ea5f83b287903e12c548ad0320dc3d8691021641b864ffa0b41e84f051fe3b27b4f31d5c1d89703df13e77b2f31f23e37ab046053ba742f5def42382507e22c207b701e3fc9484cef5ce3ef814fa1f13b77d9125d73d9890fb1f13fe77d081da40f762f7e06be78c90edffc6d784ed21bbc271f0861c3a678103a07c1f83314e3d39a7b2f22093a67b6f75f4be17bd0f5c2bc583efba66445786fc2183f57cefc21f3da8d10d9f240394714a52cbf92d132144838e50e5ee3a47e0eede3bec85d0e5f93b17d7039f53aa82aedda5b88 ::
  0xfddffbfb7f6fe1fc4007fafe9fe3fe7fd01e02c0480100e023fe7ff009febfe800fe200bfb80f01202c0781300e03c0a81702602c0680d009fdbfc7fafe601bf97f4fe9fabfe809002004007fafedfdbfb7f900a003f67eafedfd40580501a05c077ff00e0641180affdfb3f880b00dfe3fa7f9021fabfc816ff2003fb7ed019fbc017f500a0040181d01201c0d7f6fee043fc7ed016043f87f3015ff3ff80b03203bf9800ffa003f8806ff600c027f902dfa3fd804ffe09c0c7f100a02bf5802ff202bff81902dff40681f03e0740e81901a0340a815001fc3f37f0fc9fac027fd011febf77eeff5fdbf3800fc9f5bec ::
  0xfde01bff7feff9ff4067fafe9fe3fe7fd01e02c0480100e024007ff009febfe800fe1ffbfb80b00a02c0781300602c0881301e02c0680d00a00c02806ffe02bf97f0fe1f9c00805001fe3fc7fafedfcbf97f500a003f67eafedfd40580501a05c077f70060741380affdfb3fe80b00dfe3fa7f9021f9bfc81eff2004017e9011fabff7f10020140181d01202c0d7eefee033fc7f1016033fa7ef00dff3ff80702a04bf97fd011ff3f6806fedfec027f9035fb3fd8010060ac0c7f0ffa02bf9806ff202bff81d02dff40082103204c0f81b01e03c0b816ffdfcbf27f2fcdfa3fb7f700dff3f67f4ff1fe3f27fefc5f43eb ::
  0x103dffc0780f032063fe80502202c0380afcdfbbf87fefedfcc02802ff602c037ff03e004097eefedfabf27deff5fbbf07defcdfcbf67ecff601c027ff015fcc0b81f0420cc007f6ffe0040180d02605c0b812ff200c1182302204bf77f8fd9f73f4806ff5f4be07f0ffa094087f0ff203c0b80cfc60bc087cf01a0040482cfe209bff813005fe4007d0fe1fcbe8811019fac0681efddfa40b81efea014017f2fb5f940980700a01c0c7f7021ff3f880efbe09c027feff9eebeb81b009fb40f7f9021fbc037d0fb201bf87ccfa1f4bea7d4fd9fabee7df00a0741b81d0660ac05812ff20141282301e0441880706a14c24 ::
  0xdaa464588dcdd1b1ba770edc9b1ba478316a2444c8151e6394437db055ccbe57a4da1efb748dd05a19c9191905213c5f8911aa234218a0fd61bc4389d0cdf43747a6ed9c6c3991d071e53d877ce99ef3d976d0660ab8f6baed9e5c3183d0a63342977f02e684e7872de9aa3f07faf05e8b807c11d1c53bd8b8f99de4007550c1c541f6f0f0205bc69351adf4cac73add62e38e66d0be2f35d73504e11c3984f1fa6db48770e1215b64756f21ec3b37971559538e884f6eab460738f9225c06784fb2323b6941115e7bfda2f1d694d52a0f2061f4e69851f9e9b7f7fae9dde3e38e91c9f638b7ed0c5f638a876ea97635d ::
  0xf9e1dc3988ef69ea3c879cf59e1bdd7db01602c0e7ff0ae11c287f6ffdedbfd7d6f75f73d583aff5fdc20826ffdfac007db02e03bf080cfbe10c2483f0a5eebdb82701206c18867025f53f77e8fc608c0d7eb00206bf97c6fca00bfd810fd9fd3ec7defee12c14808ef9ef40e7c8f39ffbe180103e03bf67cb021ef40482cff9ffc097c2f7dfd3e0801081efc0e7e4f4a05bde796fee063d17f6fda0b41f7fb006233c77c6f020ebdc792ff9f83c87fafc5e9bd083afa21fbef7eefda0442b7a50320abe3810fa1fabec874fe229c62885091ffc3e8571220a41185908611c058ab0ba024028530b609412853099f9c20 ::
  0x12b5a3b816bb2d26548c9492d269c7989ee85d8ba87eed85b7b9c836fb644c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065dbba873eece1acad84713239bb468ef762242b89d1960ac1d8a6f99f0c7b97f15a1bbcb7b0f69cd3e8892fed84afc7812fa6640e8291a219c9b844de63cc4c76705a2e404898f3a3dbdb93b17dfb4526c0dea16b428d92d1ccc8e9f6f4dcc4cf8dafc9e73ab7bade5734e98c32d9decb69070ea1847a872eee7fc9a7530e935ba78db089d53e18c9031c2c616a4f221dc0c562e0d42253576d6ddf2dd624d1e0fc7a7c710a1641268cd9e07c777e4eb204c6d74910696493 ::
  0xede314508d0e99cd3a4752ea9c83be7b108e0ec288091462343c7e7011dbbf47b4eb9f2ba988701a05c4f87f01e01c1e8070b60ebf8840fb2174358690d1e9bad810fc1f6c2a8c5049ef3f07bef5604c037bd01a093d675ef6df840d82500a0cbf77beffe3345b82ae4dd34037c2eddf83ba7ed0d1f2be07fb001e33fe7fd041ecc13778f29fd3cb861101ecc437b2e96153ba7110261439a7b6ffe104318130aa45b8d79ce42163ae756fbdf4bae7dd015c73ab86cf7655c0c7b0fc20fc2a77701a19bcd870ff5f33f09250865cccd92f12e09c898d31c602bea85701e084028ff155ff3e0849102073f287f03dd03f1 ::
  0xd4e5cc8194ad399c3766b8d3196b8776317e27c5881327647c627cf055bcbe177ed2de934f90f05618cac93f05e11c628771d627c168b0f9e25c5a8c7135e5b537beed9c8c4e977095dd3d3764e65f5be375b06a0fb87686eb1e5c3585109a3341a76b0167bd02880d099a3f47d8e69e7b677c1215c4bb4896fa9d23fe76d0c9c2c256c2e96043ae941219e9cbc724d3233b7260b0b6343337270421a45384b21e8c317742d3221b486faf19e738478f11d80b668b2f1ac9c59726f822a423738fd23cba19590e1e2bf2a991e2bbdaaa8528a20d1e9d72d9f0387834ef5e9beb973261f738681f14dfb3928b2ef96ab6c ::
  0x12bda237e6b52ca6448a94d2da6ac7989ee8dd9baa7f2d85b7b9c832fae43c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065da3a5738ec21acad84713239bb268af6e2342d89d19e0ac1d8a6f99f0c7997b1521abcb7b0f69cd3e6896fed83afc7813026640b82919a19c9d840de63cc4c76705a2e401898f3a3dbdd93f175fb4526c0dea16b428dd2d9ccc909f6f4dcc4cd8dafc9e63ab7b6de5734eb8c32d1decb89070f21947c872ee67fc9c74f0f135ba78df089d53dc8c9031c2c616a4f221ec0e55ee1943251576d65df2df624d1e0fc7a7c710a1641568cd9e08c7b7e4eba05c6f75110e97495 ::
  0xd465ec8394ed419d3786b4d2995b8776317626c5680f27e48c647cf055bcbe177ed25e834d90f05619cae94305610c628771d627c168b0f9e26c5c8cb145e5b537baed1c6c4e977095dc3d1764e65f5be375b06a0fb87686eb1e5c3585109a3341a7670167cd04880d019a3f67d8e69e6b637c1215c3bb489afa9d24007690c9c2c236bee8e053ae941219e9cbe720d2a33b7060b0b63433372703a1a45584b21e8d31573ed3a21b466faf11e638478f12580b648b2f12cac59722f7a2b425738fd23db9f95d0e1e1bf0aa31e6bc5afa8b29e215219dd2e5f0b8683aef9ea3ea975265f7b85821149fab918b0ef56936b ::
  0xd465ec8394ed419d3786b4d2995b8776317626c5680f27e48c647cf055bcbe177ed25e834d90f05619cae94305610c628771d627c168b0f9e26c5c8cb145e5b537baed1c6c4e977095dc3d1764e65f5be375b06a0fb87686eb1e5c3585109a3341a7670167cd04880d019a3f67d8e69e6b637c121dc2bb489afa9d24007690c9c2c236bee8e053ae941219e9cbe720d2a33b7060b0b63433372703a1a45584b21e8d31573ed3a21b466faf11e638478f12580b648b2f12cac59722f7a2b425738fd23db9f95d0e1e1bf0aa31e6bc5afa8b29e215219dd2e5f0b8683aef9ea3ea975265f7b85821149fab918b0ef56936b ::
  0xd4e5d480948d319b3746b4d2995b8776317626c5680f27e48c647cf055bcbe177ed25e834d90f05619cae94305610c628771d627c168b0f9e254598c5139e5b537baed1c6c4e977095de3d5764e65f5be375b06a0fb87686eb1e5c3585109a3341a76f0167cd04880d019a3f37d8e69e6b657c121dc3bb489afa9d23fd7690c9c2c236c6e8e053ae941219e9cbe728d2a33b7260b0b63433372703a1a45584b21e8d31573ed2a21b4a6faf19e838478f11580b648b2f12cac59726f7a2b422738fd23db9f95d0e1e2bf4a9f1f2be5afa8b29e215219dd2e5f0b8683aef9ea3ed975265f7b85819149fab918b0ef56936b ::
  0x12b5a137c6b12c26348894d2da6ac7989ee8dd9baa7f2d85b7b9c832fae43c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065d93a3734eba1acad84713239bb268af6e2442f89d19e0ac1d8a6f99f0c7997b1521abcb7b0f69cd3e689afed83afc77d3026640982919a19c9b840de63cc4c76705a2e3ff898f3a3dbdd943175fb4526c0dea16b428e12d9ccc8e9f6f4dcc4cd8dafc9e63ab7b6de5734eb8c32c9decba9070ea1a47c872ede7fc9c74f0f135ba78db089d53da8c9031c2c616a4f221dc10564e2544a52578d69dfae0626d221047b7c910e16c1868eda20947c7e2ebe0647075311297c96 ::
  0x12b5a137c6b12c26348894d2da6ac7989ee8dd9baa7f2d85b7b9c832fae43c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065d93a3734eba1acad84713239bb268af6e2442f89d19e0ac1d8a6f99f0c7997b1521abcb7b0f69cd3e689afed83afa7813026640982919a19c9b840de63cc4c76705a2e3ff898f3a3dbdd943175fb4526c0dea16b428e12d9ccc8e9f6f4dcc4cd8dafc9e63ab7b6de5734eb8c32c9decba9070ea1a47c872ede7fc9c74f0f135ba78db089d53da8c9031c2c616a4f221dc10564e2544a52578d69dfae0626d221047b7c910e16c1868eda20947c7e2ebe0647075311297c96 ::
  0xd4e5c47e944d319b3746b8d3196b8776317e27c5881327e48c647cf055bcbe177ed25e834d90f05619cae94305610c628771d627c168b0f9e244578c1131e5b537baed1c6c4e977095de3d5764e65f5be375b06a0fb87686eb1e5c3585109a3341a76f0167bd04880d099a3f17d8e69e6b657c121dc3bb489afa9d23fb7690c9c2c256c6e8e053ae941219e9cbe728d3233b7260b0b63433372703a1a45584b21e8d31773ed2a21b4a6faf19e838678f11580b668b2f1acac59726f7a2b420738fd23db9f95d0e1e2bf4a9d1f6bddaca8929220d209db2e1f0385838ef5e9bee973261f838681b14dfb3928b2ef969b6c ::
  0x12b5a237e6b52c2634889492d269c7989ee85d8ba87eed85b7b9c832fae43c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065da3a5738ec21acad84713239bb268af6e2442f89d19e0ac1d8a6f99f0c7997b1521abcb7b0f69cd3e689afed83afc7812fa6640b82919a19c9b840de63cc4c76705a2e401898f3a3dbdb943175fb4526c0dea16b428e12d1ccc8e9f6f4dcc4cd8dafc9e63ab7b6de5734e98c32c9decba9070ea1a47a872ede7fc9a74f0e935ba78db089d53dc8c9031c2c616a4f221dc10566e214525557ad75e02e1628d2610c7c7cb11217417690da608c7b7e0eba05c6f75110e97495 ::
  0x12b5a237e6b52c2634889492d269c7989ee85d8ba87eed85b7b9c832fae43c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065da3a5738ec21acad84713239bb268af6e2442f89d19e0ac1d8a6f99f0c7997b1521abcb7b0f69cd3e689afe584afc7812fa6640b82919a19c9b840de63cc4c76705a2e401898f3a3dbdb943175fb4526c0dea16b428e12d1ccc8e9f6f4dcc4cd8dafc9e63ab7b6de5734e98c32c9decba9070ea1a47a872ede7fc9a74f0e935ba78db089d53dc8c9031c2c616a4f221dc10566e214525557ad75e02e1628d2610c7c7cb11217417690da608c7b7e0eba05c6f75110e97495 ::
  0x12b5a33806b92ca6448a9492d269c7989ee85d8ba87eed85b7b9c836fb644c1f8832de184b36f2fade6b526befadefb9e78ae2dd8bea751065db3a773ceca1acad84713239bb268af6e2342d89d19e0ac1d8a6f99f0c7997b1521abcb7b0f69cd3e6896fed84afc7812fa6640d8291a219c9b840de63cc4c76705a2e403898f3a3dbdb93f17dfb4526c0dea16b428dd2d1ccc8e9f6f4dcc4cf8dafc9e63ab7b6de5734e98c32d1decb89070ea1947a872ee67fc9a74f0e935ba78db089d53de8c9031c2c616a4f221dc0e564e1543a54578d71dfade626d221047b7c910e16c1468eda20847a7e2eb60546e74f10a96c94 ::
  0xd4e5dc8194ad419d3786b8d3196b8776317e27c5881327e48c647cb04dbbbe177ed25e834d90f05619cae94305610c628771d627c168b0f9e25c5a8c713de5b537baed1c6c4e977095dc3d1764e65f5be375b06a0fb87686eb1e5c3585109a3341a7630167bd04880d099a3f47d8e61e6b657c121dc3bb489afa9d23fe7690c9c2c256bee86053ae941219e9cbe720d3233b7260b0b63433172703a1a45584b21e8d31773ed3a21b466faf19e638678f12580b668b2f1acac59726f7a2b423738fd23db9f95d0e1e2bf0a9d1eabbdaca8929220d229db2e1f0385838ef5e9beb973261f838682314dfb3928b2ef969b6c ::
  0xd4e5dc8194ad419d3786b8d3196b8776317e27c5881327e48c647cb04dbbbe177ed25e834d90f05619cae94305610c628771d627c168b0f9e25c5a8c713de5b537baed1c6c4e977095dc3d1764e65f5be375b06a0fb87686eb1e5c3585109a334187670167bd04880d099a3f47d8e61e6b657c121dc3bb489afa9d23fe7690c9c2c256bee86053ae941219e9cbe720d3233b7260b0b63433172703a1a45584b21e8d31773ed3a21b466faf19e638678f12580b668b2f1acac59726f7a2b423738fd23db9f95d0e1e2bf0a9d1eabbdaca8929220d229db2e1f0385838ef5e9beb973261f838682314dfb3928b2ef969b6c ::
  0x12b19e37469d2da66c979592e26e47d8a0ea9db3ac7f6d6db5b93836fba46c1e88b2d6194b66f4fbde8b526c4fb9f3ba57a0e41d93f1759079d8ba1734ea61f4ae83511a34bad67ef662342b89b192074178a2f9def472973146183cf7b4f85d1bf0892ffd84b0478532e654088391c21849d838df63844978104a31401880f4a3a3dd93b195fbc576d4dde19b498d52e9cec929faf5dce4d08d0fe1e3ba37bee056f4f08cb301dc4b491f0e619c8786cf1e7eca174b109373b38d7091d63d08db019c24646b0f521f411560e393f24a572d55e1ada622cf20ac6d7ab0ca0f41066ad8a07c747d0e9602c637450ca91481 ::
  0xf6e2243e8a2f1de03b978af2ddabd47cf036064168050d215c2c7ef001e83fa7caf49f63ca851001ff42c83d00dfdc087e505206bf181afba10c258430a1ebbcd82500603c1e887035f4bf97dcfaa08c0c7e1006073f27aefb9ffc01816fe2003ee7dafee1b42680eec5e7c087c4f19fdbd97fd066003f07cf019eb3ff82300dfb40c7b6f65fbbd981709def41a7def1a09bd676cffa093bf7e6fee0cc248030362c3b97beeb611bd277cff1f8bc07f4fc5e0bc784af922dbf57e0fe20742c79102a0dbde826fb1f93f089f00a3947d8b10b20245287715208c09857072104098cb0ea01bfa84f0d20940d85f08df0418 ::
  0x1095dc3be7570d61e4438770d625c2c832fcdfa3ea7fcf31eabd4813002184068370ba0a4367b1002013d47c4ff602bf881cfb1f9c0f7e7049edbd77b6f5214c337dcffdfcbe277afce0dc0b825059f7bf4820ffdf940e85304a00bff7eb0220041282f015e53da7f313e18bf483d0ea02c27804f9e00410832fea153fd7deff6053f485309e04c277eaf66113e682b0e9f6c2a895009f7441817015f3bdc7fefcdd444784313deec3288501209c4080d02e1fc397b7071d2c0b821021f93d0870fd9f2c227db0520741476500dc9b84752f55febaf78ceb5f83f87acf95f0bfc738f1dff4077acf35f7bf47a4f7a10be9 ::
  0x1095dc3be7570d61e4438770d625c2c832fcdfa3ea7fcf31eabd4813002184068370ba0a4367b1002013d47c4ff602bf881cfb1f9c0f7e7049edbd77b6f5214c337dcffdfcbe277afce0dc0b825059f7bf4820ffdf940e85304a00bff7eb0220041282f015e53da7f313e18bf483d0ea02c27804f9e00410832fea153fd7deff6053f485309e04c277eaf66113e682b0e9f6c2a895009f743f81b015f3bdc7fefcdd444784313deec3288501209c4080d02e1fc397b7071d2c0b821021f93d0870fd9f2c227db0520741476500dc9b84752f55febaf78ceb5f83f87acf95f0bfc738f1dff4077acf35f7bf47a4f7a10be9 ::
  0xe32434628fee05b8b92710e05b2ba778f0f219c3c80f1ca3344d7db031ce3ec79ce0dedb818bf0360e4778d303207c3b83712e1a406872faa1b44188b0f5e83867e8f55e0c3b915071e7be4794eedfe3f67970420c3b6706f29f1c1f8370461d40779b00653ca7850dbdbbbf97ceeadf0b967dd161ddbcd844fd9dc3fc7b707ddac1a72cee2013bf8c3179ec478774dfe2239c69f0622136d7790121544282b14a64b5a770dd61bb82730f79eeb9d7b9085a938f888f4e8942e776fa21bc2675cffa293b98db05dec3f19c712e85d2e9c51ca144cb94723dfabbe84af9dfa3fb92f1c5fc3b683311e00bc688cfa9a23b6 ::
  0x11d1bb39a6fb1ee45c6a8f11fe4dc59872f11e6bc47f2e39cd3b3826fd2324148651f612c7f742fcdf238972efd1f8bc57caed5e63fa78f059e33bb76eefe1847a8190ae1fbc56ecf921ac2086d1160240a86afc1f444a8fb0da0ebe17cafbde33f986effdacb597b124644c038331560fc6a824ea222c337bd02a2440084af8625be68dd121ff44173ee8a14388895205de464962f99df493888ff1eb3be7d6eb99bca689121de4c828d108a13c63848f6e574717790b5773d288b061e4bd68a5009d7447726fa61441363cee97d2d363ee3decb366bcdca064437b906a06c0a6d4e4204c4b7c8eea0043b77705e5ec4b ::
  0x11d1bb39a6fb1ee45c6a8f11fe4dc59872f11e6bc47f2e39cd3b3826fd2324148651f612c7f742fcdf238972efd1f8bc57caed5e63fa78f059e33bb76eefe1847a8190ae1fbc56ecf921ac2086d1160240a86afc1f444a8fb0da0ebe17cafbde33f986effdacb597b124644c038331560fc6a824ea222c337bd02a2440084af8625be68dd121ff44173ee8a14388895205de464962fa1de493888ff1eb3be7d6eb99bca689121de4c828d108a13c63848f6e574717790b5773d288b061e4bd68a5009d7447726fa61441363cee97d2d363ee3decb366bcdca064437b906a06c0a6d4e4204c4b7c8eea0043b77705e5ec4b ::
  0x1095ddbc175d0e6204478770d625c2c832fcdfa3ea7fcf31eabd4813002184068370ba0a4367b1002013d47c4ff602bf881cfb1f9c0f7e7049ef3da7bcf5e14c337dcffdfcbe277afce0bc07829061f7bf4820ffdf940e85304a00bff7eb02200412827015e53da7f313e18bf783d0ea02c27804f9e00410832fea154007deff6053f484b09e04c277eaf66113e68230e9f6c2a895009f744181b015f3bdc7fefcdd444784714deec2e88501207c4081103e20c397b7071d2c0b821021f93d3870fd9f2c227db05207410762ffdc7383750f51fe3ae78aeb1f7bf77aaf91f03f8736f19fec067b2f29f73f37a2f76103e8 ::
  0xf6e234408a6f25e13bb78af2ddabd47cf036064168050d215c2c7ef001e83fa7caf49f63ca851001ff42c83d00dfdc087e505206bf181afba11c278470a9ebbcd82500603c1e887035f3bf77d8fa208c0c7e1006073f27aefb9ffc01816fe2003ee7d6fee1b42680eec5e7c0a7c4f19fdbd97fd066003f07cf019eb40182300dfb40c7b2f65fbbd981709def41a7daf1a09bd6768ffa093bf7e6fee0cc248030362c3b97baebe11bd077cff1f7bc07f0fcddfbc784af922dbf57e0fe20742e79102a0dbde826fb1f93ee89f0023847d8b10b20245287715208c09857072104078cb0ea01bfa8530da0940d85f08df0418 ::
  0xf6e234408a6f25e13bb78af2ddabd47cf036064168050d215c2c7ef001e83fa7caf49f63ca851001ff42c83d00dfdc087e505206bf181afba11c278470a9ebbcd82500603c1e887035f3bf77d8fa208c0c7e1006073f27aefb9ffc01816fe2003ee7d6fee1b42680eec5e7c0a7c4f19fdbd97fd066003f07cf019eb40182300dfb40c7b2f65fbbd981709def41a7daf1a09bd476cffa093bf7e6fee0cc248030362c3b97baebe11bd077cff1f7bc07f0fcddfbc784af922dbf57e0fe20742e79102a0dbde826fb1f93ee89f0023847d8b10b20245287715208c09857072104078cb0ea01bfa8530da0940d85f08df0418 ::
  0x11d1bb39a6fb1f646c6c8f11fe4dc59872f11e6bc47f2e39cd3b3826fd2324148651f612c7f742fcdf238972efd1f8bc57caed5e63fa78f059e33bb76eefe1847a8190ae1fbc56ecf9219c1e86d1160240a86afc9f544a8fb0da0ebe17cafbde33f986affdacb597b124644c0383315610c6a824ea222c337bd02a2440084af8625be68d9121ff44173ee8a14388891205de464962fa1df493888ff1eb3be7d6eb99bca6891225e4c808d108a12c63848f76574717790b5773d288b061e4bd68a5009d7447726fa61441163cee97c2d363ee3decb366bcdca064437b906a06c0a6d4e4204c4b7cceea0043977705e5ec4b ::
  0xe3245c67908e15bab96710e05b2ba778f0f219c3c80f1ca3344d7db031ce3ec79ce0dedb818bf0360e4778d303207c3b83712e1a406872faa1dc46895109e83867e8f55e0c3b915071e5be0794eedfe3f679703a0b3b6706f29f1c1f8370461d40779300653ca7850dbdbbbfe7ceeadefb967dd161ddbcd844fd9dc4017b707ddac1a724ee2013bf8c3179ec47876cdf62239c69f0622136d7790121544282b14a64b5a770de61bb7e730f79ecb9d7b9095a938f888f4e8942e776fa21bc2b75cffa293b98db05dec3ed9c51168352d9c31c613cca945239fa3bd848f99f9bf592d1c1fbbb583911a003c788afa5a1bb5 ::
  0xe3245c67908e15bab96710e05b2ba778f0f219c3c80f1ca3344d7db031ce3ec79ce0dedb818bf0360e4778d303207c3b83712e1a406872faa1dc46895109e83867e8f55e0c3b915071e5be0794eedfe3f679703a0b3b6706f29f1c1f8370461d40779300653ca7850dbdbbbfe7ceeadefb967dd161ddbcd844fd9dc4017b707ddac1a724ee2013bf8c3179ec47876cdfe2139c69f0622136d7790121544282b14a64b5a770de61bb7e730f79ecb9d7b9095a938f888f4e8942e776fa21bc2b75cffa293b98db05dec3ed9c51168352d9c31c613cca945239fa3bd848f99f9bf592d1c1fbbb583911a003c788afa5a1bb5 ::
  0xf6a2043688af45e5bca78ef2ddd3da7d503206c128010ca14c277f300dec3f97cef51f73cd84b00a0242a843011ffc0d7f705e083f881efc60e41f83f08df03d280efe5fbc1d87f03df3bf37dafa6064087e501206bf17b2fc5ff407816ffe03bf67d6ff61d430816ee1e9c057dcf51fc3d9801075f9bf17ed009f040180701df9c0a7aef7dff3e2827091f34217cef220abd877900a0a3c67e4ff60c42280b056293bc7c2f060f3d0794fe5f73c97eeffde1bcc842f9a2e4017dcfea094247a701a103e1836fd9f8bf189d022324788a50b202c4b87511603bfa83b032084028a10bdffbeb837096023fb83f031e7400 ::
  0xda24f468906dadacb946ead95a739c77d14221c488092223ec537d704dc83e5796d89ec3678e304a1949691f0420ec5987719e2341889afae1e4498a7105ed36e7aeed5c6c4393b085e2bd777ae9df43e27710620cb956baee5e84318430962fc1c77f0166e4ec876d89a8bf37ecec9e83777cd1ddc5bbf8a4fa9db3ff7630b5c8c1c6eaec6083c09231d1f04ab73ad9a2cb866590aa2e35473d02e164488471e67933875adc61a362730f25ea39f79b11d92b8088ef3ab145773cf8227416766fca373ad9430e9e5bf7a4d1d2a1572a312521ecf99a1255efb8a822ee9e73ea9211f5f8b8b8030edf7393882ed97536c ::
  0xe4a3343c89ee5dc5bbc746e4dc33bc7a11021ac3680d17a2bc357df03dd93eb7b6e39f33958a704a1446c8d70420ec4786b13e1a418876fd610429867085f63967b6f15d1c2d8df065ebbe379eefdf53e679904a07bad712f35ee42983308625c1c7a301e514b485ae61c0bed804f41ed3a17d916dd1bcf890fb1e83f977709dd4c1473af36053d68e3141f948176ee5222bae6d108a2238476d03e0e43083b18655376792e8e1138c780f65f23c57b30f5b1baa866f8282449770fba1d40279efc2283c98f70d1eebff9a117a7050298d19216caf92917deeb9e7faef9e73f28b1155f9ba37eb085f63a784eee995384 ::
  0xf7a1e434886f4de6bc8794f3ddebdb7d702204c107ff0c2144297f3001ec3fa7d0f5df6bcf842ffe0142783b001fcc077eb046063f4816fc20e41f83b095f03d6814fedfec1b871031f5bf67e0fb60740a7e700a063f47bafc9ffc05816ff6013f17defee19c27810eedebc077d6f45fcbda801061fcbf37e5011f040081300dfbc087bcf71ff3e1817089f241a7dcf2e083da786ffa083cb7e8fe20b42280303227bc07c0efe0ebd8794fe9f8bc97f4fdde53cd83cf9e293fa7e2fda07c247a90220f3e182afc5f93f18950223147389f0b602c4a8711220740384d05a0cc068a50c201bf583d0a205405847055edc0d ::
  0xd8a5847c93ad75a4b7e6ccd659db9177314a22c4e80b2524345f7d3049c23e4788d65e9b5b8f70461749f92704a0dc578631a62341089af9a244558bb135e63627c4eedccc49959089dfbd6774e8df83e876b0620f3946aaed1e8c2f84b0862d41377700e71ceb874d35a3bf97d6e7de9b707c91e9c9bbd884fb9d540077f0adc9c206dcea2053b591b1f1ea4ac738d662e37c6370a22f34573d02a194508431e282b2874cd5e1fb5a708f29e8b8b79d0f58c36f8a4f1eb844e73af8227c26744fda393a593b0bde43f1a671aeadd8ca5126a1d5099b32b5f3b9483ef25ef3ed95f235f9392823135fbb9e8a4f217837e ::
  0x1279a9b876cd28e5bc8293529e62c6f88eeb9ddbb27f6db1bd3a182efba3e41c87929e16ca570afbde93616dafb9f2ba979ee5ddd3f0767069ddbae74ceda1a49e83d11633bb76a8f7a20c2a88d17608418896fa1f146c95713217bd17b6f7dd33ed88aff58eb1578d2ce5cc0a82b18616c90838e1a36c4377d04a2b403882f5635be0925161fb44b6e6e12163548c929dd24849caf61d14bb8c4fd9e73b07bee217dcd88b52a5e0ca68f90da17c75864f0e7449175d0e5483b28c7081d8bdd8bd029c745b6c6f461c40f598e45522735aed95e2af664cd4a0c46b7c10da10c0f6a0dca06c6d7dceca0446175b0de87c81 ::
  0x1279a9b876cd28e5bc8293529e62c6f88eeb9ddbb27f6db1bd3a182efba3e41c87929e16ca570afbde93616dafb9f2ba979ee5ddd3f0767069ddbae74ceda1a49e83d11633bb76a8f7a20c2a88d17608418896fa1f146c95713217bd17b6f7dd33ed88aff58eb1578d2ce5cc0a82b18616c90838e1a36c4377d04a2b403882f4e36be0925161fb44b6e6e12163548c929dd24849caf61d14bb8c4fd9e73b07bee217dcd88b52a5e0ca68f90da17c75864f0e7449175d0e5483b28c7081d8bdd8bd029c745b6c6f461c40f598e45522735aed95e2af664cd4a0c46b7c10da10c0f6a0dca06c6d7dceca0446175b0de87c81 ::
  0x1279a8b856c92865ac8093529e62c71892eb9ddbb27f6db1bd3a182efba3e41c87929e16ca570afbde93616dafb9f2ba979ee5ddd3f0767069dcbac748ed21a49e83d11633bb76a8f7a21c2c88d17608418896fa1f146c95713217bd17b6f7dd33ed88eff58eb1578d2ce5cc0882b18616c90838e1a36c4577d04a2b401882f5636be0929161fb44d6e6e12163548cd29dd24849caf61d14bb8c4fd9e73b07bee217dcd88b529de0caa8f90da18c75864f067449175d0e5483b28c7081d8bdb8bd029c745b6c6f461c411598e4d532735aad95e2af664cd4a0c46b7c10da10c116a0dca06c6d7d8eca0446175b0de87c81 ::
  0xd8a5947e93ed7da5b806ccd659db8f76f14a22c4e80b2524345f7d3049c23e4788d65e9b5b8f70461749f92704a0dc578631a62341089af9a254578bf13de63627c4eedccc49959089debd4774e8df83e876b0620f3946aaed1e8c2f84b0862d41377300e71ceb874d35a3bfb7d6e7de9b707c91e9c9bbb884fb9d540077f0adc9c206d8ea2053b391b1f1ea4ac734d662e37c6370a22f34573d02a194508431e282b2874cd661fb56708f29e7b8b79d0fd8c36f8a4f1eb844e73af8227c28744fda393a593b0bde43efa671a6acd8ca5526a1d5099b32b5f3b9483ef25ef3eb95f235f9392827135fbb9e8a4f217837e ::
  0xd8a55c77930d6da3b7c6ccd659db8f76f14a22c4e80b2524345f7d3049c23e4788d65e9b5b8f70461749f92704a0dc578631a62341089af9a21c508b1121e63627c4eedccc49959089e0bd8774e8df83e876b0620f3946aaed1e8c2f84b0862d41377b00e71ceb874d35a3bf47d6e7de9b707c91e9c9bbb884fb9d53fb77b0adc9c206e0ea2053b391b1f1ea4ac73cd662e37c6370a22f34573d02a194508431e282b2874cd561fb5a708f29e9b8b79d0ed8c36f8a4f1eb844e73af8227c21744fda393a593b0bde43f3a6b1caafd8ea592721e50b9b72bdf4b96842f2df03f496323dfa39482313dfcba08a8f2979380 ::
  0xd9e4a45e8eedbdaf3a16fedadacba077f1662444c8111fa3bc487d7051c93e479ed89ee36c8e505a1a49692104e12c6088d1b224c218a6fd21cc478a30e1f1b6f7a8ed5c5c3a92706de2bd5778e99efbda7690660b38c6aeed1e4c338430aa3342677b0266c4ee876dc5a6bf07f8ee9e7b7b7bd1e5c43bc8b6f99dd3ff7570c5c441e6e6ee606bc393b1bdf34b0732dba2eb8a65d0ba3035573304611c3e84b1fe7333f766df617b5e748f21eabac79515591b87886f5ab0c5f734f8a27408778fba34bb2947111e73faa451e69bd64a2722e20cf3999225eb380808eaddfbe69011e5f738d7f90ddf7b8c884eb173b5f ::
  0x11c5c93ba7531ae3c4478c51c63f447860f05e63ca7fae81d33c881efc6284158491d60dc6e75cfc5ec391728fcdf3bba79cec9e5be978b02debbcd78af5a0ac6b8470ee2dbd4728fb215c2086310a0bc1c86efb5f7c558f70de143d97cef81d9be5862fedaeb4d7a51b241c0c8030ce12464830e9a2e43277305219402882f762c3ec8d10d9f9c2c71aeb60937d8991bdde458932f79dd47c89afd9f2bd07cae89a9c91875185ef4768890ae1044084ef0e5145c7a10857cbb8897061e2bfa863039d7c3a70af3613c0464ce8d8baf3664e51e7b4a6cce6a0ec5f7f70f617412744e9a0645780af6a07c587a51066a47a ::
  0x10f5d2bb574511e2944b89d12e31437840fa5f53e2802ee1e13c8816ff61e40b8411160cc4c798ffdfb3bf794ff600bea804f79f3c077cf04deb3d07a0f3613c437fb04e0bbdc760fca10c12837089fbbfc836fe5f7c21883076063f37deff1f5c0b83b015d3bb17d918224bf782f0f60743e810f520e41a7ff002163fd80afd60f3f28790c9fec2a7b2f26113c784d13df043c8c6fe9f045483b019f2bd27f6f79c3c6385d16ded4448950460c44881eff62f44a7b1085b7bf6843041f1bd7872fe9e7c2c79f00e0cc12702f9db234c6feee5f8389746e7dfc4127b0fd9f8c0272aeedffc1c7c0f35fc40f79efe22ac0f ::
  0xf8e0fc15834f95f13ed7ccf8def3ed7e903e0640e7ff06a0c4107fb00df63fb7f0f85fcbe48290060541d83900e02c1081504a05c0381afee0741082503dfcbe57eefbdf4c0c835011f9bf67eafb9fdbf87e301602beb7c2fc5fb40980f02209c057e2ffe15c2d818f91eec017fafc5fc3e47f5059f43f4822ff1f94017e301df54047c8fc202bf483705dfd4217d8f8e083e87b3022093e27d700a03c0c80f05a17bdb7e0f96043e27d8fcdfb3ee7ef03deb3e6818fde21c127dafe207c057e6ff20abf083f035fabfc87705e1f44886f07e07431853075fe3ea808fd1fcbfa837065ffbec80502dff3eb81afc9e5be3 ::
  0x126dadb8f6e126e5747592127e5d46b88ceaddd3b27f2dd1c03aa82efb63c41b87128e14c9e710fb5e93656e0fb5f0ba6790e59dcbeb763055df3b0750eee16c9984311634bbc6b8f8220c2c88b1720ac1c896fa5f2c6d95312e183d17baf79d1be788efed91b1778d29a5bc0b8231661748a83ce22374447730522940188ef4e383e0925149fbc486dee26133558cd27dd247e9bef59d14b68c6fc9e9bb67bae1983ccf8a926de34a88e50d61846a866ee6724887650cd4bbae8c7079d9be38af031c9c566c6f2e1ac0e5aae455a2845bedb5e22ff65ad7e0f4707d510215c146bede607c6e7e4ee6054657670fa87c89 ::
  0xe863544a8c2e75c83ad740e65c23b97a50c61543080b17a2a43e7e302dd93ef7b0e6df1b9a89902e0d4618b102e07c328350fa15c0785efbe14c3186f0b9eeb9f7e2f65e2c308dd061ebbe67aaf21fdbf67ab03608bc3736f55f441d82f04a19c097ab00645c8d848e39c8bf87e2f05f23aa7e5129e13d6846fd9e53fc7b706de0414750f2202bce8a712df2465788e5e1c3b06e705a1b38c78f01a10c3682712251b7b790e5e15398760f8df13b47c7085ba3a686cf7670c2c78efba17c1a786ff223bc88bb065efbf497310a6a4f496f176104a390b1b5f93c282cf91f7bf98e315dfbbbc81d0c5fd3c9862f89aebb7 ::
  0x11e5c0bab7291de434578df1f647c5286aef5e43c47f4e51cebbe822fc22d4168571fa1047a748fc1ed38871cfc5f3bba7a4eb9e3bed783039e73c4778f360fc7783d0e62bbcc706f9e18c2386d12209c18874fb5f64569070ea13bd97caf89da3e886efeda93467a31fe46c0981110212c6b830e862d43678304a1e40087af6e2d3e88e30f5fbc35716e960d3788a31f1dbc62954f79dc48b89efd5efbc87cae7da04a18831cdeac828a90aa12c50850f1e58c6978b09972bbb89d061e13ed87d031d4c42706f4a1540a62ee9d802d9640e39e833a6b6e220dc5d7e70da14412716e6a06c5a7f6f3a064557930e66d474 ::
  0x10c1d63b87430fe23c4c88f10e2e434840fc1f7be67f8f01e6bcd816ff61c4078470e20c44379eff2003cc7b2fea01bf3816f95f74107df05ded3d77aef46174407e301601bd7752fa60fc0d833075f63f0820ff9f8c11863045ff3f97e701dfec12837015da3c47eb1821cbf983d1020542f7fcf7e04c13828ff2183ff7eefde07bf48630b60542c7def42113dd837121f3c328b9001f544e82500def3d47f6fa5c9456853165eb43e8990160b44b81702626c427a3089c4405829019f73ca882fe1ee4297bf04a08c1573efedbeb6772af2dfd39e76ee89fa3ff7acfa5f1bfb71eefa004187b0f29fbbfc7a8f961dbf3 ::
  0xdbe48c5f8f0dd5b239f6fedbdadba478713e2144680d1f239c4a7db051cc3e679edb1ee3728d90521848e9110460fc5687518a21c19896fc21c44489d0e5efb777b4eedcac3c923075e4bd9780eb1f3be27790660c3986caef1e8c2f83f0922e41e78701e674de86edbdadbf37f0ee9eab817c91c5c93c289efa9de40076b0b5cb41c6faeee06bc591b1adf24a4742dca2bb8e6710aa2c35f74703613c408431d66f34576adf618b6a744f31ebba87a111d98b89886f52a6c55744f9225411774fca32bb492f0e9e73f8a251b294d56a072161cce598121dee38c814ee5e5be99051cdf73917fd0d5f6b94878ed97cb6f ::
  0x12a9a63846c72ae60c829392b664c7589ae89d9baa7eeda1ba3a1832fb24241e87d2c616cab6fafade73576c6fb1efb9f786e35d93e8753059db3a773eed6184a884512637bb5698f7221c2c8991960c4208a6f99f147897314a1abcd7b6f6dcd3e3896fe588b037852d663c0b82718618c96840dfa3ac4b76505a2d400896f3e3dbdc939161fc44f6c2dfa153468d92b5cd48a9e6f49cd4c78d8fc9e73b07b6df178ce28b92ade0cb48f90ea18c73870ede7c4937550dd3b3a88db089d6be08bd031c545d6aaf1e1d40d578e294b26558ed8de0aea638d4a1147b7d111a18c186a4dba09c797e8eca0546f75710e93c95 ::
  0xec62fc458b4e9dce3af754e9dc93c17b109e1142880714a244387e7025de3f37b8ea5f2ba68850260a45389502604c288210d210c0184afb61242a85d0adedbab7eef85e9c2c8c9059eebec7b6f4200bfc7bb02e08bcf756f6df741582702a12c017bb0063ac73838e61d1bfb7daf0df53b67ed0f9e83de82afe9e73fb7cf055e841276cf3201bd287f10df14537a0e96173ba70b0421739a7a700a10c3081f0e247b8d798e6e143aa768fa5f43ba7cf04dc43b0864f765ec1e7a6fc213c1d78affa1dbcc897035f2bf493b0ce5e4d493b1460d48d8e319dfd3d4838fc9fec008db13dfebcc8290ce003db862fd1bfbd1 ::
  0xdae4bc618fcdc5b039b6f4d9da939f77d1462244880f20a3b44c7d7055ca3e5794d9dedb6c8e505e1849191905611c5a87d1a222c1989afb61b44289d0e5edb6d7aeeddc7c4293d091e1bd677aea1f4be477705e0bb976c2ef5ea43384309a2ec1f77b01e6dceb874d99aabef7f2edde837e7d11d9c63c08a2fa1dc3fd75f0c5c941a6ecee204bc291f1bdf34a7738da62d38c65b0aa2d35673f04a15c4484b1f275b3f764de61a360738f35ea3a279b12d95384894f3eaec58742fa225c15766fba34bb293f0ede7bf6a371c69a566a1f22e1e4ef993235ed38a810ed9e5bec9171edf7b888010ddf5393876ec975b6b ::
  0xe52374488bae55c4bb273ae45c03b87a10ea18c348091822bc397e303dd83ed7b2e41f23938a303a1146a8cb03a0bc3f8531261941086efc6144318730adf13967caf35d8c318e7065eabe379eefdf83ec79d04208bb571af3df042382f06621c147a300e4f4a8856e39c1bf37f0f21ef3a17dd155d7bd1870fc1e53fd793085d8c1473af26053d28cf149f5479772e4a1fbaa6cd07a2038477502e1043283315e5637278ae661338e768f6df03b97b70c5b1ba486af727e43f778fb21b41078efda263c58e30a9edbf99a1152735089911a216cb19291adf4bae816f41ef3f48d516dfabad8070b5fa3b585ef399e398 ::
  0xd5a59c7b938d4d9eb7c6c8d4d9bb8b76717a26c568132624645f7cf051be3e2784d3de9b53907056194a993b05210c6187b1ce274188aefaa24c588c1129e83587bceddc8c49965089dfbd6768e75f43e075b06a0f38668aeb1e4c3384b0963341b77301e77cfd87cd2d9cbf47dae7de7b6a7bd209c5bb589cfa9d33ff76b0c5c2c246ccea2043b193f209eb4ba72cd4e3337661b0ba3333972903a1845084721287b1e748d4e1fb4e708f19e8b8d79111d8436d8a8f26c5458726f7a29c1d744fd23b3a39570e5e33f5a8b1e2b6d9ca7527a205179cb2bdefb86832eede83ea95f24df738a81713dfbb928b0ef96d36c ::
  0xd8262c95980d3d9cb606a2d2d9038076113a21c5281129248c737cb03db93e376ed49e534d90b03a124a692304208c4d83b19623402896f7629c628cd179db3567eef25d8c5798b0a5dbbd776ae86003f676d05211b9f6aaeddee42984f05624c0276eff6744e286acb1a0bfe7b0e09eb36b7d51e5d3bbb848fd9cc3fe7af09dcec246d6e5e013a28fb211e14a173ed1a2db7261107a2d33274d00e1f4628371b68f314732cde283506ccf45e636b7a309d87b5c8c2ef2bd437744f7a2644370f00a3a39b923059e3be5a79176bb5aca7928a19d1d9c9345fcbae87afa9fe3f99c1285fab9d85b1a6033b98cafb1823a8 ::
  0x15c54330859556ac2ce9a815bacecea93acc5aab4c7e0b196e349864f3e844438f55ea2c5675def39c229854af45d531f6c2c05a9bb967d095b3b4865cd9e26d5f8d32da8d36b528ee24a46c94736623c54964f0de3d0fb212c63eb84760e7586bac94cfb8f91c26e159ed54178192b239d42894b7a90ca16570f2553f4994e328cbbaab12b9efc93520bc62025b9f95a191520bf8e498f59b9eaf61d1b62750b38e65d79794f9c5d889d121e37cd78feceb0952b6b51b055b1e9e5119a23d29570a97ecbd4f0d8a3ec1728ebd08b09f2d8ac1b69b942ead6325337ed31a4b44f58ab7e18521810e061a51c6d933756584 ::
  0x104221c558d2ff1fc3c67b2fc1e8be37eaf99f73fe7ff07207c2c7f8fd5f24057d3005f6bec814fcdf03ff7d0fe1ef3d877cfa1f83d27d4f961ac35853115e33f48730aa26418853025f23f78070221942c81afd206c278250260ebe6804f69e3bc97e0fc9f6bc37daef60542f796eee08bff820fae21408745069ed41689cfaa184067eef75f63d977d031e73cf80ef95f7bf27daf89f63e9844fa60e4227d8f3e12be67d2f1213bf277505df4bb8822f2202bd983ef95f33b7836ff9f7c63783079fd3ea794ed600bd27dce9e0741f80f005ef40d7f112e18c5189717a2cc018d90860542e8af0f6124528591a62cc7f ::
  []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def adj (j i : ℕ) : ℤ := ((((packed.getD j 0) >>> (11 * i)) % 2048 : ℕ) : ℤ) - 1024
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def totals : List ℤ := [0, 0, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 6, 0, 0, -6, 0, 0, -6, 0, 0, 0, -6, 0, 0, 252, -252, -258, 258, 258, -2, 336, -252, 452, -424, 122, -222, -294, 144, 134, 346, 30, -30, -30, -26, 26, 26, 26, -26, -26, 30, -30, -30, 30, 30, -30, 30, 30, 128, 128, 98, -134, 368, -374, -374, 374, -374, 374, -206, -136, -246, 130, -274, -132, -294, 126, 34, -98, 98, 98, 98, -98, -98, 250, 80, -426, -208, 382, -382, 96, -8, -10, 22, 256, 202, -424, 294, 414, -420, 420, 420, 420, -414, -414, 418, -412, -412, -418, 418, 418, -462, 232, -226, -226, 344, -338, -338, -232, 232, 232, -338, 338, 338, 174, 326, 190, 194, 396, -402, -402, -402, 396, 408, 290, -218, -252, 68, -364, 252, -264, -244, 286, -390, 248, 300, 238, 396, 510, -686, 236]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def total (j : ℕ) := totals.getD j 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def scales : List ℤ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def factor (j : ℕ) := scales.getD j 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def certCol (j x : ℕ) : Prop :=
  total j - 2 * (∑ i ∈ points x, adj j i) = if x = j then factor j else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
lemma sums : ∀ j : Fin 173, (∑ i ∈ I, adj j i) = total j := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma factors : ∀ j : Fin 171, factor j ≠ 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked0 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (0 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked1 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (35 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked2 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (70 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked3 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (105 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked4 : ∀ z : Fin 33, ∀ x : Fin 171, certCol (140 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked {i : ℕ} (hi : i < 173) : ∀ x : Fin 171, certCol i x := by
  by_cases h0 : i < 35
  · have h : ∀ x : Fin 171, certCol (0 + (i - 0)) x := checked0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 70
  · have h : ∀ x : Fin 171, certCol (35 + (i - 35)) x := checked1 ⟨i - 35, by omega⟩
    rwa [show 35 + (i - 35) = i by omega] at h
  by_cases h2 : i < 105
  · have h : ∀ x : Fin 171, certCol (70 + (i - 70)) x := checked2 ⟨i - 70, by omega⟩
    rwa [show 70 + (i - 70) = i by omega] at h
  by_cases h3 : i < 140
  · have h : ∀ x : Fin 171, certCol (105 + (i - 105)) x := checked3 ⟨i - 105, by omega⟩
    rwa [show 105 + (i - 105) = i by omega] at h
  have h : ∀ x : Fin 171, certCol (140 + (i - 140)) x := checked4 ⟨i - 140, by omega⟩
  rwa [show 140 + (i - 140) = i by omega] at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma column {j x : ℕ} (hj : j < 173) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2*(∑ i ∈ traceCol x, adj j i) =
    if x = j then factor j else 0 := by
  have hs : (∑ i ∈ I, adj j i) = total j := sums ⟨_,hj⟩
  rw [hs,point_eq hx]
  exact checked (hj) ⟨_,mem_range.mp hx⟩

end OC03Cert

-- Inverse
namespace OC03Cert
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ D.filter (fun x => x ∈ r i), w x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma expansion (d : ℕ → ℝ) {j : ℕ} (hj : j < 173) :
    (∑ i ∈ I, (adj j i : ℝ) * score d i) =
      ∑ x ∈ D, if j = x then (factor j : ℝ) * d x else 0 := by
  have he (i : ℕ) :
      (adj j i : ℝ) * score d i =
        ∑ x ∈ D, ((adj j i : ℝ) - 2 * if x ∈ r i then (adj j i : ℝ) else 0) * d x := by
    rw [score,sum_filter]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  have hx (x) (h : x ∈ D) : (∑ i ∈ I, ((adj j i : ℝ) -
      2 * if x ∈ r i then (adj j i : ℝ) else 0) * d x) =
      if j = x then (factor j:ℝ)*d x else 0 := by
    have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2*(∑ i ∈ traceCol x,(adj j i : ℝ)) =
        if x = j then (factor j:ℝ) else 0 := by exact_mod_cast column hj h
    rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
    unfold traceCol at hc
    simp only [hc,ite_mul,zero_mul,eq_comm (a:=x)]
  exact sum_congr rfl hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  have hx' : x < 171 := mem_range.mp hx
  have eq := expansion d (j:=x) (by omega)
  rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero]),sum_ite_eq,ite_eq_left hx] at eq
  have nz : factor x ≠ 0 := factors ⟨x,hx'⟩
  have hn : (factor x : ℝ) ≠ 0 := by exact_mod_cast nz
  exact (mul_eq_zero.mp eq.symm).resolve_left hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
def vec (i : ℕ) (l : Fin 2) := adj (171 + l.val) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma annihilate (d : ℕ → ℝ) (l : Fin 2) :
    ∑ i ∈ I, (vec i l : ℝ) * score d i = 0 := by
  unfold vec
  rw [expansion d (by omega)]
  refine sum_eq_zero fun x hx => ?_
  have : x < 171 := mem_range.mp hx
  rw [ite_eq_right (by omega)]


set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
lemma cover : ∀ i : Fin 175, ∃ l : Fin 2, vec i l ≠ 0 := by decide +kernel
end OC03Cert

-- Rank
namespace OC03Cert
open Finset
set_option maxHeartbeats 4000000 in
lemma lin_score (d : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ D, if x ∈ r i then -d x else d x) = score d i := by
  rw [score, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring
set_option maxHeartbeats 4000000 in
lemma erase_rank : ∀ E ∈ I.image r, ∀ d : ℕ → ℝ,
    (∀ U ∈ (I.image r).erase E, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) →
    ∀ x ∈ D, d x = 0 := by
  intro E hE d h
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have vanish (i) (hi : i ∈ I) (ne : i ≠ e) : score d i = 0 := by
    rw [← lin_score]
    exact h (r i) (mem_erase.mpr ⟨fun eq => ne (distinct hi he eq),mem_image_of_mem r hi⟩)
  obtain ⟨l,hl⟩ := cover ⟨e,mem_range.mp he⟩
  have nz : (vec e l : ℝ) ≠ 0 := by
    have hn : vec e l ≠ 0 := hl
    exact_mod_cast hn
  have eq := annihilate d l
  rw [sum_eq_single_of_mem e he (fun i hi ne => by rw [vanish i hi ne,mul_zero])] at eq
  apply from_zero d
  intro i hi
  by_cases ne : i = e
  · subst i
    exact (mul_eq_zero.mp eq).resolve_left nz
  exact vanish i hi ne
end OC03Cert


namespace OC03Cert
open Finset

/-- Two independent checks recover the erased entries. -/
lemma two_zero {x y a b c f : ℝ} (ha : a * x + b * y = 0)
    (hc : c * x + f * y = 0) (hn : a * f ≠ c * b) : x = 0 ∧ y = 0 := by
  have hx : (a * f - c * b) * x = 0 := by linear_combination f * ha - b * hc
  have hy : (a * f - c * b) * y = 0 := by linear_combination a * hc - c * ha
  exact ⟨(mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hn),
    (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hn)⟩

lemma erase_pair (I : Finset ℕ) (u v : ℕ → ℤ)
    (minor : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → u i * v j ≠ v i * u j)
    (s : ℕ → ℝ) (hu : ∑ i ∈ I, (u i : ℝ) * s i = 0)
    (hv : ∑ i ∈ I, (v i : ℝ) * s i = 0) (E : Finset ℕ) (hE : E ∈ I.powersetCard 2)
    (hs : ∀ i ∈ I \ E, s i = 0) : ∀ i ∈ I, s i = 0 := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hE
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp card
  have hi : i ∈ I := sub (by simp)
  have hj : j ∈ I := sub (by simp)
  have restrict (w : ℕ → ℤ) (h : ∑ k ∈ I, (w k : ℝ) * s k = 0) :
      (w i : ℝ) * s i + (w j : ℝ) * s j = 0 := by
    rwa [← sum_subset sub (fun k hk hn => by rw [hs k (mem_sdiff.mpr ⟨hk, hn⟩), mul_zero]),
      sum_pair ne] at h
  obtain ⟨si, sj⟩ := two_zero (restrict u hu) (restrict v hv) (by exact_mod_cast minor i hi j hj ne)
  intro k hk
  by_cases h : k ∈ ({i, j} : Finset ℕ)
  · simp only [mem_insert, mem_singleton] at h
    grind
  exact hs k (mem_sdiff.mpr ⟨hk, h⟩)

end OC03Cert

namespace OC03Cert
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000000 in
lemma minors : ∀ i j : Fin 175, i.val ≠ j.val →
    vec i 0 * vec j 1 ≠ vec i 1 * vec j 0 := by decide +kernel

lemma two_erasures (E : Finset ℕ) (hE : E ∈ I.powersetCard 2) (d : ℕ → ℝ)
    (h : ∀ i ∈ I \ E, (∑ x ∈ D, if x ∈ r i then -d x else d x) = 0) :
    ∀ x ∈ D, d x = 0 := by
  apply from_zero d
  exact erase_pair I (fun i => vec i 0) (fun i => vec i 1)
    (fun i hi j hj => minors ⟨i, mem_range.mp hi⟩ ⟨j, mem_range.mp hj⟩)
    (score d) (annihilate d 0) (annihilate d 1) E hE
    (fun i hi => (lin_score d i).symm.trans (h i hi))

end OC03Cert

open OC03Cert

set_option maxRecDepth 4096 in
private lemma triple_logic (A B C : Prop) :
    ((A ↔ ¬ B) ∧ ¬ (B ↔ ¬ C)) ↔ ((A ↔ ¬ B) ∧ (A ↔ ¬ C)) := by
  tauto

set_option maxRecDepth 4096 in
theorem Conjectures.TriangleLogSaving.Oc03 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
∃ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner ∧ tests (I.image r) ∧
  ∀ E ∈ I.powersetCard 2, ∀ d : ℕ → ℝ, (∀ i ∈ I \ E, lin (r i) d = 0) → ∀ x ∈ D, d x = 0) := by
  refine ⟨OC03Cert.r, OC03Cert.owner, ⟨inside, ?_, three, four, sizes, doubles, children, siblings, leak,
    encoded, separate_gaps⟩, ⟨?_, erase_rank⟩, two_erasures⟩
  · exact (Finset.card_image_of_injOn distinct).trans (Finset.card_range 175)
  intro x hx y hy z hz xy xz yz
  have hc : ∀ u ∈ OC03Cert.D, traceCol u = points u := fun _ h => point_eq h
  constructor
  · have b := cut hc passes hx hy hy hz xy (by omega)
    have e : H.filter (OC03Cert.cond x y y z) =
        H.filter (fun U => OC03Cert.sep U x y ∧ OC03Cert.sep U x z) := by
      ext U
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => triple_logic (x ∈ U) (y ∈ U) (z ∈ U)
    rw [e] at b
    exact b
  · intro w hw wx wy wz
    exact cut hc passes hx hy hz hw xy (by omega)
