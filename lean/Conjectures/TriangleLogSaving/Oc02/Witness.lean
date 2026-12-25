import Mathlib
import Conjectures.TriangleLogSaving.Oc02.Design

/- SPDX-License-Identifier: Apache-2.0
The signals have a common midpoint whose mass on each of rows 116,
145 and 157 is half its total mass. Their difference is killed by
all remaining rows. The identity for the signed form follows OC01
by constx1337 (af48703d9b).
-/
namespace OC02Cert
open Finset
noncomputable section
def lin (U : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

lemma lin_eq_sub {U : Finset ℕ} (hU : U ⊆ D) (w : ℕ → ℝ) :
    lin U w = (∑ x ∈ D, w x) - 2 * (∑ x ∈ U, w x) := by
  unfold lin
  have h1 : (∑ x ∈ D, if x ∈ U then -w x else w x) =
      (∑ x ∈ D, w x) - 2 * (∑ x ∈ D, if x ∈ U then w x else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hfilt : D.filter (fun x => x ∈ U) = U := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hU hx, hx⟩⟩
  rw [h1, ← Finset.sum_filter, hfilt]

end

def leftSignal : List ℤ := [60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 52, 60, 60, 60, 60, 60, 60, 60, 62, 62, 60, 60, 60, 58, 78, 78, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 42, 60, 68, 68, 60, 60, 60, 84, 36, 36, 84, 84, 126, 36, 60, 43, 63, 43, 52, 51, 85, 60, 66, 54, 54, 66, 54, 66, 34, 18, 64, 50, 50, 85, 54, 66, 52, 56, 33, 9819, 85, 35, 35, 35, 85, 85, 32, 47, 76, 46, 84, 54, 66, 66, 66, 54, 54, 69, 40, 69, 51, 51, 51, 69, 69, 51, 69, 69, 69, 51, 51, 54, 66, 66, 49, 71, 71, 66, 54, 54, 71, 49, 49, 87, 68, 55, 46, 51, 45, 78, 82, 34, 94, 48, 79, 62, 68, 52, 52, 52, 68, 68, 68, 52, 52, 68, 52, 52, 68, 68, 52, 68, 68, 75, 55, 89, 65, 83, 41, 1, 71, 48, 70, 37, 52, 46, 29, 78, 119, 78]
def rightSignal : List ℤ := [60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 68, 60, 60, 60, 60, 60, 60, 60, 58, 58, 60, 60, 60, 62, 42, 42, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 78, 60, 52, 52, 60, 60, 60, 36, 84, 84, 36, 36, 114, 84, 60, 77, 57, 77, 68, 69, 35, 60, 54, 66, 66, 54, 66, 54, 86, 102, 56, 70, 70, 35, 66, 54, 68, 64, 87, 9741, 35, 85, 85, 85, 35, 35, 88, 73, 44, 74, 36, 66, 54, 54, 54, 66, 66, 51, 80, 51, 69, 69, 69, 51, 51, 69, 51, 51, 51, 69, 69, 66, 54, 54, 71, 49, 49, 54, 66, 66, 49, 71, 71, 33, 52, 65, 74, 69, 75, 42, 38, 86, 26, 72, 41, 58, 52, 68, 68, 68, 52, 52, 52, 68, 68, 52, 68, 68, 52, 52, 68, 52, 52, 45, 65, 31, 55, 37, 79, 119, 49, 72, 50, 83, 68, 74, 91, 42, 1, 42]
def a (x : ℕ) : ℤ := leftSignal.getD x 0
def b (x : ℕ) : ℤ := rightSignal.getD x 0

def readZ (f : ℕ → ℤ) (i : ℕ) := 20040 - 2 * ∑ x ∈ r i, f x

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
lemma witnessOK :
    (∀ x ∈ D, 0 < a x ∧ 0 < b x) ∧ a 13 ≠ b 13 ∧
    (∑ x ∈ D, a x) = 20040 ∧ (∑ x ∈ D, b x) = 20040 ∧
    ∀ i ∈ I, readZ a i ^ 2 = readZ b i ^ 2 := by decide +kernel

lemma real_read (f : ℕ → ℤ) (h : (∑ x ∈ D, f x) = 20040)
    {i : ℕ} (hi : i ∈ I) :
    lin (r i) (fun x => (f x : ℝ)) = (readZ f i : ℝ) := by
  rw [lin_eq_sub (inside i hi), ← Int.cast_sum, h]
  simp [readZ]

lemma example_pair :
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
      (∃ x ∈ D, w x ≠ v x) ∧
      ∀ i ∈ I, lin (r i) w ^ 2 = lin (r i) v ^ 2 := by
  obtain ⟨hp, hn, ha, hb, he⟩ := witnessOK
  refine ⟨fun x => (a x : ℝ), fun x => (b x : ℝ), ?_, ⟨13, by decide, ?_⟩, ?_⟩
  · simpa only [Int.cast_pos] using hp
  · exact fun h => hn (Int.cast_injective (α := ℝ) h)
  · intro i hi
    rw [real_read a ha hi, real_read b hb hi, ← Int.cast_pow, ← Int.cast_pow, he i hi]
end OC02Cert
