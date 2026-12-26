import Conjectures.TriangleLogSaving.Pa05.Dim.UpperSpec
import Conjectures.TriangleLogSaving.Pa05.Dim.RealSeed

/- SPDX-License-Identifier: Apache-2.0
   Signed column argument from OV/Upper, adapted from
   lausegeorge's Nx01 in goldbach-proofs, commit
   88b09b7f12c5d2683f88a6d290bc242fe1374961.
   The first two projections test proportionality of directions. -/
namespace CollisionSpan.Up
open XFour Finset

def neutral (z : ℕ → ℤ) (s : ℤ) : Prop :=
  (∑ i ∈ I, z i) = s ∧ ∀ x ∈ D, s - 2 * (∑ i ∈ pts x, z i) = 0
instance (z : ℕ → ℤ) (s : ℤ) : Decidable (neutral z s) := by
  unfold neutral
  infer_instance

lemma annihilate (z : ℕ → ℤ) (s : ℤ) (hz : neutral z s) (d : ℕ → ℝ) :
    ∑ i ∈ I, (z i : ℝ) * sc d (r i) = 0 := by
  unfold sc
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  have hc := hz.2 x hx
  rw [← hz.1, ← ptsOK x hx, sum_filter] at hc
  have hcol := congrArg (fun a : ℤ => (a : ℝ)) hc
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
    apply_ite (fun a : ℤ => (a : ℝ)), Int.cast_zero] at hcol
  have ht (i : ℕ) : (z i : ℝ) * (if x ∈ r i then -d x else d x) =
      ((z i : ℝ) - 2 * (if x ∈ r i then (z i : ℝ) else 0)) * d x := by
    split <;> ring
  simp_rw [ht]
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, hcol, zero_mul]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma neutral_u : neutral u (-150012) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma neutral_v : neutral v (-12) := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 65000000 in
theorem coord_ordered : ∀ n ∈ range 682,
    coord n 0 < coord n 1 ∧ coord n 1 < coord n 2 := by decide +kernel

lemma seed_eqn {F : Finset ℕ} {f : ℕ → ℤ} (h : goodSeed F f) :
    ∑ i ∈ F, (u i : ℝ) * (f i : ℝ) = 0 := by
  obtain ⟨d,hd⟩ := realize_readings h
  have eq := annihilate _ _ neutral_u d
  rw [← sum_subset h.1] at eq
  · refine Eq.trans (sum_congr rfl ?_) eq
    intro i hi
    rw [hd i (h.1 hi),ite_eq_left hi]
  · intro i hi out
    rw [hd i hi,ite_eq_right out,mul_zero]

lemma response_eqn {F : Finset ℕ} {s : ℕ → ℝ} (sub : F ⊆ I)
    (cover : ∀ i ∈ I, s i ≠ 0 → i ∈ F)
    (a : ℕ → ℤ) (h : ∑ i ∈ I, (a i : ℝ) * s i = 0) :
    ∑ i ∈ F, (a i : ℝ) * s i = 0 := by
  rw [← sum_subset sub] at h
  · exact h
  · intro i hi out
    have hi0 : s i = 0 := by_contra (fun z => out (cover i hi z))
    rw [hi0,mul_zero]

end CollisionSpan.Up
