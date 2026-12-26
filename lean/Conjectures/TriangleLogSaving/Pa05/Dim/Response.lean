import Conjectures.TriangleLogSaving.Pa05.Dim.Criterion
import Conjectures.TriangleLogSaving.Pa05.Dim.Real

/- SPDX-License-Identifier: Apache-2.0
   Convert the integral coefficient identities on the 171 columns to
   equations for arbitrary real inputs. Column expansion follows the
   calculation adapted from lausegeorge, Nx01, goldbach-proofs commit
   88b09b7f12c5d2683f88a6d290bc242fe1374961. -/
namespace CollisionSpan
open Finset XFour

theorem readout {z : ℕ → ℤ} {s b : ℤ} {A : Finset ℕ}
    (s0 : (∑ i ∈ I, z i) = s)
    (h : ∀ t ∈ D, s - 2 * (∑ i ∈ pts t, z i) = if t ∈ A then -b else b)
    (d : ℕ → ℝ) :
    ∑ i ∈ I, (z i : ℝ) * sc d (r i) = (b : ℝ) * sc d A := by
  unfold sc
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have e := h t ht
  rw [← s0,← ptsOK t ht,sum_filter] at e
  have e' := congrArg (fun a : ℤ => (a : ℝ)) e
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,
    apply_ite (fun a : ℤ => (a : ℝ)),Int.cast_zero,Int.cast_neg] at e'
  have ht' (i : ℕ) : (z i : ℝ) * (if t ∈ r i then -d t else d t) =
      ((z i : ℝ) - 2 * (if t ∈ r i then (z i : ℝ) else 0)) * d t := by
    split <;> ring
  simp_rw [ht']
  rw [← sum_mul,sum_sub_distrib,← mul_sum,e']
  split <;> ring

theorem read_fix {k : ℕ} (check : criterion k) : response (extra k) (fix k) (den k) := by
  obtain ⟨hn,hs,hentry⟩ := check.2.2.1
  exact ⟨hn,readout hs hentry⟩

theorem in_space {k n : ℕ} (check : criterion k) (hn : n ∈ lit k) :
    vector k n ∈ one k := by
  obtain ⟨b,data,silent,meet⟩ := check.2.2.2.1 n hn
  by_cases h : coord n 2 = 181
  · obtain ⟨hi,hj,h₁,h₂,h₃⟩ := meet h
    obtain ⟨m,p,a,b',c⟩ := extra_mid hi hj check.1 check.2.1 h₁ h₂ h₃
    apply realize_seed data (read_fix check)
    refine ⟨m,p,?_,Or.inr c⟩
    intro i hi'
    simp only [S,h,ite_true,mem_insert,mem_singleton] at hi'
    rcases hi' with rfl|rfl
    · exact a
    · exact b'
  · exact quiet_seed data (read_fix check)
      (mem_image_of_mem S (mem_range.mpr b)) (silent h)

end CollisionSpan
