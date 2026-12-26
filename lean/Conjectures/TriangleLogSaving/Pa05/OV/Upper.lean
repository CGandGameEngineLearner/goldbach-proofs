import Conjectures.TriangleLogSaving.Pa05.OV.Expand
import Conjectures.TriangleLogSaving.Pa05.OV.Classify
import Conjectures.TriangleLogSaving.Pa05.OV.Positive
import Conjectures.TriangleLogSaving.Pa05.OV.Graph

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

private def neutral (z : ℕ → ℤ) (s : ℤ) : Prop :=
  (∑ i ∈ I, z i) = s ∧ ∀ x ∈ D, s - 2 * (∑ i ∈ pts x, z i) = 0
private instance (z : ℕ → ℤ) (s : ℤ) : Decidable (neutral z s) := by
  unfold neutral
  infer_instance

private lemma annihilate (z : ℕ → ℤ) (s : ℤ) (hz : neutral z s) (d : ℕ → ℝ) :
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
private lemma neutral_u : neutral u (-150012) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
private lemma neutral_v : neutral v (-12) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
private lemma neutral_w : neutral w (-12) := by decide +kernel

lemma difference (a b : ℕ → ℝ) (i : ℕ) :
    sc (a-b) (r i) = sc a (r i) - sc b (r i) := by
  unfold sc
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split <;> ring

lemma insideTable (a b : ℕ → ℝ)
    (ha : ∀ x ∈ D, 0 < a x) (hb : ∀ x ∈ D, 0 < b x)
    (eq : ∀ i ∈ I, sc a (r i)^2 = sc b (r i)^2)
    (hn : ¬ ∀ x ∈ D, a x = b x) :
    (I.filter fun i => sc a (r i) ≠ sc b (r i)) ∈ catalog := by
  classical
  let s := fun t => sc (a-b) (r t)
  let T := I.filter fun i => s i ≠ 0
  have same : (I.filter fun i => sc a (r i) ≠ sc b (r i)) = T := by
    simp only [T,s,difference,ne_eq,sub_eq_zero]
  rw [same]
  have ti : T ⊆ I := filter_subset ..
  have te : T.Nonempty := by
    by_contra empty
    have hd : ∀ i ∈ I, sc (a-b) (r i) = 0 :=
      fun i hi => by_contra fun p => empty ⟨i,mem_filter.mpr ⟨hi,p⟩⟩
    exact hn fun x hx => sub_eq_zero.mp (inject _ hd x hx)
  have pos : ∀ x ∈ D, 0 < (a+b) x := fun x hx => add_pos (ha x hx) (hb x hx)
  have active (i : ℕ) (hi : i ∈ T) :=
    middle a b (ti hi) (eq i (ti hi)) (mem_filter.mp hi).2
  obtain ⟨i,hi,j,hij,k,hjk,ij,jk,hj,hk,sub⟩ :=
    extend ti te (fun i a j b lt => closeRows _ pos (ti a) (ti b) lt (active i a) (active j b))
  have nz : s i ≠ 0 ∨ s j ≠ 0 ∨ s k ≠ 0 := by
    obtain ⟨l,hl⟩ := te
    have r := sub hl
    simp only [mem_insert,mem_singleton] at r
    have ns : s l ≠ 0 := (mem_filter.mp hl).2
    rcases r with rfl|rfl|rfl <;> simp [ns]
  have restr : T = ({i,j,k} : Finset ℕ).filter (fun t => s t ≠ 0) := by
    refine Subset.antisymm (fun x hx => mem_filter.mpr ⟨sub hx,(mem_filter.mp hx).2⟩) ?_
    have incl : ({i,j,k} : Finset ℕ) ⊆ I :=
      insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    exact fun x hx => mem_filter.mpr ⟨incl (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  rw [restr]
  have f := triple s hi hj hk ij jk (fun t ht n => sub (mem_filter.mpr ⟨ht,n⟩))
  exact classify s i j k hi hj hk hij hjk
    (f u (annihilate _ _ neutral_u (a-b))) (f v (annihilate _ _ neutral_v (a-b)))
    (f w (annihilate _ _ neutral_w (a-b))) nz

end XFour
