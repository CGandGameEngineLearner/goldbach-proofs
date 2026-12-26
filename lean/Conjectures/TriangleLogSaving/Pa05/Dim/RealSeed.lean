import Conjectures.TriangleLogSaving.Pa05.Dim.Base

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OV/Combine, OV/Lower, and Nx01 by lausegeorge,
   goldbach-proofs commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
   Symmetric perturbations by d / 2 give precisely the prescribed
   readout difference, including its overall scale. -/
namespace CollisionSpan
open XFour Finset
open scoped Classical

set_option maxRecDepth 16384 in
private lemma real_dominates {P : Finset ℕ} (d m : ℕ → ℝ) (hm : ∀ i ∈ P, 0 < m i) :
    ∃ k : ℝ, ∀ x ∈ P, |d x| < k * m x := by
  refine ⟨1 + ∑ x ∈ P, |d x| / m x, ?_⟩
  intro x hx
  have hle : |d x| / m x ≤ ∑ y ∈ P, |d y| / m y :=
    single_le_sum (f := fun y => |d y| / m y)
      (fun y hy => div_nonneg (abs_nonneg _) (hm y hy).le) hx
  have hm' : |d x| / m x < 1 + ∑ y ∈ P, |d y| / m y :=
    lt_of_le_of_lt hle (lt_add_of_pos_left _ one_pos)
  exact (div_lt_iff₀ (hm x hx)).mp hm'

lemma realize_readings {S : Finset ℕ} {f : ℕ → ℤ} (data : goodSeed S f) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, sc d (r i) = if i ∈ S then (f i : ℝ) else 0 := by
  apply XFour.realize
  intro j hj nj
  have ran : j ∈ Ico 171 181 := mem_Ico.mpr ⟨Nat.le_of_not_lt (mt mem_range.mpr nj),mem_range.mp hj⟩
  rw [← sum_subset data.1]
  · have hh := congrArg (fun z : ℤ => (z : ℝ)) (data.2.2 j ran)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at hh
    refine Eq.trans (sum_congr rfl ?_) hh
    intro i hin
    rw [ite_eq_left hin]
  · intro i _ ho
    rw [ite_eq_right ho,mul_zero]

lemma realize_difference {G : Finset (Finset ℕ)} {m d : ℕ → ℝ}
    (hm : pos m) (balanced : ∀ C ∈ G, sc d C = 0 ∨ sc m C = 0) :
    dir G (fun i => sc d (r i.val)) := by
  obtain ⟨k,large⟩ := real_dominates (P := D) d m hm
  let a := fun x => k * m x + (1/2:ℝ) * d x
  let b := fun x => k * m x + (-1/2:ℝ) * d x
  have read (s : ℝ) (U : Finset ℕ) :
      sc (fun x => k * m x + s * d x) U = k * sc m U + s * sc d U := by
    unfold sc
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> ring
  refine ⟨a,b,?_,?_,?_,?_⟩
  · intro x hx
    dsimp [a]
    obtain ⟨l,rh⟩ := abs_lt.mp (large x hx)
    linarith only [l,rh]
  · intro x hx
    dsimp [b]
    obtain ⟨l,rh⟩ := abs_lt.mp (large x hx)
    linarith only [l,rh]
  · intro C hc
    unfold a b
    rw [read,read]
    rcases balanced C hc with z|z <;> rw [z] <;> ring
  · funext i
    simp only [obs,a,b,read]
    ring

theorem realize_base {S : Finset ℕ} {f : ℕ → ℤ} (data : goodSeed S f)
    (posm : ∃ m, pos m ∧ (∀ i ∈ S, sc m (r i) = 0)) :
    seed S f ∈ space M := by
  obtain ⟨m,hm,hb⟩ := posm
  obtain ⟨d,hd⟩ := realize_readings data
  have eq : seed S f = fun i => sc d (r i.val) := by
    funext i
    exact (hd i.val (mem_range.mpr i.isLt)).symm
  rw [eq]
  apply Submodule.subset_span
  refine realize_difference hm ?_
  intro C hC
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
  by_cases h : i ∈ S
  · exact Or.inr (hb i h)
  · exact Or.inl (by rw [hd i hi,ite_eq_right h])

theorem realize_seed {A S : Finset ℕ} {f p : ℕ → ℤ} {den : ℤ}
    (data : goodSeed S f) (rp : response p A den)
    (posm : ∃ m, pos m ∧ (∀ i ∈ S, sc m (r i) = 0) ∧
      ((∑ i ∈ S, p i * f i) = 0 ∨ sc m A = 0)) :
    seed S f ∈ space (insert A M) := by
  obtain ⟨m,hm,hb,last⟩ := posm
  obtain ⟨d,hd⟩ := realize_readings data
  have eq : seed S f = fun i => sc d (r i.val) := by
    funext i
    exact (hd i.val (mem_range.mpr i.isLt)).symm
  rw [eq]
  apply Submodule.subset_span
  refine realize_difference hm ?_
  intro C hC
  rcases mem_insert.mp hC with rfl | old
  · rcases last with h | h
    · left
      have z := congrArg (fun t : ℤ => (t : ℝ)) h
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at z
      have ht := rp.2 d
      rw [← sum_subset data.1] at ht
      · have total : ∑ i ∈ S, (p i : ℝ) * sc d (r i) = 0 := by
          refine Eq.trans (sum_congr rfl ?_) z
          intro i hi
          rw [hd i (data.1 hi),ite_eq_left hi]
        have nz : (den : ℝ) ≠ 0 := by exact_mod_cast rp.1
        exact (mul_eq_zero.mp (ht.symm.trans total)).resolve_left nz
      · intro i hi out
        rw [hd i hi,ite_eq_right out,mul_zero]
    · exact Or.inr h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp old
    by_cases h : i ∈ S
    · exact Or.inr (hb i h)
    · exact Or.inl (by rw [hd i hi,ite_eq_right h])

end CollisionSpan
