import Conjectures.TriangleLogSaving.Pa05.Dim.UpperGeometry
import Conjectures.TriangleLogSaving.Pa05.Dim.UpperAlgebra
import Conjectures.TriangleLogSaving.Pa05.Dim.Criterion

/- SPDX-License-Identifier: Apache-2.0
   For an unequal collision the old support is a catalog entry. A
   changing supplemental sign forces both members of a pair to cross it.
   With three old changes the new row cannot bisect the same strictly
   positive mass. The old and new null equations then fix a unique ray. -/
namespace CollisionSpan
open XFour Finset Up
open scoped Classical

theorem upper_direction (k : ℕ) (_hk : k < 42) (hc : criterion k)
    (out : fix k ∉ M)
    (free : ∀ F ∈ (insert (fix k) M).powersetCard 4,
      ¬ ∃ m, pos m ∧ ∀ U ∈ F, sc m U = 0)
    (rp : response (extra k) (fix k) (den k))
    (x y : ℕ → ℝ) (hx : pos x) (hy : pos y) (same : equalOn (insert (fix k) M) x y)
    (ne : ¬ ∀ i ∈ D, x i = y i) :
    ∃ n ∈ lit k, ∃ t : ℝ, obs x y = t • seed (S n) (valAt k n) := by
  have old (i) (hi : i ∈ I) : sc x (r i) ^ 2 = sc y (r i) ^ 2 :=
    same _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  have fa := same _ (mem_insert_self _ _)
  have pm : pos (x+y) := fun i hi => add_pos (hx i hi) (hy i hi)
  obtain ⟨n,hn,eq⟩ := mem_image.mp (insideTable x y hx hy old ne)
  let s := fun i => sc (x-y) (r i)
  have sub : S n ⊆ I := eq.symm ▸ filter_subset ..
  have pins (i : ℕ) (hi : i ∈ S n) : s i ≠ 0 := by
    unfold s
    rw [difference,sub_ne_zero]
    rw [eq] at hi
    exact (mem_filter.mp hi).2
  have cover (i : ℕ) (hi : i ∈ I) (nz : s i ≠ 0) : i ∈ S n := by
    rw [eq]
    refine mem_filter.mpr ⟨hi,?_⟩
    unfold s at nz
    rwa [difference,sub_ne_zero] at nz
  have half (i) (hi : i ∈ S n) : sc (x+y) (r i) = 0 :=
    bisect (old i (sub hi)) (pins i hi)
  have us := response_eqn sub cover u (annihilate _ _ neutral_u (x-y))
  have weighted (q : sc (x-y) (fix k) = 0) : ∑ i ∈ S n, (extra k i : ℝ) * s i = 0 := by
    apply response_eqn sub cover
    unfold s
    rw [rp.2,q,mul_zero]
  have fold {t : ℝ} (h : ∀ i ∈ S n, s i = t * valAt k n i) :
      obs x y = t • seed (S n) (valAt k n) := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,obs,seed,← difference]
    by_cases hi : i.val ∈ S n
    · rw [ite_eq_left hi]
      exact h _ hi
    · have z : s i.val = 0 := by_contra fun nz =>
        hi (cover i.val (mem_range.mpr i.isLt) nz)
      rw [ite_eq_right hi,mul_zero]
      exact z
  have spec := hc.2.2.2.2 n hn
  obtain ⟨ij,jk⟩ := coord_ordered n hn
  let i := coord n 0
  let j := coord n 1
  let z := coord n 2
  have hi : i ∈ S n := by unfold S; split <;> exact mem_insert_self ..
  have hj : j ∈ S n := by unfold S; split <;> simp [j]
  unfold upperSpec at spec
  dsimp only at spec
  by_cases sh : z = 181
  · have a : S n = {i,j} := ite_eq_left sh
    rw [ite_eq_left sh] at spec
    have ext : sc (x-y) (fix k) ≠ 0 := by
      intro ze
      have ui := collapse_two (f := fun l => (u l:ℝ)) a ij us
      have pi := collapse_two (f := fun l => (extra k l:ℝ)) a ij (weighted ze)
      exact pins i hi (pair_det (s := s) spec.1 ui pi).1
    have mid := bisect fa ext
    have cross (l) (hl : l ∈ S n) : fits (r l) (fix k) :=
      extra_cross (sub hl) hc.1 out hc.2.1 pm (half _ hl) mid
    have inL := spec.2 (cross i hi) (cross j hj)
    have data := (hc.2.2.2.1 n inL).2.1
    obtain ⟨t,h⟩ := pair_scale a ij us data
    exact ⟨n,inL,t,fold h⟩
  · have a : S n = {i,j,z} := ite_eq_right sh
    rw [ite_eq_right sh] at spec
    have card : (S n).card = 3 := by
      have ni : i ∉ ({j,z} : Finset ℕ) := by
        rw [mem_insert,mem_singleton,not_or]
        exact ⟨ij.ne,(ij.trans jk).ne⟩
      have nj : j ∉ ({z} : Finset ℕ) := by
        rw [mem_singleton]
        exact jk.ne
      rw [a,card_insert_of_notMem ni,card_insert_of_notMem nj,card_singleton]
    have ex := weighted (triple_quiet sub out card free pm half fa)
    have vs := response_eqn sub cover v (annihilate _ _ neutral_v (x-y))
    obtain ⟨det,inL⟩ := spec (determinant_zero a ij jk (pins i hi) us vs ex)
    have data := hc.2.2.2.1 n inL
    obtain ⟨t,h⟩ := triple_scale a ij jk det us ex data.2.1 (data.2.2.1 sh)
    exact ⟨n,inL,t,fold h⟩

end CollisionSpan
