import Conjectures.TriangleLogSaving.Pa05.Meet.Base
import Conjectures.TriangleLogSaving.Pa05.Dim.UpperLinear

/- SPDX-License-Identifier: Apache-2.0
   On a common triangle, two independent projected vectors in the
   same plane have nonzero minors on all three coordinate pairs.
   Thus eliminating any one entry realizes the opposite edge. -/
namespace CollisionSpan
open Finset XFour

namespace Forest
lemma core_data {k n : ℕ} (ck : criterion k) (hn : n ∈ core) :
    goodSeed (S n) (valAt k n) :=
  (ck.2.2.2.1 n (mem_union_left _ hn)).2.1

lemma exists_core {k n : ℕ} (ck : criterion k) (hn : n ∈ core) :
    realizes (coreSpan k) (S n) := by
  have hv : vector k n ∈ coreSpan k :=
    Submodule.subset_span (show vector k n ∈ vector k '' (↑core : Set ℕ) from ⟨n,hn,rfl⟩)
  refine ⟨vector k n,hv,?_⟩
  intro i
  by_cases hi : i.val ∈ S n
  · have nz := (core_data ck hn).2.1 _ hi
    simp only [vector,seed,hi,ite_true,ne_eq,Int.cast_eq_zero,nz,not_false_eq_true]
  · simp [vector,seed,hi]

def cross (k l n z i : ℕ) : ℤ :=
  valAt l n z * valAt k n i - valAt k n z * valAt l n i

lemma cross_eqn {k l n : ℕ} (ck : criterion k) (cl : criterion l) (hn : n ∈ core) (z : ℕ) :
    ∑ i ∈ S n, (u i : ℝ) * (cross k l n z i : ℝ) = 0 := by
  have a := Up.seed_eqn (core_data ck hn)
  have b := Up.seed_eqn (core_data cl hn)
  calc
    _ = (valAt l n z : ℝ) * ∑ i ∈ S n, (u i : ℝ) * (valAt k n i : ℝ) -
        (valAt k n z : ℝ) * ∑ i ∈ S n, (u i : ℝ) * (valAt l n i : ℝ) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [cross,Int.cast_sub,Int.cast_mul]
      ring
    _ = 0 := by rw [a,b,mul_zero,mul_zero,sub_self]

lemma at_coord (n : ℕ) : coord n 0 ∈ S n ∧ coord n 1 ∈ S n := by
  unfold S
  split <;> simp

lemma cross_ne {k l n z i j : ℕ} (ck : criterion k) (cl : criterion l)
    (hn : n ∈ core) (ind : independentAt k l n)
    (shape : S n = {z,i,j}) (zi : z ≠ i) (zj : z ≠ j) (ij : i ≠ j) :
    cross k l n z i ≠ 0 ∧ cross k l n z j ≠ 0 := by
  have data := core_data ck hn
  have hz : z ∈ S n := by rw [shape]; simp
  have eq := cross_eqn ck cl hn z
  have zz : cross k l n z z = 0 := by unfold cross; ring
  rw [shape,sum_insert (by simp [zi,zj]),sum_insert (by simp [ij]),
    sum_singleton,zz,Int.cast_zero,mul_zero,zero_add] at eq
  have contra (a : cross k l n z i = 0) (b : cross k l n z j = 0) : False := by
    have vanish (t : ℕ) (ht : t ∈ S n) : cross k l n z t = 0 := by
      rw [shape,mem_insert,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact zz
      · exact a
      · exact b
    have q := vanish _ (at_coord n).1
    have p := vanish _ (at_coord n).2
    unfold cross at q p
    apply ind
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (data.2.1 z hz)
    linear_combination valAt k n (coord n 1) * q - valAt k n (coord n 0) * p
  have un (t : ℕ) (ht : t ∈ S n) : (u t:ℝ) ≠ 0 := by
    exact_mod_cast (roots t (data.1 ht)).1
  constructor
  · intro a
    apply contra a
    rw [a,Int.cast_zero,mul_zero,zero_add] at eq
    exact_mod_cast (mul_eq_zero.mp eq).resolve_left (un j (by rw [shape]; simp))
  · intro b
    apply (fun a => contra a b)
    rw [b,Int.cast_zero,mul_zero,add_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq).resolve_left (un i (by rw [shape]; simp))

lemma edge_real {k l n z i j : ℕ} (ck : criterion k) (cl : criterion l)
    (hn : n ∈ core) (ind : independentAt k l n)
    (shape : S n = {z,i,j}) (zi : z ≠ i) (zj : z ≠ j) (ij : i ≠ j) :
    realizes (one k ⊔ one l) {i,j} := by
  let W := one k ⊔ one l
  have hv : vector k n ∈ W := (show one k ≤ W from le_sup_left)
    (in_space ck (mem_union_left _ hn))
  have hw : vector l n ∈ W := (show one l ≤ W from le_sup_right)
    (in_space cl (mem_union_left _ hn))
  let v := (valAt l n z : ℝ) • vector k n - (valAt k n z : ℝ) • vector l n
  have h : v ∈ W := W.sub_mem (W.smul_mem _ hv) (W.smul_mem _ hw)
  refine ⟨v,h,?_⟩
  intro x
  by_cases hx : x.val ∈ S n
  · have e : v x = (cross k l n z x.val : ℝ) := by
      simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vector,seed,hx,ite_true,cross,
        Int.cast_sub,Int.cast_mul]
    rw [e,ne_eq,Int.cast_eq_zero]
    have both := cross_ne ck cl hn ind shape zi zj ij
    rw [shape,mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with hz|hi|hj
    · have zz : cross k l n z z = 0 := by unfold cross; ring
      simp [hz,zz,zi,zj]
    · simp [hi,both.1]
    · simp [hj,both.2]
  · have no : x.val ∉ ({i,j} : Finset ℕ) := fun he =>
      hx (shape.symm ▸ mem_insert_of_mem he)
    simp [v,vector,seed,hx,no]

end Forest
end CollisionSpan
