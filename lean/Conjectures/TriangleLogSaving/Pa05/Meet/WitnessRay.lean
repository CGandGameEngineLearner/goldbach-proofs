import Conjectures.TriangleLogSaving.Pa05.Meet.WitnessSetup

/- SPDX-License-Identifier: Apache-2.0
   On a three-row support the first old annihilator has no zero
   coefficient. It determines the third ordinate from the other two.
   A vanishing two-by-two determinant thus synchronizes the entire ray. -/
namespace CollisionSpan.Wit
open XFour Finset
open scoped Classical

lemma same_ray {k l n : ℕ} (ck : criterion k) (cl : criterion l)
    (hn : n ∈ core) (dep : ¬ independentAt k l n) :
    ∃ b : ℝ, ∀ i ∈ S n, (valAt k n i : ℝ) = b * valAt l n i := by
  have pk := ck.2.2.2.1 n (mem_union_left _ hn)
  have pl := cl.2.2.2.1 n (mem_union_left _ hn)
  have a := pk.2.1
  have z := pl.2.1
  let i := coord n 0
  let j := coord n 1
  let h := coord n 2
  have first : i ∈ S n := labels.1
  have shape : S n = {i,j,h} := ite_eq_right (core_info n hn).1
  have last : h ∈ S n := by rw [shape];simp
  obtain ⟨ij,jh⟩ := Up.coord_ordered n (mem_range.mpr pk.1)
  have det : valAt k n i * valAt l n j = valAt k n j * valAt l n i := by
    exact by_contra fun ne => dep ne
  have rel : (valAt k n i : ℝ)*valAt l n j = (valAt k n j : ℝ)*valAt l n i :=
    by exact_mod_cast det
  have nz : (valAt l n i : ℝ) ≠ 0 := by exact_mod_cast z.2.1 i first
  let b : ℝ := valAt k n i / (valAt l n i : ℝ)
  have hi : (valAt k n i : ℝ) = b * valAt l n i := (div_mul_cancel₀ _ nz).symm
  have hj : (valAt k n j : ℝ) = b * valAt l n j := by
    apply mul_right_cancel₀ nz
    rw [←rel,hi]
    ring
  have u1 := Up.collapse_three (f := fun x => (u x:ℝ)) (s := fun x => (valAt k n x:ℝ))
    shape ij jh (Up.seed_eqn a)
  have u2 := Up.collapse_three (f := fun x => (u x:ℝ)) (s := fun x => (valAt l n x:ℝ))
    shape ij jh (Up.seed_eqn z)
  have uh : (u h : ℝ) ≠ 0 := by exact_mod_cast (roots h (a.1 last)).1
  refine ⟨b,?_⟩
  intro x hx
  rw [shape,mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hi
  · exact hj
  · rw [hi,hj] at u1
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left uh
    linear_combination u1 - b*u2

lemma quiet_if_prop {k l n : ℕ} {d : ℕ → ℝ} (cl : criterion l)
    (hn : n ∈ core)
    (hd : ∀ i ∈ I, sc d (r i) = if i ∈ S n then (valAt k n i:ℝ) else 0)
    (prop : ∃ b : ℝ, ∀ i ∈ S n, (valAt k n i : ℝ) = b * valAt l n i) :
    sc d (fix l) = 0 := by
  obtain ⟨b,hb⟩ := prop
  have a := cl.2.2.2.1 n (mem_union_left _ hn)
  have eq : (∑ i ∈ S n, (extra l i : ℝ) * (valAt l n i : ℝ)) = 0 := by
    exact_mod_cast a.2.2.1 (core_info n hn).1
  have ht := (read_fix cl).2 d
  have nz : (den l : ℝ) ≠ 0 := by exact_mod_cast (read_fix cl).1
  apply (mul_eq_zero.mp ?_).resolve_left nz
  rw [← ht,← sum_subset a.2.1.1]
  · calc
      _ = b * (∑ i ∈ S n, (extra l i : ℝ) * (valAt l n i : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [hd i (a.2.1.1 hi),ite_eq_left hi,hb i hi]
        ring
      _ = 0 := by rw [eq,mul_zero]
  · intro i hi out
    rw [hd i hi,ite_eq_right out,mul_zero]

lemma quiet_extra {k n : ℕ} {x y : ℕ → ℝ} (ck : criterion k)
    (hn : n ∈ core) (eq : obs x y = vector k n) : sc x (fix k) = sc y (fix k) := by
  have d (i : ℕ) (hi : i ∈ I) :
      sc (x-y) (r i) = if i ∈ S n then (valAt k n i:ℝ) else 0 := by
    rw [difference]
    exact congrFun eq ⟨i,mem_range.mp hi⟩
  have e := quiet_if_prop ck hn d ⟨1,fun _ _ => (one_mul _).symm⟩
  rwa [Up.sc_sub,sub_eq_zero] at e

end CollisionSpan.Wit
