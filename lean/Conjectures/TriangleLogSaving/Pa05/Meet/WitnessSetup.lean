import Conjectures.TriangleLogSaving.Pa05.Meet.Base
import Conjectures.TriangleLogSaving.Pa05.Dim.Upper

/- SPDX-License-Identifier: Apache-2.0
   An old collision determines the same catalog label when it is
   observed through each of two added cuts. -/
namespace CollisionSpan.Wit
open XFour Finset
open scoped Classical

set_option maxRecDepth 16384 in
lemma core_info : ∀ n ∈ core, coord n 2 ≠ 181 ∧ (S n).card = 3 := by decide +kernel

set_option maxRecDepth 16384 in
lemma pair_info : ∀ k ∈ range 42, ∀ n ∈ options k, (S n).card = 2 := by decide +kernel

lemma labels {n : ℕ} : coord n 0 ∈ S n ∧ coord n 1 ∈ S n := by
  unfold S
  split <;> simp

noncomputable def changed (x y : ℕ → ℝ) :=
  I.filter fun i => sc x (r i) ≠ sc y (r i)

lemma card_image {T : Finset ℕ} (sub : T ⊆ I) : (T.image r).card = T.card :=
  card_image_of_injOn (fun _ hi _ hj eq => by_contra fun hn =>
    nonrepeat (sub hi) (sub hj) hn eq)

lemma old_image {G F : Finset (Finset ℕ)} {x y : ℕ → ℝ}
    (cover : M ⊆ G) (inside : F ⊆ M)
    (h : (G.filter fun U => sc x U ≠ sc y U) = F) :
    (changed x y).image r = F := by
  ext C
  constructor
  · intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨si,ne⟩ := mem_filter.mp hi
    rw [←h]
    exact mem_filter.mpr ⟨cover (mem_image_of_mem _ si),ne⟩
  · intro hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (inside hf)
    rw [← h] at hf
    exact mem_image_of_mem r (mem_filter.mpr ⟨hi,(mem_filter.mp hf).2⟩)

lemma obs_nz {x y : ℕ → ℝ} (ne : ¬ ∀ i ∈ D, x i = y i) : obs x y ≠ 0 := by
  intro z
  have hz (i : ℕ) (hi : i ∈ I) : sc (x-y) (r i) = 0 := by
    rw [difference]
    exact congrFun z ⟨i,mem_range.mp hi⟩
  exact ne fun i hi => sub_eq_zero.mp (XFour.inject _ hz i hi)

lemma old_eq_support {k n : ℕ} {a : ℝ} {x y : ℕ → ℝ}
    (data : goodSeed (S n) (valAt k n)) (ha : a ≠ 0)
    (eq : obs x y = a • vector k n) : changed x y = S n := by
  ext i
  by_cases hi : i ∈ I
  · have t := congrFun eq ⟨i,mem_range.mp hi⟩
    change sc x (r i) - sc y (r i) = a *
      (if i ∈ S n then (valAt k n i : ℝ) else 0) at t
    rw [changed,mem_filter,and_iff_right hi,←sub_ne_zero,t]
    by_cases h : i ∈ S n
    · have nz : (valAt k n i : ℝ) ≠ 0 := by exact_mod_cast data.2.1 i h
      exact iff_of_true (by rw [ite_eq_left h]; exact mul_ne_zero ha nz) h
    · simp [h]
  · exact iff_of_false (fun h => hi (mem_filter.mp h).1) (fun h => hi (data.1 h))

lemma proportional_eq {n k l : ℕ} {a b : ℝ} (ha : a ≠ 0)
    (sub : S n ⊆ I) (eq : a • vector k n = b • vector l n) :
    ¬ independentAt k l n := by
  have same (i) (hi : i ∈ S n) :
      a * (valAt k n i : ℝ) = b * (valAt l n i : ℝ) := by
    have t := congrFun eq ⟨i,mem_range.mp (sub hi)⟩
    simpa only [Pi.smul_apply,smul_eq_mul,vector,seed,hi,ite_true] using t
  have m := same (coord n 0) labels.1
  have p := same (coord n 1) labels.2
  have z : (valAt k n (coord n 0):ℝ)*valAt l n (coord n 1) =
      (valAt k n (coord n 1):ℝ)*valAt l n (coord n 0) := by
    apply mul_left_cancel₀ ha
    rw [← mul_assoc,m,← mul_assoc a,p]
    ring
  intro nz
  apply nz
  exact_mod_cast z

end CollisionSpan.Wit
