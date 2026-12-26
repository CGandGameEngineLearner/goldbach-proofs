import Conjectures.TriangleLogSaving.Pa05.Dim.UpperLinear

/- SPDX-License-Identifier: Apache-2.0
   Two nonzero coordinates satisfying one null equation determine a ray.
   Three coordinates satisfying two equations with a nonzero minor do too. -/
namespace CollisionSpan.Up
open XFour Finset

lemma pair_det {i j : ℕ} {p : ℕ → ℤ} {s : ℕ → ℝ}
    (det : u i * p j - u j * p i ≠ 0)
    (a : (u i : ℝ) * s i + (u j : ℝ) * s j = 0)
    (b : (p i : ℝ) * s i + (p j : ℝ) * s j = 0) :
    s i = 0 ∧ s j = 0 := by
  have nz : (u i : ℝ) * p j - (u j : ℝ) * p i ≠ 0 := by exact_mod_cast det
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left nz
    linear_combination (p j:ℝ)*a - (u j:ℝ)*b
  · apply (mul_eq_zero.mp ?_).resolve_left nz
    linear_combination (u i:ℝ)*b - (p i:ℝ)*a

lemma collapse_two {i j : ℕ} {T : Finset ℕ} {f s : ℕ → ℝ}
    (a : T = {i,j}) (ne : i < j) (h : ∑ x ∈ T, f x * s x = 0) :
    f i * s i + f j * s j = 0 := by
  rw [a,sum_insert (by simp [ne.ne]),sum_singleton] at h
  exact h

lemma collapse_three {i j k : ℕ} {T : Finset ℕ} {f s : ℕ → ℝ}
    (a : T = {i,j,k}) (ij : i < j) (jk : j < k) (h : ∑ x ∈ T, f x * s x = 0) :
    f i * s i + f j * s j + f k * s k = 0 := by
  rw [a,sum_insert (by simp [ij.ne,(ij.trans jk).ne]),sum_insert (by simp [jk.ne]),
    sum_singleton,← add_assoc] at h
  exact h

lemma pair_scale {i j : ℕ} {T : Finset ℕ} {s : ℕ → ℝ} {f : ℕ → ℤ}
    (a : T = {i,j}) (ij : i < j)
    (h : ∑ x ∈ T, (u x : ℝ) * s x = 0)
    (data : goodSeed T f) :
    ∃ c : ℝ, ∀ x ∈ T, s x = c * f x := by
  have hi : i ∈ T := a.symm ▸ mem_insert_self ..
  have hj : j ∈ T := a.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have p := collapse_two (f := fun x => (u x:ℝ)) a ij h
  have q := collapse_two (f := fun x => (u x:ℝ)) (s := fun x => (f x:ℝ)) a ij (seed_eqn data)
  have nz : (u i:ℝ) ≠ 0 := by exact_mod_cast (roots i (data.1 hi)).1
  have fj : (f j:ℝ) ≠ 0 := by exact_mod_cast data.2.1 j hj
  let c := s j / f j
  have e : s j = c * f j := (div_mul_cancel₀ _ fj).symm
  refine ⟨c,?_⟩
  intro x hx
  rw [a,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · rw [e] at p
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left nz
    linear_combination p - c*q
  · exact e

lemma triple_scale {i j k : ℕ} {T : Finset ℕ} {s : ℕ → ℝ} {f p : ℕ → ℤ}
    (a : T = {i,j,k}) (ij : i < j) (jk : j < k)
    (det : u i * p j - u j * p i ≠ 0)
    (h : ∑ x ∈ T, (u x : ℝ) * s x = 0) (z : ∑ x ∈ T, (p x : ℝ) * s x = 0)
    (data : goodSeed T f) (pz : ∑ x ∈ T, p x * f x = 0) :
    ∃ c : ℝ, ∀ x ∈ T, s x = c * f x := by
  have hk : k ∈ T := by rw [a]; simp
  have fk : (f k:ℝ) ≠ 0 := by exact_mod_cast data.2.1 k hk
  let c := s k / f k
  have e : s k = c * f k := (div_mul_cancel₀ _ fk).symm
  let d := fun x => s x - c * (f x : ℝ)
  have zz : ∑ x ∈ T, (p x : ℝ) * (f x : ℝ) = 0 := by exact_mod_cast pz
  have cancel (t : ℕ → ℤ)
      (u1 : ∑ x ∈ T, (t x:ℝ) * s x = 0)
      (u2 : ∑ x ∈ T, (t x:ℝ) * (f x:ℝ) = 0) :
      (t i:ℝ) * d i + (t j:ℝ) * d j = 0 := by
    have l := collapse_three (f := fun x => (t x:ℝ)) a ij jk u1
    have r' := collapse_three (f := fun x => (t x:ℝ)) (s := fun x => (f x:ℝ)) a ij jk u2
    rw [e] at l
    unfold d
    linear_combination l - c*r'
  have both := pair_det (s := d) det (cancel u h (seed_eqn data)) (cancel p z zz)
  refine ⟨c,?_⟩
  intro x hx
  rw [a,mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact sub_eq_zero.mp both.1
  · exact sub_eq_zero.mp both.2
  · exact e

lemma determinant_zero {i j k : ℕ} {T : Finset ℕ} {s : ℕ → ℝ} {p : ℕ → ℤ}
    (a : T = {i,j,k}) (ij : i < j) (jk : j < k) (ne : s i ≠ 0)
    (h : ∑ x ∈ T, (u x : ℝ) * s x = 0) (hv : ∑ x ∈ T, (v x : ℝ) * s x = 0)
    (z : ∑ x ∈ T, (p x : ℝ) * s x = 0) :
    p i * minor j k - p j * minor i k + p k * minor i j = 0 := by
  by_contra hn
  have ez : (((p i * minor j k - p j * minor i k + p k * minor i j):ℤ):ℝ) ≠ 0 :=
    by exact_mod_cast hn
  simp only [minor, Int.cast_add, Int.cast_sub, Int.cast_mul] at ez
  exact ne (nonsingular _ _ _ _ _ _ _ _ _ _ _ _ ez
    (collapse_three (f := fun x => (p x:ℝ)) a ij jk z)
    (collapse_three (f := fun x => (u x:ℝ)) a ij jk h)
    (collapse_three (f := fun x => (v x:ℝ)) a ij jk hv)).1

end CollisionSpan.Up
