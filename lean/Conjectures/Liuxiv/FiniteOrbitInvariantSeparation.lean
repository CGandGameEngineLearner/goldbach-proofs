import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Action.Prod

/-!
# Separation of finite orbits by invariant functions

The finite group step of Set-up 2.1(4) and Lemma 3.1 of liuxiv:2612.0205v2.
Multiplying all group translates of the complementary function gives
an invariant in every characteristic, even with nontrivial stabilizers.
-/

namespace Liuxiv.FiniteOrbitInvariantSeparation

/-- Construct an interpolant in the given algebra by adding one zero at a time. -/
theorem interpolate_point
    {k X : Type*} [Field k] (A : Subalgebra k (X → k))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (x : X) (s : Finset X) (hx : x ∉ s) :
    ∃ f ∈ A, f x = 1 ∧ ∀ y ∈ s, f y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, rfl, by simp⟩
  | @insert y s hy ih =>
    have hne : x ≠ y := fun h => hx (Finset.mem_insert.mpr (.inl h))
    have hs : x ∉ s := fun h => hx (Finset.mem_insert_of_mem h)
    obtain ⟨f, hf, hfx, hfs⟩ := ih hs
    obtain ⟨g, hg, hxy⟩ := hsep x y hne
    let c := algebraMap k (X → k)
    let u := (g - c (g y)) * c (g x - g y)⁻¹
    have hu : u ∈ A := A.mul_mem (A.sub_mem hg (A.algebraMap_mem _)) (A.algebraMap_mem _)
    have hux : u x = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hxy)
    have huy : u y = 0 := by
      change (g y - g y) * (g x - g y)⁻¹ = 0
      rw [sub_self, zero_mul]
    refine ⟨f * u, A.mul_mem hf hu, ?_, ?_⟩
    · rw [Pi.mul_apply, hfx, hux, one_mul]
    · intro z hz
      rw [Pi.mul_apply]
      rcases Finset.mem_insert.mp hz with rfl | h
      · rw [huy, mul_zero]
      · rw [hfs z h, zero_mul]

/-- One factor vanishes at x, while every factor equals one at y. -/
theorem invariant_separator
    {k X : Type*} [Field k] (A : Subalgebra k (X → k))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (G : Type*) [Group G] [Finite G] [MulAction G X]
    (hstable : ∀ g : G, ∀ f ∈ A, (fun z => f (g • z)) ∈ A)
    (x y : X) (hxy : ¬ ∃ g : G, g • x = y) :
    ∃ f ∈ A, (∀ (g : G) (z : X), f (g • z) = f z) ∧ f x = 1 ∧ f y = 0 := by
  classical
  let _ := Fintype.ofFinite G
  let s := Finset.univ.image fun g : G => g • y
  have hx : x ∉ s := by
    intro h
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp h
    exact hxy ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  obtain ⟨f, hf, hfx, hfy⟩ := interpolate_point A hsep x s hx
  let u := fun g : G => fun z : X => 1 - f (g • z)
  have hu (g : G) : u g ∈ A := A.sub_mem A.one_mem (hstable g f hf)
  let p := ∏ g, u g
  have hp : p ∈ A := A.prod_mem fun g _ => hu g
  have eval (z : X) : p z = ∏ g : G, (1 - f (g • z)) := Finset.prod_apply _ _ _
  refine ⟨1 - p, A.sub_mem A.one_mem hp, ?_, ?_, ?_⟩
  · intro g z
    rw [Pi.sub_apply, Pi.sub_apply, Pi.one_apply, Pi.one_apply, eval, eval]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulRight g) _ _ fun h => by
      change 1 - f (h • g • z) = 1 - f ((h * g) • z)
      rw [mul_smul]
  · rw [Pi.sub_apply, Pi.one_apply, eval, Finset.prod_eq_zero (Finset.mem_univ (1 : G))]
    · exact sub_zero _
    · rw [one_smul, hfx, sub_self]
  · rw [Pi.sub_apply, Pi.one_apply, eval, Finset.prod_eq_one]
    · exact sub_self _
    · intro g _
      rw [hfy _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩), sub_zero]

/-- The invariant functions in a stable separating algebra detect orbits. -/
theorem orbit_iff_invariants
    {k X : Type*} [Field k] (A : Subalgebra k (X → k))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (G : Type*) [Group G] [Finite G] [MulAction G X]
    (hstable : ∀ g : G, ∀ f ∈ A, (fun z => f (g • z)) ∈ A)
    (x y : X) :
    (∃ g : G, g • x = y) ↔
      ∀ f ∈ A, (∀ (g : G) (z : X), f (g • z) = f z) → f x = f y := by
  constructor
  · rintro ⟨g, rfl⟩ f _ hf
    exact (hf g x).symm
  · intro h
    by_contra hn
    obtain ⟨f, hf, hi, hx, hy⟩ := invariant_separator A hsep G hstable x y hn
    exact one_ne_zero (hx.symm.trans ((h f hf hi).trans hy))

/-- It suffices to test any family of algebra generators for the invariants. -/
theorem orbit_iff_generators
    {k X : Type*} [Field k] (A : Subalgebra k (X → k))
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y)
    (G : Type*) [Group G] [Finite G] [MulAction G X]
    (hstable : ∀ g : G, ∀ f ∈ A, (fun z => f (g • z)) ∈ A)
    (S : Set (X → k))
    (hinv : ∀ f ∈ S, f ∈ A ∧ ∀ (g : G) (z : X), f (g • z) = f z)
    (hgen : ∀ f ∈ A, (∀ (g : G) (z : X), f (g • z) = f z) → f ∈ Algebra.adjoin k S)
    (x y : X) : (∃ g : G, g • x = y) ↔ ∀ f ∈ S, f x = f y := by
  rw [orbit_iff_invariants A hsep G hstable x y]
  constructor
  · exact fun h f hf => h f (hinv f hf).1 (hinv f hf).2
  · intro h f hf hi
    have hmem := hgen f hf hi
    clear hf hi
    induction hmem using Algebra.adjoin_induction with
    | mem g hg => exact h g hg
    | algebraMap => rfl
    | add g u _ _ hg hu => rw [Pi.add_apply, Pi.add_apply, hg, hu]
    | mul g u _ _ hg hu => rw [Pi.mul_apply, Pi.mul_apply, hg, hu]

end Liuxiv.FiniteOrbitInvariantSeparation
