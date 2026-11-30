import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic
import New.Congruences.FirstOrder.PermutationMinusKernel

/-!
# The minus part of a submodule injects: the mechanism of the under-(A) injection `Cl ↪ ∇`

Brumer–Stark formalisation group, dyadic track (ORDER-0010-erh-27), node M3 of
`erh/designs/brumer-stark-dependency-map-erh-11.md`, algebraic part.

Dasgupta–Kakde–Silliman–Wang (arXiv 2310.16399, §4): the Ritter–Weiss module sits in an exact
sequence `0 → Cl_Σ^{Σ'}(H) → ∇_Σ^{Σ'}(H) → X → 0` of modules over `ℤ[G]`, `X` the divisors of
degree zero on the places of `H` above `Σ`. The minus part `M ↦ M / (1 + c) M` is only right
exact at the prime `2`; the kernel of `Cl_- → ∇_-` is the image of
`Tor₁(X, ℤ[G]/(1 + c)) = Ĥ⁻¹(⟨c⟩, X)`, which vanishes as soon as `c` fixes a place above `Σ`
(a place above a real place): `New.OddPart.exists_sub_conj_eq_of_add_conj_eq_zero` (erh-11).

* `add_conj_mem_of_minusKernel`: if `c` is an involution of `B`, `A ≤ B`, and
  every class `b̄ ∈ B/A` with `(1 + c) b̄ = 0` is of the form `(1 - c) b̄'`, then
  `A ∩ (1 + c) B = (1 + c) A`: the map `A / (1 + c) A → B / (1 + c) B` is injective;
* `add_conj_mem_of_permutation`: the same conclusion when `B / A` is, through an additive map
  `ρ` with kernel `A`, the group of divisors of degree zero on a set with an involution that has
  a fixed point.

Next consumer: M3 for the module `∇` of node M2 (erh-18), then
`New.OddPart.annihilation_of_equivariant_surjection` (the dual statement).
-/

namespace New.OddPart

variable {B : Type*} [AddCommGroup B]

/-- **Injectivity on minus parts from the vanishing of `Ĥ⁻¹` of the quotient.** -/
theorem add_conj_mem_of_minusKernel (c : B →+ B) (hc : ∀ b, c (c b) = b) (A : AddSubgroup B)
    (hker : ∀ b : B, b + c b ∈ A → ∃ b' : B, b - (b' - c b') ∈ A)
    (b : B) (hb : b + c b ∈ A) : ∃ a ∈ A, b + c b = a + c a := by
  obtain ⟨b', hb'⟩ := hker b hb
  refine ⟨b - (b' - c b'), hb', ?_⟩
  rw [map_sub, map_sub, hc]
  abel

/-- **The under-(A) injection, abstractly.** If `ρ : B → (Ω →₀ M)` has kernel `A`, image the
divisors of degree zero, and carries the involution `c` of `B` to the permutation of `Ω` by an
involution with a fixed point, then `A ∩ (1 + c) B = (1 + c) A`. -/
theorem add_conj_mem_of_permutation {Ω M : Type*} [AddCommGroup M]
    (h2 : ∀ a : M, a + a = 0 → a = 0) (c : B →+ B) (hc : ∀ b, c (c b) = b)
    (A : AddSubgroup B) (ρ : B →+ (Ω →₀ M))
    (hρker : ∀ b, ρ b = 0 ↔ b ∈ A)
    (hρsurj : ∀ y : Ω →₀ M, (y.sum fun _ a ↦ a) = 0 → ∃ b, ρ b = y)
    {cΩ : Ω → Ω} (hcΩ : Function.Involutive cΩ) {ω₀ : Ω} (hω₀ : cΩ ω₀ = ω₀)
    (hρc : ∀ b ω, ρ (c b) ω = ρ b (cΩ ω))
    (b : B) (hb : b + c b ∈ A) : ∃ a ∈ A, b + c b = a + c a := by
  refine add_conj_mem_of_minusKernel c hc A (fun b hb ↦ ?_) b hb
  have hx : ∀ ω, ρ b ω + ρ b (cΩ ω) = 0 := fun ω ↦ by
    have h := (hρker _).2 hb
    rw [map_add] at h
    have h' := DFunLike.congr_fun h ω
    rw [Finsupp.add_apply, hρc] at h'
    exact h'
  obtain ⟨y, hy0, hy⟩ := exists_sub_conj_eq_of_add_conj_eq_zero h2 hcΩ hω₀ (ρ b) hx
  obtain ⟨b', hb'⟩ := hρsurj y hy0
  refine ⟨b', (hρker _).1 ?_⟩
  ext ω
  rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, hρc, hb', hy ω]
  simp

end New.OddPart
