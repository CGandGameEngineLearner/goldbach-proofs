import Lib.General.LinearAlgebra.DualCyclic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# A commutative algebra of operators, monogenic on blocks: a cyclic covector gives a cyclic vector

Let `O` be a commutative ring acting on a finite-dimensional vector space `V` over a field `k`
through a ring homomorphism `ρ : O →+* End k V`. Suppose `V` is cut into blocks by elements
`ε w ∈ O` (`w` in a finite set) whose images are orthogonal idempotents of sum `1`, and that on
the block of `w` every `ρ a` is a polynomial in `ρ (α w)` for one element `α w ∈ O`. If the dual
space is spanned by the covectors `ξ ∘ ρ a` for some `ξ`, then `V` is spanned by the vectors
`ρ a v` for some `v` (`New.Colmez.exists_cyclic_of_dual_cyclic_of_blocks`).

For `O = 𝓞_E` acting on the tangent space of the reduction of an abelian scheme with complex
multiplication at a prime of residue characteristic `p`, the blocks are the primes `w | p` of
`𝓞_E` (idempotents of `𝓞_E` modulo `∏ w^N`) and `α w` is a local generator at `w`. So: a cyclic
cotangent space (Raynaud) gives a cyclic tangent space, with no Gorenstein property and no
splitting field.

Proof: on each block apply `exists_cyclic_of_dual_cyclic` to the restriction of `ρ (α w)`; the
sum of the cyclic vectors of the blocks is cyclic because the projectors of the blocks are in the
image of `ρ`.
-/

noncomputable section

namespace New.Colmez

open Module Polynomial

variable {O k V W : Type*} [CommRing O] [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype W]

/-- **A cyclic covector gives a cyclic vector, for a commutative algebra of operators that is
monogenic on blocks.** -/
theorem exists_cyclic_of_dual_cyclic_of_blocks (ρ : O →+* End k V) (ε α : W → O)
    (h_sum : ρ (∑ w, ε w) = 1) (h_orth : ∀ w w', w ≠ w' → ρ (ε w * ε w') = 0)
    (h_poly : ∀ (w : W) (a : O), ∃ g : k[X], ∀ x ∈ LinearMap.range (ρ (ε w)),
      ρ a x = aeval (ρ (α w)) g x)
    (ξ : Dual k V) (hξ : Submodule.span k (Set.range fun a : O ↦ ξ ∘ₗ ρ a) = ⊤) :
    ∃ v : V, Submodule.span k (Set.range fun a : O ↦ ρ a v) = ⊤ := by
  -- the projectors of the blocks
  have h_comm (a b : O) (x : V) : ρ a (ρ b x) = ρ b (ρ a x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  have h_idem (w : W) (x : V) : ρ (ε w) (ρ (ε w) x) = ρ (ε w) x := by
    have h1 : ρ (ε w) x = ρ (ε w) (ρ (∑ w', ε w') x) := by
      rw [h_sum]
      rfl
    rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single w] at h1
    · exact h1.symm
    · intro w' _ hw'
      rw [← mul_apply_eq_comp, ← map_mul, h_orth w w' (Ne.symm hw')]
      rfl
    · intro h
      exact absurd (Finset.mem_univ w) h
  have h_fix (w : W) {x : V} (hx : x ∈ LinearMap.range (ρ (ε w))) : ρ (ε w) x = x := by
    obtain ⟨y, rfl⟩ := hx
    exact h_idem w y
  have h_kill (w w' : W) (hw : w ≠ w') {x : V} (hx : x ∈ LinearMap.range (ρ (ε w'))) :
      ρ (ε w) x = 0 := by
    obtain ⟨y, rfl⟩ := hx
    rw [← mul_apply_eq_comp, ← map_mul, h_orth w w' hw]
    rfl
  -- the generator preserves each block
  have h_stab (w : W) : ∀ x ∈ LinearMap.range (ρ (ε w)), ρ (α w) x ∈ LinearMap.range (ρ (ε w)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨ρ (α w) y, h_comm _ _ _⟩
  -- a cyclic vector on each block
  have h_block (w : W) : ∃ v : LinearMap.range (ρ (ε w)),
      Submodule.span k (Set.range fun j : ℕ ↦ (((ρ (α w)).restrict (h_stab w)) ^ j) v) = ⊤ := by
    refine exists_cyclic_of_dual_cyclic ((ρ (α w)).restrict (h_stab w))
      (ξ ∘ₗ (LinearMap.range (ρ (ε w))).subtype) ?_
    rw [eq_top_iff]
    intro η _
    -- extend `η` by the projector and expand it in the covectors `ξ ∘ ρ a`
    have h_mem : η ∘ₗ (ρ (ε w)).rangeRestrict ∈
        Submodule.span k (Set.range fun a : O ↦ ξ ∘ₗ ρ a) := hξ ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h_mem
    choose g hg using h_poly w
    have h_eta : η = c.sum fun a r ↦ r • ∑ j ∈ Finset.range ((g a).natDegree + 1),
        (g a).coeff j • ((ξ ∘ₗ (LinearMap.range (ρ (ε w))).subtype) ∘ₗ
          ((ρ (α w)).restrict (h_stab w)) ^ j) := by
      ext x
      have h1 : η x = (η ∘ₗ (ρ (ε w)).rangeRestrict) x.1 := by
        change η x = η ⟨ρ (ε w) x.1, _⟩
        congr 1
        exact Subtype.ext (h_fix w x.2).symm
      rw [h1, ← hc, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply]
      congr 1
      change ξ (ρ a x.1) = _
      rw [hg a x.1 x.2, aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Module.End.pow_restrict j]
      rfl
    rw [h_eta]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  choose v hv using h_block
  refine ⟨∑ w, (v w : V), ?_⟩
  -- the powers of the generator on each block are in the image of `ρ`
  have h_pow (w : W) (j : ℕ) : ρ (α w ^ j * ε w) (∑ w', (v w' : V)) =
      (((ρ (α w)).restrict (h_stab w)) ^ j) (v w) := by
    rw [map_mul, mul_apply_eq_comp, map_sum, Finset.sum_eq_single w]
    · rw [h_fix w (v w).2, map_pow, Module.End.pow_restrict j]
      rfl
    · intro w' _ hw'
      exact h_kill w w' (Ne.symm hw') (v w').2
    · intro h
      exact absurd (Finset.mem_univ w) h
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ w, ρ (ε w) y := by
    have h1 : y = ρ (∑ w, ε w) y := by
      rw [h_sum]
      rfl
    rw [map_sum, LinearMap.sum_apply] at h1
    exact h1
  rw [hy]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  -- `ρ (ε w) y` lies in the block of `w`, spanned by the orbit of `v w`
  have h_in : (⟨ρ (ε w) y, y, rfl⟩ : LinearMap.range (ρ (ε w))) ∈
      Submodule.span k (Set.range fun j : ℕ ↦ (((ρ (α w)).restrict (h_stab w)) ^ j) (v w)) :=
    hv w ▸ Submodule.mem_top
  have h_map := Submodule.mem_map_of_mem (f := (LinearMap.range (ρ (ε w))).subtype) h_in
  rw [Submodule.map_span, ← Set.range_comp] at h_map
  refine Submodule.span_mono ?_ h_map
  rintro _ ⟨j, rfl⟩
  exact ⟨α w ^ j * ε w, h_pow w j⟩

end New.Colmez
