import Mathlib

/-!
# Spherical multiplicity bound (generalized Ramanujan / EDGE-Public, Vol. 4, S2)

Manuscript: `EDGE-Public/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L198`
(fixed commit 9eae387a1d9a97f76bf88f0f92381f17e39277b2), step S2 of the C3 generic
pointwise-temperedness argument: the subspace `L` of linear functionals on `V` that are joint
eigenfunctionals for the family `T i` with eigenvalues `a i` has finite dimension at most the
number `n` of spanning generators `v 1, ..., v n` of the orbit span.

The proof evaluates `f ∈ L` on the `n` generators `v j` to obtain a linear map
`L →ₗ[ℂ] (Fin n → ℂ)`; the eigenfunctional relation shows that a functional vanishing on all
generators vanishes on the whole spanning orbit set, hence is zero. Thus `L` embeds into
`Fin n → ℂ`, giving finiteness and the dimension bound `finrank ℂ L ≤ n`.
-/

theorem Conjectures.GeneralizedRamanujan.SphericalMultiplicity : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (I : Type) (T : I → Module.End ℂ V) (a : I → ℂ) (n : ℕ) (v : Fin n → V) (L : Submodule ℂ (Module.Dual ℂ V)), Submodule.span ℂ (Set.range fun p : I × Fin n => T p.1 (v p.2))=⊤ → (∀ f ∈ L, ∀ i x, f (T i x)=a i*f x) → Module.Finite ℂ L ∧ Module.finrank ℂ L ≤ n) := by
  classical
  intro V _ _ I T a n v L hspan hL
  -- Evaluation map on the generating family `v : Fin n → V`.
  let ι : L →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun f j => (f : Module.Dual ℂ V) (v j)
      map_add' := by intro f g; funext j; simp
      map_smul' := by intro c f; funext j; simp }
  -- The evaluation map is injective: a functional vanishing on all generators vanishes on the
  -- entire span of the orbit translates.
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    ext x
    change (f : Module.Dual ℂ V) x = 0
    have hx : x ∈ Submodule.span ℂ (Set.range fun p : I × Fin n => T p.1 (v p.2)) := by
      rw [hspan]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ => (f : Module.Dual ℂ V) y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [hL f f.2 i (v j)]
      have h0 : (f : Module.Dual ℂ V) (v j) = 0 := by
        have h := congrFun hf j
        simpa [ι] using h
      rw [h0, mul_zero]
    · simp
    · intro y z _ _ hy hz
      simp [map_add, hy, hz]
    · intro c y _ hy
      simp [map_smul, hy]
  refine ⟨?_, ?_⟩
  · -- Finiteness: `L` embeds into the finite-dimensional space `Fin n → ℂ`.
    exact FiniteDimensional.of_injective ι hι
  · -- Dimension bound.
    have hle : Module.finrank ℂ L ≤ Module.finrank ℂ (Fin n → ℂ) :=
      LinearMap.finrank_le_finrank_of_injective hι
    simpa [Module.finrank_fintype_fun_eq_card] using hle
