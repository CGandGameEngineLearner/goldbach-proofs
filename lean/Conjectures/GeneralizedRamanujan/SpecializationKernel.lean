import Mathlib

/-!
# Specialization kernel (Volume 4, Appendix Ji §10)

Manuscript: `EDGE-Public/papers/function-field-ramanujan-and-reciprocity`,
`04-temperedness/paper.md#L530` (C3, generic temperedness).

Over a commutative ring `R`, let `f : V →ₗ[R] W` and `r : R`, and let
`A := LinearMap.range (r • LinearMap.id)` on `V`, `B := LinearMap.range (r • LinearMap.id)`
on `W` be the submodules of `r`-multiples (the scalar specialization kernels).
As `f` is `R`-linear it maps `r`-multiples to `r`-multiples, so `f` induces the quotient
map `mapQ A B f : V ⧸ A → W ⧸ B`. The lemma states that this induced map is injective
exactly when the preimage under `f` of the `r`-multiples of `W` is precisely the
submodule of `r`-multiples of `V`, i.e. `B.comap f = A`.

This is the abstract linear-algebra step of C3; the saturation property of the geometric
restriction map is a separate hypothesis (not used here).
-/

namespace Conjectures.GeneralizedRamanujan

/-- For submodules `A ≤ V`, `B ≤ W` with `A ≤ B.comap f`, the induced map on quotients
`V ⧸ A → W ⧸ B` is injective iff `B.comap f = A`. -/
lemma mapQ_injective_iff {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (A : Submodule R V) (B : Submodule R W)
    (f : V →ₗ[R] W) (h : A ≤ B.comap f) :
    Function.Injective (Submodule.mapQ A B f h) ↔ B.comap f = A := by
  rw [← LinearMap.ker_eq_bot (f := Submodule.mapQ A B f h), Submodule.ker_mapQ]
  constructor
  · intro hker
    refine le_antisymm ?_ h
    have hle : (B.comap f).map A.mkQ ≤ ⊥ := le_of_eq hker
    have h' := (Submodule.map_le_iff_le_comap (f := A.mkQ)).mp hle
    rwa [Submodule.comap_bot, Submodule.ker_mkQ] at h'
  · intro hEq
    rw [hEq]
    exact Submodule.mkQ_map_self A

end Conjectures.GeneralizedRamanujan

theorem Conjectures.GeneralizedRamanujan.SpecializationKernel : (by
  classical
  exact ∀ (R V W : Type) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (r : R), let A := LinearMap.range (r • (LinearMap.id : V →ₗ[R] V)); let B := LinearMap.range (r • (LinearMap.id : W →ₗ[R] W)); (Function.Injective (fun x : V ⧸ A => Submodule.mapQ A B f (by intro x hx; obtain ⟨y,rfl⟩ := hx; exact ⟨f y, by simp⟩) x) ↔ B.comap f=A)) := by
  classical
  intro R V W _ _ _ _ _ f r
  dsimp only
  exact Conjectures.GeneralizedRamanujan.mapQ_injective_iff _ _ f _
