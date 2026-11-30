import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Pi

/-!
# Invariant sections in the split level-prime weight coordinates

The constant subgroup translates the first coordinate of the weight basis freely.
A descended section has constant coefficients on each orbit. Restricting it to a
jet therefore factors through the span of the orbit sums, including in residue
characteristic dividing the size of the orbit.
-/

noncomputable section

namespace New.LevelPrimeJetImage

variable {κ P C B : Type*} [Semiring κ] [Group P]
  [Fintype C] [Fintype B] [DecidableEq C] [DecidableEq B]

/-- In the split weight coordinates, the orbit sums span exactly the vectors fixed
by translation in the first coordinate. The coefficient of an orbit sum is read
at the identity of the orbit, in arbitrary characteristic. -/
theorem mem_span_orbitSum_iff_translation_fixed (v : ((P × C) × B) → κ) :
    v ∈ Submodule.span κ (Set.range fun t : C × B ↦ fun y : (P × C) × B ↦
      if y.1.2 = t.1 ∧ y.2 = t.2 then (1 : κ) else 0) ↔
    ∀ (g a : P) (x : C) (d : B), v ((g * a, x), d) = v ((a, x), d) := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨t, rfl⟩ := hw
      intros
      rfl
    | zero => intros; rfl
    | add v w _ _ hv hw =>
      intro g a x d
      exact congrArg₂ (· + ·) (hv g a x d) (hw g a x d)
    | smul r v _ hv =>
      intro g a x d
      exact congrArg (r • ·) (hv g a x d)
  · intro fixed
    let orbit (t : C × B) (y : (P × C) × B) : κ :=
      if y.1.2 = t.1 ∧ y.2 = t.2 then 1 else 0
    have expansion : v = ∑ t : C × B, v ((1, t.1), t.2) • orbit t := by
      funext ⟨⟨a, x⟩, d⟩
      rw [Finset.sum_apply, Finset.sum_eq_single (x, d)]
      · simpa [orbit] using fixed a 1 x d
      · intro t _ hne
        have h : ¬(x = t.1 ∧ d = t.2) := fun e ↦ hne (Prod.ext e.1 e.2).symm
        simp [orbit, h]
      · simp
    rw [expansion]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨t, rfl⟩)

/-- A restriction of sections from the étale quotient supplies the orbit-sum
inclusion used by `levelPrime_smallJet_exact_general`. The pullback need only
be fixed by deck translations and compatible with restriction at the origin. -/
theorem map_jet_le_map_orbitSum_of_pullback {S J : Type*}
    [AddCommMonoid S] [Module κ S] [AddCommMonoid J] [Module κ J]
    (H : Submodule κ S) (jet : S →ₗ[κ] J)
    (ev : (((P × C) × B) → κ) →ₗ[κ] J) (pull : H → ((P × C) × B) → κ)
    (deck : ∀ (s : H) (g a : P) (x : C) (d : B),
      pull s ((g * a, x), d) = pull s ((a, x), d))
    (restrict_pull : ∀ s : H, ev (pull s) = jet s) :
    H.map jet ≤ (Submodule.span κ (Set.range fun t : C × B ↦ fun y : (P × C) × B ↦
      if y.1.2 = t.1 ∧ y.2 = t.2 then (1 : κ) else 0)).map ev := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨pull ⟨s, hs⟩, (mem_span_orbitSum_iff_translation_fixed _).2 (deck ⟨s, hs⟩),
    restrict_pull ⟨s, hs⟩⟩

end New.LevelPrimeJetImage

end
