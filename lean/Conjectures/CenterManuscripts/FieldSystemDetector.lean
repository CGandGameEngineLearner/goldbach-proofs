import Mathlib
import Conjectures.CenterManuscripts.FieldSystemClassification

/-
Task field-system-detector, desk center-manuscripts.
This file uses one verified module of this desk through its public statement.

Input:
  FieldSystemClassification: from the solution test it gives a computable classification of the
    solution set of a system. The output is a finite list of all solutions, or no list together
    with one solution when the solution set is infinite.
Steps:
The detector answers true exactly when the classification gives no list.
With no list the classification says that the solution set is infinite.
With a list each solution is a member of the image of the list, so the solution set is finite.
-/

theorem Conjectures.CenterManuscripts.FieldSystemDetector : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); D → ∃ f : A × List P → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; (f (l,S) = true ↔ X.Infinite)) := by
  classical
  intro A P pol valid val Z D hD
  obtain ⟨f, hf, hspec⟩ := Conjectures.CenterManuscripts.FieldSystemClassification hD
  refine ⟨fun q => !((f q).1.isSome), ?_, ?_⟩
  · exact (Primrec.not.comp Primrec.option_isSome).to_comp.comp (Computable.fst.comp hf)
  · intro K _ _ a l hv S X
    have h := hspec K a l hv S
    dsimp only at h
    change (!((f (l, S)).1.isSome)) = true ↔ X.Infinite
    cases hy : (f (l, S)).1 with
    | none =>
      rw [hy] at h
      dsimp only at h
      simp only [Option.isSome_none, Bool.not_false, true_iff]
      exact h.1
    | some v =>
      rw [hy] at h
      dsimp only at h
      simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, false_iff,
        Set.not_infinite]
      exact (List.finite_toSet _).subset (fun u hu => (h.2 u).mpr hu)
