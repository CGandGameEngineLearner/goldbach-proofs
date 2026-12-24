import Mathlib
import Conjectures.CenterManuscripts.FieldSystemCompression
import Conjectures.CenterManuscripts.FieldSystemWitness
import Conjectures.CenterManuscripts.FieldSystemFiniteList
import Conjectures.CenterManuscripts.FieldSystemAssembly

theorem Conjectures.CenterManuscripts.FieldClassificationFromSingle : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); (D) → (∃ f : A × P → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (f (l,p) = true ↔ (Z a p).Infinite)) → (∃ f : A × List P → Option (List (A × A)) × (A × A), Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; let y := f (l,S); match y.1 with | none => X.Infinite ∧ (val a y.2.1,val a y.2.2) ∈ X | some v => let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ X))) := by
  intro A P pol valid val Z D hD hInf
  obtain ⟨c, hc, hcZ⟩ := Conjectures.CenterManuscripts.FieldSystemCompression
  obtain ⟨g, hg, hgZ⟩ := hInf
  exact Conjectures.CenterManuscripts.FieldSystemAssembly
    (Conjectures.CenterManuscripts.FieldSystemFiniteList hD)
    Conjectures.CenterManuscripts.FieldSystemWitness
    ⟨fun x => g (x.1, c x), hg.comp (Computable.pair Computable.fst hc), fun K _ _ a l hl S => by
      have h1 := hgZ K a l hl (c (l, S))
      have h2 := hcZ K a l hl S
      convert h1 using 2
      exact h2.symm⟩
