import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Small
import Conjectures.SampleCompression.LocalTraceThreshold.Certificate

theorem Conjectures.SampleCompression.LocalTraceThreshold : (by
  classical
  let T {X : Type} (H : Set (X → Bool)) (i j k : X) : Set (Bool × Bool × Bool) :=
    {t | ∃ f ∈ H, (f i,f j,f k) = t}
  let E {X : Type} (H : Set (X → Bool)) (i j : X) :=
    ∀ a b : Bool, ∃ f ∈ H, f i = a ∧ f j = b
  let K {X : Type} (H : Set (X → Bool)) (i j k l : X) :=
    E H i j ∧ E H i k ∧ E H j k ∧ E H l i ∧ E H l j ∧ E H l k
  let Rule := Bool → Bool → Set (Bool × Bool × Bool) → Bool
  let Sym (d : Rule) :=
    ∀ a b U, d a b U = d b a {u | (u.2.1,u.1,u.2.2) ∈ U}
  let Good {X : Type} (H : Set (X → Bool)) (c : X → Bool) :=
    let A := {g | g ∈ H ∨ g = c ∨ ∃ i, g = fun j => if j = i then !(c j) else c j}
    ∀ D : Finset X, (∀ f : X → Bool, ∃ g ∈ A, ∀ i ∈ D, g i = f i) → D.card ≤ 2
  exact
    (∃ d : Rule, Sym d ∧
      ∀ (X : Type) (H : Set (X → Bool)) (S : Finset X) (h : X → Bool), 2 ≤ S.card →
        (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
          (h i,h j,h k) ∈ T H i j k ∧ T H i j k ≠ Set.univ) →
        (S.card ≤ 4 ∨ ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
          K H i j k l → (T H i j k).ncard ≤ 6) →
        ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, d (h i) (h j) (T H i j k) = h k) ∧
    ∃ (X : Type) (_ : Finite X) (H : Set (X → Bool)) (c : X → Bool), c ∈ H ∧
      Good H c ∧ (∀ i j k l m, K H i j k l → E H m i → E H m j → E H m k → ¬ E H m l) ∧
      ∀ d : Rule, Sym d →
        ¬ ∀ h ∈ H, ∀ S : Finset X, S.card = 5 →
          ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, k ≠ i → k ≠ j → d (h i) (h j) (T H i j k) = h k) := by
  exact ⟨⟨PairMarks.universal, PairMarks.universal_symm, PairMarks.universal_threshold⟩,
    PairMarks.five_barrier⟩
