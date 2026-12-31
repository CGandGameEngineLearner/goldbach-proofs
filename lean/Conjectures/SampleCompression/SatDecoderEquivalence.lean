import Mathlib

theorem Conjectures.SampleCompression.SatDecoderEquivalence : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  let table (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ D : Finset (X × Bool) → X → Bool,
      (∀ T, real X H T → T.card ≤ k → ∀ x b, (x,b) ∈ T → D T x = b) ∧
      ∀ S, real X H S →
        ∃ T ⊆ S, T.card ≤ k ∧ ∀ x b, (x,b) ∈ S → D T x = b
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    comp X H k ↔ table X H k) := by
  classical
  intro vc real comp table X _ H k
  constructor
  · rintro ⟨enc, dec, correct⟩
    let fits (T : Finset (X × Bool)) := ∀ x b, (x,b) ∈ T → dec T x = b
    -- Every message used on a realizable sample already fits itself.
    -- For other rows, membership of the positive label suffices.
    let D (T : Finset (X × Bool)) : X → Bool :=
      if fits T then dec T else fun x => decide ((x, true) ∈ T)
    refine ⟨D, ?_, ?_⟩
    · rintro T ⟨h, _, hh⟩ _ x b hx
      by_cases ht : fits T
      · exact (congrFun (show D T = dec T from if_pos ht) x).trans (ht x b hx)
      · have he : D T = fun y => decide ((y, true) ∈ T) := if_neg ht
        rw [he]
        cases b with
        | true => exact decide_eq_true hx
        | false =>
          have hn : (x, true) ∉ T := fun hy => Bool.false_ne_true ((hh x false hx).symm.trans (hh x true hy))
          exact decide_eq_false hn
    · intro S hs
      obtain ⟨sub, size, ok⟩ := correct S hs
      have ht : fits (enc S) := fun x b hx => ok x b (sub hx)
      have he : D (enc S) = dec (enc S) := if_pos ht
      refine ⟨enc S, sub, size, ?_⟩
      rw [he]
      exact ok
  · rintro ⟨D, _, cover⟩
    let enc (S : Finset (X × Bool)) :=
      if hs : real X H S then
        Classical.choose (cover S hs)
      else ∅
    refine ⟨enc, D, ?_⟩
    intro S hs
    have he : enc S = Classical.choose (cover S hs) := dif_pos hs
    rw [he]
    exact Classical.choose_spec (cover S hs)
