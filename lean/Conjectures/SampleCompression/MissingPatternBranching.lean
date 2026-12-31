import Mathlib

theorem Conjectures.SampleCompression.MissingPatternBranching : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  let covers (X : Type) (F : Set (X → Bool)) (d k : ℕ) : Prop :=
    ∀ H : Set (X → Bool), H ⊆ F → vc X H d → comp X H k
  exact ∀ (X : Type) [Fintype X] (F : Set (X → Bool)) (d k : ℕ) (A : Finset X),
    A.card = d+1 → (∀ f : X → Bool, ∃ h ∈ F, ∀ x ∈ A, h x = f x) →
    (covers X F d k ↔
      ∀ b : X → Bool, covers X {h | h ∈ F ∧ ∃ x ∈ A, h x ≠ b x} d k)) := by
  classical
  intro vc real comp covers X _ F d k A hA _
  constructor
  · intro cover b H hsub hvc
    exact cover H (fun h hh => (hsub hh).1) hvc
  · intro branches H hsub hvc
    have miss : ¬ ∀ b : X → Bool, ∃ h ∈ H, ∀ x ∈ A, h x = b x := by
      intro shattered
      have bound := hvc A shattered
      rw [hA] at bound
      exact Nat.not_succ_le_self d bound
    obtain ⟨b, hb⟩ := not_forall.mp miss
    refine branches b H ?_ hvc
    intro h hh
    refine ⟨hsub hh, ?_⟩
    by_contra agree
    exact hb ⟨h, hh, fun x hx => Classical.byContradiction fun ne => agree ⟨x, hx, ne⟩⟩
