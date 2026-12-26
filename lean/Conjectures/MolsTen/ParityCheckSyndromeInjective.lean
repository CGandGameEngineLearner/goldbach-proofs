import Mathlib

theorem Conjectures.MolsTen.ParityCheckSyndromeInjective : ∀ (r n : ℕ) (h : Fin n → (Fin r → Bool)), Function.Injective (Sum.elim (fun _ : Unit => fun _ : Fin r => false) h) ↔ (∀ i : Fin n, h i ≠ fun _ : Fin r => false) ∧ Function.Injective h := by
  intro r n h
  constructor
  · intro hinj
    constructor
    · intro i hi
      have heq : Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inr i)
          = Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inl ()) := by
        simp [hi]
      have := hinj heq
      cases this
    · intro i j hij
      have heq : Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inr i)
          = Sum.elim (fun _ : Unit => fun _ : Fin r => false) h (Sum.inr j) := by
        simp [hij]
      have := hinj heq
      exact Sum.inr.inj this
  · rintro ⟨hnz, hinj⟩ a b hab
    cases a with
    | inl u =>
      cases b with
      | inl v => cases u; cases v; rfl
      | inr j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd hab.symm (hnz j)
    | inr i =>
      cases b with
      | inl v =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd hab (hnz i)
      | inr j =>
        simp only [Sum.elim_inr] at hab
        exact congrArg Sum.inr (hinj hab)
