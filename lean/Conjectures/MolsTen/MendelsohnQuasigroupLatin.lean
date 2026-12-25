import Mathlib



theorem Conjectures.MolsTen.MendelsohnQuasigroupLatin : (∀ (ι : Type) [Fintype ι] (X : ι → ι → ι), (∀ x : ι, X x x = x) → (∀ x y : ι, X x (X y x) = y) → (∀ x y : ι, X (X x y) x = y) ∧ (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ x y : ι, x ≠ y → X x y ≠ x ∧ X x y ≠ y)) := by
  intro ι _ X idem h
  have g (x y : ι) : X (X x y) x = y := by simpa only [h] using h (X x y) y
  have row (r a b : ι) (e : X r a = X r b) : a = b :=
    (g r a).symm.trans ((congrArg (fun t => X t r) e).trans (g r b))
  have col (a b c : ι) (e : X a c = X b c) : a = b :=
    (h c a).symm.trans ((congrArg (X c) e).trans (h c b))
  exact ⟨g,row,col,fun x y ne =>
    ⟨fun e => ne (row x x y ((idem x).trans e.symm)),fun e => ne (col x y y (e.trans (idem y).symm))⟩⟩
