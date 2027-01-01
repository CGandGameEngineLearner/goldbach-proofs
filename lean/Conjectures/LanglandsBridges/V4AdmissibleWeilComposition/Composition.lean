import Mathlib

set_option maxHeartbeats 400000 in
theorem AC.composition : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let I := Fin n
    let M := Matrix I I k
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    ∀ (G H : Subgroup Mˣ) (σ τ : D) (f : G →* H) (a : Γ → H) (ρ : Γ → G),
    action G σ → cocycle H τ a →
    (∀ g ∈ W, ∀ x y : G, y.val.val = act σ g x.val.val →
      (f y).val.val * (a g).val.val = (a g).val.val * act τ g (f x).val.val) →
    cocycle G σ ρ →
    cocycle H τ (fun g => f (ρ g) * a g) ∧
    ∀ g ∈ W, ∀ x y s : G, y.val.val = x.val.val * s.val.val * act σ g x.val.inv →
      (f y * a g).val.val = (f x).val.val * (f s * a g).val.val * act τ g (f x).val.inv) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed
    action ss twistSS cocycle G H σ τ f a ρ hG ha hf hρ
  have hm (d : D) (g : Γ) (x y : M) :
      act d g (x * y) = act d g x * act d g y :=
    (Matrix.submatrix_mul_equiv x y (d g⁻¹) (d g⁻¹) (d g⁻¹)).symm
  have prod (b c : H) : (b*c).val.val = b.val.val * c.val.val := rfl
  constructor
  · intro g hg h hh
    obtain ⟨z, hz, he⟩ := hG.2 g _ (ρ h).property
    let t : G := ⟨z, hz⟩
    have hr : ρ (g*h) = ρ g * t := by
      apply Subtype.ext
      apply Units.ext
      change (ρ (g*h)).val.val = (ρ g).val.val * z.val
      rw [hρ g hg h hh, he]
    have ht := hf g hg (ρ h) t he
    dsimp only
    rw [hr, map_mul, prod, prod, prod, prod, ha g hg h hh, hm]
    simp only [mul_assoc]
    rw [← mul_assoc (f t).val.val, ht, mul_assoc]
  · intro g hg x y s hy
    obtain ⟨z, hz, he⟩ := hG.2 g _ (x⁻¹).property
    let t : G := ⟨z, hz⟩
    have hr : y = x * s * t := by
      apply Subtype.ext
      apply Units.ext
      change y.val.val = x.val.val * s.val.val * z.val
      rw [he]
      exact hy
    have ht := hf g hg (x⁻¹) t he
    rw [map_inv] at ht
    rw [hr, map_mul, map_mul, prod, prod, prod, prod]
    simp only [mul_assoc, ht]
    rfl
