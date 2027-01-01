import Mathlib

theorem AC.continuity : (by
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
    ∀ (G H : Subgroup Mˣ) (f : G →* H) (a : Γ → H) (ρ : Γ → G),
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) →
    (∀ i j, ContinuousOn (fun g => (a g).val.val i j) geom) →
    (∀ i j, ContinuousOn (fun g => (f (ρ g) * a g).val.val i j) geom)) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS cocycle
  intro G H f a ρ hf hρ ha i j
  have hrc : Continuous (fun g : geom => (ρ g.val).val.val) :=
    continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp (hρ i j)
  have hac : Continuous (fun g : geom => (a g.val).val.val) :=
    continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp (ha i j)
  have hri : Continuous (fun g : geom => (ρ g.val).val.inv) := by
    have he : (fun g : geom => (ρ g.val).val.inv) =
        fun g : geom => ((ρ g.val).val.val)⁻¹ :=
      funext fun g => Matrix.coe_units_inv (ρ g.val).val
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro g
    refine ContinuousAt.comp (f := fun z : geom => (ρ z.val).val.val) (g := Inv.inv) (x := g)
      (continuousAt_matrix_inv _ ?_) hrc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (ρ g.val).val.isUnit).ne_zero
  have co : Continuous (fun g : geom => coord (ρ g.val).val) := by
    apply continuous_pi
    rintro ⟨b,i,j⟩
    cases b
    · exact hri.matrix_elem i j
    · exact hrc.matrix_elem i j
  have hfc : Continuous (fun g : geom => (f (ρ g.val)).val.val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨b,hb⟩ := hf i j
    simp only [hb]
    exact (MvPolynomial.continuous_eval b).comp co
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (hfc.mul hac).matrix_elem i j

