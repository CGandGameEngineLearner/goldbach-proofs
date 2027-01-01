import Mathlib

namespace AC

set_option maxHeartbeats 400000 in
theorem coeffA : (by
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
    ∀ (H : Subgroup Mˣ) (τ : D) (a : Γ → H),
      cocycle H τ a → Set.Finite (a '' geom) →
      ∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
        ∀ g ∈ W, ∀ i j, (a g).val.val i j ∈ A) := by
  classical
  intro p l n _ _ F k _ _ _ _ _ _ _ ι B Γ P I M c geom W D act coord closed action ss twistSS
    cocycle H τ a ha hf
  let Q := fun d : ℕ => fun g : Γ => ∀ x, c x → g x = x ^ (p ^ d)
  have hw {d : ℕ} {g : Γ} (hg : Q d g) : g ∈ W ∧ g⁻¹ ∈ W :=
    ⟨⟨d,Or.inl hg⟩,⟨d,Or.inr (by rw [inv_inv]; exact hg)⟩⟩
  have step : ∃ φ : Γ, ∀ m : ℕ, 0 < m → ∀ g : Γ, Q m g →
      φ ∈ W ∧ φ⁻¹ ∈ W ∧ ∃ e : ℕ, e < m ∧ Q e (φ⁻¹ * g) := by
    by_cases h : ∃ d : ℕ, 0 < d ∧ ∃ s : Γ, Q d s
    · let d := Nat.find h
      obtain ⟨hd,φ,hφ⟩ := (show 0 < d ∧ ∃ s : Γ, Q d s from Nat.find_spec h)
      refine ⟨φ,fun m hm g hg => ?_⟩
      have le : d ≤ m := Nat.find_min' h ⟨hm,g,hg⟩
      refine ⟨(hw hφ).1, (hw hφ).2, m - d, by omega, ?_⟩
      intro x hx
      have ep : p ^ m = p ^ d * p ^ (m - d) := by rw [← pow_add, Nat.add_sub_of_le le]
      change φ⁻¹ (g x) = _
      rw [hg x hx, ep, pow_mul, ← hφ x hx, map_pow]
      exact congrArg (fun z : B => z ^ (p ^ (m - d))) (φ.symm_apply_apply x)
    · exact ⟨1,fun m hm g hg => False.elim (h ⟨m,hm,g,hg⟩)⟩
  obtain ⟨φ,hφ⟩ := step
  let S := insert (a φ) (insert (a φ⁻¹) (a '' geom))
  letI : Finite S := (show S.Finite from (hf.insert _).insert _).to_subtype
  let entry := fun u : S × I × I => u.1.val.val.val u.2.1 u.2.2
  let L := IntermediateField.adjoin (Padic l) (Set.range entry)
  haveI : Finite (Set.range entry) := (Set.finite_range entry).to_subtype
  have fd : FiniteDimensional (Padic l) L :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let good := fun g : Γ => ∀ i j : I, (a g).val.val i j ∈ L
  have init (g : Γ) (hg : a g ∈ S) : good g :=
    fun i j => IntermediateField.subset_adjoin (Padic l) _ ⟨(⟨a g,hg⟩,i,j),rfl⟩
  have base (g : Γ) (hg : g ∈ geom) : good g :=
    init _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨g,hg,rfl⟩))
  have mul (g h : Γ) (hg : g ∈ W) (hh : h ∈ W) (x : good g) (y : good h) : good (g*h) := by
    intro i j
    rw [ha _ hg _ hh, Matrix.mul_apply]
    exact L.sum_mem (fun r _ => L.mul_mem (x i r) (y (τ g⁻¹ r) (τ g⁻¹ j)))
  have coeff (m : ℕ) : ∀ g : Γ, Q m g → good g ∧ good g⁻¹ := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro g hg
      by_cases hm : m = 0
      · subst m
        have hfix : g ∈ geom := fun x hx => by simpa using hg x hx
        refine ⟨base _ hfix,base _ ?_⟩
        intro x hx
        apply g.injective
        exact (AlgEquiv.apply_symm_apply g x).trans (hfix x hx).symm
      obtain ⟨ht,hi,e,he,hx⟩ := hφ m (Nat.pos_of_ne_zero hm) g hg
      obtain ⟨x,y⟩ := ih e he _ hx
      have fwd := mul _ _ ht (hw hx).1 (init φ (Set.mem_insert _ _)) x
      have bwd := mul _ _ (hw hx).2 hi y
        (init φ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      rw [mul_inv_cancel_left] at fwd
      rw [mul_inv_rev,inv_inv,mul_inv_cancel_right] at bwd
      exact ⟨fwd,bwd⟩
  refine ⟨L.toSubalgebra,fd,?_⟩
  rintro g ⟨m,hg|hg⟩
  · exact (coeff m g hg).1
  · have hi := (coeff m g⁻¹ hg).2
    rwa [inv_inv] at hi

end AC
