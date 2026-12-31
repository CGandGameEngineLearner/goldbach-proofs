import Mathlib
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit.Orbit

theorem Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    let X := Fin m → H
    let act := fun (g : K) (x : X) (i : Fin m) =>
      g.val * (x i).val * g.val⁻¹
    let regular := fun f : X → k =>
      ∃ p : MvPolynomial (Bool × Fin m × Fin n × Fin n) k,
        ∀ x : X, f x = MvPolynomial.eval (fun t =>
          (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : M)) t.2.2.1 t.2.2.2) p
    let invariant := fun f : X → k => ∀ (g : K) (x y : X),
      (∀ i, (y i).val = act g x i) → f y = f x
    let good := fun x : X =>
      let R := Algebra.adjoin k (Set.range (fun i => (x i).val.val))
      ∀ a ∈ R, (∀ b ∈ R, Matrix.trace (a*b) = 0) → a = 0
    ∃ I : Subalgebra k (X → k), (∀ f, f ∈ I ↔ regular f ∧ invariant f) ∧
      ∀ χ : I →ₐ[k] k, ∃ x : X, good x ∧ (∀ f : I, χ f = f.val x) ∧
        ∀ y : X, good y → (∀ f : I, χ f = f.val y) → ∃ g : K, ∀ i, (y i).val = act g x i) := by
  exact Exc1198.answer
