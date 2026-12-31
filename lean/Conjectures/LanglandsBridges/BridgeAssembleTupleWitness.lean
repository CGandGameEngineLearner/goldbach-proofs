import Mathlib
import Conjectures.LanglandsBridges.BridgeAssembleTupleWitness.Ascent
import Conjectures.LanglandsBridges.BridgeAssembleTupleWitness.Assembly

theorem Conjectures.LanglandsBridges.BridgeAssembleTupleWitness : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ H : Subgroup Mˣ,
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    (∀ g : Mˣ, (∀ p, (∀ h : H, val h.val p = 0) → val g p = 0) → g ∈ H) →
    (∀ N : Subgroup H, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥) →
    ∀ A : Fin m → H,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i).val.val * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    ∀ K : Subgroup Mˣ, K ≤ H → (K.subgroupOf H).Normal →
      (K.subgroupOf H).FiniteIndex →
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
    ∃ B : Fin m → H, cl K (fun i => (B i).val.val) ∧
      (∀ i, (B i).val * (A i).val⁻¹ ∈ K) ∧
      (∀ f, (∀ g : K, ev (conj g.val) f = ev (conj 1) f) →
        ev (fun i => (B i).val.val) f = ev (conj 1) f) ∧
      let move := fun (g : K) (i : Fin m) => g.val.val * (B i).val.val * (↑(g.val⁻¹) : M)
      (∀ C, (∀ f, (∀ g : K, ev (move g) f = 0) → ev C f = 0) → ∃ g : K, move g = C) ∧
    let R := Algebra.adjoin k (Set.range (fun i => (B i).val.val))
    ∀ x ∈ R, (∀ y ∈ R, Matrix.trace (x * y) = 0) → x = 0) := by
  exact WitnessConditional.final AscGlue.ascent
