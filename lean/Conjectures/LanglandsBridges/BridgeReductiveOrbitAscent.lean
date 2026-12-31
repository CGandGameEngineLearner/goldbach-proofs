import Mathlib
import Conjectures.LanglandsBridges.BridgeReductiveOrbitAscent.Ascent

theorem Conjectures.LanglandsBridges.BridgeReductiveOrbitAscent : (by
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
    let closedOrb := fun K : Subgroup Mˣ => ∀ B, cl K B → ∃ g : K, conj g.val = B
    closedOrb H → closedOrb ⊤) := by
  exact AscGlue.ascent
