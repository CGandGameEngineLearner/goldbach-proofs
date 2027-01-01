import Mathlib
import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Path
import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Roots

theorem Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain : (by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n →
    let m := 2*n
    let I := Fin m
    let masks := Set (I × I) × Set (I × I)
    let start : masks := ({p | p.1 < p.2}, ∅)
    let goal : masks := ({p | p.1 < p.2 ∧ p.1.val + p.2.val < m},
      {p | p.1 < p.2 ∧ m < p.1.val + p.2.val})
    let step := fun (C D : masks) =>
      ∃ i j k : I, i < j ∧ (i,j) ∈ C.1 ∧
        let B : masks := (C.1 \ {(i,j)}, C.2)
        (D = B ∨ (i.val + 1 = k.val ∧ k < j ∧ (k,j) ∉ C.2 ∧
          D = (B.1, insert (k,j) B.2))) ∧
        ∀ (R : Type) [CommRing R] [Nontrivial R],
        let J := I ⊕ I
        let M := Matrix J J R
        let G := Mˣ
        let E := fun a b : I => Matrix.single a b (1 : R)
        let A : I → I → M := fun a b => Matrix.fromBlocks (E a b) 0 0 (-(E b a))
        let P : I → I → M := fun a b => Matrix.fromBlocks 0 (E a b - E b a) 0 0
        let N : I → I → M := fun a b => Matrix.fromBlocks 0 0 (E b a - E a b) 0
        let H := fun S : masks => Subgroup.closure {g : G | ∃ (a b : I) (s : R),
          a < b ∧ (g.val = 1 + s • A a b ∨
            ((a,b) ∈ S.1 ∧ g.val = 1 + s • P a b) ∨
            ((a,b) ∈ S.2 ∧ g.val = 1 + s • N a b))}
        let ψ := fun g : G => ∑ a : I, ∑ b : I,
          if a.val + 1 = b.val then g.val (Sum.inl a) (Sum.inl b) else 0
        let additive := fun S : masks => ∀ g ∈ H S, ∀ h ∈ H S, ψ (g*h) = ψ g + ψ h
        let rootFactor := fun (S : masks) (e : M) (x : R → G) =>
          (∀ s, (x s).val = 1 + s • e ∧ ψ (x s) = 0) ∧
          (∀ s t, x (s+t) = x s * x t) ∧
          (∀ s, ∀ h ∈ H B, x s * h * (x s)⁻¹ ∈ H B ∧
            ψ (x s * h * (x s)⁻¹) = ψ h) ∧
          (∀ g : G, g ∈ H S ↔ ∃! s : R, g * (x s)⁻¹ ∈ H B)
        additive C ∧ additive B ∧ additive D ∧
        ∃ x : R → G, rootFactor C (P i j) x ∧
          (D ≠ B → ∃ y : R → G, rootFactor D (N k j) y ∧
            ∀ s t,
              let h : G := x s * y t * (x s)⁻¹ * (y t)⁻¹
              h ∈ H B ∧ h.val = 1 + (s*t) • A i k ∧ ψ h = s*t)
    Relation.ReflTransGen step start goal) := by
  classical
  intro n hn m I masks start goal step
  apply BR.path n hn step
  intro C D i j k hij hi B he hC hB hD
  refine ⟨i,j,k,hij,hi,he,?_⟩
  intro R _ _
  exact BR.combine (R:=R) C D i j k hij hi B rfl he hC hB hD
